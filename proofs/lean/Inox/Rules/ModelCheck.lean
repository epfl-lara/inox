/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Blocks
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The check of the intended model

What `Inox/Rules/Model.lean` needs of a certificate for its intended model to exist
(`intendedCheck`):

- the steps are fresh for the clauses before them, one by one or, where they depend on each other,
  as a block (`blocksOf`, `Inox/Rules/Blocks.lean`);
- each target of an `Enables` step whose meaning is semantic (`semTargets`) has blockers that make
  evaluation go through the calls of the instances that it starts, the starts and the calls being
  those that the templates give (`TermSteps.starts`).

The meaning is chosen target by target: a target that starts no call, such as that of an instance
of a quantifier, or whose blockers aren't shown to reach its calls, means that one of its blockers
holds, and the others keep theirs.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The pairs of the start of an `Unfold` instance of a template whose source is a call and that
call at the instance's values (`TermSteps.starts`). -/
def startCands (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  r.starts.map fun q => (__eo_to_smt q.1, __eo_to_smt q.2)

/-! ## The blocks of the steps -/

/-- `blocksOf` of the steps from the `i`-th on, where `acc` are the blocks before it, the last
first, each with the index of its last step, and `first` gives the first step whose clauses mention
a name: a step whose symbol the clauses of a block before it mention joins it, and the blocks after
it. -/
def blocksFrom (first : Std.HashMap native_String Nat) :
    Nat → List (Nat × List Step) → List Step → List (List Step)
  | _, acc, [] => (acc.map (·.2)).reverse
  | i, acc, st :: sts =>
    let j := match asConst (__eo_to_smt st.const) with
      | some (s, _) => first.getD s i
      | none => i
    let joins : Nat × List Step → Bool := fun b => decide (j ≤ b.1)
    blocksFrom first (i + 1)
      ((i, ((acc.takeWhile joins).map (·.2)).reverse.flatten ++ [st]) :: acc.dropWhile joins) sts

/-- The steps, in their order, in blocks: a step is alone where no step before it mentions the
symbol that it introduces. -/
def blocksOf (sts : List Step) : List (List Step) :=
  let first := (sts.zipIdx.foldl (init := ({} : Std.HashMap native_String Nat)) fun m (st, i) =>
    (addClauseNames {} st.clauses).fold (init := m) fun m s => m.insertIfNew s i)
  blocksFrom first 0 [] sts

theorem flatten_blocksFrom (first : Std.HashMap native_String Nat) :
    ∀ (i : Nat) (acc : List (Nat × List Step)) (sts : List Step),
      (blocksFrom first i acc sts).flatten = ((acc.map (·.2)).reverse).flatten ++ sts
  | _, _, [] => by simp [blocksFrom]
  | i, acc, st :: sts => by
    rw [blocksFrom, flatten_blocksFrom first (i + 1)]
    generalize hj : (fun b : Nat × List Step => decide (_ ≤ b.1)) = joins
    conv_rhs => rw [← List.takeWhile_append_dropWhile (p := joins) (l := acc)]
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.reverse_append,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      List.singleton_append]

theorem flatten_blocksOf (sts : List Step) : (blocksOf sts).flatten = sts := by
  simp [blocksOf, flatten_blocksFrom]

/-! ## The meanings of the targets -/

/-- Of the targets `new` of a block, with their blockers, those whose blockers reach the calls that
they start, given the targets of `cyc` and each other (`n` rounds). -/
def semOfBlock (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (done : List Step)
    (cyc : List SmtTerm) : Nat → List (Term × List Term) → List (Term × List Term)
  | 0, _ => []
  | n + 1, new =>
    let new' := new.filter fun q =>
      enablesSemBP s p0 cands (cyc ++ new.map fun q => __eo_to_smt q.1) done q.1 q.2
    if new'.length == new.length then new else semOfBlock s p0 cands done cyc n new'

/-- The targets of `cyc` and those of `blocks` whose meaning is semantic, given the steps `done` and
the clauses `assums` before them: of the targets that start a call, those whose blockers reach their
calls. -/
def semTargetsP (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) :
    List SmtTerm → List Step → List Term → List (List Step) → List SmtTerm
  | cyc, _, _, [] => cyc
  | cyc, done, assums, b :: bs =>
    let new := b.filterMap fun st => match st with
      | .enables c bs =>
        if cands.any (·.1 == __eo_to_smt c) && callsBefore cands c assums then some (c, bs) else none
      | _ => none
    let before := match b with
      | [_] => done
      | _ => done ++ b
    semTargetsP s p0 cands
      (cyc ++ (semOfBlock s p0 cands before cyc (new.length + 1) new).map fun q => __eo_to_smt q.1)
      (done ++ b) (assums ++ b.flatMap Step.clauses) bs

/-- `semOfBlock`, where `σ` are the definitions of `done` that `Paths.norm` puts in place. -/
def semOfBlockW (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (done : List Step)
    (σ : List (native_String × SmtType × SmtTerm)) (cyc : List SmtTerm) :
    Nat → List (Term × List Term) → List (Term × List Term)
  | 0, _ => []
  | n + 1, new =>
    if new.isEmpty then [] else
    let cyc' := cyc ++ new.map fun q => __eo_to_smt q.1
    let p := pathsSemP p0 cyc' done
    let J := candsOf cands cyc' done
    let nm := fun t => flatT (normT σ 8 t)
    let J' := J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))
    let new' := new.filter fun q => enablesSemWith s p nm J J' cands q.1 q.2
    if new'.length == new.length then new else semOfBlockW s p0 cands done σ cyc n new'

theorem semOfBlockW_eq (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (done : List Step) (cyc : List SmtTerm) : ∀ (n : Nat) (new : List (Term × List Term)),
      semOfBlockW s p0 cands done (bindsOf (doneDefs done)) cyc n new =
        semOfBlock s p0 cands done cyc n new
  | 0, _ => rfl
  | n + 1, new => by
    unfold semOfBlockW semOfBlock
    split
    · next h => simp [List.isEmpty_iff.mp h]
    simp only [semOfBlockW_eq s p0 cands done cyc n]
    have h : ∀ q : Term × List Term, enablesSemWith s
        (pathsSemP p0 (cyc ++ new.map fun q => __eo_to_smt q.1) done)
        (fun t => flatT (normT (bindsOf (doneDefs done)) 8 t))
        (candsOf cands (cyc ++ new.map fun q => __eo_to_smt q.1) done)
        (candsOf cands (cyc ++ new.map fun q => __eo_to_smt q.1) done ++
          (candsOf cands (cyc ++ new.map fun q => __eo_to_smt q.1) done).map fun j =>
            (j.1, spine (smtHead j.2) ((smtArgs j.2).map
              fun t => flatT (normT (bindsOf (doneDefs done)) 8 t)))) cands q.1 q.2 =
        enablesSemBP s p0 cands (cyc ++ new.map fun q => __eo_to_smt q.1) done q.1 q.2 :=
      fun q => enablesSemWith_eq s (pathsSemP p0 _ done) (candsOf cands _ done) cands q.1 q.2
    simp only [h]

/-- `semTargetsP`, reading each definition once: `σ` are those of `done`. -/
def semTargetsW (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) :
    List (native_String × SmtType × SmtTerm) → List SmtTerm → List Step → List Term →
      List (List Step) → List SmtTerm
  | _, cyc, _, _, [] => cyc
  | σ, cyc, done, assums, b :: bs =>
    let new := b.filterMap fun st => match st with
      | .enables c bs =>
        if cands.any (·.1 == __eo_to_smt c) && callsBefore cands c assums then some (c, bs) else none
      | _ => none
    let σ' := σ ++ bindsOf (doneDefs b)
    let done' := done ++ b
    let cyc' := match b with
      | [_] => semOfBlockW s p0 cands done σ cyc (new.length + 1) new
      | _ => semOfBlockW s p0 cands done' σ' cyc (new.length + 1) new
    semTargetsW s p0 cands σ' (cyc ++ cyc'.map fun q => __eo_to_smt q.1) done'
      (assums ++ b.flatMap Step.clauses) bs

theorem semTargetsW_eq (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) :
    ∀ (blocks : List (List Step)) (cyc : List SmtTerm) (done : List Step) (assums : List Term),
      semTargetsW s p0 cands (bindsOf (doneDefs done)) cyc done assums blocks =
        semTargetsP s p0 cands cyc done assums blocks
  | [], _, _, _ => rfl
  | b :: bs, cyc, done, assums => by
    unfold semTargetsW semTargetsP
    simp only [← bindsOf_append, ← doneDefs_append, semTargetsW_eq s p0 cands bs]
    split <;> simp only [semOfBlockW_eq]

/-- `semTargetsP`, reading each definition once. -/
def semTargetsPOnce (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (done : List Step) (assums : List Term) (blocks : List (List Step)) :
    List SmtTerm :=
  semTargetsW s p0 cands (bindsOf (doneDefs done)) cyc done assums blocks

@[csimp] theorem semTargetsP_eq_once : @semTargetsP = @semTargetsPOnce := by
  funext s p0 cands cyc done assums blocks
  exact (semTargetsW_eq s p0 cands blocks cyc done assums).symm

/-- The targets of the `Enables` steps of `r` that hold, in the intended model, exactly where the
calls of the instances that they start give values. The others mean that one of their blockers
holds. -/
def semTargets (r : TermSteps) : List SmtTerm :=
  semTargetsP (condSrcOf r) (pathsOf r) (startCands r) [] [] r.base (blocksOf r.fresh)

/-- What holds where the literal `b` does, going up from activation literals that have one blocker
among `E` to it, and from conjunctions to their sides, at most `n` times. -/
def upsOf (E : List (SmtTerm × List SmtTerm)) : Nat → SmtTerm → List SmtTerm
  | 0, b => [b]
  | n + 1, b => b :: match b with
    | .and x y => upsOf E n x ++ upsOf E n y
    | b => match E.find? fun q => decide (q.1 = b) with
      | some (_, [c]) => upsOf E n c
      | _ => []

/-- The activation literals of `E` that have several blockers, each with the first literal that holds
where any of these does (`upsOf`): Inox enables an instance once for each block that has its
argument, where one of these blocks may be under another. -/
def commonEnab (E : List (SmtTerm × List SmtTerm)) : List (SmtTerm × List SmtTerm) :=
  E.filterMap fun q => match q.2 with
    | b :: b' :: bs =>
      let us := (b' :: bs).map (upsOf E 16)
      ((upsOf E 16 b).find? fun u => us.all fun l => l.contains u).map fun u => (q.1, [u])
    | _ => none

/-- The paths of the intended model: the definitions of the steps, the calls of the query, the
targets that mean their blockers, also with what several blockers have in common, and the literals that
the clauses of the steps make known. -/
def pathsI (r : TermSteps) : Paths :=
  let p := pathsSem r (semTargets r) r.fresh
  { p with enab := p.enab ++ commonEnab p.enab, K0 := r.baseLits }

/-- `pathsI`, reading the paths of the certificate once. -/
def pathsIOnce (r : TermSteps) : Paths :=
  let p0 := pathsOf r
  let p := pathsSemP p0 (semTargetsP (condSrcOf r) p0 (startCands r) [] [] r.base (blocksOf r.fresh)) r.fresh
  { p with enab := p.enab ++ commonEnab p.enab, K0 := r.baseLits }

@[csimp] theorem pathsI_eq_once : @pathsI = @pathsIOnce := rfl

/-- The starts of the instances with the calls that they start, of the targets that mean that
these calls give values. -/
def startsI (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  candsOf (startCands r) (semTargets r) r.fresh

/-- The calls that give values in the intended models where their guards hold: those that the
starts give values to, and those that evaluation goes through, given these, or that give values
whatever their arguments (`guardedCallsOn`). -/
def callsI (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  guardedCallsOn r (pathsI r) (startsI r)

/-- `callsI`, reading the paths of the certificate once. -/
def callsIOnce (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  let p0 := pathsOf r
  let cs := startCands r
  let ts := semTargetsP (condSrcOf r) p0 cs [] [] r.base (blocksOf r.fresh)
  let p := pathsSemP p0 ts r.fresh
  guardedCallsOn r { p with enab := p.enab ++ commonEnab p.enab, K0 := r.baseLits } (candsOf cs ts r.fresh)

@[csimp] theorem callsI_eq_once : @callsI = @callsIOnce := rfl

/-! ## The check -/

/-- Whether an `Enables` step has blockers and, where its target is of `cyc`, the constants of the
calls that it starts are among those of `assums` and its blockers reach these calls, with the steps
`done`. -/
def enablesOkB (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (assums : List Term) : Step → Bool
  | .enables c bs => !bs.isEmpty &&
    (!isCyc cyc c || (callsBefore cands c assums && enablesSemBP s p0 cands cyc done c bs))
  | _ => true

/-- Whether the blockers of an `Enables` step whose target isn't of `cyc` are about the constants
of `assums`. -/
def blockersBefore (cyc : List SmtTerm) (assums : List Term) : Step → Bool
  | .enables c bs => isCyc cyc c || termsBefore bs assums
  | _ => true

/-- Whether each of `blocks` can follow the steps `done` and the clauses `assums` before it, of
which `names` are the names, in the models where the targets have their meanings. -/
def blocksOkB (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    Std.HashSet native_String → List Step → List Term → List (List Step) → Bool
  | _, _, _, [] => true
  | names, done, assums, b :: bs =>
    ((match b with
      | [st] => freshB st names && enablesOkB s p0 cands cyc done assums st &&
        blockersBefore cyc assums st
      | _ => false) ||
      (blockFreshB (isCyc cyc) b names && b.all (enablesOkB s p0 cands cyc (done ++ b) assums))) &&
    blocksOkB s p0 cands cyc (addClauseNames names (b.flatMap Step.clauses)) (done ++ b)
      (assums ++ b.flatMap Step.clauses) bs

/-- What `enablesOkB` reads of the steps `done`, where `σ` are the definitions that `Paths.norm` puts
in place: their paths, the calls that their targets start, and these also with the definitions in
place. -/
def okPre (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (σ : List (native_String × SmtType × SmtTerm)) (done : List Step) :
    Paths × List (SmtTerm × SmtTerm) × List (SmtTerm × SmtTerm) :=
  let J := candsOf cands cyc done
  (pathsSemP p0 cyc done, J, J ++ J.map fun j =>
    (j.1, spine (smtHead j.2) ((smtArgs j.2).map fun t => flatT (normT σ 8 t))))

/-- `enablesOkB`, given what it reads of the steps before (`okPre`). -/
def enablesOkW (s : CondSrc) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (σ : List (native_String × SmtType × SmtTerm))
    (pre : Thunk (Paths × List (SmtTerm × SmtTerm) × List (SmtTerm × SmtTerm)))
    (assums : List Term) : Step → Bool
  | .enables c bs => !bs.isEmpty && (!isCyc cyc c || (callsBefore cands c assums &&
      enablesSemWith s pre.get.1 (fun t => flatT (normT σ 8 t)) pre.get.2.1 pre.get.2.2 cands c bs))
  | _ => true

theorem enablesOkW_eq (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (done : List Step) (assums : List Term) :
    enablesOkW s cands cyc (bindsOf (doneDefs done))
      (Thunk.mk fun _ => okPre p0 cands cyc (bindsOf (doneDefs done)) done) assums =
      enablesOkB s p0 cands cyc done assums := by
  funext st
  cases st
  case enables c bs =>
    have h := enablesSemWith_eq s (pathsSemP p0 cyc done) (candsOf cands cyc done) cands c bs
    simp only [enablesOkW, enablesOkB, enablesSemBP]
    rw [← h]
    rfl
  all_goals rfl

/-- `blocksOkB`, reading each definition once: `σ` are those of `done`. -/
def blocksOkW (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List (native_String × SmtType × SmtTerm) → Std.HashSet native_String → List Step → List Term →
      List (List Step) → Bool
  | _, _, _, _, [] => true
  | σ, names, done, assums, b :: bs =>
    let σ' := σ ++ bindsOf (doneDefs b)
    let done' := done ++ b
    ((match b with
      | [st] => freshB st names &&
        enablesOkW s cands cyc σ (Thunk.mk fun _ => okPre p0 cands cyc σ done) assums st &&
        blockersBefore cyc assums st
      | _ => false) ||
      (blockFreshB (isCyc cyc) b names && b.all (enablesOkW s cands cyc σ'
        (Thunk.mk fun _ => okPre p0 cands cyc σ' done') assums))) &&
    blocksOkW s p0 cands cyc σ' (addClauseNames names (b.flatMap Step.clauses)) done'
      (assums ++ b.flatMap Step.clauses) bs

theorem blocksOkW_eq (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) : ∀ (blocks : List (List Step)) (names : Std.HashSet native_String)
      (done : List Step) (assums : List Term),
      blocksOkW s p0 cands cyc (bindsOf (doneDefs done)) names done assums blocks =
        blocksOkB s p0 cands cyc names done assums blocks
  | [], _, _, _ => rfl
  | b :: bs, names, done, assums => by
    unfold blocksOkW blocksOkB
    simp only [← bindsOf_append, ← doneDefs_append, blocksOkW_eq s p0 cands cyc bs, enablesOkW_eq]

/-- `blocksOkB`, reading each definition once. -/
def blocksOkBOnce (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (names : Std.HashSet native_String) (done : List Step) (assums : List Term)
    (blocks : List (List Step)) : Bool :=
  blocksOkW s p0 cands cyc (bindsOf (doneDefs done)) names done assums blocks

@[csimp] theorem blocksOkB_eq_once : @blocksOkB = @blocksOkBOnce := by
  funext s p0 cands cyc names done assums blocks
  exact (blocksOkW_eq s p0 cands cyc blocks names done assums).symm

/-- The check of the intended model: the targets of the `Enables` steps are distinct, and the steps
can follow the base clauses, in blocks, with the meanings of their targets (`semTargets`). -/
def intendedCheck (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup &&
    blocksOkB (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) (addClauseNames {} r.base) [] r.base
      (blocksOf r.fresh)

/-- Whether each derived clause of `r` follows from a definition among its clauses, and every
assumption of the proof is a clause or what a trusted step concludes: `TermSteps.check` but for
the freshness of the steps, which `intendedCheck` checks. -/
def closedCheck (r : TermSteps) : Bool :=
  (let defs := Std.HashSet.ofList (extend r.base r.fresh)
   r.derived.all (derivedB defs)) &&
  let all := Std.HashSet.ofList (extend r.base r.steps ++ r.trusted)
  r.assums.all all.contains

/-! ## Stratified blocks with arbitrary-sort value definitions -/

/-- Whether `t` mentions none of the typed constants `cs`. -/
def mentionsNoneOf (cs : List (native_String × SmtType)) (t : SmtTerm) : Bool :=
  cs.all fun p => !mentions p.1 p.2 t

/-- Attempts to decompose `rem` into alternating strata of acyclic arbitrary-sort value definitions
(`T ≠ .None ∧ T ≠ .RegLan`) and monotone Boolean blocks (including non-call `Enables` targets and
semantic call targets), using `n` rounds. -/
def stratifyFrom (sem : Term → Bool) (names : Std.HashSet native_String) :
    Nat → List Step → List BlockStratum → Option (List BlockStratum)
  | 0, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | _, [], acc => some acc.reverse
  | n + 1, rem, acc =>
    let remConsts := rem.filterMap anyStepConst
    let readyIdx := rem.findIdx? fun st =>
      (valStepConst st).isSome &&
        st.parts.all (fun p => mentionsNoneOf remConsts (__eo_to_smt p)) &&
        valStepFreshB st names
    match readyIdx with
    | some i =>
      match rem[i]? with
      | some st =>
        stratifyFrom sem (addClauseNames names st.clauses) n (rem.eraseIdx i) (.val st :: acc)
      | none => none
    | none =>
      if blockFreshB sem rem names then
        some (acc.reverse ++ [.bool rem])
      else
        let bools := rem.filter fun st => (cycleStepConst st).isSome
        let vals := rem.filter fun st => (cycleStepConst st).isNone
        let valConsts := vals.filterMap anyStepConst
        if !bools.isEmpty && !vals.isEmpty &&
            bools.all (fun st => st.parts.all (fun p => mentionsNoneOf valConsts (__eo_to_smt p))) &&
            blockFreshB sem bools names then
          stratifyFrom sem (addClauseNames names (bools.flatMap Step.clauses)) n vals
            (.bool bools :: acc)
        else
          none

/-- Decomposes a mixed block of arbitrary-sort value definitions and Boolean steps into alternating
strata accepted by `strataFreshB`. -/
def stratifyBlock (sem : Term → Bool) (block : List Step) (names : Std.HashSet native_String) :
    Option (List BlockStratum) :=
  stratifyFrom sem names block.length block []

/-- Generalized `blocksOkB` that additionally accepts blocks decomposed by `stratifyBlock` into
alternating strata of arbitrary-sort value definitions (`T ≠ .None ∧ T ≠ .RegLan`) and monotone
Boolean cycles (including non-call `Enables` targets). -/
def valBlocksOkB (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    Std.HashSet native_String → List Step → List Term → List (List Step) → Bool
  | _, _, _, [] => true
  | names, done, assums, b :: bs =>
    (((match b with
      | [st] => freshB st names && enablesOkB s p0 cands cyc done assums st &&
        blockersBefore cyc assums st
      | _ => false) ||
      (blockFreshB (isCyc cyc) b names && b.all (enablesOkB s p0 cands cyc (done ++ b) assums))) ||
      match stratifyBlock (isCyc cyc) b names with
      | some strata => strataFreshB (isCyc cyc) strata names &&
          b.all (enablesOkB s p0 cands cyc (done ++ b) assums)
      | none => false) &&
    valBlocksOkB s p0 cands cyc (addClauseNames names (b.flatMap Step.clauses)) (done ++ b)
      (assums ++ b.flatMap Step.clauses) bs

/-- Every sequence of blocks accepted by `blocksOkB` is also accepted by `valBlocksOkB`. -/
theorem blocksOkB_imp_valBlocksOkB (s : CondSrc) (p0 : Paths)
    (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    ∀ (names : Std.HashSet native_String) (done : List Step) (assums : List Term)
      (blocks : List (List Step)),
      blocksOkB s p0 cands cyc names done assums blocks = true →
      valBlocksOkB s p0 cands cyc names done assums blocks = true
  | _, _, _, [], _ => rfl
  | names, done, assums, b :: bs, h => by
    simp only [blocksOkB, valBlocksOkB, Bool.and_eq_true] at h ⊢
    exact ⟨by simp [h.1], blocksOkB_imp_valBlocksOkB s p0 cands cyc _ _ _ bs h.2⟩

/-- Generalized `intendedCheck` using `valBlocksOkB` to support stratified arbitrary-sort value
definitions interleaved with monotone Boolean cycles. -/
def intendedCheckExt (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup &&
    valBlocksOkB (condSrcOf r) (pathsOf r) (startCands r) (semTargets r)
      (addClauseNames {} r.base) [] r.base (blocksOf r.fresh)

/-- Every certificate accepted by `intendedCheck` is also accepted by `intendedCheckExt`. -/
theorem intendedCheck_imp_intendedCheckExt {r : TermSteps} (h : intendedCheck r = true) :
    intendedCheckExt r = true := by
  simp only [intendedCheck, intendedCheckExt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, blocksOkB_imp_valBlocksOkB _ _ _ _ _ _ _ _ h.2⟩

end Inox.Rules
