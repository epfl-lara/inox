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
def semOfBlock (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (done : List Step)
    (cyc : List SmtTerm) : Nat → List (Term × List Term) → List (Term × List Term)
  | 0, _ => []
  | n + 1, new =>
    let new' := new.filter fun q =>
      enablesSemBP p0 cands (cyc ++ new.map fun q => __eo_to_smt q.1) done q.1 q.2
    if new'.length == new.length then new else semOfBlock p0 cands done cyc n new'

/-- The targets of `cyc` and those of `blocks` whose meaning is semantic, given the steps `done` and
the clauses `assums` before them: of the targets that start a call, those whose blockers reach their
calls. -/
def semTargetsP (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) :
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
    semTargetsP p0 cands
      (cyc ++ (semOfBlock p0 cands before cyc (new.length + 1) new).map fun q => __eo_to_smt q.1)
      (done ++ b) (assums ++ b.flatMap Step.clauses) bs

/-- The targets of the `Enables` steps of `r` that hold, in the intended model, exactly where the
calls of the instances that they start give values. The others mean that one of their blockers
holds. -/
def semTargets (r : TermSteps) : List SmtTerm :=
  semTargetsP (pathsOf r) (startCands r) [] [] r.base (blocksOf r.fresh)

/-- The paths of the intended model: the definitions of the steps, the calls of the query, the
targets that mean their blockers, and the literals that the clauses of the steps make known. -/
def pathsI (r : TermSteps) : Paths :=
  { pathsSem r (semTargets r) r.fresh with K0 := r.baseLits }

/-- `pathsI`, reading the paths of the certificate once. -/
def pathsIOnce (r : TermSteps) : Paths :=
  let p0 := pathsOf r
  { pathsSemP p0 (semTargetsP p0 (startCands r) [] [] r.base (blocksOf r.fresh)) r.fresh with
    K0 := r.baseLits }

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
  let ts := semTargetsP p0 cs [] [] r.base (blocksOf r.fresh)
  guardedCallsOn r { pathsSemP p0 ts r.fresh with K0 := r.baseLits } (candsOf cs ts r.fresh)

@[csimp] theorem callsI_eq_once : @callsI = @callsIOnce := rfl

/-! ## The check -/

/-- Whether an `Enables` step has blockers and, where its target is of `cyc`, the constants of the
calls that it starts are among those of `assums` and its blockers reach these calls, with the steps
`done`. -/
def enablesOkB (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (assums : List Term) : Step → Bool
  | .enables c bs => !bs.isEmpty &&
    (!isCyc cyc c || (callsBefore cands c assums && enablesSemBP p0 cands cyc done c bs))
  | _ => true

/-- Whether the blockers of an `Enables` step whose target isn't of `cyc` are about the constants
of `assums`. -/
def blockersBefore (cyc : List SmtTerm) (assums : List Term) : Step → Bool
  | .enables c bs => isCyc cyc c || termsBefore bs assums
  | _ => true

/-- Whether each of `blocks` can follow the steps `done` and the clauses `assums` before it, of
which `names` are the names, in the models where the targets have their meanings. -/
def blocksOkB (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    Std.HashSet native_String → List Step → List Term → List (List Step) → Bool
  | _, _, _, [] => true
  | names, done, assums, b :: bs =>
    ((match b with
      | [st] => freshB st names && enablesOkB p0 cands cyc done assums st &&
        blockersBefore cyc assums st
      | _ => false) ||
      (blockFreshB (isCyc cyc) b names && b.all (enablesOkB p0 cands cyc (done ++ b) assums))) &&
    blocksOkB p0 cands cyc (addClauseNames names (b.flatMap Step.clauses)) (done ++ b)
      (assums ++ b.flatMap Step.clauses) bs

/-- The check of the intended model: the targets of the `Enables` steps are distinct, and the steps
can follow the base clauses, in blocks, with the meanings of their targets (`semTargets`). -/
def intendedCheck (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup &&
    blocksOkB (pathsOf r) (startCands r) (semTargets r) (addClauseNames {} r.base) [] r.base
      (blocksOf r.fresh)

/-- Whether each derived clause of `r` follows from a definition among its clauses, and every
assumption of the proof is a clause or what a trusted step concludes: `TermSteps.check` but for
the freshness of the steps, which `intendedCheck` checks. -/
def closedCheck (r : TermSteps) : Bool :=
  (let defs := Std.HashSet.ofList (extend r.base r.fresh)
   r.derived.all (derivedB defs)) &&
  let all := Std.HashSet.ofList (extend r.base r.steps ++ r.trusted)
  r.assums.all all.contains

end Inox.Rules
