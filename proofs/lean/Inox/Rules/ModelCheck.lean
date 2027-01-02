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
of a quantifier, or whose blockers aren't shown to reach its calls, or whose step
doesn't depend on itself through others and has all the blockers of the target (`lateTargets`), means that one of its blockers holds, and the others keep theirs. That one of its blockers holds says more
than that its calls give values: evaluation goes through the calls where it does, with the tests on the way to them.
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

/-- The targets that facts of the certificate give a blocker, `(=> b c)`: the solver finds more blockers of a target as it
goes, and only the first is that of its step. -/
def lateTargets (r : TermSteps) : Std.HashSet SmtTerm :=
  .ofList (r.facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) c => match __eo_to_smt c with
      | .UConst s T => some (.UConst s T)
      | _ => none
    | _ => none)

/-- The `Enables` steps of the block `b` whose targets start a call of `cands`, given the clauses `assums` before the
block: only those of `late` where the block has one step, as all the blockers of the others are before the block. -/
def startsOfBlock (cands : List (SmtTerm × SmtTerm)) (late : Std.HashSet SmtTerm) (assums : List Term) (b : List Step) :
    List (Term × List Term) :=
  let all := match b with
    | [_] => false
    | _ => true
  b.filterMap fun st => match st with
    | .enables c bs =>
      if (all || late.contains (__eo_to_smt c)) && (cands.any (·.1 == __eo_to_smt c) && callsBefore cands c assums) then
        some (c, bs) else none
    | _ => none

/-- The steps that a block after `done` may ask about: its own too where they depend on each other. -/
def stepsAt (done b : List Step) : List Step :=
  match b with
  | [_] => done
  | _ => done ++ b

/-- The targets of `cyc` and those of `blocks` whose meaning is semantic, given the steps `done` and
the clauses `assums` before them: of the targets of `startsOfBlock`, those whose blockers reach their calls. -/
def semTargetsP (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (late : Std.HashSet SmtTerm) :
    List SmtTerm → List Step → List Term → List (List Step) → List SmtTerm
  | cyc, _, _, [] => cyc
  | cyc, done, assums, b :: bs =>
    let new := startsOfBlock cands late assums b
    semTargetsP s p0 cands late
      (cyc ++ (semOfBlock s p0 cands (stepsAt done b) cyc (new.length + 1) new).map fun q => __eo_to_smt q.1)
      (done ++ b) (assums ++ b.flatMap Step.clauses) bs

/-! ### The meanings, reading each step once

`semTargetsP` and `blocksOkB` ask of each block what the steps and the clauses before it define and mention,
and read them anew for each. `Before` is what they ask, and grows by a block at a time
(`Before.push`). -/

/-- The types of the constants of some terms, by their names. -/
abbrev ConstTab := Std.HashMap native_String (List SmtType)

/-- The table with the constants of `t` too. -/
def ConstTab.add (m : ConstTab) (t : SmtTerm) : ConstTab :=
  (addConsts [] t).foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m

/-- Whether the constant `p` is in the table. -/
def ConstTab.has (m : ConstTab) (p : native_String × SmtType) : Bool := (m.getD p.1 []).contains p.2

theorem mem_consts (s : native_String) (T : SmtType) (t : SmtTerm) :
    ∀ acc : List (native_String × SmtType),
      (s, T) ∈ addConsts acc t ↔ (s, T) ∈ acc ∨ mentions s T t = true := by
  intro acc
  cases t
  case UConst s' T' =>
    simp only [addConsts, mentions, List.mem_cons, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl h
    · rintro (h | ⟨rfl, rfl⟩)
      · exact Or.inr h
      · exact Or.inl ⟨rfl, rfl⟩
  all_goals
    simp only [addConsts, mentions, Bool.or_eq_true, Bool.false_eq_true, or_false, or_assoc,
      mem_consts]
termination_by structural t

theorem ConstTab.has_add (m : ConstTab) (t : SmtTerm) (p : native_String × SmtType) :
    (m.add t).has p = (m.has p || mentions p.1 p.2 t) := by
  have h : ∀ (l : List (native_String × SmtType)) (m : ConstTab),
      ConstTab.has (l.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m) p = true ↔
        m.has p = true ∨ p ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro m
      rw [List.foldl_cons, ih, List.mem_cons]
      have : ConstTab.has (m.insert q.1 (q.2 :: m.getD q.1 [])) p = true ↔ m.has p = true ∨ p = q := by
        obtain ⟨s, T⟩ := p
        obtain ⟨s', T'⟩ := q
        simp only [ConstTab.has, Std.HashMap.getD_insert, beq_iff_eq]
        split
        · next h => subst h; simp [or_comm]
        · next h => simp [Ne.symm h]
      rw [this, or_assoc]
  rw [Bool.eq_iff_iff, ConstTab.add, h, Bool.or_eq_true]
  simp [mem_consts p.1 p.2 t []]

/-- The terms of constants, by these. -/
abbrev DefTab := @Std.HashMap SmtTerm SmtTerm smtBEq _

/-- The term of the constant `s` of the sort `T` in `m`. -/
def DefTab.find (m : DefTab) (s : native_String) (T : SmtType) : SmtTerm :=
  (m[SmtTerm.UConst s T]?).getD (.UConst s T)

/-- The table with the terms of the constants that `σ` binds and it has none of. -/
def DefTab.addAll (m : DefTab) (σ : List (native_String × SmtType × SmtTerm)) : DefTab :=
  σ.foldl (fun m e => m.insertIfNew (.UConst e.1 e.2.1) e.2.2) m

theorem DefTab.getElem_addAll (s : native_String) (T : SmtType) :
    ∀ (σ : List (native_String × SmtType × SmtTerm)) (m : DefTab), (m.addAll σ)[SmtTerm.UConst s T]? =
      m[SmtTerm.UConst s T]?.or ((σ.find? fun e => e.1 == s && e.2.1 == T).map (·.2.2))
  | [], m => by simp [DefTab.addAll]
  | e :: σ, m => by
    have := @instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful
    have := @instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful
    show (DefTab.addAll (m.insertIfNew (.UConst e.1 e.2.1) e.2.2) σ)[SmtTerm.UConst s T]? = _
    rw [DefTab.getElem_addAll s T σ, @Std.HashMap.getElem?_insertIfNew _ _ smtBEq, List.find?_cons]
    by_cases h : e.1 = s ∧ e.2.1 = T
    · obtain ⟨rfl, rfl⟩ := h
      by_cases hm : SmtTerm.UConst e.1 e.2.1 ∈ m <;> simp [hm]
    · have hb : ¬ @BEq.beq _ smtBEq (SmtTerm.UConst e.1 e.2.1) (.UConst s T) = true := fun hb =>
        h (by simpa using (smtBEq_iff _ _).mp hb)
      have hn : (e.1 == s && e.2.1 == T) = false := Bool.eq_false_iff.mpr fun h' => h (by simpa using h')
      rw [ite_eq_right fun h' => hb h'.1, hn]

/-- The second components of pairs, by the first, in their order. -/
abbrev PairTab := @Std.HashMap SmtTerm (List SmtTerm) smtBEq _

/-- The table with the pairs `l` too. -/
def PairTab.addAll (m : PairTab) (l : List (SmtTerm × SmtTerm)) : PairTab :=
  l.foldl (fun m q => m.insert q.1 (m.getD q.1 [] ++ [q.2])) m

theorem PairTab.getD_addAll (t : SmtTerm) : ∀ (l : List (SmtTerm × SmtTerm)) (m : PairTab),
    (m.addAll l).getD t [] = m.getD t [] ++ (l.filter fun q => decide (q.1 = t)).map (·.2)
  | [], m => by simp [PairTab.addAll]
  | q :: l, m => by
    have := @instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful
    have := @instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful
    show (PairTab.addAll (m.insert q.1 (m.getD q.1 [] ++ [q.2])) l).getD t [] = _
    rw [PairTab.getD_addAll t l, @Std.HashMap.getD_insert _ _ smtBEq, List.filter_cons]
    by_cases h : q.1 = t
    · subst h
      rw [ite_eq_left ((smtBEq_iff _ _).mpr rfl)]
      simp
    · rw [ite_eq_right fun h' => h ((smtBEq_iff _ _).mp h')]
      simp [h]

/-- The targets of `done`, with their blockers. -/
def allEnab (done : List Step) : List (SmtTerm × List SmtTerm) :=
  done.filterMap fun st => match st with
    | .enables c bs => some (__eo_to_smt c, bs.map __eo_to_smt)
    | _ => none

/-- The targets of `es` that have one blocker, with it. -/
def onesOf (es : List (SmtTerm × List SmtTerm)) : List (SmtTerm × SmtTerm) :=
  es.filterMap fun q => match q.2 with
    | [b] => some (q.1, b)
    | _ => none

/-- What the check of a block asks of the steps `done` and the clauses `assums` before it: the definitions
of `done` that aren't Boolean, also in a table, the number of the definitions and these by their constants,
the targets of `done`, those with one blocker, and these blockers by their targets, and the constants of
`assums`. -/
structure Before where
  σ : List (native_String × SmtType × SmtTerm)
  tab : DefTab
  size : Nat
  defs : PairTab
  targets : TermTab
  ones : List SmtTerm
  blockers : PairTab
  consts : ConstTab
  gd : List (SmtTerm × SmtTerm × SmtTerm) := []

/-- `d` is what the check asks of `done` and `assums`. -/
structure Before.Of (d : Before) (done : List Step) (assums : List Term) : Prop where
  σ : d.σ.reverse = bindsOf (doneDefs done)
  tab : ∀ s T, d.tab[SmtTerm.UConst s T]? =
    ((bindsOf (doneDefs done)).find? fun e => e.1 == s && e.2.1 == T).map (·.2.2)
  size : d.size = (doneDefs done).length
  defs : ∀ t, d.defs.getD t [] = ((doneDefs done).filter fun q => decide (q.1 = t)).map (·.2)
  targets : ∀ t, d.targets.contains t = ((allEnab done).map (·.1)).contains t
  ones : d.ones.reverse = (onesOf (allEnab done)).map (·.1)
  blockers : ∀ t, d.blockers.getD t [] = ((onesOf (allEnab done)).filter fun q => decide (q.1 = t)).map (·.2)
  consts : ∀ p, d.consts.has p = assums.any fun a => mentions p.1 p.2 (__eo_to_smt a)
  gd : d.gd = doneGuarded done

/-- The constants of `ts` too. -/
def ConstTab.addTerms (m : ConstTab) (ts : List Term) : ConstTab := ts.foldl (fun m t => m.add (__eo_to_smt t)) m

theorem ConstTab.has_addTerms (p : native_String × SmtType) : ∀ (ts : List Term) (m : ConstTab),
    (m.addTerms ts).has p = (m.has p || ts.any fun a => mentions p.1 p.2 (__eo_to_smt a))
  | [], m => by simp [ConstTab.addTerms]
  | t :: ts, m => by
    show (ConstTab.addTerms (m.add (__eo_to_smt t)) ts).has p = _
    rw [ConstTab.has_addTerms p ts, ConstTab.has_add, List.any_cons, Bool.or_assoc]

/-- `d` with the steps of the block `b` and their clauses. -/
def Before.push : Before → List Step → Before
  | ⟨σ, tab, size, defs, targets, ones, blockers, consts, gd⟩, b =>
    let ds := doneDefs b
    let es := allEnab b
    let os := onesOf es
    let σ' := bindsOf ds
    { σ := σ'.reverseAux σ, tab := tab.addAll σ', size := size + ds.length, defs := defs.addAll ds
      targets := targets.addAll (es.map (·.1)), ones := (os.map (·.1)).reverseAux ones, blockers := blockers.addAll os
      consts := consts.addTerms (b.flatMap Step.clauses), gd := gd ++ doneGuarded b }

theorem Before.Of.push {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums)
    (b : List Step) : (d.push b).Of (done ++ b) (assums ++ b.flatMap Step.clauses) := by
  have he : allEnab (done ++ b) = allEnab done ++ allEnab b := List.filterMap_append
  have ho : ∀ xs ys, onesOf (xs ++ ys) = onesOf xs ++ onesOf ys := fun _ _ => List.filterMap_append
  refine ⟨?_, fun s T => ?_, ?_, fun t => ?_, fun t => ?_, ?_, fun t => ?_, fun p => ?_, ?_⟩
  · simp only [Before.push, List.reverseAux_eq, List.reverse_append, List.reverse_reverse, h.σ, doneDefs_append,
      bindsOf_append]
  · simp only [Before.push, DefTab.getElem_addAll, h.tab, doneDefs_append, bindsOf_append, List.find?_append]
    cases (bindsOf (doneDefs done)).find? fun e => e.1 == s && e.2.1 == T <;> rfl
  · simp only [Before.push, h.size, doneDefs_append, List.length_append]
  · simp only [Before.push, PairTab.getD_addAll, h.defs, doneDefs_append, List.filter_append, List.map_append]
  · simp only [Before.push, TermTab.contains_addAll, h.targets, he, List.map_append, List.contains_append]
  · simp only [Before.push, List.reverseAux_eq, List.reverse_append, List.reverse_reverse, h.ones, he, ho,
      List.map_append]
  · simp only [Before.push, PairTab.getD_addAll, h.blockers, he, ho, List.filter_append, List.map_append]
  · simp only [Before.push, ConstTab.has_addTerms, h.consts, List.any_append]
  · simp only [Before.push, h.gd, doneGuarded_append]

/-- `Before` for the clauses `assums` and no steps. -/
def Before.of (assums : List Term) : Before := ⟨[], ∅, 0, ∅, ∅, [], ∅, ConstTab.addTerms ∅ assums, []⟩

theorem Before.of_spec (assums : List Term) : (Before.of assums).Of [] assums := by
  refine ⟨rfl, fun s T => ?_, rfl, fun t => ?_, fun t => ?_, rfl, fun t => ?_, fun p => ?_, rfl⟩
  · simp [Before.of, doneDefs, bindsOf]
  · simp [Before.of, doneDefs]
  · simp [Before.of, allEnab]
  · simp [Before.of, allEnab, onesOf]
  · simp only [Before.of, ConstTab.has_addTerms]
    simp [ConstTab.has]

/-- The term `t` with the definitions of the steps before in place (`Paths.norm`). -/
def Before.nm (d : Before) (t : SmtTerm) : SmtTerm := flatT (normTL d.tab.find (Thunk.mk fun _ => d.σ.reverse) 8 t)

/-- What `reachedMerged` reads of the definitions, from `d`. -/
def Before.md (d : Before) : MergeDefs := ⟨d.σ.reverse, fun t => d.defs.getD t [], d.size, d.gd⟩

theorem Before.Of.md_eq {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums)
    (p0 : Paths) (cyc : List SmtTerm) : d.md = (pathsSemP p0 cyc done).mergeDefs := by
  simp only [Before.md, Inox.Bridge.Paths.mergeDefs, Inox.Bridge.Paths.binds, pathsSemP, h.σ, h.size, h.gd]
  congr 1
  funext t
  exact h.defs t

theorem Before.Of.nm_eq {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums) :
    d.nm = fun t => flatT (normT (bindsOf (doneDefs done)) 8 t) := by
  funext t
  refine congrArg flatT ((normTL_eq (fun s T => ?_) 8 t).trans (by rw [Thunk.get, h.σ]))
  rw [DefTab.find, h.tab, Thunk.get, h.σ, substConst]
  cases (bindsOf (doneDefs done)).find? fun e => e.1 == s && e.2.1 == T <;> rfl

/-- `closeK`, where `look` gives the definitions of a constant. -/
def closeKBy (look : SmtTerm → List SmtTerm) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    if K.isEmpty then []
    else K ++ closeKBy look n (K.flatMap fun p => if p.2 then (look p.1).flatMap fun d => lits d true else [])

theorem closeKBy_eq {look : SmtTerm → List SmtTerm} {defs : List (SmtTerm × SmtTerm)}
    (h : ∀ t, look t = (defs.filter fun d => decide (d.1 = t)).map (·.2)) :
    ∀ (n : Nat) (K : List (SmtTerm × Bool)), closeKBy look n K = closeK defs n K
  | 0, _ => rfl
  | n + 1, [] => by rw [closeK_nil]; simp [closeKBy]
  | n + 1, p :: K => by
    simp only [closeK, closeKBy, List.isEmpty_cons, Bool.false_eq_true, ite_false, closeKBy_eq h n, h, List.flatMap_map]

/-- The number of the definitions and of the targets that mean their only blocker, where `cs` are the
targets with a semantic meaning. -/
def Before.fuel (d : Before) (cs : TermTab) : Nat := d.size + d.ones.countP fun c => !cs.contains c

/-- `Paths.under` for the paths of the steps before (`pathsSemP`), where `cs` are the targets with a semantic
meaning and `n` is `Before.fuel`. -/
def Before.under (d : Before) (cs : TermTab) (n : Nat) (g : SmtTerm) : List (SmtTerm × Bool) :=
  let K := closeKBy (fun t => d.defs.getD t [] ++ if cs.contains t then [] else d.blockers.getD t []) n (lits g true)
  K ++ testerUnits K

theorem onesOf_filter (f : SmtTerm → Bool) : ∀ es : List (SmtTerm × List SmtTerm),
    onesOf (es.filter fun q => f q.1) = (onesOf es).filter fun q => f q.1
  | [] => rfl
  | q :: es => by
    have ih := onesOf_filter f es
    unfold onesOf at ih ⊢
    obtain ⟨c, bs⟩ := q
    rw [List.filter_cons, List.filterMap_cons]
    rcases bs with _ | ⟨b, _ | ⟨b', bs⟩⟩ <;> cases hf : f c <;> simp [hf, ih]

theorem Before.Of.under_eq {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums)
    (p0 : Paths) {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t) :
    d.under cs (d.fuel cs) = (pathsSemP p0 cyc done).under := by
  have he : doneEnab cyc done = (allEnab done).filter fun q => !cs.contains q.1 := by
    simp only [allEnab, doneEnab, List.filter_filterMap, hc]
    refine congrArg (List.filterMap · done) (funext fun st => ?_)
    cases st <;> simp only [Option.filter_none]
    simp only [isCyc, Option.filter_some]
    simp
  have ho : (pathsSemP p0 cyc done).ones = (onesOf (allEnab done)).filter fun q => !cs.contains q.1 := by
    show onesOf (doneEnab cyc done) = _
    rw [he, onesOf_filter fun t => !cs.contains t]
  have hn : d.fuel cs = (doneDefs done).length + (pathsSemP p0 cyc done).ones.length := by
    rw [Before.fuel, h.size, ← List.countP_reverse, h.ones, ho, List.countP_map, List.countP_eq_length_filter]
    rfl
  funext g
  unfold Before.under Paths.under
  rw [hn, closeKBy_eq (defs := doneDefs done ++ (pathsSemP p0 cyc done).ones) fun t => ?_]
  · simp only [pathsSemP, List.append_nil]
  · rw [h.defs, h.blockers, ho, List.filter_append, List.map_append, List.filter_filter]
    refine congrArg _ ?_
    cases ht : cs.contains t
    · simp only [Bool.false_eq_true, ite_false]
      refine congrArg (List.map _) (List.filter_congr fun q _ => ?_)
      by_cases hq : q.1 = t
      · simp [hq, ht]
      · simp [hq]
    · refine (List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun q _ => ?_)).symm
      by_cases hq : q.1 = t
      · simp [hq, ht]
      · simp [hq]

/-- The calls that the targets of the steps before start whose guards the literals `K` make true, where `starts` are
the calls by their targets, and `cs` are the targets with a semantic meaning. -/
def Before.held (d : Before) (starts : PairTab) (cs : TermTab) (K : List (SmtTerm × Bool)) :
    List (SmtTerm × SmtTerm) :=
  K.flatMap fun k => if k.2 && (cs.contains k.1 && d.targets.contains k.1) && decide (known K k.1 = some true) then
    (starts.getD k.1 []).map fun c => (k.1, c) else []

theorem mem_of_known {g : SmtTerm} {b : Bool} : ∀ {K : List (SmtTerm × Bool)}, known K g = some b → (g, b) ∈ K
  | [], h => by cases h
  | p :: K, h => by
    unfold known at h
    split at h
    · next hp =>
      obtain rfl := Option.some.inj h
      exact hp ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_known h)

theorem Before.Of.mem_held {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums)
    {cands : List (SmtTerm × SmtTerm)} {starts : PairTab}
    (hs : ∀ t, starts.getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2))
    {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t) (K : List (SmtTerm × Bool))
    (j : SmtTerm × SmtTerm) : j ∈ d.held starts cs K ↔ j ∈ heldCalls K (candsOf cands cyc done) := by
  have ht : ∀ t, t ∈ doneTargets cyc done ↔ (cs.contains t && d.targets.contains t) = true := fun t => by
    rw [hc, h.targets]
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map, allEnab, doneTargets, List.mem_filterMap]
    constructor
    · rintro ⟨st, hst, he⟩
      cases st <;> simp only [reduceCtorEq] at he
      next c bs =>
        split at he
        · next hc' =>
          simp only [Option.some.injEq] at he
          exact ⟨by rw [← he]; simpa [isCyc] using hc', (__eo_to_smt c, bs.map __eo_to_smt), ⟨_, hst, rfl⟩, he⟩
        · cases he
    · rintro ⟨h1, ⟨c, bs⟩, ⟨st, hst, he⟩, rfl⟩
      refine ⟨st, hst, ?_⟩
      cases st <;> simp_all [isCyc]
  simp only [Before.held, heldCalls, candsOf, List.mem_flatMap, List.mem_filter, List.contains_iff_mem, ht]
  constructor
  · rintro ⟨k, -, hj⟩
    split at hj
    · next hk =>
      simp only [Bool.and_eq_true] at hk
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hj
      rw [hs] at hc'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hq, he⟩ := List.mem_filter.mp hq
      rw [show (k.1, q.2) = q by rw [← of_decide_eq_true he]]
      rw [← of_decide_eq_true he] at hk
      exact ⟨⟨hq, by simp [hk.1.2]⟩, hk.2⟩
    · cases hj
  · rintro ⟨⟨hq, hj⟩, hk⟩
    refine ⟨(j.1, true), mem_of_known (of_decide_eq_true hk), ?_⟩
    simp only [hj, hk, Bool.and_self, ite_true]
    refine List.mem_map.mpr ⟨j.2, ?_, rfl⟩
    rw [hs]
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hq, by simp⟩, rfl⟩

/-- Whether the constants of `t` are in the table. -/
def ConstTab.covers (m : ConstTab) (t : SmtTerm) : Bool := (addConsts [] t).all m.has

theorem Before.Of.termsBefore_eq {d : Before} {done : List Step} {assums : List Term}
    (h : d.Of done assums) (ts : List Term) :
    (ts.all fun t => d.consts.covers (__eo_to_smt t)) = termsBefore ts assums := by
  unfold termsBefore ConstTab.covers
  simp only [← h.consts]

/-- `callsBefore`, from the calls `cs` that the target starts and the table of the constants. -/
def callsBeforeT (cs : List SmtTerm) (m : ConstTab) : Bool := cs.all m.covers

theorem Before.Of.callsBefore_eq {d : Before} {done : List Step} {assums : List Term}
    (h : d.Of done assums) (cands : List (SmtTerm × SmtTerm)) (c : Term) :
    callsBeforeT ((cands.filter fun q => decide (q.1 = __eo_to_smt c)).map (·.2)) d.consts =
      callsBefore cands c assums := by
  unfold callsBeforeT callsBefore ConstTab.covers
  simp only [← h.consts, List.all_map, List.all_filter]
  rfl

/-- `semOfBlock`, where `d` is what it asks of the steps before the block, and `starts` are the calls of
`cands` by their targets. -/
def semOfBlockW (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p0 : Paths) (starts : PairTab) (d : Before)
    (cs : TermTab) : Nat → List (Term × List Term) → List (Term × List Term)
  | 0, _ => []
  | n + 1, new =>
    if new.isEmpty then [] else
    let cs' := cs.addAll (new.map fun q => __eo_to_smt q.1)
    let fuel := d.fuel cs'
    let new' := new.filter fun q =>
      enablesSemHeld cr p0 d.gd d.md (d.under cs' fuel) d.nm (d.held starts cs') (starts.getD (__eo_to_smt q.1) []) q.2
    if new'.length == new.length then new else semOfBlockW cr p0 starts d cs n new'

/-- What the check of the meaning of a target asks of the steps before it is what `Before` has. -/
theorem Before.Of.sem_eq {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums)
    (s : CondSrc) {p p0 : Paths} (hp : p.eqs = p0.eqs ∧ p.base = p0.base ∧ p.alls = p0.alls) {cands : List (SmtTerm × SmtTerm)} {starts : PairTab}
    (hs : ∀ t, starts.getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2))
    {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t) (c : Term) (bs : List Term) :
    enablesSemHeld (condReached s p.eqs) p d.gd d.md (d.under cs (d.fuel cs)) d.nm (d.held starts cs) (starts.getD (__eo_to_smt c) []) bs =
      enablesSemBP s p0 cands cyc done c bs := by
  have hn : d.nm = (pathsSemP p0 cyc done).norm := h.nm_eq
  rw [h.under_eq p0 hc, hn, hs, hp.1, h.gd, h.md_eq p0 cyc, enablesSemHeld_paths _ (p' := pathsSemP p0 cyc done) hp.1 hp.2.1 hp.2.2,
    show condReached s p0.eqs = condReached s (pathsSemP p0 cyc done).eqs from rfl,
    show doneGuarded done = (pathsSemP p0 cyc done).gdefs from rfl,
    enablesSemHeld_eq s _ _ (h.mem_held hs hc)]
  exact enablesSemWith_eq s (pathsSemP p0 cyc done) (candsOf cands cyc done) cands c bs

theorem semOfBlockW_eq (s : CondSrc) {p p0 : Paths} (hp : p.eqs = p0.eqs ∧ p.base = p0.base ∧ p.alls = p0.alls)
    {cands : List (SmtTerm × SmtTerm)} {starts : PairTab}
    (hs : ∀ t, starts.getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2))
    {d : Before} {done : List Step} {assums : List Term} (hd : d.Of done assums)
    {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t) :
    ∀ (n : Nat) (new : List (Term × List Term)),
      semOfBlockW (condReached s p.eqs) p starts d cs n new = semOfBlock s p0 cands done cyc n new
  | 0, _ => rfl
  | n + 1, new => by
    unfold semOfBlockW semOfBlock
    split
    · next h => simp [List.isEmpty_iff.mp h]
    have hc' : ∀ t, (cs.addAll (new.map fun q => __eo_to_smt q.1)).contains t =
        (cyc ++ new.map fun q => __eo_to_smt q.1).contains t := fun t => by
      rw [TermTab.contains_addAll, hc, List.contains_append]
    simp only [semOfBlockW_eq s hp hs hd hc n, hd.sem_eq s hp hs hc']

/-- `startsOfBlock`, where `starts` are the calls by their targets, and `consts` the constants before the block. -/
def startsOfBlockW (starts : PairTab) (late : Std.HashSet SmtTerm) (consts : ConstTab) (b : List Step) : List (Term × List Term) :=
  let all := match b with
    | [_] => false
    | _ => true
  b.filterMap fun st => match st with
    | .enables c bs =>
      let cs := starts.getD (__eo_to_smt c) []
      if (all || late.contains (__eo_to_smt c)) && (!cs.isEmpty && callsBeforeT cs consts) then some (c, bs) else none
    | _ => none

/-- `stepsAt`, for what the check asks of the steps, `d` of those before the block `b` and `d'` with it. -/
def Before.at (d d' : Before) (b : List Step) : Before :=
  match b with
  | [_] => d
  | _ => d'

/-- `semTargetsP`, where `d` is what it asks of the steps before the blocks, and `cs` are the targets
`cyc`. -/
def semTargetsW (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p0 : Paths) (starts : PairTab) (late : Std.HashSet SmtTerm) :
    Before → TermTab → List SmtTerm → List (List Step) → List SmtTerm
  | _, _, cyc, [] => cyc
  | d, cs, cyc, b :: bs =>
    let new := startsOfBlockW starts late d.consts b
    -- the steps before are not kept for later where nothing asks of them, so that their tables are extended
    -- in place
    if new.isEmpty then semTargetsW cr p0 starts late (d.push b) cs cyc bs else
    let d' := d.push b
    let more := (semOfBlockW cr p0 starts (d.at d' b) cs (new.length + 1) new).map fun q => __eo_to_smt q.1
    semTargetsW cr p0 starts late d' (cs.addAll more) (more.reverse ++ cyc) bs

theorem Before.Of.at {d : Before} {done : List Step} {assums : List Term} (h : d.Of done assums) (b : List Step) :
    ∃ as, (d.at (d.push b) b).Of (stepsAt done b) as := by
  unfold Before.at stepsAt
  split
  · exact ⟨_, h⟩
  · exact ⟨_, h.push b⟩

theorem semTargetsW_eq (s : CondSrc) {p p0 : Paths} (hp : p.eqs = p0.eqs ∧ p.base = p0.base ∧ p.alls = p0.alls)
    {cands : List (SmtTerm × SmtTerm)} {starts : PairTab}
    (hs : ∀ t, starts.getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2)) (late : Std.HashSet SmtTerm) :
    ∀ (blocks : List (List Step)) {d : Before} {cs : TermTab} {cyc : List SmtTerm} {done : List Step}
      {assums : List Term}, d.Of done assums → (∀ t, cs.contains t = cyc.contains t) →
        (semTargetsW (condReached s p.eqs) p starts late d cs cyc.reverse blocks).reverse = semTargetsP s p0 cands late cyc done assums blocks
  | [], _, _, _, _, _, _, _ => List.reverse_reverse _
  | b :: bs, d, cs, cyc, done, assums, hd, hc => by
    have he : ∀ t, (!(starts.getD t []).isEmpty) = cands.any (·.1 == t) := fun t => by
      rw [hs, Bool.eq_iff_iff]
      simp [List.any_eq_true]
    have hn : startsOfBlockW starts late d.consts b = startsOfBlock cands late assums b := by
      unfold startsOfBlockW startsOfBlock
      simp only [he]
      simp only [hs, hd.callsBefore_eq]
    unfold semTargetsW semTargetsP
    simp only [hn, ← List.reverse_append]
    have next : ∀ more, (semTargetsW (condReached s p.eqs) p starts late (d.push b) (cs.addAll more)
        (cyc ++ more).reverse bs).reverse =
          semTargetsP s p0 cands late (cyc ++ more) (done ++ b) (assums ++ b.flatMap Step.clauses) bs := fun more =>
      semTargetsW_eq s hp hs late bs (hd.push b) fun t => by rw [TermTab.contains_addAll, hc, List.contains_append]
    generalize startsOfBlock cands late assums b = new
    split
    · next h =>
      rw [List.isEmpty_iff.1 h]
      simp only [semOfBlock, List.filter_nil, beq_self_eq_true, ite_true, List.map_nil, List.append_nil]
      exact semTargetsW_eq s hp hs late bs (hd.push b) hc
    · simp only [next, semOfBlockW_eq s hp hs (hd.at b).choose_spec hc]

theorem startTab_eq (cands : List (SmtTerm × SmtTerm)) (t : SmtTerm) :
    (PairTab.addAll ∅ cands).getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2) := by
  simp [PairTab.getD_addAll]

/-- `semTargetsP` of the blocks after the base clauses, reading each step once. -/
def semTargetsOf (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (cands : List (SmtTerm × SmtTerm)) (late : Std.HashSet SmtTerm) (base : List Term)
    (blocks : List (List Step)) : List SmtTerm :=
  (semTargetsW cr p (PairTab.addAll ∅ cands) late (Before.of base) ∅ [] blocks).reverse

theorem semTargetsOf_eq (s : CondSrc) {p p0 : Paths} (hp : p.eqs = p0.eqs ∧ p.base = p0.base ∧ p.alls = p0.alls)
    (cands : List (SmtTerm × SmtTerm)) (late : Std.HashSet SmtTerm) (base : List Term) (blocks : List (List Step)) :
    semTargetsOf (condReached s p.eqs) p cands late base blocks = semTargetsP s p0 cands late [] [] base blocks :=
  semTargetsW_eq s hp (startTab_eq cands) late blocks (Before.of_spec base) (cyc := []) fun t => by simp

/-- The symbol that the call `t` applies. -/
def headTerm : Term → Term
  | .Apply f _ => headTerm f
  | t => t

/-- The equation of each function symbol with itself, for those of the calls that the targets of `r`
start. -/
def symEqs (r : TermSteps) : List Term :=
  ((r.starts.map fun q => headTerm q.2).eraseDups.filter fun h => match __eo_to_smt h with
    | .UConst _ _ => true
    | _ => false).map fun h => Extend.mkEq h h

/-- The constants of `t`. -/
def termConsts : Term → List Term
  | .Apply f x => termConsts f ++ termConsts x
  | t@(.UConst _ _) => [t]
  | _ => []

/-- The equation of each constant that the steps of `r` mention with itself, for those that no step
introduces, once each: such as the local symbols of the instances of templates, which their
definitions fix rather than steps. -/
def constEqs (r : TermSteps) : List Term :=
  let own := introducedNames r.fresh
  ((r.fresh.flatMap fun st => st.parts.flatMap termConsts).foldl
    (fun (acc : List Term × Std.HashSet SmtEval.native_String) h => match __eo_to_smt h with
      | .UConst s _ => if own.contains s || acc.2.contains s then acc else (acc.1 ++ [h], acc.2.insert s)
      | _ => acc) ([], {})).1.map fun h => Extend.mkEq h h

/-- The clauses that the check of the intended model starts from: the base clauses, and trivial ones
that mention the function symbols of the calls that the targets start (`symEqs`), which no step
defines, and the other constants that the steps mention (`constEqs`). A call can thus start before
any clause is about its function, as that of a function which only the body of another one calls,
and a blocker can mention a constant that only an instance of a template defines. -/
def modelBase (r : TermSteps) : List Term := r.base ++ symEqs r ++ constEqs r

/-- The targets of the `Enables` steps of `r` that hold, in the intended model, exactly where the
calls of the instances that they start give values. The others mean that one of their blockers
holds. -/
def semTargets (r : TermSteps) : List SmtTerm :=
  semTargetsP (condSrcOf r) (pathsOf r) (startCands r) (lateTargets r) [] [] (modelBase r) (blocksOf r.fresh)

/-- `semTargets`, reading each step once (`semTargetsOf`). -/
def semTargetsOnce (r : TermSteps) : List SmtTerm :=
  let p := pathsEv r
  let t := CondTab.of (condSrcOf r) p.eqs
  semTargetsOf (condReachedT t) p (startCands r) (lateTargets r) (modelBase r) (blocksOf r.fresh)

@[csimp] theorem semTargets_eq_once : @semTargets = @semTargetsOnce :=
  funext fun r => by
    simp only [semTargetsOnce, condReachedT_eq]
    exact (semTargetsOf_eq _ (p := pathsEv r) (p0 := pathsOf r) ⟨rfl, rfl, rfl⟩ _ _ _ _).symm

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
  let p0 := pathsEv r
  let p := pathsSemP p0 (semTargetsOf (condReachedT (.of (condSrcOf r) p0.eqs)) p0 (startCands r) (lateTargets r) (modelBase r) (blocksOf r.fresh)) r.fresh
  { p with enab := p.enab ++ commonEnab p.enab, K0 := r.baseLits }

@[csimp] theorem pathsI_eq_once : @pathsI = @pathsIOnce := by
  funext r
  simp only [pathsIOnce, condReachedT_eq, semTargetsOf_eq (condSrcOf r) (p := pathsEv r) (p0 := pathsOf r) ⟨rfl, rfl, rfl⟩]
  rfl

/-- The starts of the instances with the calls that they start, of the targets that mean that
these calls give values. -/
def startsI (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  candsOf (startCands r) (semTargets r) r.fresh

/-- The calls `J`, and those that the targets of the steps `sts` start which mean that one of their blockers holds, where
`chk` accepts the step given the calls before: where each blocker of the target comes to the calls. -/
def laterStarts (chk : List (SmtTerm × SmtTerm) → Term → List Term → Bool) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) : List Step → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | [], J => J
  | .enables c bs :: sts, J =>
    let new := (cands.filter fun q => decide (q.1 = __eo_to_smt c)).filter fun q => !J.contains q
    laterStarts chk cands cyc sts
      (if !new.isEmpty && !bs.isEmpty && !isCyc cyc c && chk J c bs then new ++ J else J)
  | _ :: sts, J => laterStarts chk cands cyc sts J

/-- The calls that give values in the intended models where their guards hold, given the calls `J`: those that evaluation
goes through, or that give values whatever their arguments (`guardedCallsOn`), and those that the other targets start, where
each blocker of the target comes to them by any case of what it says (`laterStarts`), such as a call that several
branches of the program share. -/
def callsFrom (chk : List (SmtTerm × SmtTerm) → Term → List Term → Bool) (r : TermSteps) (p : Paths)
    (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let J1 := guardedCallsOn r p J
  let J2 := laterStarts chk cands cyc r.fresh J1
  if J2.length = J1.length then J1 else guardedCallsOn r p J2

/-- The calls that give values in the intended models where their guards hold (`callsFrom`), given those that the
starts give values to. -/
def callsI (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  callsFrom (fun J c bs => enablesSemBQ (condSrcOf r) (pathsI r) J (startCands r) c bs) r (pathsI r) (startCands r)
    (semTargets r) (startsI r)

/-- `callsI`, reading the paths of the certificate once. -/
def callsIOnce (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  let p0 := pathsEv r
  let cs := startCands r
  let cr := condReachedT (.of (condSrcOf r) p0.eqs)
  let ts := semTargetsOf cr p0 cs (lateTargets r) (modelBase r) (blocksOf r.fresh)
  let p := pathsSemP p0 ts r.fresh
  let p := { p with enab := p.enab ++ commonEnab p.enab, K0 := r.baseLits }
  let σ := p.binds
  callsFrom (fun J c bs =>
      let c' := __eo_to_smt c
      enablesSemHeld cr p p.gdefs p.mergeDefs p.under (fun t => flatT (normT σ 8 t)) (heldCalls · J)
        ((cs.filter fun q => decide (q.1 = c')).map (·.2)) bs)
    r p cs ts (candsOf cs ts r.fresh)

@[csimp] theorem callsI_eq_once : @callsI = @callsIOnce := by
  funext r
  simp only [callsIOnce, condReachedT_eq, semTargetsOf_eq (condSrcOf r) (p := pathsEv r) (p0 := pathsOf r) ⟨rfl, rfl, rfl⟩]
  unfold callsI
  simp only [enablesSemBQ_eq_once]
  rfl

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

/-- `enablesOkB`, where `d` is what it asks of the steps before, whose `Before.fuel` is `n`, and `m` are the
constants of the clauses before the step. -/
def enablesOkW (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (starts : PairTab) (cs : TermTab) (d : Before) (n : Thunk Nat)
    (m : ConstTab) : Step → Bool
  | .enables c bs => !bs.isEmpty && (let c' := __eo_to_smt c
      !cs.contains c' || (let us := starts.getD c' []
        callsBeforeT us m && enablesSemHeld cr p d.gd d.md (d.under cs n.get) d.nm (d.held starts cs) us bs))
  | _ => true

theorem enablesOkW_eq (s : CondSrc) {p p0 : Paths} (hp : p.eqs = p0.eqs ∧ p.base = p0.base ∧ p.alls = p0.alls)
    {cands : List (SmtTerm × SmtTerm)} {starts : PairTab}
    (hs : ∀ t, starts.getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2))
    {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t)
    {d d' : Before} {done done' : List Step} {assums assums' : List Term} (hd : d.Of done assums')
    (hd' : d'.Of done' assums) :
    enablesOkW (condReached s p.eqs) p starts cs d (Thunk.mk fun _ => d.fuel cs) d'.consts =
      enablesOkB s p0 cands cyc done assums := by
  funext st
  cases st
  case enables c bs =>
    simp only [enablesOkW, enablesOkB, Thunk.get, hd.sem_eq s hp hs hc, isCyc, hc]
    rw [hs, hd'.callsBefore_eq]
  all_goals rfl

/-- `blockersBefore`, from tables. -/
def blockersBeforeT (cs : TermTab) (m : ConstTab) : Step → Bool
  | .enables c bs => cs.contains (__eo_to_smt c) || bs.all fun t => m.covers (__eo_to_smt t)
  | _ => true

theorem blockersBeforeT_eq {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t)
    {d : Before} {done : List Step} {assums : List Term} (hd : d.Of done assums) (st : Step) :
    blockersBeforeT cs d.consts st = blockersBefore cyc assums st := by
  cases st <;> simp only [blockersBeforeT, blockersBefore, hc, hd.termsBefore_eq, isCyc]

/-- `blocksOkB`, where `d` is what it asks of the steps before the blocks. -/
def blocksOkW (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (starts : PairTab) (cs : TermTab) :
    Before → Std.HashSet native_String → List (List Step) → Bool
  | _, _, [] => true
  | d, names, b :: bs =>
    let one := match b with
      | [st] => freshB st names &&
        enablesOkW cr p starts cs d (Thunk.mk fun _ => d.fuel cs) d.consts st && blockersBeforeT cs d.consts st
      | _ => false
    if one then blocksOkW cr p starts cs (d.push b) (addClauseNames names (b.flatMap Step.clauses)) bs else
    let m := d.consts
    let d' := d.push b
    (blockFreshB (fun c => cs.contains (__eo_to_smt c)) b names &&
      b.all (enablesOkW cr p starts cs d' (Thunk.mk fun _ => d'.fuel cs) m)) &&
    blocksOkW cr p starts cs d' (addClauseNames names (b.flatMap Step.clauses)) bs

theorem blocksOkW_eq (s : CondSrc) {p p0 : Paths} (hp : p.eqs = p0.eqs ∧ p.base = p0.base ∧ p.alls = p0.alls)
    {cands : List (SmtTerm × SmtTerm)} {starts : PairTab}
    (hs : ∀ t, starts.getD t [] = (cands.filter fun q => decide (q.1 = t)).map (·.2))
    {cs : TermTab} {cyc : List SmtTerm} (hc : ∀ t, cs.contains t = cyc.contains t) :
    ∀ (blocks : List (List Step)) (names : Std.HashSet native_String) {d : Before} {done : List Step}
      {assums : List Term}, d.Of done assums →
        blocksOkW (condReached s p.eqs) p starts cs d names blocks = blocksOkB s p0 cands cyc names done assums blocks
  | [], _, _, _, _, _ => rfl
  | b :: bs, names, d, done, assums, hd => by
    have hf : (fun c => cs.contains (__eo_to_smt c)) = isCyc cyc := funext fun c => hc _
    unfold blocksOkW blocksOkB
    simp only [hf, blocksOkW_eq s hp hs hc bs _ (hd.push b), enablesOkW_eq s hp hs hc hd hd,
      enablesOkW_eq s hp hs hc (hd.push b) hd, blockersBeforeT_eq hc hd]
    split
    · split
      · next h => rw [h, Bool.true_or, Bool.true_and]
      · next h => rw [Bool.not_eq_true] at h; rw [h, Bool.false_or]
    · simp only [Bool.false_eq_true, ite_false, Bool.false_or]

/-- The check of the intended model: the targets of the `Enables` steps are distinct, and the steps
can follow the base clauses, in blocks, with the meanings of their targets (`semTargets`). -/
def intendedCheck (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup &&
    blocksOkB (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) (addClauseNames {} (modelBase r)) [] (modelBase r)
      (blocksOf r.fresh)

/-- `intendedCheck`, reading each step once. -/
def intendedCheckOnce (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup &&
    let s := condSrcOf r
    let p := pathsEv r
    let t := CondTab.of s p.eqs
    let cands := startCands r
    let base := modelBase r
    let blocks := blocksOf r.fresh
    blocksOkW (condReachedT t) p (PairTab.addAll ∅ cands) (TermTab.addAll ∅ (semTargetsOf (condReachedT t) p cands (lateTargets r) base blocks)) (Before.of base)
      (addClauseNames {} base) blocks

@[csimp] theorem intendedCheck_eq_once : @intendedCheck = @intendedCheckOnce := by
  funext r
  have hp : (pathsEv r).eqs = (pathsOf r).eqs ∧ (pathsEv r).base = (pathsOf r).base ∧
      (pathsEv r).alls = (pathsOf r).alls := ⟨rfl, rfl, rfl⟩
  simp only [intendedCheckOnce, condReachedT_eq, semTargetsOf_eq _ hp]
  rw [blocksOkW_eq _ hp (startTab_eq _) (TermTab.contains_ofList _) _ _ (Before.of_spec (modelBase r))]
  rfl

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

/-- The strata of `stratifyFrom` have the steps of the strata before and of the steps left. -/
theorem mem_stratifyFrom {sem : Term → Bool} :
    ∀ (n : Nat) (names : Std.HashSet native_String) (rem : List Step) (acc out : List BlockStratum),
      stratifyFrom sem names n rem acc = some out → ∀ st,
        st ∈ out.flatMap BlockStratum.steps ↔ st ∈ acc.reverse.flatMap BlockStratum.steps ∨ st ∈ rem
  | 0, names, [], acc, out, h, st => by
    simp only [stratifyFrom, Option.some.injEq] at h
    subst h
    simp
  | 0, _, _ :: _, _, _, h, _ => by simp [stratifyFrom] at h
  | n + 1, _, [], acc, out, h, st => by
    simp only [stratifyFrom, Option.some.injEq] at h
    subst h
    simp
  | n + 1, names, x :: xs, acc, out, h, st => by
    unfold stratifyFrom at h
    dsimp only at h
    split at h
    · next i hi =>
      split at h
      · next y hy =>
        rw [mem_stratifyFrom n _ _ _ out h st]
        have hm : ∀ z, z ∈ x :: xs ↔ z ∈ (x :: xs).eraseIdx i ∨ z = y := by
          intro z
          rw [List.mem_iff_getElem?, List.mem_eraseIdx_iff_getElem?]
          constructor
          · rintro ⟨j, hj⟩
            by_cases hji : j = i
            · subst hji; rw [hy] at hj; exact .inr (Option.some.inj hj).symm
            · exact .inl ⟨j, hji, hj⟩
          · rintro (⟨j, -, hj⟩ | rfl)
            · exact ⟨j, hj⟩
            · exact ⟨i, hy⟩
        simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          BlockStratum.steps, List.mem_append, List.mem_singleton, List.append_nil, hm st]
        tauto
      · cases h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp [BlockStratum.steps]
      · split at h
        · rw [mem_stratifyFrom n _ _ _ out h st]
          simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            BlockStratum.steps, List.mem_append, List.append_nil, List.mem_filter]
          cases hc : cycleStepConst st <;>
            simp only [Option.isSome_none, Option.isSome_some, Option.isNone_none, Option.isNone_some,
              and_true, and_false, or_false, Bool.false_eq_true]
        · cases h

theorem mem_stratifyBlock {sem : Term → Bool} {block : List Step} {names : Std.HashSet native_String}
    {strata : List BlockStratum} (h : stratifyBlock sem block names = some strata) (st : Step) :
    st ∈ strata.flatMap BlockStratum.steps ↔ st ∈ block := by
  rw [mem_stratifyFrom _ _ _ _ _ h st]
  simp

/-- Whether the `Enables` steps of each `.bool` stratum mean what the check asks, with the steps
`done` and the clauses `assums` before the stratum, and the steps of the stratum done: the reach of a
stratum's calls can't count on the values of the strata after it, which aren't given yet. -/
def strataEnablesOkB (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List Step → List Term → List BlockStratum → Bool
  | _, _, [] => true
  | done, assums, .val st :: rest => strataEnablesOkB s p0 cands cyc (done ++ [st]) (assums ++ st.clauses) rest
  | done, assums, .bool sts :: rest =>
    sts.all (enablesOkB s p0 cands cyc (done ++ sts) assums) &&
      strataEnablesOkB s p0 cands cyc (done ++ sts) (assums ++ sts.flatMap Step.clauses) rest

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
          strataEnablesOkB s p0 cands cyc done assums strata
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
      (addClauseNames {} (modelBase r)) [] (modelBase r) (blocksOf r.fresh)

/-- Every certificate accepted by `intendedCheck` is also accepted by `intendedCheckExt`. -/
theorem intendedCheck_imp_intendedCheckExt {r : TermSteps} (h : intendedCheck r = true) :
    intendedCheckExt r = true := by
  simp only [intendedCheck, intendedCheckExt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, blocksOkB_imp_valBlocksOkB _ _ _ _ _ _ _ _ h.2⟩

/-- `intendedCheck`, and `intendedCheckExt` where it fails: the first reads each step once, and
the second also accepts blocks of definitions of values and Booleans in strata. -/
def intendedCheckAny (r : TermSteps) : Bool := intendedCheck r || intendedCheckExt r

theorem intendedCheckExt_of_any {r : TermSteps} (h : intendedCheckAny r = true) :
    intendedCheckExt r = true := by
  unfold intendedCheckAny at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact intendedCheck_imp_intendedCheckExt h
  · exact h

end Inox.Rules
