/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Typed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

/-!
# Every clause of an instance of a template, by its role, is covered

An `Instance` (or `Unfold`) rule's clauses are its template's clauses at the rule's values. The
template generator (`TemplateGenerator.mkExprClauses`, `mkTypeClauses`) tags each with its role,
and the `where` of the template gives each local symbol its meaning. The check of the clauses of
the instances (`Sources.sourceFacts`, `verifyS`) substitutes the meanings (`subst2 σ`) and
decides the result under the literals that the base clauses make known.

`Shape K φ` is the shapes that a substituted clause has, by role, over any terms and types:

* `self`: an equality of a term with itself, what a definition `(= v e)` becomes where the
  meaning of `v` is `e` (`definition`, `last`, `equation`, `then`/`else`, the paths, the blocker
  of a merged call, `quotient-equality`);
* `sameRed`: an equality whose sides reduce to the same term under `K`, a definition whose
  meaning is its right side up to the reduction, such as a `failure` literal
  `(= (and b (not c)) (not c))` under `b`, or an `and`/`or` result with its literals;
* `known`, `reduced`: a conclusion that the literals make known true, or that reduces to true
  (`failure-path` `(=> fail b)`, `holds`, `short-circuit`, `typing-by-truth` where the typing's
  meaning is decided, `assumption`);
* `guarded`: a clause `(=> p q)`, the guard of each role, whose conclusion has a shape under the
  literals that each operand of `p` makes known, or whose operand reduces to false.

`verifyS_shape` proves that `verifyS` accepts every shape, and `coveredITX_instance` that the
coverage of the facts (`Rules.coveredITX`) accepts every clause of an instance whose substitution
has a shape. `Role` names the clauses of the generator by role, with the meanings of their
symbols, and `Role.shape` proves that each has its shape, with the premises that it needs, which
are the named gaps below.

Named gaps:

* `GapUnknown K ts`: the literals give no value to the compound terms `ts` that the reduction goes
  through. Where a literal gives one its value it agrees with the reduction in the certificates,
  but `red` doesn't check that.
* `GapSubstStable σ D`: putting the meanings in place in a meaning changes nothing more, as
  `subst2` puts them in place twice.
* The premises `__smtx_typeof _ = .Bool` of the roles: the clauses and their reductions are
  Boolean, as Logos types them.
* The literals of the guards (`Lits`): each operand of a guard that doesn't reduce to false makes
  its blocker, or the meaning that the role needs, known true.

The roles whose clauses don't hold of the meanings alone are covered by other lemmas of
`Rules.coveredITX`, not by the check of the instances, and the four `Instance` facts of the corpus
that nothing covers are of them:

* `forall body`, the instances of the quantifiers of the query (`Paths.instQuery`,
  `Paths.orFailQuery`): an instance at the element of an `Outside` rule of a quantifier over the
  reals, which `qNoReal` refuses (quantified-collection-instances, certificate 6); an instance at
  the result of a call, not at a variable of the query or a ground term, of a body that may fail
  (quantifiers-with-failing-instances, certificate 3); an instance whose domain is a refined call
  (path-refined-call-in-a-quantifier-domain, certificate 1); an instance of a quantifier over
  function values of a type with a refined domain whose body calls a function of the input that
  applies its parameter (function-quantifiers, certificate n2, `(forall k (> (ap k) x))` with
  `ap h = (@ h bag.empty)`, instantiated at `f`). The query reads the quantifier as
  `forall k:Int, typing k → ap k > x`, and its term is the quantifier's, but `qSafeB` refuses it:
  the graph answers `ap` by the closure that calls it (`giGraph`), which has values only at the
  codes of function values that Inox types (where functions are total, these terminate at
  arguments of the refined domain, such as the empty bag), and not at the codes of the other
  type-checked closures, which the link doesn't type at the erased type (`Link.clTyped` is false
  there), so `ap` is not marked safe (`safeFree`, `AnswersNS` asks for all arguments). Its calls
  are safe only where the typing guard of the quantifier holds. Covering it would take a safety
  check of the Bridge (`safeE`) that accepts the calls of a function marked safe at typed
  arguments under the facts that its guard makes known (the typing of the codes), with the
  semantic premise that such functions have values at arguments whose typing holds, and the link
  model proving that premise for `giGraph` from `TotalFns`, the typing of the codes and a check
  that the body applies its function parameters only to ground arguments of their refined
  domains. With `ap` forced safe in the interpreter, all 7 facts of n2 are covered.
* the `Holds` clause `(=> pathVar inst)` that `QuantificationTemplates.instantiateQuantification`
  returns where a positive quantifier's structure is subsumed by one instantiated before, `inst`
  being that quantifier's literal, printed among the clauses of the enclosing `Instance` or
  `Unfold` rule: its meaning is a quantifier, which has a binder, and it holds where the two
  quantifiers have the same meaning. No certificate of the corpus has one.
* `refinement`, `result-typing`, `assumed-refinement` of an uninterpreted call: its result's
  refinement, which the refinements `Rf` give (path-refined-call-in-a-quantifier-domain,
  certificate 1, `(=> rp!0 (and uc!0 (not (= lt!1 0))))`).
* `type-adttype guarded`, where a `Define` rule unrolls the typing of a field under the guard, so
  that the definition of the field's typing as the call of its typing function is no step, and
  the meaning of the typing of the value, the conjunction of these calls, is compared with the
  unrolled symbols (ADTInvariants1.scala-0, `(=> b!0 (= e!1 (and tp!0 tp!1)))`). It holds where
  each call is its unrolling, which the typings of the typing unrolling state (`typedFn`).
-/

@[expose] public section

namespace Inox.Rules.Coverage

set_option linter.internalConstructors false

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## The reduction under known literals -/

/-- The literals that the operand `p` of a guard makes known, with `K`, as `verifyUnder` reads
them. -/
def under (K : List (SmtTerm × Bool)) (p : SmtTerm) : List (SmtTerm × Bool) :=
  withUnits (lits (red K p) true ++ lits p true ++ K)

/-- The operands of a disjunction, through its nested `or`s, that `verifyUnder` reads one by
one. -/
def orLeaves : SmtTerm → List SmtTerm
  | .or p1 p2 => orLeaves p1 ++ orLeaves p2
  | p => [p]

theorem verifyUnder_eq (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool))
    (p : SmtTerm) :
    verifyUnder k K p = match p with
      | .or p1 p2 => verifyUnder k K p1 && verifyUnder k K p2
      | p => (decide (red K p = .Boolean false) || k (under K p)) := by
  cases p <;> rfl

theorem orLeaves_eq (p : SmtTerm) :
    orLeaves p = match p with
      | .or p1 p2 => orLeaves p1 ++ orLeaves p2
      | p => [p] := by
  cases p <;> rfl

/-- `verifyUnder` holds where each operand of the guard is false or makes `k` hold. -/
theorem verifyUnder_of_leaves {k : List (SmtTerm × Bool) → Bool} {K : List (SmtTerm × Bool)}
    (p : SmtTerm) (h : ∀ l ∈ orLeaves p, red K l = .Boolean false ∨ k (under K l) = true) :
    verifyUnder k K p = true := by
  rw [verifyUnder_eq]
  rw [orLeaves_eq] at h
  split
  · next p1 p2 =>
    simp only [List.mem_append] at h
    rw [Bool.and_eq_true]
    exact ⟨verifyUnder_of_leaves p1 fun l hl => h l (Or.inl hl),
      verifyUnder_of_leaves p2 fun l hl => h l (Or.inr hl)⟩
  · next p hp =>
    split at h
    · next p1 p2 => exact absurd rfl (hp p1 p2)
    · simp only [List.mem_singleton, forall_eq] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact h
termination_by sizeOf p

/-- A term that the literals give a value reduces to it. -/
theorem red_of_known {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (h : Inox.known K t = some b) : red K t = .Boolean b := by
  unfold red
  split <;> simp only [lookupOr, h]

/-- An equality of a term with itself reduces to true, unless the literals make it false. -/
theorem red_eq_self {K : List (SmtTerm × Bool)} {x : SmtTerm}
    (h : Inox.known K (.eq x x) = none) : red K (.eq x x) = .Boolean true := by
  simp only [red, lookupOr, h, eqR, ite_true]

/-- An equality whose sides reduce to the same term reduces to true, unless the literals give it a
value. -/
theorem red_eq_same {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : Inox.known K (.eq x y) = none) (hxy : red K x = red K y) : red K (.eq x y) = .Boolean true := by
  simp only [red, lookupOr, h, eqR, hxy, ite_true]

/-! ## What `verifyS` accepts -/

section Verify
variable {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)}

open Inox.Sources

theorem verifyS_eq (K : List (SmtTerm × Bool)) (φ : SmtTerm) :
    verifyS eqs starts K φ = match φ with
      | .imp p q => (decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
          verifyUnder (fun K' => verifyS eqs starts K' q) K p)
      | φ => (decide (red K φ = .Boolean true) || eqInstS eqs starts K φ || congEq K φ ||
          setSplit K φ || Inox.clash K) := by
  cases φ <;> rfl

/-- A term that is no implication, and reduces to true, is accepted. -/
theorem verifyS_of_red {K : List (SmtTerm × Bool)} {φ : SmtTerm}
    (hφ : ∀ a b, φ ≠ .imp a b) (h : red K φ = .Boolean true) :
    verifyS eqs starts K φ = true := by
  rw [verifyS_eq]
  split
  · next a b => exact absurd rfl (hφ a b)
  · simp [h]

/-- The literals clash where they make an equality of a term with itself false. -/
theorem clash_of_eq_self_false {K : List (SmtTerm × Bool)} {x : SmtTerm}
    (h : Inox.known K (.eq x x) = some false) : Inox.clash K = true := by
  simp only [Inox.clash, List.any_eq_true, decide_eq_true_eq]
  refine ⟨(.eq x x, false), known_mem h, ?_⟩
  simp only [red, lookupOr, Inox.known, eqR, ite_true, Bool.not_false]

/-- An equality of a term with itself is accepted, whatever the literals. -/
theorem verifyS_eq_self (K : List (SmtTerm × Bool)) (x : SmtTerm) :
    verifyS eqs starts K (.eq x x) = true := by
  rw [verifyS_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  cases hk : Inox.known K (.eq x x) with
  | none => exact Or.inl (Or.inl (Or.inl (Or.inl (red_eq_self hk))))
  | some b =>
    cases b with
    | true => exact Or.inl (Or.inl (Or.inl (Or.inl (red_of_known hk))))
    | false => exact Or.inr (clash_of_eq_self_false hk)

/-- An implication is accepted where its sides are Boolean and, under the literals that each
operand of its guard that doesn't reduce to false makes known, its conclusion is. -/
theorem verifyS_imp {K : List (SmtTerm × Bool)} {p q : SmtTerm}
    (hp : __smtx_typeof p = .Bool) (hq : __smtx_typeof q = .Bool)
    (h : ∀ l ∈ orLeaves p, red K l ≠ .Boolean false → verifyS eqs starts (under K l) q = true) :
    verifyS eqs starts K (.imp p q) = true := by
  rw [verifyS_eq]
  simp only [hp, hq, decide_true, Bool.true_and]
  refine verifyUnder_of_leaves p fun l hl => ?_
  by_cases hf : red K l = .Boolean false
  · exact Or.inl hf
  · exact Or.inr (h l hl hf)

end Verify

/-! ## The shapes of the substituted clauses -/

/-- The shapes that a clause of an instance has once the meanings of its symbols are in place,
under the literals `K`. -/
inductive Shape : List (SmtTerm × Bool) → SmtTerm → Prop
  /-- a definition whose meaning is its right side: `(= e e)` -/
  | self {K : List (SmtTerm × Bool)} {x : SmtTerm} : Shape K (.eq x x)
  /-- a term, not an implication, that reduces to true under the literals -/
  | reduced {K : List (SmtTerm × Bool)} {φ : SmtTerm} :
      (∀ a b, φ ≠ .imp a b) → red K φ = .Boolean true → Shape K φ
  /-- a guarded clause `(=> p q)`, whose conclusion has a shape under the literals that each
  operand of the guard makes known, unless it reduces to false -/
  | guarded {K : List (SmtTerm × Bool)} {p q : SmtTerm} :
      __smtx_typeof p = .Bool → __smtx_typeof q = .Bool →
      (∀ l ∈ orLeaves p, red K l ≠ .Boolean false → Shape (under K l) q) → Shape K (.imp p q)

/-- A conclusion that the literals make known true. -/
theorem Shape.known {K : List (SmtTerm × Bool)} {φ : SmtTerm} (hφ : ∀ a b, φ ≠ .imp a b)
    (h : Inox.known K φ = some true) : Shape K φ :=
  .reduced hφ (red_of_known h)

/-- The literals give no value to the terms `ts`. -/
def GapUnknown (K : List (SmtTerm × Bool)) (ts : List SmtTerm) : Prop :=
  ∀ t ∈ ts, Inox.known K t = none

/-- An equality whose sides reduce to the same term. -/
theorem Shape.sameRed {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : GapUnknown K [.eq x y]) (hxy : red K x = red K y) : Shape K (.eq x y) :=
  .reduced (fun _ _ h => by cases h) (red_eq_same (hu _ (List.mem_singleton_self _)) hxy)

/-- `verifyS` accepts every shape. -/
theorem verifyS_shape {eqs : List Equation} {starts : List (SmtTerm × SmtTerm)} :
    ∀ {K : List (SmtTerm × Bool)} {φ : SmtTerm}, Shape K φ → Inox.Sources.verifyS eqs starts K φ = true
  | K, _, .self => verifyS_eq_self K _
  | _, _, .reduced hφ h => verifyS_of_red hφ h
  | _, _, .guarded hp hq h => verifyS_imp hp hq fun l hl hf => verifyS_shape (h l hl hf)

/-! ## The coverage of the clauses of the instances -/

/-- The meanings that the check puts in place in the clauses of the instance with the definitions
`defs` (`Sources.sourceFacts`). -/
def instSubst (r : TermSteps) (defs : List Term) :
    List (SmtEval.native_String × SmtType × SmtTerm) :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  ((defs ++ r.typingCalls).filter ctx.contains).filterMap defBinding

/-- The clause `c` of an instance that the check of the instances accepts is covered, over any
refinements, typing mode and extra clauses. -/
theorem coveredITX_of_srcClause {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs)
    (hs : Inox.Sources.srcClauseB (Inox.Bridge.funEqs r)
      (Inox.Sources.semStarts (Inox.Rules.startsI r) (instSubst r defs)) r.baseLits
      (instSubst r defs) c = true) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  have hmem : c ∈ Inox.Sources.sourceFacts r := by
    unfold Inox.Sources.sourceFacts
    exact List.mem_flatMap.mpr ⟨(defs, cs), hi, List.mem_filter.mpr ⟨hc, hs⟩⟩
  simp only [Inox.Rules.coveredITX, Bool.or_eq_true]
  exact Or.inl (Or.inl (List.contains_iff_mem.mpr hmem))

/-- **Every clause of an instance whose substitution has a shape is covered**: the clause `c` of
the instance with the definitions `defs`, with no binder before and after the meanings are in
place, whose substitution has a shape under the base literals. -/
theorem coveredITX_instance {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    (hshape : Shape r.baseLits (subst2 (instSubst r defs) (__eo_to_smt c))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_of_srcClause hi hc (by
    simp only [Inox.Sources.srcClauseB, hb, Bool.true_and]
    exact verifyS_shape hshape)

/-! ## Reductions of the shapes of the roles -/

theorem red_true {K : List (SmtTerm × Bool)} (h : Inox.known K (.Boolean true) ≠ some false) :
    red K (.Boolean true) = .Boolean true := by
  cases hk : Inox.known K (.Boolean true) with
  | none => simp only [red, lookupOr, hk, cmpR]
  | some b =>
    cases b with
    | true => exact red_of_known hk
    | false => exact absurd hk h

theorem andR_true_left {y : SmtTerm} (hy : __smtx_typeof y = .Bool) :
    andR (.Boolean true) y = y := by
  unfold andR
  by_cases h : y = .Boolean false
  · subst h; simp [__smtx_typeof]
  · simp [h, hy]

theorem andR_true_right {x : SmtTerm} (hx : __smtx_typeof x = .Bool) :
    andR x (.Boolean true) = x := by
  unfold andR
  by_cases h1 : x = .Boolean false
  · subst h1; simp [__smtx_typeof]
  by_cases h2 : x = .Boolean true
  · subst h2; simp [__smtx_typeof]
  · simp [h1, h2, hx]

/-- A conjunction whose left side reduces to true reduces as its right side. -/
theorem red_and_true_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.and x y) = none) (hx : red K x = .Boolean true)
    (hy : __smtx_typeof (red K y) = .Bool) : red K (.and x y) = red K y := by
  simp only [red, lookupOr, hu, hx, andR_true_left hy]

/-- A conjunction whose right side reduces to true reduces as its left side. -/
theorem red_and_true_right {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hu : Inox.known K (.and x y) = none) (hy : red K y = .Boolean true)
    (hx : __smtx_typeof (red K x) = .Bool) : red K (.and x y) = red K x := by
  simp only [red, lookupOr, hu, hy, andR_true_right hx]

/-- A negation of a term that reduces to true reduces to false. -/
theorem red_not_of_true {K : List (SmtTerm × Bool)} {x : SmtTerm}
    (hu : Inox.known K (.not x) = none) (hx : red K x = .Boolean true) :
    red K (.not x) = .Boolean false := by
  simp only [red, lookupOr, hu, hx]; rfl

/-- A conditional whose condition reduces to true reduces as its then branch. -/
theorem red_ite_true {K : List (SmtTerm × Bool)} {c a b : SmtTerm}
    (hu : Inox.known K (.ite c a b) = none) (hc : red K c = .Boolean true) :
    red K (.ite c a b) = red K a := by
  simp only [red, lookupOr, hu, hc]

/-- A conditional whose condition reduces to false reduces as its else branch. -/
theorem red_ite_false {K : List (SmtTerm × Bool)} {c a b : SmtTerm}
    (hu : Inox.known K (.ite c a b) = none) (hc : red K c = .Boolean false) :
    red K (.ite c a b) = red K b := by
  simp only [red, lookupOr, hu, hc]

/-! ## The clauses of the template generator, by role

`Role K φ` is the clauses that the generator stores, by role, once the meanings of their symbols
are in place, over any terms. A guard `b` is a blocker or its meaning, and `Lits K b k` says that
each operand of `b` that doesn't reduce to false gives literals under which `k` holds. -/

/-- Each operand of the guard `b` that doesn't reduce to false makes `k` hold of the literals that
it makes known. -/
def Lits (K : List (SmtTerm × Bool)) (b : SmtTerm) (k : List (SmtTerm × Bool) → Prop) : Prop :=
  ∀ l ∈ orLeaves b, red K l ≠ .Boolean false → k (under K l)

/-- The conditions that a failure literal's reduction needs under the literals `K'`: the guard is
known true, `true` is not known false, and the literals give no value to the compound terms. -/
def FailOk (K' : List (SmtTerm × Bool)) (b c : SmtTerm) : Prop :=
  red K' b = .Boolean true ∧ Inox.known K' (.Boolean true) ≠ some false ∧
    GapUnknown K' [.eq (.and b (.and (.not c) (.Boolean true))) (.not c),
      .and b (.and (.not c) (.Boolean true)), .and (.not c) (.Boolean true)] ∧
    __smtx_typeof (red K' (.not c)) = .Bool

/-- The clauses of the generator by role, with the meanings of their symbols in place. -/
inductive Role : List (SmtTerm × Bool) → SmtTerm → Prop
  /-- `definition`, `last`, `equation`, the paths, a merged blocker, `quotient-equality`: a
  symbol stated equal to its meaning, `(= e e)` -/
  | definition {K : List (SmtTerm × Bool)} {e : SmtTerm} : Role K (.eq e e)
  /-- the same, under the guard `b` of the path that stores it -/
  | definitionGuarded {K : List (SmtTerm × Bool)} {b e : SmtTerm} : __smtx_typeof b = .Bool →
      __smtx_typeof (.eq e e) = .Bool → Role K (.imp b (.eq e e))
  /-- a guarded definition whose meaning is its right side up to the reduction under the guard:
  `then`/`else` of a conditional (`(ite c t e)` under `c`), an `and`/`or` result with its literals,
  `type-*` definitions whose meaning reduces to their unrolling -/
  | definitionRed {K : List (SmtTerm × Bool)} {b x y : SmtTerm} : __smtx_typeof b = .Bool → __smtx_typeof (.eq x y) = .Bool →
      Lits K b (fun K' => GapUnknown K' [.eq x y] ∧ red K' x = red K' y) →
      Role K (.imp b (.eq x y))
  /-- `holds` (`root`, `typing`, `assumption-holds`), `typing-by-truth`, `guarded`: a conclusion
  that the guard's literals make known or reduce to true -/
  | holds {K : List (SmtTerm × Bool)} {b m : SmtTerm} : __smtx_typeof b = .Bool → __smtx_typeof m = .Bool →
      (∀ a q, m ≠ .imp a q) → Lits K b (fun K' => red K' m = .Boolean true) →
      Role K (.imp b m)
  /-- `failure`: the failure literal, `(and b (not c))`, is `(not c)` under its path `b` -/
  | failure {K : List (SmtTerm × Bool)} {b c : SmtTerm} : __smtx_typeof b = .Bool →
      __smtx_typeof (.eq (.and b (.and (.not c) (.Boolean true))) (.not c)) = .Bool →
      Lits K b (fun K' => FailOk K' b c) →
      Role K (.imp b (.eq (.and b (.and (.not c) (.Boolean true))) (.not c)))
  /-- `failure-path`: a failure literal implies its path -/
  | failurePath {K : List (SmtTerm × Bool)} {b c : SmtTerm} :
      __smtx_typeof (.and b (.and (.not c) (.Boolean true))) = .Bool → __smtx_typeof b = .Bool →
      (∀ x q, b ≠ .imp x q) →
      Lits K (.and b (.and (.not c) (.Boolean true))) (fun K' => red K' b = .Boolean true) →
      Role K (.imp (.and b (.and (.not c) (.Boolean true))) b)
  /-- `short-circuit`: `(=> b (=> (not n) (not m)))`, where the next conjunct's blocker `n`
  reduces to true under the path, or the conclusion does -/
  | shortCircuit {K : List (SmtTerm × Bool)} {b n m : SmtTerm} : __smtx_typeof b = .Bool →
      __smtx_typeof (.imp (.not n) (.not m)) = .Bool → __smtx_typeof (.not n) = .Bool →
      __smtx_typeof (.not m) = .Bool →
      Lits K b (fun K' => Lits K' (.not n) (fun K'' => red K'' (.not m) = .Boolean true)) →
      Role K (.imp b (.imp (.not n) (.not m)))
  /-- a clause under a guard whose conclusion is a clause of a role in turn, such as the
  implications `(=> true φ)` of the bodies of quantifiers and the nested guards of
  `short-circuit` -/
  | nested {K : List (SmtTerm × Bool)} {b φ : SmtTerm} : __smtx_typeof b = .Bool → __smtx_typeof φ = .Bool →
      (∀ l ∈ orLeaves b, red K l ≠ .Boolean false → Role (under K l) φ) →
      Role K (.imp b φ)

/-- The failure literal reduces to the negation that it states, under its path. -/
theorem failure_red {K' : List (SmtTerm × Bool)} {b c : SmtTerm} (h : FailOk K' b c) :
    red K' (.and b (.and (.not c) (.Boolean true))) = red K' (.not c) := by
  obtain ⟨hb, ht, hu, hty⟩ := h
  have hr : red K' (.and (.not c) (.Boolean true)) = red K' (.not c) :=
    red_and_true_right (hu _ (by simp)) (red_true ht) hty
  rw [red_and_true_left (hu _ (by simp)) hb (by rw [hr]; exact hty), hr]

/-- **Every clause of a role has its shape.** -/
theorem Role.shape : ∀ {K : List (SmtTerm × Bool)} {φ : SmtTerm}, Role K φ → Shape K φ
  | _, _, .definition => .self
  | _, _, .definitionGuarded hb he => .guarded hb he fun _ _ _ => .self
  | _, _, .definitionRed hb he h => .guarded hb he fun l hl hf =>
      .sameRed (h l hl hf).1 (h l hl hf).2
  | _, _, .holds hb hm hφ h => .guarded hb hm fun l hl hf => .reduced hφ (h l hl hf)
  | _, _, .failure hb he h => .guarded hb he fun l hl hf =>
      .sameRed (fun t ht => (h l hl hf).2.2.1 t (by simp only [List.mem_singleton] at ht; simp [ht]))
        (failure_red (h l hl hf))
  | _, _, .failurePath hp hb hφ h => .guarded hp hb fun l hl hf => .reduced hφ (h l hl hf)
  | _, _, .shortCircuit hb hi hn hm h => .guarded hb hi fun l hl hf =>
      .guarded hn hm fun l' hl' hf' => .reduced (fun _ _ e => by cases e) (h l hl hf l' hl' hf')
  | _, _, .nested hb hφ h => .guarded hb hφ fun l hl hf => (h l hl hf).shape

/-- **Every clause of an instance of a role is covered**: the clause `c` of the instance with the
definitions `defs`, with no binder before and after the meanings are in place, whose substitution
is a clause of a role under the base literals. -/
theorem coveredITX_role {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    (hrole : Role r.baseLits (subst2 (instSubst r defs) (__eo_to_smt c))) :
    Inox.Rules.coveredITX r Rf typed X c = true :=
  coveredITX_instance hi hc hb hrole.shape

/-! ## From the clauses of the generator to their roles -/

/-- The meanings are stable at `t`: putting them in place in what they put changes nothing. -/
def GapSubstStable (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (t : SmtTerm) : Prop :=
  substSmt σ (substSmt σ t) = substSmt σ t

theorem subst2_eq (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (x y : SmtTerm) :
    subst2 σ (.eq x y) = .eq (subst2 σ x) (subst2 σ y) := rfl

theorem subst2_imp (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (x y : SmtTerm) :
    subst2 σ (.imp x y) = .imp (subst2 σ x) (subst2 σ y) := rfl

/-- A definition `(= v D)` of a symbol whose meaning is `D` becomes an equality of a term with
itself, where the meanings are stable at `D`. -/
theorem subst2_definition {σ : List (SmtEval.native_String × SmtType × SmtTerm)}
    {s : SmtEval.native_String} {T : SmtType} {D : SmtTerm} (hv : substConst σ s T = D)
    (hst : GapSubstStable σ D) :
    subst2 σ (.eq (.UConst s T) D) = .eq (substSmt σ D) (substSmt σ D) := by
  rw [subst2_eq]
  simp only [subst2, substSmt, hv]
  exact congrArg (SmtTerm.eq _) hst

/-- **`definition`**: the clause `(=> b (= v D))` of an instance, where `D` is the meaning of `v`,
is covered, with Boolean sides and stable meanings. -/
theorem coveredITX_definition {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {defs cs : List Term} (hi : (defs, cs) ∈ r.instances) {c : Term}
    (hc : c ∈ cs) (hb : substB (instSubst r defs) (__eo_to_smt c) = true)
    {b : SmtTerm} {s : SmtEval.native_String} {T : SmtType} {D : SmtTerm}
    (hcl : __eo_to_smt c = .imp b (.eq (.UConst s T) D))
    (hv : substConst (instSubst r defs) s T = D) (hst : GapSubstStable (instSubst r defs) D)
    (hbool : __smtx_typeof (subst2 (instSubst r defs) b) = .Bool ∧
      __smtx_typeof (.eq (substSmt (instSubst r defs) D) (substSmt (instSubst r defs) D)) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X c = true := by
  refine coveredITX_role hi hc hb ?_
  rw [hcl, subst2_imp, subst2_definition hv hst]
  exact .definitionGuarded hbool.1 hbool.2

/-! ## Refined uninterpreted calls and `Define`-unrolled ADT field typings

The two remaining clause kinds noted in the header (`refinement` / `result-typing` /
`assumed-refinement` of an uninterpreted call, and `type-adttype guarded` where a `Define` rule
unrolls field typings) are not handled by `Role` alone, but are accepted by `clausesIT` and
`coveredITX` via `typedFn`, `unitFact`, `hornSubst`, and `splitB`. -/

private theorem splitB_succ_eq {base : Term → Bool} {n : Nat} {g a b : Term}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (ha : __smtx_typeof (__eo_to_smt a) = .Bool)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (h1 : splitB base n (Inox.Extend.mkImp g a) = true)
    (h2 : splitB base n (Inox.Extend.mkImp g b) = true) :
    splitB base (n + 1) (Inox.Extend.mkImp g (Inox.Extend.mkEq a b)) = true := by
  change (base _ || (decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt a) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt b) = .Bool) &&
    splitB base n (Inox.Extend.mkImp g a) &&
    splitB base n (Inox.Extend.mkImp g b))) = true
  simp [hg, ha, hb, h1, h2]

private theorem splitB_succ_and {base : Term → Bool} {n : Nat} {g a b : Term}
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (ha : __smtx_typeof (__eo_to_smt a) = .Bool)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (h1 : splitB base n (Inox.Extend.mkImp g a) = true)
    (h2 : splitB base n (Inox.Extend.mkImp g b) = true) :
    splitB base (n + 1) (Inox.Extend.mkImp g (Inox.Extend.mkAnd a b)) = true := by
  change (base _ || (decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt a) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt b) = .Bool) &&
    splitB base n (Inox.Extend.mkImp g a) &&
    splitB base n (Inox.Extend.mkImp g b))) = true
  simp [hg, ha, hb, h1, h2]

/-- `clausesBaseIT` accepts every fact accepted by `typedFn`. -/
theorem clausesBaseIT_of_typedFn {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (h : Inox.Bridge.typedFn r.fresh (Inox.Rules.pathsI r).defs r.baseLits
      (Inox.Bridge.guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits) t = true) :
    Inox.Rules.clausesBaseIT r Rf typed X t = true := by
  simp only [Inox.Rules.clausesBaseIT, h, Bool.true_or, Bool.or_true]

/-- `coveredITX` accepts every fact accepted by `typedFn`. -/
theorem coveredITX_typedFn {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (h : Inox.Bridge.typedFn r.fresh (Inox.Rules.pathsI r).defs r.baseLits
      (Inox.Bridge.guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits) t = true) :
    Inox.Rules.coveredITX r Rf typed X t = true := by
  have hcl := Inox.Rules.clausesIT_of_base (clausesBaseIT_of_typedFn h)
  simp [Inox.Rules.coveredITX, hcl]

/-- `coveredITX` accepts a guarded field-typing `(=> s tp)` whenever `Step.defineGuarded tp s rhs`
is in `r.fresh` and `typedChain` accepts `__eo_to_smt rhs`. -/
theorem coveredITX_typedFn_of_step {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {s tp rhs : Term}
    (hs : Step.defineGuarded tp s rhs ∈ r.fresh)
    (hch : Inox.Bridge.typedChain r.fresh (Inox.Rules.pathsI r).defs r.baseLits
      (Inox.Bridge.guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits)
      ((Inox.Rules.pathsI r).defs.length + 2) (__eo_to_smt rhs) = true)
    (hbool_s : __smtx_typeof (__eo_to_smt s) = .Bool)
    (hbool_tp : __smtx_typeof (__eo_to_smt tp) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp s tp) = true := by
  refine coveredITX_typedFn ?_
  change (decide (__smtx_typeof (__eo_to_smt s) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt tp) = .Bool) &&
    r.fresh.any fun st => match st with
      | .defineGuarded c g rhs' => c == tp && g == s &&
        Inox.Bridge.typedChain r.fresh (Inox.Rules.pathsI r).defs r.baseLits
          (Inox.Bridge.guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits)
          ((Inox.Rules.pathsI r).defs.length + 2) (__eo_to_smt rhs')
      | _ => false) = true
  simp only [hbool_s, hbool_tp, decide_true, Bool.true_and, List.any_eq_true]
  refine ⟨.defineGuarded tp s rhs, hs, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨trivial, trivial⟩, hch⟩

/-- **`type-adttype guarded`**: `clausesIT` accepts `(=> b (= e (and tp0 tp1)))` via `splitB`
whenever `clausesBaseIT` accepts `(=> b e)`, `(=> b tp0)`, and `(=> b tp1)`. -/
theorem clausesIT_adt_guarded_eq_and {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b e tp0 tp1 : Term}
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (ht0 : __smtx_typeof (__eo_to_smt tp0) = .Bool)
    (ht1 : __smtx_typeof (__eo_to_smt tp1) = .Bool)
    (hand : __smtx_typeof (__eo_to_smt (Inox.Extend.mkAnd tp0 tp1)) = .Bool)
    (hbe : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b e) = true)
    (hbt0 : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b tp0) = true)
    (hbt1 : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b tp1) = true) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq e (Inox.Extend.mkAnd tp0 tp1))) = true := by
  have h1 : splitB (Inox.Rules.clausesBaseIT r Rf typed X) 1 (Inox.Extend.mkImp b e) = true := by
    change (Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b e) || _) = true
    simp [hbe]
  have h2 : splitB (Inox.Rules.clausesBaseIT r Rf typed X) 1
      (Inox.Extend.mkImp b (Inox.Extend.mkAnd tp0 tp1)) = true :=
    splitB_succ_and hb ht0 ht1 hbt0 hbt1
  exact splitB_succ_eq hb he hand h1 h2

/-- **`type-adttype guarded`**: `coveredITX` accepts `(=> b (= e (and tp0 tp1)))` whenever
`clausesBaseIT` accepts `(=> b e)`, `(=> b tp0)`, and `(=> b tp1)`. -/
theorem coveredITX_adt_guarded_eq_and {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b e tp0 tp1 : Term}
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (ht0 : __smtx_typeof (__eo_to_smt tp0) = .Bool)
    (ht1 : __smtx_typeof (__eo_to_smt tp1) = .Bool)
    (hand : __smtx_typeof (__eo_to_smt (Inox.Extend.mkAnd tp0 tp1)) = .Bool)
    (hbe : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b e) = true)
    (hbt0 : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b tp0) = true)
    (hbt1 : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b tp1) = true) :
    Inox.Rules.coveredITX r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq e (Inox.Extend.mkAnd tp0 tp1))) = true := by
  have hcl := clausesIT_adt_guarded_eq_and hb he ht0 ht1 hand hbe hbt0 hbt1
  simp [Inox.Rules.coveredITX, hcl]

/-- **`type-adttype guarded`** with `typedFn`: `coveredITX` accepts `(=> b (= e (and tp0 tp1)))`
when `clausesBaseIT` accepts `(=> b e)` and `typedFn` accepts both field typings `(=> b tp0)` and
`(=> b tp1)`. -/
theorem coveredITX_adt_guarded_of_typedFn {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b e tp0 tp1 : Term}
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (he : __smtx_typeof (__eo_to_smt e) = .Bool)
    (ht0 : __smtx_typeof (__eo_to_smt tp0) = .Bool)
    (ht1 : __smtx_typeof (__eo_to_smt tp1) = .Bool)
    (hand : __smtx_typeof (__eo_to_smt (Inox.Extend.mkAnd tp0 tp1)) = .Bool)
    (hbe : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b e) = true)
    (htp0 : Inox.Bridge.typedFn r.fresh (Inox.Rules.pathsI r).defs r.baseLits
      (Inox.Bridge.guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits)
      (Inox.Extend.mkImp b tp0) = true)
    (htp1 : Inox.Bridge.typedFn r.fresh (Inox.Rules.pathsI r).defs r.baseLits
      (Inox.Bridge.guardedSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits)
      (Inox.Extend.mkImp b tp1) = true) :
    Inox.Rules.coveredITX r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq e (Inox.Extend.mkAnd tp0 tp1))) = true :=
  coveredITX_adt_guarded_eq_and hb he ht0 ht1 hand hbe
    (clausesBaseIT_of_typedFn htp0) (clausesBaseIT_of_typedFn htp1)

/-- **`refinement` / `result-typing` / `assumed-refinement`**: `coveredITX` accepts `(=> b φ)`
whenever that implication is in `clausesOfIT` (e.g. via the refinements `Rf` or `X`). -/
theorem coveredITX_refinement_of_clause {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ : Term}
    (hmem : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt φ) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp b φ) = true := by
  have hu : unitFact (Inox.Rules.clausesOfIT r Rf typed X)
      (.imp (__eo_to_smt b) (__eo_to_smt φ)) = true :=
    unitFact_of_derives hb hφ (.impT (.clause hmem) (.base (by simp))) (.base (by simp))
  have hcl : Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
    Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hu])
  simp [Inox.Rules.coveredITX, hcl]

/-- **`refinement` / `result-typing` / `assumed-refinement`** via `hornSubst`: `coveredITX`
accepts `(=> b φ)` whenever `hornSubst` accepts it against `clausesOfIT` after substituting the
definitions holding under `b`. -/
theorem coveredITX_refinement_of_hornSubst {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ : Term}
    (hh : hornSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X) (Inox.Extend.mkImp b φ) = true) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp b φ) = true := by
  have hcl : Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
    Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hh])
  simp [Inox.Rules.coveredITX, hcl]

/-- **`refinement` conjunction** (e.g. `(=> rp!0 (and uc!0 (not (= lt!1 0))))`): `coveredITX`
accepts `(=> b (and φ1 φ2))` via `splitB` whenever `clausesBaseIT` accepts both `(=> b φ1)` and
`(=> b φ2)`. -/
theorem coveredITX_refinement_and {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ1 φ2 : Term}
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (h1 : __smtx_typeof (__eo_to_smt φ1) = .Bool)
    (h2 : __smtx_typeof (__eo_to_smt φ2) = .Bool)
    (hb1 : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b φ1) = true)
    (hb2 : Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b φ2) = true) :
    Inox.Rules.coveredITX r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkAnd φ1 φ2)) = true := by
  have hcl : Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkAnd φ1 φ2)) = true := by
    have h1' : splitB (Inox.Rules.clausesBaseIT r Rf typed X) 1 (Inox.Extend.mkImp b φ1) = true := by
      change (Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b φ1) || _) = true
      simp [hb1]
    have h2' : splitB (Inox.Rules.clausesBaseIT r Rf typed X) 1 (Inox.Extend.mkImp b φ2) = true := by
      change (Inox.Rules.clausesBaseIT r Rf typed X (Inox.Extend.mkImp b φ2) || _) = true
      simp [hb2]
    exact splitB_succ_and hb h1 h2 h1' h2'
  simp [Inox.Rules.coveredITX, hcl]

end Inox.Rules.Coverage
