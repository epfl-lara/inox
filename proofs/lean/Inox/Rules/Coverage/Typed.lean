/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Typed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

/-!
# Every `Typed` rule along a chain of steps is covered

A `Typed` rule says that the typing `c` is true under the blocker `b`: its fact is
`(=> b (= c true))`. Inox prints it where the unrolling of a type has made `c` true under `b`
(`TemplateGenerator.mkTypeClauses`, `LambdaTemplates.registerApplication`,
`TypeTemplates.typeRead`). Each of these sites makes `c` true along a chain of the steps of the
certificate:

* `c` is a root: an open symbol that no step defines (`Step.root`, from `unconstrained`), as the
  results of the applications of free functions and the reads of free collections are;
* `c` is `b`, or a conjunct of `b`;
* a step enables `c` under a blocker that the chain makes true (`Step.enables`: the meanings of
  `Enables` rules and the typing holds clauses `(=> pathVar tpe)`);
* a step defines `c`, perhaps under a guard, as a term that the chain makes true, or the other way
  round (`Step.define`, `Step.defineGuarded`, `Step.defineGuardedR`);
* a step is a fact `(=> g c)` whose guard the chain makes true.

`StepChain` is these chains, over any steps, types and queries, and `clausesIT_typed` proves that
`clausesIT` covers the fact of every `Typed` rule along such a chain, however long.

Named gaps:

* `GapTypedBool`: the blocker and the typing are Boolean terms, as Logos types them.
* That each site of `Typed` gives a chain is what the theorems of the typing unrolling state (the
  thread on typing clauses), and not this file.
-/

@[expose] public section

namespace Inox.Rules.Coverage

set_option linter.internalConstructors false

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The chains of steps of `r` along which `c` is true under `b`. -/
inductive StepChain (r : TermSteps) : Term → Term → Prop
  | refl {b : Term} : StepChain r b b
  | andL {x y c : Term} : StepChain r x c → StepChain r (Inox.Extend.mkAnd x y) c
  | andR {x y c : Term} : StepChain r y c → StepChain r (Inox.Extend.mkAnd x y) c
  | root {b c : Term} : Step.root c ∈ r.fresh → StepChain r b c
  | enables {b g c : Term} {bs : List Term} : Step.enables c bs ∈ r.fresh → g ∈ bs →
      StepChain r b g → StepChain r b c
  | define {b c rhs : Term} : Step.define c rhs ∈ r.fresh → StepChain r b rhs → StepChain r b c
  | defineR {b p c : Term} : Step.define p c ∈ r.fresh → StepChain r b p → StepChain r b c
  | guarded {b g c rhs : Term} : Step.defineGuarded c g rhs ∈ r.fresh →
      StepChain r b g → StepChain r b rhs → StepChain r b c
  | guardedR {b g c rhs : Term} : Step.defineGuardedR c g rhs ∈ r.fresh →
      StepChain r b g → StepChain r b rhs → StepChain r b c
  | fact {b g c : Term} : Step.fact (Inox.Extend.mkImp g c) ∈ r.fresh →
      StepChain r b g → StepChain r b c

/-- The blocker and the typing are Boolean terms. -/
def GapTypedBool (b c : Term) : Prop :=
  __smtx_typeof (__eo_to_smt b) = .Bool ∧
    __smtx_typeof (.eq (__eo_to_smt c) (.Boolean true)) = .Bool

/-- The clauses of the fresh steps are clauses of `clausesOfIT`. -/
theorem mem_clausesOfIT {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {st : Step} (hst : st ∈ r.fresh) {φ : Term} (hφ : φ ∈ st.clauses) :
    __eo_to_smt φ ∈ Inox.Rules.clausesOfIT r Rf typed X := by
  have hmem : φ ∈ extend r.base r.fresh := by
    rw [extend_eq_fast]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, hst, hφ⟩)
  unfold Inox.Rules.clausesOfIT
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, Or.inl hmem, rfl⟩)))))

/-- The clause of a fresh step that has one clause. -/
theorem mem_clausesOfIT_one {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {st : Step} (hst : st ∈ r.fresh) {φ : Term} (hφ : st.clauses = [φ]) :
    __eo_to_smt φ ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT hst (by rw [hφ]; exact List.mem_singleton_self φ)

/-- A chain of steps is a chain of the clauses of `clausesOfIT`. -/
theorem StepChain.derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} :
    ∀ {b c : Term}, StepChain r b c →
      Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt c)
  | _, _, .refl => .refl
  | _, _, .andL h => .andL h.derives
  | _, _, .andR h => .andR h.derives
  | _, _, @StepChain.root _ _ c hs => .clause (mem_clausesOfIT_one hs (φ := c) rfl) .self
  | _, _, @StepChain.enables _ _ g c _ hs hg h =>
    .clause (φ := __eo_to_smt (Inox.Extend.mkImp g c))
      (mem_clausesOfIT hs (by simp only [Step.clauses]; exact List.mem_map.mpr ⟨g, hg, rfl⟩))
      (.imp .self h.derives)
  | _, _, @StepChain.define _ _ c rhs hs h =>
    .clause (mem_clausesOfIT_one hs (φ := Inox.Extend.mkEq c rhs) rfl) (.eqR .self h.derives)
  | _, _, @StepChain.defineR _ _ p c hs h =>
    .clause (mem_clausesOfIT_one hs (φ := Inox.Extend.mkEq p c) rfl) (.eqL .self h.derives)
  | _, _, @StepChain.guarded _ _ g c rhs hs hg h =>
    .clause (mem_clausesOfIT_one hs (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs)) rfl)
      (.imp (.eqR .self h.derives) hg.derives)
  | _, _, @StepChain.guardedR _ _ g c rhs hs hg h =>
    .clause (mem_clausesOfIT_one hs (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq rhs c)) rfl)
      (.imp (.eqL .self h.derives) hg.derives)
  | _, _, @StepChain.fact _ _ g c hs h =>
    .clause (mem_clausesOfIT_one hs (φ := Inox.Extend.mkImp g c) rfl) (.imp .self h.derives)

/-- `clausesIT` covers the fact `(=> b (= c true))` of a `Typed` rule along a chain of steps,
however long, over any steps, refinements and extra clauses, when the blocker and the typing are
Boolean. -/
theorem clausesIT_typed {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b c : Term} (h : StepChain r b c) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true := by
  have hh := hornFact_complete (h.derives (Rf := Rf) (typed := typed) (X := X)) hbool.1 hbool.2
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
  rw [htrue, hh]
  simp

end Inox.Rules.Coverage
