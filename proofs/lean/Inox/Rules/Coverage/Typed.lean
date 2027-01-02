/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Typed
public import Inox.Rules.Coverage.UnitPaths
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
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨φ, Or.inl hmem, rfl⟩))))))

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

/-! ## `Derives` projections and transitivity -/

theorem Yields.projL {C : List SmtTerm} :
    ∀ {b φ x y : SmtTerm}, Yields C b φ (.and x y) → Yields C b φ x
  | _, _, _, _, .self => .andL .self
  | _, _, _, _, .andL h => .andL (Yields.projL h)
  | _, _, _, _, .andR h => .andR (Yields.projL h)
  | _, _, _, _, .imp h hk => .imp (Yields.projL h) hk
  | _, _, _, _, .ite h hk => .ite (Yields.projL h) hk
  | _, _, _, _, .eqL h hp => .eqL (Yields.projL h) hp
  | _, _, _, _, .eqR h hψ => .eqR (Yields.projL h) hψ
  | _, _, _, _, .orL h => .orL (Yields.projL h)
  | _, _, _, _, .orR h => .orR (Yields.projL h)

theorem Yields.projR {C : List SmtTerm} :
    ∀ {b φ x y : SmtTerm}, Yields C b φ (.and x y) → Yields C b φ y
  | _, _, _, _, .self => .andR .self
  | _, _, _, _, .andL h => .andL (Yields.projR h)
  | _, _, _, _, .andR h => .andR (Yields.projR h)
  | _, _, _, _, .imp h hk => .imp (Yields.projR h) hk
  | _, _, _, _, .ite h hk => .ite (Yields.projR h) hk
  | _, _, _, _, .eqL h hp => .eqL (Yields.projR h) hp
  | _, _, _, _, .eqR h hψ => .eqR (Yields.projR h) hψ
  | _, _, _, _, .orL h => .orL (Yields.projR h)
  | _, _, _, _, .orR h => .orR (Yields.projR h)

theorem Derives.projL {C : List SmtTerm} :
    ∀ {b x y : SmtTerm}, Derives C b (.and x y) → Derives C b x
  | _, _, _, .refl => .andL .refl
  | _, _, _, .andL h => .andL (Derives.projL h)
  | _, _, _, .andR h => .andR (Derives.projL h)
  | _, _, _, .clause hφ hy => .clause hφ (Yields.projL hy)

theorem Derives.projR {C : List SmtTerm} :
    ∀ {b x y : SmtTerm}, Derives C b (.and x y) → Derives C b y
  | _, _, _, .refl => .andR .refl
  | _, _, _, .andL h => .andL (Derives.projR h)
  | _, _, _, .andR h => .andR (Derives.projR h)
  | _, _, _, .clause hφ hy => .clause hφ (Yields.projR hy)

mutual
theorem Derives.trans {C : List SmtTerm} {a : SmtTerm} :
    ∀ {b c : SmtTerm}, Derives C a b → Derives C b c → Derives C a c
  | _, _, _, .tru => .tru
  | _, _, hab, .refl => hab
  | _, _, hab, .andL h => Derives.trans (Derives.projL hab) h
  | _, _, hab, .andR h => Derives.trans (Derives.projR hab) h
  | _, _, hab, .clause hφ hy => .clause hφ (Yields.trans hab hy)

theorem Yields.trans {C : List SmtTerm} {a : SmtTerm} :
    ∀ {b φ c : SmtTerm}, Derives C a b → Yields C b φ c → Yields C a φ c
  | _, _, _, _, .self => .self
  | _, _, _, hab, .andL h => .andL (Yields.trans hab h)
  | _, _, _, hab, .andR h => .andR (Yields.trans hab h)
  | _, _, _, hab, .imp h hk => .imp (Yields.trans hab h) (Derives.trans hab hk)
  | _, _, _, hab, .ite h hk => .ite (Yields.trans hab h) (Derives.trans hab hk)
  | _, _, _, hab, .eqL h hp => .eqL (Yields.trans hab h) (Derives.trans hab hp)
  | _, _, _, hab, .eqR h hψ => .eqR (Yields.trans hab h) (Derives.trans hab hψ)
  | _, _, _, hab, .orL h => .orL (Yields.trans hab h)
  | _, _, _, hab, .orR h => .orR (Yields.trans hab h)
end

/-! ## Lifting `StepChain` to unit propagation (`UDerives`) -/

/-- A chain of steps lifts to unit propagation from any literal set deriving the blocker. -/
theorem StepChain.uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {S : List Lit} :
    ∀ {b c : Term}, StepChain r b c →
      UDerives (Inox.Rules.clausesOfIT r Rf typed X) S (__eo_to_smt b, true) →
      UDerives (Inox.Rules.clausesOfIT r Rf typed X) S (__eo_to_smt c, true)
  | _, _, .refl, hb => hb
  | _, _, .andL h, hb => h.uderives (.andT_L (by simpa only [eo_to_smt_mkAnd] using hb))
  | _, _, .andR h, hb => h.uderives (.andT_R (by simpa only [eo_to_smt_mkAnd] using hb))
  | _, _, @StepChain.root _ _ c hs, _ =>
    .clause (mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs (φ := c) rfl)
  | _, _, @StepChain.enables _ _ g c _ hs hg h, hb =>
    .impT (.clause (by
      simpa only [eo_to_smt_mkImp] using
        mem_clausesOfIT (Rf := Rf) (typed := typed) (X := X) (φ := Inox.Extend.mkImp g c) hs
          (by simp only [Step.clauses]; exact List.mem_map.mpr ⟨g, hg, rfl⟩)))
      (h.uderives hb)
  | _, _, @StepChain.define _ _ c rhs hs h, hb =>
    .eqT_R (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkEq c rhs) rfl))
      (h.uderives hb)
  | _, _, @StepChain.defineR _ _ p c hs h, hb =>
    .eqT_L (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkEq p c) rfl))
      (h.uderives hb)
  | _, _, @StepChain.guarded _ _ g c rhs hs hg h, hb =>
    .eqT_R (.impT (.clause (by
      simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs)) rfl)) (hg.uderives hb))
      (h.uderives hb)
  | _, _, @StepChain.guardedR _ _ g c rhs hs hg h, hb =>
    .eqT_L (.impT (.clause (by
      simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq rhs c)) rfl)) (hg.uderives hb))
      (h.uderives hb)
  | _, _, @StepChain.fact _ _ g c hs h, hb =>
    .impT (.clause (by
      simpa only [eo_to_smt_mkImp] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkImp g c) rfl))
      (h.uderives hb)

/-! ## `StepChain` builders and `clausesIT` helpers for `Typed` -/

theorem StepChain.enables_self {r : TermSteps} {b c : Term} {bs : List Term}
    (hs : Step.enables c bs ∈ r.fresh) (hb : b ∈ bs) : StepChain r b c :=
  .enables hs hb .refl

theorem StepChain.define_self {r : TermSteps} {b c : Term}
    (hs : Step.define c b ∈ r.fresh) : StepChain r b c :=
  .define hs .refl

theorem StepChain.defineR_self {r : TermSteps} {b c : Term}
    (hs : Step.define b c ∈ r.fresh) : StepChain r b c :=
  .defineR hs .refl

theorem StepChain.guarded_self {r : TermSteps} {b c rhs : Term}
    (hs : Step.defineGuarded c b rhs ∈ r.fresh) (hrhs : StepChain r b rhs) : StepChain r b c :=
  .guarded hs .refl hrhs

theorem StepChain.guardedR_self {r : TermSteps} {b c rhs : Term}
    (hs : Step.defineGuardedR c b rhs ∈ r.fresh) (hrhs : StepChain r b rhs) : StepChain r b c :=
  .guardedR hs .refl hrhs

theorem StepChain.fact_self {r : TermSteps} {b c : Term}
    (hs : Step.fact (Inox.Extend.mkImp b c) ∈ r.fresh) : StepChain r b c :=
  .fact hs .refl

theorem StepChain.of_inConj {r : TermSteps} :
    ∀ {m t : Term}, inConj m t = true → StepChain r t m
  | m, t, hin => by
    fun_induction inConj m t with
    | case1 a rest ih =>
      rw [show Term.Apply (Term.Apply (Term.UOp UserOp.and) a) rest = Inox.Extend.mkAnd a rest
        from rfl]
      rcases Bool.or_eq_true_iff.mp hin with hm | hm
      · have heq := beq_iff_eq.mp hm
        subst heq
        exact .andL .refl
      · exact .andR (ih hm)
    | case2 t _ =>
      have heq := beq_iff_eq.mp hin
      subst heq
      exact .refl

theorem StepChain.inConj_pre {r : TermSteps} {c : Term} :
    ∀ {m b : Term}, inConj m b = true → StepChain r m c → StepChain r b c
  | m, b, hin, h => by
    fun_induction inConj m b with
    | case1 a rest ih =>
      rw [show Term.Apply (Term.Apply (Term.UOp UserOp.and) a) rest = Inox.Extend.mkAnd a rest
        from rfl]
      rcases Bool.or_eq_true_iff.mp hin with hm | hm
      · have heq := beq_iff_eq.mp hm
        subst heq
        exact .andL h
      · exact .andR (ih hm)
    | case2 b _ =>
      have heq := beq_iff_eq.mp hin
      subst heq
      exact h

theorem clausesIT_typed_of_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt c))
    (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true := by
  have hh := hornFact_complete h hbool.1 hbool.2
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
  rw [htrue, hh]
  simp

theorem clausesIT_typed_trans {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b m c : Term}
    (hm : StepChain r b m) (hc : StepChain r m c) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_of_derives
    (Derives.trans (hm.derives (Rf := Rf) (typed := typed) (X := X))
      (hc.derives (Rf := Rf) (typed := typed) (X := X))) hbool

theorem clausesIT_typed_of_root {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hs : Step.root c ∈ r.fresh) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed (.root hs) hbool

theorem clausesIT_typed_of_enables {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term} {bs : List Term}
    (hs : Step.enables c bs ∈ r.fresh) (hb : b ∈ bs) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed (.enables_self hs hb) hbool

theorem clausesIT_typed_of_define {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hs : Step.define c b ∈ r.fresh) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed (.define_self hs) hbool

theorem clausesIT_typed_of_defineR {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hs : Step.define b c ∈ r.fresh) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed (.defineR_self hs) hbool

theorem clausesIT_typed_of_inConj {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hin : inConj c b = true) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed (.of_inConj hin) hbool

/-! ## Unit-propagation helpers and conjunctive typing unrollings (primitive, ADT, collection) -/

theorem unitFact_of_false {C : List SmtTerm} {b φ : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (h : UDerives C [(b, true), (φ, false)] (.Boolean false, true)) :
    unitFact C (.imp b φ) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C [(b, true), (φ, false)]
  simp only [unitFact, hb, hφ, decide_true, Bool.true_and, clash, List.any_eq_true]
  exact ⟨(.Boolean false, true), h.mem hcl hsub, by unfold known; simp⟩

theorem unitFact_of_not_true {C : List SmtTerm} {b φ : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool)
    (h : UDerives C [(b, true), (φ, false)] (.Boolean true, false)) :
    unitFact C (.imp b φ) = true := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C [(b, true), (φ, false)]
  simp only [unitFact, hb, hφ, decide_true, Bool.true_and, clash, List.any_eq_true]
  exact ⟨(.Boolean true, false), h.mem hcl hsub, by unfold known; simp⟩

theorem mem_propagate_of_eq_true_false {C : List SmtTerm} {S : List Lit} {c : SmtTerm}
    (hc : __smtx_typeof c = .Bool) (hmem : (SmtTerm.eq c (.Boolean true), false) ∈ S) :
    (c, false) ∈ propagate C S := by
  obtain ⟨hcl, hsub⟩ := propagate_closed C S
  have ht : known (propagate C S) (.Boolean true) true = true := by unfold known; simp
  have hcb : decide (__smtx_typeof c = .Bool) = true := decide_eq_true hc
  exact hcl (.eq c (.Boolean true), false) (List.mem_append_right _ (hsub hmem)) (c, false)
    (by simp [ugive, ht, hcb, mem_ugive_self])

theorem uDerives_foldr_and_clash {C : List SmtTerm} {S R : List Lit}
    (hcl : UClosed C R) (hsub : S ⊆ R) :
    ∀ {ts : List SmtTerm},
      UDerives C S (ts.foldr .and (.Boolean true), false) →
      (∀ t ∈ ts, UDerives C S (t, true)) →
      clash R = true
  | [], h, _ => by
    simp only [clash, List.any_eq_true]
    exact ⟨(.Boolean true, false), h.mem hcl hsub, by unfold known; simp⟩
  | _ :: _, h, ht =>
    uDerives_foldr_and_clash hcl hsub (.andF_R h (ht _ List.mem_cons_self))
      (fun u hu => ht u (List.mem_cons_of_mem _ hu))

/-- Right-nested conjunction of terms ending in `true`. -/
def mkAndAll (ts : List Term) : Term :=
  ts.foldr Inox.Extend.mkAnd (.Boolean true)

@[simp] theorem eo_to_smt_mkAndAll : ∀ (ts : List Term),
    __eo_to_smt (mkAndAll ts) = (ts.map __eo_to_smt).foldr .and (.Boolean true)
  | [] => rfl
  | _ :: ts => by
    rw [mkAndAll, List.foldr_cons, eo_to_smt_mkAnd, List.map_cons, List.foldr_cons]
    exact congrArg _ (eo_to_smt_mkAndAll ts)

/-- `clausesIT` accepts `(=> b (= c true))` whenever `c` is equated by unit propagation to a
`true`-terminated conjunction whose components are all derived under `b`. -/
theorem clausesIT_typed_of_eq_andAll {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term} {ts : List SmtTerm}
    (heq_der : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt c, false), (__eo_to_smt b, true),
        (.eq (__eo_to_smt c) (.Boolean true), false)]
      (.eq (__eo_to_smt c) (ts.foldr .and (.Boolean true)), true))
    (hts : ∀ t ∈ ts, UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt c, false), (__eo_to_smt b, true),
        (.eq (__eo_to_smt c) (.Boolean true), false)] (t, true))
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true := by
  set C := Inox.Rules.clausesOfIT r Rf typed X
  obtain ⟨hcl, hsub⟩ := propagate_closed C
    [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)]
  have hcf : (__eo_to_smt c, false) ∈
      propagate C [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)] :=
    mem_propagate_of_eq_true_false hc (by simp)
  have hsub' : [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] ⊆
      propagate C [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)] := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hcf
    · exact hsub hl
  have handF : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (ts.foldr .and (.Boolean true), false) :=
    .eqT_L heq_der (.base (by simp))
  have hu : unitFact C (.imp (__eo_to_smt b) (.eq (__eo_to_smt c) (.Boolean true))) = true := by
    simp only [unitFact, hbool.1, hbool.2, decide_true, Bool.true_and]
    exact uDerives_foldr_and_clash hcl hsub' handF hts
  dsimp only [C] at hu
  refine Inox.Rules.clausesIT_of_base ?_
  have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq, htrue]
  rw [hu]
  simp

/-- `clausesIT` accepts `(=> b (= c true))` whenever `Step.define c true ∈ r.fresh` (base
primitive or empty collection typing). -/
theorem clausesIT_typed_define_true {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hs : Step.define c (.Boolean true) ∈ r.fresh)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_of_eq_andAll (ts := [])
    (.clause (by
      have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
      simpa only [eo_to_smt_mkEq, htrue, List.foldr_nil] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkEq c (.Boolean true)) rfl))
    (fun _ ht => by cases ht) hc hbool

/-- `clausesIT` accepts `(=> b (= c true))` whenever `Step.define c (mkAndAll ts) ∈ r.fresh` and
every component typing in `ts` follows from `b` along a `StepChain` (primitive refinements, ADT
constructors, or collections). -/
theorem clausesIT_typed_define_andAll {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term} {ts : List Term}
    (hs : Step.define c (mkAndAll ts) ∈ r.fresh)
    (hts : ∀ t ∈ ts, StepChain r b t)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_of_eq_andAll (ts := ts.map __eo_to_smt)
    (.clause (by
      simpa only [eo_to_smt_mkEq, eo_to_smt_mkAndAll] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkEq c (mkAndAll ts)) rfl))
    (fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact (hts t' ht').uderives (.base (by simp))) hc hbool

/-- `clausesIT` accepts `(=> b (= c true))` whenever `Step.defineGuarded c g (mkAndAll ts) ∈ r.fresh`
and both `g` and every component typing in `ts` follow from `b` along a `StepChain` (e.g., an ADT
constructor guarded by its tester, or a collection step guarded by a non-empty check). -/
theorem clausesIT_typed_defineGuarded_andAll {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g c : Term} {ts : List Term}
    (hs : Step.defineGuarded c g (mkAndAll ts) ∈ r.fresh)
    (hg : StepChain r b g) (hts : ∀ t ∈ ts, StepChain r b t)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_of_eq_andAll (ts := ts.map __eo_to_smt)
    (.impT (.clause (by
      simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq, eo_to_smt_mkAndAll] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
          (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq c (mkAndAll ts))) rfl))
      (hg.uderives (.base (by simp))))
    (fun t ht => by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact (hts t' ht').uderives (.base (by simp))) hc hbool

/-- `clausesIT` accepts `(=> b (= c true))` for a binary conjunctive typing definition
`Step.define c (mkAnd t1 t2) ∈ r.fresh` whose two sides follow from `b` along `StepChain`s (such as
a refined primitive type `base ∧ pred`, or a collection element and rest). -/
theorem clausesIT_typed_define_and2 {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c t1 t2 : Term}
    (hs : Step.define c (Inox.Extend.mkAnd t1 t2) ∈ r.fresh)
    (h1 : StepChain r b t1) (h2 : StepChain r b t2)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true := by
  set C := Inox.Rules.clausesOfIT r Rf typed X
  obtain ⟨hcl, hsub⟩ := propagate_closed C
    [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)]
  have hcf : (__eo_to_smt c, false) ∈
      propagate C [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)] :=
    mem_propagate_of_eq_true_false hc (by simp)
  have hsub' : [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] ⊆
      propagate C [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)] := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hcf
    · exact hsub hl
  have hdef : SmtTerm.eq (__eo_to_smt c) (.and (__eo_to_smt t1) (__eo_to_smt t2)) ∈ C := by
    simpa only [eo_to_smt_mkEq, eo_to_smt_mkAnd] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
        (φ := Inox.Extend.mkEq c (Inox.Extend.mkAnd t1 t2)) rfl
  have ht1 : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt t1, true) :=
    h1.uderives (.base (by simp))
  have ht2 : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt t2, true) :=
    h2.uderives (.base (by simp))
  have hf1 : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt t1, false) :=
    .andF_L (.eqT_L (.clause hdef) (.base (by simp))) ht2
  have hu : unitFact C (.imp (__eo_to_smt b) (.eq (__eo_to_smt c) (.Boolean true))) = true := by
    simp only [unitFact, hbool.1, hbool.2, decide_true, Bool.true_and]
    exact clash_of_mem (ht1.mem hcl hsub') (hf1.mem hcl hsub')
  dsimp only [C] at hu
  refine Inox.Rules.clausesIT_of_base ?_
  have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq, htrue]
  rw [hu]
  simp

/-- `clausesIT` accepts `(=> b (= c true))` for a guarded binary conjunctive typing definition
`Step.defineGuarded c g (mkAnd t1 t2) ∈ r.fresh` where `g`, `t1`, and `t2` follow from `b` along
`StepChain`s. -/
theorem clausesIT_typed_defineGuarded_and2 {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g c t1 t2 : Term}
    (hs : Step.defineGuarded c g (Inox.Extend.mkAnd t1 t2) ∈ r.fresh)
    (hg : StepChain r b g) (h1 : StepChain r b t1) (h2 : StepChain r b t2)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true := by
  set C := Inox.Rules.clausesOfIT r Rf typed X
  obtain ⟨hcl, hsub⟩ := propagate_closed C
    [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)]
  have hcf : (__eo_to_smt c, false) ∈
      propagate C [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)] :=
    mem_propagate_of_eq_true_false hc (by simp)
  have hsub' : [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] ⊆
      propagate C [(__eo_to_smt b, true), (.eq (__eo_to_smt c) (.Boolean true), false)] := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hcf
    · exact hsub hl
  have hdef : SmtTerm.imp (__eo_to_smt g)
      (.eq (__eo_to_smt c) (.and (__eo_to_smt t1) (__eo_to_smt t2))) ∈ C := by
    simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq, eo_to_smt_mkAnd] using
      mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
        (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq c (Inox.Extend.mkAnd t1 t2))) rfl
  have hgd : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt g, true) :=
    hg.uderives (.base (by simp))
  have ht1 : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt t1, true) :=
    h1.uderives (.base (by simp))
  have ht2 : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt t2, true) :=
    h2.uderives (.base (by simp))
  have hf1 : UDerives C [(__eo_to_smt c, false), (__eo_to_smt b, true),
      (.eq (__eo_to_smt c) (.Boolean true), false)] (__eo_to_smt t1, false) :=
    .andF_L (.eqT_L (.impT (.clause hdef) hgd) (.base (by simp))) ht2
  have hu : unitFact C (.imp (__eo_to_smt b) (.eq (__eo_to_smt c) (.Boolean true))) = true := by
    simp only [unitFact, hbool.1, hbool.2, decide_true, Bool.true_and]
    exact clash_of_mem (ht1.mem hcl hsub') (hf1.mem hcl hsub')
  dsimp only [C] at hu
  refine Inox.Rules.clausesIT_of_base ?_
  have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq, htrue]
  rw [hu]
  simp

/-- Guarded refined primitive typing: `Step.defineGuarded c g (mkAnd base pred) ∈ r.fresh`. -/
theorem clausesIT_typed_refined {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g c base pred : Term}
    (hs : Step.defineGuarded c g (Inox.Extend.mkAnd base pred) ∈ r.fresh)
    (hg : StepChain r b g) (hbase : StepChain r b base) (hpred : StepChain r b pred)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_defineGuarded_and2 hs hg hbase hpred hc hbool

/-- ADT constructor typing: `Step.defineGuarded c tester (mkAndAll fields) ∈ r.fresh`. -/
theorem clausesIT_typed_adt_ctor {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b tester c : Term} {fields : List Term}
    (hs : Step.defineGuarded c tester (mkAndAll fields) ∈ r.fresh)
    (htester : StepChain r b tester) (hfields : ∀ f ∈ fields, StepChain r b f)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_defineGuarded_andAll hs htester hfields hc hbool

/-- Collection step typing (set/bag/map/seq): `Step.defineGuarded c guard (mkAnd elem rest) ∈ r.fresh`. -/
theorem clausesIT_typed_collection_step {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b guard c elem rest : Term}
    (hs : Step.defineGuarded c guard (Inox.Extend.mkAnd elem rest) ∈ r.fresh)
    (hg : StepChain r b guard) (helem : StepChain r b elem) (hrest : StepChain r b rest)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) (hbool : GapTypedBool b c) :
    Inox.Rules.clausesIT r Rf typed X
      (Inox.Extend.mkImp b (Inox.Extend.mkEq c (.Boolean true))) = true :=
  clausesIT_typed_defineGuarded_and2 hs hg helem hrest hc hbool

end Inox.Rules.Coverage
