/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Typed
public import Inox.Rules.Coverage.UnitPaths
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Define`, `Hypothesis`, `Root`, and `Enables` rules

Each rule of kind `Define`, `Hypothesis`, or `Root` introduces a fresh symbol (`freshStep`), and
the first `Enables` rule of a target introduces the target (`Step.enables`). The checker accepts
them as fresh steps where `stepsFreshB` holds: each step's constant is unreserved, absent from the
names of the earlier clauses and from the step's own parts, all clauses of the step are Boolean, and
`Step.wf` holds (which is `true` for all four kinds).

This module characterizes `freshStep` and `stepsFreshB` for these kinds, and proves that
`clausesIT` accepts:

* every `Define` (guarded), `Hypothesis`, and `Enables` step clause in `r.fresh`
  (`clausesIT_defineGuarded`, `clausesIT_hypothesis`, `clausesIT_enables_step`);
* implications derived from a plain `Define` or `Root` step in `r.fresh` (`clausesIT_define_imp`,
  `clausesIT_define_imp_symm`, `clausesIT_define_under`, `clausesIT_root_imp`);
* every `Derived` `Enables` clause `(=> blocker target)` whose blocker has a plain `Define` step
  `(= blocker rhs)` with `inConj target rhs = true` (`clausesIT_derived`, `clausesIT_derived_of_mem`);
* every later (`cyclic`) `Enables` clause `(=> b c)` where `b` reaches `c` along a `StepChain`, in
  particular where `b` reaches an earlier blocker of `c` (`clausesIT_enables_cyclic`,
  `clausesIT_enables_of_blocker`).

The exact `mem_clausesOfIT_*` lemmas also record membership of the bare clauses (including plain
`Define` and `Root`) in `clausesOfIT`. What remains unproved is that `ruleSteps` on the full proof
emits these steps in a fresh order for Inox's output.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## Parsing step clauses -/

theorem freshStep_define (c rhs : Term) :
    freshStep "Define" (Inox.Extend.mkEq c rhs) = .ok (.define c rhs) := rfl

theorem freshStep_defineGuarded (c g rhs : Term) :
    freshStep "Define" (Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs)) =
      .ok (.defineGuarded c g rhs) := rfl

theorem freshStep_hypothesis (c a f : Term) :
    freshStep "Hypothesis" (Inox.Extend.mkImp (Inox.Extend.mkAnd c a) f) =
      .ok (.hypothesis c a f) := rfl

theorem freshStep_root (c : Term) :
    freshStep "Root" c = .ok (.root c) := rfl

/-! ## Freshness checks (`freshB` and `stepsFreshB`) -/

theorem freshB_iff (st : Step) (names : Std.HashSet native_String) :
    freshB st names = true ↔
      ∃ s T, asConst (__eo_to_smt st.const) = some (s, T) ∧
        st.isFact = false ∧ Unreserved s ∧ names.contains s = false ∧
        (∀ t ∈ st.parts, mentions s T (__eo_to_smt t) = false) ∧
        (∀ t ∈ st.clauses, __smtx_typeof (__eo_to_smt t) = .Bool) ∧
        st.wf = true := by
  unfold freshB
  cases h : asConst (__eo_to_smt st.const) with
  | none =>
    constructor
    · intro hf; cases hf
    · rintro ⟨_, _, hc, _⟩; cases hc
  | some p =>
    obtain ⟨s, T⟩ := p
    constructor
    · intro hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hf
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hf
      exact ⟨s, T, rfl, h1, h2, h3, h4, h5, h6⟩
    · rintro ⟨s', T', hc, h1, h2, h3, h4, h5, h6⟩
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem freshB_define {c rhs : Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hrhs : mentions s T (__eo_to_smt rhs) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq c rhs)) = .Bool) :
    freshB (Step.define c rhs) names = true := by
  refine (freshB_iff _ _).mpr ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, rfl⟩
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hrhs
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hbool

theorem freshB_defineGuarded {c g rhs : Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hg : mentions s T (__eo_to_smt g) = false)
    (hrhs : mentions s T (__eo_to_smt rhs) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs))) = .Bool) :
    freshB (Step.defineGuarded c g rhs) names = true := by
  refine (freshB_iff _ _).mpr ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, rfl⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hg
    · cases List.mem_singleton.mp ht'
      exact hrhs
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hbool

theorem freshB_hypothesis {c a f : Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (ha : mentions s T (__eo_to_smt a) = false)
    (hf : mentions s T (__eo_to_smt f) = false)
    (hbool : __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp (Inox.Extend.mkAnd c a) f)) = .Bool) :
    freshB (Step.hypothesis c a f) names = true := by
  refine (freshB_iff _ _).mpr ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, rfl⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ha
    · cases List.mem_singleton.mp ht'
      exact hf
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hbool

theorem freshB_root {c : Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hbool : __smtx_typeof (__eo_to_smt c) = .Bool) :
    freshB (Step.root c) names = true := by
  refine (freshB_iff _ _).mpr ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, ?_, ?_, rfl⟩
  · intro _ ht; cases ht
  · intro t ht
    cases List.mem_singleton.mp ht
    exact hbool

theorem freshB_enables {c : Term} {bs : List Term} {names : Std.HashSet native_String}
    {s : native_String} {T : SmtType}
    (hc : __eo_to_smt c = .UConst s T) (hs : Unreserved s)
    (hn : names.contains s = false)
    (hbs : ∀ b ∈ bs, mentions s T (__eo_to_smt b) = false)
    (hbool : ∀ b ∈ bs, __smtx_typeof (__eo_to_smt (Inox.Extend.mkImp b c)) = .Bool) :
    freshB (Step.enables c bs) names = true := by
  refine (freshB_iff _ _).mpr ⟨s, T, by change asConst (__eo_to_smt c) = some (s, T); rw [hc]; rfl, rfl, hs, hn, hbs, ?_, rfl⟩
  intro t ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
  exact hbool b hb

theorem stepsFreshB_nil (names : Std.HashSet native_String) :
    stepsFreshB names [] = true := rfl

theorem stepsFreshB_cons (names : Std.HashSet native_String) (st : Step) (sts : List Step) :
    stepsFreshB names (st :: sts) = true ↔
      freshB st names = true ∧ stepsFreshB (addClauseNames names st.clauses) sts = true := by
  simp only [stepsFreshB, Bool.and_eq_true]

theorem stepsFreshB_append : ∀ (names : Std.HashSet native_String) (xs ys : List Step),
    stepsFreshB names (xs ++ ys) = true ↔
      stepsFreshB names xs = true ∧
        stepsFreshB (xs.foldl (fun acc st => addClauseNames acc st.clauses) names) ys = true
  | names, [], ys => by simp [stepsFreshB]
  | names, st :: xs, ys => by
    simp only [List.cons_append, stepsFreshB, Bool.and_eq_true, List.foldl_cons,
      stepsFreshB_append (addClauseNames names st.clauses) xs ys, and_assoc]

/-! ## Generic `clausesIT` helpers -/

theorem clausesIT_of_hornFact {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (hh : hornFact (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt t) = true) :
    Inox.Rules.clausesIT r Rf typed X t = true := by
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, hh, Bool.true_or, Bool.or_true]

theorem clausesIT_of_unitFact {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (hu : unitFact (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt t) = true) :
    Inox.Rules.clausesIT r Rf typed X t = true := by
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, hu, Bool.true_or, Bool.or_true]

theorem hornFact_of_derives {C : List SmtTerm} {b φ : SmtTerm} (h : Derives C b φ)
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool) :
    hornFact C (.imp b φ) = true := by
  have hm := saturate_complete h
  simp [hornFact, hb, hφ, hm]

theorem clausesIT_of_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term}
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt φ))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_of_hornFact (by rw [eo_to_smt_mkImp]; exact hornFact_of_derives h hb hφ)

theorem unitFact_imp_of_mem {C : List SmtTerm} {b φ : SmtTerm}
    (h : SmtTerm.imp b φ ∈ C)
    (hb : __smtx_typeof b = .Bool) (hφ : __smtx_typeof φ = .Bool) :
    unitFact C (.imp b φ) = true :=
  unitFact_of_derives hb hφ (.impT (.clause h) (.base (by simp))) (.base (by simp))

theorem clausesIT_imp_of_mem {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b φ : Term}
    (h : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt φ) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool) (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_of_unitFact (by rw [eo_to_smt_mkImp]; exact unitFact_imp_of_mem h hb hφ)

/-! ## Clauses of `Define`, `Hypothesis`, `Root`, and `Enables` -/

theorem mem_clausesOfIT_define {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c rhs : Term} (hs : Step.define c rhs ∈ r.fresh) :
    __eo_to_smt (Inox.Extend.mkEq c rhs) ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT_one hs rfl

theorem mem_clausesOfIT_defineGuarded {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c g rhs : Term}
    (hs : Step.defineGuarded c g rhs ∈ r.fresh) :
    __eo_to_smt (Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs)) ∈
      Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT_one hs rfl

theorem mem_clausesOfIT_hypothesis {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c a f : Term}
    (hs : Step.hypothesis c a f ∈ r.fresh) :
    __eo_to_smt (Inox.Extend.mkImp (Inox.Extend.mkAnd c a) f) ∈
      Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT_one hs rfl

theorem mem_clausesOfIT_root {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c : Term} (hs : Step.root c ∈ r.fresh) :
    __eo_to_smt c ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT_one hs rfl

theorem mem_clausesOfIT_enables {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {c b : Term} {bs : List Term}
    (hs : Step.enables c bs ∈ r.fresh) (hb : b ∈ bs) :
    __eo_to_smt (Inox.Extend.mkImp b c) ∈ Inox.Rules.clausesOfIT r Rf typed X :=
  mem_clausesOfIT hs (by simp only [Step.clauses]; exact List.mem_map.mpr ⟨b, hb, rfl⟩)

theorem clausesIT_defineGuarded {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c g rhs : Term}
    (hs : Step.defineGuarded c g rhs ∈ r.fresh)
    (hg : __smtx_typeof (__eo_to_smt g) = .Bool)
    (heq : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq c rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs)) = true :=
  clausesIT_imp_of_mem (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_defineGuarded hs)
    hg heq

theorem clausesIT_hypothesis {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c a f : Term}
    (hs : Step.hypothesis c a f ∈ r.fresh)
    (hca : __smtx_typeof (__eo_to_smt (Inox.Extend.mkAnd c a)) = .Bool)
    (hf : __smtx_typeof (__eo_to_smt f) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp (Inox.Extend.mkAnd c a) f) = true :=
  clausesIT_imp_of_mem (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_hypothesis hs) hca hf

theorem clausesIT_enables_step {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c b : Term} {bs : List Term}
    (hs : Step.enables c bs ∈ r.fresh) (hb : b ∈ bs)
    (hb' : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b c) = true :=
  clausesIT_imp_of_mem (by simpa only [eo_to_smt_mkImp] using mem_clausesOfIT_enables hs hb) hb' hc

theorem clausesIT_define_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c rhs : Term}
    (hs : Step.define c rhs ∈ r.fresh)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool)
    (hrhs : __smtx_typeof (__eo_to_smt rhs) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp c rhs) = true :=
  clausesIT_of_derives (.clause (mem_clausesOfIT_define hs) (.eqL .self .refl)) hc hrhs

theorem clausesIT_define_imp_symm {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {c rhs : Term}
    (hs : Step.define c rhs ∈ r.fresh)
    (hrhs : __smtx_typeof (__eo_to_smt rhs) = .Bool)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp rhs c) = true :=
  clausesIT_of_derives (.clause (mem_clausesOfIT_define hs) (.eqR .self .refl)) hrhs hc

theorem clausesIT_define_under {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c rhs : Term}
    (hs : Step.define c rhs ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (heq : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq c rhs)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq c rhs)) = true :=
  clausesIT_of_derives (.clause (mem_clausesOfIT_define hs) .self) hb heq

theorem clausesIT_root_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term}
    (hs : Step.root c ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b c) = true :=
  clausesIT_of_derives (.clause (mem_clausesOfIT_root hs) .self) hb hc

/-! ## `Derived` and `cyclic` clauses of `Enables` -/

theorem inConj_yields {C : List SmtTerm} {b : SmtTerm} :
    ∀ {m t : Term}, inConj m t = true → Yields C b (__eo_to_smt t) (__eo_to_smt m) := by
  intro m t hin
  fun_induction inConj m t with
  | case1 a rest ih =>
    rw [show Term.Apply (Term.Apply (Term.UOp UserOp.and) a) rest = Inox.Extend.mkAnd a rest
      from rfl, eo_to_smt_mkAnd]
    rcases Bool.or_eq_true_iff.mp hin with hm | hm
    · rw [← beq_iff_eq.mp hm]
      exact .andL .self
    · exact .andR (ih hm)
  | case2 t _ =>
    rw [← beq_iff_eq.mp hin]
    exact .self

theorem inConj_uderives {C : List SmtTerm} {S : List Lit} :
    ∀ {m t : Term}, inConj m t = true →
      UDerives C S (__eo_to_smt t, true) → UDerives C S (__eo_to_smt m, true) := by
  intro m t hin ht
  fun_induction inConj m t with
  | case1 a rest ih =>
    rw [show Term.Apply (Term.Apply (Term.UOp UserOp.and) a) rest = Inox.Extend.mkAnd a rest
      from rfl, eo_to_smt_mkAnd] at ht
    rcases Bool.or_eq_true_iff.mp hin with hm | hm
    · rw [← beq_iff_eq.mp hm]
      exact .andT_L ht
    · exact ih hm (.andT_R ht)
  | case2 t _ =>
    rw [← beq_iff_eq.mp hin]
    exact ht

/-- `clausesIT` accepts every `Derived` `Enables` clause whose defining equality is in
`clausesOfIT`. -/
theorem clausesIT_derived_of_mem {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {d : Derived}
    (hdef : SmtTerm.eq (__eo_to_smt d.blocker) (__eo_to_smt d.rhs) ∈
      Inox.Rules.clausesOfIT r Rf typed X)
    (hin : inConj d.target d.rhs = true)
    (hb : __smtx_typeof (__eo_to_smt d.blocker) = .Bool)
    (ht : __smtx_typeof (__eo_to_smt d.target) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X d.clause = true :=
  clausesIT_of_derives (.clause hdef (.eqL (inConj_yields hin) .refl)) hb ht

/-- `clausesIT` accepts every `Derived` `Enables` clause whose blocker has a plain `Define` step
in `r.fresh`. -/
theorem clausesIT_derived {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {d : Derived}
    (hdef : Step.define d.blocker d.rhs ∈ r.fresh)
    (hin : inConj d.target d.rhs = true)
    (hb : __smtx_typeof (__eo_to_smt d.blocker) = .Bool)
    (ht : __smtx_typeof (__eo_to_smt d.target) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X d.clause = true :=
  clausesIT_derived_of_mem (by simpa only [eo_to_smt_mkEq] using mem_clausesOfIT_define hdef)
    hin hb ht

/-- `clausesIT` accepts a later (`cyclic`) `Enables` clause `(=> b c)` whenever a chain of steps
makes `c` true under `b`. -/
theorem clausesIT_enables_cyclic {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b c : Term} (h : StepChain r b c)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b c) = true :=
  clausesIT_of_derives (h.derives (Rf := Rf) (typed := typed) (X := X)) hb hc

/-- `clausesIT` accepts a later (`cyclic`) `Enables` clause `(=> b c)` whenever a chain of steps
makes an earlier blocker `b0` of `c` true under `b`. -/
theorem clausesIT_enables_of_blocker {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b0 c : Term} {bs : List Term}
    (hs : Step.enables c bs ∈ r.fresh) (hb0 : b0 ∈ bs) (h : StepChain r b b0)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hc : __smtx_typeof (__eo_to_smt c) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b c) = true :=
  clausesIT_enables_cyclic (.enables hs hb0 h) hb hc

end Inox.Rules.Coverage
