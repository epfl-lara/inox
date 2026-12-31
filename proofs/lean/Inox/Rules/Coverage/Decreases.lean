/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Steps
public import Inox.Rules.Coverage.Read
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Decreases` rule

A `Decreases` rule states `(=> b d)` (when there is no `unless` argument) or `(=> b (or d u))`
(when an `unless` symbol `u` is given). This module proves:

* `decreases_read_none` and `decreases_read_unless`, the `ruleClauses_kernel` corollaries for
  `KRule.decreases`;
* `unconstrainedOk`, `unconstrainedOk_iff`, `mem_unconstrained_of_leftOpen`,
  `mem_unconstrained_of_typingConsts`, `mem_unconstrained_of_fact`, `unconstrained_sound_root`,
  and `freshB_unconstrained_root`, characterizing the Boolean `Step.root` steps emitted by
  `unconstrained`;
* `unitFact_decreases_or_right`, `unitFact_decreases_or_left`, `unitFact_decreases_or3_right`,
  `unitFact_decreases_or3_left`, and the `clausesIT_decreases_*` theorems showing that `clausesIT`
  accepts `(=> b (or d u))` (in both binary and right-nested `false`-terminated `or` form) when
  `u` is a `Step.root` (in particular from `unconstrained`) or when `u` or `d` is derived by
  unit propagation or `Step.define`, as well as `(=> b d)` without `unless` when `d` is derived
  by `Derives`, `DerivesG` (including peeling arbitrary non-`false` guards), `StepChain`,
  `UDerives`, `Step.root`, `Step.define`, or `entailedBy`.

What remains unproved is that Inox puts every `unless` symbol into `unconstrained` (and hence
into `r.fresh`), and the well-founded ordering of a function captured by a lambda when there is no
`unless` symbol (which holds under intensional equality by size, not under extensional equality,
where `() => f()` agrees with `f` on every input).
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## Reading `Decreases` rules (`ruleClauses_kernel`) -/

theorem decreases_read_none (b d : Logos.Sexp) :
    (do ruleClauses "Decreases" (← Arguments.make "Decreases" (KRule.decreases b d none).args)) =
      .ok [Inox.mkImplies b d] :=
  ruleClauses_kernel (.decreases b d none) trivial trivial

theorem decreases_read_unless (b d u : Logos.Sexp) :
    (do ruleClauses "Decreases" (← Arguments.make "Decreases" (KRule.decreases b d (some u)).args)) =
      .ok [Inox.mkImplies b (Inox.mkOr [d, u])] :=
  ruleClauses_kernel (.decreases b d (some u)) trivial trivial

/-! ## Root symbols emitted by `unconstrained` -/

/-- The filter predicate used by `unconstrained` to keep fresh Boolean symbols not mentioned in
`base`, `eqs`, or `fresh`. -/
def unconstrainedOk (eqs : List Equation) (base : List Term) (fresh : List Step) (c : Term) :
    Bool :=
  let namesB := addClauseNames {} (base ++ eqs.map (·.term))
  let consts := addClauseNames {} (fresh.map (·.const))
  match asConst (__eo_to_smt c) with
  | some (s, T) => T == SmtType.Bool && decide (Unreserved s) && !namesB.contains s &&
      !consts.contains s && eqs.all fun e => !e.params.contains (s, T)
  | none => false

theorem unconstrainedOk_iff (eqs : List Equation) (base : List Term) (fresh : List Step) (c : Term) :
    unconstrainedOk eqs base fresh c = true ↔
      ∃ s, asConst (__eo_to_smt c) = some (s, .Bool) ∧
        Unreserved s ∧
        (addClauseNames {} (base ++ eqs.map (·.term))).contains s = false ∧
        (addClauseNames {} (fresh.map (·.const))).contains s = false ∧
        ∀ e ∈ eqs, e.params.contains (s, .Bool) = false := by
  unfold unconstrainedOk
  cases h : asConst (__eo_to_smt c) with
  | none =>
    constructor
    · intro hf; cases hf
    · rintro ⟨_, hc, _⟩; cases hc
  | some p =>
    obtain ⟨s, T⟩ := p
    constructor
    · intro hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
        List.all_eq_true] at hf
      obtain ⟨⟨⟨⟨hT, hU⟩, hB⟩, hC⟩, hE⟩ := hf
      subst hT
      exact ⟨s, rfl, hU, hB, hC, hE⟩
    · rintro ⟨s', hc, hU, hB, hC, hE⟩
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
        List.all_eq_true]
      exact ⟨⟨⟨⟨trivial, hU⟩, hB⟩, hC⟩, hE⟩

theorem mem_unconstrained_of_leftOpen {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs facts leftOpen : List Term} {skip : Term → Bool} {c : Term}
    (hc : c ∈ leftOpen) (hskip : skip c = false)
    (hok : unconstrainedOk eqs base fresh c = true) :
    Step.root c ∈ unconstrained eqs base fresh defs facts skip leftOpen := by
  unfold unconstrained
  refine List.mem_map.mpr ⟨c, List.mem_eraseDups.mpr (List.mem_append_left _ ?_), rfl⟩
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨by rw [hskip]; rfl, hok⟩

theorem mem_unconstrained_of_typingConsts {eqs : List Equation} {base : List Term}
    {fresh : List Step} {defs facts leftOpen : List Term} {skip : Term → Bool}
    {lhs rhs c : Term}
    (hd : Inox.Extend.mkEq lhs rhs ∈ defs) (hc : c ∈ typingConsts rhs)
    (hok : unconstrainedOk eqs base fresh c = true) :
    Step.root c ∈ unconstrained eqs base fresh defs facts skip leftOpen := by
  unfold unconstrained
  refine List.mem_map.mpr ⟨c, List.mem_eraseDups.mpr (List.mem_append_right _ ?_), rfl⟩
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, hok⟩
  exact List.mem_flatMap.mpr ⟨Inox.Extend.mkEq lhs rhs, hd, hc⟩

theorem mem_unconstrained_of_fact {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs facts leftOpen : List Term} {skip : Term → Bool} {c g rhs : Term}
    (hc : ∃ i T, c = .UConst i T)
    (hf : Inox.Extend.mkImp g (Inox.Extend.mkEq c rhs) ∈ facts)
    (hskip : skip c = false) (hok : unconstrainedOk eqs base fresh c = true) :
    Step.root c ∈ unconstrained eqs base fresh defs facts skip leftOpen := by
  obtain ⟨i, T, rfl⟩ := hc
  unfold unconstrained
  refine List.mem_map.mpr ⟨.UConst i T, List.mem_eraseDups.mpr (List.mem_append_right _ ?_), rfl⟩
  refine List.mem_filter.mpr ⟨List.mem_append_right _ ?_, hok⟩
  refine List.mem_filterMap.mpr
    ⟨Inox.Extend.mkImp g (Inox.Extend.mkEq (.UConst i T) rhs), hf, ?_⟩
  change (if skip (Term.UConst i T) then none else some (Term.UConst i T)) = some (Term.UConst i T)
  exact ite_eq_right (by rw [hskip]; exact Bool.false_ne_true)

/-- Every step emitted by `unconstrained` is a `Step.root` of a symbol satisfying
`unconstrainedOk`. -/
theorem unconstrained_sound_root {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs facts leftOpen : List Term} {skip : Term → Bool} {st : Step}
    (h : st ∈ unconstrained eqs base fresh defs facts skip leftOpen) :
    ∃ c, st = Step.root c ∧ unconstrainedOk eqs base fresh c = true := by
  unfold unconstrained at h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  refine ⟨c, rfl, ?_⟩
  rcases List.mem_append.mp (List.mem_eraseDups.mp hc) with hc | hc
  · exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hc).2).2
  · exact (List.mem_filter.mp hc).2

theorem freshB_unconstrained_root {eqs : List Equation} {base : List Term} {fresh : List Step}
    {c : Term} {names : Std.HashSet native_String} {s : native_String}
    (hok : unconstrainedOk eqs base fresh c = true)
    (hc : __eo_to_smt c = .UConst s .Bool)
    (hn : names.contains s = false)
    (hbool : __smtx_typeof (__eo_to_smt c) = .Bool) :
    freshB (Step.root c) names = true := by
  obtain ⟨s', hconst, hU, -, -, -⟩ := (unconstrainedOk_iff eqs base fresh c).mp hok
  have hs : s' = s := by
    change asConst (__eo_to_smt c) = some (s', .Bool) at hconst
    rw [hc] at hconst
    cases hconst
    rfl
  subst hs
  exact freshB_root hc hU hn hbool

/-! ## Accepting `Decreases` clauses via `unitFact`, `hornFact`, and `clausesIT` -/

/-- `unitFact` accepts `(=> b (or d u))` whenever `u` is derived true from `b` true and
`(or d u)` false. -/
theorem unitFact_decreases_or_right {C : List SmtTerm} {b d u : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hor : __smtx_typeof (.or d u) = .Bool)
    (hu : UDerives C [(b, true), (.or d u, false)] (u, true)) :
    unitFact C (.imp b (.or d u)) = true :=
  unitFact_of_derives hb hor hu (.orF_R (.base (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- `unitFact` accepts `(=> b (or d u))` whenever `d` is derived true from `b` true and
`(or d u)` false. -/
theorem unitFact_decreases_or_left {C : List SmtTerm} {b d u : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hor : __smtx_typeof (.or d u) = .Bool)
    (hd : UDerives C [(b, true), (.or d u, false)] (d, true)) :
    unitFact C (.imp b (.or d u)) = true :=
  unitFact_of_derives hb hor hd (.orF_L (.base (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- `unitFact` accepts `(=> b (or d (or u false)))` whenever `u` is derived true from `b` true
and `(or d (or u false))` false. -/
theorem unitFact_decreases_or3_right {C : List SmtTerm} {b d u : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hor : __smtx_typeof (.or d (.or u (.Boolean false))) = .Bool)
    (hu : UDerives C [(b, true), (.or d (.or u (.Boolean false)), false)] (u, true)) :
    unitFact C (.imp b (.or d (.or u (.Boolean false)))) = true :=
  unitFact_of_derives hb hor hu
    (.orF_L (.orF_R (.base (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- `unitFact` accepts `(=> b (or d (or u false)))` whenever `d` is derived true from `b` true
and `(or d (or u false))` false. -/
theorem unitFact_decreases_or3_left {C : List SmtTerm} {b d u : SmtTerm}
    (hb : __smtx_typeof b = .Bool) (hor : __smtx_typeof (.or d (.or u (.Boolean false))) = .Bool)
    (hd : UDerives C [(b, true), (.or d (.or u (.Boolean false)), false)] (d, true)) :
    unitFact C (.imp b (.or d (.or u (.Boolean false)))) = true :=
  unitFact_of_derives hb hor hd (.orF_L (.base (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- `clausesIT` accepts a `Decreases` clause `(=> b φ)` translating to `(=> b (or d u))` whenever
the `unless` symbol `u` is a `Step.root` in `r.fresh`. -/
theorem clausesIT_decreases_unless_root {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ d u : Term}
    (hs : Step.root u ∈ r.fresh)
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (__eo_to_smt u))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp, hφ]
    exact unitFact_decreases_or_right hb (by rwa [← hφ]) (.clause (mem_clausesOfIT_root hs)))

/-- `clausesIT` accepts a `Decreases` clause `(=> b φ)` translating to
`(=> b (or d (or u false)))` whenever the `unless` symbol `u` is a `Step.root` in `r.fresh`. -/
theorem clausesIT_decreases_unless_root_nary {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ d u : Term}
    (hs : Step.root u ∈ r.fresh)
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (.or (__eo_to_smt u) (.Boolean false)))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp, hφ]
    exact unitFact_decreases_or3_right hb (by rwa [← hφ]) (.clause (mem_clausesOfIT_root hs)))

/-- `clausesIT` accepts a `Decreases` clause with `unless` symbol `u` when `u` comes from
`unconstrained` and the `unconstrained` roots are included in `r.fresh`. -/
theorem clausesIT_decreases_unless_unconstrained {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ d u : Term}
    {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs facts leftOpen : List Term} {skip : Term → Bool}
    (hu : Step.root u ∈ unconstrained eqs base fresh defs facts skip leftOpen)
    (hsub : ∀ st ∈ unconstrained eqs base fresh defs facts skip leftOpen, st ∈ r.fresh)
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (__eo_to_smt u))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_decreases_unless_root (hsub _ hu) hφ hb hφt

/-- N-ary `false`-terminated variant of `clausesIT_decreases_unless_unconstrained`. -/
theorem clausesIT_decreases_unless_unconstrained_nary {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b φ d u : Term}
    {eqs : List Equation} {base : List Term} {fresh : List Step}
    {defs facts leftOpen : List Term} {skip : Term → Bool}
    (hu : Step.root u ∈ unconstrained eqs base fresh defs facts skip leftOpen)
    (hsub : ∀ st ∈ unconstrained eqs base fresh defs facts skip leftOpen, st ∈ r.fresh)
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (.or (__eo_to_smt u) (.Boolean false)))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_decreases_unless_root_nary (hsub _ hu) hφ hb hφt

/-- `clausesIT` accepts `(=> b φ)` translating to `(=> b (or d u))` whenever `u` is derived true
by unit propagation from `b` true and `(or d u)` false. -/
theorem clausesIT_decreases_unless_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ d u : Term}
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (__eo_to_smt u))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hu : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.or (__eo_to_smt d) (__eo_to_smt u), false)] (__eo_to_smt u, true)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp, hφ]
    exact unitFact_decreases_or_right hb (by rwa [← hφ]) hu)

/-- `clausesIT` accepts `(=> b φ)` translating to `(=> b (or d u))` whenever `d` is derived true
by unit propagation from `b` true and `(or d u)` false. -/
theorem clausesIT_decreases_left_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ d u : Term}
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (__eo_to_smt u))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool)
    (hd : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.or (__eo_to_smt d) (__eo_to_smt u), false)] (__eo_to_smt d, true)) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp, hφ]
    exact unitFact_decreases_or_left hb (by rwa [← hφ]) hd)

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` whenever `d` is derived
from `b` in `clausesOfIT`. -/
theorem clausesIT_decreases_plain_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (h : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_of_derives h hb hd

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` whenever `d` is derived
true by unit propagation from `b` true and `d` false. -/
theorem clausesIT_decreases_plain_uderives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hd : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (__eo_to_smt d, false)] (__eo_to_smt d, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hdt : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_of_unitFact (by
    rw [eo_to_smt_mkImp]
    exact unitFact_of_derives hb hdt hd (.base (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- `clausesIT` accepts a `Decreases` clause `(=> b φ)` whenever it is already a member of
`clausesOfIT`. -/
theorem clausesIT_decreases_of_mem {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b φ : Term}
    (hm : SmtTerm.imp (__eo_to_smt b) (__eo_to_smt φ) ∈ Inox.Rules.clausesOfIT r Rf typed X)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_imp_of_mem hm hb hφ

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` whenever `d` is derived
from `b` by an extended chain `DerivesG` (including peeling arbitrary non-`false` guards refuted
by `isFalseP`). -/
theorem clausesIT_decreases_plain_derivesG {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (h : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_of_hornFact (by
    rw [eo_to_smt_mkImp]
    exact hornFact_of_derivesG h hb hd)

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` whenever a `StepChain`
reaches `d` from `b`. -/
theorem clausesIT_decreases_plain_stepChain {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hchain : StepChain r b d)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_derives (hchain.derives (Rf := Rf) (typed := typed) (X := X)) hb hd

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` by composing a
`StepChain` from `b` to `b'` with an extended chain `DerivesG` from `b'` to `d`. -/
theorem clausesIT_decreases_plain_transG {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b b' d : Term}
    (hchain : StepChain r b b')
    (hd : DerivesG (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b') (__eo_to_smt d))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hdt : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_derivesG
    (DerivesG.trans ((hchain.derives (Rf := Rf) (typed := typed) (X := X)).toG) hd) hb hdt

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` when `Step.root d` is in
`r.fresh`. -/
theorem clausesIT_decreases_plain_of_root {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.root d ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_root_imp hs hb hd

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` when `Step.define b d` is
in `r.fresh`. -/
theorem clausesIT_decreases_plain_of_define_imp {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.define b d ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_define_imp hs hb hd

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` when `Step.define d b` is
in `r.fresh`. -/
theorem clausesIT_decreases_plain_of_define_imp_symm {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.define d b ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_define_imp_symm hs hb hd

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` when
`Step.defineGuarded d b true` is in `r.fresh`. -/
theorem clausesIT_decreases_plain_of_defineGuarded {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hs : Step.defineGuarded d b (.Boolean true) ∈ r.fresh)
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hd : __smtx_typeof (__eo_to_smt d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  clausesIT_decreases_plain_derives
    (.clause (by
        have htrue : __eo_to_smt (Term.Boolean true) = .Boolean true := rfl
        simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq, htrue] using
          mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hs
            (φ := Inox.Extend.mkImp b (Inox.Extend.mkEq d (.Boolean true))) rfl)
      (.imp (.eqR .self .tru) .refl))
    hb hd

/-- `clausesIT` accepts a `Decreases` clause `(=> b d)` without `unless` whenever
`Inox.entailedBy` accepts it against `clausesOfIT` and `r.baseLits` (including transitive
equality congruence via `Inox.congB`). -/
theorem clausesIT_decreases_plain_entailedBy {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b d : Term}
    (hent : Inox.entailedBy [] (Inox.Rules.clausesOfIT r Rf typed X) r.baseLits
      (__eo_to_smt (Inox.Extend.mkImp b d)) = true) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b d) = true :=
  Inox.Rules.clausesIT_of_base (by
    unfold Inox.Rules.clausesBaseIT
    simp only [hent, Bool.true_or])

/-- `clausesIT` accepts `(=> b φ)` translating to `(=> b (or d u))` when `Step.root u' ∈ r.fresh`
and `Step.define u' u ∈ r.fresh`. -/
theorem clausesIT_decreases_unless_of_define_root {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {b φ d u u' : Term}
    (hr : Step.root u' ∈ r.fresh) (hd : Step.define u' u ∈ r.fresh)
    (hφ : __eo_to_smt φ = .or (__eo_to_smt d) (__eo_to_smt u))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφt : __smtx_typeof (__eo_to_smt φ) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b φ) = true :=
  clausesIT_decreases_unless_uderives hφ hb hφt
    (.eqT_L (.clause (by simpa only [eo_to_smt_mkEq] using mem_clausesOfIT_define hd))
      (.clause (mem_clausesOfIT_root hr)))

end Inox.Rules.Coverage
