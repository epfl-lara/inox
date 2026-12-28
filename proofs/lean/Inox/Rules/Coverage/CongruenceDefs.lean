/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Witness
public import Inox.Rules.Coverage.Congruence
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Congruence of quantifier instances under their definitions

`Congruence.lean` covers `verify` when equalities appear directly in the antecedent `p`. For two
quantifier instances `q1` and `q2` whose definitions are emitted by `Step.define` or
`Step.defineGuarded` in `r.fresh`, `clausesIT` also accepts `(=> b (= q1 q2))` via `hornSubst`
and `hornFact_refl` (when their substituted definitions agree) or via `clausesIT_of_chain` /
`unitFact` (when `X` supplies the equality of their definitions, or when both Boolean instances
are derived to the same truth value under `b`).

For transitivity across `(= q1 d1)`, `(= q2 d2)`, and `(= d1 d2)` under `clausesIT`, see
`clausesIT_cong_trans_of_derives`, `clausesIT_cong_trans_define`,
`clausesIT_cong_trans_defineGuarded`, `clausesIT_cong_bool_trans_{true,false}`, and
`clausesIT_cong_bool_of_defs_{true,false}`.

Note: `Inox.congB` itself does not perform transitivity across `(= q1 d1)`, `(= q2 d2)`, and
`(= d1 d2)` inside `verify`; closing that general case inside `verify` would require modifying
unowned `Inox/Terms.lean:4433-4439`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

/-- `clausesIT` covers `(=> b (= q1 q2))` when the definitions holding under `b` substitute both
`q1` and `q2` to the same term `d`. -/
theorem clausesIT_cong_same_def {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b q1 q2 : Term} {d : SmtTerm}
    (hsub : substituted r.fresh b (Inox.Extend.mkEq q1 q2) = .eq d d)
    (hs : GapSubstOk r.fresh b (Inox.Extend.mkEq q1 q2))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq q1 q2)) = .Bool)
    (hd : __smtx_typeof d = .Bool)
    (hdd : __smtx_typeof (SmtTerm.eq d d) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true := by
  have hh := hornFact_refl (C := Inox.Rules.clausesOfIT r Rf typed X) hb hd hdd
  have hsubB : hornSubst r.fresh (Inox.Rules.clausesOfIT r Rf typed X)
      (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true := by
    have hne : (substBindings r.fresh b).isEmpty = false := by
      cases h' : substBindings r.fresh b with
      | nil => exact absurd h' hs.1
      | cons _ _ => rfl
    simp only [Inox.Extend.mkImp, hornSubst, hne, Bool.not_false, hφ, decide_true, hs.2,
      Bool.true_and]
    change hornFact _ (.imp (__eo_to_smt b) (substituted r.fresh b (Inox.Extend.mkEq q1 q2))) = true
    rw [hsub]
    exact hh
  exact Inox.Rules.clausesIT_of_base (by simp [Inox.Rules.clausesBaseIT, hsubB])

/-- `clausesIT` covers `(=> b (= q1 q2))` when `X` holds `(=> k (= d1 d2))`, `b` reaches `k` along
a `StepChain`, and the definitions holding under `b` substitute `(= q1 q2)` to `(= d1 d2)`. -/
theorem clausesIT_cong_quant_of_X {r : TermSteps} {Rf : List Inox.Bridge.Refinement} {typed : Bool}
    {X : List SmtTerm} {b k q1 q2 : Term} {d1 d2 : SmtTerm}
    (hk : StepChain r b k)
    (hX : GapClause X (__eo_to_smt k) (.eq d1 d2))
    (hsub : substituted r.fresh b (Inox.Extend.mkEq q1 q2) = .eq d1 d2)
    (hs : GapSubstOk r.fresh b (Inox.Extend.mkEq q1 q2))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq q1 q2)) = .Bool)
    (hd : __smtx_typeof (SmtTerm.eq d1 d2) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_of_clause hk (by rw [hsub]; exact hX) hs hb hφ (by rw [hsub]; exact hd)

/-- `clausesIT` covers `(=> b (= q1 q2))` when `X` holds `(= d1 d2)` unconditionally and the
definitions holding under `b` substitute `(= q1 q2)` to `(= d1 d2)`. -/
theorem clausesIT_cong_quant_of_clause_eq {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 : Term} {d1 d2 : SmtTerm}
    (hX : SmtTerm.eq d1 d2 ∈ X)
    (hsub : substituted r.fresh b (Inox.Extend.mkEq q1 q2) = .eq d1 d2)
    (hs : GapSubstOk r.fresh b (Inox.Extend.mkEq q1 q2))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq q1 q2)) = .Bool)
    (hd : __smtx_typeof (SmtTerm.eq d1 d2) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_of_chain hs hb hφ (by rw [hsub]; exact hd)
    (by rw [hsub]; exact .clause (mem_clausesOfIT_X hX) .self)

/-- `clausesIT` covers `(=> b (= q1 q2))` for two Boolean quantifier instances when unit
propagation derives both `q1` and `q2` true under `b` and `(not (= q1 q2))`. -/
theorem clausesIT_cong_bool_both_true {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 : Term}
    (h1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (__eo_to_smt q1, true))
    (h2 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (__eo_to_smt q2, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true := by
  set C := Inox.Rules.clausesOfIT r Rf typed X
  set S : List Lit := [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
  obtain ⟨hcl, hsub⟩ := propagate_closed C S
  set R := propagate C S
  have h1R : (__eo_to_smt q1, true) ∈ R := h1.mem hcl hsub
  have h2R : (__eo_to_smt q2, true) ∈ R := h2.mem hcl hsub
  have heqR : (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2), false) ∈ R := hsub (by simp [S])
  have h2F : (__eo_to_smt q2, false) ∈ R :=
    hcl (.eq (__eo_to_smt q1) (__eo_to_smt q2), false) (List.mem_append_right _ heqR)
      (__eo_to_smt q2, false)
      (by
        have hk : known R (__eo_to_smt q1) true = true := known_of_mem h1R
        have hty : decide (__smtx_typeof (__eo_to_smt q2) = .Bool) = true := decide_eq_true hq2
        simp [ugive, hk, hty, mem_ugive_self])
  have hu : unitFact C (.imp (__eo_to_smt b) (.eq (__eo_to_smt q1) (__eo_to_smt q2))) = true := by
    simp only [unitFact, hb, heq, decide_true, Bool.true_and]
    exact clash_of_mem h2R h2F
  dsimp only [C] at hu
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  rw [hu]
  simp

/-- `clausesIT` covers `(=> b (= q1 q2))` for two Boolean quantifier instances when unit
propagation derives both `q1` and `q2` false under `b` and `(not (= q1 q2))`. -/
theorem clausesIT_cong_bool_both_false {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 : Term}
    (h1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (__eo_to_smt q1, false))
    (h2 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (__eo_to_smt q2, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true := by
  set C := Inox.Rules.clausesOfIT r Rf typed X
  set S : List Lit := [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
  obtain ⟨hcl, hsub⟩ := propagate_closed C S
  set R := propagate C S
  have h1R : (__eo_to_smt q1, false) ∈ R := h1.mem hcl hsub
  have h2R : (__eo_to_smt q2, false) ∈ R := h2.mem hcl hsub
  have heqR : (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2), false) ∈ R := hsub (by simp [S])
  have h2T : (__eo_to_smt q2, true) ∈ R :=
    hcl (.eq (__eo_to_smt q1) (__eo_to_smt q2), false) (List.mem_append_right _ heqR)
      (__eo_to_smt q2, true)
      (by
        have hk : known R (__eo_to_smt q1) false = true := known_of_mem h1R
        have hty : decide (__smtx_typeof (__eo_to_smt q2) = .Bool) = true := decide_eq_true hq2
        simp [ugive, hk, hty, mem_ugive_self])
  have hu : unitFact C (.imp (__eo_to_smt b) (.eq (__eo_to_smt q1) (__eo_to_smt q2))) = true := by
    simp only [unitFact, hb, heq, decide_true, Bool.true_and]
    exact clash_of_mem h2T h2R
  dsimp only [C] at hu
  refine Inox.Rules.clausesIT_of_base ?_
  simp only [Inox.Rules.clausesBaseIT, eo_to_smt_mkImp, eo_to_smt_mkEq]
  rw [hu]
  simp

/-- `clausesIT` covers `(=> b (= q1 q2))` when the definitions holding under `b` substitute
`q1 ↦ d1` and `q2 ↦ d2`, and `clausesOfIT` derives `(= d1 d2)` under `b`. -/
theorem clausesIT_cong_trans_of_derives {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 : Term} {d1 d2 : SmtTerm}
    (hd : Derives (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt b) (.eq d1 d2))
    (hsub : substituted r.fresh b (Inox.Extend.mkEq q1 q2) = .eq d1 d2)
    (hs : GapSubstOk r.fresh b (Inox.Extend.mkEq q1 q2))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq q1 q2)) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq d1 d2) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_of_chain hs hb hφ (by rw [hsub]; exact heq) (by rw [hsub]; exact hd)

/-- `clausesIT` covers `(=> b (= q1 q2))` across `(= q1 d1)`, `(= q2 d2)`, and an unguarded
`Step.define d1 d2` in `r.fresh`. -/
theorem clausesIT_cong_trans_define {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 d1 d2 : Term}
    (hdef : Step.define d1 d2 ∈ r.fresh)
    (hsub : substituted r.fresh b (Inox.Extend.mkEq q1 q2) =
      .eq (__eo_to_smt d1) (__eo_to_smt d2))
    (hs : GapSubstOk r.fresh b (Inox.Extend.mkEq q1 q2))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq q1 q2)) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt d1) (__eo_to_smt d2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_cong_trans_of_derives
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
          (φ := Inox.Extend.mkEq d1 d2) rfl) .self)
    hsub hs hb hφ heq

/-- `clausesIT` covers `(=> b (= q1 q2))` across `(= q1 d1)`, `(= q2 d2)`, and a guarded
`Step.defineGuarded d1 g d2` in `r.fresh` whose guard `g` follows from `b` along a `StepChain`. -/
theorem clausesIT_cong_trans_defineGuarded {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b g q1 q2 d1 d2 : Term}
    (hdef : Step.defineGuarded d1 g d2 ∈ r.fresh)
    (hg : StepChain r b g)
    (hsub : substituted r.fresh b (Inox.Extend.mkEq q1 q2) =
      .eq (__eo_to_smt d1) (__eo_to_smt d2))
    (hs : GapSubstOk r.fresh b (Inox.Extend.mkEq q1 q2))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hφ : __smtx_typeof (__eo_to_smt (Inox.Extend.mkEq q1 q2)) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt d1) (__eo_to_smt d2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_cong_trans_of_derives
    (.clause (by
      simpa only [eo_to_smt_mkImp, eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef
          (φ := Inox.Extend.mkImp g (Inox.Extend.mkEq d1 d2)) rfl)
      (.imp .self (hg.derives (Rf := Rf) (typed := typed) (X := X))))
    hsub hs hb hφ heq

/-- `clausesIT` covers `(=> b (= q1 q2))` for Boolean quantifier instances by transitivity across
`(= q1 d1)`, `(= q2 d2)`, and `(= d1 d2)` when unit propagation derives `d1` true. -/
theorem clausesIT_cong_bool_trans_true {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 : Term} {d1 d2 : SmtTerm}
    (h1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (.eq (__eo_to_smt q1) d1, true))
    (h2 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (.eq (__eo_to_smt q2) d2, true))
    (h12 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (.eq d1 d2, true))
    (hd1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (d1, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_cong_bool_both_true (.eqT_R h1 hd1) (.eqT_R h2 (.eqT_L h12 hd1)) hb hq2 heq

/-- `clausesIT` covers `(=> b (= q1 q2))` for Boolean quantifier instances by transitivity across
`(= q1 d1)`, `(= q2 d2)`, and `(= d1 d2)` when unit propagation derives `d1` false. -/
theorem clausesIT_cong_bool_trans_false {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 : Term} {d1 d2 : SmtTerm}
    (h1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (.eq (__eo_to_smt q1) d1, true))
    (h2 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (.eq (__eo_to_smt q2) d2, true))
    (h12 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (.eq d1 d2, true))
    (hd1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (d1, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_cong_bool_both_false (.eqT_R h1 hd1) (.eqT_R h2 (.eqT_L h12 hd1)) hb hq2 heq

/-- `clausesIT` covers `(=> b (= q1 q2))` directly from `Step.define` steps `(= q1 d1)`,
`(= q2 d2)`, and `(= d1 d2)` in `r.fresh` when unit propagation derives `d1` true. -/
theorem clausesIT_cong_bool_of_defs_true {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 d1 d2 : Term}
    (hdef1 : Step.define q1 d1 ∈ r.fresh)
    (hdef2 : Step.define q2 d2 ∈ r.fresh)
    (hdef12 : Step.define d1 d2 ∈ r.fresh)
    (hd1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (__eo_to_smt d1, true))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_cong_bool_trans_true
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef1
          (φ := Inox.Extend.mkEq q1 d1) rfl))
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef2
          (φ := Inox.Extend.mkEq q2 d2) rfl))
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef12
          (φ := Inox.Extend.mkEq d1 d2) rfl))
    hd1 hb hq2 heq

/-- `clausesIT` covers `(=> b (= q1 q2))` directly from `Step.define` steps `(= q1 d1)`,
`(= q2 d2)`, and `(= d1 d2)` in `r.fresh` when unit propagation derives `d1` false. -/
theorem clausesIT_cong_bool_of_defs_false {r : TermSteps} {Rf : List Inox.Bridge.Refinement}
    {typed : Bool} {X : List SmtTerm} {b q1 q2 d1 d2 : Term}
    (hdef1 : Step.define q1 d1 ∈ r.fresh)
    (hdef2 : Step.define q2 d2 ∈ r.fresh)
    (hdef12 : Step.define d1 d2 ∈ r.fresh)
    (hd1 : UDerives (Inox.Rules.clausesOfIT r Rf typed X)
      [(__eo_to_smt b, true), (.eq (__eo_to_smt q1) (__eo_to_smt q2), false)]
      (__eo_to_smt d1, false))
    (hb : __smtx_typeof (__eo_to_smt b) = .Bool)
    (hq2 : __smtx_typeof (__eo_to_smt q2) = .Bool)
    (heq : __smtx_typeof (SmtTerm.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool) :
    Inox.Rules.clausesIT r Rf typed X (Inox.Extend.mkImp b (Inox.Extend.mkEq q1 q2)) = true :=
  clausesIT_cong_bool_trans_false
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef1
          (φ := Inox.Extend.mkEq q1 d1) rfl))
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef2
          (φ := Inox.Extend.mkEq q2 d2) rfl))
    (.clause (by
      simpa only [eo_to_smt_mkEq] using
        mem_clausesOfIT_one (Rf := Rf) (typed := typed) (X := X) hdef12
          (φ := Inox.Extend.mkEq d1 d2) rfl))
    hd1 hb hq2 heq

end Inox.Rules.Coverage
