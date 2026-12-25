/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Extend
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The `Congruence` rule

A `Congruence` rule states `(=> (and p1 ... pn) r)`, where `p1 ... pn` are premises making the
equality `r` of two applications known. The verifier accepts equalities of congruent terms via
`congB` and `congEq`, under the literals `K` extracted by `lits` and `withUnits` (`verifyUnder`,
`verify`).

This module proves:

* `mem_of_known`, `known_of_mem_consistent`, and `known_append_of_some` for looking up literals;
* `eqKnown_of_known_left`, `eqKnown_of_known_right`, and `eqKnown_symm`;
* `congB_refl`, `congB_of_eqKnown`, `congB_app_same`, `congB_app`, `congB_apps_of`, and
  `congB_apps_same` for unary and multi-argument applications;
* `mem_lits_self`, `mem_lits_and_left`, `mem_lits_and_right`, `mem_lits_of_inConj`, and
  `mem_withUnits_of_mem`;
* `verify_congEq`, `verify_imp_congEq`, `verify_imp_congEq_apps_of`, and
  `verify_imp_congEq_apps_same` showing `verify` accepts the resulting congruence clause.

What remains unproved is that the literals of two quantifier instances also carry the definitions
needed to connect their arguments.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-! ## Literal lookup (`known`) -/

theorem mem_of_known {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (h : known K t = some b) : (t, b) ∈ K := by
  induction K with
  | nil => cases h
  | cons p ps ih =>
    cases p with
    | mk a v =>
      unfold known at h
      dsimp only at h
      by_cases heq : a = t
      · rw [ite_eq_left heq] at h
        cases h
        exact List.mem_cons.mpr (Or.inl (by rw [heq]))
      · rw [ite_eq_right heq] at h
        exact List.mem_cons_of_mem _ (ih h)

theorem known_of_mem_consistent {K : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (hmem : (t, b) ∈ K) (hcons : ∀ q ∈ K, q.1 = t → q.2 = b) :
    known K t = some b := by
  induction K with
  | nil => cases hmem
  | cons p ps ih =>
    unfold known
    by_cases heq : p.1 = t
    · rw [ite_eq_left heq, hcons p List.mem_cons_self heq]
    · rw [ite_eq_right heq]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd rfl heq
      · exact ih hmem' fun q hq => hcons q (List.mem_cons_of_mem _ hq)

theorem known_append_of_some {K1 K2 : List (SmtTerm × Bool)} {t : SmtTerm} {b : Bool}
    (h : known K1 t = some b) : known (K1 ++ K2) t = some b := by
  induction K1 with
  | nil => cases h
  | cons p ps ih =>
    rw [List.cons_append]
    unfold known at h ⊢
    by_cases heq : p.1 = t
    · rw [ite_eq_left heq] at h ⊢; exact h
    · rw [ite_eq_right heq] at h ⊢; exact ih h

/-! ## Equality literals (`eqKnown`) and congruence (`congB`) -/

theorem eqKnown_of_known_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : known K (.eq x y) = some true)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    eqKnown K x y = true := by
  simp [eqKnown, h, hn, hr]

theorem eqKnown_of_known_right {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : known K (.eq y x) = some true)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    eqKnown K x y = true := by
  simp [eqKnown, h, hn, hr]

theorem eqKnown_symm {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqKnown K x y = true)
    (hn : __smtx_typeof y ≠ .None) (hr : __smtx_typeof y ≠ .RegLan) :
    eqKnown K y x = true := by
  simp only [eqKnown, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1.symm, hn⟩, hr⟩

theorem congB_refl (K : List (SmtTerm × Bool)) (x : SmtTerm) : congB K x x = true := by
  cases x <;> simp [congB]

theorem congB_of_eqKnown {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqKnown K x y = true) : congB K x y = true := by
  cases x <;> simp [congB, h]

theorem congB_app_same {K : List (SmtTerm × Bool)} {f a b : SmtTerm}
    (hab : congB K a b = true) : congB K (.Apply f a) (.Apply f b) = true := by
  simp [congB, hab]

theorem congB_app {K : List (SmtTerm × Bool)} {f g a b : SmtTerm}
    (hf : plainHead f = true) (hg : plainHead g = true)
    (hfg : congB K f g = true) (hab : congB K a b = true) :
    congB K (.Apply f a) (.Apply g b) = true := by
  simp [congB, hf, hg, hfg, hab]

theorem plainHead_foldl_Apply {f : SmtTerm} (hf : plainHead f = true) :
    ∀ (as : List SmtTerm), plainHead (as.foldl .Apply f) = true
  | [] => hf
  | a :: as => plainHead_foldl_Apply (f := .Apply f a) rfl as

theorem congB_apps_of {K : List (SmtTerm × Bool)} :
    ∀ {as bs : List SmtTerm} {f g : SmtTerm},
      plainHead f = true → plainHead g = true → congB K f g = true →
      List.Forall₂ (fun a b => congB K a b = true) as bs →
      congB K (as.foldl .Apply f) (bs.foldl .Apply g) = true
  | [], [], _, _, _, _, hfg, .nil => hfg
  | a :: _, b :: _, f, g, hf, hg, hfg, .cons hab hrest =>
    congB_apps_of (f := .Apply f a) (g := .Apply g b) rfl rfl (congB_app hf hg hfg hab) hrest

theorem congB_apps_same {K : List (SmtTerm × Bool)} (f : SmtTerm)
    {as bs : List SmtTerm} (h : List.Forall₂ (fun a b => congB K a b = true) as bs) :
    congB K (as.foldl .Apply f) (bs.foldl .Apply f) = true := by
  cases h with
  | nil => exact congB_refl K f
  | @cons a b _ _ hab hrest =>
    exact congB_apps_of (f := .Apply f a) (g := .Apply f b) rfl rfl (congB_app_same hab) hrest

/-! ## Extracting premise literals (`lits`, `withUnits`) -/

theorem mem_lits_self (t : SmtTerm) (b : Bool) : (t, b) ∈ lits t b := by
  unfold lits
  exact List.mem_cons_self

theorem mem_lits_and_left {x y : SmtTerm} {l : SmtTerm × Bool} (h : l ∈ lits x true) :
    l ∈ lits (.and x y) true := by
  simp [lits, h]

theorem mem_lits_and_right {x y : SmtTerm} {l : SmtTerm × Bool} (h : l ∈ lits y true) :
    l ∈ lits (.and x y) true := by
  simp [lits, h]

theorem mem_lits_of_inConj {m t : Term} (hin : inConj m t = true) :
    (__eo_to_smt m, true) ∈ lits (__eo_to_smt t) true := by
  fun_induction inConj m t with
  | case1 a rest ih =>
    rw [show Term.Apply (Term.Apply (Term.UOp UserOp.and) a) rest = Inox.Extend.mkAnd a rest
      from rfl, eo_to_smt_mkAnd]
    rcases Bool.or_eq_true_iff.mp hin with hm | hm
    · rw [← beq_iff_eq.mp hm]
      exact mem_lits_and_left (mem_lits_self _ _)
    · exact mem_lits_and_right (ih hm)
  | case2 t _ =>
    rw [← beq_iff_eq.mp hin]
    exact mem_lits_self _ _

theorem mem_withUnits_of_mem (K : List (SmtTerm × Bool)) {l : SmtTerm × Bool} (h : l ∈ K) :
    l ∈ withUnits K :=
  List.mem_append_right _ h

/-! ## Verifying congruence clauses (`verify`, `verifyUnder`) -/

theorem congEq_of_congB {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : congB K x y = true) : congEq K (.eq x y) = true := h

theorem verify_congEq (eqs : List Equation) {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : congB K x y = true) : verify eqs K (.eq x y) = true := by
  simp [verify, congEq, h]

private theorem verifyUnder_match (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool))
    (p : SmtTerm) :
    verifyUnder k K p = match p with
      | .or p1 p2 => verifyUnder k K p1 && verifyUnder k K p2
      | p => (decide (red K p = .Boolean false) ||
          k (withUnits (lits (red K p) true ++ lits p true ++ K))) := by
  cases p <;> rfl

theorem verify_imp_congEq (eqs : List Equation) {K : List (SmtTerm × Bool)} {p x y : SmtTerm}
    (hp : __smtx_typeof p = .Bool) (hxy : __smtx_typeof (.eq x y) = .Bool)
    (hnor : ∀ a b, p ≠ .or a b)
    (h : congB (withUnits (lits (red K p) true ++ lits p true ++ K)) x y = true) :
    verify eqs K (.imp p (.eq x y)) = true := by
  rw [show verify eqs K (.imp p (.eq x y)) =
      (decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof (.eq x y) = .Bool) &&
        verifyUnder (fun K' => verify eqs K' (.eq x y)) K p) from rfl]
  simp only [hp, hxy, decide_true, Bool.true_and]
  rw [verifyUnder_match]
  split
  · next p1 p2 => exact absurd rfl (hnor p1 p2)
  · simp only [Bool.or_eq_true]
    exact .inr (verify_congEq eqs h)

theorem verify_imp_congEq_apps_of (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p f g : SmtTerm} {as bs : List SmtTerm}
    (hp : __smtx_typeof p = .Bool)
    (hxy : __smtx_typeof (.eq (as.foldl .Apply f) (bs.foldl .Apply g)) = .Bool)
    (hnor : ∀ a b, p ≠ .or a b)
    (hf : plainHead f = true) (hg : plainHead g = true)
    (hfg : congB (withUnits (lits (red K p) true ++ lits p true ++ K)) f g = true)
    (hargs : List.Forall₂
      (fun a b => congB (withUnits (lits (red K p) true ++ lits p true ++ K)) a b = true)
      as bs) :
    verify eqs K (.imp p (.eq (as.foldl .Apply f) (bs.foldl .Apply g))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_apps_of hf hg hfg hargs)

theorem verify_imp_congEq_apps_same (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p f : SmtTerm} {as bs : List SmtTerm}
    (hp : __smtx_typeof p = .Bool)
    (hxy : __smtx_typeof (.eq (as.foldl .Apply f) (bs.foldl .Apply f)) = .Bool)
    (hnor : ∀ a b, p ≠ .or a b)
    (hargs : List.Forall₂
      (fun a b => congB (withUnits (lits (red K p) true ++ lits p true ++ K)) a b = true)
      as bs) :
    verify eqs K (.imp p (.eq (as.foldl .Apply f) (bs.foldl .Apply f))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_apps_same f hargs)

end Inox.Rules.Coverage
