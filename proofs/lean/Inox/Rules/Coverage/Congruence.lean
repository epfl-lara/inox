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

What remains unproved inside `Inox.congB` / `verify` is transitivity across `(= q1 d1)`,
`(= q2 d2)`, and `(= d1 d2)` (which requires modifying `Inox/Terms.lean`); `CongruenceDefs.lean`
proves transitivity across those definitions for `clausesIT`.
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

/-! ## Monotonicity, `inConj` bridges, disjunctions, and quantifier equalities -/

theorem eqKnown_append_left {K1 K2 : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqKnown K1 x y = true) : eqKnown (K1 ++ K2) x y = true := by
  simp only [eqKnown, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1.imp known_append_of_some known_append_of_some, h.1.2⟩, h.2⟩

private theorem congB_of_ne_apply (K : List (SmtTerm × Bool)) {x y : SmtTerm}
    (hx : ∀ f a, x ≠ .Apply f a) :
    congB K x y = (decide (x = y) || eqKnown K x y) := by
  unfold congB
  split
  · next f a => exact absurd rfl (hx f a)
  · rfl

theorem congB_mono {K K' : List (SmtTerm × Bool)}
    (hm : ∀ x y, eqKnown K x y = true → eqKnown K' x y = true)
    (x y : SmtTerm) (h : congB K x y = true) : congB K' x y = true := by
  by_cases hx : ∃ f a, x = .Apply f a
  · obtain ⟨f, a, rfl⟩ := hx
    simp only [congB, Bool.or_eq_true] at h ⊢
    rcases h with (hs | he) | hrec
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr (hm _ _ he))
    · right
      by_cases hy : ∃ g b, y = .Apply g b
      · obtain ⟨g, b, rfl⟩ := hy
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hrec ⊢
        exact ⟨hrec.1.imp id fun ⟨⟨hpf, hpg⟩, hfg⟩ => ⟨⟨hpf, hpg⟩, congB_mono hm f g hfg⟩,
          congB_mono hm a b hrec.2⟩
      · have hny : ∀ g b, y ≠ .Apply g b := fun g b h' => hy ⟨g, b, h'⟩
        split at hrec
        · next g b => exact absurd rfl (hny g b)
        · cases hrec
  · have hnx : ∀ f a, x ≠ .Apply f a := fun f a h' => hx ⟨f, a, h'⟩
    rw [congB_of_ne_apply K hnx] at h
    rw [congB_of_ne_apply K' hnx]
    simp only [Bool.or_eq_true] at h ⊢
    exact h.imp id (hm _ _)
termination_by x

theorem congB_append_left {K1 K2 : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : congB K1 x y = true) : congB (K1 ++ K2) x y = true :=
  congB_mono (fun _ _ => eqKnown_append_left) x y h

theorem eqKnown_of_mem_consistent {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hmem : (SmtTerm.eq x y, true) ∈ K)
    (hcons : ∀ q ∈ K, q.1 = .eq x y → q.2 = true)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    eqKnown K x y = true :=
  eqKnown_of_known_left (known_of_mem_consistent hmem hcons) hn hr

theorem eqKnown_of_mem_consistent_symm {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (hmem : (SmtTerm.eq y x, true) ∈ K)
    (hcons : ∀ q ∈ K, q.1 = .eq y x → q.2 = true)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    eqKnown K x y = true :=
  eqKnown_of_known_right (known_of_mem_consistent hmem hcons) hn hr

theorem congB_of_eqKnown_symm {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqKnown K y x = true)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    congB K x y = true :=
  congB_of_eqKnown (eqKnown_symm h hn hr)

theorem mem_under_of_inConj {K : List (SmtTerm × Bool)} {m p : Term}
    (hin : inConj m p = true) :
    (__eo_to_smt m, true) ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K) :=
  mem_withUnits_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (mem_lits_of_inConj hin)))

theorem eqKnown_under_of_inConj {K : List (SmtTerm × Bool)} {p x y : Term}
    (hin : inConj (Inox.Extend.mkEq x y) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt x) (__eo_to_smt y) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    eqKnown (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K))
      (__eo_to_smt x) (__eo_to_smt y) = true :=
  eqKnown_of_mem_consistent
    (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) hin) hcons hn hr

theorem eqKnown_under_of_inConj_symm {K : List (SmtTerm × Bool)} {p x y : Term}
    (hin : inConj (Inox.Extend.mkEq y x) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt y) (__eo_to_smt x) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    eqKnown (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K))
      (__eo_to_smt x) (__eo_to_smt y) = true :=
  eqKnown_of_mem_consistent_symm
    (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) hin) hcons hn hr

theorem congB_under_of_inConj {K : List (SmtTerm × Bool)} {p x y : Term}
    (hin : inConj (Inox.Extend.mkEq x y) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt x) (__eo_to_smt y) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    congB (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K))
      (__eo_to_smt x) (__eo_to_smt y) = true :=
  congB_of_eqKnown (eqKnown_under_of_inConj hin hcons hn hr)

theorem congB_under_of_inConj_symm {K : List (SmtTerm × Bool)} {p x y : Term}
    (hin : inConj (Inox.Extend.mkEq y x) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt y) (__eo_to_smt x) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    congB (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K))
      (__eo_to_smt x) (__eo_to_smt y) = true :=
  congB_of_eqKnown (eqKnown_under_of_inConj_symm hin hcons hn hr)

/-- `verify` accepts `(=> p (= x y))` when `(= x y)` appears as a conjunct of the non-`or`
antecedent `p`. -/
theorem verify_imp_congEq_of_inConj (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p x y : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (__eo_to_smt x) (__eo_to_smt y)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hin : inConj (Inox.Extend.mkEq x y) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt x) (__eo_to_smt y) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt x) (__eo_to_smt y))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_under_of_inConj hin hcons hn hr)

private theorem forall₂_congB_of_inConj {K : List (SmtTerm × Bool)} {p : Term}
    {as bs : List Term}
    (hargs : List.Forall₂ (fun a b =>
      inConj (Inox.Extend.mkEq a b) p = true ∧
      (∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
        q.1 = .eq (__eo_to_smt a) (__eo_to_smt b) → q.2 = true) ∧
      __smtx_typeof (__eo_to_smt a) ≠ .None ∧ __smtx_typeof (__eo_to_smt a) ≠ .RegLan) as bs) :
    List.Forall₂
      (fun a b => congB (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K)) a b = true)
      (as.map __eo_to_smt) (bs.map __eo_to_smt) := by
  induction hargs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (congB_under_of_inConj h.1 h.2.1 h.2.2.1 h.2.2.2) ih

/-- `verify` accepts `(=> p (= (f as...) (f bs...)))` when each argument equality `(= a b)`
appears as a conjunct of the non-`or` antecedent `p`. -/
theorem verify_imp_congEq_apps_same_of_inConj (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p : Term} {f : SmtTerm} {as bs : List Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq ((as.map __eo_to_smt).foldl .Apply f)
      ((bs.map __eo_to_smt).foldl .Apply f)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hargs : List.Forall₂ (fun a b =>
      inConj (Inox.Extend.mkEq a b) p = true ∧
      (∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
        q.1 = .eq (__eo_to_smt a) (__eo_to_smt b) → q.2 = true) ∧
      __smtx_typeof (__eo_to_smt a) ≠ .None ∧ __smtx_typeof (__eo_to_smt a) ≠ .RegLan) as bs) :
    verify eqs K (.imp (__eo_to_smt p) (.eq ((as.map __eo_to_smt).foldl .Apply f)
      ((bs.map __eo_to_smt).foldl .Apply f))) = true :=
  verify_imp_congEq_apps_same eqs hp hxy hnor (forall₂_congB_of_inConj hargs)

/-- `verify` accepts `(=> p (= (f as...) (g bs...)))` when `(= f g)` and every argument equality
appear as conjuncts of the non-`or` antecedent `p`. -/
theorem verify_imp_congEq_apps_of_inConj (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p f g : Term} {as bs : List Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq ((as.map __eo_to_smt).foldl .Apply (__eo_to_smt f))
      ((bs.map __eo_to_smt).foldl .Apply (__eo_to_smt g))) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hf : plainHead (__eo_to_smt f) = true) (hg : plainHead (__eo_to_smt g) = true)
    (hfg_in : inConj (Inox.Extend.mkEq f g) p = true)
    (hfg_cons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt f) (__eo_to_smt g) → q.2 = true)
    (hf_n : __smtx_typeof (__eo_to_smt f) ≠ .None) (hf_r : __smtx_typeof (__eo_to_smt f) ≠ .RegLan)
    (hargs : List.Forall₂ (fun a b =>
      inConj (Inox.Extend.mkEq a b) p = true ∧
      (∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
        q.1 = .eq (__eo_to_smt a) (__eo_to_smt b) → q.2 = true) ∧
      __smtx_typeof (__eo_to_smt a) ≠ .None ∧ __smtx_typeof (__eo_to_smt a) ≠ .RegLan) as bs) :
    verify eqs K (.imp (__eo_to_smt p) (.eq ((as.map __eo_to_smt).foldl .Apply (__eo_to_smt f))
      ((bs.map __eo_to_smt).foldl .Apply (__eo_to_smt g)))) = true :=
  verify_imp_congEq_apps_of eqs hp hxy hnor hf hg
    (congB_under_of_inConj hfg_in hfg_cons hf_n hf_r) (forall₂_congB_of_inConj hargs)

/-- `verify` accepts `(=> (or p1 p2) (= x y))` when `verifyUnder` accepts each disjunct. -/
theorem verify_imp_congEq_or (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p1 p2 x y : SmtTerm}
    (hp : __smtx_typeof (.or p1 p2) = .Bool) (hxy : __smtx_typeof (.eq x y) = .Bool)
    (h1 : verifyUnder (fun K' => verify eqs K' (.eq x y)) K p1 = true)
    (h2 : verifyUnder (fun K' => verify eqs K' (.eq x y)) K p2 = true) :
    verify eqs K (.imp (.or p1 p2) (.eq x y)) = true := by
  rw [show verify eqs K (.imp (.or p1 p2) (.eq x y)) =
      (decide (__smtx_typeof (.or p1 p2) = .Bool) && decide (__smtx_typeof (.eq x y) = .Bool) &&
        verifyUnder (fun K' => verify eqs K' (.eq x y)) K (.or p1 p2)) from rfl]
  simp only [hp, hxy, decide_true, Bool.true_and]
  rw [verifyUnder_match]
  simp [h1, h2]

/-- Two quantifier instances equated directly in a non-`or` antecedent `p` make any application of
the same function head `f` to them congruent under `verify`. -/
theorem verify_imp_congEq_quant_eq (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p q1 q2 : Term} {f : SmtTerm}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (.Apply f (__eo_to_smt q1)) (.Apply f (__eo_to_smt q2))) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hin : inConj (Inox.Extend.mkEq q1 q2) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt q1) (__eo_to_smt q2) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt q1) ≠ .None) (hr : __smtx_typeof (__eo_to_smt q1) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p)
      (.eq (.Apply f (__eo_to_smt q1)) (.Apply f (__eo_to_smt q2)))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_app_same (congB_under_of_inConj hin hcons hn hr))

/-- Symmetric form of `verify_imp_congEq_of_inConj`: `verify` accepts `(=> p (= x y))` when
`(= y x)` appears as a conjunct of the non-`or` antecedent `p`. -/
theorem verify_imp_congEq_of_inConj_symm (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p x y : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (__eo_to_smt x) (__eo_to_smt y)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hin : inConj (Inox.Extend.mkEq y x) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt y) (__eo_to_smt x) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt x) (__eo_to_smt y))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_under_of_inConj_symm hin hcons hn hr)

/-- Symmetric form of `verify_imp_congEq_quant_eq`. -/
theorem verify_imp_congEq_quant_eq_symm (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p q1 q2 : Term} {f : SmtTerm}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (.Apply f (__eo_to_smt q1)) (.Apply f (__eo_to_smt q2))) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hin : inConj (Inox.Extend.mkEq q2 q1) p = true)
    (hcons : ∀ q ∈ withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K),
      q.1 = .eq (__eo_to_smt q2) (__eo_to_smt q1) → q.2 = true)
    (hn : __smtx_typeof (__eo_to_smt q1) ≠ .None) (hr : __smtx_typeof (__eo_to_smt q1) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p)
      (.eq (.Apply f (__eo_to_smt q1)) (.Apply f (__eo_to_smt q2)))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_app_same (congB_under_of_inConj_symm hin hcons hn hr))

end Inox.Rules.Coverage
