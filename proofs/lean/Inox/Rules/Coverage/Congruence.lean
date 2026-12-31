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
* `eqNeighbors_of_mem_left`, `eqNeighbors_of_mem_right`, `eqReach_refl`, `eqReach_of_chain1`,
  `eqReach_of_eqKnown`, `eqReach_of_chain2`, `eqReach_of_chain2_right`, `eqReach_append_left`,
  and `eqReach_trans_defs` for transitive equality reachability (`eqReach`, wired directly into
  `Inox.congB` and `Inox.verify` for all sorts except `.None` and `.RegLan`, whose equality is
  not value equality);
* `congB_refl`, `congB_of_eqReach`, `congB_of_eqKnown`, `congB_app_same`, `congB_app`,
  `congB_apps_of`, `congB_apps_same`, `congB_mono`, `congB_append_left`, and `congB_trans_defs`
  for unary, multi-argument, and transitive congruence;
* `mem_lits_self`, `mem_lits_and_left`, `mem_lits_and_right`, `mem_lits_of_inConj`, and
  `mem_withUnits_of_mem`;
* `verify_congEq`, `verify_imp_congEq`, `verify_imp_congEq_apps_of`,
  `verify_imp_congEq_apps_same`, `verify_imp_congEq_trans_defs`, and
  `verify_imp_congEq_quant_defs` showing `verify` accepts the resulting congruence clause.

Soundness of `eqNeighbors`, `eqReachAux`, `eqReach`, and `congB` (and hence `verify` / `verifyS`)
lives directly in `Inox/Instances.lean`.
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

/-! ## Transitive equality reachability (`eqNeighbors`, `eqReach`) -/

theorem eqNeighbors_of_mem_left {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : (SmtTerm.eq x y, true) ∈ K)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    y ∈ eqNeighbors K x := by
  unfold eqNeighbors
  rw [ite_eq_left ⟨hn, hr⟩]
  exact List.mem_filterMap.mpr ⟨(.eq x y, true), h, by dsimp only; rw [ite_eq_left rfl]⟩

theorem eqNeighbors_of_mem_right {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : (SmtTerm.eq y x, true) ∈ K)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    y ∈ eqNeighbors K x := by
  unfold eqNeighbors
  rw [ite_eq_left ⟨hn, hr⟩]
  refine List.mem_filterMap.mpr ⟨(.eq y x, true), h, ?_⟩
  dsimp only
  by_cases heq : y = x
  · rw [ite_eq_left heq, heq]
  · rw [ite_eq_right heq, ite_eq_left rfl]

theorem eqNeighbors_append_left {K1 K2 : List (SmtTerm × Bool)} {x z : SmtTerm}
    (h : z ∈ eqNeighbors K1 x) : z ∈ eqNeighbors (K1 ++ K2) x := by
  unfold eqNeighbors at h ⊢
  by_cases ht : __smtx_typeof x ≠ .None ∧ __smtx_typeof x ≠ .RegLan
  · rw [ite_eq_left ht] at h ⊢
    obtain ⟨p, hp, hpz⟩ := List.mem_filterMap.mp h
    exact List.mem_filterMap.mpr ⟨p, List.mem_append_left _ hp, hpz⟩
  · rw [ite_eq_right ht] at h; cases h

theorem eqReachAux_refl (K : List (SmtTerm × Bool)) (n : Nat) (seen : List SmtTerm) (x : SmtTerm) :
    eqReachAux K n seen x x = true := by
  cases n <;> simp [eqReachAux]

theorem eqReachAux_of_step {K : List (SmtTerm × Bool)} {n : Nat} {seen : List SmtTerm}
    {x z y : SmtTerm} (hseen : x ∉ seen) (hz : z ∈ eqNeighbors K x)
    (hzy : eqReachAux K n (x :: seen) z y = true) :
    eqReachAux K (n + 1) seen x y = true := by
  simp only [eqReachAux, Bool.or_eq_true]
  right
  rw [ite_eq_right hseen]
  exact List.any_eq_true.mpr ⟨z, hz, hzy⟩

theorem eqReachAux_mono {K1 K2 : List (SmtTerm × Bool)}
    (hn : ∀ x z, z ∈ eqNeighbors K1 x → z ∈ eqNeighbors K2 x) :
    ∀ {n1 n2 : Nat} {seen : List SmtTerm} {x y : SmtTerm},
      n1 ≤ n2 → eqReachAux K1 n1 seen x y = true → eqReachAux K2 n2 seen x y = true
  | 0, n2, seen, x, y, _, h => by
    simp only [eqReachAux, decide_eq_true_eq] at h
    rw [h]
    exact eqReachAux_refl K2 n2 seen y
  | n1 + 1, 0, _, _, _, hle, _ => by omega
  | n1 + 1, n2 + 1, seen, x, y, hle, h => by
    simp only [eqReachAux, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · right
      by_cases hs : x ∈ seen
      · rw [ite_eq_left hs] at h; cases h
      · rw [ite_eq_right hs] at h ⊢
        obtain ⟨z, hz, hzy⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr
          ⟨z, hn x z hz, eqReachAux_mono hn (Nat.le_of_succ_le_succ hle) hzy⟩

theorem eqReach_refl (K : List (SmtTerm × Bool)) (x : SmtTerm) : eqReach K x x = true :=
  eqReachAux_refl K K.length [] x

theorem eqReach_append_left {K1 K2 : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqReach K1 x y = true) : eqReach (K1 ++ K2) x y = true :=
  eqReachAux_mono (fun _ _ => eqNeighbors_append_left)
    (by rw [List.length_append]; exact Nat.le_add_right _ _) h

private theorem length_ge_two_of_mem {α : Type} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : 2 ≤ l.length := by
  cases l with
  | nil => cases ha
  | cons x xs =>
    simp only [List.length_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · have := List.length_pos_of_mem hb'; omega
    · have := List.length_pos_of_mem ha'; omega

private theorem length_ge_three_of_mem {α : Type} [DecidableEq α] {l : List α} {a b c : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ l.length := by
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hc' : c ∈ l.erase a := (List.mem_erase_of_ne hac.symm).mpr hc
  have h2 : 2 ≤ (l.erase a).length := length_ge_two_of_mem hb' hc' hbc
  have hl : (l.erase a).length = l.length - 1 := List.length_erase_of_mem ha
  omega

theorem eqReach_of_chain1 {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : (SmtTerm.eq x y, true) ∈ K ∨ (SmtTerm.eq y x, true) ∈ K)
    (hn : __smtx_typeof x ≠ .None) (hr : __smtx_typeof x ≠ .RegLan) :
    eqReach K x y = true := by
  have hpos : 0 < K.length := by
    rcases h with h | h <;> exact List.length_pos_of_mem h
  obtain ⟨k, hk⟩ : ∃ k, K.length = k + 1 := ⟨K.length - 1, by omega⟩
  unfold eqReach
  rw [hk]
  have hz : y ∈ eqNeighbors K x :=
    h.elim (fun h1 => eqNeighbors_of_mem_left h1 hn hr) (fun h2 => eqNeighbors_of_mem_right h2 hn hr)
  exact eqReachAux_of_step (by simp) hz (eqReachAux_refl K k [x] y)

theorem eqReach_of_eqKnown {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqKnown K x y = true) : eqReach K x y = true := by
  simp only [eqKnown, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hn⟩, hr⟩ := h
  exact eqReach_of_chain1 (hk.imp mem_of_known mem_of_known) hn hr

theorem eqReach_of_chain2 {K : List (SmtTerm × Bool)} {a b c : SmtTerm}
    (h1 : (SmtTerm.eq a b, true) ∈ K) (h2 : (SmtTerm.eq b c, true) ∈ K)
    (hna : __smtx_typeof a ≠ .None) (hra : __smtx_typeof a ≠ .RegLan)
    (hnb : __smtx_typeof b ≠ .None) (hrb : __smtx_typeof b ≠ .RegLan) :
    eqReach K a c = true := by
  by_cases hac : a = c
  · rw [hac]; exact eqReach_refl K c
  by_cases hab : a = b
  · rw [hab]; exact eqReach_of_chain1 (Or.inl h2) hnb hrb
  by_cases hbc : b = c
  · rw [← hbc]; exact eqReach_of_chain1 (Or.inl h1) hna hra
  have hne : (SmtTerm.eq a b, true) ≠ (SmtTerm.eq b c, true) := fun h => by
    injection h with h' _
    injection h' with ha' _
    exact hab ha'
  have hlen : 2 ≤ K.length := length_ge_two_of_mem h1 h2 hne
  obtain ⟨k, hk⟩ : ∃ k, K.length = k + 2 := ⟨K.length - 2, by omega⟩
  unfold eqReach
  rw [hk]
  exact eqReachAux_of_step (by simp) (eqNeighbors_of_mem_left h1 hna hra)
    (eqReachAux_of_step (by simp [Ne.symm hab]) (eqNeighbors_of_mem_left h2 hnb hrb)
      (eqReachAux_refl K k [b, a] c))

theorem eqReach_of_chain2_right {K : List (SmtTerm × Bool)} {a b c : SmtTerm}
    (h1 : (SmtTerm.eq a b, true) ∈ K) (h2 : (SmtTerm.eq c b, true) ∈ K)
    (hna : __smtx_typeof a ≠ .None) (hra : __smtx_typeof a ≠ .RegLan)
    (hnb : __smtx_typeof b ≠ .None) (hrb : __smtx_typeof b ≠ .RegLan) :
    eqReach K a c = true := by
  by_cases hac : a = c
  · rw [hac]; exact eqReach_refl K c
  by_cases hab : a = b
  · rw [hab]; exact eqReach_of_chain1 (Or.inr h2) hnb hrb
  by_cases hbc : b = c
  · rw [← hbc]; exact eqReach_of_chain1 (Or.inl h1) hna hra
  have hne : (SmtTerm.eq a b, true) ≠ (SmtTerm.eq c b, true) := fun h => by
    injection h with h' _
    injection h' with ha' _
    exact hac ha'
  have hlen : 2 ≤ K.length := length_ge_two_of_mem h1 h2 hne
  obtain ⟨k, hk⟩ : ∃ k, K.length = k + 2 := ⟨K.length - 2, by omega⟩
  unfold eqReach
  rw [hk]
  exact eqReachAux_of_step (by simp) (eqNeighbors_of_mem_left h1 hna hra)
    (eqReachAux_of_step (by simp [Ne.symm hab]) (eqNeighbors_of_mem_right h2 hnb hrb)
      (eqReachAux_refl K k [b, a] c))

/-- `eqReach` proves transitivity across `(= q1 d1)`, `(= q2 d2)`, and `(= d1 d2)` in `K`,
including all degenerate cases where terms coincide. -/
theorem eqReach_trans_defs {K : List (SmtTerm × Bool)} {q1 q2 d1 d2 : SmtTerm}
    (h1 : (SmtTerm.eq q1 d1, true) ∈ K)
    (h2 : (SmtTerm.eq q2 d2, true) ∈ K)
    (h3 : (SmtTerm.eq d1 d2, true) ∈ K)
    (hnq1 : __smtx_typeof q1 ≠ .None) (hrq1 : __smtx_typeof q1 ≠ .RegLan)
    (hnd1 : __smtx_typeof d1 ≠ .None) (hrd1 : __smtx_typeof d1 ≠ .RegLan)
    (hnd2 : __smtx_typeof d2 ≠ .None) (hrd2 : __smtx_typeof d2 ≠ .RegLan) :
    eqReach K q1 q2 = true := by
  by_cases hqq : q1 = q2
  · rw [hqq]; exact eqReach_refl K q2
  by_cases hq1d1 : q1 = d1
  · rw [hq1d1]; exact eqReach_of_chain2_right h3 h2 hnd1 hrd1 hnd2 hrd2
  by_cases hd1d2 : d1 = d2
  · rw [hd1d2] at h1; exact eqReach_of_chain2_right h1 h2 hnq1 hrq1 hnd2 hrd2
  by_cases hd2q2 : d2 = q2
  · rw [hd2q2] at h3; exact eqReach_of_chain2 h1 h3 hnq1 hrq1 hnd1 hrd1
  by_cases hq1d2 : q1 = d2
  · rw [hq1d2]; exact eqReach_of_chain1 (Or.inr h2) hnd2 hrd2
  by_cases hd1q2 : d1 = q2
  · rw [← hd1q2]; exact eqReach_of_chain1 (Or.inl h1) hnq1 hrq1
  have h12 : (SmtTerm.eq q1 d1, true) ≠ (SmtTerm.eq q2 d2, true) := fun h => by
    injection h with h' _; injection h' with ha _; exact hqq ha
  have h13 : (SmtTerm.eq q1 d1, true) ≠ (SmtTerm.eq d1 d2, true) := fun h => by
    injection h with h' _; injection h' with ha _; exact hq1d1 ha
  have h23 : (SmtTerm.eq q2 d2, true) ≠ (SmtTerm.eq d1 d2, true) := fun h => by
    injection h with h' _; injection h' with ha _; exact hd1q2 ha.symm
  have hlen : 3 ≤ K.length := length_ge_three_of_mem h1 h2 h3 h12 h13 h23
  obtain ⟨k, hk⟩ : ∃ k, K.length = k + 3 := ⟨K.length - 3, by omega⟩
  unfold eqReach
  rw [hk]
  exact eqReachAux_of_step (by simp) (eqNeighbors_of_mem_left h1 hnq1 hrq1)
    (eqReachAux_of_step (by simp [Ne.symm hq1d1]) (eqNeighbors_of_mem_left h3 hnd1 hrd1)
      (eqReachAux_of_step (by simp [Ne.symm hd1d2, Ne.symm hq1d2])
        (eqNeighbors_of_mem_right h2 hnd2 hrd2)
        (eqReachAux_refl K k [d2, d1, q1] q2)))

theorem congB_refl (K : List (SmtTerm × Bool)) (x : SmtTerm) : congB K x x = true := by
  cases x <;> simp [congB]

theorem congB_of_eqReach {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqReach K x y = true) : congB K x y = true := by
  cases x <;> simp [congB, h]

theorem congB_of_eqKnown {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : eqKnown K x y = true) : congB K x y = true :=
  congB_of_eqReach (eqReach_of_eqKnown h)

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
    congB K x y = (decide (x = y) || eqReach K x y) := by
  unfold congB
  split
  · next f a => exact absurd rfl (hx f a)
  · rfl

theorem congB_mono {K K' : List (SmtTerm × Bool)}
    (hm : ∀ x y, eqReach K x y = true → eqReach K' x y = true)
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
  congB_mono (fun _ _ => eqReach_append_left) x y h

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

/-! ## Transitive congruence for `Inox.congB` and `Inox.verify` (all non-`RegLan` sorts) -/

/-- `congB` accepts `(= a c)` across `(= a b)` and `(= b c)` in `K`, with no consistency premise. -/
theorem congB_of_chain2 {K : List (SmtTerm × Bool)} {a b c : SmtTerm}
    (h1 : (SmtTerm.eq a b, true) ∈ K) (h2 : (SmtTerm.eq b c, true) ∈ K)
    (hna : __smtx_typeof a ≠ .None) (hra : __smtx_typeof a ≠ .RegLan)
    (hnb : __smtx_typeof b ≠ .None) (hrb : __smtx_typeof b ≠ .RegLan) :
    congB K a c = true :=
  congB_of_eqReach (eqReach_of_chain2 h1 h2 hna hra hnb hrb)

/-- `congB` accepts `(= a c)` across `(= a b)` and `(= c b)` in `K`, with no consistency premise. -/
theorem congB_of_chain2_right {K : List (SmtTerm × Bool)} {a b c : SmtTerm}
    (h1 : (SmtTerm.eq a b, true) ∈ K) (h2 : (SmtTerm.eq c b, true) ∈ K)
    (hna : __smtx_typeof a ≠ .None) (hra : __smtx_typeof a ≠ .RegLan)
    (hnb : __smtx_typeof b ≠ .None) (hrb : __smtx_typeof b ≠ .RegLan) :
    congB K a c = true :=
  congB_of_eqReach (eqReach_of_chain2_right h1 h2 hna hra hnb hrb)

/-- `congB` accepts `(= q1 q2)` across `(= q1 d1)`, `(= q2 d2)`, and `(= d1 d2)` in `K`,
with no consistency premise. -/
theorem congB_trans_defs {K : List (SmtTerm × Bool)} {q1 q2 d1 d2 : SmtTerm}
    (h1 : (SmtTerm.eq q1 d1, true) ∈ K)
    (h2 : (SmtTerm.eq q2 d2, true) ∈ K)
    (h3 : (SmtTerm.eq d1 d2, true) ∈ K)
    (hnq1 : __smtx_typeof q1 ≠ .None) (hrq1 : __smtx_typeof q1 ≠ .RegLan)
    (hnd1 : __smtx_typeof d1 ≠ .None) (hrd1 : __smtx_typeof d1 ≠ .RegLan)
    (hnd2 : __smtx_typeof d2 ≠ .None) (hrd2 : __smtx_typeof d2 ≠ .RegLan) :
    congB K q1 q2 = true :=
  congB_of_eqReach (eqReach_trans_defs h1 h2 h3 hnq1 hrq1 hnd1 hrd1 hnd2 hrd2)

/-- `congB` accepts `(= x y)` when `(= x y)` appears as a conjunct of `p`, with no consistency
premise needed. -/
theorem congB_under_of_inConj_mem {K : List (SmtTerm × Bool)} {p x y : Term}
    (hin : inConj (Inox.Extend.mkEq x y) p = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    congB (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K))
      (__eo_to_smt x) (__eo_to_smt y) = true :=
  congB_of_eqReach (eqReach_of_chain1
    (Or.inl (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) hin)) hn hr)

/-- Symmetric form of `congB_under_of_inConj_mem` (no consistency premise needed). -/
theorem congB_under_of_inConj_mem_symm {K : List (SmtTerm × Bool)} {p x y : Term}
    (hin : inConj (Inox.Extend.mkEq y x) p = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    congB (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K))
      (__eo_to_smt x) (__eo_to_smt y) = true :=
  congB_of_eqReach (eqReach_of_chain1
    (Or.inr (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) hin)) hn hr)

/-- `verify` accepts `(=> p (= x y))` when `(= x y)` appears as a conjunct of the non-`or`
antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_of_inConj_mem (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p x y : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (__eo_to_smt x) (__eo_to_smt y)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hin : inConj (Inox.Extend.mkEq x y) p = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt x) (__eo_to_smt y))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_under_of_inConj_mem hin hn hr)

/-- Symmetric form of `verify_imp_congEq_of_inConj_mem` (no consistency premise needed). -/
theorem verify_imp_congEq_of_inConj_mem_symm (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p x y : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (__eo_to_smt x) (__eo_to_smt y)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hin : inConj (Inox.Extend.mkEq y x) p = true)
    (hn : __smtx_typeof (__eo_to_smt x) ≠ .None) (hr : __smtx_typeof (__eo_to_smt x) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt x) (__eo_to_smt y))) = true :=
  verify_imp_congEq eqs hp hxy hnor (congB_under_of_inConj_mem_symm hin hn hr)

/-- `verify` accepts `(=> p (= a c))` whenever `(= a b)` and `(= b c)` appear as conjuncts of the
non-`or` antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_chain2 (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p a b c : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hac : __smtx_typeof (.eq (__eo_to_smt a) (__eo_to_smt c)) = .Bool)
    (hnor : ∀ x y, __eo_to_smt p ≠ .or x y)
    (h1 : inConj (Inox.Extend.mkEq a b) p = true)
    (h2 : inConj (Inox.Extend.mkEq b c) p = true)
    (hna : __smtx_typeof (__eo_to_smt a) ≠ .None) (hra : __smtx_typeof (__eo_to_smt a) ≠ .RegLan)
    (hnb : __smtx_typeof (__eo_to_smt b) ≠ .None) (hrb : __smtx_typeof (__eo_to_smt b) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt a) (__eo_to_smt c))) = true :=
  verify_imp_congEq eqs hp hac hnor
    (congB_of_chain2
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h1)
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h2)
      hna hra hnb hrb)

/-- `verify` accepts `(=> p (= a c))` whenever `(= a b)` and `(= c b)` appear as conjuncts of the
non-`or` antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_chain2_right (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p a b c : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hac : __smtx_typeof (.eq (__eo_to_smt a) (__eo_to_smt c)) = .Bool)
    (hnor : ∀ x y, __eo_to_smt p ≠ .or x y)
    (h1 : inConj (Inox.Extend.mkEq a b) p = true)
    (h2 : inConj (Inox.Extend.mkEq c b) p = true)
    (hna : __smtx_typeof (__eo_to_smt a) ≠ .None) (hra : __smtx_typeof (__eo_to_smt a) ≠ .RegLan)
    (hnb : __smtx_typeof (__eo_to_smt b) ≠ .None) (hrb : __smtx_typeof (__eo_to_smt b) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt a) (__eo_to_smt c))) = true :=
  verify_imp_congEq eqs hp hac hnor
    (congB_of_chain2_right
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h1)
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h2)
      hna hra hnb hrb)

/-- `verify` accepts `(=> p (= q1 q2))` whenever `(= q1 d1)`, `(= q2 d2)`, and `(= d1 d2)`
appear as conjuncts of the non-`or` antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_trans_defs (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p q1 q2 d1 d2 : Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hqq : __smtx_typeof (.eq (__eo_to_smt q1) (__eo_to_smt q2)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (h1 : inConj (Inox.Extend.mkEq q1 d1) p = true)
    (h2 : inConj (Inox.Extend.mkEq q2 d2) p = true)
    (h3 : inConj (Inox.Extend.mkEq d1 d2) p = true)
    (hnq1 : __smtx_typeof (__eo_to_smt q1) ≠ .None)
    (hrq1 : __smtx_typeof (__eo_to_smt q1) ≠ .RegLan)
    (hnd1 : __smtx_typeof (__eo_to_smt d1) ≠ .None)
    (hrd1 : __smtx_typeof (__eo_to_smt d1) ≠ .RegLan)
    (hnd2 : __smtx_typeof (__eo_to_smt d2) ≠ .None)
    (hrd2 : __smtx_typeof (__eo_to_smt d2) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p) (.eq (__eo_to_smt q1) (__eo_to_smt q2))) = true :=
  verify_imp_congEq eqs hp hqq hnor
    (congB_trans_defs
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h1)
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h2)
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h3)
      hnq1 hrq1 hnd1 hrd1 hnd2 hrd2)

/-- `verify` accepts `(=> p (= (f q1) (f q2)))` whenever `(= q1 d1)`, `(= q2 d2)`, and
`(= d1 d2)` appear as conjuncts of the non-`or` antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_quant_defs (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p q1 q2 d1 d2 : Term} {f : SmtTerm}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq (.Apply f (__eo_to_smt q1)) (.Apply f (__eo_to_smt q2))) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (h1 : inConj (Inox.Extend.mkEq q1 d1) p = true)
    (h2 : inConj (Inox.Extend.mkEq q2 d2) p = true)
    (h3 : inConj (Inox.Extend.mkEq d1 d2) p = true)
    (hnq1 : __smtx_typeof (__eo_to_smt q1) ≠ .None)
    (hrq1 : __smtx_typeof (__eo_to_smt q1) ≠ .RegLan)
    (hnd1 : __smtx_typeof (__eo_to_smt d1) ≠ .None)
    (hrd1 : __smtx_typeof (__eo_to_smt d1) ≠ .RegLan)
    (hnd2 : __smtx_typeof (__eo_to_smt d2) ≠ .None)
    (hrd2 : __smtx_typeof (__eo_to_smt d2) ≠ .RegLan) :
    verify eqs K (.imp (__eo_to_smt p)
      (.eq (.Apply f (__eo_to_smt q1)) (.Apply f (__eo_to_smt q2)))) = true :=
  verify_imp_congEq eqs hp hxy hnor
    (congB_app_same (congB_trans_defs
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h1)
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h2)
      (by simpa only [eo_to_smt_mkEq] using mem_under_of_inConj (K := K) h3)
      hnq1 hrq1 hnd1 hrd1 hnd2 hrd2))

private theorem forall₂_congB_of_inConj_mem {K : List (SmtTerm × Bool)} {p : Term}
    {as bs : List Term}
    (hargs : List.Forall₂ (fun a b =>
      inConj (Inox.Extend.mkEq a b) p = true ∧
      __smtx_typeof (__eo_to_smt a) ≠ .None ∧ __smtx_typeof (__eo_to_smt a) ≠ .RegLan) as bs) :
    List.Forall₂
      (fun a b => congB (withUnits (lits (red K (__eo_to_smt p)) true ++ lits (__eo_to_smt p) true ++ K)) a b = true)
      (as.map __eo_to_smt) (bs.map __eo_to_smt) := by
  induction hargs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (congB_under_of_inConj_mem h.1 h.2.1 h.2.2) ih

/-- `verify` accepts `(=> p (= (f as...) (f bs...)))` when each argument equality `(= a b)`
appears as a conjunct of the non-`or` antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_apps_same_of_inConj_mem (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p : Term} {f : SmtTerm} {as bs : List Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq ((as.map __eo_to_smt).foldl .Apply f)
      ((bs.map __eo_to_smt).foldl .Apply f)) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hargs : List.Forall₂ (fun a b =>
      inConj (Inox.Extend.mkEq a b) p = true ∧
      __smtx_typeof (__eo_to_smt a) ≠ .None ∧ __smtx_typeof (__eo_to_smt a) ≠ .RegLan) as bs) :
    verify eqs K (.imp (__eo_to_smt p) (.eq ((as.map __eo_to_smt).foldl .Apply f)
      ((bs.map __eo_to_smt).foldl .Apply f))) = true :=
  verify_imp_congEq_apps_same eqs hp hxy hnor (forall₂_congB_of_inConj_mem hargs)

/-- `verify` accepts `(=> p (= (f as...) (g bs...)))` when `(= f g)` and every argument equality
appear as conjuncts of the non-`or` antecedent `p` (with no consistency premise needed). -/
theorem verify_imp_congEq_apps_of_inConj_mem (eqs : List Equation) {K : List (SmtTerm × Bool)}
    {p f g : Term} {as bs : List Term}
    (hp : __smtx_typeof (__eo_to_smt p) = .Bool)
    (hxy : __smtx_typeof (.eq ((as.map __eo_to_smt).foldl .Apply (__eo_to_smt f))
      ((bs.map __eo_to_smt).foldl .Apply (__eo_to_smt g))) = .Bool)
    (hnor : ∀ a b, __eo_to_smt p ≠ .or a b)
    (hf : plainHead (__eo_to_smt f) = true) (hg : plainHead (__eo_to_smt g) = true)
    (hfg_in : inConj (Inox.Extend.mkEq f g) p = true)
    (hf_n : __smtx_typeof (__eo_to_smt f) ≠ .None) (hf_r : __smtx_typeof (__eo_to_smt f) ≠ .RegLan)
    (hargs : List.Forall₂ (fun a b =>
      inConj (Inox.Extend.mkEq a b) p = true ∧
      __smtx_typeof (__eo_to_smt a) ≠ .None ∧ __smtx_typeof (__eo_to_smt a) ≠ .RegLan) as bs) :
    verify eqs K (.imp (__eo_to_smt p) (.eq ((as.map __eo_to_smt).foldl .Apply (__eo_to_smt f))
      ((bs.map __eo_to_smt).foldl .Apply (__eo_to_smt g)))) = true :=
  verify_imp_congEq_apps_of eqs hp hxy hnor hf hg
    (congB_under_of_inConj_mem hfg_in hf_n hf_r) (forall₂_congB_of_inConj_mem hargs)

end Inox.Rules.Coverage
