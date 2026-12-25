/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
public import Inox.Lowered.FpCanon
import all Inox.Semantics

@[expose] public section


/-!
# The operations on primitive values keep them valid

Valid characters, reduced fractions, strings of valid characters, bit vectors whose bits are below
their width and canonical floating-point values below their width are what the operations of the
semantics give, from valid operands (`Inox.Prim.PrimC.has`).
-/

namespace Inox.Prim.Valid

open Inox.Semantics

theorem pow2_pos (n : Int) : 0 < pow2 n := Inox.Lowered.FpRange.pow2_pos n

theorem pow2_toNat : ∀ (k : Nat) (w : Int), w.toNat = k → 0 ≤ w → pow2 w = 2 ^ k
  | 0, w, hk, hw => by
    have : w = 0 := by omega
    subst this
    rw [pow2]; simp
  | k + 1, w, hk, hw => by
    rw [pow2]
    have hn : ¬ w ≤ 0 := by omega
    simp only [hn, ↓reduceDIte]
    rw [pow2_toNat k (w - 1) (by omega) (by omega), Int.pow_succ, Int.mul_comm]

theorem pow2_nonpos {w : Int} (h : w ≤ 0) : pow2 w = 1 := by
  rw [pow2]; simp [h]

/-- The bits of `bv` are below its width. -/
theorem bv_range (w x : Int) : 0 ≤ x % pow2 w ∧ x % pow2 w < pow2 w :=
  ⟨Int.emod_nonneg _ (by have := pow2_pos w; omega), Int.emod_lt_of_pos _ (pow2_pos w)⟩

theorem gcd_nat (m k : Nat) : gcd (m : Int) (k : Int) = (Nat.gcd m k : Int) := by
  induction k, m using Nat.gcd.induction with
  | H0 n =>
    rw [gcd]; simp
  | H1 k m hk ih =>
    rw [gcd]
    have hk' : (k : Int) ≠ 0 := by omega
    simp only [hk', ↓reduceDIte]
    rw [← Int.natCast_emod, ih, Nat.gcd_comm m k, Nat.gcd_rec k m, Nat.gcd_comm]

theorem abs_nat (x : Int) : abs x = (x.natAbs : Int) := by
  rw [abs]; split <;> omega

/-- `real` gives reduced fractions. -/
theorem real_valid {n d : Int} {v : Value} (h : real n d = .Ok v) :
    ∃ n' d', v = .RealV n' d' ∧ 0 < d' ∧ gcd (abs n') d' = 1 := by
  unfold real at h
  split at h
  · cases h
  · next hd =>
    cases h
    have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    let gN := Nat.gcd n.natAbs d.natAbs
    have hgpos : 0 < gN := Nat.gcd_pos_of_pos_right n.natAbs hdpos
    have hg_eq : gcd (abs n) (abs d) = (gN : Int) := by
      rw [abs_nat, abs_nat, gcd_nat]
    have hpos_div : 0 < d.natAbs / gN :=
      Nat.div_pos (Nat.gcd_le_right _ hdpos) hgpos
    have hd_nat : (if _h : d < 0 then (0 : Int) - 1 else 1) * (d / (gN : Int)) =
        ((d.natAbs / gN : Nat) : Int) := by
      by_cases hneg : d < 0
      · simp only [hneg, ↓reduceDIte]
        have hdn : d = -(d.natAbs : Int) := by omega
        rw [hdn]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
        rw [@Int.neg_ediv_of_dvd (d.natAbs : Int) (gN : Int)
          (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))]
        have hneg1 : (0 : Int) - 1 = -1 := by omega
        rw [hneg1, Int.neg_mul, Int.one_mul, Int.neg_neg]
        rfl
      · simp only [hneg, ↓reduceDIte]
        have hdn : d = (d.natAbs : Int) := by omega
        rw [hdn]; simp only [Int.natAbs_natCast]; rw [Int.one_mul]; rfl
    have hn_nat : ((if _h : d < 0 then (0 : Int) - 1 else 1) * (n / (gN : Int))).natAbs =
        n.natAbs / gN := by
      have hn_abs : (n / (gN : Int)).natAbs = n.natAbs / gN := by
        by_cases hn : 0 ≤ n
        · have hnn : n = (n.natAbs : Int) := by omega
          rw [hnn]; simp only [Int.natAbs_natCast]; rfl
        · have hnn : n = -(n.natAbs : Int) := by omega
          rw [hnn]; simp only [Int.natAbs_neg, Int.natAbs_natCast]
          rw [@Int.neg_ediv_of_dvd (n.natAbs : Int) (gN : Int)
            (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)), Int.natAbs_neg]
          rfl
      by_cases hneg : d < 0
      · simp only [hneg, ↓reduceDIte]
        rw [show (0 - 1 : Int) * (n / (gN : Int)) = -(n / (gN : Int)) by omega,
          Int.natAbs_neg, hn_abs]
      · simp only [hneg, ↓reduceDIte, Int.one_mul, hn_abs]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [hg_eq, hd_nat]; omega
    · rw [hg_eq, hd_nat, abs_nat, gcd_nat, hn_nat]
      exact_mod_cast Nat.gcd_div_gcd_div_gcd_of_pos_right hdpos

theorem abs_neg (n : Int) : abs (0 - n) = abs n := by
  rw [abs_nat, abs_nat]; omega

theorem bit_and_le : ∀ (k : Nat) (a b : Int), a.toNat = k → 0 ≤ a →
    0 ≤ bit_and a b ∧ bit_and a b ≤ a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a b hk ha
    unfold bit_and
    split
    · exact ⟨Int.le_refl 0, ha⟩
    · next h =>
      have ⟨h1, h2⟩ := ih (a / 2).toNat (by omega) (a / 2) (b / 2) rfl (by omega)
      simp only [bit]
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hb with hb | hb <;> rw [hb] <;> omega

theorem two_pow_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem bit_or_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_or a b ∧ bit_or a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_or; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_or
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_or_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with h3 | h3 <;> rcases hb2 with h4 | h4 <;> rw [h3, h4] <;> omega

theorem bit_xor_lt : ∀ (n : Nat) (a b : Int), 0 ≤ a → 0 ≤ b → a < 2 ^ n → b < 2 ^ n →
    0 ≤ bit_xor a b ∧ bit_xor a b < 2 ^ n
  | 0, a, b, ha, hb, ha', hb' => by
    have : a = 0 := by simp at ha'; omega
    subst this
    unfold bit_xor; simp; omega
  | n + 1, a, b, ha, hb, ha', hb' => by
    have hP := two_pow_pos n
    rw [Int.pow_succ] at ha' hb' ⊢
    unfold bit_xor
    split
    · omega
    · split
      · omega
      · have ⟨h1, h2⟩ := bit_xor_lt n (a / 2) (b / 2) (by omega) (by omega) (by omega) (by omega)
        simp only [bit]
        omega

/-- A bound below a power of two at any width. -/
theorem pow2_cases {w : Int} {P : Int → Prop} (hneg : w ≤ 0 → P 1)
    (hpos : 0 ≤ w → P (2 ^ w.toNat)) : P (pow2 w) := by
  by_cases h : 0 ≤ w
  · rw [pow2_toNat _ w rfl h]; exact hpos h
  · rw [pow2_nonpos (by omega)]; exact hneg (by omega)

theorem bit_and_range {w x y : Int} (hx : 0 ≤ x ∧ x < pow2 w) :
    0 ≤ bit_and x y ∧ bit_and x y < pow2 w := by
  have := bit_and_le _ x y rfl hx.1
  omega

theorem bit_or_range {w x y : Int} (hx : 0 ≤ x ∧ x < pow2 w) (hy : 0 ≤ y ∧ y < pow2 w) :
    0 ≤ bit_or x y ∧ bit_or x y < pow2 w := by
  revert hx hy
  refine pow2_cases (P := fun p => 0 ≤ x ∧ x < p → 0 ≤ y ∧ y < p → 0 ≤ bit_or x y ∧ bit_or x y < p)
    (fun _ hx hy => ?_) (fun _ hx hy => bit_or_lt _ x y hx.1 hy.1 hx.2 hy.2)
  have : x = 0 := by omega
  subst this
  unfold bit_or; simp; omega

theorem bit_xor_range {w x y : Int} (hx : 0 ≤ x ∧ x < pow2 w) (hy : 0 ≤ y ∧ y < pow2 w) :
    0 ≤ bit_xor x y ∧ bit_xor x y < pow2 w := by
  revert hx hy
  refine pow2_cases (P := fun p => 0 ≤ x ∧ x < p → 0 ≤ y ∧ y < p → 0 ≤ bit_xor x y ∧ bit_xor x y < p)
    (fun _ hx hy => ?_) (fun _ hx hy => bit_xor_lt _ x y hx.1 hy.1 hx.2 hy.2)
  have : x = 0 := by omega
  subst this
  unfold bit_xor; simp; omega

theorem valid_append : ∀ {a b : List Int}, valid_chars a = true → valid_chars b = true →
    valid_chars (append_chars a b) = true
  | [], _, _, hb => by simpa [append_chars] using hb
  | x :: xs, b, ha, hb => by
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [append_chars, valid_chars, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha.1, valid_append ha.2 hb⟩

theorem valid_take : ∀ (n : Int) {a : List Int}, valid_chars a = true → valid_chars (take n a) = true
  | n, [], _ => by unfold take; split <;> rfl
  | n, x :: xs, ha => by
    unfold take
    split
    · rfl
    · simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
      exact ⟨ha.1, valid_take _ ha.2⟩
termination_by n => n.toNat
decreasing_by omega

theorem valid_drop : ∀ (n : Int) {a : List Int}, valid_chars a = true → valid_chars (drop n a) = true
  | n, [], _ => by unfold drop; split <;> rfl
  | n, x :: xs, ha => by
    unfold drop
    split
    · exact ha
    · simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact valid_drop _ ha.2
termination_by n => n.toNat
decreasing_by omega

end Inox.Prim.Valid
