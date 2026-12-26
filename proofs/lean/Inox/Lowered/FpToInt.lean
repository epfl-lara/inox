/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.FpRange
import all Inox.Semantics

@[expose] public section


/-!
# The conversion of a floating-point number to a bit-vector saturates as Inox prints it

SMT-LIB leaves the conversion of NaN, of infinities and of the numbers out of range of the
bit-vectors unspecified, so Inox prints `FPToBV` as its semantics has it: `0` for NaN, and the
bounds of the bit-vectors where the number rounded to an integral is at least the upper bound `hi`
(rounded toward `+∞`) or below the lower bound `lo` (rounded toward `-∞`), around the conversion of
SMT-LIB. This file proves the guards sound: under them, the semantics' `fp_to_int` gives the
saturated value (`guard_hi`, `guard_lo`). It rests on the rounding to an integral being exact
(`rti_exact`) where the integers of `s` bits are numbers of the format, `s - 1 ≤ fp_bias e`, and on
the bounds, powers of two, converting exactly or overflowing (`hiOk_pow`, `loOk_pow`).
-/

open Inox.Semantics

namespace Inox.Lowered.FpToInt
open FpRange

theorem pow2_es {e s : Int} (he : 0 ≤ e) (hs : 1 ≤ s) :
    pow2 (e + s - 1) = pow2 e * pow2 (s - 1) := by
  rw [show e + s - 1 = e + (s - 1) by omega, pow2_add he (by omega)]

theorem fp_bits_parts {e s be f : Int} {neg : Bool} (he : 1 ≤ e) (hs : 1 ≤ s)
    (hbe0 : 0 ≤ be) (hbe : be < pow2 e) (hf0 : 0 ≤ f) (hf : f < pow2 (s - 1)) :
    fp_exp e s (fp_bits e s neg be f) = be ∧ fp_frac s (fp_bits e s neg be f) = f ∧
    fp_sign e s (fp_bits e s neg be f) = neg := by
  have hP := pow2_pos (s - 1)
  have hE := pow2_es (e := e) (s := s) (by omega) hs
  unfold fp_exp fp_frac fp_sign fp_bits
  rw [hE]
  generalize pow2 (s - 1) = P at *
  generalize pow2 e = E at *
  have hN : ∀ N : Int, N * (E * P) + (be * P + f) = f + (N * E + be) * P := by
    intro N; rw [Int.add_mul, Int.mul_assoc]; omega
  have hd : ∀ N : Int, (N * (E * P) + (be * P + f)) / P = N * E + be := by
    intro N; rw [hN, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hf0 hf]; simp
  have hm : ∀ N : Int, (N * (E * P) + (be * P + f)) % P = f := by
    intro N; rw [hN, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hf0 hf]
  have hlt : be * P + f < E * P := by
    have := Int.mul_le_mul_of_nonneg_right (show be ≤ E - 1 by omega) (Int.le_of_lt hP)
    rw [Int.sub_mul, Int.one_mul] at this; omega
  have hge : 0 ≤ be * P := Int.mul_nonneg hbe0 (Int.le_of_lt hP)
  cases neg
  · have := hd 0; have := hm 0; simp at *
    refine ⟨?_, ?_, ?_⟩
    · rw [‹(be * P + f) / P = be›]; exact Int.emod_eq_of_lt hbe0 hbe
    · assumption
    · omega
  · have := hd 1; have := hm 1; simp at *
    refine ⟨?_, ?_, ?_⟩
    · rw [‹(E * P + (be * P + f)) / P = E + be›, Int.add_comm]; simp only [Int.add_emod_right]
      exact Int.emod_eq_of_lt hbe0 hbe
    · assumption
    · omega

theorem fp_max_exp_eq {e : Int} (he : 1 ≤ e) : fp_max_exp e = 2 * fp_bias e + 1 := by
  unfold fp_max_exp fp_bias; rw [pow2_sub_one he]; omega

/-- The fraction `q` is the integer `m`. -/
def RVal (q : Semantics.Rat) (m : Int) : Prop :=
  match q with
  | .Rat n d => 0 < d ∧ n = m * d

theorem fp_bits_finite {e s be f : Int} {neg : Bool} (he : 1 ≤ e) (hs : 1 ≤ s)
    (hbe0 : 0 ≤ be) (hbe : be < fp_max_exp e) (hf0 : 0 ≤ f) (hf : f < pow2 (s - 1)) :
    fp_nan e s (fp_bits e s neg be f) = false ∧ fp_inf e s (fp_bits e s neg be f) = false := by
  have h := fp_bits_parts (neg := neg) he hs hbe0 (by unfold fp_max_exp at hbe; omega) hf0 hf
  unfold fp_nan fp_inf; rw [h.1]; simp; omega

theorem fp_inf_bits_parts {e s : Int} {neg : Bool} (he : 1 ≤ e) (hs : 1 ≤ s) :
    fp_nan e s (fp_inf_bits e s neg) = false ∧ fp_inf e s (fp_inf_bits e s neg) = true ∧
    fp_sign e s (fp_inf_bits e s neg) = neg := by
  have := pow2_pos e; have := pow2_pos (s - 1)
  have h := fp_bits_parts (neg := neg) he hs (be := fp_max_exp e) (f := 0)
    (by unfold fp_max_exp; omega) (by unfold fp_max_exp; omega) (Int.le_refl 0) (by omega)
  unfold fp_inf_bits fp_nan fp_inf; rw [h.1, h.2.1, h.2.2]; simp

theorem fp_zero_bits_parts {e s : Int} {neg : Bool} (he : 1 ≤ e) (hs : 1 ≤ s) :
    fp_nan e s (fp_zero_bits e s neg) = false ∧ fp_inf e s (fp_zero_bits e s neg) = false ∧
    RVal (fp_rat e s (fp_zero_bits e s neg)) 0 := by
  have := pow2_pos e; have := pow2_pos (s - 1)
  have h := fp_bits_parts (neg := neg) he hs (be := 0) (f := 0)
    (Int.le_refl 0) (by omega) (Int.le_refl 0) (by omega)
  have hm : fp_max_exp e ≠ 0 := by unfold fp_max_exp; rw [pow2_sub_one he]; have := pow2_pos (e - 1); omega
  unfold fp_zero_bits fp_nan fp_inf
  rw [h.1, h.2.1]; simp [Ne.symm hm]
  unfold fp_rat; simp only [h.1, h.2.1]; simp
  split <;> simp [RVal] <;> first | exact pow2_pos _ | omega

theorem fp_rat_bits {e s be f : Int} {neg : Bool} (he : 1 ≤ e) (hs : 1 ≤ s)
    (hbe0 : 1 ≤ be) (hbe : be < pow2 e) (hf0 : 0 ≤ f) (hf : f < pow2 (s - 1)) :
    fp_rat e s (fp_bits e s neg be f) =
      (if be - fp_bias e - (s - 1) < 0 then
        .Rat ((if neg then -1 else 1) * (f + pow2 (s - 1))) (pow2 (0 - (be - fp_bias e - (s - 1))))
      else
        .Rat ((if neg then -1 else 1) * ((f + pow2 (s - 1)) * pow2 (be - fp_bias e - (s - 1)))) 1) := by
  have h := fp_bits_parts (neg := neg) he hs (by omega) hbe hf0 hf
  unfold fp_rat; simp only []; rw [h.1, h.2.1, h.2.2]
  simp only [show be ≠ 0 by omega, dite_false]
  cases neg <;> simp

theorem bitlen_one : bitlen 1 = 1 := by
  have ⟨h1, h2, h3⟩ := bitlen_spec 1 (by decide)
  by_cases h : bitlen 1 ≤ 1
  · omega
  · have := pow2_mono (show 1 ≤ bitlen 1 - 1 by omega)
    rw [pow2_sub_one (Int.le_refl 1), pow2_nonpos (show (1 : Int) - 1 ≤ 0 by omega)] at this; omega

theorem rat_ilog2_int {A : Int} (hA : 0 < A) : rat_ilog2 (.Rat A 1) = bitlen A - 1 := by
  have ⟨h1, h2, h3⟩ := bitlen_spec A hA
  unfold rat_ilog2; simp only [bitlen_one]
  rw [dite_eq_right (by omega), dite_eq_right (by simpa using Int.not_lt.mpr h3)]

theorem pow2_mul_sub {a b : Int} (h : a ≤ b) (ha : 0 ≤ a) : pow2 b = pow2 a * pow2 (b - a) := by
  rw [← pow2_add ha (by omega)]; congr 1; omega

/-- Rounding the integer `± A` at its own precision: `A`, of at most `s` significant bits, gives
the significand `I` of `[2 ^ (s - 1), 2 ^ s)` and the exponent `bitlen A - s`. -/
theorem fp_round_int_pack {rm : RoundingMode} {e s A : Int} {neg : Bool} (hs : 2 ≤ s)
    (hb1 : 1 ≤ fp_bias e) (hA : 0 < A) (hdiv : bitlen A ≤ s ∨ A % pow2 (bitlen A - s) = 0) :
    ∃ I, fp_round rm e s (.Rat (if neg then -A else A) 1) = fp_pack rm e s neg (bitlen A - s) I ∧
      pow2 (s - 1) ≤ I ∧ I < pow2 s ∧
      (bitlen A ≤ s → I = A * pow2 (s - bitlen A)) ∧ (s ≤ bitlen A → A = I * pow2 (bitlen A - s)) := by
  have ⟨hL1, hL2, hL3⟩ := bitlen_spec A hA
  generalize hL : bitlen A = L at *
  have habs : abs (if neg then -A else A) = A := by cases neg <;> simp [abs] <;> omega
  have hng : decide ((if neg then -A else A) < 0) = neg := by cases neg <;> simp <;> omega
  have hru : ∀ i c b, b = false → round_up rm neg i c b = false := by
    intro i c b hb; subst hb; unfold round_up; simp
  unfold fp_round; simp only []
  rw [habs, hng, rat_ilog2_int hA, hL, dite_eq_right (by omega)]
  unfold scaled
  by_cases hsL : L ≤ s
  · rw [dite_eq_right (by omega)]
    simp only [Int.ediv_one, Int.emod_one]
    refine ⟨A * pow2 (0 - (L - 1 - (s - 1))), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hru _ _ _ (by simp)]; simp; congr 1 <;> omega
    · rw [show 0 - (L - 1 - (s - 1)) = s - L by omega]
      have e1 := pow2_mul_sub (a := L - 1) (b := s - 1) (by omega) (by omega)
      rw [show s - 1 - (L - 1) = s - L by omega] at e1
      rw [e1]; exact Int.mul_le_mul_of_nonneg_right hL3 (Int.le_of_lt (pow2_pos _))
    · rw [show 0 - (L - 1 - (s - 1)) = s - L by omega]
      have e1 := pow2_mul_sub (a := L) (b := s) (by omega) (by omega)
      rw [e1]; exact Int.mul_lt_mul_of_pos_right hL2 (pow2_pos _)
    · intro _; rw [show 0 - (L - 1 - (s - 1)) = s - L by omega]
    · intro h; have : L = s := by omega
      subst this; simp [pow2_nonpos (Int.le_refl 0)]
  · rw [dite_eq_left (by omega)]
    have hd : A % pow2 (L - s) = 0 := by rcases hdiv with h | h <;> omega
    have hP := pow2_pos (L - s)
    obtain ⟨I, hI⟩ : ∃ I, A = I * pow2 (L - s) := ⟨A / pow2 (L - s), by
      rw [Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd)]⟩
    have e0 : 0 - (0 - (L - 1 - (s - 1))) = L - s := by omega
    simp only [e0, Int.one_mul]
    rw [Int.emod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero hd)]
    rw [hI, Int.mul_ediv_cancel _ (by omega)]
    refine ⟨I, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hru _ _ _ (by simp)]; simp; congr 1; omega
    · have e1 := pow2_mul_sub (a := s - 1) (b := L - 1) (by omega) (by omega)
      rw [show L - 1 - (s - 1) = L - s by omega] at e1
      rw [e1, hI] at hL3
      exact Int.le_of_mul_le_mul_right hL3 hP
    · have e1 := pow2_mul_sub (a := s) (b := L) (by omega) (by omega)
      rw [e1, hI] at hL2
      exact Int.lt_of_mul_lt_mul_right hL2 (Int.le_of_lt hP)
    · intro h; omega
    · intro _; rfl

theorem fp_pack_norm {rm : RoundingMode} {e s qe I : Int} {neg : Bool}
    (hI1 : pow2 (s - 1) ≤ I) (hI2 : I < pow2 s) :
    (qe + (s - 1) + fp_bias e < fp_max_exp e →
      fp_pack rm e s neg qe I = fp_bits e s neg (qe + (s - 1) + fp_bias e) (I - pow2 (s - 1))) ∧
    (fp_max_exp e ≤ qe + (s - 1) + fp_bias e → fp_pack rm e s neg qe I = fp_overflow rm e s neg) := by
  have := pow2_pos (s - 1)
  unfold fp_pack
  simp only [show decide (I = pow2 s) = false by simp; omega, Bool.false_eq_true, dite_false]
  rw [dite_eq_right (show ¬ I = 0 by omega), dite_eq_right (show ¬ I < pow2 (s - 1) by omega)]
  exact ⟨fun h => dite_eq_right (by omega), fun h => dite_eq_left h⟩

theorem fp_round_int_exact {rm : RoundingMode} {e s A : Int} {neg : Bool} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hb1 : 1 ≤ fp_bias e) (hA : 0 < A) (hdiv : bitlen A ≤ s ∨ A % pow2 (bitlen A - s) = 0) :
    (bitlen A - 1 + fp_bias e < fp_max_exp e →
      fp_nan e s (fp_round rm e s (.Rat (if neg then -A else A) 1)) = false ∧
      fp_inf e s (fp_round rm e s (.Rat (if neg then -A else A) 1)) = false ∧
      RVal (fp_rat e s (fp_round rm e s (.Rat (if neg then -A else A) 1))) (if neg then -A else A)) ∧
    (fp_max_exp e ≤ bitlen A - 1 + fp_bias e →
      fp_round rm e s (.Rat (if neg then -A else A) 1) = fp_overflow rm e s neg) := by
  obtain ⟨I, hr, hI1, hI2, hlo, hhi⟩ := fp_round_int_pack (rm := rm) (neg := neg) hs hb1 hA hdiv
  have hp := fp_pack_norm (rm := rm) (e := e) (qe := bitlen A - s) (neg := neg) hI1 hI2
  rw [show bitlen A - s + (s - 1) + fp_bias e = bitlen A - 1 + fp_bias e by omega] at hp
  have ⟨hL1, _, _⟩ := bitlen_spec A hA
  refine ⟨fun h => ?_, fun h => hr.trans (hp.2 h)⟩
  rw [hr, hp.1 h]
  have hmx := fp_max_exp_eq he
  have hP := pow2_sub_one (n := s) (by omega)
  have fin := fp_bits_finite (neg := neg) (s := s) he (by omega) (be := bitlen A - 1 + fp_bias e)
    (f := I - pow2 (s - 1)) (by omega) h (by omega) (by omega)
  refine ⟨fin.1, fin.2, ?_⟩
  have hme : fp_max_exp e = pow2 e - 1 := rfl
  rw [fp_rat_bits he (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [show I - pow2 (s - 1) + pow2 (s - 1) = I by omega,
    show bitlen A - 1 + fp_bias e - fp_bias e - (s - 1) = bitlen A - s by omega]
  split
  · rw [hlo (by omega), show 0 - (bitlen A - s) = s - bitlen A by omega]
    refine ⟨pow2_pos _, ?_⟩
    cases neg <;> simp [Int.neg_mul]
  · refine ⟨by decide, ?_⟩
    rw [← hhi (by omega)]; cases neg <;> simp

theorem abs_eq {n : Int} : abs n = if n < 0 then -n else n := by
  unfold abs; split <;> simp_all

theorem round_rat_int_spec {rm : RoundingMode} {n d : Int} :
    ∃ (mag : Int) (neg : Bool), round_rat_int rm (.Rat n d) = (if neg then -mag else mag) ∧
      abs n / d ≤ mag ∧ mag ≤ abs n / d + 1 ∧ (abs n % d = 0 → mag = abs n / d) := by
  unfold round_rat_int; simp only []
  refine ⟨abs n / d + (if _h : (round_up rm (decide (n < 0)) (abs n / d) (sign_cmp (2 * (abs n % d)) d)
    (!decide (abs n % d = 0))) = true then 1 else 0), decide (n < 0), ?_, ?_, ?_, ?_⟩
  · split <;> simp_all
  · split <;> omega
  · split <;> omega
  · intro h; rw [dite_eq_right]; · simp
    intro hr; unfold round_up at hr; simp [h] at hr

theorem fp_parts_bounds {e s x : Int} :
    0 ≤ fp_exp e s x ∧ fp_exp e s x < pow2 e ∧ 0 ≤ fp_frac s x ∧ fp_frac s x < pow2 (s - 1) := by
  have := pow2_pos e; have := pow2_pos (s - 1)
  unfold fp_exp fp_frac
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem bitlen_le {A t : Int} (hA : 0 < A) (ht : A < pow2 t) : bitlen A ≤ t := by
  have ⟨_, _, h3⟩ := bitlen_spec A hA
  have := pow2_lt_of_lt (Int.lt_of_le_of_lt h3 ht); omega

/-- Rounding a finite number to an integral is exact: its value is the integer that the semantics
of the conversion to a bit-vector rounds it to, when the integers of at most `s` bits are numbers
of the format (`s - 1 ≤ fp_bias e`). -/
theorem rti_exact {rm : RoundingMode} {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hb : s - 1 ≤ fp_bias e) (hn : fp_nan e s x = false) (hi : fp_inf e s x = false) :
    fp_nan e s (fp_round_integral rm e s x) = false ∧
    fp_inf e s (fp_round_integral rm e s x) = false ∧
    RVal (fp_rat e s (fp_round_integral rm e s x)) (round_rat_int rm (fp_rat e s x)) := by
  have ⟨hE0, hE1, hF0, hF1⟩ := fp_parts_bounds (e := e) (s := s) (x := x)
  have hme : fp_max_exp e = pow2 e - 1 := rfl
  have hmx := fp_max_exp_eq he
  have hP := pow2_sub_one (n := s) (by omega)
  have hP0 := pow2_pos (s - 1)
  have hbe : fp_exp e s x < fp_max_exp e := by
    unfold fp_nan at hn; unfold fp_inf at hi; simp at hn hi
    by_cases h : fp_exp e s x = fp_max_exp e
    · exact absurd (hn h) (hi h)
    · omega
  unfold fp_round_integral
  by_cases hz : fp_zero e s x = true
  · rw [dite_eq_left_of_eq_true (by simp [hz])]
    unfold fp_zero at hz; simp at hz
    have hc : fp_canonical e s x = x := by unfold fp_canonical; simp [hn]
    rw [hc]; refine ⟨hn, hi, ?_⟩
    unfold fp_rat; simp only [hz.1, hz.2]; simp
    unfold round_rat_int
    split <;> simp [abs, RVal, round_up] <;> exact pow2_pos _
  rw [dite_eq_right_of_eq_false (by simp_all)]
  simp only []
  -- the value of `x`
  generalize hq : fp_rat e s x = q
  obtain ⟨n, d⟩ := q
  have hd : 0 < d := by have := fp_rat_den_pos (e := e) (s := s) (x := x); rw [hq] at this; exact this
  obtain ⟨mag, neg, hm, hm1, hm2, hm3⟩ := round_rat_int_spec (rm := rm) (n := n) (d := d)
  rw [hm]
  by_cases h0 : (if neg then -mag else mag) = 0
  · rw [dite_eq_left_of_eq_true (eq_true h0), h0]
    exact fp_zero_bits_parts he (by omega)
  rw [dite_eq_right_of_eq_false (eq_false h0)]
  have hmag : 0 < mag := by
    have := Int.ediv_nonneg (abs_nonneg' n) (Int.le_of_lt hd)
    cases neg <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0 <;> omega
  -- `mag` has at most `s` significant bits, and its exponent is that of `x` at most
  have key : (bitlen mag ≤ s ∨ mag % pow2 (bitlen mag - s) = 0) ∧
      bitlen mag - 1 + fp_bias e < fp_max_exp e := by
    have small : 2 ≤ d → abs n < pow2 s → (bitlen mag ≤ s ∨ mag % pow2 (bitlen mag - s) = 0) ∧
        bitlen mag - 1 + fp_bias e < fp_max_exp e := by
      intro hD hN
      have : abs n / d < pow2 (s - 1) := by
        rw [Int.ediv_lt_iff_lt_mul (by omega)]
        have := Int.mul_le_mul_of_nonneg_left hD (Int.le_of_lt hP0); omega
      have := bitlen_le hmag (show mag < pow2 s by omega)
      omega
    have big : ∀ M k, d = 1 → abs n = M * pow2 k → 0 ≤ M → M < pow2 s → 0 ≤ k →
        k + (s - 1) + fp_bias e < fp_max_exp e →
        (bitlen mag ≤ s ∨ mag % pow2 (bitlen mag - s) = 0) ∧
        bitlen mag - 1 + fp_bias e < fp_max_exp e := by
      intro M k hd1 hN hM hM2 hk hkm
      subst hd1
      simp only [Int.emod_one, Int.ediv_one, forall_const] at hm3
      rw [hN] at hm3; subst hm3
      have hK := pow2_pos k
      have hlt : M * pow2 k < pow2 (s + k) := by
        rw [pow2_add (by omega) (by omega)]; exact Int.mul_lt_mul_of_pos_right hM2 hK
      have hL := bitlen_le hmag hlt
      refine ⟨?_, by omega⟩
      by_cases hLs : bitlen (M * pow2 k) ≤ s
      · exact Or.inl hLs
      · refine Or.inr ?_
        generalize bitlen (M * pow2 k) = L at *
        rw [pow2_mul_sub (a := L - s) (b := k) (by omega) (by omega)]
        apply Int.emod_eq_zero_of_dvd
        exact Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_left M _)
    have hsg : ∀ (b : Bool) (N : Int), 0 ≤ N →
        abs ((if _h : b = true then (0 : Int) - 1 else 1) * N) = N := by
      intro b N hN; rw [abs_eq]; cases b <;> simp <;> omega
    unfold fp_rat at hq; simp only [] at hq
    by_cases hb0 : fp_exp e s x = 0
    · simp only [hb0, dite_true] at hq
      rw [dite_eq_left (show 1 - fp_bias e - (s - 1) < 0 by omega)] at hq
      cases hq
      have hD := pow2_mono (show 1 ≤ 0 - (1 - fp_bias e - (s - 1)) by omega)
      rw [pow2_sub_one (Int.le_refl 1), pow2_nonpos (show (1 : Int) - 1 ≤ 0 by omega)] at hD
      exact small hD (by rw [hsg _ _ hF0]; omega)
    · simp only [hb0, dite_false] at hq
      by_cases hk : fp_exp e s x - fp_bias e - (s - 1) < 0
      · rw [dite_eq_left hk] at hq
        cases hq
        have hD := pow2_mono (show 1 ≤ 0 - (fp_exp e s x - fp_bias e - (s - 1)) by omega)
        rw [pow2_sub_one (Int.le_refl 1), pow2_nonpos (show (1 : Int) - 1 ≤ 0 by omega)] at hD
        exact small hD (by rw [hsg _ _ (by omega)]; omega)
      · rw [dite_eq_right hk] at hq
        cases hq
        have := Int.mul_nonneg (show 0 ≤ fp_frac s x + pow2 (s - 1) by omega)
          (Int.le_of_lt (pow2_pos (fp_exp e s x - fp_bias e - (s - 1))))
        exact big _ _ rfl (hsg _ _ this) (by omega) (by omega) (by omega) (by omega)
  have := (fp_round_int_exact (rm := rm) (neg := neg) he hs (by omega) hmag key.1).1 key.2
  exact this

theorem bitlen_pow2 {K : Int} (hK : 0 ≤ K) : bitlen (pow2 K) = K + 1 := by
  have ⟨h1, h2, h3⟩ := bitlen_spec (pow2 K) (pow2_pos K)
  have a := pow2_lt_of_lt h2
  have b : bitlen (pow2 K) - 1 ≤ K := by
    by_cases h : bitlen (pow2 K) - 1 ≤ K
    · exact h
    · have := pow2_mono (show K + 1 ≤ bitlen (pow2 K) - 1 by omega)
      rw [pow2_succ hK] at this; have := pow2_pos K; omega
  omega

/-- The conversion of `± 2 ^ K` to the format is exact, or overflows. -/
theorem fp_of_rat_pow {rm : RoundingMode} {e s K : Int} {neg : Bool} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hb1 : 1 ≤ fp_bias e) (hK : 0 ≤ K) :
    (K + fp_bias e < fp_max_exp e →
      fp_nan e s (fp_of_rat rm e s (.Rat (if neg then -pow2 K else pow2 K) 1)) = false ∧
      fp_inf e s (fp_of_rat rm e s (.Rat (if neg then -pow2 K else pow2 K) 1)) = false ∧
      RVal (fp_rat e s (fp_of_rat rm e s (.Rat (if neg then -pow2 K else pow2 K) 1)))
        (if neg then -pow2 K else pow2 K)) ∧
    (fp_max_exp e ≤ K + fp_bias e →
      fp_of_rat rm e s (.Rat (if neg then -pow2 K else pow2 K) 1) = fp_overflow rm e s neg) := by
  have hP := pow2_pos K
  have hof : fp_of_rat rm e s (.Rat (if neg then -pow2 K else pow2 K) 1) =
      fp_round rm e s (.Rat (if neg then -pow2 K else pow2 K) 1) := by
    unfold fp_of_rat rat_num; rw [dite_eq_right]; intro h; cases neg <;> simp at h <;> omega
  rw [hof]
  have hdiv : bitlen (pow2 K) ≤ s ∨ pow2 K % pow2 (bitlen (pow2 K) - s) = 0 := by
    rw [bitlen_pow2 hK]
    by_cases h : K + 1 ≤ s
    · exact Or.inl h
    · refine Or.inr ?_
      rw [pow2_mul_sub (a := K + 1 - s) (b := K) (by omega) (by omega)]
      exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)
  have := fp_round_int_exact (rm := rm) (neg := neg) he hs hb1 hP hdiv
  rw [bitlen_pow2 hK, show K + 1 - 1 = K by omega] at this
  exact this

theorem fp_overflow_inf {e s : Int} :
    fp_overflow .RTP e s false = fp_inf_bits e s false ∧ fp_overflow .RTN e s true = fp_inf_bits e s true := by
  unfold fp_overflow; simp

theorem rval_cmp {a b : Semantics.Rat} {p q : Int} (ha : RVal a p) (hb : RVal b q) :
    (rat_cmp a b ≤ 0 ↔ p ≤ q) ∧ (rat_cmp a b < 0 ↔ p < q) := by
  cases a with | Rat n d => cases b with | Rat m k =>
  obtain ⟨hd, rfl⟩ := ha; obtain ⟨hk, rfl⟩ := hb
  have hdk := Int.mul_pos hd hk
  have e1 : p * d * k = p * (d * k) := Int.mul_assoc _ _ _
  have e2 : q * k * d = q * (d * k) := by rw [Int.mul_assoc, Int.mul_comm k]
  unfold rat_cmp; simp only []
  rw [e1, e2]
  have l1 : p * (d * k) < q * (d * k) ↔ p < q := Int.mul_lt_mul_right hdk
  have l2 : p * (d * k) = q * (d * k) ↔ p = q :=
    ⟨fun h => Int.eq_of_mul_eq_mul_right (by omega) h, fun h => by rw [h]⟩
  split
  · rename_i h; have := l1.mp h; simp; omega
  · split
    · rename_i h1 h; have := l2.mp h; simp; omega
    · rename_i h1 h2
      have : ¬ p < q := fun h => h1 (l1.mpr h)
      have : ¬ p = q := fun h => h2 (l2.mpr h)
      simp; omega

/-- The upper bound `H` of the saturation is `+∞`, or the number `hi`. -/
def HiOk (e s H hi : Int) : Prop :=
  fp_nan e s H = false ∧ ((fp_inf e s H = true ∧ fp_sign e s H = false) ∨
    (fp_inf e s H = false ∧ RVal (fp_rat e s H) hi))

/-- The lower bound `L` of the saturation is `-∞`, or the number `lo`. -/
def LoOk (e s L lo : Int) : Prop :=
  fp_nan e s L = false ∧ ((fp_inf e s L = true ∧ fp_sign e s L = true) ∨
    (fp_inf e s L = false ∧ RVal (fp_rat e s L) lo))

theorem rti_inf {rm : RoundingMode} {e s x : Int} (hn : fp_nan e s x = false)
    (hi : fp_inf e s x = true) : fp_round_integral rm e s x = x := by
  unfold fp_round_integral fp_canonical; simp [hn, hi]

theorem fp_to_int_fin {rm : RoundingMode} {e s x lo hi : Int} (hn : fp_nan e s x = false)
    (hi' : fp_inf e s x = false) :
    fp_to_int rm e s x lo hi = (let m := round_rat_int rm (fp_rat e s x)
      if m < lo then lo else if hi < m then hi else m) := by
  unfold fp_to_int; simp [hn, hi']

/-- When the integral of `x` is at least the upper bound, the conversion saturates to `hi - 1`. -/
theorem guard_hi {rm : RoundingMode} {e s x lo hi H : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hb : s - 1 ≤ fp_bias e) (hn : fp_nan e s x = false) (hlh : lo < hi) (hH : HiOk e s H hi)
    (hc : fp_cmp e s H (fp_round_integral rm e s x) ≤ 0) :
    fp_to_int rm e s x lo (hi - 1) = hi - 1 := by
  obtain ⟨hHn, hH⟩ := hH
  by_cases hi' : fp_inf e s x = true
  · rw [rti_inf hn hi'] at hc
    unfold fp_to_int; simp only [hn, hi', Bool.false_eq_true, dite_false, dite_true]
    split
    · rename_i hsg
      exfalso; unfold fp_cmp at hc
      rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hi', hsg] at hc
      · simp [h1, hi', hsg] at hc
    · rfl
  · simp only [Bool.not_eq_true] at hi'
    have ⟨rn, ri, rv⟩ := rti_exact (rm := rm) he hs hb hn hi'
    rw [fp_to_int_fin hn hi']
    unfold fp_cmp at hc
    rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, ri] at hc
    · simp only [h1, ri, Bool.false_eq_true, dite_false] at hc
      have := ((rval_cmp h2 rv).1).mp hc
      simp only []; split; · omega
      split <;> omega

/-- When the integral of `x` is below the lower bound, the conversion saturates to `lo`. -/
theorem guard_lo {rm : RoundingMode} {e s x lo hi L : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hb : s - 1 ≤ fp_bias e) (hn : fp_nan e s x = false) (hL : LoOk e s L lo)
    (hc : fp_cmp e s (fp_round_integral rm e s x) L < 0) :
    fp_to_int rm e s x lo hi = lo := by
  obtain ⟨hLn, hL⟩ := hL
  by_cases hi' : fp_inf e s x = true
  · rw [rti_inf hn hi'] at hc
    unfold fp_to_int; simp only [hn, hi', Bool.false_eq_true, dite_false, dite_true]
    split
    · rfl
    · rename_i hsg
      exfalso; unfold fp_cmp at hc
      rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2, hi', hsg] at hc
      · simp [h1, hi', hsg] at hc
  · simp only [Bool.not_eq_true] at hi'
    have ⟨rn, ri, rv⟩ := rti_exact (rm := rm) he hs hb hn hi'
    rw [fp_to_int_fin hn hi']
    unfold fp_cmp at hc
    rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2, ri] at hc
    · simp only [h1, ri, Bool.false_eq_true, dite_false] at hc
      have := ((rval_cmp rv h2).2).mp hc
      simp only []; split <;> omega

theorem hiOk_pow {e s K : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hb1 : 1 ≤ fp_bias e) (hK : 0 ≤ K) :
    HiOk e s (fp_of_rat .RTP e s (.Rat (pow2 K) 1)) (pow2 K) := by
  have h := fp_of_rat_pow (rm := .RTP) (s := s) (neg := false) he hs hb1 hK
  simp only [Bool.false_eq_true, ite_false] at h
  by_cases hm : K + fp_bias e < fp_max_exp e
  · obtain ⟨a, b, c⟩ := h.1 hm; exact ⟨a, Or.inr ⟨b, c⟩⟩
  · rw [h.2 (by omega), fp_overflow_inf.1]
    have ⟨a, b, c⟩ := fp_inf_bits_parts (neg := false) he (s := s) (by omega)
    exact ⟨a, Or.inl ⟨b, c⟩⟩

theorem loOk_pow {e s K : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hb1 : 1 ≤ fp_bias e) (hK : 0 ≤ K) :
    LoOk e s (fp_of_rat .RTN e s (.Rat (-pow2 K) 1)) (-pow2 K) := by
  have h := fp_of_rat_pow (rm := .RTN) (s := s) (neg := true) he hs hb1 hK
  simp only [ite_true] at h
  by_cases hm : K + fp_bias e < fp_max_exp e
  · obtain ⟨a, b, c⟩ := h.1 hm; exact ⟨a, Or.inr ⟨b, c⟩⟩
  · rw [h.2 (by omega), fp_overflow_inf.2]
    have ⟨a, b, c⟩ := fp_inf_bits_parts (neg := true) he (s := s) (by omega)
    exact ⟨a, Or.inl ⟨b, c⟩⟩

theorem loOk_zero {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    LoOk e s (fp_of_rat .RTN e s (.Rat 0 1)) 0 := by
  have hz : fp_of_rat .RTN e s (.Rat 0 1) = fp_zero_bits e s false := by
    unfold fp_of_rat rat_num; simp
  rw [hz]
  have ⟨a, b, c⟩ := fp_zero_bits_parts (neg := false) he (s := s) (by omega)
  exact ⟨a, Or.inr ⟨b, c⟩⟩

end Inox.Lowered.FpToInt
