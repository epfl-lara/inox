/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The results of the operations on floating-point numbers are bits of their format

The semantics holds a floating-point number of the format `e`, `s` as its bits, an integer that
the checker lowers to a bit-vector of `e + s` bits. The free functions of Logos that stand for the
operations are of bit-vector sorts, so the graph that answers them with the operations has to give
bit-vectors of their width: this file proves that the operations give integers of
`[0, 2 ^ (e + s))` on such integers, for `1 ≤ e` and `2 ≤ s`. Rounding, the one involved case,
rests on `rat_ilog2` bounding the fraction from above (`rat_ilog2_lt`), which makes the integral
significand at most `2 ^ s`, and on `fp_pack` packing such a significand in range.
-/

open Inox.Semantics

namespace Inox.Lowered.FpRange

theorem pow2_nonpos {n : Int} (h : n ≤ 0) : pow2 n = 1 := by
  unfold pow2; rw [dite_eq_left h]

theorem pow2_succ {n : Int} (h : 0 ≤ n) : pow2 (n + 1) = 2 * pow2 n := by
  conv => lhs; unfold pow2
  rw [dite_eq_right (by omega)]; simp

theorem pow2_pos : ∀ (n : Int), 0 < pow2 n := by
  intro n
  induction h : n.toNat generalizing n with
  | zero => rw [pow2_nonpos (by omega)]; decide
  | succ k ih =>
    have := ih (n - 1) (by omega)
    have e : n = (n - 1) + 1 := by omega
    rw [e, pow2_succ (by omega)]; omega

theorem pow2_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b := by
  induction h : b.toNat generalizing b with
  | zero => rw [show b = 0 by omega, pow2_nonpos (Int.le_refl 0)]; simp
  | succ k ih =>
    have e : a + b = (a + (b - 1)) + 1 := by omega
    have e2 : b = (b - 1) + 1 := by omega
    rw [e, pow2_succ (by omega), ih (by omega) (by omega), e2, pow2_succ (by omega)]
    simp only [show b - 1 + 1 - 1 = b - 1 by omega]
    rw [Int.mul_left_comm]

theorem pow2_mono {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases ha : a ≤ 0
  · rw [pow2_nonpos ha]; exact pow2_pos b
  · have e : b = a + (b - a) := by omega
    rw [e, pow2_add (by omega) (by omega)]
    have := pow2_pos a
    have h1 : 1 ≤ pow2 (b - a) := pow2_pos (b - a)
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt (pow2_pos a))
    simpa using this

theorem pow2_sub_one {n : Int} (h : 1 ≤ n) : pow2 n = 2 * pow2 (n - 1) := by
  have := pow2_succ (n := n - 1) (by omega); simpa using this

/-- `bitlen n` is the number of bits of a positive `n`. -/
theorem bitlen_spec : ∀ (n : Int), 0 < n →
    1 ≤ bitlen n ∧ n < pow2 (bitlen n) ∧ pow2 (bitlen n - 1) ≤ n := by
  intro n
  induction h : n.toNat using Nat.strongRecOn generalizing n with
  | _ k ih =>
    intro hn
    unfold bitlen
    rw [dite_eq_right (by omega)]
    by_cases h1 : n = 1
    · subst h1
      have : bitlen 0 = 0 := by unfold bitlen; simp
      rw [show (1 : Int) / 2 = 0 by decide, this]
      refine ⟨by omega, ?_, ?_⟩
      · rw [show (1 : Int) + 0 = 0 + 1 from rfl, pow2_succ (Int.le_refl 0),
          pow2_nonpos (Int.le_refl 0)]
        decide
      · rw [pow2_nonpos (by omega)]
        exact Int.le_refl 1
    · have hq : 0 < n / 2 := by omega
      obtain ⟨h1', h2', h3'⟩ := ih (n / 2).toNat (by omega) (n / 2) rfl hq
      refine ⟨by omega, ?_, ?_⟩
      · rw [Int.add_comm, pow2_succ (by omega)]; omega
      · rw [show 1 + bitlen (n / 2) - 1 = bitlen (n / 2) by omega]
        rw [show bitlen (n / 2) = (bitlen (n / 2) - 1) + 1 by omega, pow2_succ (by omega)]
        omega

/-- `n / d < 2 ^ t`, for `n` and `d` that are not negative, without negative powers. -/
def Lt2 (n d t : Int) : Prop := ∃ M, 0 ≤ M ∧ 0 ≤ t + M ∧ n * pow2 M < d * pow2 (t + M)

theorem Lt2.mono {n d t t' : Int} (hd : 0 ≤ d) (h : Lt2 n d t) (ht : t ≤ t') : Lt2 n d t' := by
  obtain ⟨M, hM, htM, hl⟩ := h
  exact ⟨M, hM, by omega, Int.lt_of_lt_of_le hl
    (Int.mul_le_mul_of_nonneg_left (pow2_mono (by omega)) hd)⟩

theorem rat_ilog2_lt {n d : Int} (hn : 0 < n) (hd : 0 < d) :
    Lt2 n d (rat_ilog2 (.Rat n d) + 1) := by
  obtain ⟨bn1, bn2, bn3⟩ := bitlen_spec n hn
  obtain ⟨bd1, bd2, bd3⟩ := bitlen_spec d hd
  unfold rat_ilog2
  simp only
  split
  · rename_i hk
    split
    · rename_i hl
      refine ⟨0 - (bitlen n - bitlen d), by omega, by omega, ?_⟩
      rw [pow2_nonpos (by omega) (n := _ - 1 + 1 + _)] ; simpa using hl
    · -- n * 2^(bd-bn) ≥ d; result bn - bd, so t = bn - bd + 1, M = bd - bn - 1
      refine ⟨bitlen d - bitlen n - 1, by omega, by omega, ?_⟩
      rw [pow2_nonpos (by omega) (n := _ + 1 + _)]
      have e : bitlen d - 1 = bitlen n + (bitlen d - bitlen n - 1) := by omega
      have := pow2_add (a := bitlen n) (b := bitlen d - bitlen n - 1) (by omega) (by omega)
      rw [← e] at this
      have hp := pow2_pos (bitlen d - bitlen n - 1)
      have := Int.mul_lt_mul_of_pos_right bn2 hp
      omega
  · rename_i hk
    split
    · rename_i hl
      refine ⟨0, Int.le_refl 0, by omega, ?_⟩
      rw [pow2_nonpos (Int.le_refl 0)]; simpa using hl
    · refine ⟨0, Int.le_refl 0, by omega, ?_⟩
      rw [pow2_nonpos (Int.le_refl 0)]
      have e : bitlen n = (bitlen d - 1) + (bitlen n - bitlen d + 1) := by omega
      have := pow2_add (a := bitlen d - 1) (b := bitlen n - bitlen d + 1) (by omega) (by omega)
      rw [← e] at this
      have hp := pow2_pos (bitlen n - bitlen d + 1)
      have := Int.mul_le_mul_of_nonneg_right bd3 (Int.le_of_lt hp)
      simp only [Int.add_zero, Int.mul_one]
      omega


theorem scaled_lt {n d t p sn sd : Int} (hn : 0 ≤ n) (hd : 0 < d) (h : Lt2 n d t)
    (hsc : scaled n d p = .Rat sn sd) : 0 ≤ sn ∧ 0 < sd ∧ Lt2 sn sd (t + p) := by
  obtain ⟨M, hM, htM, hl⟩ := h
  unfold scaled at hsc
  split at hsc <;> cases hsc
  · rename_i hp
    have hq := pow2_pos (0 - p)
    refine ⟨hn, Int.mul_pos hd hq, M - p, by omega, by omega, ?_⟩
    rw [show M - p = M + (0 - p) by omega, pow2_add hM (by omega),
      show t + p + (M + (0 - p)) = t + M by omega]
    have := Int.mul_lt_mul_of_pos_right hl hq
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (pow2 (t + M))] at this
    rw [Int.mul_assoc d]
    exact this
  · rename_i hp
    have hq := pow2_pos p
    refine ⟨Int.mul_nonneg hn (Int.le_of_lt hq), hd, M, hM, by omega, ?_⟩
    rw [show t + p + M = (t + M) + p by omega, pow2_add htM (by omega), ← Int.mul_assoc,
      Int.mul_assoc n, Int.mul_comm (pow2 p), ← Int.mul_assoc]
    exact Int.mul_lt_mul_of_pos_right hl hq

theorem Lt2.ediv {n d t : Int} (hd : 0 < d) (ht : 0 ≤ t) (h : Lt2 n d t) : n / d < pow2 t := by
  obtain ⟨M, hM, -, hl⟩ := h
  rw [pow2_add ht hM, ← Int.mul_assoc] at hl
  exact Int.ediv_lt_of_lt_mul hd
    (by rw [Int.mul_comm]; exact Int.lt_of_mul_lt_mul_right hl (Int.le_of_lt (pow2_pos M)))

theorem fp_bias_nonneg {e : Int} (_he : 1 ≤ e) : 0 ≤ fp_bias e := by
  unfold fp_bias; have := pow2_pos (e - 1); omega

theorem fp_bits_range {e s : Int} {neg : Bool} {be f : Int} (he : 1 ≤ e) (hs : 1 ≤ s)
    (hbe0 : 0 ≤ be) (hbe : be ≤ fp_max_exp e) (hf0 : 0 ≤ f) (hf : f < pow2 (s - 1)) :
    0 ≤ fp_bits e s neg be f ∧ fp_bits e s neg be f < pow2 (e + s) := by
  unfold fp_bits
  unfold fp_max_exp at hbe
  have hQ : pow2 (e + s - 1) = pow2 e * pow2 (s - 1) := by
    rw [← pow2_add (by omega) (by omega)]; congr 1; omega
  have hR := pow2_sub_one (n := e + s) (by omega)
  have hP := pow2_pos (s - 1)
  have h1 := Int.mul_le_mul_of_nonneg_right hbe (Int.le_of_lt hP)
  have h2 := Int.mul_nonneg hbe0 (Int.le_of_lt hP)
  rw [Int.sub_mul, Int.one_mul] at h1
  split <;> omega

theorem dite_both {p : Prop} [Decidable p] {α : Type} {a b : α} {P : α → Prop} (ha : P a)
    (hb : P b) : P (if _h : p then a else b) := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ha
  · rw [dite_eq_right h]; exact hb

theorem fp_overflow_range {rm : RoundingMode} {e s : Int} {neg : Bool} (he : 1 ≤ e)
    (hs : 1 ≤ s) : 0 ≤ fp_overflow rm e s neg ∧ fp_overflow rm e s neg < pow2 (e + s) := by
  have hA := pow2_pos e
  have hP := pow2_pos (s - 1)
  have hA2 := pow2_sub_one (n := e) he
  have hA1 := pow2_pos (e - 1)
  unfold fp_overflow fp_inf_bits
  exact dite_both (P := fun x => 0 ≤ x ∧ x < pow2 (e + s))
    (fp_bits_range he hs (by unfold fp_max_exp; omega) (Int.le_refl _) (Int.le_refl _) hP)
    (fp_bits_range (be := fp_max_exp e - 1) (f := pow2 (s - 1) - 1) he hs
      (by unfold fp_max_exp; omega) (by omega) (by omega) (by omega))

theorem fp_pack_range {rm : RoundingMode} {e s : Int} {neg : Bool} {qe m : Int} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hqe : 2 - fp_bias e - s ≤ qe) (hm0 : 0 ≤ m) (hm : m ≤ pow2 s) :
    0 ≤ fp_pack rm e s neg qe m ∧ fp_pack rm e s neg qe m < pow2 (e + s) := by
  have hA := pow2_pos e
  have hP := pow2_pos (s - 1)
  have hS := pow2_sub_one (n := s) (by omega)
  unfold fp_pack fp_zero_bits
  simp only
  split <;> split <;> (try split) <;> (try split)
  all_goals simp only [decide_eq_true_eq] at *
  all_goals first
    | exact fp_overflow_range he (by omega)
    | exact fp_bits_range he (by omega) (by omega) (by unfold fp_max_exp; omega) (by omega)
        (by omega)
    | exact fp_bits_range he (by omega) (by omega) (by omega) (by omega) (by omega)

theorem abs_nonneg' (n : Int) : 0 ≤ abs n := by unfold abs; split <;> omega

theorem scaled_zero {n d p sn sd : Int} (h : n = 0 ∨ d = 0) (hsc : scaled n d p = .Rat sn sd) :
    sn = 0 ∨ sd = 0 := by
  unfold scaled at hsc
  split at hsc <;> cases hsc <;> rcases h with rfl | rfl <;> simp

/-- A property of the packings of the significands of `s + 1` bits at least, at exponents of
the format, holds of the rounding of a fraction with a denominator that is not negative. -/
theorem fp_round_by {rm : RoundingMode} {e s n d : Int} {P : Int → Prop} (_he : 1 ≤ e)
    (hs : 2 ≤ s) (hd : 0 ≤ d)
    (hP : ∀ (neg : Bool) (qe m : Int), 2 - fp_bias e - s ≤ qe → 0 ≤ m → m ≤ pow2 s →
      P (fp_pack rm e s neg qe m)) :
    P (fp_round rm e s (.Rat n d)) := by
  have hS := pow2_pos s
  have hN := abs_nonneg' n
  unfold fp_round
  simp only
  have hK : ∃ K, (if _h : rat_ilog2 (.Rat (abs n) d) < 1 - fp_bias e then 1 - fp_bias e
      else rat_ilog2 (.Rat (abs n) d)) = K ∧ 1 - fp_bias e ≤ K ∧ rat_ilog2 (.Rat (abs n) d) ≤ K :=
    ⟨_, rfl, by split <;> omega, by split <;> omega⟩
  obtain ⟨K, hKe, hK1, hK2⟩ := hK
  rw [hKe]
  generalize hsc : scaled (abs n) d (0 - (K - (s - 1))) = r
  obtain ⟨sn, sd⟩ := r
  simp only
  have hi : 0 ≤ sn / sd ∧ sn / sd < pow2 s := by
    by_cases h0 : abs n = 0 ∨ d = 0
    · rcases scaled_zero h0 hsc with h | h <;> simp [h] <;> omega
    · have hk := rat_ilog2_lt (n := abs n) (d := d) (by omega) (by omega)
      obtain ⟨h1, h2, h3⟩ := scaled_lt (by omega) (by omega)
        (hk.mono hd (t' := K + 1) (by omega)) hsc
      have h := h3.ediv h2 (by omega)
      rw [show K + 1 + (0 - (K - (s - 1))) = s by omega] at h
      exact ⟨Int.ediv_nonneg h1 (Int.le_of_lt h2), h⟩
  apply hP _ _ _ (by omega) <;> (repeat' split) <;> omega

/-- The rounding of a fraction with a denominator that is not negative is a bit-vector of the
width of the format. -/
theorem fp_round_range {rm : RoundingMode} {e s n d : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hd : 0 ≤ d) :
    0 ≤ fp_round rm e s (.Rat n d) ∧ fp_round rm e s (.Rat n d) < pow2 (e + s) :=
  fp_round_by (P := fun r => 0 ≤ r ∧ r < pow2 (e + s)) he hs hd
    (fun _ _ _ hqe hm0 hm => fp_pack_range he hs hqe hm0 hm)

/-- The bits `x` are those of a floating-point number of the format `e`, `s`. -/
def InR (e s x : Int) : Prop := 0 ≤ x ∧ x < pow2 (e + s)

def ratDen : Semantics.Rat → Int
  | .Rat _ d => d

theorem fp_round_range' {rm : RoundingMode} {e s : Int} {q : Semantics.Rat} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hq : 0 ≤ ratDen q) : InR e s (fp_round rm e s q) := by
  cases q; exact fp_round_range he hs hq

theorem fp_nan_bits_range {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) : InR e s (fp_nan_bits e s) := by
  have := pow2_sub_one (n := s - 1) (by omega)
  have := pow2_pos (s - 2)
  have := pow2_pos e
  exact fp_bits_range he (by omega) (by unfold fp_max_exp; omega) (Int.le_refl _) (by omega)
    (by rw [show s - 1 - 1 = s - 2 by omega] at *; omega)

theorem fp_zero_bits_range {e s : Int} {neg : Bool} (he : 1 ≤ e) (hs : 2 ≤ s) :
    InR e s (fp_zero_bits e s neg) := by
  have := pow2_pos e
  exact fp_bits_range he (by omega) (Int.le_refl 0) (by unfold fp_max_exp; omega) (Int.le_refl 0)
    (pow2_pos _)

theorem fp_inf_bits_range {e s : Int} {neg : Bool} (he : 1 ≤ e) (hs : 2 ≤ s) :
    InR e s (fp_inf_bits e s neg) := by
  have := pow2_pos e
  exact fp_bits_range he (by omega) (by unfold fp_max_exp; omega) (Int.le_refl _) (Int.le_refl 0)
    (pow2_pos _)

theorem fp_canonical_range {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hx : InR e s x) :
    InR e s (fp_canonical e s x) := by
  unfold fp_canonical; split
  · exact fp_nan_bits_range he hs
  · exact hx

theorem fp_rat_den {e s x : Int} : 0 ≤ ratDen (fp_rat e s x) := by
  unfold fp_rat; simp only
  split <;> split <;> simp only [ratDen] <;> first | exact Int.le_of_lt (pow2_pos _) | decide

theorem fp_rat_den_pos {e s x : Int} : 0 < ratDen (fp_rat e s x) := by
  unfold fp_rat; simp only
  split <;> split <;> simp only [ratDen] <;> first | exact pow2_pos _ | decide

theorem rat_add_den {a b : Semantics.Rat} (ha : 0 ≤ ratDen a) (hb : 0 ≤ ratDen b) :
    0 ≤ ratDen (rat_add a b) := by
  cases a; cases b; exact Int.mul_nonneg ha hb

theorem rat_mul_den {a b : Semantics.Rat} (ha : 0 ≤ ratDen a) (hb : 0 ≤ ratDen b) :
    0 ≤ ratDen (rat_mul a b) := by
  cases a; cases b; exact Int.mul_nonneg ha hb

theorem rat_div_den {a b : Semantics.Rat} (ha : 0 ≤ ratDen a) : 0 ≤ ratDen (rat_div a b) := by
  cases a with | Rat n d => cases b with | Rat m k =>
  unfold rat_div; simp only [ratDen] at ha ⊢
  split
  · have := Int.mul_le_mul_of_nonneg_left (show m ≤ 0 by omega) ha
    simp only [Int.mul_zero] at this; omega
  · exact Int.mul_nonneg ha (by omega)

theorem fp_neg_range {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hx : InR e s x) :
    InR e s (fp_neg e s x) := by
  have hR := pow2_sub_one (n := e + s) (by omega)
  unfold fp_neg fp_sign
  split
  · exact fp_nan_bits_range he hs
  · unfold InR at *
    split <;> simp only [decide_eq_true_eq] at * <;> omega

theorem fp_add_range {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hx : InR e s x) (hy : InR e s y) : InR e s (fp_add rm e s x y) := by
  unfold fp_add
  split
  · exact fp_nan_bits_range he hs
  split
  · split
    · exact fp_nan_bits_range he hs
    · exact hx
  split
  · exact hy
  simp only
  split
  · split
    · exact hx
    · exact fp_zero_bits_range he hs
  · exact fp_round_range' he hs (rat_add_den fp_rat_den fp_rat_den)

theorem fp_mul_range {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    InR e s (fp_mul rm e s x y) := by
  unfold fp_mul; simp only
  split
  · exact fp_nan_bits_range he hs
  split
  · split
    · exact fp_nan_bits_range he hs
    · exact fp_inf_bits_range he hs
  split
  · exact fp_zero_bits_range he hs
  · exact fp_round_range' he hs (rat_mul_den fp_rat_den fp_rat_den)

theorem fp_div_range {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    InR e s (fp_div rm e s x y) := by
  unfold fp_div; simp only
  split
  · exact fp_nan_bits_range he hs
  split
  · exact fp_inf_bits_range he hs
  split
  · exact fp_zero_bits_range he hs
  split
  · exact fp_inf_bits_range he hs
  split
  · exact fp_zero_bits_range he hs
  · exact fp_round_range' he hs (rat_div_den fp_rat_den)

theorem fp_max_range {e s x y : Int} {max : Bool} (he : 1 ≤ e) (hs : 2 ≤ s) (hx : InR e s x)
    (hy : InR e s y) : InR e s (fp_max e s x y max) := by
  unfold fp_max
  split
  · exact fp_canonical_range he hs hy
  split
  · exact hx
  split
  · split
    · exact hy
    · exact hx
  · split
    · exact hy
    · exact hx

theorem fp_op_range {op : FPOp} {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hx : InR e s x) (hy : InR e s y) : InR e s (fp_op op rm e s x y) := by
  cases op
  · exact fp_add_range he hs hx hy
  · exact fp_add_range he hs hx (fp_neg_range he hs hy)
  · exact fp_mul_range he hs
  · exact fp_div_range he hs
  · exact fp_max_range he hs hx hy
  · exact fp_max_range he hs hx hy

theorem fp_fma_range {rm : RoundingMode} {e s x y z : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hz : InR e s z) : InR e s (fp_fma rm e s x y z) := by
  unfold fp_fma; simp only
  split
  · exact fp_nan_bits_range he hs
  split
  · split
    · exact fp_nan_bits_range he hs
    · exact fp_inf_bits_range he hs
  split
  · exact hz
  split
  · split
    · exact hz
    · exact fp_zero_bits_range he hs
  · exact fp_round_range' he hs (rat_add_den (rat_mul_den fp_rat_den fp_rat_den) fp_rat_den)

theorem fp_abs_range {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hx : InR e s x) :
    InR e s (fp_abs e s x) := by
  unfold fp_abs; split
  · exact fp_neg_range he hs hx
  · exact fp_canonical_range he hs hx

theorem fp_round_integral_range {rm : RoundingMode} {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hx : InR e s x) : InR e s (fp_round_integral rm e s x) := by
  unfold fp_round_integral; simp only
  split
  · exact fp_canonical_range he hs hx
  split
  · exact fp_zero_bits_range he hs
  · exact fp_round_range' he hs (by simp [ratDen])

theorem isqrt_from_le : ∀ (n x : Int), 0 < x → 0 < isqrt_from n x ∧ isqrt_from n x ≤ x := by
  intro n x
  induction h : x.toNat using Nat.strongRecOn generalizing x with
  | _ k ih =>
    intro hx
    unfold isqrt_from
    simp only
    split
    · rename_i hy
      have := ih _ (by omega) _ rfl hy.1
      omega
    · omega

theorem pow2_lt_of_lt {a b : Int} (h : pow2 a < pow2 b) : a < b := by
  rcases Int.lt_or_le a b with h' | h'
  · exact h'
  · have := pow2_mono h'; omega

theorem ediv_nonpos' {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) : a / b ≤ 0 := by
  rcases Int.lt_or_le 0 b with hb' | hb'
  · have := Int.ediv_lt_of_lt_mul hb' (show a < 1 * b by omega); omega
  · rw [show b = 0 by omega, Int.ediv_zero]; exact Int.le_refl 0

theorem isqrt_lt {m B : Int} (hB : 0 ≤ B) (hm : m < pow2 (2 * B)) :
    0 ≤ isqrt m ∧ isqrt m < pow2 B := by
  unfold isqrt
  split
  · exact ⟨Int.le_refl 0, pow2_pos B⟩
  rename_i hm0
  obtain ⟨b1, b2, b3⟩ := bitlen_spec m (by omega)
  have hb : bitlen m - 1 < 2 * B := pow2_lt_of_lt (Int.lt_of_le_of_lt b3 hm)
  have hx0 := pow2_pos ((bitlen m + 1) / 2)
  by_cases hsm : (bitlen m + 1) / 2 < B
  · have := pow2_mono (show (bitlen m + 1) / 2 ≤ B - 1 by omega)
    have h2 := pow2_sub_one (n := B) (by omega)
    have h3 := pow2_pos (B - 1)
    have := isqrt_from_le m _ hx0
    omega
  · have hxB : (bitlen m + 1) / 2 = B := by omega
    rw [hxB] at hx0 ⊢
    have hBB : pow2 (2 * B) = pow2 B * pow2 B := by
      rw [show 2 * B = B + B by omega, pow2_add hB hB]
    rw [hBB] at hm
    have hq : m / pow2 B < pow2 B := Int.ediv_lt_of_lt_mul hx0 hm
    have hq0 : 0 ≤ m / pow2 B := Int.ediv_nonneg (by omega) (by omega)
    have h1 : 1 ≤ B := by omega
    have h2 := pow2_sub_one (n := B) h1
    have h3 := pow2_pos (B - 1)
    unfold isqrt_from
    simp only
    rw [dite_eq_left (by omega)]
    have := isqrt_from_le m ((pow2 B + m / pow2 B) / 2) (by omega)
    omega

/-- A property of the bits of NaN, of the number if it is not a NaN, and of the packings of the
significands of `s + 1` bits at least, at exponents of the format, holds of a square root. -/
theorem fp_sqrt_by {rm : RoundingMode} {e s x : Int} {P : Int → Prop} (_he : 1 ≤ e) (hs : 2 ≤ s)
    (hn : P (fp_nan_bits e s)) (hx : fp_nan e s x = false → P x)
    (hP : ∀ (neg : Bool) (qe m : Int), 2 - fp_bias e - s ≤ qe → 0 ≤ m → m ≤ pow2 s →
      P (fp_pack rm e s neg qe m)) :
    P (fp_sqrt rm e s x) := by
  unfold fp_sqrt
  split
  · exact hn
  next hnan =>
  replace hx := hx (by simpa using hnan)
  split
  · exact hx
  split
  · exact hn
  split
  · exact hx
  have hden := fp_rat_den (e := e) (s := s) (x := x)
  generalize fp_rat e s x = q at hden ⊢
  obtain ⟨n, d⟩ := q
  simp only [ratDen] at hden
  simp only
  have hK : ∃ K, (if _h : rat_ilog2 (.Rat n d) / 2 < 1 - fp_bias e then 1 - fp_bias e
      else rat_ilog2 (.Rat n d) / 2) = K ∧ 1 - fp_bias e ≤ K ∧ rat_ilog2 (.Rat n d) / 2 ≤ K :=
    ⟨_, rfl, by split <;> omega, by split <;> omega⟩
  obtain ⟨K, hKe, hK1, hK2⟩ := hK
  rw [hKe]
  generalize hsc : scaled n d (2 - 2 * (K - (s - 1))) = r
  obtain ⟨sn, sd⟩ := r
  simp only
  have hm : sn / sd < pow2 (2 * (s + 1)) := by
    by_cases h0 : 0 < n ∧ 0 < d
    · have hk := rat_ilog2_lt (n := n) (d := d) h0.1 h0.2
      obtain ⟨h1, h2, h3⟩ := scaled_lt (by omega) h0.2
        (hk.mono hden (t' := 2 * K + 2) (by omega)) hsc
      have h := h3.ediv h2 (by omega)
      rwa [show 2 * K + 2 + (2 - 2 * (K - (s - 1))) = 2 * (s + 1) by omega] at h
    · have := pow2_pos (2 * (s + 1))
      have hnd : n ≤ 0 ∨ d = 0 := by
        rcases Int.lt_or_le 0 n with h | h
        · right
          rcases Int.lt_or_le 0 d with h' | h'
          · exact absurd ⟨h, h'⟩ h0
          · omega
        · left; exact h
      unfold scaled at hsc
      rcases hnd with hn | hd0
      · split at hsc <;> cases hsc
        · have := ediv_nonpos' (a := n) (b := d * pow2 (0 - (2 - 2 * (K - (s - 1)))))
            hn (Int.mul_nonneg hden (Int.le_of_lt (pow2_pos _)))
          omega
        · have hp := pow2_pos (2 - 2 * (K - (s - 1)))
          have : n * pow2 (2 - 2 * (K - (s - 1))) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg hn (Int.le_of_lt hp)
          have := ediv_nonpos' this hden
          omega
      · subst hd0
        split at hsc <;> cases hsc <;> simp <;> omega
  obtain ⟨ht0, ht⟩ := isqrt_lt (by omega) hm
  have h2 := pow2_sub_one (n := s + 1) (by omega)
  simp only [show s + 1 - 1 = s by omega] at h2
  apply hP _ _ _ (by omega) <;> (repeat' split) <;> omega

theorem fp_sqrt_range {rm : RoundingMode} {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
    (hx : InR e s x) : InR e s (fp_sqrt rm e s x) :=
  fp_sqrt_by he hs (fp_nan_bits_range he hs) (fun _ => hx)
    (fun _ _ _ hqe hm0 hm => fp_pack_range he hs hqe hm0 hm)

theorem fp_of_rat_range {rm : RoundingMode} {e s : Int} {q : Semantics.Rat} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hq : 0 ≤ ratDen q) : InR e s (fp_of_rat rm e s q) := by
  unfold fp_of_rat; split
  · exact fp_zero_bits_range he hs
  · exact fp_round_range' he hs hq

theorem fp_cast_range {rm : RoundingMode} {e s : Int} {v : Value} {r : Int} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hv : ∀ n d, v = .RealV n d → 0 ≤ d) (h : fp_cast rm e s v = .Ok r) :
    InR e s r := by
  unfold fp_cast at h
  split at h
  · split at h
    · cases h; exact fp_nan_bits_range he hs
    split at h
    · cases h; exact fp_inf_bits_range he hs
    split at h
    · cases h; exact fp_zero_bits_range he hs
    · cases h; exact fp_round_range' he hs fp_rat_den
  · cases h; exact fp_of_rat_range he hs (by simp [ratDen])
  · cases h; exact fp_of_rat_range he hs (hv _ _ rfl)
  · cases h

theorem pow2_eq_pow : ∀ (k : Nat) (n : Int), n.toNat = k → 0 ≤ n → pow2 n = 2 ^ k
  | 0, n, h, hn => by rw [pow2_nonpos (by omega)]; rfl
  | k + 1, n, h, hn => by
    have e : n = (n - 1) + 1 := by omega
    rw [e, pow2_succ (by omega), pow2_eq_pow k (n - 1) (by omega) (by omega), Int.pow_succ,
      Int.mul_comm]

/-- `InR` with the power of the bounds of the bit-vectors. -/
theorem inR_iff {e s x : Int} (h : 0 ≤ e + s) : InR e s x ↔ 0 ≤ x ∧ x < 2 ^ (e + s).toNat := by
  unfold InR; rw [pow2_eq_pow _ _ rfl h]

end Inox.Lowered.FpRange
