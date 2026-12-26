/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.FpToInt
import all Inox.Semantics

@[expose] public section


/-!
# The operations on floating-point numbers give canonical bits

Inox's semantics has one NaN: its typing of a floating-point number checks that the bits are
canonical, `x = fp_canonical e s x`, that is, that they are not those of another NaN. This file
proves that every operation of the semantics gives canonical bits, whatever its arguments: a NaN
that an operation gives is `fp_nan_bits`, and an operation that gives one of its arguments gives
it where that argument is not a NaN.
-/

open Inox.Semantics

namespace Inox.Lowered.FpCanon
open FpRange FpToInt

theorem canon_of_nan_false {e s x : Int} (h : fp_nan e s x = false) : fp_canonical e s x = x := by
  unfold fp_canonical; simp [h]

theorem canon_nan_bits {e s : Int} : fp_canonical e s (fp_nan_bits e s) = fp_nan_bits e s := by
  unfold fp_canonical; split <;> rfl

theorem canon_canonical {e s x : Int} :
    fp_canonical e s (fp_canonical e s x) = fp_canonical e s x := by
  by_cases h : fp_nan e s x = true
  · rw [show fp_canonical e s x = fp_nan_bits e s by unfold fp_canonical; simp [h]]
    exact canon_nan_bits
  · rw [show fp_canonical e s x = x by unfold fp_canonical; simp [h]]
    exact canon_of_nan_false (by simpa using h)

theorem canon_zero_bits {e s : Int} {neg : Bool} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_zero_bits e s neg) = fp_zero_bits e s neg :=
  canon_of_nan_false (fp_zero_bits_parts he (by omega)).1

theorem canon_inf_bits {e s : Int} {neg : Bool} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_inf_bits e s neg) = fp_inf_bits e s neg :=
  canon_of_nan_false (fp_inf_bits_parts he (by omega)).1

theorem fp_overflow_canon {rm : RoundingMode} {e s : Int} {neg : Bool} (he : 1 ≤ e)
    (hs : 2 ≤ s) : fp_canonical e s (fp_overflow rm e s neg) = fp_overflow rm e s neg := by
  have hA := pow2_pos e
  have hP := pow2_pos (s - 1)
  have hMB := fp_max_exp_eq he
  have hB := fp_bias_nonneg he
  unfold fp_overflow
  exact dite_both (P := fun r => fp_canonical e s r = r) (canon_inf_bits he hs)
    (canon_of_nan_false (fp_bits_finite (be := fp_max_exp e - 1) (f := pow2 (s - 1) - 1) he
      (by omega) (by omega) (by omega) (by omega) (by omega)).1)

theorem fp_pack_canon {rm : RoundingMode} {e s : Int} {neg : Bool} {qe m : Int} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hqe : 2 - fp_bias e - s ≤ qe) (hm0 : 0 ≤ m) (hm : m ≤ pow2 s) :
    fp_canonical e s (fp_pack rm e s neg qe m) = fp_pack rm e s neg qe m := by
  have hP := pow2_pos (s - 1)
  have hS := pow2_sub_one (n := s) (by omega)
  have hB := fp_bias_nonneg he
  have hMB := fp_max_exp_eq he
  have key : ∀ m2 qe2 : Int, 0 ≤ m2 → m2 < pow2 s → 2 - fp_bias e - s ≤ qe2 →
      fp_canonical e s (if _h : m2 = 0 then fp_zero_bits e s neg
        else if _h : m2 < pow2 (s - 1) then fp_bits e s neg 0 m2
        else if _h : fp_max_exp e ≤ qe2 + (s - 1) + fp_bias e then fp_overflow rm e s neg
        else fp_bits e s neg (qe2 + (s - 1) + fp_bias e) (m2 - pow2 (s - 1))) =
      (if _h : m2 = 0 then fp_zero_bits e s neg
        else if _h : m2 < pow2 (s - 1) then fp_bits e s neg 0 m2
        else if _h : fp_max_exp e ≤ qe2 + (s - 1) + fp_bias e then fp_overflow rm e s neg
        else fp_bits e s neg (qe2 + (s - 1) + fp_bias e) (m2 - pow2 (s - 1))) := by
    intro m2 qe2 h0 h1 h2
    split
    · exact canon_zero_bits he hs
    split
    · exact canon_of_nan_false
        (fp_bits_finite he (by omega) (Int.le_refl 0) (by omega) h0 (by omega)).1
    split
    · exact fp_overflow_canon he hs
    · exact canon_of_nan_false
        (fp_bits_finite he (by omega) (by omega) (by omega) (by omega) (by omega)).1
  unfold fp_pack
  simp only
  by_cases hc : m = pow2 s
  · simp only [hc, decide_true, dite_true]
    exact key _ _ (by omega) (by omega) (by omega)
  · simp only [hc, decide_false, Bool.false_eq_true, dite_false]
    exact key _ _ hm0 (by omega) hqe

theorem fp_round_canon {rm : RoundingMode} {e s : Int} {q : Semantics.Rat} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hq : 0 ≤ ratDen q) :
    fp_canonical e s (fp_round rm e s q) = fp_round rm e s q := by
  cases q
  exact fp_round_by (P := fun r => fp_canonical e s r = r) he hs hq
    (fun _ _ _ hqe hm0 hm => fp_pack_canon he hs hqe hm0 hm)

theorem fp_nan_shift {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (k : Int) :
    fp_nan e s (x + k * pow2 (e + s - 1)) = fp_nan e s x := by
  have hP := pow2_pos (s - 1)
  unfold fp_nan fp_exp fp_frac
  rw [pow2_es (by omega) (by omega), ← Int.mul_assoc,
    Int.add_mul_ediv_right _ _ (Int.ne_of_gt hP), Int.add_mul_emod_self_right,
    Int.add_mul_emod_self_right]

theorem fp_neg_canon {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_neg e s x) = fp_neg e s x := by
  unfold fp_neg; split
  · exact canon_nan_bits
  next h =>
  have hn : fp_nan e s x = false := by simpa using h
  split
  · apply canon_of_nan_false
    rw [show x - pow2 (e + s - 1) = x + (-1) * pow2 (e + s - 1) by omega, fp_nan_shift he hs]
    exact hn
  · apply canon_of_nan_false
    rw [show x + pow2 (e + s - 1) = x + 1 * pow2 (e + s - 1) by omega, fp_nan_shift he hs]
    exact hn

theorem fp_add_canon {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_add rm e s x y) = fp_add rm e s x y := by
  unfold fp_add
  split
  · exact canon_nan_bits
  next h1 =>
  simp only [not_or, Bool.not_eq_true] at h1
  split
  · split
    · exact canon_nan_bits
    · exact canon_of_nan_false h1.1
  split
  · exact canon_of_nan_false h1.2
  simp only
  split
  · split
    · exact canon_of_nan_false h1.1
    · exact canon_zero_bits he hs
  · exact fp_round_canon he hs (rat_add_den fp_rat_den fp_rat_den)

theorem fp_mul_canon {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_mul rm e s x y) = fp_mul rm e s x y := by
  unfold fp_mul; simp only
  split
  · exact canon_nan_bits
  split
  · split
    · exact canon_nan_bits
    · exact canon_inf_bits he hs
  split
  · exact canon_zero_bits he hs
  · exact fp_round_canon he hs (rat_mul_den fp_rat_den fp_rat_den)

theorem fp_div_canon {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_div rm e s x y) = fp_div rm e s x y := by
  unfold fp_div; simp only
  split
  · exact canon_nan_bits
  split
  · exact canon_inf_bits he hs
  split
  · exact canon_zero_bits he hs
  split
  · exact canon_inf_bits he hs
  split
  · exact canon_zero_bits he hs
  · exact fp_round_canon he hs (rat_div_den fp_rat_den)

theorem fp_max_canon {e s x y : Int} {max : Bool} :
    fp_canonical e s (fp_max e s x y max) = fp_max e s x y max := by
  unfold fp_max
  split
  · exact canon_canonical
  next hx =>
  have hx : fp_nan e s x = false := by simpa using hx
  split
  · exact canon_of_nan_false hx
  next hy =>
  have hy : fp_nan e s y = false := by simpa using hy
  split
  · split
    · exact canon_of_nan_false hy
    · exact canon_of_nan_false hx
  · split
    · exact canon_of_nan_false hy
    · exact canon_of_nan_false hx

theorem fp_op_canon {op : FPOp} {rm : RoundingMode} {e s x y : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_op op rm e s x y) = fp_op op rm e s x y := by
  cases op
  · exact fp_add_canon he hs
  · exact fp_add_canon he hs
  · exact fp_mul_canon he hs
  · exact fp_div_canon he hs
  · exact fp_max_canon
  · exact fp_max_canon

theorem fp_fma_canon {rm : RoundingMode} {e s x y z : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_fma rm e s x y z) = fp_fma rm e s x y z := by
  unfold fp_fma; simp only
  split
  · exact canon_nan_bits
  next h1 =>
  simp only [not_or, Bool.not_eq_true] at h1
  split
  · split
    · exact canon_nan_bits
    · exact canon_inf_bits he hs
  split
  · exact canon_of_nan_false h1.2
  split
  · split
    · exact canon_of_nan_false h1.2
    · exact canon_zero_bits he hs
  · exact fp_round_canon he hs (rat_add_den (rat_mul_den fp_rat_den fp_rat_den) fp_rat_den)

theorem fp_abs_canon {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_abs e s x) = fp_abs e s x := by
  unfold fp_abs; split
  · exact fp_neg_canon he hs
  · exact canon_canonical

theorem fp_round_integral_canon {rm : RoundingMode} {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_round_integral rm e s x) = fp_round_integral rm e s x := by
  unfold fp_round_integral; simp only
  split
  · exact canon_canonical
  split
  · exact canon_zero_bits he hs
  · exact fp_round_canon he hs (by simp [ratDen])

theorem fp_sqrt_canon {rm : RoundingMode} {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    fp_canonical e s (fp_sqrt rm e s x) = fp_sqrt rm e s x :=
  fp_sqrt_by (P := fun r => fp_canonical e s r = r) he hs canon_nan_bits canon_of_nan_false
    (fun _ _ _ hqe hm0 hm => fp_pack_canon he hs hqe hm0 hm)

theorem fp_of_rat_canon {rm : RoundingMode} {e s : Int} {q : Semantics.Rat} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hq : 0 ≤ ratDen q) :
    fp_canonical e s (fp_of_rat rm e s q) = fp_of_rat rm e s q := by
  unfold fp_of_rat; split
  · exact canon_zero_bits he hs
  · exact fp_round_canon he hs hq

theorem fp_cast_canon {rm : RoundingMode} {e s : Int} {v : Value} {r : Int} (he : 1 ≤ e)
    (hs : 2 ≤ s) (hv : ∀ n d, v = .RealV n d → 0 ≤ d) (h : fp_cast rm e s v = .Ok r) :
    fp_canonical e s r = r := by
  unfold fp_cast at h
  split at h
  · split at h
    · cases h; exact canon_nan_bits
    split at h
    · cases h; exact canon_inf_bits he hs
    split at h
    · cases h; exact canon_zero_bits he hs
    · cases h; exact fp_round_canon he hs fp_rat_den
  · cases h; exact fp_of_rat_canon he hs (by simp [ratDen])
  · cases h; exact fp_of_rat_canon he hs (hv _ _ rfl)
  · cases h

end Inox.Lowered.FpCanon
