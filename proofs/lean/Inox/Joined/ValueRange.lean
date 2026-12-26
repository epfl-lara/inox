/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
public import Inox.Lowered.FpRange
public import Inox.Lowered.FpCanon
public import Inox.Lowered.ShapeSound
public import Inox.Data
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The scalars that evaluation gives are within the ranges of their types

The semantics checks the scalars of the values it admits to be within the ranges of their types
(`value_in_range`): characters and strings of valid codes, reduced fractions, and the bits of
bit-vectors of positive widths and of floating-point numbers of their formats. The operations keep
these ranges: bit-vector results go through `bv`, fractions through `real`, and floating-point
results are bits of their format (`Inox.Lowered.FpRange`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Lowered (bit_and_range bit_or_range bit_xor_range)

theorem pow2_pos (n : Int) : 0 < pow2 n := Inox.Lowered.FpRange.pow2_pos n

theorem vr_bv {s : Bool} {w : Int} (hw : 0 < w) (x : Int) :
    value_in_range (bv s w x) = true := by
  have := pow2_pos w
  simp only [bv, value_in_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hw, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ this⟩

theorem baseV_bv {s : Bool} {w : Int} (hw : 0 < w) (x : Int) :
    baseV (.BVType s w) (bv s w x) = true := by
  have := vr_bv (s := s) hw x
  simp only [bv] at this ⊢
  simp [baseV, this]

theorem vr_rat (q : ℚ) : value_in_range (.RealV q.num q.den) = true := by
  have := Inox.Joined.rat_canon q
  simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq]
  exact this

theorem real_ok {n d : Int} {v : Value} (h : real n d = .Ok v) :
    ∃ q : ℚ, v = .RealV q.num q.den := by
  by_cases hd : d = 0
  · simp [real, hd] at h
  · rw [Inox.Bridge.real_eq hd] at h
    cases h
    exact ⟨_, rfl⟩

theorem vr_real {n d : Int} {v : Value} (h : real n d = .Ok v) : value_in_range v = true := by
  obtain ⟨q, rfl⟩ := real_ok h
  exact vr_rat q

theorem abs_neg' (n : Int) : Inox.Semantics.abs (0 - n) = Inox.Semantics.abs n := by
  unfold Inox.Semantics.abs; split <;> split <;> omega

theorem vr_real_neg {n d : Int} (h : value_in_range (.RealV n d) = true) :
    value_in_range (.RealV (0 - n) d) = true := by
  simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rw [abs_neg']; exact h

theorem vr_real_neg2 {n d : Int} (h1 : 0 < d) (h2 : gcd (Inox.Semantics.abs n) d = 1) :
    value_in_range (.RealV (-n) d) = true := by
  have : Inox.Semantics.abs (-n) = Inox.Semantics.abs n := by
    unfold Inox.Semantics.abs; split <;> split <;> omega
  simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq, this]; exact ⟨h1, h2⟩

theorem vr_bvv {s : Bool} {w x : Int} (h1 : 0 < w) (h2 : 0 ≤ x) (h3 : x < pow2 w) :
    value_in_range (.BVV s w x) = true := by
  simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2, h3⟩

theorem pow2_eq' {w : Int} (hw : 0 ≤ w) : pow2 w = 2 ^ w.toNat := Inox.Bridge.pow2_eq hw

theorem vr_bit_and {s : Bool} {w x y : Int} (h1 : 0 < w) (hx : 0 ≤ x) (hx' : x < pow2 w)
    (hy : 0 ≤ y) (hy' : y < pow2 w) : value_in_range (.BVV s w (bit_and x y)) = true := by
  rw [pow2_eq' (by omega)] at hx' hy'
  have := bit_and_range _ x y hx hy hx' hy'
  exact vr_bvv h1 this.1 (by rw [pow2_eq' (by omega)]; exact this.2)

theorem vr_bit_or {s : Bool} {w x y : Int} (h1 : 0 < w) (hx : 0 ≤ x) (hx' : x < pow2 w)
    (hy : 0 ≤ y) (hy' : y < pow2 w) : value_in_range (.BVV s w (bit_or x y)) = true := by
  rw [pow2_eq' (by omega)] at hx' hy'
  have := bit_or_range _ x y hx hy hx' hy'
  exact vr_bvv h1 this.1 (by rw [pow2_eq' (by omega)]; exact this.2)

theorem vr_bit_xor {s : Bool} {w x y : Int} (h1 : 0 < w) (hx : 0 ≤ x) (hx' : x < pow2 w)
    (hy : 0 ≤ y) (hy' : y < pow2 w) : value_in_range (.BVV s w (bit_xor x y)) = true := by
  rw [pow2_eq' (by omega)] at hx' hy'
  have := bit_xor_range _ x y hx hy hx' hy'
  exact vr_bvv h1 this.1 (by rw [pow2_eq' (by omega)]; exact this.2)

theorem vr_bv_not {s : Bool} {w x : Int} (h1 : 0 < w) (hx : 0 ≤ x) (hx' : x < pow2 w) :
    value_in_range (.BVV s w (pow2 w - 1 - x)) = true :=
  vr_bvv h1 (by omega) (by omega)

theorem vr_bv_div_pow2 {s : Bool} {w x k : Int} (h1 : 0 < w) (hx : 0 ≤ x) (hx' : x < pow2 w) :
    value_in_range (.BVV s w (x / pow2 k)) = true := by
  have := pow2_pos k
  refine vr_bvv h1 (Int.ediv_nonneg hx (by omega)) ?_
  exact lt_of_le_of_lt (Int.ediv_le_self _ hx) hx'

theorem valid_chars_append : ∀ {a b : List Int}, valid_chars a = true → valid_chars b = true →
    valid_chars (append_chars a b) = true
  | [], _, _, hb => by simpa [append_chars] using hb
  | c :: a, b, ha, hb => by
    simp only [valid_chars, append_chars, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, valid_chars_append ha.2 hb⟩

theorem valid_chars_drop : ∀ (n : Int) {a : List Int}, valid_chars a = true →
    valid_chars (drop n a) = true := by
  intro n
  induction h : n.toNat using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro a ha
    unfold drop
    split
    · exact ha
    · cases a with
      | nil => rfl
      | cons c rest =>
        simp only [valid_chars, Bool.and_eq_true] at ha
        exact ih (n - 1).toNat (by omega) (n - 1) rfl ha.2

theorem valid_chars_take : ∀ (n : Int) {a : List Int}, valid_chars a = true →
    valid_chars (take n a) = true := by
  intro n
  induction h : n.toNat using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro a ha
    unfold take
    split
    · rfl
    · cases a with
      | nil => rfl
      | cons c rest =>
        simp only [valid_chars, Bool.and_eq_true] at ha ⊢
        exact ⟨ha.1, ih (n - 1).toNat (by omega) (n - 1) rfl ha.2⟩

/-- A value of `baseV` is within the range of its type. -/
theorem vr_of_baseV {T : Ty} {v : Value} (h : baseV T v = true) : value_in_range v = true := by
  cases T <;> cases v <;> simp only [baseV, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    first | exact h | exact h.2 | rfl

section
open Inox.Lowered.FpRange Inox.Lowered.FpCanon

/-- A floating-point value of bits of its format, for a format of the operations. -/
theorem vr_fpv {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) (hx : InR e s x)
    (hc : fp_canonical e s x = x) : value_in_range (.FPV e s x) = true := by
  simp only [value_in_range, fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨he, hs⟩, hx⟩, hc⟩

variable {e s x y z : Int} (he : 1 ≤ e) (hs : 2 ≤ s)
include he hs

theorem vr_fp_op {op : FPOp} {rm : RoundingMode} (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s))
    (hy0 : 0 ≤ y) (hy1 : y < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_op op rm e s x y)) = true :=
  vr_fpv he hs (fp_op_range he hs ⟨hx0, hx1⟩ ⟨hy0, hy1⟩) (fp_op_canon he hs)

theorem vr_fp_neg (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_neg e s x)) = true :=
  vr_fpv he hs (fp_neg_range he hs ⟨hx0, hx1⟩) (fp_neg_canon he hs)

theorem vr_fp_abs (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_abs e s x)) = true :=
  vr_fpv he hs (fp_abs_range he hs ⟨hx0, hx1⟩) (fp_abs_canon he hs)

theorem vr_fp_max {mx : Bool} (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s)) (hy0 : 0 ≤ y)
    (hy1 : y < pow2 (e + s)) : value_in_range (.FPV e s (fp_max e s x y mx)) = true :=
  vr_fpv he hs (fp_max_range he hs ⟨hx0, hx1⟩ ⟨hy0, hy1⟩) fp_max_canon

theorem vr_fp_fma {rm : RoundingMode} (hz0 : 0 ≤ z) (hz1 : z < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_fma rm e s x y z)) = true :=
  vr_fpv he hs (fp_fma_range he hs ⟨hz0, hz1⟩) (fp_fma_canon he hs)

theorem vr_fp_round_integral {rm : RoundingMode} (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_round_integral rm e s x)) = true :=
  vr_fpv he hs (fp_round_integral_range he hs ⟨hx0, hx1⟩)
    (fp_round_integral_canon he hs)

theorem vr_fp_sqrt {rm : RoundingMode} (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_sqrt rm e s x)) = true :=
  vr_fpv he hs (fp_sqrt_range he hs ⟨hx0, hx1⟩) (fp_sqrt_canon he hs)

theorem vr_fp_canonical (hx0 : 0 ≤ x) (hx1 : x < pow2 (e + s)) :
    value_in_range (.FPV e s (fp_canonical e s x)) = true :=
  vr_fpv he hs (fp_canonical_range he hs ⟨hx0, hx1⟩) canon_canonical

end

theorem valid_chars_of_bound : ∀ {xs : List Int}, (∀ c ∈ xs, 0 ≤ c ∧ c < 196608) →
    valid_chars xs = true
  | [], _ => by simp [valid_chars]
  | c :: xs, h => by
    have hc := h c List.mem_cons_self
    have ih := valid_chars_of_bound fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [valid_chars, ih, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- The scalars of values of their types for `OfTy` are within the ranges of their types. -/
theorem vr_of_ofTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {v : Value}, Inox.Simplified.OfTy cs ss T v → value_in_range v = true
  | _, _, .real h => by obtain ⟨q, rfl, rfl⟩ := h; exact vr_rat q
  | _, _, .bv h => vr_bvv h.1 h.2.1 (by rw [pow2_eq' (by omega)]; exact h.2.2)
  | _, _, .char h => by simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq]; exact h
  | _, _, .fp h hc hf => vr_fpv hf.1 hf.2 ⟨h.1, by rw [pow2_eq' (by omega)]; exact h.2⟩ hc
  | _, _, .str h => by simp only [value_in_range]; exact valid_chars_of_bound h
  | _, _, .refine h => vr_of_ofTy h
  | _, _, .int _ | _, _, .bool _ | _, _, .adt .. | _, _, .unit | _, _, .rm _ | _, _, .tparam _ _
  | _, _, .fn | _, _, .pi | _, _, .sigma _ | _, _, .set .. | _, _, .map .. | _, _, .tuple _ | _, _, .bag _
  | _, _, .prop => by
    simp [value_in_range]

end Inox.Joined
