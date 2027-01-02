/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The keys of a finite type are counted exactly

The semantics compares two maps of different defaults by counting their keys against the number
of values of the type of the keys (`count_upto`). For the types whose number of values does not
depend on the program (`finKey`: the Booleans, the unit, the characters, the rounding modes, the
bit vectors and the tuples of these), the count is that number, `keyCard`, capped at the bound it is asked for
(`count_upto_finKey`), and no list of distinct values of the type is longer than it
(`length_le_keyCard`).
-/

namespace Inox.KeyCount
open Inox.Semantics

mutual
/-- The types whose values are counted without the program: the Booleans, the unit, the
characters, the rounding modes, the bit vectors and the tuples of these. -/
def finKey : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ => true
  | .FPType e s => decide (1 ≤ e) && decide (2 ≤ s)
  | .TupleType ts => finKeys ts
  | _ => false

/-- All types of the list are of `finKey`. -/
def finKeys : List Ty → Bool
  | [] => true
  | t :: ts => finKey t && finKeys ts
end

mutual
/-- The types of `finKey` without floating-point numbers: the Booleans, the unit, the characters,
the rounding modes, the bit vectors and the tuples of these, whose values are those of their
primitive types in range, with no canonical bit pattern to check. -/
def bitKey : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ => true
  | .TupleType ts => bitKeys ts
  | _ => false

/-- All types of the list are of `bitKey`. -/
def bitKeys : List Ty → Bool
  | [] => true
  | t :: ts => bitKey t && bitKeys ts
end

mutual
theorem finKey_of_bitKey : ∀ {t : Ty}, bitKey t = true → finKey t = true
  | .TupleType ts, h => by simp only [bitKey] at h; simp only [finKey]; exact finKeys_of_bitKeys h
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ | .BVType _ _, _ => rfl
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [bitKey] at h

theorem finKeys_of_bitKeys : ∀ {ts : List Ty}, bitKeys ts = true → finKeys ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bitKeys, Bool.and_eq_true] at h
    simp only [finKeys, finKey_of_bitKey h.1, finKeys_of_bitKeys h.2, Bool.and_self]
end

/-- The number of floating-point numbers of the format `e`, `s`, where `1 ≤ e` and `2 ≤ s`: the
`2 ^ e - 1` exponents that are not the largest, with their sign and significand, then the two
infinities and the NaN, which all patterns of the largest exponent and a nonzero significand are
(`fp_canonical`). -/
def fpCard (e s : Int) : Int := (pow2 e - 1) * pow2 s + 3

mutual
/-- The number of values of a type of `finKey`. -/
def keyCard : Ty → Int
  | .BooleanType => 2
  | .UnitType => 1
  | .CharType => 65536
  | .RoundingModeType => 5
  | .BVType _ w => pow2 w
  | .FPType e s => fpCard e s
  | .TupleType ts => keyCards ts
  | _ => 0

/-- The number of tuples of values of the types of the list. -/
def keyCards : List Ty → Int
  | [] => 1
  | t :: ts => keyCard t * keyCards ts
end

mutual
/-- The value is of a type of `finKey`: a tuple of values of its types, or a primitive value. -/
def keyHas (v : Value) : Ty → Bool
  | .TupleType ts => match v with
    | .TupleV vs => keyHasL vs ts
    | _ => false
  | t => prim_has_type v t

/-- The values are of the types of the list, one by one. -/
def keyHasL : List Value → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => keyHas v t && keyHasL vs ts
  | _, _ => false
end

mutual
/-- Two types of `finKey` are the same. -/
def keyEq : Ty → Ty → Bool
  | .BooleanType, .BooleanType | .UnitType, .UnitType | .CharType, .CharType
  | .RoundingModeType, .RoundingModeType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | .FPType e s, .FPType e' s' => e == e' && s == s'
  | .TupleType ts, .TupleType us => keyEqs ts us
  | _, _ => false

def keyEqs : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => keyEq t u && keyEqs ts us
  | _, _ => false
end

mutual
theorem keyEq_eq : ∀ {t u : Ty}, keyEq t u = true → t = u
  | .TupleType ts, .TupleType us, h => by
    simp only [keyEq] at h; rw [keyEqs_eq h]
  | .BVType s w, .BVType s' w', h => by
    simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .BooleanType, .BooleanType, _ | .UnitType, .UnitType, _ | .CharType, .CharType, _
  | .RoundingModeType, .RoundingModeType, _ => rfl
  | .TupleType _, .IntegerType, h | .TupleType _, .BooleanType, h | .TupleType _, .UnitType, h
  | .TupleType _, .CharType, h | .TupleType _, .RealType, h | .TupleType _, .StringType, h
  | .TupleType _, .BVType _ _, h | .TupleType _, .FPType _ _, h
  | .TupleType _, .RoundingModeType, h | .TupleType _, .TypeParameter _, h
  | .TupleType _, .SetType _, h | .TupleType _, .BagType _, h | .TupleType _, .MapType _ _, h
  | .TupleType _, .FunctionType _ _, h | .TupleType _, .ADTType _ _, h
  | .TupleType _, .RefinementType _ _ _, h | .TupleType _, .PropType, h
  | .TupleType _, .PiType _ _, h | .TupleType _, .SigmaType _ _, h => by simp [keyEq] at h
  | .IntegerType, _, h | .RealType, _, h | .StringType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h
  | .FunctionType _ _, _, h | .ADTType _ _, _, h | .RefinementType _ _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [keyEq] at h
  | .BooleanType, u, h | .UnitType, u, h | .CharType, u, h | .RoundingModeType, u, h
  | .BVType _ _, u, h | .FPType _ _, u, h => by cases u <;> simp_all [keyEq]

theorem keyEqs_eq : ∀ {ts us : List Ty}, keyEqs ts us = true → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
    simp only [keyEqs, Bool.and_eq_true] at h; rw [keyEq_eq h.1, keyEqs_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [keyEqs] at h
end

mutual
theorem keyEq_refl : ∀ {t : Ty}, finKey t = true → keyEq t t = true
  | .TupleType ts, h => by simp only [finKey] at h; simp only [keyEq]; exact keyEqs_refl h
  | .BVType _ _, _ | .FPType _ _, _ => by simp [keyEq]
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ => rfl
  | .IntegerType, h | .RealType, h | .StringType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [finKey] at h

theorem keyEqs_refl : ∀ {ts : List Ty}, finKeys ts = true → keyEqs ts ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [finKeys, Bool.and_eq_true] at h
    simp only [keyEqs, keyEq_refl h.1, keyEqs_refl h.2, Bool.and_self]
end

mutual
/-- The types of `finKey` hold no refinement, so they are their own erasure. -/
theorem erase_finKey : ∀ {t : Ty}, finKey t = true → erase t = t
  | .TupleType ts, h => by
    simp only [finKey] at h; show Ty.TupleType (erase_all ts) = _; rw [erase_all_finKeys h]
  | .BVType _ _, _ | .FPType _ _, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RoundingModeType, _ => by simp only [erase]
  | .IntegerType, h | .RealType, h | .StringType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [finKey] at h

theorem erase_all_finKeys : ∀ {ts : List Ty}, finKeys ts = true → erase_all ts = ts
  | [], _ => by simp only [erase_all]
  | t :: ts, h => by
    simp only [finKeys, Bool.and_eq_true] at h
    simp only [erase_all, erase_finKey h.1, erase_all_finKeys h.2]
end

theorem pow2_pos : ∀ (w : Int), 0 < pow2 w := by
  intro w
  induction h : w.toNat generalizing w with
  | zero =>
    have hw : w ≤ 0 := by omega
    unfold pow2; simp [hw]
  | succ n ih =>
    have hw : ¬ w ≤ 0 := by omega
    have := ih (w - 1) (by omega)
    conv => rhs; unfold pow2
    simp only [hw, dite_false]; omega

theorem pow_upto_two : ∀ (e acc c : Int), 0 ≤ acc →
    pow_upto acc 2 e c = Semantics.min (acc * pow2 e) c := by
  intro e
  induction h : e.toNat generalizing e with
  | zero =>
    intro acc c ha
    have he : e ≤ 0 := by omega
    have p1 : pow2 e = 1 := by unfold pow2; simp [he]
    rw [pow_upto, p1, Int.mul_one]
    simp only [he, dite_true, Semantics.min]
    split <;> split <;> omega
  | succ n ih =>
    intro acc c ha
    have he : ¬ e ≤ 0 := by omega
    have hp := pow2_pos (e - 1)
    have p1 : pow2 e = 2 * pow2 (e - 1) := by
      conv => lhs; unfold pow2
      simp only [he, dite_false]
    have hm : acc ≤ acc * (2 * pow2 (e - 1)) := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * pow2 (e - 1) by omega) ha
      simpa using this
    rw [pow_upto, p1]
    simp only [he, dite_false, show ¬ (2 : Int) ≤ 1 by omega]
    split
    · simp only [Semantics.min]; split <;> omega
    · rw [ih (e - 1) (by omega) (acc * 2) c (by omega), Int.mul_assoc]

theorem fpCard_pos {e s : Int} : 0 < fpCard e s := by
  have := pow2_pos e
  have := Int.mul_nonneg (show 0 ≤ pow2 e - 1 by omega) (Int.le_of_lt (pow2_pos s))
  unfold fpCard; omega

mutual
theorem keyCard_pos : ∀ {t : Ty}, finKey t = true → 0 < keyCard t
  | .TupleType ts, h => by
    simp only [finKey] at h; simp only [keyCard]; exact keyCards_pos h
  | .BVType _ _, _ => by simp only [keyCard]; exact pow2_pos _
  | .FPType _ _, _ => by simp only [keyCard]; exact fpCard_pos
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ => by
    simp only [keyCard]; omega
  | .IntegerType, h | .RealType, h | .StringType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [finKey] at h

theorem keyCards_pos : ∀ {ts : List Ty}, finKeys ts = true → 0 < keyCards ts
  | [], _ => by simp only [keyCards]; omega
  | t :: ts, h => by
    simp only [finKeys, Bool.and_eq_true] at h
    simp only [keyCards]
    exact Int.mul_pos (keyCard_pos h.1) (keyCards_pos h.2)
end

theorem min_of_le {x c : Int} (h : c ≤ x) : Semantics.min x c = c := by
  simp only [Semantics.min]; split <;> omega

theorem min_of_lt {x c : Int} (h : x < c) : Semantics.min x c = x := by
  simp only [Semantics.min, h, dite_true]

/-- Capping a product of positive numbers at `c` caps its factors first. -/
theorem min_mul_min {a b c : Int} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Semantics.min (Semantics.min a c * Semantics.min b c) c = Semantics.min (a * b) c := by
  have hab : a ≤ a * b := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (Int.le_of_lt ha); simpa using this
  have hba : b ≤ a * b := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (Int.le_of_lt hb); simpa using this
  by_cases h1 : a < c <;> by_cases h2 : b < c
  · rw [min_of_lt h1, min_of_lt h2]
  · rw [min_of_lt h1, min_of_le (show c ≤ b by omega), min_of_le (show c ≤ a * b by omega),
      min_of_le]
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (Int.le_of_lt hc); simpa using this
  · rw [min_of_le (show c ≤ a by omega), min_of_lt h2, min_of_le (show c ≤ a * b by omega),
      min_of_le]
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (Int.le_of_lt hc); simpa using this
  · rw [min_of_le (show c ≤ a by omega), min_of_le (show c ≤ b by omega),
      min_of_le (show c ≤ a * b by omega), min_of_le]
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.le_of_lt hc); simpa using this

theorem le_mul_one {a b : Int} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  have := Int.mul_le_mul_of_nonneg_left hb ha; simpa using this

/-- The count of the floating-point numbers of the semantics, capped at a positive `c`, is
`fpCard` capped at `c`. -/
theorem count_fp {e s c : Int} (hc : 0 < c) :
    Semantics.min (pow_upto (pow_upto 1 2 e c - 1) 2 s c + 3) c = Semantics.min (fpCard e s) c := by
  rw [pow_upto_two e 1 c (by omega), Int.one_mul]
  have hA := pow2_pos e
  have hS := pow2_pos s
  unfold fpCard
  by_cases hc' : pow2 e < c
  · rw [min_of_lt hc', pow_upto_two s _ c (by omega)]
    generalize (pow2 e - 1) * pow2 s = X
    simp only [Semantics.min]; (repeat' split) <;> omega
  · rw [min_of_le (by omega : c ≤ pow2 e), pow_upto_two s _ c (by omega)]
    have l1 : c - 1 ≤ (c - 1) * pow2 s := le_mul_one (by omega) (by omega)
    have l2 : (c - 1) * pow2 s ≤ (pow2 e - 1) * pow2 s :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    generalize (c - 1) * pow2 s = Y at *
    generalize (pow2 e - 1) * pow2 s = X at *
    simp only [Semantics.min]; (repeat' split) <;> omega

mutual
/-- The count of the values of a type of `finKey`, capped at a positive `c`, is its number of
values capped at `c`, in every program. -/
theorem count_upto_finKey {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {t : Ty}, finKey t = true → 0 < c →
      count_upto ss cs k c t = some (Semantics.min (keyCard t) c)
  | .TupleType ts, h, hc => by
    simp only [finKey] at h
    rw [count_upto]; simp only [keyCard]; exact count_product_finKeys h hc
  | .BVType _ _, _, _ => by
    rw [count_upto]; simp only [keyCard]; rw [pow_upto_two _ _ _ (by omega), Int.one_mul]
  | .FPType _ _, _, hc => by
    rw [count_upto]; simp only [keyCard]; rw [count_fp hc]
  | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RoundingModeType, _, _ => by
    rw [count_upto]; simp only [keyCard]
  | .IntegerType, h, _ | .RealType, h, _ | .StringType, h, _
  | .TypeParameter _, h, _ | .SetType _, h, _ | .BagType _, h, _ | .MapType _ _, h, _
  | .FunctionType _ _, h, _ | .ADTType _ _, h, _ | .RefinementType _ _ _, h, _ | .PropType, h, _
  | .PiType _ _, h, _ | .SigmaType _ _, h, _ => by simp [finKey] at h

theorem count_product_finKeys {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {ts : List Ty}, finKeys ts = true → 0 < c →
      count_product ss cs k c ts = some (Semantics.min (keyCards ts) c)
  | [], _, _ => by rw [count_product]; simp only [keyCards]
  | t :: ts, h, hc => by
    simp only [finKeys, Bool.and_eq_true] at h
    rw [count_product, count_upto_finKey h.1 hc, count_product_finKeys h.2 hc]
    simp only [keyCards]
    rw [min_mul_min (keyCard_pos h.1) (keyCards_pos h.2) hc]
end

theorem pow2_nonpos {w : Int} (h : w ≤ 0) : pow2 w = 1 := by unfold pow2; simp [h]

theorem pow2_succ {w : Int} (h : 0 < w) : pow2 w = 2 * pow2 (w - 1) := by
  conv => lhs; unfold pow2
  simp [show ¬ w ≤ 0 by omega]

theorem pow2_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b := by
  induction h : b.toNat generalizing b with
  | zero => rw [show b = 0 by omega, pow2_nonpos (Int.le_refl 0), Int.add_zero, Int.mul_one]
  | succ n ih =>
    rw [pow2_succ (by omega), pow2_succ (show 0 < b by omega), show a + b - 1 = a + (b - 1) by omega,
      ih (b := b - 1) (by omega) (by omega), ← Int.mul_assoc, Int.mul_comm 2, Int.mul_assoc]

theorem pow2_mono {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases ha : a ≤ 0
  · rw [pow2_nonpos ha]; exact pow2_pos b
  · rw [show b = a + (b - a) by omega, pow2_add (by omega) (by omega)]
    have := pow2_pos a
    have : 1 ≤ pow2 (b - a) := pow2_pos (b - a)
    exact le_mul_one (by omega) this

/-! ## Floating-point numbers -/

/-- The code of a floating-point number of the format `e`, `s`: below `2 ^ e - 1` times `2 ^ s`,
the numbers that are not infinite nor NaN, then the two infinities and the NaN. -/
def fpCode (e s x : Int) : Int :=
  if s ≤ 0 then x else
  if x / pow2 (s - 1) % pow2 e ≠ pow2 e - 1 then
    (if x / pow2 (s - 1) < pow2 e then x / pow2 (s - 1) else x / pow2 (s - 1) - 1) * pow2 (s - 1) +
      x % pow2 (s - 1)
  else if x % pow2 (s - 1) = 0 then
    (2 * pow2 e - 2) * pow2 (s - 1) + (if x / pow2 (s - 1) < pow2 e then 0 else 1)
  else (2 * pow2 e - 2) * pow2 (s - 1) + 2

theorem div_mod_unique {B q q' f f' : Int} (hB : 0 < B) (hf : 0 ≤ f) (hf' : f < B) (hg : 0 ≤ f')
    (hg' : f' < B) (h : q * B + f = q' * B + f') : q = q' ∧ f = f' := by
  have e1 : (f + q * B) / B = q := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hf hf', Int.zero_add]
  have e2 : (f' + q' * B) / B = q' := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hg hg', Int.zero_add]
  have : q = q' := by rw [← e1, ← e2, Int.add_comm f, Int.add_comm f', h]
  subst this
  exact ⟨rfl, by omega⟩

/-- The facts on the digits of a floating-point number of a format with `s ≥ 1`. -/
theorem fp_digits {e s x : Int} (hs : 0 < s) (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) :
    0 < pow2 e ∧ 0 < pow2 (s - 1) ∧ 0 ≤ x / pow2 (s - 1) ∧ x / pow2 (s - 1) < 2 * pow2 e ∧
      0 ≤ x % pow2 (s - 1) ∧ x % pow2 (s - 1) < pow2 (s - 1) ∧
      x / pow2 (s - 1) * pow2 (s - 1) + x % pow2 (s - 1) = x ∧ pow2 s = 2 * pow2 (s - 1) := by
  have hA : 0 < pow2 e := pow2_pos e
  have hB : 0 < pow2 (s - 1) := pow2_pos (s - 1)
  have h2 : pow2 s = 2 * pow2 (s - 1) := pow2_succ hs
  have hlt : x < 2 * pow2 e * pow2 (s - 1) := by
    by_cases he : 0 ≤ e
    · rw [pow2_add he (by omega), h2] at hx'
      rw [Int.mul_comm 2 (pow2 e), Int.mul_assoc]; exact hx'
    · have : pow2 (e + s) ≤ pow2 s := pow2_mono (by omega)
      rw [pow2_nonpos (show e ≤ 0 by omega)]; omega
  refine ⟨hA, hB, Int.ediv_nonneg hx (by omega), Int.ediv_lt_of_lt_mul hB hlt,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hB, Int.ediv_mul_add_emod x _, h2⟩

/-- The quotient by `A` of a number below `2 * A` that is `A - 1` modulo `A`. -/
theorem mod_top {A q : Int} (hA : 0 < A) (hq : 0 ≤ q) (hq' : q < 2 * A) :
    q % A = A - 1 ↔ q = A - 1 ∨ q = 2 * A - 1 := by
  have e := Int.mul_ediv_add_emod q A
  have h0 : 0 ≤ q / A := Int.ediv_nonneg hq (by omega)
  have h1 : q / A < 2 := Int.ediv_lt_of_lt_mul hA (by omega)
  have hr := Int.emod_nonneg q (by omega : A ≠ 0)
  have hr' := Int.emod_lt_of_pos q hA
  have : q / A = 0 ∨ q / A = 1 := by omega
  rcases this with h | h <;> rw [h] at e <;> simp at e <;> omega

theorem fpCode_lt {e s x : Int} (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) :
    0 ≤ fpCode e s x ∧ fpCode e s x < fpCard e s := by
  unfold fpCode fpCard
  by_cases hs : s ≤ 0
  · simp only [hs, ite_true]
    have := pow2_mono (show e + s ≤ e by omega)
    rw [pow2_nonpos hs]; omega
  simp only [hs, ite_false]
  obtain ⟨hA, hB, hq, hq', hf, hf', _, h2⟩ := fp_digits (by omega : 0 < s) hx hx'
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize x / B = q at *
  generalize x % B = f at *
  rw [h2]
  have top : (2 * A - 2) * B = (A - 1) * (2 * B) := by
    rw [show 2 * A - 2 = (A - 1) * 2 by omega, Int.mul_assoc]
  have hX : 0 ≤ (2 * A - 2) * B := by rw [top]; exact Int.mul_nonneg (by omega) (by omega)
  split
  · next hm =>
    have : q ≠ A - 1 ∧ q ≠ 2 * A - 1 := by
      constructor <;> intro h <;> exact hm ((mod_top hA hq hq').2 (by omega))
    generalize hq'' : (if q < A then q else q - 1) = r
    have hr : 0 ≤ r ∧ r ≤ 2 * A - 3 := by
      rw [← hq'']; split <;> omega
    have l1 : r * B + B ≤ (2 * A - 2) * B := by
      have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * A - 2 by omega) (by omega : 0 ≤ B)
      rw [Int.add_mul, Int.one_mul] at this; exact this
    have l0 : 0 ≤ r * B := Int.mul_nonneg hr.1 (by omega)
    rw [← top]; omega
  · split
    · split <;> rw [← top] <;> omega
    · rw [← top]; omega

theorem fpCode_inj {e s x y : Int} (hx : 0 ≤ x) (hx' : x < pow2 (e + s)) (cx : x = fp_canonical e s x)
    (hy : 0 ≤ y) (hy' : y < pow2 (e + s)) (cy : y = fp_canonical e s y)
    (h : fpCode e s x = fpCode e s y) : x = y := by
  unfold fpCode at h
  by_cases hs : s ≤ 0
  · simpa [hs] using h
  simp only [hs, ite_false] at h
  have nanx : x / pow2 (s - 1) % pow2 e = pow2 e - 1 → x % pow2 (s - 1) ≠ 0 →
      x = fp_nan_bits e s := fun h1 h2 => by
    rw [cx]; unfold fp_canonical; simp [fp_nan, fp_exp, fp_max_exp, fp_frac, h1, h2]
  have nany : y / pow2 (s - 1) % pow2 e = pow2 e - 1 → y % pow2 (s - 1) ≠ 0 →
      y = fp_nan_bits e s := fun h1 h2 => by
    rw [cy]; unfold fp_canonical; simp [fp_nan, fp_exp, fp_max_exp, fp_frac, h1, h2]
  obtain ⟨hA, hB, hq, hq', hf, hf', ex, _⟩ := fp_digits (by omega : 0 < s) hx hx'
  obtain ⟨_, _, hr, hr', hg, hg', ey, _⟩ := fp_digits (by omega : 0 < s) hy hy'
  generalize fp_nan_bits e s = N at *
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize x / B = q at *
  generalize x % B = f at *
  generalize y / B = q2 at *
  generalize y % B = f2 at *
  have hX : ∀ r, r ≤ 2 * A - 3 → r * B + B ≤ (2 * A - 2) * B := fun r hr => by
    have := Int.mul_le_mul_of_nonneg_right (show r + 1 ≤ 2 * A - 2 by omega) (by omega : 0 ≤ B)
    rw [Int.add_mul, Int.one_mul] at this; exact this
  have mt1 := mod_top hA hq hq'
  have mt2 := mod_top hA hr hr'
  -- the first category: neither infinite nor NaN
  have cat1 : ∀ {q f : Int}, 0 ≤ q → q < 2 * A → ¬ q % A = A - 1 →
      0 ≤ (if q < A then q else q - 1) ∧ (if q < A then q else q - 1) ≤ 2 * A - 3 := by
    intro q f h0 h1 hm
    have := mod_top (q := q) hA h0 h1
    split <;> refine ⟨by omega, Classical.byContradiction fun hc => hm (this.2 (by omega))⟩
  have l0 : ∀ r, 0 ≤ r → 0 ≤ r * B := fun r h => Int.mul_nonneg h (by omega)
  by_cases m1 : q % A = A - 1 <;> by_cases m2 : q2 % A = A - 1 <;>
    simp only [m1, m2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h
  · by_cases z1 : f = 0 <;> by_cases z2 : f2 = 0 <;> simp only [z1, z2, ite_true, ite_false] at h
    · subst z1; subst z2
      rcases mt1.1 m1 with e1 | e1 <;> rcases mt2.1 m2 with e2 | e2 <;> subst e1 <;> subst e2 <;>
        omega
    · split at h <;> omega
    · split at h <;> omega
    · rw [nanx m1 z1, nany m2 z2]
  · obtain ⟨c1, c2⟩ := cat1 (f := f2) hr hr' m2
    generalize (if q2 < A then q2 else q2 - 1) = r at h c1 c2
    have := hX _ c2; have := l0 _ c1
    split at h <;> (try split at h) <;> omega
  · obtain ⟨c1, c2⟩ := cat1 (f := f) hq hq' m1
    generalize (if q < A then q else q - 1) = r at h c1 c2
    have := hX _ c2; have := l0 _ c1
    split at h <;> (try split at h) <;> omega
  · obtain ⟨e1, e2⟩ := div_mod_unique hB hf hf' hg hg' h
    have hqq : q = q2 := by
      split at e1 <;> split at e1
      · exact e1
      · exact absurd (mt1.2 (by omega)) m1
      · exact absurd (mt2.2 (by omega)) m2
      · omega
    rw [← ex, ← ey, e2, hqq]

/-- A primitive value as a number below `keyCard t`, where it is of type `t`. -/
def baseCode : Value → Int
  | .BoolV b => if b then 1 else 0
  | .CharV c => c
  | .RoundingModeV .RNE => 0
  | .RoundingModeV .RNA => 1
  | .RoundingModeV .RTP => 2
  | .RoundingModeV .RTN => 3
  | .RoundingModeV .RTZ => 4
  | .BVV _ _ x => x
  | .FPV e s x => fpCode e s x
  | _ => 0

mutual
/-- The value as a number below `keyCard t`, where it is of type `t`: tuples are numbered with
their first component as the lowest digit. -/
def keyCode : Ty → Value → Int
  | .TupleType ts, .TupleV vs => keyCodeL ts vs
  | _, v => baseCode v

def keyCodeL : List Ty → List Value → Int
  | t :: ts, v :: vs => keyCode t v + keyCard t * keyCodeL ts vs
  | _, _ => 0
end

/-- The primitive types of `finKey`. -/
def primKey : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ => true
  | .FPType e s => decide (1 ≤ e) && decide (2 ≤ s)
  | _ => false

theorem baseCode_lt {t : Ty} {v : Value} (h : prim_has_type v t = true) (ht : primKey t = true) :
    0 ≤ baseCode v ∧ baseCode v < keyCard t := by
  cases t
  case FPType e s =>
    cases v <;> simp only [prim_has_type, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, -⟩ := h
    simp only [baseCode, keyCard]; exact fpCode_lt h1 h2
  all_goals simp only [primKey, Bool.false_eq_true] at ht <;>
    cases v <;> simp [prim_has_type] at h <;> simp only [baseCode, keyCard]
  all_goals first
    | omega
    | (rename_i b; cases b <;> simp)
    | (rename_i m; cases m <;> simp)

theorem baseCode_inj {t : Ty} {v w : Value} (hv : prim_has_type v t = true)
    (hw : prim_has_type w t = true) (ht : primKey t = true) (h : baseCode v = baseCode w) :
    v = w := by
  cases t
  case FPType e s =>
    cases v <;> simp only [prim_has_type, Bool.false_eq_true] at hv
    cases w <;> simp only [prim_has_type, Bool.false_eq_true] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv hw
    obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := hv
    obtain ⟨⟨rfl, rfl⟩, ⟨g1, g2⟩, g3⟩ := hw
    simp only [baseCode] at h
    rw [fpCode_inj h1 h2 h3 g1 g2 g3 h]
  all_goals simp only [primKey, Bool.false_eq_true] at ht <;>
    cases v <;> simp [prim_has_type] at hv <;> cases w <;> simp [prim_has_type] at hw <;>
    simp only [baseCode] at h
  all_goals first
    | rfl
    | (subst h; rfl)
    | (rename_i a b; cases a <;> cases b <;> simp_all)
    | (obtain ⟨⟨rfl, rfl⟩, -⟩ := hv; obtain ⟨⟨rfl, rfl⟩, -⟩ := hw; subst h; rfl)

/-- A type of `finKey` is a tuple type or a primitive one. -/
theorem finKey_cases {t : Ty} (ht : finKey t = true) :
    (∃ ts, t = .TupleType ts ∧ finKeys ts = true) ∨ primKey t = true := by
  cases t <;> simp_all [finKey, primKey]

/-- Mixed-radix digits: `a + A * b` is below `A * B` for digits `a < A` and `b < B`. -/
theorem digits_lt {a b A B : Int} (ha : 0 ≤ a ∧ a < A) (hb : 0 ≤ b ∧ b < B) :
    0 ≤ a + A * b ∧ a + A * b < A * B := by
  have h1 : 0 ≤ A * b := Int.mul_nonneg (by omega) hb.1
  have h2 : A * b ≤ A * (B - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h3 : A * (B - 1) = A * B - A := by rw [Int.mul_sub, Int.mul_one]
  omega

/-- Mixed-radix digits are unique. -/
theorem digits_inj {a b a' b' A : Int} (ha : 0 ≤ a ∧ a < A) (ha' : 0 ≤ a' ∧ a' < A)
    (h : a + A * b = a' + A * b') : a = a' ∧ b = b' := by
  have hb : b = b' := by
    rcases Int.lt_trichotomy b b' with hl | he | hl
    · have : A * (b + 1) ≤ A * b' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one] at this; omega
    · exact he
    · have : A * (b' + 1) ≤ A * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one] at this; omega
  subst hb; exact ⟨by omega, rfl⟩

mutual
theorem keyCode_lt : ∀ {t : Ty} {v : Value}, keyHas v t = true → finKey t = true →
    0 ≤ keyCode t v ∧ keyCode t v < keyCard t
  | .TupleType ts, v, h, ht => by
    cases v <;> simp only [keyHas, Bool.false_eq_true] at h
    simp only [finKey] at ht; simp only [keyCode, keyCard]; exact keyCodeL_lt h ht
  | .BooleanType, v, h, ht | .UnitType, v, h, ht | .CharType, v, h, ht
  | .RoundingModeType, v, h, ht | .BVType _ _, v, h, ht => by
    cases v <;> first | (simp only [keyCode]; exact baseCode_lt (by simpa [keyHas] using h) rfl) |
      (simp [keyHas, prim_has_type] at h)
  | .FPType _ _, v, h, ht => by
    simp only [keyCode]; exact baseCode_lt (by simpa [keyHas] using h) (by simpa [primKey, finKey] using ht)
  | .IntegerType, _, _, ht | .RealType, _, _, ht | .StringType, _, _, ht
  | .TypeParameter _, _, _, ht | .SetType _, _, _, ht | .BagType _, _, _, ht
  | .MapType _ _, _, _, ht | .FunctionType _ _, _, _, ht | .ADTType _ _, _, _, ht
  | .RefinementType _ _ _, _, _, ht | .PropType, _, _, ht | .PiType _ _, _, _, ht
  | .SigmaType _ _, _, _, ht => by simp [finKey] at ht

theorem keyCodeL_lt : ∀ {ts : List Ty} {vs : List Value}, keyHasL vs ts = true →
    finKeys ts = true → 0 ≤ keyCodeL ts vs ∧ keyCodeL ts vs < keyCards ts
  | [], [], _, _ => by simp only [keyCodeL, keyCards]; omega
  | t :: ts, v :: vs, h, ht => by
    simp only [keyHasL, finKeys, Bool.and_eq_true] at h ht
    simp only [keyCodeL, keyCards]
    exact digits_lt (keyCode_lt h.1 ht.1) (keyCodeL_lt h.2 ht.2)
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [keyHasL] at h
end

mutual
theorem keyCode_inj : ∀ {t : Ty} {v w : Value}, keyHas v t = true → keyHas w t = true →
    finKey t = true → keyCode t v = keyCode t w → v = w
  | .TupleType ts, v, w, hv, hw, ht, h => by
    cases v <;> simp only [keyHas, Bool.false_eq_true] at hv
    cases w <;> simp only [keyHas, Bool.false_eq_true] at hw
    simp only [finKey] at ht; simp only [keyCode] at h
    rw [keyCodeL_inj hv hw ht h]
  | .BooleanType, v, w, hv, hw, _, h | .UnitType, v, w, hv, hw, _, h
  | .CharType, v, w, hv, hw, _, h | .RoundingModeType, v, w, hv, hw, _, h
  | .BVType _ _, v, w, hv, hw, _, h => by
    simp only [keyHas] at hv hw
    exact baseCode_inj hv hw rfl h
  | .FPType _ _, v, w, hv, hw, ht, h => by
    simp only [keyHas] at hv hw
    exact baseCode_inj hv hw (by simpa [primKey, finKey] using ht) h
  | .IntegerType, _, _, _, _, ht, _ | .RealType, _, _, _, _, ht, _ | .StringType, _, _, _, _, ht, _
  | .TypeParameter _, _, _, _, _, ht, _
  | .SetType _, _, _, _, _, ht, _ | .BagType _, _, _, _, _, ht, _
  | .MapType _ _, _, _, _, _, ht, _ | .FunctionType _ _, _, _, _, _, ht, _
  | .ADTType _ _, _, _, _, _, ht, _ | .RefinementType _ _ _, _, _, _, _, ht, _
  | .PropType, _, _, _, _, ht, _ | .PiType _ _, _, _, _, _, ht, _
  | .SigmaType _ _, _, _, _, _, ht, _ => by simp [finKey] at ht

theorem keyCodeL_inj : ∀ {ts : List Ty} {vs ws : List Value}, keyHasL vs ts = true →
    keyHasL ws ts = true → finKeys ts = true → keyCodeL ts vs = keyCodeL ts ws → vs = ws
  | [], [], [], _, _, _, _ => rfl
  | t :: ts, v :: vs, w :: ws, hv, hw, ht, h => by
    simp only [keyHasL, finKeys, Bool.and_eq_true] at hv hw ht
    simp only [keyCodeL] at h
    obtain ⟨h1, h2⟩ := digits_inj (keyCode_lt hv.1 ht.1) (keyCode_lt hw.1 ht.1) h
    rw [keyCode_inj hv.1 hw.1 ht.1 h1, keyCodeL_inj hv.2 hw.2 ht.2 h2]
  | [], _ :: _, _, hv, _, _, _ | _ :: _, [], _, hv, _, _, _ => by simp [keyHasL] at hv
  | [], [], _ :: _, _, hw, _, _ | _ :: _, _ :: _, [], _, hw, _, _ => by simp [keyHasL] at hw
end

/-- No list of pairwise distinct values of a type of `finKey` is longer than its number of
values. -/
theorem length_le_keyCard {t : Ty} (ht : finKey t = true) {L : List Value}
    (hd : L.Pairwise (· ≠ ·)) (hL : ∀ x ∈ L, keyHas x t = true) :
    (L.length : Int) ≤ keyCard t := by
  have hn : (L.map fun v => (keyCode t v).toNat).Nodup := by
    refine List.Pairwise.map _ (R := fun a b => a ∈ L ∧ b ∈ L ∧ a ≠ b) (fun a b hab => ?_)
      (hd.imp_of_mem fun ha hb hne => ⟨ha, hb, hne⟩)
    obtain ⟨ha, hb, hne⟩ := hab
    intro he
    have c1 := keyCode_lt (hL a ha) ht
    have c2 := keyCode_lt (hL b hb) ht
    exact hne (keyCode_inj (hL a ha) (hL b hb) ht (by omega))
  have hs : (L.map fun v => (keyCode t v).toNat) ⊆ List.range (keyCard t).toNat := by
    intro n hn'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn'
    have := keyCode_lt (hL v hv) ht
    exact List.mem_range.2 (by omega)
  have := List.Nodup.length_le_of_subset hn hs
  simp only [List.length_map, List.length_range] at this
  have := keyCard_pos ht
  omega

/-! ## The floating-point numbers of a format, listed -/

/-- The bit patterns of the floating-point numbers of the format `e`, `s`, in increasing order:
the positive numbers below the infinity, the positive infinity, the NaN, the negative numbers
above the infinity, and the negative infinity. -/
def fpBits (e s : Int) : List Int :=
  let h := pow2 e * pow2 (s - 1)
  let M := (pow2 e - 1) * pow2 (s - 1)
  (List.range M.toNat).map (fun i : Nat => (i : Int)) ++ [M, fp_nan_bits e s] ++
    (List.range M.toNat).map (fun i : Nat => h + (i : Int)) ++ [h + M]

/-- The floating-point numbers of the format `e`, `s`: the values of `FPType e s`. -/
def fpKeys (e s : Int) : List Value := (fpBits e s).map (Value.FPV e s)

/-- The facts on the powers of two of a format with `1 ≤ e` and `2 ≤ s`. -/
theorem fp_pows {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    2 ≤ pow2 e ∧ pow2 (s - 1) = 2 * pow2 (s - 2) ∧ 0 < pow2 (s - 2) ∧
      pow2 (e + s) = 2 * (pow2 e * pow2 (s - 1)) ∧
      fp_nan_bits e s = (pow2 e - 1) * pow2 (s - 1) + pow2 (s - 2) := by
  have h1 : pow2 e = 2 * pow2 (e - 1) := pow2_succ (by omega)
  have := pow2_pos (e - 1)
  have h2 : pow2 (s - 1) = 2 * pow2 (s - 1 - 1) := pow2_succ (by omega)
  rw [show s - 1 - 1 = s - 2 by omega] at h2
  have h3 : pow2 (e + s) = pow2 e * pow2 s := pow2_add (by omega) (by omega)
  have h4 : pow2 s = 2 * pow2 (s - 1) := pow2_succ (by omega)
  refine ⟨by omega, h2, pow2_pos _, ?_, ?_⟩
  · rw [h3, h4, ← Int.mul_assoc, Int.mul_comm (pow2 e) 2, Int.mul_assoc]
  · simp [fp_nan_bits, fp_bits, fp_max_exp]

/-- The patterns of `fpBits` are the canonical patterns of the format. -/
theorem mem_fpBits {e s x : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    x ∈ fpBits e s ↔ 0 ≤ x ∧ x < pow2 (e + s) ∧ fp_canonical e s x = x := by
  obtain ⟨hA, hB, hN, hE, hn⟩ := fp_pows he hs
  have nan_iff : ∀ y, fp_nan e s y = true ↔
      y / pow2 (s - 1) % pow2 e = pow2 e - 1 ∧ y % pow2 (s - 1) ≠ 0 := fun y => by
    unfold fp_nan fp_exp fp_max_exp fp_frac
    by_cases h1 : y / pow2 (s - 1) % pow2 e = pow2 e - 1 <;>
      by_cases h2 : y % pow2 (s - 1) = 0 <;> simp [h1, h2]
  have can : ∀ y, ¬ (y / pow2 (s - 1) % pow2 e = pow2 e - 1 ∧ y % pow2 (s - 1) ≠ 0) →
      fp_canonical e s y = y := fun y hy => by
    unfold fp_canonical; split
    · exact absurd ((nan_iff y).1 ‹_›) hy
    · rfl
  have cann : fp_canonical e s (fp_nan_bits e s) = fp_nan_bits e s := by
    unfold fp_canonical; split <;> rfl
  have nanx : ∀ y, y / pow2 (s - 1) % pow2 e = pow2 e - 1 → y % pow2 (s - 1) ≠ 0 →
      fp_canonical e s y = fp_nan_bits e s := fun y h1 h2 => by
    unfold fp_canonical; split
    · rfl
    · exact absurd ((nan_iff y).2 ⟨h1, h2⟩) ‹_›
  unfold fpBits
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  rw [hE]
  generalize fp_nan_bits e s = Nb at *
  subst hn
  generalize hAe : pow2 e = A at *
  generalize hBe : pow2 (s - 1) = B at *
  generalize pow2 (s - 2) = Nn at *
  subst hB
  have hBpos : 0 < 2 * Nn := by omega
  have hM0 : 0 ≤ (A - 1) * (2 * Nn) := Int.mul_nonneg (by omega) (by omega)
  have hMh : (A - 1) * (2 * Nn) + 2 * Nn = A * (2 * Nn) := by
    rw [Int.sub_mul, Int.one_mul]; omega
  -- the digits of a pattern of the form `q * B + f`
  have digits : ∀ q f : Int, 0 ≤ f → f < 2 * Nn →
      (q * (2 * Nn) + f) / (2 * Nn) = q ∧ (q * (2 * Nn) + f) % (2 * Nn) = f := fun q f h0 h1 => by
    constructor
    · rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1,
        Int.zero_add]
    · rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  constructor
  · intro hx
    rcases hx with ((⟨i, hi, rfl⟩ | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
    · -- a positive number below the infinity
      have hi' : (i : Int) < (A - 1) * (2 * Nn) := by omega
      have hq : (i : Int) / (2 * Nn) < A - 1 := Int.ediv_lt_of_lt_mul hBpos (by
        have := Int.mul_comm (A - 1) (2 * Nn); omega)
      have hq0 : 0 ≤ (i : Int) / (2 * Nn) := Int.ediv_nonneg (by omega) (by omega)
      refine ⟨by omega, by omega, can _ fun ⟨h1, _⟩ => ?_⟩
      rw [Int.emod_eq_of_lt hq0 (by omega)] at h1; omega
    · -- the positive infinity
      refine ⟨hM0, by omega, can _ fun ⟨_, h2⟩ => h2 ?_⟩
      exact Int.mul_emod_left _ _
    · -- the NaN
      exact ⟨by omega, by omega, cann⟩
    · -- a negative number above the infinity
      have hi' : (i : Int) < (A - 1) * (2 * Nn) := by omega
      have hq : (i : Int) / (2 * Nn) < A - 1 := Int.ediv_lt_of_lt_mul hBpos (by
        have := Int.mul_comm (A - 1) (2 * Nn); omega)
      have hq0 : 0 ≤ (i : Int) / (2 * Nn) := Int.ediv_nonneg (by omega) (by omega)
      refine ⟨by omega, by omega, can _ fun ⟨h1, _⟩ => ?_⟩
      rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), ← Int.emod_eq_add_self_emod,
        Int.emod_eq_of_lt hq0 (by omega)] at h1
      omega
    · -- the negative infinity
      refine ⟨by omega, by omega, can _ fun ⟨_, h2⟩ => h2 ?_⟩
      rw [← Int.add_mul]; exact Int.mul_emod_left _ _
  · rintro ⟨h0, h1, h2⟩
    have hq0 : 0 ≤ x / (2 * Nn) := Int.ediv_nonneg h0 (by omega)
    have hq1 : x / (2 * Nn) < 2 * A := Int.ediv_lt_of_lt_mul hBpos (by
      have := Int.mul_comm A (2 * Nn); have := Int.mul_assoc (2 * Nn) 2 A
      have := Int.mul_comm (2 * Nn) 2; have := Int.mul_assoc 2 (2 * Nn) A
      have := Int.mul_assoc 2 A (2 * Nn); omega)
    have hf0 : 0 ≤ x % (2 * Nn) := Int.emod_nonneg _ (by omega)
    have hf1 : x % (2 * Nn) < 2 * Nn := Int.emod_lt_of_pos _ hBpos
    have ex : x / (2 * Nn) * (2 * Nn) + x % (2 * Nn) = x := Int.ediv_mul_add_emod x _
    have mt := mod_top (by omega : 0 < A) hq0 hq1
    by_cases hm : x / (2 * Nn) % A = A - 1 ∧ x % (2 * Nn) ≠ 0
    · rw [nanx x hm.1 hm.2] at h2
      left; left; right; right; exact h2.symm
    generalize x / (2 * Nn) = q at *
    generalize x % (2 * Nn) = f at *
    subst ex
    by_cases ht : q % A = A - 1
    · have hf : f = 0 := Classical.byContradiction fun hf => hm ⟨ht, hf⟩
      subst hf
      rcases mt.1 ht with rfl | rfl
      · left; left; right; left; omega
      · right
        rw [Int.add_zero, ← Int.add_mul]; congr 1; omega
    · have hne : q ≠ A - 1 ∧ q ≠ 2 * A - 1 := ⟨fun h => ht (mt.2 (Or.inl h)),
        fun h => ht (mt.2 (Or.inr h))⟩
      by_cases hlo : q < A
      · have : (q + 1) * (2 * Nn) ≤ (A - 1) * (2 * Nn) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.add_mul, Int.one_mul] at this
        have := Int.mul_nonneg hq0 (show 0 ≤ 2 * Nn by omega)
        left; left; left
        exact ⟨(q * (2 * Nn) + f).toNat, by omega, by omega⟩
      · have : (q - A + 1) * (2 * Nn) ≤ (A - 1) * (2 * Nn) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.add_mul, Int.one_mul, Int.sub_mul] at this
        have := Int.mul_nonneg (show 0 ≤ q - A by omega) (show 0 ≤ 2 * Nn by omega)
        rw [Int.sub_mul] at this
        left; right
        exact ⟨(q * (2 * Nn) + f - A * (2 * Nn)).toNat, by omega, by omega⟩

/-- The patterns of `fpBits` are increasing. -/
theorem fpBits_sorted {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) : (fpBits e s).Pairwise (· < ·) := by
  obtain ⟨hA, hB, hN, -, hn⟩ := fp_pows he hs
  unfold fpBits
  rw [hn]
  generalize pow2 e = A at *
  generalize pow2 (s - 1) = B at *
  generalize pow2 (s - 2) = Nn at *
  subst hB
  have hM0 : 0 ≤ (A - 1) * (2 * Nn) := Int.mul_nonneg (by omega) (by omega)
  have hMh : (A - 1) * (2 * Nn) + 2 * Nn = A * (2 * Nn) := by
    rw [Int.sub_mul, Int.one_mul]; omega
  generalize (A - 1) * (2 * Nn) = M at *
  generalize A * (2 * Nn) = h at *
  simp only [List.pairwise_append, List.pairwise_cons, List.pairwise_map, List.mem_append,
    List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    List.Pairwise.nil, and_true, forall_exists_index, and_imp]
  and_intros
  all_goals first
    | exact List.pairwise_lt_range.imp (fun h => by omega)
    | (intros; contradiction)
    | (intros; subst_vars; omega)

/-- The number of canonical patterns of a format is `fpCard`. -/
theorem length_fpBits {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    ((fpBits e s).length : Int) = fpCard e s := by
  obtain ⟨hA, hB, hN, -, -⟩ := fp_pows he hs
  unfold fpBits fpCard
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  have h4 : pow2 s = 2 * pow2 (s - 1) := pow2_succ (by omega)
  rw [h4]
  have : 0 ≤ (pow2 e - 1) * pow2 (s - 1) := Int.mul_nonneg (by omega) (by omega)
  have e2 : (pow2 e - 1) * (2 * pow2 (s - 1)) = 2 * ((pow2 e - 1) * pow2 (s - 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (pow2 e - 1) 2, Int.mul_assoc]
  rw [e2]; omega

/-- The values of `fpKeys e s` are the values of `FPType e s`. -/
theorem mem_fpKeys {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) {v : Value} :
    v ∈ fpKeys e s ↔ prim_has_type v (.FPType e s) = true := by
  unfold fpKeys
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (mem_fpBits he hs).1 hx
    simp [prim_has_type, h1, h2, h3]
  · intro h
    cases v <;> simp only [prim_has_type, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := h
    exact ⟨_, (mem_fpBits he hs).2 ⟨h1, h2, h3.symm⟩, rfl⟩

theorem fpKeys_nodup {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) : (fpKeys e s).Nodup :=
  ((fpBits_sorted he hs).imp Int.ne_of_lt).map _ fun _ _ h e => h (by cases e; rfl)

theorem length_fpKeys {e s : Int} (he : 1 ≤ e) (hs : 2 ≤ s) :
    ((fpKeys e s).length : Int) = keyCard (.FPType e s) := by
  simp only [fpKeys, List.length_map, keyCard]; exact length_fpBits he hs

end Inox.KeyCount
