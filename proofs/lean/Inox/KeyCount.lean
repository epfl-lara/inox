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
  | .TupleType ts => finKeys ts
  | _ => false

/-- All types of the list are of `finKey`. -/
def finKeys : List Ty → Bool
  | [] => true
  | t :: ts => finKey t && finKeys ts
end

mutual
/-- The number of values of a type of `finKey`. -/
def keyCard : Ty → Int
  | .BooleanType => 2
  | .UnitType => 1
  | .CharType => 65536
  | .RoundingModeType => 5
  | .BVType _ w => pow2 w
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
  | .IntegerType, _, h | .RealType, _, h | .StringType, _, h | .FPType _ _, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h
  | .FunctionType _ _, _, h | .ADTType _ _, _, h | .RefinementType _ _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [keyEq] at h
  | .BooleanType, u, h | .UnitType, u, h | .CharType, u, h | .RoundingModeType, u, h
  | .BVType _ _, u, h => by cases u <;> simp_all [keyEq]

theorem keyEqs_eq : ∀ {ts us : List Ty}, keyEqs ts us = true → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
    simp only [keyEqs, Bool.and_eq_true] at h; rw [keyEq_eq h.1, keyEqs_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [keyEqs] at h
end

mutual
theorem keyEq_refl : ∀ {t : Ty}, finKey t = true → keyEq t t = true
  | .TupleType ts, h => by simp only [finKey] at h; simp only [keyEq]; exact keyEqs_refl h
  | .BVType _ _, _ => by simp [keyEq]
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ => rfl
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .TypeParameter _, h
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
  | .BVType _ _, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ => by
    simp only [erase]
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .TypeParameter _, h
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

mutual
theorem keyCard_pos : ∀ {t : Ty}, finKey t = true → 0 < keyCard t
  | .TupleType ts, h => by
    simp only [finKey] at h; simp only [keyCard]; exact keyCards_pos h
  | .BVType _ _, _ => by simp only [keyCard]; exact pow2_pos _
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ => by
    simp only [keyCard]; omega
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .TypeParameter _, h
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
  | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RoundingModeType, _, _ => by
    rw [count_upto]; simp only [keyCard]
  | .IntegerType, h, _ | .RealType, h, _ | .StringType, h, _ | .FPType _ _, h, _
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
  | _ => false

theorem baseCode_lt {t : Ty} {v : Value} (h : prim_has_type v t = true) (ht : primKey t = true) :
    0 ≤ baseCode v ∧ baseCode v < keyCard t := by
  cases t <;> simp only [primKey, Bool.false_eq_true] at ht <;>
    cases v <;> simp [prim_has_type] at h <;> simp only [baseCode, keyCard]
  all_goals first
    | omega
    | (rename_i b; cases b <;> simp)
    | (rename_i m; cases m <;> simp)

theorem baseCode_inj {t : Ty} {v w : Value} (hv : prim_has_type v t = true)
    (hw : prim_has_type w t = true) (ht : primKey t = true) (h : baseCode v = baseCode w) :
    v = w := by
  cases t <;> simp only [primKey, Bool.false_eq_true] at ht <;>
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
  | .IntegerType, _, _, ht | .RealType, _, _, ht | .StringType, _, _, ht | .FPType _ _, _, _, ht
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
  | .IntegerType, _, _, _, _, ht, _ | .RealType, _, _, _, _, ht, _ | .StringType, _, _, _, _, ht, _
  | .FPType _ _, _, _, _, _, ht, _ | .TypeParameter _, _, _, _, _, ht, _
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

end Inox.KeyCount
