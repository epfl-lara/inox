/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeysInf
public import Inox.CountBridge
import all Inox.Semantics

@[expose] public section

/-!
# Types that every program counts as infinite

`countless` says it of a type without its program, from its integers, reals, strings and type parameters:
the program counts the keys of maps of such a type as infinite (`keysInf_countless`).
-/

namespace Inox.Semantics


mutual
/-- Types that the program counts as infinite whatever its sorts and constructors: integers,
reals, strings and type parameters, and the tuples, sets and maps of a part of such a type
(`count_upto_countless`). -/
def countless : Ty → Bool
  | .IntegerType | .RealType | .StringType | .TypeParameter _ => true
  | .TupleType Ts => countlessAny Ts
  | .SetType T => countless T
  | .MapType K W => countless K || countless W
  | .RefinementType _ T _ => countless T
  | _ => false

/-- Some type of the list is `countless`. -/
def countlessAny : List Ty → Bool
  | [] => false
  | T :: Ts => countless T || countlessAny Ts
end

mutual
theorem count_upto_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ T : Ty, countless T = true → count_upto ss cs k c (erase T) = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _ => by
    simp [erase, count_upto]
  | .TupleType Ts, h => by
    simp only [countless] at h
    simp only [erase]; rw [count_upto]
    exact count_product_countless ss cs k c Ts h
  | .SetType T, h => by
    simp only [countless] at h
    simp only [erase]; rw [count_upto]
    rw [count_upto_countless ss cs k c T h]
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [erase]; rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countless ss cs k c K h]
    · split
      · rw [count_upto_countless ss cs k c W h]
      · rfl
  | .RefinementType _ T _, h => by
    simp only [countless] at h
    simp only [erase]
    exact count_upto_countless ss cs k c T h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem count_product_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ Ts : List Ty, countlessAny Ts = true → count_product ss cs k c (erase_all Ts) = none
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [erase_all]; rw [count_product]
    rcases h with h | h
    · rw [count_upto_countless ss cs k c T h]
    · split
      · rw [count_product_countless ss cs k c Ts h]
      · rfl
end

/-- The program counts a `countless` type of keys as infinite. -/
theorem keysInf_countless {P : Program} {T : Ty} (h : countless T = true) : keysInf P T = true := by
  cases P; simp [keysInf, bounded_count_none fun k => count_upto_countless _ _ k _ T h]

mutual
/-- `count_upto_countless` of a type that is not erased. -/
theorem count_upto_countless_of (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ T : Ty, countless T = true → count_upto ss cs k c T = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _
  | .RefinementType _ _ _, _ => by simp [count_upto]
  | .TupleType Ts, h => by
    simp only [countless] at h
    rw [count_upto]
    exact count_product_countless_of ss cs k c Ts h
  | .SetType T, h => by
    simp only [countless] at h
    rw [count_upto]
    rw [count_upto_countless_of ss cs k c T h]
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countless_of ss cs k c K h]
    · split
      · rw [count_upto_countless_of ss cs k c W h]
      · rfl
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem count_product_countless_of (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ Ts : List Ty, countlessAny Ts = true → count_product ss cs k c Ts = none
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    rw [count_product]
    rcases h with h | h
    · rw [count_upto_countless_of ss cs k c T h]
    · split
      · rw [count_product_countless_of ss cs k c Ts h]
      · rfl
end

/-- The program counts a type of keys as infinite where its erasure is `countless`. -/
theorem keysInf_of_erase {P : Program} {t T : Ty} (h : erase t = T) (hc : countless T = true) :
    keysInf P t = true := by
  cases P; simp [keysInf, h, bounded_count_none fun k => count_upto_countless_of _ _ k _ T hc]

/-- The constructors of a datatype are not counted where one of them has a field of a `countless`
type. -/
theorem count_ctors_countless_of (ss : List ADTSort) (cs : List Constructor) {k : Int} (c : Int)
    (s : Id) (targs : List Param) {c0 : Id} {fs : List Param} (hk : 0 < k)
    (hf : countlessAny (erase_all (subst_types targs (param_types fs))) = true) :
    ∀ xs : List Constructor, .Constructor c0 s fs ∈ xs → count_ctors ss cs k c s targs xs = none
  | [], h => by cases h
  | .Constructor c1 s1 fs1 :: xs, h => by
    rw [count_ctors]
    simp only [show ¬k ≤ 0 by omega, ↓reduceDIte]
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl, rfl⟩ : c0 = c1 ∧ s = s1 ∧ fs = fs1 := by simp_all
      split
      · simp only [↓reduceDIte, count_product_countless_of _ _ _ _ _ hf]
      · rfl
    · rw [count_ctors_countless_of ss cs c s targs hk hf xs h]

/-- The program counts no number of values of the type `T`, at any depth and whatever the bound. -/
def NoCount (P : Program) (T : Ty) : Prop :=
  match P with
  | .Program _ cs ss _ _ _ => ∀ k c, count_upto ss cs k c T = none

/-- A type of keys whose erasure has no count is counted as infinite. -/
theorem NoCount.keysInf {P : Program} {t : Ty} (h : NoCount P (erase t)) : keysInf P t = true := by
  cases P; simp [Semantics.keysInf, bounded_count_none fun k => h k 1]

/-- A datatype with a constructor of a field of a `countless` type at all type arguments, such as
one that wraps the integers, has no count. -/
theorem noCount_ctor {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {c s : Id}
    {fs : List Param} {tps : List Ty} (hc : .Constructor c s fs ∈ cs)
    (hf : ∀ targs, countlessAny (erase_all (subst_types targs (param_types fs))) = true) :
    NoCount (.Program fns cs ss is fe ft) (.ADTType s tps) := by
  intro k b
  rw [count_upto]
  split
  · by_cases hk : 0 < k
    · exact count_ctors_countless_of ss cs b s _ hk (hf _) cs hc
    · rw [count_ctors.eq_def]; simp [show k ≤ 0 by omega]
  · rfl

/-- A datatype with a constructor that wraps the integers has no count. -/
theorem noCount_wrap {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} {c s f : Id}
    {tps : List Ty} (hc : .Constructor c s [.Param f .IntegerType] ∈ cs) :
    NoCount (.Program fns cs ss is fe ft) (.ADTType s tps) :=
  noCount_ctor hc fun _ => by simp [param_types, subst_types, subst_type, erase_all, erase,
    countlessAny, countless]

/-! ## Types that a program counts as infinite where it does the datatypes `W` -/

mutual
/-- `countless` of the types of a program that counts the datatypes `W` without type arguments as
infinite. -/
def countlessW (W : Id → Bool) : Ty → Bool
  | .IntegerType | .RealType | .StringType | .TypeParameter _ => true
  | .TupleType Ts => countlessAnyW W Ts
  | .SetType T => countlessW W T
  | .MapType K V => countlessW W K || countlessW W V
  | .RefinementType _ T _ => countlessW W T
  | .ADTType s [] => W s
  | _ => false

/-- Some type of the list is `countlessW`. -/
def countlessAnyW (W : Id → Bool) : List Ty → Bool
  | [] => false
  | T :: Ts => countlessW W T || countlessAnyW W Ts
end

mutual
/-- `countless` types are `countlessW` whatever the datatypes. -/
theorem countlessW_of (W : Id → Bool) : ∀ T : Ty, countless T = true → countlessW W T = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _ => rfl
  | .TupleType Ts, h => by
    simp only [countless] at h; simp only [countlessW]; exact countlessAnyW_of W Ts h
  | .SetType T, h | .RefinementType _ T _, h => by
    simp only [countless] at h; simp only [countlessW]; exact countlessW_of W T h
  | .MapType K V, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [countlessW, Bool.or_eq_true]
    exact h.imp (countlessW_of W K) (countlessW_of W V)
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem countlessAnyW_of (W : Id → Bool) : ∀ Ts : List Ty, countlessAny Ts = true →
    countlessAnyW W Ts = true
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [countlessAnyW, Bool.or_eq_true]
    exact h.imp (countlessW_of W T) (countlessAnyW_of W Ts)
end

mutual
theorem count_upto_countlessW {W : Id → Bool} {ss : List ADTSort} {cs : List Constructor}
    (hW : ∀ s, W s = true → ∀ k c, count_upto ss cs k c (.ADTType s []) = none) (k c : Int) :
    ∀ T : Ty, countlessW W T = true → count_upto ss cs k c T = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _
  | .RefinementType _ _ _, _ => by simp [count_upto]
  | .TupleType Ts, h => by
    simp only [countlessW] at h
    rw [count_upto]
    exact count_product_countlessW hW k c Ts h
  | .SetType T, h => by
    simp only [countlessW] at h
    rw [count_upto]
    rw [count_upto_countlessW hW k c T h]
  | .MapType K V, h => by
    simp only [countlessW, Bool.or_eq_true] at h
    rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countlessW hW k c K h]
    · split
      · rw [count_upto_countlessW hW k c V h]
      · rfl
  | .ADTType s [], h => hW s (by simpa only [countlessW] using h) k c
  | .ADTType _ (_ :: _), h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countlessW] at h

theorem count_product_countlessW {W : Id → Bool} {ss : List ADTSort} {cs : List Constructor}
    (hW : ∀ s, W s = true → ∀ k c, count_upto ss cs k c (.ADTType s []) = none) (k c : Int) :
    ∀ Ts : List Ty, countlessAnyW W Ts = true → count_product ss cs k c Ts = none
  | [], h => by simp [countlessAnyW] at h
  | T :: Ts, h => by
    simp only [countlessAnyW, Bool.or_eq_true] at h
    rw [count_product]
    rcases h with h | h
    · rw [count_upto_countlessW hW k c T h]
    · split
      · rw [count_product_countlessW hW k c Ts h]
      · rfl
end

/-- The types of `countlessW` have no count where the datatypes of `W` have none. -/
theorem noCount_countlessW {P : Program} {W : Id → Bool} (hW : ∀ s, W s = true → NoCount P (.ADTType s []))
    {T : Ty} (h : countlessW W T = true) : NoCount P T := by
  cases P; exact fun k c => count_upto_countlessW hW k c T h

end Inox.Semantics
