/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeyCount
public import Inox.CountBridge
import all Inox.Semantics

@[expose] public section

/-!
# `keys_cover` counts the types that are counted without the program

The types of `KeyCount.finKey` hold no datatypes, so they have a depth in every program
(`keyDepth_finKey`), and `bounded_count` gives their number of values (`bounded_count_finKey`).
-/

namespace Inox.KeyCount
open Inox.Semantics

mutual
theorem keyDepth_finKey {ss : List ADTSort} {cs : List Constructor} {D : Id → Option Nat} :
    ∀ {t : Ty}, finKey t = true → keyDepth ss cs D t = some 0
  | .TupleType ts, h => by simp only [finKey] at h; simp only [keyDepth]; exact keysDepth_finKeys h
  | .BVType _ _, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ => by
    simp only [keyDepth]
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [finKey] at h
theorem keysDepth_finKeys {ss : List ADTSort} {cs : List Constructor} {D : Id → Option Nat} :
    ∀ {ts : List Ty}, finKeys ts = true → keysDepth ss cs D ts = some 0
  | [], _ => rfl
  | t :: ts, h => by
    simp only [finKeys, Bool.and_eq_true] at h
    simp only [keysDepth, keyDepth_finKey h.1, keysDepth_finKeys h.2, omax, Nat.max_self]
end

/-- `keys_cover` counts a type of `finKey` as its number of values. -/
theorem bounded_count_finKey {ss : List ADTSort} {cs : List Constructor} {c : Int} {t : Ty}
    (h : finKey t = true) (hc : 0 < c) :
    bounded_count ss cs c t = some (Semantics.min (keyCard t) c) :=
  bounded_count_all (by rw [keyDepth_finKey h]; simp) fun _ => count_upto_finKey h hc

/-- The values of a primitive type are of the type by `keyHas`. -/
theorem keyHas_of_prim {t : Ty} {v : Value} (h : prim_has_type v t = true) : keyHas v t = true := by
  cases t with
  | TupleType => simp [prim_has_type] at h
  | _ => simp only [keyHas]; exact h

end Inox.KeyCount
