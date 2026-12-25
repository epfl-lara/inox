/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# Key types that the semantics counts as infinite

Two maps whose keys are all the values of a finite key type are equal when they agree at every
key, whatever their defaults (`keys_cover`). Where the program counts the key type as infinite
(`keysInf`), the defaults are compared as before (`keys_cover_keysInf`).
-/

namespace Inox.Semantics

/-- The program counts the type `t` of keys as infinite, so that the keys of no two maps cover
it. -/
def keysInf (P : Program) (t : Ty) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ => (bounded_count ss cs 1 (erase t)).isNone

theorem keysInf_erase {P : Program} {t t' : Ty} (h : erase t = erase t') :
    keysInf P t = keysInf P t' := by
  cases P; simp only [keysInf, h]

/-- The keys of maps never cover a type that the program counts as infinite. -/
theorem keys_cover_keysInf {O : Oracle} {P : Program} {n : Int} {t : Ty}
    (h : keysInf P t = true) (xs ys : List MapEntry) : keys_cover O P n t xs ys = .Ok false := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keysInf, Option.isNone_iff_eq_none] at h
  simp only [keys_cover, h]

/-- The key type `t` is counted as infinite by every program, whatever its sorts: erased, it is
the type of the integers, of the reals or of the strings. -/
def infKey (t : Ty) : Bool :=
  match erase t with
  | .IntegerType | .RealType | .StringType => true
  | _ => false

theorem infKey_congr {t t' : Ty} (h : erase t = erase t') : infKey t = infKey t' := by
  simp only [infKey, h]

/-- A key type of `infKey` is counted as infinite. -/
theorem keysInf_of_infKey {P : Program} {t : Ty} (h : infKey t = true) : keysInf P t = true := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [infKey] at h
  simp only [keysInf]
  revert h
  generalize erase t = u
  intro h
  cases u <;> simp only [reduceCtorEq] at h <;> simp [bounded_count, key_depth, count_upto]

theorem mem_append_entries {e : MapEntry} : ∀ {xs ys : List MapEntry},
    e ∈ append_entries xs ys ↔ e ∈ xs ∨ e ∈ ys
  | [], ys => by simp [append_entries]
  | x :: xs, ys => by
    simp only [append_entries, List.mem_cons, mem_append_entries (xs := xs) (ys := ys)]
    exact or_assoc.symm

/-- A key of the entries of two maps is smaller than a bound of the sizes of the maps. -/
theorem append_key_lt {xs ys : List MapEntry} {N : Nat} (hx : sizeOf xs < N) (hy : sizeOf ys < N)
    {k w : Value} (hm : MapEntry.MapEntry k w ∈ append_entries xs ys) : sizeOf k < N := by
  rcases mem_append_entries.mp hm with h | h <;>
  · have := List.sizeOf_lt_of_mem h
    simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

/-- A key of the entries of two maps is smaller than one of the maps. -/
theorem append_key_lt' {xs ys : List MapEntry} {k w : Value}
    (hm : MapEntry.MapEntry k w ∈ append_entries xs ys) : sizeOf k < sizeOf xs ∨ sizeOf k < sizeOf ys := by
  rcases mem_append_entries.mp hm with h | h <;>
  · have := List.sizeOf_lt_of_mem h
    simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

/-- The keys `x` that the count of the keys of `es` past `acc` compares with the key `k`. -/
theorem cmp_keys_step {es : List MapEntry} {acc : List Value} {k w : Value} {x : Value}
    (hx : x ∈ k :: acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) :
    x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ MapEntry.MapEntry k w :: es := by
  rcases hx with hx | ⟨w', hw⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ⟨w, List.mem_cons_self⟩
    · exact .inl hx
  · exact .inr ⟨w', List.mem_cons_of_mem _ hw⟩

theorem cmp_keys_tail {es : List MapEntry} {acc : List Value} {k w : Value} {x : Value}
    (hx : x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) :
    x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ MapEntry.MapEntry k w :: es :=
  hx.imp_right fun ⟨w', hw⟩ => ⟨w', List.mem_cons_of_mem _ hw⟩

end Inox.Semantics
