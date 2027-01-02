/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NormalForm
public import Inox.KeyCount
import all Inox.Semantics

@[expose] public section


/-!
# The normal form of a value for the equality of maps over finite keys

The semantics compares two maps whose keys are of a finite type key by key: where their keys
cover the type, their defaults are never looked up, and two maps that differ only in their defaults
are equal (`keys_cover`). The normal form `canonD` keeps the default of every map, so it tells these
maps apart. The normal form `canonK` is `canonD`, except that a map whose keys are Booleans or
bit-vectors (`finTag`) is its table: the value it gives each key of the type (`tagKeys`), without its
default. On values without such maps the two are the same (`canonK_eq_canonD`).
-/

namespace Inox

open Inox.Semantics
open Classical

/-- The types of keys that a map is compared on key by key: the Booleans, the bit-vectors, the
characters, the rounding modes and the floating-point numbers of a format with `1 ≤ e` and `2 ≤ s`. -/
def finTag : Ty → Bool
  | .BooleanType => true
  | .BVType _ _ => true
  | .CharType => true
  | .RoundingModeType => true
  | .FPType e s => decide (1 ≤ e) && decide (2 ≤ s)
  | _ => false

/-- The values of a type of `finTag`. -/
def tagKeys : Ty → List Value
  | .BooleanType => [.BoolV false, .BoolV true]
  | .BVType s w => (List.range (2 ^ w.toNat)).map fun i : Nat => Value.BVV s w (Int.ofNat i)
  | .CharType => (List.range 65536).map fun i : Nat => Value.CharV (Int.ofNat i)
  | .RoundingModeType => [.RNE, .RNA, .RTP, .RTN, .RTZ].map Value.RoundingModeV
  | .FPType e s => KeyCount.fpKeys e s
  | _ => []

mutual
/-- The normal form of a first-order value for the equality of the semantics, where maps over
Booleans and bit-vectors are compared key by key: such a map is the value it gives each key of its
type, the others are as in `canonD`. -/
noncomputable def canonK : Value → Value
  | .TupleV xs => .TupleV (canonKs xs)
  | .ADTV c _ xs => .ADTV c [] (canonKs xs)
  | .SetV _ xs => .SetV .UnitType (sortV (canonKs xs).dedup)
  | .MapV A _ es d =>
    if finTag (erase A) then
      .MapV .UnitType .UnitType
        ((tagKeys (erase A)).map fun k => .MapEntry k (lookupC (canonKE es) k (canonK d))) .UnitV
    else
      .MapV .UnitType .UnitType
        (sortE ((firstKeys (canonKE es)).filter fun e => entryVal e ≠ canonK d)) (canonK d)
  | v => v

noncomputable def canonKs : List Value → List Value
  | [] => []
  | x :: xs => canonK x :: canonKs xs

noncomputable def canonKE : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => .MapEntry (canonK k) (canonK v) :: canonKE es
end

theorem canonKs_eq_map : ∀ xs : List Value, canonKs xs = xs.map canonK
  | [] => rfl
  | x :: xs => by simp [canonKs, canonKs_eq_map xs]

theorem canonKE_keys : ∀ es : List MapEntry,
    (canonKE es).map entryKey = (es.map entryKey).map canonK
  | [] => rfl
  | .MapEntry k v :: es => by simp [canonKE, entryKey, canonKE_keys es]

theorem canonK_set_eq {t t' : Ty} {xs ys : List Value} :
    canonK (.SetV t xs) = canonK (.SetV t' ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, canonK y = canonK x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, canonK x = canonK y) := by
  simp only [canonK, Value.SetV.injEq, true_and, sortV_dedup_eq_iff, canonKs_eq_map, List.mem_map]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, he⟩ := (h (canonK x)).mp ⟨x, hx, rfl⟩; exact ⟨y, hy, he⟩
    · obtain ⟨x, hx, he⟩ := (h (canonK y)).mpr ⟨y, hy, rfl⟩; exact ⟨x, hx, he⟩
  · rintro ⟨h1, h2⟩ v
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨y, hy, he⟩ := h1 x hx; exact ⟨y, hy, he⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨x, hx, he⟩ := h2 y hy; exact ⟨x, hx, he⟩

/-- Tables over one list of keys are the same exactly when they give each key the same value. -/
theorem map_entries_eq {f g : Value → Value} : ∀ {L : List Value},
    L.map (fun κ => MapEntry.MapEntry κ (f κ)) = L.map (fun κ => .MapEntry κ (g κ)) ↔
      ∀ κ ∈ L, f κ = g κ
  | [] => by simp
  | a :: L => by
    simp only [List.map_cons, List.cons.injEq, MapEntry.MapEntry.injEq, true_and, List.mem_cons,
      forall_eq_or_imp, map_entries_eq]

/-- Maps over keys that are not compared key by key have the same normal form exactly when they
have the same default and look up the same values at the keys of their entries. -/
theorem canonK_map_inf {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = false) (hk' : finTag (erase k') = false) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔ canonK d = canonK e ∧
      ∀ κ, lookupC (canonKE xs) κ (canonK d) = lookupC (canonKE ys) κ (canonK e) := by
  have hn : ∀ es δ, ((firstKeys (canonKE es)).filter fun e => entryVal e ≠ δ) =
      mapNF (canonKE es) δ := fun _ _ => rfl
  simp only [canonK, hk, hk', Bool.false_eq_true, ite_false, Value.MapV.injEq, true_and, hn]
  constructor
  · rintro ⟨hs, hd⟩
    rw [← hd] at hs ⊢
    exact ⟨rfl, sortE_mapNF_eq.mp hs⟩
  · rintro ⟨hd, h⟩
    rw [← hd] at h ⊢
    exact ⟨sortE_mapNF_eq.mpr h, rfl⟩

/-- Maps over Booleans or bit-vectors of one type have the same normal form exactly when they look
up the same values at every key of the type. -/
theorem canonK_map_fin {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = true) (he : erase k' = erase k) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔
      ∀ κ ∈ tagKeys (erase k),
        lookupC (canonKE xs) κ (canonK d) = lookupC (canonKE ys) κ (canonK e) := by
  simp only [canonK, hk, he, ite_true, Value.MapV.injEq, true_and, and_true]
  exact map_entries_eq

mutual
/-- The value has no map over Booleans or bit-vectors. -/
def noFin : Value → Bool
  | .TupleV xs => noFins xs
  | .ADTV _ _ xs => noFins xs
  | .SetV _ xs => noFins xs
  | .MapV A _ es d => !finTag (erase A) && noFinE es && noFin d
  | _ => true

def noFins : List Value → Bool
  | [] => true
  | x :: xs => noFin x && noFins xs

def noFinE : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: es => noFin k && noFin v && noFinE es
end

mutual
/-- On values without maps over Booleans or bit-vectors, the two normal forms are the same. -/
theorem canonK_eq_canonD : ∀ {v : Value}, noFin v = true → canonK v = canonD v
  | .TupleV xs, h => by
    simp only [noFin] at h; simp only [canonK, canonD, canonKs_eq_canonDs h]
  | .ADTV c _ xs, h => by
    simp only [noFin] at h; simp only [canonK, canonD, canonKs_eq_canonDs h]
  | .SetV _ xs, h => by
    simp only [noFin] at h; simp only [canonK, canonD, canonKs_eq_canonDs h]
  | .MapV A _ es d, h => by
    simp only [noFin, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [canonK, canonD, h.1.1, Bool.false_eq_true, ite_false,
      canonKE_eq_canonDE h.1.2, canonK_eq_canonD h.2]
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .ClosureV _ _ _, _
  | .BagV _ _, _ | .PropV _ _, _ => by simp only [canonK, canonD]

theorem canonKs_eq_canonDs : ∀ {xs : List Value}, noFins xs = true → canonKs xs = canonDs xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noFins, Bool.and_eq_true] at h
    simp only [canonKs, canonDs, canonK_eq_canonD h.1, canonKs_eq_canonDs h.2]

theorem canonKE_eq_canonDE : ∀ {es : List MapEntry}, noFinE es = true → canonKE es = canonDE es
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    simp only [noFinE, Bool.and_eq_true] at h
    simp only [canonKE, canonDE, canonK_eq_canonD h.1.1, canonK_eq_canonD h.1.2,
      canonKE_eq_canonDE h.2]
end

end Inox
