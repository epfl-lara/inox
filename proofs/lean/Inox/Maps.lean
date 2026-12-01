/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sets

/-!
# The maps of Logos, from lists of entries

A map of the semantics is the list of its entries, the first entry of a key giving its value,
and a default value for the other keys. A map of Logos is a list of entries sorted by an order on
the keys, none of which has the default value, and the default. This module builds the map of
Logos of a list of entries and a default, by updating the map of the default with the entries
from the last one, so that the first entry of a key gives its value, and proves that it is
canonical when the default is canonical for the sort of the keys (`mapOf_canonical`), that its
values are those of the list (`mapOf_lookup`), that it depends only on them (`mapOf_ext`), and
that every canonical map of Logos is the map of its own entries (`map_inv`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm

/-- The map of the entries `es`, of keys of the sort `A`, with the default `d`: the first entry
of a key gives its value. -/
noncomputable def mapOf (A : SmtType) (d : SmtValue) : List (SmtValue × SmtValue) → SmtMap
  | [] => .default A d
  | e :: es => __smtx_map_update_aux d (mapOf A d es) e.1 e.2

/-- The value of the key `x` in the entries `es`, with the default `d`: that of its first entry,
if it has one. -/
noncomputable def lookupE (d : SmtValue) (x : SmtValue) : List (SmtValue × SmtValue) → SmtValue
  | [] => d
  | e :: es => if e.1 = x then e.2 else lookupE d x es

theorem mapOf_default (A : SmtType) (d : SmtValue) : ∀ es : List (SmtValue × SmtValue),
    __smtx_map_get_default (mapOf A d es) = d
  | [] => rfl
  | e :: es => by
    rw [mapOf, map_update_aux_get_default]; exact mapOf_default A d es

theorem mapOf_leaf (A : SmtType) (d : SmtValue) : ∀ es : List (SmtValue × SmtValue),
    smt_map_default_leaf (mapOf A d es) = .default A d
  | [] => rfl
  | e :: es => by
    rw [mapOf, map_update_aux_default_leaf]; exact mapOf_leaf A d es

/-- The entries `es` are of canonical keys and values. -/
def EntriesCanonical (uc : SmtUSortDom) (es : List (SmtValue × SmtValue)) : Prop :=
  ∀ e ∈ es, __smtx_value_canonical uc e.1 = true ∧ __smtx_value_canonical uc e.2 = true

theorem mapOf_canonical (uc : SmtUSortDom) (A : SmtType) (d : SmtValue)
    (hd : __smtx_map_canonical uc (.default A d) = true) : ∀ es : List (SmtValue × SmtValue),
    EntriesCanonical uc es → __smtx_map_canonical uc (mapOf A d es) = true
  | [], _ => hd
  | e :: es, h => by
    have ih := mapOf_canonical uc A d hd es fun x hx => h x (.tail _ hx)
    have := map_update_aux_canonical (uc := uc) (m := mapOf A d es) (i := e.1) (e := e.2) ih
      (h e (.head _)).1 (h e (.head _)).2
    rwa [mapOf_default] at this

/-- The value of a key in the map of a list is that of its first entry, or the default. -/
theorem mapOf_lookup (uc : SmtUSortDom) (A : SmtType) (d : SmtValue)
    (hd : __smtx_map_canonical uc (.default A d) = true) :
    ∀ (es : List (SmtValue × SmtValue)) (x : SmtValue), EntriesCanonical uc es →
    __smtx_map_lookup (mapOf A d es) x = lookupE d x es
  | [], x, _ => by simp [mapOf, __smtx_map_lookup, lookupE]
  | e :: es, x, h => by
    have hc := mapOf_canonical uc A d hd es fun y hy => h y (.tail _ hy)
    have ih := mapOf_lookup uc A d hd es x fun y hy => h y (.tail _ hy)
    by_cases hex : e.1 = x
    · have := map_lookup_update_aux_same (uc := uc) (m := mapOf A d es) (i := e.1) (e := e.2) hc
      rw [mapOf_default] at this
      rw [← hex]
      simp [mapOf, this, lookupE]
    · have := map_lookup_update_aux_other (uc := uc) (m := mapOf A d es) (i := e.1) (j := x)
        (e := e.2) hc (by simp [native_veq, hex])
      rw [mapOf_default] at this
      rw [mapOf, this, ih]
      simp [lookupE, hex]

/-- Two lists of entries that give each key the same value have the same map. -/
theorem mapOf_ext (uc : SmtUSortDom) (A : SmtType) (d : SmtValue)
    (hd : __smtx_map_canonical uc (.default A d) = true) {es es' : List (SmtValue × SmtValue)}
    (h : EntriesCanonical uc es) (h' : EntriesCanonical uc es')
    (hm : ∀ x, lookupE d x es = lookupE d x es') : mapOf A d es = mapOf A d es' :=
  map_ext_of_lookup_eq (mapOf_canonical uc A d hd es h) (mapOf_canonical uc A d hd es' h')
    (by rw [mapOf_leaf, mapOf_leaf]) fun x => by
      rw [mapOf_lookup uc A d hd es x h, mapOf_lookup uc A d hd es' x h', hm x]

/-- Two lists of entries have the same map only when they give each key the same value. -/
theorem mapOf_inj (uc : SmtUSortDom) (A : SmtType) (d : SmtValue)
    (hd : __smtx_map_canonical uc (.default A d) = true) {es es' : List (SmtValue × SmtValue)}
    (h : EntriesCanonical uc es) (h' : EntriesCanonical uc es')
    (heq : mapOf A d es = mapOf A d es') (x : SmtValue) : lookupE d x es = lookupE d x es' := by
  rw [← mapOf_lookup uc A d hd es x h, ← mapOf_lookup uc A d hd es' x h', heq]

theorem mapOf_typeof (A B : SmtType) (d : SmtValue) (hd : __smtx_typeof_value d = B) :
    ∀ es : List (SmtValue × SmtValue),
    (∀ e ∈ es, __smtx_typeof_value e.1 = A ∧ __smtx_typeof_value e.2 = B) →
    __smtx_typeof_map_value (mapOf A d es) = .Map A B
  | [], _ => by simp [mapOf, __smtx_typeof_map_value, hd]
  | e :: es, h =>
    map_update_aux_typed (mapOf_typeof A B d hd es fun x hx => h x (.tail _ hx)) hd
      (h e (.head _)).1 (h e (.head _)).2

/-- The value of the map of a list is canonical. -/
theorem mapOf_value_canonical (uc : SmtUSortDom) (A : SmtType) (d : SmtValue)
    (hd : __smtx_map_canonical uc (.default A d) = true) (es : List (SmtValue × SmtValue))
    (h : EntriesCanonical uc es) :
    __smtx_value_canonical uc (.Map (mapOf A d es)) = true := by
  simp only [__smtx_value_canonical]; exact mapOf_canonical uc A d hd es h

/-! ## The operators of the maps of Logos, on the maps of lists -/

/-- Selecting a key of the map of a list is looking it up in the list. -/
theorem select_eq (uc : SmtUSortDom) (A : SmtType) (d : SmtValue)
    (hd : __smtx_map_canonical uc (.default A d) = true) (es : List (SmtValue × SmtValue))
    (h : EntriesCanonical uc es) (x : SmtValue) :
    __smtx_model_eval_select (.Map (mapOf A d es)) x = lookupE d x es := by
  simp only [__smtx_model_eval_select, __smtx_map_select]
  exact mapOf_lookup uc A d hd es x h

/-- Storing a value at a key of the map of a list is the map of the list with that entry first. -/
theorem store_eq (A : SmtType) (d : SmtValue) (es : List (SmtValue × SmtValue))
    (k v : SmtValue) :
    __smtx_model_eval_store (.Map (mapOf A d es)) k v = .Map (mapOf A d ((k, v) :: es)) := by
  simp only [__smtx_model_eval_store, __smtx_map_store, mapOf_default, mapOf]

/-! ## The entries of a map -/

/-- The entries of a map. -/
def entries : SmtMap → List (SmtValue × SmtValue)
  | .default _ _ => []
  | .cons k v m => (k, v) :: entries m

/-- What a canonical map of keys of the sort `A` and values of the sort `B` says of its
entries. -/
theorem map_entries_inv (uc : SmtUSortDom) (A B : SmtType) : ∀ m : SmtMap,
    __smtx_typeof_map_value m = .Map A B → __smtx_map_canonical uc m = true →
    smt_map_default_leaf m = .default A (__smtx_map_get_default m) ∧
    __smtx_typeof_value (__smtx_map_get_default m) = B ∧
    (∀ x, __smtx_map_lookup m x = lookupE (__smtx_map_get_default m) x (entries m)) ∧
    ∀ e ∈ entries m, __smtx_typeof_value e.1 = A ∧ __smtx_typeof_value e.2 = B ∧
      __smtx_value_canonical uc e.1 = true ∧ __smtx_value_canonical uc e.2 = true ∧
      sizeOf e.1 < sizeOf m ∧ sizeOf e.2 < sizeOf m
  | .default T e, ht, _ => by
    simp only [__smtx_typeof_map_value, SmtType.Map.injEq] at ht
    refine ⟨by simp [smt_map_default_leaf, __smtx_map_get_default, ht.1],
      by simpa [__smtx_map_get_default] using ht.2,
      fun x => by simp [__smtx_map_lookup, entries, lookupE, __smtx_map_get_default],
      fun k hk => by simp [entries] at hk⟩
  | .cons k e m, ht, hc => by
    simp only [__smtx_typeof_map_value] at ht
    by_cases hT : native_Teq (.Map (__smtx_typeof_value k) (__smtx_typeof_value e))
        (__smtx_typeof_map_value m) = true
    · simp only [hT, native_ite, ↓reduceIte] at ht
      have hT' : SmtType.Map (__smtx_typeof_value k) (__smtx_typeof_value e) =
          __smtx_typeof_map_value m := by simpa [native_Teq] using hT
      rw [ht, SmtType.Map.injEq] at hT'
      simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨hkc, hec⟩, hmc⟩, _⟩, _⟩ := hc
      obtain ⟨hl, hdt, hlook, hks⟩ := map_entries_inv uc A B m ht hmc
      refine ⟨by simpa [smt_map_default_leaf, __smtx_map_get_default] using hl,
        by simpa [__smtx_map_get_default] using hdt, fun x => ?_, fun j hj => ?_⟩
      · simp only [__smtx_map_lookup, native_ite, entries, lookupE, __smtx_map_get_default]
        by_cases hkx : k = x
        · simp [native_veq, hkx]
        · simp [native_veq, hkx, hlook x]
      · simp only [entries, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact ⟨hT'.1, hT'.2, hkc, hec, by simp only [SmtMap.cons.sizeOf_spec]; omega,
            by simp only [SmtMap.cons.sizeOf_spec]; omega⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hks j hj
          exact ⟨h1, h2, h3, h4, by simp only [SmtMap.cons.sizeOf_spec]; omega,
            by simp only [SmtMap.cons.sizeOf_spec]; omega⟩
    · simp [hT, native_ite] at ht

theorem sizeOf_get_default : ∀ m : SmtMap, sizeOf (__smtx_map_get_default m) < sizeOf m
  | .default T e => by simp only [__smtx_map_get_default, SmtMap.default.sizeOf_spec]; omega
  | .cons k v m => by
    have := sizeOf_get_default m
    simp only [__smtx_map_get_default, SmtMap.cons.sizeOf_spec]; omega

/-- The default of a canonical map is canonical. -/
theorem map_default_leaf_canonical {uc : SmtUSortDom} : ∀ {m : SmtMap},
    __smtx_map_canonical uc m = true → __smtx_map_canonical uc (smt_map_default_leaf m) = true
  | .default _ _, h => h
  | .cons _ _ m, h => by
    simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at h
    simpa only [smt_map_default_leaf] using map_default_leaf_canonical h.1.1.2

/-- A canonical map of keys of the sort `A` and values of the sort `B` is the map of the list of
its entries, with its default. -/
theorem map_inv (uc : SmtUSortDom) {A B : SmtType} {m : SmtMap}
    (ht : __smtx_typeof_value (.Map m) = .Map A B)
    (hc : __smtx_value_canonical uc (.Map m) = true) :
    m = mapOf A (__smtx_map_get_default m) (entries m) ∧
    __smtx_map_canonical uc (.default A (__smtx_map_get_default m)) = true ∧
    __smtx_typeof_value (__smtx_map_get_default m) = B ∧
    ∀ e ∈ entries m, __smtx_typeof_value e.1 = A ∧ __smtx_typeof_value e.2 = B ∧
      __smtx_value_canonical uc e.1 = true ∧ __smtx_value_canonical uc e.2 = true ∧
      sizeOf e.1 < sizeOf m ∧ sizeOf e.2 < sizeOf m := by
  simp only [__smtx_typeof_value] at ht
  simp only [__smtx_value_canonical] at hc
  obtain ⟨hl, hdt, hlook, hks⟩ := map_entries_inv uc A B m ht hc
  have hdc : __smtx_map_canonical uc (.default A (__smtx_map_get_default m)) = true := by
    rw [← hl]; exact map_default_leaf_canonical hc
  have hkc : EntriesCanonical uc (entries m) := fun e he => ⟨(hks e he).2.2.1, (hks e he).2.2.2.1⟩
  refine ⟨?_, hdc, hdt, hks⟩
  apply map_ext_of_lookup_eq hc (mapOf_canonical uc A _ hdc _ hkc)
  · rw [hl, mapOf_leaf]
  · intro x; rw [hlook x, mapOf_lookup uc A _ hdc _ x hkc]

end Inox.Bridge
