/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Maps
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder

@[expose] public section


/-!
# Lookups in the maps of lists

The maps of Logos keep their entries in the order of their keys, so a key of the map of a list
finds the value of its first entry whatever the entries hold, also where no value of a sort of the
query is among them (`mapOf_lookup_any`).
-/

namespace Inox.Bridge

open Eo SmtEval Smtm

/-- The entries of the map are in the order of their keys. -/
def Sorted : SmtMap → Prop
  | .default _ _ => True
  | .cons k _ m => __smtx_map_entries_ordered_after k m = true ∧ Sorted m

theorem ordered_after_trans {m : SmtMap} {k i : SmtValue}
    (h : __smtx_map_entries_ordered_after k m = true) (hk : native_vcmp k i = true) :
    __smtx_map_entries_ordered_after i m = true := by
  cases m with
  | default => rfl
  | cons j e m => exact native_vcmp_trans h hk

theorem lookup_after : ∀ {m : SmtMap} {i : SmtValue}, Sorted m →
    __smtx_map_entries_ordered_after i m = true → __smtx_map_lookup m i = __smtx_map_get_default m
  | .default _ _, _, _, _ => rfl
  | .cons k v m, i, hs, h => by
    have h : native_vcmp k i = true := h
    simp only [__smtx_map_lookup, native_ite, native_vcmp_ne h, Bool.false_eq_true, ↓reduceIte,
      __smtx_map_get_default]
    exact lookup_after hs.2 (ordered_after_trans hs.1 h)

theorem update_no_default {d : SmtValue} {m : SmtMap} {i e : SmtValue}
    (hd : __smtx_map_get_default m = d) (hs : Sorted m)
    (h : __smtx_map_entries_ordered_after i m = true) :
    __smtx_map_lookup (__smtx_map_update_aux_no_default d m i e) i = e ∧
      Sorted (__smtx_map_update_aux_no_default d m i e) := by
  unfold __smtx_map_update_aux_no_default
  cases he : native_veq d e
  · simp only [native_ite, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [__smtx_map_lookup, native_ite, native_veq], h, hs⟩
  · simp only [native_ite, ↓reduceIte]
    exact ⟨by rw [lookup_after hs h, hd]; exact eq_of_native_veq_true he, hs⟩

theorem after_update {d k i e : SmtValue} (hk : native_vcmp i k = true) : ∀ {m : SmtMap},
    __smtx_map_entries_ordered_after k m = true → Sorted m →
      __smtx_map_entries_ordered_after k (__smtx_map_update_aux d m i e) = true
  | .default _ _, h, _ => by
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default]
    cases native_veq d e <;> simp [native_ite, __smtx_map_entries_ordered_after, hk]
  | .cons j v m, h, hs => by
    have h : native_vcmp j k = true := h
    simp only [__smtx_map_update_aux, __smtx_map_update_aux_no_default]
    cases native_veq j i <;> cases native_vcmp j i <;> cases native_veq d e <;>
      simp [native_ite, __smtx_map_entries_ordered_after, hk, h]
    all_goals exact ordered_after_trans hs.1 h

/-- An update of a map in the order of its keys gives the key its value, and keeps the order. -/
theorem update_same {d i e : SmtValue} : ∀ {m : SmtMap}, __smtx_map_get_default m = d → Sorted m →
    __smtx_map_lookup (__smtx_map_update_aux d m i e) i = e ∧ Sorted (__smtx_map_update_aux d m i e)
  | .default _ _, hd, hs => update_no_default hd hs rfl
  | .cons j v m, hd, hs => by
    simp only [__smtx_map_update_aux]
    cases hj : native_veq j i
    · cases hl : native_vcmp j i
      · simp only [native_ite, Bool.false_eq_true, ↓reduceIte, __smtx_map_lookup, hj]
        have ih := update_same (e := e) (i := i) (m := m) hd hs.2
        exact ⟨ih.1, after_update (native_vcmp_flip hj hl) hs.1 hs.2, ih.2⟩
      · simp only [native_ite, Bool.false_eq_true, ↓reduceIte]
        exact update_no_default hd hs hl
    · cases eq_of_native_veq_true hj
      simp only [native_ite, ↓reduceIte]
      exact update_no_default hd hs.2 hs.1

/-- An update gives another key the value that it had. -/
theorem update_other {d i j e : SmtValue} (h : native_veq i j = false) : ∀ m : SmtMap,
    __smtx_map_lookup (__smtx_map_update_aux d m i e) j = __smtx_map_lookup m j
  | .default _ _ => map_lookup_update_aux_no_default_other _ _ h
  | .cons k v m => by
    simp only [__smtx_map_update_aux]
    cases hk : native_veq k i
    · cases native_vcmp k i
      · simp only [native_ite, Bool.false_eq_true, ↓reduceIte, __smtx_map_lookup,
          update_other h m]
      · simp only [native_ite, Bool.false_eq_true, ↓reduceIte]
        exact map_lookup_update_aux_no_default_other _ _ h
    · cases eq_of_native_veq_true hk
      simp only [native_ite, ↓reduceIte, map_lookup_update_aux_no_default_other _ _ h,
        __smtx_map_lookup, h, Bool.false_eq_true]

theorem mapOf_sorted (A : SmtType) (d : SmtValue) : ∀ es, Sorted (mapOf A d es)
  | [] => trivial
  | _ :: es => (update_same (mapOf_default A d es) (mapOf_sorted A d es)).2

/-- The value of a key in the map of a list is that of its first entry, or the default. -/
theorem mapOf_lookup_any (A : SmtType) (d : SmtValue) (x : SmtValue) : ∀ es,
    __smtx_map_lookup (mapOf A d es) x = lookupE d x es
  | [] => rfl
  | e :: es => by
    simp only [mapOf, lookupE]
    by_cases h : e.1 = x
    · subst h
      simp only [↓reduceIte]
      exact (update_same (mapOf_default A d es) (mapOf_sorted A d es)).1
    · simp only [h, ↓reduceIte]
      rw [update_other (by simpa [native_veq] using h), mapOf_lookup_any A d x es]

end Inox.Bridge
