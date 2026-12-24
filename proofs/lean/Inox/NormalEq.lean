/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NormalForm
import all Inox.Semantics

@[expose] public section

/-!
# The equality of the semantics by normal forms

Where the equality of the semantics compares the components of sets, maps and lists by their normal
forms (`canonD`), so do membership, inclusion and lookups, and so does it compare the sets, the maps
and the lists.
-/

namespace Inox

open Inox.Semantics
open Classical

section Ops
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where the equality compares an element and a value by their normal forms, so does
membership. -/
theorem set_contains_c {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P n x v = .Ok (decide (canonD x = canonD v))) →
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]; dsimp only
    rw [h x List.mem_cons_self]
    by_cases hx : canonD x = canonD v
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_c fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem subset_c {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x))) →
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]; dsimp only
    rw [set_contains_c hO (h x List.mem_cons_self)]
    by_cases hx : ∃ y ∈ ys, canonD y = canonD x
    · simp only [hx, decide_true, dite_true]
      rw [subset_c fun z hz => h z (List.mem_cons_of_mem _ hz)]
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      simp [hx]

end Ops

section MapOps
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where the equality compares the keys of the entries and the key looked up by their normal
forms, a lookup finds the value that `lookupC` finds in the normal forms. -/
theorem map_get_c {k d : Value} : ∀ {es : List MapEntry},
    (∀ x ∈ es, O.value_eq P n (entryKey x) k = .Ok (decide (canonD (entryKey x) = canonD k))) →
    ∃ r, O.map_get P n es k d = .Ok r ∧ canonD r = lookupC (canonDE es) (canonD k) (canonD d) ∧
      (r = d ∨ ∃ x ∈ es, r = entryVal x)
  | [], _ => ⟨d, by rw [hO.map_get], by simp [canonDE, lookupC], .inl rfl⟩
  | .MapEntry x v :: es, h => by
    have hx := h _ List.mem_cons_self
    simp only [entryKey] at hx
    by_cases hk : canonD x = canonD k
    · refine ⟨v, ?_, ?_, .inr ⟨_, List.mem_cons_self, rfl⟩⟩
      · rw [hO.map_get]; dsimp only; rw [hx]; simp [hk]
      · simp [canonDE, lookupC, hk]
    · obtain ⟨r, hr, hc, hm⟩ := map_get_c (k := k) (d := d) (es := es)
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [hO.map_get]; dsimp only; rw [hx]; simp [hk, hr]
      · simp [canonDE, lookupC, hk, hc]
      · rcases hm with hm | ⟨y, hy, rfl⟩
        · exact .inl hm
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem same_entries_c {xs ys : List MapEntry} {d e : Value}
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey k) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey k)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey k) =
        .Ok (decide (canonD (entryKey y) = canonD (entryKey k))))) →
    O.same_entries P n ks xs d ys e = .Ok (decide (∀ k ∈ ks,
      lookupC (canonDE xs) (canonD (entryKey k)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey k)) (canonD e)))
  | [], _ => by rw [hO.same_entries]; simp
  | .MapEntry k w :: ks, h => by
    obtain ⟨hx, hy⟩ := h _ List.mem_cons_self
    obtain ⟨a, ha, hca, hma⟩ := map_get_c hO (d := d) hx
    obtain ⟨b, hb, hcb, hmb⟩ := map_get_c hO (d := e) hy
    have hab := hv a b hma hmb
    rw [hO.same_entries]; dsimp only
    simp only [entryKey] at ha hb hca hcb
    rw [ha, hb]; dsimp only; rw [hab]; dsimp only
    rw [same_entries_c hv fun z hz => h z (List.mem_cons_of_mem _ hz)]; dsimp only
    rw [hca, hcb]
    congr 1
    simp only [List.forall_mem_cons, entryKey]
    exact (Bool.decide_and _ _).symm

end MapOps

theorem values_eq_c {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (canonDs xs = canonDs ys))
  | [], [], .nil => by rw [hO.values_eq]; simp [canonDs]
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : canonD x = canonD y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_c hO t]; simp [canonDs, hc]
    · simp [hc, canonDs]

section Coll
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

theorem value_eq_set_c {t t' : Ty} {xs ys : List Value}
    (hc : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x)) ∧
      O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) :
    O.value_eq P n (.SetV t xs) (.SetV t' ys) =
      .Ok (decide (canonD (.SetV t xs) = canonD (.SetV t' ys))) := by
  rw [hO.value_eq]; dsimp only
  rw [subset_c hO fun x hx y hy => (hc x hx y hy).1]
  dsimp only
  by_cases h1 : ∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x
  · rw [dite_eq_left (decide_eq_true h1)]
    rw [subset_c hO fun y hy x hx => (hc x hx y hy).2]
    congr 1; rw [decide_eq_decide, canonD_set_eq]
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
    congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_set_eq]; simp [h1]

theorem value_eq_map_c {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  have hkk : ∀ ks : List MapEntry, (∀ z ∈ ks, z ∈ xs ++ ys) → ∀ z ∈ ks,
      (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey z) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey z)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey z) =
        .Ok (decide (canonD (entryKey y) = canonD (entryKey z)))) := by
    intro ks hks' z hz
    exact ⟨fun x hx => hks x (List.mem_append_left _ hx) z (hks' z hz),
      fun y hy => hks y (List.mem_append_right _ hy) z (hks' z hz)⟩
  rw [hO.value_eq]; dsimp only
  rw [hvs d e (.inl rfl) (.inl rfl)]
  dsimp only
  by_cases hd : canonD d = canonD e
  · rw [dite_eq_left (decide_eq_true hd)]
    rw [same_entries_c hO hvs (hkk xs fun z hz => List.mem_append_left _ hz)]
    dsimp only
    by_cases h1 : ∀ k ∈ xs, lookupC (canonDE xs) (canonD (entryKey k)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey k)) (canonD e)
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [same_entries_c hO hvs (hkk ys fun z hz => List.mem_append_right _ hz)]
      congr 1; rw [decide_eq_decide, canonD_map_eq]
      constructor
      · intro h; exact ⟨hd, h1, fun y hy => (h y hy).symm⟩
      · intro h y hy; exact (h.2.2 y hy).symm
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
      exact fun h => h1 h.2.1
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
    congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
    exact fun h => hd h.1

end Coll

end Inox
