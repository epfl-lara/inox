/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NormalForm
public import Inox.KeysInf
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

/-- Where the program counts the type of keys as infinite (`keysInf`), the semantics compares two
maps by their defaults and their entries, and so by their normal forms. -/
theorem value_eq_map_c {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : keysInf P k = true)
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
    rw [keys_cover_keysInf hk]; dsimp only
    rw [dite_eq_right Bool.false_ne_true]
    congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
    exact fun h => hd h.1

end Coll

/-! ## Results of the operations

Where the equality gives a result on the values it compares, so do the operations on collections,
whatever the types of the keys: the comparisons of maps over finite keys count the keys
(`keys_cover`) by memberships. -/

section Total
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

theorem set_contains_ok {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ r, O.value_eq P n x v = .Ok r) → ∃ r, O.set_contains P n xs v = .Ok r
  | [], _ => ⟨false, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := h x List.mem_cons_self
    obtain ⟨r', hr'⟩ := set_contains_ok (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [hO.set_contains]; dsimp only; rw [hr]; dsimp only
    by_cases hc : r = true
    · exact ⟨true, by rw [dite_eq_left hc]⟩
    · exact ⟨r', by rw [dite_eq_right hc, hr']⟩

theorem subset_ok {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, ∃ r, O.value_eq P n y x = .Ok r) → ∃ r, O.subset P n xs ys = .Ok r
  | [], _ => ⟨true, by rw [hO.subset]⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := set_contains_ok hO (h x List.mem_cons_self)
    obtain ⟨r', hr'⟩ := subset_ok (xs := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [hO.subset]; dsimp only; rw [hr]; dsimp only
    by_cases hc : r = true
    · exact ⟨r', by rw [dite_eq_left hc, hr']⟩
    · exact ⟨false, by rw [dite_eq_right hc]⟩

theorem map_get_ok {k d : Value} : ∀ {es : List MapEntry},
    (∀ x ∈ es, ∃ r, O.value_eq P n (entryKey x) k = .Ok r) →
    ∃ r, O.map_get P n es k d = .Ok r ∧ (r = d ∨ ∃ x ∈ es, r = entryVal x)
  | [], _ => ⟨d, by rw [hO.map_get], .inl rfl⟩
  | .MapEntry x v :: es, h => by
    obtain ⟨r, hr⟩ := h _ List.mem_cons_self
    simp only [entryKey] at hr
    obtain ⟨r', hr', hm⟩ := map_get_ok (k := k) (d := d) (es := es)
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hc : r = true
    · exact ⟨v, by rw [hO.map_get]; dsimp only; rw [hr]; dsimp only; rw [dite_eq_left hc],
        .inr ⟨_, List.mem_cons_self, rfl⟩⟩
    · refine ⟨r', by rw [hO.map_get]; dsimp only; rw [hr]; dsimp only; rw [dite_eq_right hc, hr'], ?_⟩
      rcases hm with hm | ⟨y, hy, rfl⟩
      · exact .inl hm
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem same_entries_ok {xs ys : List MapEntry} {d e : Value}
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      ∃ r, O.value_eq P n a b = .Ok r) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, (∀ x ∈ xs, ∃ r, O.value_eq P n (entryKey x) (entryKey k) = .Ok r) ∧
      (∀ y ∈ ys, ∃ r, O.value_eq P n (entryKey y) (entryKey k) = .Ok r)) →
    ∃ r, O.same_entries P n ks xs d ys e = .Ok r
  | [], _ => ⟨true, by rw [hO.same_entries]⟩
  | .MapEntry k w :: ks, h => by
    obtain ⟨hx, hy⟩ := h _ List.mem_cons_self
    obtain ⟨a, ha, hma⟩ := map_get_ok hO (d := d) hx
    obtain ⟨b, hb, hmb⟩ := map_get_ok hO (d := e) hy
    obtain ⟨r, hr⟩ := hv a b hma hmb
    obtain ⟨r', hr'⟩ := same_entries_ok hv (ks := ks) fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [entryKey] at ha hb
    exact ⟨_, by rw [hO.same_entries]; dsimp only; rw [ha, hb]; dsimp only; rw [hr]; dsimp only; rw [hr']⟩

theorem distinct_keys_ok {S : List Value}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∃ r, O.value_eq P n a b = .Ok r) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ x ∈ acc, x ∈ S) → (∀ e ∈ es, entryKey e ∈ S) → ∃ m, distinct_keys O P n acc es = .Ok m
  | [], _, _, _ => ⟨0, by simp [distinct_keys]⟩
  | .MapEntry k w :: es, acc, ha, he => by
    have hk : k ∈ S := he _ List.mem_cons_self
    have he' : ∀ e ∈ es, entryKey e ∈ S := fun e hm => he e (List.mem_cons_of_mem _ hm)
    obtain ⟨r, hr⟩ := set_contains_ok hO (xs := acc) (v := k) fun x hx => h x (ha x hx) k hk
    by_cases hc : r = true
    · obtain ⟨m, hm⟩ := distinct_keys_ok h ha he'
      exact ⟨m, by simp only [distinct_keys, hr, dite_eq_left hc, hm]⟩
    · obtain ⟨m, hm⟩ := distinct_keys_ok h (acc := k :: acc)
        (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hk) (ha x)) he'
      exact ⟨m + 1, by simp only [distinct_keys, hr, dite_eq_right hc, hm]⟩

theorem keys_cover_ok {t : Ty} {xs ys : List MapEntry}
    (h : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, ∃ r, O.value_eq P n (entryKey x) (entryKey y) = .Ok r) :
    ∃ r, keys_cover O P n t xs ys = .Ok r := by
  have hS : ∀ a ∈ (xs ++ ys).map entryKey, ∀ b ∈ (xs ++ ys).map entryKey,
      ∃ r, O.value_eq P n a b = .Ok r := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact h x hx y hy
  obtain ⟨m, hm⟩ := distinct_keys_ok hO hS (es := append_entries xs ys) (acc := [])
    (fun _ hx => by cases hx) fun e he => List.mem_map.mpr ⟨e, List.mem_append.mpr (Semantics.mem_append_entries.mp he), rfl⟩
  cases P
  simp only [keys_cover]
  split
  · exact ⟨_, rfl⟩
  · rw [hm]; dsimp only; split <;> exact ⟨_, rfl⟩

theorem values_eq_ok : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => ∃ r, O.value_eq P n x y = .Ok r) xs ys → ∃ r, O.values_eq P n xs ys = .Ok r
  | [], [], .nil => ⟨true, by rw [hO.values_eq]⟩
  | x :: xs, y :: ys, .cons ⟨r, hr⟩ t => by
    obtain ⟨r', hr'⟩ := values_eq_ok t
    rw [hO.values_eq]; dsimp only; rw [hr]; dsimp only
    by_cases hc : r = true
    · exact ⟨r', by rw [dite_eq_left hc, hr']⟩
    · exact ⟨false, by rw [dite_eq_right hc]⟩

end Total

end Inox
