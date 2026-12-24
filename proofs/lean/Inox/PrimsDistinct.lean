/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ContainsFunction
public import Inox.NormalForm
import all Inox.Semantics

@[expose] public section

/-!
# The set and map operations keep their elements and keys distinct

The semantics checks the values it admits to keep the elements of their sets and the keys of their
maps that equality compares as values (`eq_prim`) distinct (`prims_distinct`), as Inox types them.
The set and map operations keep them so: an element is added to a set, and a key to a map, only
where equality finds no equal one in it, and the other operations keep some of the elements or the
entries.
-/

namespace Inox

open Inox.Semantics

theorem mem_value_iff (v : Value) : ∀ xs : List Value, mem_value v xs = true ↔ v ∈ xs
  | [] => by simp [mem_value]
  | y :: ys => by simp [mem_value, mem_value_iff v ys]

/-- `prims_distinct` as a pairwise property. -/
theorem prims_distinct_iff : ∀ xs : List Value,
    prims_distinct xs = true ↔ xs.Pairwise fun a b => eq_prim a = true → a ≠ b
  | [] => by simp [prims_distinct]
  | x :: xs => by
    rw [List.pairwise_cons, ← prims_distinct_iff xs]
    simp only [prims_distinct, Bool.and_eq_true]
    constructor
    · rintro ⟨h, hp⟩
      refine ⟨fun b hb hx hxb => ?_, hp⟩
      subst hxb
      have hm := (mem_value_iff x xs).mpr hb
      simp [hx, hm] at h
    · rintro ⟨h, hp⟩
      refine ⟨?_, hp⟩
      cases hx : eq_prim x
      · rfl
      · cases hm : mem_value x xs
        · rfl
        · exact absurd rfl (h x ((mem_value_iff x xs).mp hm) hx)

theorem prims_distinct_sublist {xs ys : List Value} (h : xs.Sublist ys)
    (hy : prims_distinct ys = true) : prims_distinct xs = true :=
  (prims_distinct_iff xs).mpr (((prims_distinct_iff ys).mp hy).sublist h)

theorem prims_distinct_cons {x : Value} {xs : List Value} (hx : eq_prim x = true → x ∉ xs)
    (h : prims_distinct xs = true) : prims_distinct (x :: xs) = true := by
  rw [prims_distinct_iff] at h ⊢
  exact List.pairwise_cons.mpr ⟨fun b hb hp hxb => hx hp (hxb ▸ hb), h⟩

theorem prims_distinct_of_nodup {xs : List Value} (h : xs.Nodup) : prims_distinct xs = true :=
  (prims_distinct_iff xs).mpr (h.imp fun {a _} hne (_ : eq_prim a = true) => hne)

theorem keys_sublist : ∀ {xs ys : List MapEntry}, xs.Sublist ys → (map_keys xs).Sublist (map_keys ys)
  | _, _, .slnil => .slnil
  | _, .MapEntry _ _ :: _, .cons _ h => by simp only [map_keys]; exact .cons _ (keys_sublist h)
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, .cons_cons _ h => by
    simp only [map_keys]; exact .cons_cons _ (keys_sublist h)

theorem mem_keys {k : Value} : ∀ {xs : List MapEntry}, k ∈ map_keys xs ↔ ∃ v, .MapEntry k v ∈ xs
  | [] => by simp [map_keys]
  | .MapEntry a b :: xs => by
    simp only [map_keys, List.mem_cons, mem_keys, MapEntry.MapEntry.injEq]
    constructor
    · rintro (rfl | ⟨v, hv⟩)
      · exact ⟨b, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, .inr hv⟩
    · rintro ⟨v, ⟨rfl, rfl⟩ | hv⟩
      · exact .inl rfl
      · exact .inr ⟨v, hv⟩

section
variable {O : Oracle} (hO : O.SoundRest) {P : Program} {n : Int}
include hO

/-- Equality finds a value of `eq_prim` equal to itself. -/
theorem value_eq_self {v : Value} (hv : eq_prim v = true) : O.value_eq P n v v = .Ok true := by
  rw [hO.value_eq]
  cases v <;> simp_all [eq_prim]

/-- Equality finds a value equal to a value of `eq_prim` only where it is that value. -/
theorem value_eq_prim_true {x v : Value} (hv : eq_prim v = true) (h : O.value_eq P n x v = .Ok true) :
    x = v := by
  rw [hO.value_eq] at h
  cases v <;> simp only [eq_prim, Bool.false_eq_true] at hv <;> cases x <;> simp_all

theorem set_contains_false {v : Value} (hv : eq_prim v = true) :
    ∀ {xs : List Value}, O.set_contains P n xs v = .Ok false → v ∉ xs
  | [], _ => by simp
  | x :: xs, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    cases hx : O.value_eq P n x v with
    | Ok b =>
      rw [hx] at h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h
        intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [value_eq_self hO hv] at hx; cases hx
        · exact set_contains_false hv h hm
      · simp at h
    | Stuck => rw [hx] at h; simp at h
    | OutOfFuel => rw [hx] at h; simp at h

theorem set_insert_pd {xs : List Value} {v : Value} {r : List Value}
    (hx : prims_distinct xs = true) (h : set_insert O P n xs v = .Ok r) : prims_distinct r = true := by
  unfold set_insert at h
  split at h
  · cases h
    refine prims_distinct_cons (fun hp => ?_) hx
    exfalso
    cases v <;> simp_all [eq_prim, contains_function]
  · split at h
    · rename_i b hb
      split at h
      · cases h; exact hx
      · cases h
        refine prims_distinct_cons (fun hp hm => set_contains_false hO (P := P) (n := n)
          (xs := without_functions xs) hp ?_ (mem_without_functions.mpr ⟨hm, by simp_all⟩)) hx
        cases b <;> simp_all
    all_goals cases h

theorem set_insert_all_pd : ∀ {xs vs r : List Value}, prims_distinct xs = true →
    set_insert_all O P n xs vs = .Ok r → prims_distinct r = true
  | _, [], _, hx, h => by simp only [set_insert_all] at h; cases h; exact hx
  | _, v :: vs, _, hx, h => by
    simp only [set_insert_all] at h
    split at h
    · rename_i ys hys
      exact set_insert_all_pd (set_insert_pd hO hx hys) h
    all_goals cases h

omit hO in
theorem set_filter_sublist {ys : List Value} {keep : Bool} : ∀ {xs r : List Value},
    set_filter O P n xs ys keep = .Ok r → r.Sublist xs
  | [], _, h => by simp only [set_filter] at h; cases h; exact .slnil
  | x :: xs, _, h => by
    simp only [set_filter] at h
    split at h
    · split at h
      · rename_i zs hzs
        have := set_filter_sublist hzs
        split at h
        · cases h; exact .cons_cons _ this
        · cases h; exact .cons _ this
      all_goals cases h
    all_goals cases h

omit hO in
theorem set_filter_pd {xs ys r : List Value} {keep : Bool} (hx : prims_distinct xs = true)
    (h : set_filter O P n xs ys keep = .Ok r) : prims_distinct r = true :=
  prims_distinct_sublist (set_filter_sublist h) hx

/-- Removing a key from a map keeps its keys distinct and leaves none equal to a key of `eq_prim`. -/
theorem map_remove_pd {k : Value} : ∀ {xs ys : List MapEntry},
    prims_distinct (map_keys xs) = true → map_remove O P n xs k = .Ok ys →
    prims_distinct (map_keys ys) = true ∧ (eq_prim k = true → k ∉ map_keys ys)
  | [], _, _, h => by simp only [map_remove] at h; cases h; simp [map_keys, prims_distinct]
  | .MapEntry x v :: xs, _, hx, h => by
    simp only [map_remove] at h
    have hx' := (prims_distinct_iff _).mp hx
    simp only [map_keys, List.pairwise_cons] at hx'
    have hxs : prims_distinct (map_keys xs) = true := (prims_distinct_iff _).mpr hx'.2
    split at h
    · rename_i b hb
      split at h
      · cases h
        refine ⟨hxs, fun hk hm => ?_⟩
        have := value_eq_prim_true hO hk (by rw [hb]; simp_all)
        subst this
        exact hx'.1 _ hm hk rfl
      · split at h
        · rename_i zs hzs
          cases h
          obtain ⟨h1, h2⟩ := map_remove_pd hxs hzs
          refine ⟨?_, fun hk hm => ?_⟩
          · simp only [map_keys]
            refine prims_distinct_cons (fun hp hm => ?_) h1
            have hsub := map_remove_sublist hzs
            exact hx'.1 _ (List.Sublist.subset (keys_sublist hsub) hm) hp rfl
          · simp only [map_keys, List.mem_cons] at hm
            rcases hm with rfl | hm
            · rw [value_eq_self hO hk] at hb; cases hb; simp_all
            · exact h2 hk hm
        all_goals cases h
    all_goals cases h
where
  map_remove_sublist {k : Value} : ∀ {xs ys : List MapEntry}, map_remove O P n xs k = .Ok ys →
      ys.Sublist xs
    | [], _, h => by simp only [map_remove] at h; cases h; exact .slnil
    | .MapEntry x v :: xs, _, h => by
      simp only [map_remove] at h
      split at h
      · split at h
        · cases h; exact .cons _ (List.Sublist.refl _)
        · split at h
          · rename_i zs hzs
            cases h; exact .cons_cons _ (map_remove_sublist hzs)
          all_goals cases h
      all_goals cases h

theorem map_put_pd {xs ys : List MapEntry} {k v : Value} (hx : prims_distinct (map_keys xs) = true)
    (h : map_put O P n xs k v = .Ok ys) : prims_distinct (map_keys ys) = true := by
  unfold map_put at h
  split at h
  · rename_i zs hzs
    cases h
    obtain ⟨h1, h2⟩ := map_remove_pd hO hx hzs
    simp only [map_keys]
    exact prims_distinct_cons h2 h1
  all_goals cases h

omit hO in
theorem map_without_sublist {ks : List Value} : ∀ {xs r : List MapEntry},
    map_without O P n xs ks = .Ok r → r.Sublist xs
  | [], _, h => by simp only [map_without] at h; cases h; exact .slnil
  | .MapEntry k v :: xs, _, h => by
    simp only [map_without] at h
    split at h
    · split at h
      · rename_i zs hzs
        have := map_without_sublist hzs
        split at h
        · cases h; exact .cons _ this
        · cases h; exact .cons_cons _ this
      all_goals cases h
    all_goals cases h

omit hO in
theorem map_without_pd {xs r : List MapEntry} {ks : List Value}
    (hx : prims_distinct (map_keys xs) = true) (h : map_without O P n xs ks = .Ok r) :
    prims_distinct (map_keys r) = true :=
  prims_distinct_sublist (keys_sublist (map_without_sublist h)) hx

theorem map_take_pd {xs : List MapEntry} {d : Value} : ∀ {acc r : List MapEntry} {ks : List Value},
    prims_distinct (map_keys acc) = true → map_take O P n acc ks xs d = .Ok r →
    prims_distinct (map_keys r) = true
  | _, _, [], hx, h => by simp only [map_take] at h; cases h; exact hx
  | _, _, k :: ks, hx, h => by
    simp only [map_take] at h
    split at h
    · split at h
      · rename_i acc2 hacc
        exact map_take_pd (map_put_pd hO hx hacc) h
      all_goals cases h
    all_goals cases h

/-- The values that the semantics finds distinct are distinct where equality compares them as
values. -/
theorem prims_distinct_of_values : ∀ {xs : List Value},
    distinct_values O P n xs = .Ok true → prims_distinct xs = true
  | [], _ => by simp [prims_distinct]
  | x :: xs, h => by
    unfold distinct_values at h
    split at h
    · next hc =>
      exact prims_distinct_cons (fun hp => by cases x <;> simp_all [eq_prim, contains_function])
        (prims_distinct_of_values h)
    · split at h
      · next b hb =>
        cases b
        · simp only [Bool.false_eq_true, ↓reduceDIte] at h
          exact prims_distinct_cons (fun hp hm => set_contains_false hO hp hb
            (mem_without_functions.mpr ⟨hm, by simp_all⟩))
            (prims_distinct_of_values h)
        · simp at h
      all_goals cases h

end

end Inox
