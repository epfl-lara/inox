/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LeafTcv
public import Inox.Joined.TypedEval
public import Inox.Intended
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Collections keep distinct elements

The elements of sets and bags and the keys of maps that evaluation makes are distinct, as
`value-checks` asks: inserting into a set asks whether it has the element, filters only drop
elements, and an entry of a bag or of a map replaces those of the keys that are equal to its own.
This needs no laws of the equality of values, which custom equalities may break. So what
`Ask.admitted` asks of collections holds of the results of the operations on them
(`collsOk_admitted`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
export Inox.Lowered (dist_nil dist_cons dist_sublist set_contains_none set_contains_of_none
  mem_map_keys_iff map_remove_sublist map_keys_sublist map_without_keys_sublist)

section
variable {O : Oracle} {P : Program}

variable {O' : Oracle}

/-- The equality of values doesn't read the answers of the oracle. -/
theorem value_eq_sound (hO : O.SoundRest) (hO' : O'.SoundRest) (n : Int) (x y : Value) :
    O.value_eq P n x y = O'.value_eq P n x y := by
  rw [Intended.soundRest_value_eq hO _ _ rfl, Intended.soundRest_value_eq hO' _ _ rfl]

/-- What removing the entries of a key leaves: some of the entries, of which none is equal to it. -/
theorem bag_remove_sublist {n : Int} {v : Value} : ∀ {xs ys : List BagEntry},
    bag_remove O P n xs v = .Ok ys →
      ys.Sublist xs ∧ ∀ y k, BagEntry.BagEntry y k ∈ ys → O.value_eq P n y v = .Ok false
  | [], _, h => by
    simp only [bag_remove, Result.Ok.injEq] at h; subst h
    exact ⟨.slnil, fun _ _ h => by simp at h⟩
  | .BagEntry x k :: xs, _, h => by
    rw [bag_remove] at h
    split at h
    · rename_i b hb
      split at h
      · exact (bag_remove_sublist h).imp_left (.cons _)
      · rename_i hf
        split at h <;> cases h
        rename_i hz
        obtain ⟨h1, h2⟩ := bag_remove_sublist hz
        refine ⟨h1.cons_cons _, fun y j hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · cases hy; rw [hb]; simpa using hf
        · exact h2 y j hy
    · cases h
    · cases h

theorem bag_elems_sublist {xs ys : List BagEntry} (h : xs.Sublist ys) :
    (bag_elems xs).Sublist (bag_elems ys) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => cases a; exact ih.cons _
  | cons_cons a _ ih => cases a; exact ih.cons_cons _

theorem mem_bag_elems {x : Value} : ∀ {xs : List BagEntry}, x ∈ bag_elems xs ↔ ∃ k, BagEntry.BagEntry x k ∈ xs
  | [] => by simp [bag_elems]
  | .BagEntry y k :: xs => by
    simp only [bag_elems, List.mem_cons, mem_bag_elems (xs := xs), BagEntry.BagEntry.injEq]
    constructor
    · rintro (rfl | ⟨j, h⟩)
      · exact ⟨k, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, .inr h⟩
    · rintro ⟨j, ⟨rfl, -⟩ | h⟩
      · exact .inl rfl
      · exact .inr ⟨j, h⟩


/-- The results of the operations on collections, with the answers of `O'`, are what `Ask.admitted`
asks of collections, if those that they take are. -/
theorem collsOk_admitted (hO : O.Sound) (hO' : O'.SoundRest) :
    CollsOk (.admitted O P) O' P where
  adt _ _ _ _ := trivial
  setNil _ _ := dist_nil
  setInsert {T t n xs ys v} hx hd hv h := by
    change Dist O P xs at hd
    change Dist O P ys
    rw [set_insert] at h
    split at h
    · rename_i hf
      cases h
      exact (dist_cons hO).mpr ⟨fun h' => (by rw [hf] at h'; cases h'), hd⟩
    · rename_i hf
      split at h
      · rename_i b hb
        cases b with
        | true => cases h; exact hd
        | false =>
          cases h
          exact (dist_cons hO).mpr ⟨fun _ y hy hyf => ⟨n, (value_eq_sound hO.toSoundRest hO' n y v).trans
            (set_contains_none hO' hb y (mem_without_functions.mpr ⟨hy, hyf⟩))⟩, hd⟩
      · cases h
      · cases h
  setFilter _ hd h := dist_sublist hO (Inox.set_filter_sublist h) hd
  bagNil h := ⟨h, fun _ _ h => by simp at h, dist_nil⟩
  bagSet {T t n k xs ys v} hx hd hv h := by
    obtain ⟨h1, h2, h3⟩ := hd
    change Dist O P (bag_elems xs) at h3
    rw [bag_set] at h
    split at h
    · rename_i zs hz
      obtain ⟨hs, hn⟩ := bag_remove_sublist hz
      have hdv : Dist O P (v :: bag_elems zs) := (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_bag_elems.mp hy
        ⟨n, (value_eq_sound hO.toSoundRest hO' n y v).trans (hn y k hk)⟩,
        dist_sublist hO (bag_elems_sublist hs) h3⟩
      split at h
      · rename_i hk
        cases h
        refine ⟨h1, fun x j hx' => ?_, hdv⟩
        rcases List.mem_cons.mp hx' with hx' | hx'
        · cases hx'; exact hk
        · exact h2 x j (hs.subset hx')
      · cases h
        exact ⟨h1, fun x j hx' => h2 x j (hs.subset hx'), ((dist_cons hO).mp hdv).2⟩
    · cases h
    · cases h
  mapNil _ _ _ _ _ := dist_nil
  mapPut {K V k t n xs ys d x w} hx hd hv _ h := by
    change Dist O P (map_keys xs) at hd
    rw [map_put] at h
    split at h
    · rename_i zs hz
      cases h
      obtain ⟨hs, hn⟩ := map_remove_sublist hz
      exact (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_map_keys_iff.mp hy
        ⟨n, (value_eq_sound hO.toSoundRest hO' n y x).trans (hn y k hk)⟩,
        dist_sublist hO (map_keys_sublist hs) hd⟩
    · cases h
    · cases h
  mapWithout _ hd h := dist_sublist hO (map_without_keys_sublist h) hd

/-- The results of the operations on collections, with the answers of `O'`, are what `Ask.admissible`
asks of collections, if those that they take are. -/
theorem collsOk_admissible (hO : O.Sound) (hO' : O'.SoundRest) :
    CollsOk (.admissible O P) O' P where
  adt _ _ _ _ := trivial
  setNil _ _ := dist_nil
  setInsert {T t n xs ys v} hx hd hv h := by
    change Dist O P xs at hd
    change Dist O P ys
    rw [set_insert] at h
    split at h
    · rename_i hf
      cases h
      exact (dist_cons hO).mpr ⟨fun h' => (by rw [hf] at h'; cases h'), hd⟩
    · rename_i hf
      split at h
      · rename_i b hb
        cases b with
        | true => cases h; exact hd
        | false =>
          cases h
          exact (dist_cons hO).mpr ⟨fun _ y hy hyf => ⟨n, (value_eq_sound hO.toSoundRest hO' n y v).trans
            (set_contains_none hO' hb y (mem_without_functions.mpr ⟨hy, hyf⟩))⟩, hd⟩
      · cases h
      · cases h
  setFilter _ hd h := dist_sublist hO (Inox.set_filter_sublist h) hd
  bagNil h := ⟨h, fun _ _ h => by simp at h, dist_nil⟩
  bagSet {T t n k xs ys v} hx hd hv h := by
    obtain ⟨h1, h2, h3⟩ := hd
    change Dist O P (bag_elems xs) at h3
    rw [bag_set] at h
    split at h
    · rename_i zs hz
      obtain ⟨hs, hn⟩ := bag_remove_sublist hz
      have hdv : Dist O P (v :: bag_elems zs) := (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_bag_elems.mp hy
        ⟨n, (value_eq_sound hO.toSoundRest hO' n y v).trans (hn y k hk)⟩,
        dist_sublist hO (bag_elems_sublist hs) h3⟩
      split at h
      · rename_i hk
        cases h
        refine ⟨h1, fun x j hx' => ?_, hdv⟩
        rcases List.mem_cons.mp hx' with hx' | hx'
        · cases hx'; exact hk
        · exact h2 x j (hs.subset hx')
      · cases h
        exact ⟨h1, fun x j hx' => h2 x j (hs.subset hx'), ((dist_cons hO).mp hdv).2⟩
    · cases h
    · cases h
  mapNil _ _ _ _ _ := dist_nil
  mapPut {K V k t n xs ys d x w} hx hd hv _ h := by
    change Dist O P (map_keys xs) at hd
    rw [map_put] at h
    split at h
    · rename_i zs hz
      cases h
      obtain ⟨hs, hn⟩ := map_remove_sublist hz
      exact (dist_cons hO).mpr ⟨fun _ y hy _ =>
        let ⟨k, hk⟩ := mem_map_keys_iff.mp hy
        ⟨n, (value_eq_sound hO.toSoundRest hO' n y x).trans (hn y k hk)⟩,
        dist_sublist hO (map_keys_sublist hs) hd⟩
    · cases h
    · cases h
  mapWithout _ hd h := dist_sublist hO (map_without_keys_sublist h) hd

end

end Inox.Joined
