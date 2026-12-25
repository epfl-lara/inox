/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
public import Inox.MonoAll
public import Inox.PrimsDistinct
import all Inox.Semantics

@[expose] public section


/-!
# Collections whose elements the semantics finds distinct

The semantics admits the sets whose elements, and the maps whose keys, it finds distinct
(`distinct_values`, which compares only the values without functions). `Dist O P xs` says so of the
list `xs`. The operations on sets keep it: inserting asks whether the set has the element, and
filters keep a sublist. Updating a map drops the entries of equal keys.

The lists of the elements of sets and the keys of maps that the kinds describe are of `Cd.coll`;
`Cd.CollOk O P` says that it asks nothing of them, or that they are distinct, and the operations on
collections then keep `Cd.coll`.
-/

namespace Inox.Lowered

open Inox.Semantics Inox.Bridge
open Classical

section
variable {O : Oracle} {P : Program}

/-- A set that hasn't `v` has no element that is equal to it. -/
theorem set_contains_none (hO : O.SoundRest) {n : Int} {v : Value} : ∀ {xs : List Value},
    O.set_contains P n xs v = .Ok false → ∀ x ∈ xs, O.value_eq P n x v = .Ok false
  | [], _ => fun _ h => by simp at h
  | y :: ys, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    split at h
    · rename_i b hb
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hb
        · exact set_contains_none hO h x hx
    · cases h
    · cases h

/-- Elements that are not equal to `v`, each with enough fuel, are those of a set that hasn't `v`. -/
theorem set_contains_of_none (hO : O.Sound) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ n, O.value_eq P n x v = .Ok false) → ∃ n, O.set_contains P n xs v = .Ok false
  | [], _ => ⟨0, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨n, hn⟩ := h x (.head _)
    obtain ⟨m, hm⟩ := set_contains_of_none hO fun y hy => h y (.tail _ hy)
    refine ⟨max n m, ?_⟩
    rw [hO.set_contains]
    simp only [(value_eq_mono_all hO (Int.le_max_left n m) x v).ok hn]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    exact (le_set_contains' hO (value_eq_mono_all hO (Int.le_max_right n m))).ok hm

theorem distinct_values_le (hO : O.Sound) {n m : Int}
    (hve : ∀ a b, Le (O.value_eq P n a b) (O.value_eq P m a b)) : ∀ {xs : List Value},
      Le (distinct_values O P n xs) (distinct_values O P m xs)
  | [] => by simp only [distinct_values]; exact .inr rfl
  | x :: xs => by
    have ih := distinct_values_le hO hve (xs := xs)
    rw [distinct_values, distinct_values]
    split
    · exact ih
    · rcases le_set_contains' (P := P) (xs := without_functions xs) (v := x) hO hve with h | h
      · rw [h]; exact .inl rfl
      · rw [h]
        split
        · split
          · exact .inr rfl
          · exact ih
        · exact .inr rfl
        · exact .inr rfl

/-- The values `xs` are distinct, with some fuel. -/
def Dist (O : Oracle) (P : Program) (xs : List Value) : Prop := ∃ n, distinct_values O P n xs = .Ok true

theorem dist_nil : Dist O P [] := ⟨0, by simp [distinct_values]⟩

/-- Values are distinct if the later ones are, and none of them without functions is equal to the
first one, if this has no functions. -/
theorem dist_cons (hO : O.Sound) {x : Value} {xs : List Value} : Dist O P (x :: xs) ↔
    (contains_function x = false → ∀ y ∈ xs, contains_function y = false →
      ∃ n, O.value_eq P n y x = .Ok false) ∧ Dist O P xs := by
  constructor
  · rintro ⟨n, h⟩
    rw [distinct_values] at h
    split at h
    · rename_i hx
      exact ⟨fun h' => absurd h' (by simp [hx]), n, h⟩
    · split at h
      · split at h
        · cases h
        · rename_i b hb hf
          cases b with
          | true => simp at hf
          | false =>
            exact ⟨fun _ y hy hyf => ⟨n, set_contains_none hO.toSoundRest hb y
              (mem_without_functions.mpr ⟨hy, hyf⟩)⟩, n, h⟩
      · cases h
      · cases h
  · rintro ⟨h1, n, h2⟩
    by_cases hx : contains_function x = true
    · exact ⟨n, by rw [distinct_values, dite_eq_left hx]; exact h2⟩
    · obtain ⟨m, hm⟩ := set_contains_of_none (xs := without_functions xs) hO fun y hy =>
        have ⟨hy, hf⟩ := mem_without_functions.mp hy
        h1 (by simpa using hx) y hy hf
      refine ⟨max m n, ?_⟩
      rw [distinct_values, dite_eq_right hx]
      simp only [(le_set_contains' hO (value_eq_mono_all hO (Int.le_max_left m n))).ok hm,
        Bool.false_eq_true, ↓reduceDIte]
      exact (distinct_values_le hO (value_eq_mono_all hO (Int.le_max_right m n))).ok h2

theorem dist_sublist (hO : O.Sound) {xs ys : List Value} (hs : xs.Sublist ys) :
    Dist O P ys → Dist O P xs := by
  induction hs with
  | slnil => exact id
  | cons _ _ ih => exact fun h => ih ((dist_cons hO).mp h).2
  | cons_cons _ hs ih =>
    intro h
    obtain ⟨h1, h2⟩ := (dist_cons hO).mp h
    exact (dist_cons hO).mpr ⟨fun hx y hy => h1 hx y (hs.subset hy), ih h2⟩

/-- Inserting into a set keeps its elements distinct. -/
theorem dist_insert (hO : O.Sound) {n : Int} {xs ys : List Value} {v : Value} (hd : Dist O P xs)
    (h : set_insert O P n xs v = .Ok ys) : Dist O P ys := by
  rw [set_insert] at h
  split at h
  · rename_i hf
    cases h
    exact (dist_cons hO).mpr ⟨fun h' => (by rw [hf] at h'; cases h'), hd⟩
  · split at h
    · rename_i b hb
      cases b with
      | true => cases h; exact hd
      | false =>
        cases h
        exact (dist_cons hO).mpr ⟨fun _ y hy hyf => ⟨n, set_contains_none hO.toSoundRest hb y
          (mem_without_functions.mpr ⟨hy, hyf⟩)⟩, hd⟩
    · cases h
    · cases h

theorem dist_insert_all (hO : O.Sound) {n : Int} : ∀ {xs vs ys : List Value}, Dist O P xs →
    set_insert_all O P n xs vs = .Ok ys → Dist O P ys
  | _, [], _, hd, h => by simp only [set_insert_all, Result.Ok.injEq] at h; subst h; exact hd
  | xs, v :: vs, _, hd, h => by
    rw [set_insert_all] at h
    split at h
    · exact dist_insert_all hO (dist_insert hO hd ‹_›) h
    · cases h
    · cases h

theorem map_without_keys_sublist {n : Int} {ks : List Value} : ∀ {xs ys : List MapEntry},
    map_without O P n xs ks = .Ok ys → (map_keys ys).Sublist (map_keys xs)
  | [], _, h => by simp only [map_without, Result.Ok.injEq] at h; subst h; exact .refl _
  | .MapEntry k v :: xs, _, h => by
    rw [map_without] at h
    repeat' split at h
    all_goals cases h
    · exact (map_without_keys_sublist ‹_›).cons _
    · exact (map_without_keys_sublist ‹_›).cons_cons _

/-- What removing the entries of a key leaves: some of the entries, of which none is equal to it. -/
theorem map_remove_sublist {n : Int} {v : Value} : ∀ {xs ys : List MapEntry},
    map_remove O P n xs v = .Ok ys →
      ys.Sublist xs ∧ ∀ y k, MapEntry.MapEntry y k ∈ ys → O.value_eq P n y v = .Ok false
  | [], _, h => by
    simp only [map_remove, Result.Ok.injEq] at h; subst h
    exact ⟨.slnil, fun _ _ h => by simp at h⟩
  | .MapEntry x k :: xs, _, h => by
    rw [map_remove] at h
    split at h
    · rename_i b hb
      split at h
      · exact (map_remove_sublist h).imp_left (.cons _)
      · rename_i hf
        split at h <;> cases h
        rename_i hz
        obtain ⟨h1, h2⟩ := map_remove_sublist hz
        refine ⟨h1.cons_cons _, fun y j hy => ?_⟩
        rcases List.mem_cons.mp hy with hy | hy
        · cases hy; rw [hb]; simpa using hf
        · exact h2 y j hy
    · cases h
    · cases h

theorem map_keys_sublist {xs ys : List MapEntry} (h : xs.Sublist ys) :
    (map_keys xs).Sublist (map_keys ys) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => cases a; exact ih.cons _
  | cons_cons a _ ih => cases a; exact ih.cons_cons _

theorem mem_map_keys_iff {x : Value} : ∀ {xs : List MapEntry}, x ∈ map_keys xs ↔ ∃ k, MapEntry.MapEntry x k ∈ xs
  | [] => by simp [map_keys]
  | .MapEntry y k :: xs => by
    simp only [map_keys, List.mem_cons, mem_map_keys_iff (xs := xs), MapEntry.MapEntry.injEq]
    constructor
    · rintro (rfl | ⟨j, h⟩)
      · exact ⟨k, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, .inr h⟩
    · rintro ⟨j, ⟨rfl, -⟩ | h⟩
      · exact .inl rfl
      · exact .inr ⟨j, h⟩

/-- Updating a map keeps its keys distinct. -/
theorem dist_map_put (hO : O.Sound) {n : Int} {xs ys : List MapEntry} {k w : Value}
    (hd : Dist O P (map_keys xs)) (h : map_put O P n xs k w = .Ok ys) : Dist O P (map_keys ys) := by
  rw [map_put] at h
  split at h
  · rename_i zs hz
    cases h
    obtain ⟨hs, hn⟩ := map_remove_sublist hz
    exact (dist_cons hO).mpr ⟨fun _ y hy _ => let ⟨j, hj⟩ := mem_map_keys_iff.mp hy; ⟨n, hn y j hj⟩,
      dist_sublist hO (map_keys_sublist hs) hd⟩
  · cases h
  · cases h

/-- Merging maps keeps keys distinct. -/
theorem dist_map_take (hO : O.Sound) {n : Int} {xs : List MapEntry} {d : Value} :
    ∀ {acc : List MapEntry} {ks : List Value} {ys : List MapEntry}, Dist O P (map_keys acc) →
      map_take O P n acc ks xs d = .Ok ys → Dist O P (map_keys ys)
  | acc, [], ys, hd, h => by
    simp only [map_take, Result.Ok.injEq] at h; subst h; exact hd
  | acc, k :: ks, ys, hd, h => by
    rw [map_take] at h
    split at h
    · split at h
      · exact dist_map_take hO (dist_map_put hO hd ‹_›) h
      all_goals cases h
    all_goals cases h

end

/-! ## What `coll` asks of the collections -/

/-- The values of a kind, of the values that `Cd` has, are of it, of those that `Cd'` has, if `Cd'`
has more. -/
theorem has_vals_mono {T : Id → List Ty → Option (Id × List LK)} {Cd Cd' : Vals}
    (hcode : ∀ g v, Cd g v → Cd' g v) (hdata : ∀ v, Cd.data v → Cd'.data v)
    (hcoll : ∀ xs, Cd.coll xs → Cd'.coll xs) {k : LK} {v : Value} (h : Has T Cd k v) :
    Has T Cd' k v := by
  induction h with
  | int n => exact .int n
  | prim h => exact .prim h
  | any v => exact .any v
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | data hc _ hd ih => exact .data hc ih (hdata _ hd)
  | code h => exact .code (hcode _ _ h)
  | wrap i => exact .wrap i
  | bool b => exact .bool b
  | truth p env => exact .truth p env
  | mset _ hA hn hc ih => exact .mset ih hA hn (hcoll _ hc)
  | mmap _ _ _ hA hB hn hc ihk ihw ihd => exact .mmap ihk ihw ihd hA hB hn (hcoll _ hc)
  | bv h => exact .bv h
  | char h => exact .char h
  | unit => exact .unit
  | real h => exact .real h
  | sbv h => exact .sbv h
  | fn h => exact .fn (hcode _ _ h)
  | fp h hc => exact .fp h hc
  | rm m => exact .rm m
  | str h => exact .str h
  | tupd _ ih => exact .tupd ih

/-- The values of a kind, whatever `Cd.coll` asks. -/
theorem has_coll_true {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {k : LK} {v : Value}
    (h : Has T Cd k v) : Has T { Cd with coll := fun _ => True } k v :=
  has_vals_mono (Cd := Cd) (Cd' := { Cd with coll := fun _ => True }) (fun _ _ h => h) (fun _ h => h)
    (fun _ _ => trivial) h

/-- What `Cd.coll` asks of the elements of sets and the keys of maps: nothing, or that the
semantics finds them distinct. -/
def Vals.CollOk (O : Oracle) (P : Program) (Cd : Vals) : Prop :=
  (∀ xs, Cd.coll xs) ∨ ∀ xs, Cd.coll xs ↔ Dist O P xs

/-- What `Cd.coll` asks of a value: of the elements of a set, and of the keys of a map. -/
def Vals.CollOf (Cd : Vals) : Value → Prop
  | .SetV _ xs => Cd.coll xs
  | .MapV _ _ es _ => Cd.coll (map_keys es)
  | _ => True

/-- `Cd.coll` holds of the lists that the semantics finds distinct. -/
def Vals.DistColl (O : Oracle) (P : Program) (Cd : Vals) : Prop := ∀ xs, Dist O P xs → Cd.coll xs

namespace Vals.CollOk
variable {O : Oracle} {P : Program} {Cd : Vals}

theorem distColl (hc : Cd.CollOk O P) : Cd.DistColl O P := by
  rcases hc with hc | hc
  · exact fun xs _ => hc xs
  · exact fun xs h => (hc xs).mpr h

theorem true_ok {Cd : Vals} (h : ∀ xs, Cd.coll xs) : Cd.CollOk O P := .inl h

theorem of_lift (hc : Cd.CollOk O P) {xs ys : List Value} (h : Dist O P xs → Dist O P ys) :
    Cd.coll xs → Cd.coll ys := by
  rcases hc with hc | hc
  · exact fun _ => hc ys
  · exact fun hx => (hc ys).mpr (h ((hc xs).mp hx))

theorem nil (hc : Cd.CollOk O P) : Cd.coll [] := by
  rcases hc with hc | hc
  · exact hc _
  · exact (hc _).mpr dist_nil

theorem sublist (hO : O.Sound) (hc : Cd.CollOk O P) {xs ys : List Value} (hs : xs.Sublist ys) :
    Cd.coll ys → Cd.coll xs :=
  hc.of_lift (dist_sublist hO hs)

theorem insert (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ys : List Value} {v : Value}
    (h : set_insert O P n xs v = .Ok ys) : Cd.coll xs → Cd.coll ys :=
  hc.of_lift fun hd => dist_insert hO hd h

theorem insert_all (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs vs ys : List Value}
    (h : set_insert_all O P n xs vs = .Ok ys) : Cd.coll xs → Cd.coll ys :=
  hc.of_lift fun hd => dist_insert_all hO hd h

theorem filter (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ws ys : List Value} {keep : Bool}
    (h : set_filter O P n xs ws keep = .Ok ys) : Cd.coll xs → Cd.coll ys :=
  hc.sublist hO (Inox.set_filter_sublist h)

theorem map_without (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ys : List MapEntry}
    {ks : List Value} (h : Inox.Semantics.map_without O P n xs ks = .Ok ys) :
    Cd.coll (map_keys xs) → Cd.coll (map_keys ys) :=
  hc.sublist hO (map_without_keys_sublist h)

theorem map_put (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs ys : List MapEntry} {k w : Value}
    (h : Inox.Semantics.map_put O P n xs k w = .Ok ys) : Cd.coll (map_keys xs) → Cd.coll (map_keys ys) :=
  hc.of_lift fun hd => dist_map_put hO hd h

theorem map_take (hO : O.Sound) (hc : Cd.CollOk O P) {n : Int} {xs acc ys : List MapEntry}
    {ks : List Value} {d : Value} (h : Inox.Semantics.map_take O P n acc ks xs d = .Ok ys) :
    Cd.coll (map_keys acc) → Cd.coll (map_keys ys) :=
  hc.of_lift fun hd => dist_map_take hO hd h

end Vals.CollOk

end Inox.Lowered
