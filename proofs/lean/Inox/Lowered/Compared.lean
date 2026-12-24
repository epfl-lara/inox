/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.LowersStuck
import all Inox.Semantics

@[expose] public section

/-!
# Operations on sets and maps that have results

The operations on the elements of sets and the entries of maps compare values with `value_eq` only.
Where it has an answer for the values compared (`D`), with some fuel, they have results with this
fuel. The comparison of values of a quotient evaluates its equivalence, which needs more fuel for
some values than for others, but some fuel serves for the finitely many values that an operation
compares (`EqHalts.list`): `D` is then of these. The lemmas of the same names out of this namespace
only say that the operations don't get stuck.
-/

namespace Inox.Lowered.Compared

open Inox.Semantics

theorem so_contains {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, D x) (hv : D v) :
    ∃ b, O.set_contains P fuel xs v = .Ok b :=
  ⟨_, contains_ok hO (fun x hm => hD (hx x hm) hv)⟩

theorem so_insert {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, contains_function a = false → contains_function b = false →
      D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, D x) (hv : D v) :
    ∃ ys, set_insert O P fuel xs v = .Ok ys ∧ ∀ y ∈ ys, D y := by
  have hc : ∀ y ∈ v :: xs, D y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hx y hy
  unfold set_insert
  split
  · exact ⟨_, rfl, hc⟩
  · next hn =>
    obtain ⟨b, hb⟩ := so_contains hO (D := fun x => contains_function x = false ∧ D x)
      (fun ha hb => hD ha.1 hb.1 ha.2 hb.2)
      (fun x hm => ⟨(mem_without_functions.mp hm).2, hx x (mem_without_functions.mp hm).1⟩)
      ⟨by simpa using hn, hv⟩
    rw [hb]
    simp only []
    split
    · exact ⟨_, rfl, hx⟩
    · exact ⟨_, rfl, hc⟩

theorem so_insert_all {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, contains_function a = false → contains_function b = false →
      D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r) :
    ∀ {vs xs : List Value}, (∀ x ∈ xs, D x) → (∀ v ∈ vs, D v) →
      ∃ ys, set_insert_all O P fuel xs vs = .Ok ys
  | [], xs, _, _ => ⟨xs, by simp only [set_insert_all]⟩
  | v :: vs, xs, hx, hv => by
    obtain ⟨ys, h1, h2⟩ := so_insert hO hD hx (hv v (.head _))
    simp only [set_insert_all, h1]
    exact so_insert_all hO hD h2 (fun w hw => hv w (.tail _ hw))

theorem so_filter {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {ys : List Value} {keep : Bool} (hy : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → ∃ zs, set_filter O P fuel xs ys keep = .Ok zs
  | [], _ => ⟨[], by simp only [set_filter]⟩
  | x :: xs, hx => by
    obtain ⟨b, hb⟩ := so_contains hO hD hy (hx x (.head _))
    obtain ⟨zs, hz⟩ := so_filter hO hD (keep := keep) hy (xs := xs) (fun w hw => hx w (.tail _ hw))
    by_cases hk : b = keep
    · exact ⟨x :: zs, by simp only [set_filter, hb, hz, hk, dite_true]⟩
    · exact ⟨zs, by simp only [set_filter, hb, hz, hk, dite_false]⟩

theorem so_map_get {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {k d : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      ∃ r, O.map_get P fuel xs k d = .Ok r
  | [], _ => ⟨d, by rw [hO.map_get]⟩
  | .MapEntry x y :: xs, hx => by
    obtain ⟨b, hb⟩ := hD (hx x y (.head _)) hk
    rw [hO.map_get]
    simp only [hb]
    split
    · exact ⟨_, rfl⟩
    · exact so_map_get hO hD hk (fun a c hm => hx a c (.tail _ hm))

theorem so_map_remove {O : Oracle} {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {k : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      ∃ ys, map_remove O P fuel xs k = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a
  | [], _ => ⟨[], by simp only [map_remove], by simp⟩
  | .MapEntry x y :: xs, hx => by
    obtain ⟨b, hb⟩ := hD (hx x y (.head _)) hk
    obtain ⟨ys, h1, h2⟩ := so_map_remove hD hk (xs := xs) (fun a c hm => hx a c (.tail _ hm))
    rw [map_remove]
    simp only [hb, h1]
    split
    · exact ⟨_, rfl, fun a c hm => hx a c (.tail _ hm)⟩
    · refine ⟨_, rfl, fun a c hm => ?_⟩
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hx _ _ (.head _)
      · exact h2 a c h

theorem so_map_put {O : Oracle} {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {k v : Value} (hk : D k) {xs : List MapEntry} (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → D a) :
    ∃ ys, map_put O P fuel xs k v = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a := by
  obtain ⟨ys, h1, h2⟩ := so_map_remove hD hk hx
  refine ⟨.MapEntry k v :: ys, by simp only [map_put, h1], fun a c hm => ?_⟩
  rcases List.mem_cons.mp hm with h | h
  · cases h; exact hk
  · exact h2 a c h

theorem so_map_without {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {ks : List Value} (hks : ∀ k ∈ ks, D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      ∃ ys, map_without O P fuel xs ks = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a
  | [], _ => ⟨[], by simp only [map_without], by simp⟩
  | .MapEntry x y :: xs, hx => by
    obtain ⟨b, hb⟩ := so_contains hO hD hks (hx x y (.head _))
    obtain ⟨ys, h1, h2⟩ := so_map_without hO hD hks (xs := xs) (fun a c hm => hx a c (.tail _ hm))
    rw [map_without]
    simp only [hb, h1]
    split
    · exact ⟨_, rfl, h2⟩
    · refine ⟨_, rfl, fun a c hm => ?_⟩
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hx _ _ (.head _)
      · exact h2 a c h

theorem so_map_take {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {xs : List MapEntry} {d : Value} (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → D a) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, D k) →
      (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → ∃ zs, map_take O P fuel acc ks xs d = .Ok zs
  | [], acc, _, _ => ⟨acc, by simp only [map_take]⟩
  | k :: ks, acc, hks, hacc => by
    obtain ⟨r, hr⟩ := so_map_get hO hD (d := d) (hks k (.head _)) hx
    obtain ⟨ys, h1, h2⟩ := so_map_put hD (v := r) (hks k (.head _)) hacc
    rw [map_take]
    simp only [hr, h1]
    exact so_map_take hO hD hx (fun w hw => hks w (.tail _ hw)) h2

theorem so_subset {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {ys : List Value} (hy : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → ∃ b, O.subset P fuel xs ys = .Ok b
  | [], _ => ⟨true, by rw [hO.subset]⟩
  | x :: xs, hx => by
    obtain ⟨b, hb⟩ := so_contains hO hD hy (hx x (.head _))
    rw [hO.subset]
    simp only [hb]
    split
    · exact so_subset hO hD hy (fun w hw => hx w (.tail _ hw))
    · exact ⟨_, rfl⟩

theorem insert_all_D {O : Oracle} {P : Program} {fuel : Int} {D : Value → Prop}
    (hins : ∀ xs v, (∀ x ∈ xs, D x) → D v →
      ∃ ys, set_insert O P fuel xs v = .Ok ys ∧ ∀ y ∈ ys, D y) :
    ∀ {vs xs : List Value}, (∀ x ∈ xs, D x) → (∀ v ∈ vs, D v) →
      ∃ ys, set_insert_all O P fuel xs vs = .Ok ys ∧ ∀ y ∈ ys, D y
  | [], xs, hx, _ => ⟨xs, by rw [set_insert_all], hx⟩
  | v :: vs, xs, hx, hv => by
    obtain ⟨ys, h1, h2⟩ := hins xs v hx (hv v List.mem_cons_self)
    obtain ⟨zs, h3, h4⟩ := insert_all_D hins h2 (fun w hw => hv w (List.mem_cons_of_mem _ hw))
    exact ⟨zs, by simp only [set_insert_all, h1, h3], h4⟩

end Inox.Lowered.Compared
