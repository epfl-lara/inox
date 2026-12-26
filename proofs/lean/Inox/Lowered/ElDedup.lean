/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CloKinds
public import Inox.Quotient.ValueEq
public import Inox.ContainsFunction
import all Inox.Semantics

@[expose] public section

/-!
# Sets of the input whose elements are apart

A set of the input built element by element from one of the query, where the elements are related by a
relation that the equality of the semantics follows (`ElRel`), may hold two elements that the program finds
equal: two elements of the query with the same normal form, or two values of a quotient whose
representations are equivalent. Leaving out all but one of the elements with the same normal form of what
they are lowered to keeps the relation of the sets, and the program then finds all the elements different
(`ElRel.dedup`), where it compares them with enough fuel. So the set is one that the semantics admits, which
the typing of a set asks for.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (Veq)

/-- A list without the repeats of `κ`: each of its members has a value of `κ` of its own, and each of `xs`
has the value of `κ` of one of them. -/
theorem exists_dedupBy {α β : Type} (κ : α → β) :
    ∀ xs : List α, ∃ ys : List α, ys.Sublist xs ∧ (ys.map κ).Nodup ∧ ∀ x ∈ xs, ∃ y ∈ ys, κ y = κ x
  | [] => ⟨[], .slnil, .nil, fun _ h => by cases h⟩
  | x :: xs => by
    classical
    obtain ⟨ys, h1, h2, h3⟩ := exists_dedupBy κ xs
    by_cases hx : ∃ y ∈ ys, κ y = κ x
    · refine ⟨ys, h1.cons x, h2, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact h3 z hz
    · refine ⟨x :: ys, h1.cons_cons x, ?_, fun z hz => ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hx ?_, h2⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
        exact ⟨y, hy, e⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨_, .head _, rfl⟩
        · obtain ⟨y, hy, e⟩ := h3 z hz
          exact ⟨y, .tail _ hy, e⟩

/-- Finitely many results that each hold from some fuel on hold together from some fuel on. -/
theorem ev_all {α : Type} {F : α → Int → Prop} :
    ∀ l : List α, (∀ p ∈ l, ∃ N : Int, ∀ m, N ≤ m → F p m) → ∃ N : Int, ∀ p ∈ l, ∀ m, N ≤ m → F p m
  | [], _ => ⟨0, fun _ h => by cases h⟩
  | p :: l, h => by
    obtain ⟨N, hN⟩ := h p (.head _)
    obtain ⟨M, hM⟩ := ev_all l fun q hq => h q (.tail _ hq)
    refine ⟨max N M, fun q hq m hm => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hN m (Int.le_trans (Int.le_max_left _ _) hm)
    · exact hM q hq m (Int.le_trans (Int.le_max_right _ _) hm)

variable {O : Oracle} {Ps P : Program} {R : Value → Value → Prop}

/-- The program finds the values of a list different where it compares them by a key `κ` that they
have each once. -/
theorem distinct_of_eqK (hO : O.Sound) {fuel : Int} {β : Type} [DecidableEq β] {κ : Value → β} :
    ∀ {xs : List Value}, (∀ a ∈ xs, contains_function a = false) →
      (∀ a ∈ xs, ∀ b ∈ xs, O.value_eq Ps fuel a b = .Ok (decide (κ a = κ b))) →
      distinct_values O Ps fuel xs = .Ok (decide ((xs.map κ).Nodup))
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hnc, h => by
    have hc : ∀ (ys : List Value), (∀ y ∈ ys, y ∈ xs) →
        O.set_contains Ps fuel ys x = .Ok (decide (∃ y ∈ ys, κ y = κ x)) := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains]; simp
      | cons y ys ih =>
        rw [hO.set_contains]
        simp only [h y (.tail _ (hys y (.head _))) x (.head _)]
        by_cases hy : κ y = κ x
        · have : ∃ z ∈ y :: ys, κ z = κ x := ⟨y, by simp, hy⟩
          simp [hy]
        · simp only [hy, decide_false, Bool.false_eq_true, dite_false]
          rw [ih (fun z hz => hys z (.tail _ hz))]
          simp [hy]
    simp only [distinct_values, hnc x (.head _), Bool.false_eq_true, dite_false,
      without_functions_eq (fun a ha => hnc a (.tail _ ha)), hc xs (fun _ h => h),
      distinct_of_eqK hO (fun a ha => hnc a (.tail _ ha))
        (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)), List.map_cons,
      List.nodup_cons, List.mem_map]
    by_cases hx : ∃ y ∈ xs, κ y = κ x
    · simp [hx]
    · simp [hx]

/-- **A set related to one of the query has a part related to it whose elements the program finds
different**: one element for each normal form of what they are lowered to. -/
theorem ElRel.dedup (hO : O.Sound) (hR : ElRel O Ps P R) {xs xs' : List Value} (hx : Pm R xs xs')
    (hc : ∀ x ∈ xs, contains_function x = false)
    (ht : ∀ a ∈ xs, ∀ b ∈ xs, ∃ r, Veq O Ps a b r) :
    ∃ ys, ys.Sublist xs ∧ ys.Nodup ∧ Pm R ys xs' ∧ ∃ n, distinct_values O Ps n ys = .Ok true := by
  classical
  let img : Value → Value := fun x => if h : ∃ x' ∈ xs', R x x' then h.choose else x
  have himg : ∀ x ∈ xs, img x ∈ xs' ∧ R x (img x) := fun x hm => by
    have h := hx.1 x hm
    simp only [img, dite_eq_left h]
    exact h.choose_spec
  let κ : Value → Value := fun x => canonD (img x)
  obtain ⟨ys, h1, h2, h3⟩ := exists_dedupBy κ xs
  have hm : ∀ y ∈ ys, y ∈ xs := fun y hy => h1.subset hy
  have hself : ∀ x ∈ xs, ∀ x', R x x' → canonD x' = κ x := fun x hx x' r => by
    obtain ⟨r0, N, hN⟩ := ht x hx x hx
    have e := hR.eq r (himg x hx).2 (hN N (Int.le_refl _))
    have e' := hR.eq (himg x hx).2 (himg x hx).2 (hN N (Int.le_refl _))
    simp only [decide_true] at e'
    subst e'
    exact of_decide_eq_true e.symm
  refine ⟨ys, h1, List.Nodup.of_map κ h2, ⟨fun y hy => ⟨img y, (himg y (hm y hy)).1, (himg y (hm y hy)).2⟩,
    fun x' hx' => ?_⟩, ?_⟩
  · obtain ⟨x, hx, r⟩ := hx.2 x' hx'
    obtain ⟨y, hy, e⟩ := h3 x hx
    refine ⟨y, hy, hR.right (himg y (hm y hy)).2 r ?_⟩
    exact e.trans (hself x hx x' r).symm
  · have hev : ∀ p ∈ ys.flatMap (fun a => ys.map (a, ·)), ∃ N : Int, ∀ m, N ≤ m →
        O.value_eq Ps m p.1 p.2 = .Ok (decide (κ p.1 = κ p.2)) := by
      intro p hp
      obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
      obtain ⟨r, N, hN⟩ := ht a (hm a ha) b (hm b hb)
      refine ⟨N, fun m hm' => ?_⟩
      have e := hN m hm'
      exact e.trans (by rw [hR.eq (himg a (hm a ha)).2 (himg b (hm b hb)).2 e])
    obtain ⟨N, hN⟩ := ev_all _ hev
    refine ⟨N, ?_⟩
    rw [distinct_of_eqK hO (κ := κ) (fun a ha => hc a (hm a ha)) fun a ha b hb =>
      hN (a, b) (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩) N (Int.le_refl _)]
    simpa using h2

end Inox.Lowered
