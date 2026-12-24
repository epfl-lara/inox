/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# Membership and inclusion in terms of the comparisons of the elements

What the results of `set_contains` and `subset` say of the comparisons of the elements, whether or
not the equality compares all of them.
-/

namespace Inox

open Inox.Semantics
open Classical

variable {O : Oracle} {P : Program} {n : Int} (hO : O.SoundRest)
include hO

/-- What membership says of the comparisons with the elements. -/
theorem contains_inv {v : Value} : ∀ {xs : List Value} {r : Bool}, O.set_contains P n xs v = .Ok r →
    (r = true → ∃ x ∈ xs, O.value_eq P n x v = .Ok true) ∧
      (r = false → ∀ x ∈ xs, O.value_eq P n x v = .Ok false)
  | [], r, h => by rw [hO.set_contains] at h; cases h; simp
  | x :: xs, r, h => by
    rw [hO.set_contains] at h; dsimp only at h
    split at h
    · rename_i b hb
      by_cases hbt : b = true
      · subst hbt
        rw [dite_eq_left rfl] at h; cases h
        exact ⟨fun _ => ⟨x, .head _, hb⟩, fun h => by cases h⟩
      · rw [dite_eq_right hbt] at h
        obtain ⟨h1, h2⟩ := contains_inv h
        refine ⟨fun hr => ?_, fun hr y hy => ?_⟩
        · obtain ⟨y, hy, h⟩ := h1 hr; exact ⟨y, .tail _ hy, h⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · rw [hb, Bool.eq_false_iff.mpr hbt]
          · exact h2 hr y hy
    · cases h
    · cases h

/-- What inclusion says of the elements: all are in the other set, or one isn't. -/
theorem subset_cases {ys : List Value} : ∀ {xs : List Value} {r : Bool}, O.subset P n xs ys = .Ok r →
    r = true ∧ (∀ x ∈ xs, O.set_contains P n ys x = .Ok true) ∨
      r = false ∧ ∃ x ∈ xs, O.set_contains P n ys x = .Ok false
  | [], r, h => by rw [hO.subset] at h; cases h; simp
  | x :: xs, r, h => by
    rw [hO.subset] at h; dsimp only at h
    split at h
    · rename_i b hb
      by_cases hbt : b = true
      · subst hbt
        rw [dite_eq_left rfl] at h
        rcases subset_cases h with ⟨hr, h⟩ | ⟨hr, y, hy, h⟩
        · exact .inl ⟨hr, List.forall_mem_cons.mpr ⟨hb, h⟩⟩
        · exact .inr ⟨hr, y, .tail _ hy, h⟩
      · rw [dite_eq_right hbt] at h; cases h
        exact .inr ⟨rfl, x, .head _, by rw [hb, Bool.eq_false_iff.mpr hbt]⟩
    · cases h
    · cases h

/-- Inclusion has a result where the membership of every element has one. -/
theorem subset_of_ok {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ b, O.set_contains P n ys x = .Ok b) →
      O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, O.set_contains P n ys x = .Ok true))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    obtain ⟨⟨b, hb⟩, h⟩ := List.forall_mem_cons.mp h
    rw [hO.subset]; dsimp only
    cases b <;> simp [hb, subset_of_ok h]

omit hO in
/-- Keeping the elements of a set that are, or are not, in another. -/
theorem set_filter_iff {ys : List Value} {keep : Bool} : ∀ {xs r : List Value},
    set_filter O P n xs ys keep = .Ok r ↔ (∀ x ∈ xs, ∃ b, O.set_contains P n ys x = .Ok b) ∧
      r = xs.filter fun x => decide (O.set_contains P n ys x = .Ok keep)
  | [], r => by rw [set_filter]; simp [eq_comm]
  | x :: xs, r => by
    rw [set_filter]
    cases hc : O.set_contains P n ys x with
    | Ok b =>
      cases hf : set_filter O P n xs ys keep with
      | Ok zs =>
        obtain ⟨h1, h2⟩ := set_filter_iff.mp hf
        by_cases hb : b = keep
        · subst hb h2
          rw [List.filter_cons_of_pos (by simp [hc])]
          dsimp only; rw [dite_eq_left rfl, Result.Ok.injEq]
          exact ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨⟨_, hc⟩, h1⟩, h.symm⟩, fun h => h.2.symm⟩
        · subst h2
          rw [List.filter_cons_of_neg (by simp [hc, hb])]
          dsimp only; rw [dite_eq_right hb, Result.Ok.injEq]
          exact ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨⟨_, hc⟩, h1⟩, h.symm⟩, fun h => h.2.symm⟩
      | Stuck | OutOfFuel =>
        simp only [reduceCtorEq, List.forall_mem_cons, false_iff, not_and]
        intro h _
        rw [set_filter_iff.mpr ⟨h.2, rfl⟩] at hf; cases hf
    | Stuck | OutOfFuel => simp [hc]

end Inox
