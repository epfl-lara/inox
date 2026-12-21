/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypingOf
import Inox.Bridge.SetBinders

/-!
# Typing symbols of sets

A typing symbol of the query whose parameter is a set of primitive values is a guard of the
model (`GuardOk`) whatever type of sets of the input it is the typing of: every SMT value of its
sort is that of a set without duplicates (`dedupTr`), which the program of the query types at
that sort (`set_guard`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The list `xs` without the values whose SMT values come earlier. -/
noncomputable def dedupTr {β : Type} (f : Value → β) : List Value → List Value
  | [] => []
  | x :: xs => open Classical in x :: (dedupTr f xs).filter (fun y => !decide (f y = f x))

theorem dedupTr_sub {β : Type} (f : Value → β) :
    ∀ {xs : List Value} {y : Value}, y ∈ dedupTr f xs → y ∈ xs
  | [], _, h => by simp [dedupTr] at h
  | x :: xs, y, h => by
    simp only [dedupTr, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · exact .head _
    · exact .tail _ (dedupTr_sub f h)

theorem dedupTr_cover {β : Type} (f : Value → β) :
    ∀ {xs : List Value} {x : Value}, x ∈ xs → ∃ y ∈ dedupTr f xs, f y = f x
  | x :: xs, z, h => by
    classical
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨z, by simp [dedupTr], rfl⟩
    · by_cases hz : f z = f x
      · exact ⟨x, by simp [dedupTr], hz.symm⟩
      · obtain ⟨y, hy, he⟩ := dedupTr_cover f h
        refine ⟨y, ?_, he⟩
        simp only [dedupTr, List.mem_cons, List.mem_filter]
        exact .inr ⟨hy, by simp [he, hz]⟩

theorem dedupTr_nodup {β : Type} (f : Value → β) :
    ∀ xs : List Value, ((dedupTr f xs).map f).Nodup
  | [] => by simp [dedupTr]
  | x :: xs => by
    classical
    simp only [dedupTr, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨-, hy⟩, he⟩
      simp [he] at hy
    · exact (dedupTr_nodup f xs).sublist (List.Sublist.map _ List.filter_sublist)

variable [FunTyping] [FunCodes]

/-- The SMT values of a sort of sets of primitive values are those of sets of distinct values,
which the program `P` types at the sort in every environment. -/
theorem set_guard {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {D : List Data}
    (hD : DataOk D) (hPD : ProgData D P) {E : Ty} (hE : QPrimTy E) {w : Value}
    (hw : HasV D w (.SetType E)) :
    ∃ u, trV D u = trV D w ∧ HasV D u (.SetType E) ∧ ∀ env', O.has_type P env' u (.SetType E) = true := by
  classical
  obtain ⟨B, xs, rfl, hB, hF, hxs⟩ := hasV_set hw
  have hSE : SetEl D E := by
    simp only [HasV] at hw
    exact hw.2.1.2
  have hEe : erase E = E := erase_frag hF
  let ys := dedupTr (trV D) xs
  have hys : ∀ y ∈ ys, HasV D y E := fun y hy => hxs y (dedupTr_sub _ hy)
  refine ⟨.SetV E ys, ?_, hasV_set_of hF hSE hys, fun env' => ?_⟩
  · have h1 : trV D (.SetV B xs) = trV D (.SetV E xs) := by simp only [trV, hB, hEe]
    rw [h1]
    refine (trV_set_eq hD hF hys hxs).mpr fun s => ?_
    simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, dedupTr_sub _ hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := dedupTr_cover (trV D) hx
      exact ⟨y, hy, he⟩
  · have hEq : EqTy D E := by
      rcases hE with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl <;> exact ⟨trivial, .inl trivial⟩
    refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨E, ys, rfl, ?_, fun y hy =>
      has_type_of_hasV_prim hO hE (hys y hy) env', 0, ?_⟩
    · rcases hE with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl <;> rw [hO.resolve]
    · rw [distinct_of_eq hO (κ := trV D) (fun a ha => no_closure_hasV hEq (hys a ha)) fun a ha b hb =>
        value_eq_hasV hD hO P hPD hEq (hys a ha) (hys b hb)]
      simpa using dedupTr_nodup (trV D) xs

end Inox.Joined
