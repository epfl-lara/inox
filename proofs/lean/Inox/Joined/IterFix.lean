/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Init.Data.List.Lemmas

@[expose] public section

/-!
# Rounds that stop where nothing changes

The sorts and the functions that a check takes are often the greatest set that a condition holds of
given the set, computed by as many rounds as there are sorts. Nearly always the first rounds find
it: `iterFix` is the same rounds (`iterFix_eq`), but stops where a round changes nothing. The definitions
stay as they are, and the compiler takes `iterFix` in their place (`@[csimp]`).
-/

namespace Inox.Joined

/-- `k` rounds of `step` from `a`, but for those after one that changes nothing, as `same` says. -/
def iterFix {α : Type} (step : α → α) (same : α → α → Bool) : Nat → α → α
  | 0, a => a
  | k + 1, a =>
    let b := step a
    if same b a then a else iterFix step same k b

/-- `iterFix` is the rounds `g` of `step`. -/
theorem iterFix_eq {α : Type} {step : α → α} {same : α → α → Bool} {g : Nat → α → α}
    (h0 : ∀ a, g 0 a = a) (hs : ∀ k a, g (k + 1) a = g k (step a))
    (hf : ∀ a, same (step a) a = true → step a = a) : ∀ k a, g k a = iterFix step same k a := by
  have fixed : ∀ k a, step a = a → g k a = a := by
    intro k
    induction k with
    | zero => exact fun a _ => h0 a
    | succ k ih => intro a ha; rw [hs, ha, ih a ha]
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro a
    simp only [iterFix]
    split
    · next h => exact fixed _ a (hf a h)
    · rw [hs, ih]

/-- `k` rounds that remove the elements that `ok` doesn't hold of given those that are left, but
for those after one that removes none. -/
@[inline] def filterIter {α : Type} (ok : List α → α → Bool) (k : Nat) (S : List α) : List α :=
  iterFix (fun S => S.filter (ok S)) (fun S' S => S'.length == S.length) k S

/-- `filterIter` is the rounds `g` that remove the elements that `ok` doesn't hold of. -/
theorem filterIter_eq {α : Type} {ok : List α → α → Bool} {g : Nat → List α → List α}
    (h0 : ∀ S, g 0 S = S) (hs : ∀ k S, g (k + 1) S = g k (S.filter (ok S))) (k : Nat) (S : List α) :
    g k S = filterIter ok k S :=
  iterFix_eq h0 hs (fun _ h => List.filter_eq_self.2
    (List.length_filter_eq_length_iff.1 (beq_iff_eq.1 h))) k S

end Inox.Joined
