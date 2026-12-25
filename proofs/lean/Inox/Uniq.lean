/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms

@[expose] public section

/-!
# Lists of terms without duplicates, by hashing

`List.eraseDups` compares each element with all those before it, which takes minutes on the thousands of
terms of a large certificate. `List.uniqT`, `List.uniqTs`,
`List.uniqP` and `List.uniqL` are `List.eraseDups`, and compiled to
`uniqH`, which looks each element up in a hash table (`uniqH_eq`).
-/

namespace Inox

open Smtm

variable {α : Type} [BEq α] [Hashable α]

/-- `uniqH`, where the elements `seen` precede, in the reverse order, of which `s` is the table. -/
def uniqGo : List α → List α → Std.HashSet α → List α
  | [], seen, _ => seen.reverse
  | x :: xs, seen, s => if s.contains x then uniqGo xs seen s else uniqGo xs (x :: seen) (s.insert x)

/-- The elements of `xs`, each once, in the order in which they first appear. -/
def uniqH (xs : List α) : List α := uniqGo xs [] ∅

theorem uniqGo_eq [LawfulBEq α] : ∀ (xs seen : List α) (s : Std.HashSet α),
    (∀ x, s.contains x = seen.contains x) →
      uniqGo xs seen s = List.eraseDupsBy.loop (· == ·) xs seen
  | [], _, _, _ => rfl
  | x :: xs, seen, s, h => by
    have hx : seen.any (x == ·) = s.contains x := by rw [h, List.contains_eq_any_beq]
    rw [uniqGo, List.eraseDupsBy.loop, hx]
    cases s.contains x with
    | true => exact uniqGo_eq xs seen s h
    | false =>
      refine uniqGo_eq xs (x :: seen) (s.insert x) fun y => ?_
      rw [Std.HashSet.contains_insert, List.contains_cons, h, BEq.comm]

theorem uniqH_eq [LawfulBEq α] (xs : List α) : uniqH xs = xs.eraseDups :=
  uniqGo_eq xs [] ∅ fun _ => by simp

/-- `uniqH_eq`, for any way to compare the elements. -/
theorem uniqH_eq' {β : Type} (b b' : BEq β) (h : Hashable β) (hb : @LawfulBEq β b) (hb' : @LawfulBEq β b')
    (xs : List β) : @uniqH β b h xs = @List.eraseDups β b' xs := by
  have : b = b' := by
    obtain ⟨b⟩ := b
    obtain ⟨b'⟩ := b'
    congr
    funext x y
    exact Bool.eq_iff_iff.mpr ((@beq_iff_eq β ⟨b⟩ hb x y).trans (@beq_iff_eq β ⟨b'⟩ hb' x y).symm)
  subst this
  exact uniqH_eq xs

/-- The terms `ts`, each once. -/
@[reducible] def _root_.List.uniqT (ts : List SmtTerm) : List SmtTerm := ts.eraseDups
/-- The lists of terms `ts`, each once. -/
@[reducible] def _root_.List.uniqTs (ts : List (List SmtTerm)) : List (List SmtTerm) := ts.eraseDups
/-- The pairs of terms `ts`, each once. -/
@[reducible] def _root_.List.uniqP (ts : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) := ts.eraseDups
/-- The literals `ts`, each once. -/
@[reducible] def _root_.List.uniqL (ts : List (SmtTerm × Bool)) : List (SmtTerm × Bool) := ts.eraseDups

/-- `List.uniqT`, by hashing. -/
def uniqTH (ts : List SmtTerm) : List SmtTerm := @uniqH _ smtBEq _ ts
/-- `List.uniqTs`, by hashing. -/
def uniqTsH (ts : List (List SmtTerm)) : List (List SmtTerm) := @uniqH _ (@List.instBEq _ smtBEq) _ ts
/-- `List.uniqP`, by hashing. -/
def uniqPH (ts : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  @uniqH _ (@instBEqProd _ _ smtBEq smtBEq) _ ts
/-- `List.uniqL`, by hashing. -/
def uniqLH (ts : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  @uniqH _ (@instBEqProd _ _ smtBEq _) _ ts

@[csimp] theorem uniqT_eq : @List.uniqT = @uniqTH := funext fun ts =>
  (uniqH_eq' _ _ _ smtBEq_lawful inferInstance ts).symm
@[csimp] theorem uniqTs_eq : @List.uniqTs = @uniqTsH := funext fun ts =>
  (uniqH_eq' _ _ _ (letI := smtBEq; haveI := smtBEq_lawful; inferInstance) inferInstance ts).symm
@[csimp] theorem uniqP_eq : @List.uniqP = @uniqPH := funext fun ts =>
  (uniqH_eq' _ _ _ (letI := smtBEq; haveI := smtBEq_lawful; inferInstance) inferInstance ts).symm
@[csimp] theorem uniqL_eq : @List.uniqL = @uniqLH := funext fun ts =>
  (uniqH_eq' _ _ _ (letI := smtBEq; haveI := smtBEq_lawful; inferInstance) inferInstance ts).symm

end Inox
