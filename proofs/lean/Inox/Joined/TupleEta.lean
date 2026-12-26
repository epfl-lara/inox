/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.Semantics

@[expose] public section

/-!
# The tuple of the components of a tuple

`SimplifierWithPC.simplifyData` rewrites `(e._1, ..., e._n)` into `e` where `e` is of a tuple type
of `n` components, whatever `e` is. Where every value of `e` is a tuple of `n` components, the two
evaluate alike, with any fuel: the components evaluate `e` with the same fuel, and select its
components in order (`tupleOfSels_eval`). The typed steps get the shape of the values of `e` from
its type (`Joined.StepCtx`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified

/-- `es` selects the components of `e` from the position `i` on, in order. -/
def selsAt (e : Expr) (i : Int) : List Expr → Bool
  | [] => true
  | a :: as => Inox.Lowered.exprEq 1000 a (.TupleSelect e i) && selsAt e (i + 1) as

/-- `tuple`: the tuple of the components of `t'`, of at least one component, where `n` is the
number of components of the values of `t'`. -/
def tupleOfSels (n : Nat) (t t' : Expr) : Bool :=
  match t with
  | .Tuple es => !es.isEmpty && es.length == n && selsAt t' 1 es
  | _ => false

section
variable {O : Oracle} {P : Program} {g : Bool} {m : Int} {env : Env}

theorem selsAt_eval {e : Expr} {W : List Value}
    (he : eval O P g m env e = .Ok (.TupleV W)) :
    ∀ (es : List Expr) (k : Nat), selsAt e ((k : Int) + 1) es = true →
      es.length = (W.drop k).length → eval_list O P g m env es = .Ok (W.drop k)
  | [], k, _, hn => by
    rw [eval_list]
    simp only [List.length_nil] at hn
    rw [List.eq_nil_of_length_eq_zero hn.symm]
  | a :: as, k, hs, hn => by
    simp only [selsAt, Bool.and_eq_true] at hs
    obtain ⟨ha, hs⟩ := hs
    rw [Inox.Lowered.exprEq_eq _ _ _ ha]
    cases hW : W.drop k with
    | nil => rw [hW] at hn; simp at hn
    | cons w rest =>
      rw [hW] at hn
      have hd : W.drop (k + 1) = rest := by rw [← List.drop_drop, hW]; rfl
      have ih := selsAt_eval he as (k + 1)
        (by rw [show ((k + 1 : Nat) : Int) + 1 = (k : Int) + 1 + 1 by omega]; exact hs)
        (by rw [hd]; simpa using hn)
      rw [hd] at ih
      rw [eval_list, eval, he]
      simp only [nth_drop hW, ih]

/-- The tuple of the components of `e`, which has tuples of `n` components where it has values,
evaluates as `e` does. -/
theorem tupleOfSels_eval {n : Nat} {t e : Expr} (h : tupleOfSels n t e = true)
    (hW : ∀ v, eval O P g m env e = .Ok v → ∃ W, v = .TupleV W ∧ W.length = n) :
    eval O P g m env t = eval O P g m env e := by
  unfold tupleOfSels at h
  split at h
  · next es =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
      beq_iff_eq] at h
    obtain ⟨⟨hne, hl⟩, hs⟩ := h
    cases hv : eval O P g m env e with
    | Ok v =>
      obtain ⟨W, rfl, hWl⟩ := hW v hv
      have := selsAt_eval hv es 0 (by simpa using hs) (by simp [hl, hWl])
      rw [eval, this]
      simp
    | Stuck =>
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [selsAt, Bool.and_eq_true] at hs
      rw [Inox.Lowered.exprEq_eq _ _ _ hs.1, eval, eval_list, eval, hv]
    | OutOfFuel =>
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [selsAt, Bool.and_eq_true] at hs
      rw [Inox.Lowered.exprEq_eq _ _ _ hs.1, eval, eval_list, eval, hv]
  · cases h

end

end Inox.Joined
