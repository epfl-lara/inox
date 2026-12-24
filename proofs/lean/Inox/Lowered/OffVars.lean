/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprIds
import all Inox.Semantics
import all Inox.ExprIds

@[expose] public section

/-!
# Variables that don't occur in expressions

The lowering names the values that it evaluates before others, in the order of the input, by
variables that aren't free in what it lowered.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The length of the longest of the names `l`. -/
def maxLen : List Id → Nat
  | [] => 0
  | x :: l => max x.length (maxLen l)

theorem le_maxLen {x : Id} : ∀ {l : List Id}, x ∈ l → x.length ≤ maxLen l
  | y :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_maxLen h) (Nat.le_max_right _ _)

/-- `n` distinct names that are longer than those of `l`. -/
def offNames (l : List Id) : Nat → List Id
  | 0 => []
  | n + 1 => String.ofList (List.replicate (maxLen l + n + 1) '_') :: offNames l n

@[simp] theorem offNames_length (l : List Id) : ∀ n, (offNames l n).length = n
  | 0 => rfl
  | n + 1 => by simp [offNames, offNames_length l n]

theorem offNames_mem {l : List Id} {x : Id} : ∀ {n : Nat}, x ∈ offNames l n →
    maxLen l < x.length ∧ x.length ≤ maxLen l + n
  | n + 1, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [String.length_ofList, List.length_replicate]; omega
    · have := offNames_mem h; omega

theorem offNames_nodup (l : List Id) : ∀ n, (offNames l n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨fun h => ?_, offNames_nodup l n⟩
    have := offNames_mem h
    simp only [String.length_ofList, List.length_replicate] at this
    omega

theorem offNames_off {l : List Id} {n : Nat} {x : Id} (h : x ∈ offNames l n) : x ∉ l := fun hl => by
  have := offNames_mem h; have := le_maxLen hl; omega

/-- `n` distinct variables that aren't free in `es`. -/
def offVars (es : List Expr) (n : Nat) : List Id := offNames (Inox.Rules.exprsIds es) n

theorem offVars_length (es : List Expr) (n : Nat) : (offVars es n).length = n := offNames_length _ n

theorem offVars_nodup (es : List Expr) (n : Nat) : (offVars es n).Nodup := offNames_nodup _ n

theorem offVars_free {es : List Expr} {n : Nat} {x : Id} (h : x ∈ offVars es n) :
    occurs_free_exprs x es = false := by
  cases hx : occurs_free_exprs x es
  · rfl
  · exact absurd (Inox.Rules.occurs_free_exprs_mem_exprsIds x es hx) (offNames_off h)

/-- A variable that isn't free in `e`. -/
def offVar (e : Expr) : Id := String.ofList (List.replicate (maxLen (Inox.Rules.exprIds e) + 1) '_')

theorem offVar_free (e : Expr) : occurs_free (offVar e) e = false := by
  cases hx : occurs_free (offVar e) e
  · rfl
  · have h := le_maxLen (Inox.Rules.occurs_free_mem_exprIds _ e hx)
    simp only [offVar, String.length_ofList, List.length_replicate] at h
    omega

end Inox.Lowered
