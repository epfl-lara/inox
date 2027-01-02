/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ValueParts
public import Inox.Joined.NoAsm
import all Inox.Semantics

@[expose] public section

/-!
# Parts without propositions assume nothing

An expression of parts without propositions, whose calls and constructions are of safe names, without uninterpreted calls, and
whose lambdas have safe bodies, is of `noAsm` (`partsOk_noAsm`).
-/

namespace Inox.Joined
open Inox.Semantics

open Lean Elab Tactic Meta in
/-- Splits the conjunctions of the hypotheses. -/
local elab "split_hyps" : tactic => do
  for _ in [0:6] do
    withMainContext do
      for ldecl in (← getLCtx) do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if ty.isAppOfArity ``And 2 then
          let fv ← Term.exprToSyntax (mkFVar ldecl.fvarId)
          try evalTactic (← `(tactic| obtain ⟨_, _⟩ := $fv)) catch _ => pure ()

section
variable {Q : Parts} {tc : List (Id × Ty) → Expr → Option Ty} {S : Safe}
  (ha : ∀ Γ p, Q.asm Γ p = false) (hu : Q.unint = false) (hc : ∀ g, Q.call g = true → S.fn g = true)
  (hct : ∀ c, Q.ctor c = true → S.ct c = true) (hl : ∀ Γ ps b, Q.lam Γ ps b = true → noAsm S b = true)
include ha hu hc hct hl

theorem partsOk_noAsm_aux : ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ Γ, partsOk Q tc Γ e = true →
    noAsm S e = true
  | 0, _, h, _, _ => by omega
  | s + 1, e, hs, Γ, h => by
    have ih : ∀ a : Expr, sizeOf a < s → ∀ Γ, partsOk Q tc Γ a = true → noAsm S a = true :=
      partsOk_noAsm_aux s
    have ihL : ∀ es : List Expr, sizeOf es < s → ∀ Γ, partsOkL Q tc Γ es = true →
        noAsmL S es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es h =>
        intro hs Γ he
        simp only [List.cons.sizeOf_spec] at hs
        simp only [partsOkL, Bool.and_eq_true] at he
        simp only [noAsmL, ih a (by omega) Γ he.1, h (by omega) Γ he.2, Bool.and_self]
    have ihE : ∀ es : List ExprPair, sizeOf es < s → ∀ Γ, partsOkE Q tc Γ es = true →
        noAsmE S es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es h =>
        intro hs Γ he
        obtain ⟨c, d⟩ := a
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        simp only [partsOkE, Bool.and_eq_true] at he
        simp only [noAsmE, ih c (by omega) Γ he.1.1, ih d (by omega) Γ he.1.2, h (by omega) Γ he.2,
          Bool.and_self]
    cases e
    case Let y v b =>
      simp at hs
      simp only [partsOk, Bool.and_eq_true] at h
      obtain ⟨hv, hb⟩ := h
      simp only [noAsm, ih v (by omega) Γ hv, Bool.true_and]
      split at hb
      · exact ih b (by omega) _ hb
      · rw [hu, Bool.false_or] at hb; exact ih b (by omega) _ hb
    all_goals simp at hs
    all_goals simp only [partsOk, noAsm, ha, hu, Bool.false_and, Bool.and_eq_true] at h ⊢
    all_goals split_hyps
    all_goals repeat' apply And.intro
    all_goals first
      | (exfalso; simp_all; done)
      | exact ih _ (by omega) _ (by assumption)
      | exact ihL _ (by omega) _ (by assumption)
      | exact ihE _ (by omega) _ (by assumption)
      | exact hc _ (by assumption)
      | exact hct _ (by assumption)
      | exact hl _ _ _ (by assumption)

/-- An expression of parts without propositions, of safe calls, constructions and lambdas, assumes
nothing. -/
theorem partsOk_noAsm {Γ : List (Id × Ty)} {e : Expr} (h : partsOk Q tc Γ e = true) :
    noAsm S e = true :=
  partsOk_noAsm_aux ha hu hc hct hl _ e (Nat.lt_succ_self _) Γ h

end

end Inox.Joined
