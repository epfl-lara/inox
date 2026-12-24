/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# A let of a conditional whose body is a conditional on the same condition

`SimplifierWithPC.simplifyBindings` rewrites `let x = (if c then a else b) in (if c then a' else
b')` into `if c then (let x = a in a') else (let x = b in b')`. The condition of the body is the
one of the value where `x` is not free in it.
-/

namespace Inox.Steps.LetIte

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- `logic`: a let of a conditional whose body is a conditional on the same condition, which
doesn't mention the variable, is the conditional of the lets of the branches. -/
def letIte (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Let x (.IfExpr c a b) (.IfExpr c2 a2 b2), .IfExpr c' (.Let y a' a2') (.Let z b' b2') =>
    exprEq 1000 c c2 && exprEq 1000 c c' && !occurs_free x c && x == y && x == z &&
      exprEq 1000 a a' && exprEq 1000 b b' && exprEq 1000 a2 a2' && exprEq 1000 b2 b2'
  | _, _ => false

section
variable {As : Asm} {O : Oracle} {P : Program}

theorem letIte_refines (hA : Inox.FLocal.ALocal As) {Fs : List Fact} {t t' : Expr}
    (h : letIte Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold letIte at h
  split at h
  · next x c a b c2 a2 b2 c' y a' a2' z b' b2' =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc2, hc'⟩, hx⟩, rfl⟩, rfl⟩, ha⟩, hb⟩, ha2⟩, hb2⟩ := h
    rw [← exprEq_eq _ _ _ hc2] at hv
    rw [← exprEq_eq _ _ _ hc', ← exprEq_eq _ _ _ ha, ← exprEq_eq _ _ _ hb,
      ← exprEq_eq _ _ _ ha2, ← exprEq_eq _ _ _ hb2]
    cases env with
    | Env tys vars =>
    have hloc : ∀ w, fevalA As noGraph O P fuel (env_bind (.Env tys vars) x w) c =
        fevalA As noGraph O P fuel (.Env tys vars) c := by
      intro w
      have hag : Inox.Local.Agree c (.Binding x w :: vars) vars := by
        intro z hz
        have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz
        show lookup_var (.Binding x w :: vars) z = lookup_var vars z
        rw [lookup_var]
        simp only [hzx, dite_false]
      simp only [env_bind]
      exact (Inox.FLocal.flocal_all hA (sizeOf c + 1)).1 c (Nat.lt_succ_self _) fuel tys _ _ hag
    simp only [fevalA, feval_boolA] at hv ⊢
    cases hcv : fevalA As noGraph O P fuel (.Env tys vars) c with
    | Ok cv =>
      rw [hcv] at hv
      cases cv
      case BoolV bc =>
        simp only at hv ⊢
        cases bc
        · simp only [Bool.false_eq_true, dite_false] at hv ⊢
          split at hv
          · next w hw =>
            simp only [hloc, hcv, Bool.false_eq_true, dite_false] at hv
            exact hv
          · cases hv
          · cases hv
        · simp only [dite_true] at hv ⊢
          split at hv
          · next w hw =>
            simp only [hloc, hcv, dite_true] at hv
            exact hv
          · cases hv
          · cases hv
      all_goals simp at hv
    | Stuck => rw [hcv] at hv; simp at hv
    | OutOfFuel => rw [hcv] at hv; simp at hv
  · cases h

end

end Inox.Steps.LetIte
