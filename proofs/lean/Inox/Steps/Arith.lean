/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Simplified

/-!
# Steps of the rule `arith`

An equality of a variable with itself is `true` where the facts say that its value is primitive
(`primRefl`), such as the parameter of a quantifier over integers: the semantics compares
primitive values by identity (`value_eq_refl`). `Simplified.reflCheck` takes the variables that
the facts type, of types without functions; this check takes those of the facts of parameters.
-/

namespace Inox.Steps.Arith

open Inox.Semantics Inox.Simplified

/-- Whether the facts say that the value of `x` is primitive. -/
def primVar (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun | .prim y => y == x | _ => false

/-- `arith` of `x = x` into `true`, where the value of `x` is primitive. -/
def primRefl (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Equals (.Variable x) (.Variable y) => x == y && primVar Fs x && isTrue t'
  | _ => false

theorem primRefl_refines {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : primRefl Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v hF hv
  unfold primRefl at h
  split at h
  · next x y =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hp⟩, ht⟩ := h
    obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hp
    cases f with
    | prim z =>
      simp only [beq_iff_eq] at hm
      subst hm
      obtain ⟨w, hw, hpw⟩ := hF _ hf
      obtain ⟨a, b, s, ha, hb, hs, rfl⟩ := eval_equals_ok hv
      simp only [fevalA, hw] at ha hb
      cases ha; cases hb
      rw [value_eq_refl hO P hpw] at hs
      cases hs
      rw [isTrue_eq ht]; simp [fevalA]
    | _ => simp at hm
  · cases h

end Inox.Steps.Arith
