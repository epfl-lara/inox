/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PredLink
public import Inox.ExprEq
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Bodies that never fail

The body of a lemma assumes what it proves and gives it, as in `let holds = v in passume holds holds`: it
holds or is stuck, but it isn't false (`neverFails_sound`). So nothing is asked of what such a body is
lowered to where it fails.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

/-- Whether the proposition `e` is one that is never false: the literal `true`, an assumption that gives
what it assumes, and what gives one of these under assumptions, in bindings and in both branches of a
conditional. -/
def neverFails : Expr → Bool
  | .BooleanLiteral b => b
  | .PropAssume p c => Inox.Input.exprEq p c || neverFails c
  | .Assume _ c => neverFails c
  | .Let _ _ c => neverFails c
  | .IfExpr _ a b => neverFails a && neverFails b
  | _ => false

variable {G : Graph} {O : Oracle} {P : Program}

/-- Where the value of an expression, that isn't a proposition, holds or fails as that of another one in
the environment `env'`, so does that expression. -/
theorem ftruth_of_value (hO : O.Sound) {n : Int} {env env' : Env} {e c : Expr} {r : Bool}
    (hf : propForm e = false)
    (hv : ∀ u, feval G O P n env e = .Ok u → feval G O P n env' c = .Ok u)
    (h : ftruth G O P n env e = .Ok r) : ftruth G O P n env' c = .Ok r := by
  rw [ftruthA_leaf _ _ _ _ _ _ hf] at h
  cases hu : feval G O P n env e with
  | Stuck => rw [hu] at h; cases h
  | OutOfFuel => rw [hu] at h; cases h
  | Ok u =>
    have hc := hv u hu
    rw [hu] at h
    cases hp : propForm c
    · rw [ftruthA_leaf _ _ _ _ _ _ hp, hc]; exact h
    · rw [feval_propForm hp] at hc
      cases hc
      simp only [leafT] at h
      by_cases hn : n ≤ 0
      · simp only [hn, ↓reduceIte] at h; cases h
      simp only [hn, hp, ↓reduceIte] at h
      rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at h
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) c _).ok h

/-- **A proposition of `neverFails` is never false.** -/
theorem neverFails_sound (hO : O.Sound) : ∀ {e : Expr}, neverFails e = true → ∀ {n : Int} {env : Env},
    ftruth G O P n env e ≠ .Ok false := by
  intro e
  induction e using neverFails.induct with
  | case1 b =>
    intro h n env hf
    simp only [neverFails] at h
    subst h
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hf
    cases hf
  | case2 p c ih =>
    intro h n env hf
    obtain ⟨has, hc⟩ := ftruthA_propAssume_inv hO Inox.FLocal.asmC_local hf
    simp only [neverFails, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain rfl := Inox.Input.exprEq_eq h
      obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).1 has
      have h1 := (ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_left m n) p env).ok hm
      have h2 := (ftruth_mono_allA hO (Asm.Le.refl _) (Int.le_max_right m n) p env).ok hc
      rw [h1] at h2; cases h2
    · exact ih h hc
  | case3 p c ih =>
    intro h n env hf
    refine ih h (ftruth_of_value hO (env' := env) rfl (fun u hu => ?_) hf)
    rw [fevalA] at hu
    split at hu
    · split at hu
      · exact hu
      · cases hu
    · cases hu
    · cases hu
  | case4 x v c ih =>
    intro h n env hf
    cases hv : feval G O P n env v with
    | Ok w =>
      refine ih h (ftruth_of_value hO (env' := env_bind env x w) rfl (fun u hu => ?_) hf)
      rw [fevalA, hv] at hu
      exact hu
    | Stuck => rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, hv] at hf; cases hf
    | OutOfFuel => rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, hv] at hf; cases hf
  | case5 c a b iha ihb =>
    intro h n env hf
    simp only [neverFails, Bool.and_eq_true] at h
    cases hc : feval_boolA (asmC G O P) G O P n env c with
    | Ok t =>
      cases t
      · refine ihb h.2 (ftruth_of_value hO (env' := env) rfl (fun u hu => ?_) hf)
        rw [fevalA, hc] at hu
        simpa using hu
      · refine iha h.1 (ftruth_of_value hO (env' := env) rfl (fun u hu => ?_) hf)
        rw [fevalA, hc] at hu
        simpa using hu
    | Stuck => rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, hc] at hf; cases hf
    | OutOfFuel => rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, hc] at hf; cases hf
  | case6 e h1 h2 h3 h4 h5 =>
    intro h
    cases e <;> simp_all [neverFails]

end Inox.Joined
