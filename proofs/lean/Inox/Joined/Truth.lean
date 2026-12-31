/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The truth of the parts of a proposition

What the truth of a proposition that the evaluator decides (`ftruth`) says of its parts.
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## The truth of propositions under assumptions, bindings and conditionals

`ftruth` reads an assumption, a binding or a conditional of the evaluator (`Assume`, `Let`,
`IfExpr`) and an assumption of a proposition (`PropAssume`) as leaves (`ftruthA_leaf`): it
evaluates them, and a proposition that one evaluates to is read in what it captures, with one unit
of fuel less. These lemmas give the truth of such a form as that of the part it reads, in the
environment and at the fuel of the form. -/

section Truth
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- Where an expression that `ftruth` reads as a leaf evaluates as `b` does in `env'`, it holds or
fails as `b` does there: a proposition that they evaluate to is read in what it captures, which
`b` reads as `env'` does (`ALocal`), with less fuel than `b` has (`ftruth_mono_allA`). -/
theorem ftruth_of_leaf (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env env' : Env}
    {e b : Expr} {r : Bool} (he : Inox.FMono.propForm e = false)
    (hv : fevalA A G O P f env e = fevalA A G O P f env' b)
    (h : ftruthA A G O P f env e = .Ok r) : ftruthA A G O P f env' b = .Ok r := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he, hv] at h
  cases hb : Inox.FMono.propForm b
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hb]; exact h
  · rw [Inox.FMono.feval_propForm hb] at h
    simp only [Inox.FMono.leafT] at h
    split at h
    · cases h
    · rw [Inox.FLocal.ftruth_capture hA] at h
      exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl A) (by omega) b env').ok h

/-- Where an expression that `ftruth` reads as a leaf evaluates, with some fuel more, as `b` does in
`env'`, it holds or fails with that fuel where `b` does there. -/
theorem ftruth_leaf_of (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env env' : Env}
    {e b : Expr} {r : Bool} (he : Inox.FMono.propForm e = false)
    (hv : fevalA A G O P (max f 0 + 1) env e = fevalA A G O P (max f 0 + 1) env' b)
    (h : ftruthA A G O P f env' b = .Ok r) : ftruthA A G O P (max f 0 + 1) env e = .Ok r := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he, hv]
  cases hb : Inox.FMono.propForm b
  · have h' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl A) (by omega : f ≤ max f 0 + 1) b env').ok h
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hb] at h'; exact h'
  · rw [Inox.FMono.feval_propForm hb]
    simp only [Inox.FMono.leafT, hb, show ¬ max f 0 + 1 ≤ 0 by omega, ↓reduceIte]
    rw [Inox.FLocal.ftruth_capture hA]
    exact (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl A) (by omega) b env').ok h

/-- An assumption that `ftruth` decides holds, and its body holds or fails as it does. -/
theorem ftruth_assume (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env}
    {p b : Expr} {r : Bool} (h : ftruthA A G O P f env (.Assume p b) = .Ok r) :
    feval_boolA A G O P f env p = .Ok true ∧ ftruthA A G O P f env b = .Ok r := by
  have hv := h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hv
  cases hp : feval_boolA A G O P f env p with
  | Ok c =>
    cases c
    · simp [hp, Inox.FMono.leafT] at hv
    · exact ⟨rfl, ftruth_of_leaf hO hA rfl (by rw [fevalA, hp]; simp) h⟩
  | Stuck => simp [hp, Inox.FMono.leafT] at hv
  | OutOfFuel => simp [hp, Inox.FMono.leafT] at hv

/-- An assumption of a proposition that `ftruth` decides is assumed to hold, and its body holds or
fails as it does. -/
theorem ftruth_propAssume (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env}
    {p b : Expr} {r : Bool} (h : ftruthA A G O P f env (.PropAssume p b) = .Ok r) :
    A.as env p = some true ∧ ftruthA A G O P f env b = .Ok r := by
  have hv := h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hv
  cases hp : A.as env p with
  | some c =>
    cases c
    · simp [hp, Inox.FMono.leafT] at hv
    · exact ⟨rfl, ftruth_of_leaf hO hA rfl (by rw [fevalA, hp]) h⟩
  | none => simp [hp, Inox.FMono.leafT] at hv

/-- A conditional that `ftruth` decides has a condition that evaluates, and holds or fails as the
branch that it takes. -/
theorem ftruth_ite (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env}
    {c a b : Expr} {r : Bool} (h : ftruthA A G O P f env (.IfExpr c a b) = .Ok r) :
    ∃ t, feval_boolA A G O P f env c = .Ok t ∧
      ftruthA A G O P f env (if t then a else b) = .Ok r := by
  have hv := h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hv
  cases hc : feval_boolA A G O P f env c with
  | Ok t =>
    refine ⟨t, rfl, ftruth_of_leaf hO hA rfl ?_ h⟩
    rw [fevalA, hc]
    cases t <;> simp
  | Stuck => simp [hc, Inox.FMono.leafT] at hv
  | OutOfFuel => simp [hc, Inox.FMono.leafT] at hv

/-- A binding that `ftruth` decides has a value, and holds or fails as its body does in the
environment with that value. -/
theorem ftruth_let (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env}
    {x : Id} {v b : Expr} {r : Bool} (h : ftruthA A G O P f env (.Let x v b) = .Ok r) :
    ∃ w, fevalA A G O P f env v = .Ok w ∧ ftruthA A G O P f (env_bind env x w) b = .Ok r := by
  have hv := h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at hv
  cases hw : fevalA A G O P f env v with
  | Ok w => exact ⟨w, rfl, ftruth_of_leaf hO hA rfl (by rw [fevalA, hw]) h⟩
  | Stuck => simp [hw, Inox.FMono.leafT] at hv
  | OutOfFuel => simp [hw, Inox.FMono.leafT] at hv

/-- A binding holds or fails, with some fuel, where its body does in the environment with the value
that it binds. -/
theorem ftruth_let_of (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env}
    {x : Id} {v b : Expr} {w : Value} {r : Bool} (hw : fevalA A G O P f env v = .Ok w)
    (h : ftruthA A G O P f (env_bind env x w) b = .Ok r) :
    ftruthA A G O P (max f 0 + 1) env (.Let x v b) = .Ok r :=
  ftruth_leaf_of hO hA rfl (by
    rw [fevalA, (Inox.FMono.feval_mono_allA hO (Asm.Le.refl A) (by omega) v env).ok hw]) h

/-- A binding whose variable isn't free in its body holds or fails as its body does. -/
theorem ftruth_let_unused (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {f : Int} {env : Env}
    {x : Id} {v b : Expr} {r : Bool} (hx : occurs_free x b = false)
    (h : ftruthA A G O P f env (.Let x v b) = .Ok r) : ftruthA A G O P f env b = .Ok r := by
  obtain ⟨w, -, hb⟩ := ftruth_let hO hA h
  cases env with
  | Env tys vars =>
    rw [← hb]
    refine ((Inox.FLocal.flocal_all hA _).2 b (Nat.lt_succ_self _) f tys _ _ ?_).symm
    intro z hz
    show lookup_var (.Binding x w :: vars) z = lookup_var vars z
    rw [lookup_var]
    split
    · next hzx => subst hzx; simp [hx] at hz
    · rfl

/-- A conditional on a proposition that `ftruth` decides holds or fails as the branch that its
condition takes. -/
theorem ftruth_propIf {f : Int} {env : Env} {c a b : Expr} {r : Bool}
    (h : ftruthA A G O P f env (.PropIf c a b) = .Ok r) :
    ∃ t, ftruthA A G O P f env c = .Ok t ∧ ftruthA A G O P f env (if t then a else b) = .Ok r := by
  rw [ftruthA] at h
  split at h
  · next t ht =>
    refine ⟨t, ht, ?_⟩
    split at h <;> simp_all
  · cases h
  · cases h

/-- An equivalence of propositions that `ftruth` decides holds where they both hold or both
fail. -/
theorem ftruth_propEquals {f : Int} {env : Env} {a b : Expr} {r : Bool}
    (h : ftruthA A G O P f env (.PropEquals a b) = .Ok r) :
    ∃ s t, ftruthA A G O P f env a = .Ok s ∧ ftruthA A G O P f env b = .Ok t ∧ (s == t) = r := by
  rw [ftruthA] at h
  split at h
  · next s hs =>
    split at h
    · next t ht => cases h; exact ⟨s, t, hs, ht, rfl⟩
    · cases h
    · cases h
  · cases h
  · cases h

/-- A Boolean expression that evaluates holds or fails as its value. -/
theorem ftruth_of_boolA {f : Int} {env : Env} {e : Expr} {t : Bool}
    (h : feval_boolA A G O P f env e = .Ok t) : ftruthA A G O P f env e = .Ok t := by
  unfold feval_boolA at h
  split at h
  · next v hv =>
    cases v <;> cases h
    exact Inox.FMono.ftruth_of_bool hv
  · cases h
  · cases h

end Truth

end Inox.Joined
