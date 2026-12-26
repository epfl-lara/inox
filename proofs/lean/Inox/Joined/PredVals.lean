/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
public import Inox.ArgVals
public import Inox.Joined.TypedEval
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.TypedOfTy
import all Inox.Semantics

@[expose] public section


/-!
# The results of function values

A function value of a type has values of the type of its results wherever it is applied to values of
the types of its parameters, whatever these are (`resOf_tcv`): the steps of the simplifications in the
bodies of definitions take its applications as such (`Inox.Steps.Exact.appTy`).
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Simplified (ArgV ResOf)

variable {O : Oracle} {P : Program}

/-- The values of `ArgV` are values of type-checked closures. -/
theorem ArgV.tcv [hC : AdmitsCaptured (.admitted O P) O P] (hO : O.Sound) (hTW : O.Answered)
    {T : Ty} {v : Value} (h : ArgV O P T v) : TCV O P (erase T) v := by
  cases h with
  | int i => simp only [erase]; exact .base rfl
  | bool b => simp only [erase]; exact .base rfl
  | typed hT hp h =>
    next T env =>
    obtain ⟨tys, vars⟩ := env
    have hr : Intended.resolveT tys T = T := by
      rw [← Intended.soundRest_resolve_eq hO.toSoundRest]; exact Lowered.resolve_closed hO tys hT
    have ho := open_type (O := O) hTW (by simpa only [openAns, decide_eq_true_eq] using h)
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    have := tcv_of_typed (A := .admitted O (.Program fs cs ss is eqs ft)) hO hTW v tys T vars
      (by rw [hr]; exact hp) ho
    rw [hr] at this
    rwa [erase_erase]

/-- A function value from `Ts` to `U` has results of the type `U`. -/
theorem resOf_tcv [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.Answered) {Ts : List Ty} {U : Ty}
    {u : Value}
    (hu : TCV O P (.FunctionType (erase_all Ts) (erase U)) u) :
    ResOf noGraph O P Ts U u := by
  intro vs hl hvs n v hv
  have hvs' : ∀ {Ts : List Ty} {vs : List Value}, Ts.length = vs.length →
      (∀ p ∈ Ts.zip vs, ArgV O P p.1 p.2) → TCVL O P (erase_all Ts) vs := by
    intro Ts
    induction Ts with
    | nil =>
      intro vs hl _
      obtain rfl : vs = [] := List.length_eq_zero_iff.mp hl.symm
      simp only [erase_all]; exact .nil
    | cons T Ts ih =>
      intro vs hl h
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        simp only [erase_all]
        exact .cons (ArgV.tcv hO hTW (h (T, v) (by simp)))
          (ih (by simpa using hl) fun p hp => h p (by simp [hp]))
  have hr := (resAll_tcv hO hu (hvs' hl hvs)).answer hTW n v
    (Inox.Truth.fapply_sound_guarded hO hTW hv)
  cases P
  exact ofTy_of_tcv hr

end Inox.Joined
