/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Congruent
public import Inox.Quotient.Derive
public import Inox.Quotient.Disciplined
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The function values that obey the discipline are congruent

Where the functions of a program satisfy their laws and its code is checked (`Checked`), a function
value that `R` relates to itself at the types that the program compares is congruent
(`congruentFn_of_rel`): its applications to alike arguments have alike results. So is, at each type
that it is admitted at, a closure of a lambda that the check accepts at these types, without captures
(`congruentAt_of_lam`): the solver's assumption that the function values of an input are congruent
then rests on the laws of the program and on the check of the bodies of the lambdas.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.FMono

section
variable {E : Bool → Id → Bool}

/-- The types that the program compares have the shapes of their values. -/
theorem stA_cmp : ∀ {ts : List Ty}, cmpA E false ts = true → stA E ts = (shapeA ts).map .sh
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    simp only [stA, shapeA, List.map_cons, stT_cmp h.1, stA_cmp h.2]

end

section
variable {D : Rules} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {Te : List TypeBinding → List TypeBinding → Prop} {A : Id → Option (List Ty)} {F : Value → Prop}

/-- A function value that is related to itself, at the shapes of the values that the program compares,
is congruent. -/
theorem congruentFn_of_rel (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F)
    (hn : ¬ D.Opaque) (hF : D.F = fieldShapes P) {Ss : List Shape} {S : Shape} {f : Value}
    (hf : R D O P Rep Te (.fn (Ss.map .sh) (.sh S)) f f) : CongruentFn O P Rep Ss S f := by
  intro vs vs' h1 h2 h3 n v hv
  have hr : RL D O P Rep Te (Ss.map .sh) vs vs' := RL.of (by simpa using h1) (by simpa using h2)
    fun i T a b e1 e2 e3 => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at e1
      obtain ⟨S', e1, rfl⟩ := e1
      exact r_sh.2 (hF ▸ h3 i S' a b e1 e2 e3)
  obtain ⟨w, hw, r⟩ := apply_ok hO (calls_self hO hL h) (Asm.Le.refl _)
    (fun _ => fundamental hO hL h.ok (calls_self hO hL h) _) hn hf hr hv
  obtain ⟨m, hm⟩ := hw.at
  exact ⟨m, w, hm, hF ▸ r_sh.1 r⟩

/-- A function value that obeys the discipline at each type that it is admitted at, where these are
of values that the program compares, is congruent. -/
theorem congruentAt_of_rel (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F)
    (hn : ¬ D.Opaque) (hF : D.F = fieldShapes P) {f : Value}
    (hf : ∀ T ts u, erase T = .FunctionType ts u → admitted O P T f = true →
      cmpA E false ts = true ∧ cmpT E false u = true ∧
        R D O P Rep Te (.fn (stA E ts) (stT E u)) f f) :
    CongruentAt E O P Rep f := by
  intro T ts u hT ha
  obtain ⟨h1, h2, h3⟩ := hf T ts u hT ha
  rw [stA_cmp h1, stT_cmp h2] at h3
  exact ⟨h1, h2, congruentFn_of_rel hO hL h hn hF h3⟩

/-- The closure of a lambda without captures that the check accepts at each type that it is admitted
at, where these are of values that the program compares, is congruent. -/
theorem congruentAt_of_lam (hO : O.Sound) (hL : Laws O P Rep) (h : Checked D O P Rep Te A F)
    (hn : ¬ D.Opaque) (hF : D.F = fieldShapes P) {ps : List Param} {b : Expr} {tys : List TypeBinding}
    (hj : ∀ T ts u, erase T = .FunctionType ts u →
      admitted O P T (.ClosureV ps b (.Env tys [])) = true →
      cmpA E false ts = true ∧ cmpT E false u = true ∧
        J D O P tys [] (.Lambda ps b) (.fn (stA E ts) (stT E u))) :
    CongruentAt E O P Rep (.ClosureV ps b (.Env tys [])) := by
  refine congruentAt_of_rel hO hL h hn hF fun T ts u hT ha => ?_
  obtain ⟨h1, h2, h3⟩ := hj T ts u hT ha
  have hd := disciplined_lam (E := E) (Rep := Rep) (vs := []) h.refl hT h3
    ⟨.nil, fun _ _ _ _ e => by cases e⟩
  have hc : capture (.Env tys []) (.Lambda ps b) = .Env tys [] := by
    simp [capture, trim_vars, sort_bindings]
  rw [hc] at hd
  exact ⟨h1, h2, (disciplined_iff hT).1 hd⟩

end

end Inox.Quotient
