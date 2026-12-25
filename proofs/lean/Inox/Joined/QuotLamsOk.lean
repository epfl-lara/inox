/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotTypes
public import Inox.Quotient.LamCongruent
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
# The congruence of the lambdas that the query names by codes

`InputRead.QuotientsOk.lams` asks that the closures of the lambdas of an input that the query may
name by codes be congruent, where the variables that they capture have primitive values or congruent
function values. `lams_of_checked` derives it, for any condition `Cap` on the captured values, from the laws of the functions of the program and the check of its code
(`Quotient.Checked`), where the check accepts these lambdas at the types that they are admitted at,
which are of values that the program compares, in a context of the variables that they capture whose
values it relates to themselves: the closures then obey the discipline (`Quotient.disciplined_lam`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Quotient

/-- **The lambdas that the query names by codes are congruent**, where the functions of the program
satisfy their laws and the check accepts these lambdas at the compared types that they are admitted
at, in a context of the variables that they capture whose values it relates to themselves. -/
theorem lams_of_checked {O : Oracle} {R : InputRead} {D : Quotient.Rules}
    {Te : List TypeBinding → List TypeBinding → Prop} {A : Id → Option (List Ty)} {F : Value → Prop}
    {Cap : Value → Prop}
    (hO : O.Sound)
    (hL : Laws O R.program (LinkRep (cmpSorts R.program) O R.program))
    (h : Quotient.Checked D O R.program (LinkRep (cmpSorts R.program) O R.program) Te A F)
    (hn : ¬ D.Opaque) (hF : D.F = fieldShapes R.program)
    (hj : ∀ ps b, R.codes (.Lambda ps b) = true → ∀ tys vs,
      (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
        Cap w) →
      ∀ T ts u, erase T = .FunctionType ts u →
        admitted O R.program T (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) = true →
        cmpA (cmpSorts R.program) false ts = true ∧ cmpT (cmpSorts R.program) false u = true ∧
          ∃ Γ, Quotient.J D O R.program tys Γ (.Lambda ps b) (.fn (stA (cmpSorts R.program) ts)
            (stT (cmpSorts R.program) u)) ∧
            Quotient.EnvR D O R.program (LinkRep (cmpSorts R.program) O R.program) Te Γ vs vs) :
    ∀ ps b, R.codes (.Lambda ps b) = true → ∀ tys vs,
      (∀ y w, occurs_free y (.Lambda ps b) = true → lookup_var vs y = .Ok w →
        Cap w) →
      CongruentArgsAt (cmpSorts R.program) O R.program (LinkRep (cmpSorts R.program) O R.program)
        (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) :=
  fun ps b hc tys vs hv => CongruentAt.args (congruentAt_of_rel hO hL h hn hF fun T ts u hT ha => by
    obtain ⟨h1, h2, Γ, h3, he⟩ := hj ps b hc tys vs hv T ts u hT ha
    exact ⟨h1, h2, (disciplined_iff hT).1 (disciplined_lam h.refl hT h3 he)⟩)

end Inox.Joined
