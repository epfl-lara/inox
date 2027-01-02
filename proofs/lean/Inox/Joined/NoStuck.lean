/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NeverStuck
public import Inox.Joined.Decided
public import Inox.Joined.LamInstances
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
# Quantifiers of the input whose instances never get stuck

The bodies of the quantifiers of `nsQ` are expressions of `noStuck` that call functions whose bodies are so
too (`Inox.Joined.NeverStuck`), or have a value whatever the parameters are (`Inox.Joined.Decided`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The context of the body `b` of a quantifier over `ps` of the input: its parameters, and the
variables of the input that it reads. -/
def nsCtx (R : InputRead) (ps : List Param) (b : Expr) : List (Id × Ty) :=
  (param_ids ps).zip (erase_params ps) ++ sideCtx R (.Forall ps b)

/-- The body `b` of a quantifier over `ps` of the input never gets stuck, at values of the types of
its parameters, wherever the variables of the input have those of a solution: it reads variables
of the input whose values are of type-checked closures, its parameters are of types whose values
that Inox types are so too, and it is of `noStuck` in their context, calling the functions of
`lamGt`, whose bodies are of `noStuck` too. -/
def nsOk (R : InputRead) (ps : List Param) (b : Expr) : Bool :=
  let GT := instL (lamGt R b)
  sideVars R (.Forall ps b) &&
    tcvTys (pSs R.program) (tcvSorts (pCs R.program) (pSs R.program)) (erase_params ps) &&
    noStuck (pFs R.program) (pCs R.program) (pSs R.program) GT (gtFns GT) (fun _ _ => false) 1000
      [] (nsCtx R ps b) b &&
    GT.all fun q => okBody (pFs R.program) (pCs R.program) (pSs R.program) GT q.1

/-- What a checker knows of the instances of quantifiers: `ok ps b` where those of the quantifier over `ps` of the
body `b` don't get stuck, `fns` where the oracle admits each admissible function value, and `selfEq` where
typed values of comparable types are equal to themselves, as the laws of the quotients give it. -/
structure QInsts where
  ok : List Param → Expr → Bool
  fns : Bool
  selfEq : Bool

/-- No equality of a sort of the input is a proposition, so that the laws of the quotients make
typed values of comparable types equal to themselves. -/
def noPropEqs (R : InputRead) : Bool :=
  R.sorts.all fun | .Sort _ _ _ eq => eq.all fun f => !R.props.contains f

/-- Where typed values of comparable types are equal to themselves by the laws of the quotients of the
input: no equality is a proposition (`noPropEqs`), and the sorts that `cmpSorts` says are comparable are
(`cmpSortsB`). -/
def selfEqOk (R : InputRead) : Bool :=
  noPropEqs R &&
    (let dc := Inox.Quotient.cmpDecls R.sorted
     dc.cmpS.all (dc.cmp.contains ·) &&
       (Inox.Quotient.ctors R.sorted).all (fun k => dc.ctorOk R.sorted (Inox.Quotient.ctorId k)))

/-- What the input knows of the instances of its quantifiers: those of `nsOk` or
`InputRead.decided` don't get stuck, and the oracle admits
each admissible function value but where the input says otherwise (`InputRead.exact`), and typed values of comparable types
are equal to themselves where `selfEqOk` holds. -/
def nsQ (R : InputRead) : QInsts := ⟨fun ps b => nsOk R ps b || R.decided (.Forall ps b), !R.exact, selfEqOk R⟩

end Inox.Joined
