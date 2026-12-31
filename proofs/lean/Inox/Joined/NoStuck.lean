/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NeverStuck
public import Inox.Joined.SideTyping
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
too (`Inox.Joined.NeverStuck`).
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
def nsQ (R : InputRead) (ps : List Param) (b : Expr) : Bool :=
  let GT := instL (lamGt R b)
  sideVars R (.Forall ps b) &&
    tcvTys (pSs R.program) (tcvSorts (pCs R.program) (pSs R.program)) (erase_params ps) &&
    noStuck (pFs R.program) (pCs R.program) (pSs R.program) GT (gtFns GT) (fun _ _ => false) 1000
      [] (nsCtx R ps b) b &&
    GT.all fun q => okBody (pFs R.program) (pCs R.program) (pSs R.program) GT q.1

end Inox.Joined
