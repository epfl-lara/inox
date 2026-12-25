/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Names
public import Inox.Joined.PropLink
public import Inox.Joined.ExtTypes
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The types of the function values of the kinds of dispatchers

`plowP` (`Inox/Joined/PropLink.lean`) lowers an extensional equality of two function values to
the equality of the expressions of the query that they are lowered to, at a kind of function
values that the link compares by their integers. `kindTy` is the type of the function values of
such a kind; `fkR` (`Inox/Joined/Operands.lean`) say which expressions of the input are
lowered to which of the query there.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

set_option linter.unusedSectionVars false

/-- The type of the function values of the kind `k`: that of its dispatcher. -/
def kindTy (R : InputRead) (L : Link) : LK → Ty
  | .fn h _ | .code h => (L.appTy R h).getD .UnitType
  | _ => .UnitType
/-- The type at which the codes of the function values that the dispatcher `g` applies are
taken: the type of its function values. -/
def Link.dTy (L : Link) (R : InputRead) (g : Id) : Ty := (L.appTy R g).getD .UnitType

end Inox.Joined
