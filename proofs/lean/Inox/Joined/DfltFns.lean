/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamsPure
public import Inox.Joined.DfltExpr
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
# The default function values of types of functions

The function value of a type of functions that the integers stand for that are the code of none of
its function values (`Inox.Joined.CodeOf`): one whose body is a closed literal of the type of the
result (`dfltE`), where a type parameter has a variable that the function value captures.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The body of the default function value of the type of functions of the parameters `Ts` and of the
result `U`: `dfltE`, where it is of the type (`tcE`), which leaves out those with bags or maps of
elements that evaluation doesn't compare, and bit-vectors and floating-point numbers of no width, and
where the semantics admits its closures (`lamsPure`), which leaves out those that name types that the
program doesn't declare. -/
def dfltB (cs : List Constructor) (ss : List ADTSort) (Ts : List Ty) (U : Ty) : Option Expr :=
  (dfltE cs ss (dfltCtors cs ss (ss.length + 1)) (tyPars (erase U)) 100 [] (erase U)).filter fun b =>
    match tcE cs ss [] [] ((param_ids (Ts.map (.Param "$x"))).zip
      (erase_all ((param_types (Ts.map (.Param "$x"))).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++
        dfltCtx (tyPars (erase U))) b with
    | some T => ebeq T (erase U) &&
        lamsPure cs ss [] [] (dfltCtx (tyPars (erase U))) (.Lambda (Ts.map (.Param "$x")) b)
    | none => false

/-- The default function value of a type of functions: one of any arguments whose body is `dfltB`. -/
def dfltV (cs : List Constructor) (ss : List ADTSort) : Ty → Option Value
  | .FunctionType Ts U => (dfltB cs ss Ts U).map fun b =>
      .ClosureV (Ts.map (.Param "$x")) b (.Env [] (dfltVars (tyPars (erase U))))
  | _ => none

end Inox.Joined
