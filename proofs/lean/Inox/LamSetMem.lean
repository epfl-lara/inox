/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamExt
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
# Inputs that a lambda is, or isn't, a member of a set of lambdas

Where functions are compared by their values, an input that a lambda of one integer parameter is
a member of a set, or that it isn't, is read as the proposition `ExtElementOfSet` of the lambda
and the set, or its negation (`Inox.PropRead`): it holds where the lambda is extensionally equal
to an element of the set (`ext_member`). Where the set inserts lambdas of one integer parameter
into the empty set (`lamSet`), and the bodies of the lambda and of the elements have outcomes
(`outOf`), the oracle's answer to `ext_equal` of the lambda and an element is determined as in
`Inox.LamExt`: `true` where their outcomes are the same, `false` where they differ at an integer
that the check tries. The check (`lamSetMemCheck`) holds where these answers make the constraint
false: an element is equal to the lambda where the constraint is that it isn't a member, and
every element differs from it where it is that it is one. Its soundness is
`Inox.LamInput.no_input_solution_lamSetMem` (`Inox.LamSetMemSound`).
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The lambdas of one integer parameter, with their parameters and bodies, that the set
expression `s` inserts into the empty set, the last inserted first. -/
def lamSet : Expr → Option (List (Id × Expr))
  | .FiniteSet [] _ => some []
  | .SetAdd s (.Lambda [.Param x .IntegerType] b) => (lamSet s).map ((x, b) :: ·)
  | _ => none

/-- Whether the constraint `e` is that a lambda of one integer parameter isn't (`true`) or is
(`false`) a member of a set of such lambdas (`lamSet`), with its parameter, its body and the
lambdas of the set. -/
def memLams : Expr → Option (Bool × Id × Expr × List (Id × Expr))
  | .PropNot (.ExtElementOfSet (.Lambda [.Param x .IntegerType] b) s) =>
    (lamSet s).map fun ls => (true, x, b, ls)
  | .ExtElementOfSet (.Lambda [.Param x .IntegerType] b) s =>
    (lamSet s).map fun ls => (false, x, b, ls)
  | _ => none

/-- How the bodies of two lambdas of one integer parameter compare where both have outcomes:
`some true` where the outcomes are the same, `some false` where they differ at one of `points`,
and `none` elsewhere. -/
def lamCmp (R : InputRead) (x1 : Id) (b1 : Expr) (x2 : Id) (b2 : Expr) : Option Bool :=
  match outOf (inFun R.funs) [(x1, (1, 0))] b1, outOf (inFun R.funs) [(x2, (1, 0))] b2 with
  | some D1, some D2 =>
    if D1 = D2 then some true else if points.any (differAt D1 D2) then some false else none
  | _, _ => none

/-- The check of an input whose only constraint is that a lambda is, or isn't, a member of a set
of lambdas, where functions are compared by their values: an element has the outcome of the
lambda where the constraint is that it isn't a member, and every element has an outcome that
differs from the lambda's at one of `points` where it is that it is one. -/
def lamSetMemCheck (R : InputRead) : Bool :=
  R.extEq && match R.query with
  | [q] => match memLams q with
    | some (neg, x, b, ls) =>
      if neg then ls.any fun (y, c) => lamCmp R x b y c == some true
      else ls.all fun (y, c) => lamCmp R x b y c == some false
    | none => false
  | _ => false

end Inox.LamInput
