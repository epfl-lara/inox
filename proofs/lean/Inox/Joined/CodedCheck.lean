/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedLams
public import Inox.Lams
public import Inox.Joined.LamTR
public import Inox.BagInput.Unints
import all Inox.Semantics

@[expose] public section

/-!
# The check that the lambdas that the query may name by codes are closed

`InputRead.codedClosedB` checks that the lambdas in the bodies of the functions of the input, in the
bodies of the lambdas that the query may name by codes (`InputRead.codedLams`) and in the divisors of
these (`InputRead.codedDivs`), at any depth (`exprLams`), are lambdas that the query may name by codes
(`InputRead.Coded`). `InputRead.unintsFoB` checks that the uninterpreted functions of the input have no
type parameters and results of first-order types, so that their interpretations, whatever lambdas their
bodies hold, give no function values. `CodedClosed` proves what these give.
-/

namespace Inox.Joined
open Inox.Semantics

/-- The lambda of the parameters `ps` and the body `b` is one that the query may name by a code. -/
def InputRead.Coded (R : InputRead) (ps : List Param) (b : Expr) : Prop := R.codes (.Lambda ps b) = true

/-- The lambdas of `e`, at any depth, are lambdas that the query may name by codes. -/
def InputRead.lamsCoded (R : InputRead) (e : Expr) : Bool :=
  (Inox.Lams.exprLams (fun _ _ => none) [] e).all fun x => R.codes (.Lambda x.1 x.2.1)

/-- The lambdas of the bodies of the functions of the input, and of the lambdas that the query may
name by codes and of their divisors, are lambdas that the query may name by codes. -/
def InputRead.codedClosedB (R : InputRead) : Bool :=
  (R.funs.all fun | .FunDef _ _ _ _ _ body => R.lamsCoded body) &&
    R.codedLams.all (fun q => R.lamsCoded q.2) && R.codedDivs.all fun q => R.lamsCoded q.2

/-- The uninterpreted functions of the input have no type parameters, and their results are of
first-order types (`foTy`), which hold no function values at any depth, in datatypes too. -/
def InputRead.unintsFoB (R : InputRead) : Bool :=
  R.unintTys.all fun (_, tparams, T) => tparams.isEmpty &&
    foTy R.sorts (foSorts R.ctors R.sorts) (erase (Inox.BagInput.resTyOf T))

end Inox.Joined
