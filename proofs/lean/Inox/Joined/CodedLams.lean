/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Lowered.Kinds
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
# The lambdas of an input that the query may name by codes

The lambdas of the constraints of an input, and of the bodies of the functions that these reach, that are not
applied where they are written (`InputRead.codedLams`). The query may name their closures by codes, as function values of the input:
the assumption that the solver makes of the function values of an input with quotients covers these
closures (`InputRead.Answers`), and the lowering doesn't reduce the applications of these lambdas
(`Link.sig`, `LSig.betas`). Which lambdas are in the list doesn't matter to soundness, only to which links
are accepted.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered

/-- The lambdas of `e` that are not applied where they are written, `n` deep. -/
def codedLamsE : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .Lambda ps b => (ps, b) :: codedLamsE n b
    | .Let _ a b => codedLamsE n a ++ codedLamsE n b
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => codedLamsE n a
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => es.flatMap (codedLamsE n)
    | .Application f es =>
      (match f with
        | .Lambda _ b => codedLamsE n b
        | f => codedLamsE n f) ++ es.flatMap (codedLamsE n)
    | e => match kids e with
      | some (_, es) => es.flatMap (codedLamsE n)
      | none => []

/-- The functions that `e` calls, `n` deep. -/
def calledE : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    let go (es : List Expr) : List Id := es.flatMap (calledE n)
    match e with
    | .FunctionInvocation f _ es => f :: go es
    | .ADT _ _ es | .UninterpretedCall _ _ es => go es
    | .Let _ a b => go [a, b]
    | .Lambda _ b | .Forall _ b => go [b]
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => go [a]
    | .Application f es => go (f :: es)
    | e => match kids e with
      | some (_, es) => go es
      | none => []

/-- The bodies of the functions `fs` of `funs`. -/
def calledBodies (funs : List FunDef) (fs : List Id) : List Expr := fs.filterMap fun f =>
  match lookup_fun funs f with
  | .Ok (.FunDef _ _ _ _ _ b) => some b
  | _ => none

/-- The functions `fs` of `funs`, and those that the functions `new` among them call, through others or not, in
at most `n` rounds. -/
def reachE (funs : List FunDef) : Nat → List Id → List Id → List Id
  | 0, fs, _ => fs
  | n + 1, fs, new =>
    let new := ((calledBodies funs new).flatMap (calledE 1000)).eraseDups.filter (!fs.contains ·)
    if new.isEmpty then fs else reachE funs n (fs ++ new) new

/-- The lambdas of the constraints of the input, and of the bodies of the functions that these call, through
others or not, that are not applied where they are written. -/
def InputRead.codedLams (R : InputRead) : List (List Param × Expr) :=
  let fs := (R.final.flatMap (calledE 1000)).eraseDups
  (R.final ++ calledBodies R.funs (reachE R.funs R.funs.length fs fs)).flatMap (codedLamsE 1000)

/-- The dividend and the divisor of a division, remainder or modulo, with a number for the operation. -/
def divOf? : Expr → Option (Nat × Expr × Expr)
  | .Division a d => some (0, a, d)
  | .Remainder a d => some (1, a, d)
  | .Modulo a d => some (2, a, d)
  | _ => none

/-- The divisors in `e`, `n` deep, with the numbers of the operations (`divOf?`). -/
def divisorsE : Nat → Expr → List (Nat × Expr)
  | 0, _ => []
  | n + 1, e =>
    let go (es : List Expr) : List (Nat × Expr) := es.flatMap (divisorsE n)
    match e with
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => go es
    | .Let _ a b => go [a, b]
    | .Lambda _ b | .Forall _ b => go [b]
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => go [a]
    | .Application f es => go (f :: es)
    | e => (match divOf? e with
        | some (i, _, d) => [(i, d)]
        | none => []) ++ match kids e with
      | some (_, es) => go es
      | none => []

/-- The divisors in the bodies of the lambdas `InputRead.codedLams`. -/
def InputRead.codedDivs (R : InputRead) : List (Nat × Expr) := R.codedLams.flatMap fun q => divisorsE 1000 q.2

/-- The lambda of the parameters `ps` and the body `b` divides its only parameter, an integer, by one of
`InputRead.codedDivs`. The encoder names the partial operations of the bodies of lambdas by such lambdas. -/
def InputRead.codesDiv (R : InputRead) (ps : List Param) (b : Expr) : Bool :=
  match ps, divOf? b with
  | [.Param x .IntegerType], some (i, .Variable y, d) => x == y && R.codedDivs.any fun q => q.1 == i && exprEq 1000 q.2 d
  | _, _ => false

/-- The expression is a lambda of `InputRead.codedLams`, or one that divides as the body of one of these does
(`InputRead.codesDiv`). -/
def InputRead.codes (R : InputRead) : Expr → Bool
  | .Lambda ps b => (R.codedLams.any fun q => paramsEq 1000 q.1 ps && exprEq 1000 q.2 b) || R.codesDiv ps b
  | _ => false

/-- The uninterpreted functions that `e` calls, with their type arguments, `n` deep. -/
def unintsE : Nat → Expr → List (Id × List Ty)
  | 0, _ => []
  | n + 1, e =>
    let go (es : List Expr) : List (Id × List Ty) := es.flatMap (unintsE n)
    match e with
    | .UninterpretedCall f tps es => (f, erase_all tps) :: go es
    | .FunctionInvocation _ _ es | .ADT _ _ es => go es
    | .Let _ a b => go [a, b]
    | .Lambda _ b | .Forall _ b => go [b]
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => go [a]
    | .Application f es => go (f :: es)
    | e => match kids e with
      | some (_, es) => go es
      | none => []

/-- The uninterpreted functions that the constraints of the input call, or the bodies of the functions that
these call, through others or not, with their type arguments. -/
def InputRead.unintCalls (R : InputRead) : List (Id × List Ty) :=
  let fs := (R.final.flatMap (calledE 1000)).eraseDups
  (R.final ++ calledBodies R.funs (reachE R.funs R.funs.length fs fs)).flatMap (unintsE 1000)

/-- The input has function values that nothing defines: variables of functions, or uninterpreted functions
(`InputRead.unintCalls`), whose interpretations are such values. -/
def InputRead.takesFns (R : InputRead) : Bool :=
  R.vars.any (fun p => isFunArrow p.2) || !R.unintCalls.isEmpty

end Inox.Joined
