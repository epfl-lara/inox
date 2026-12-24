/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.LamSetMem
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
# Inputs that compare functions that fields of constructions are

Where functions are compared by their values, an equality of functions is read as the
proposition `ExtEquals`, and a membership of a function in a set as `ExtElementOfSet`
(`Inox.PropRead`). `Inox.LamExt` and `Inox.LamSetMem` check such inputs where the functions are
lambdas. This check reads, besides lambdas, the functions that select a field of a call of a
function at integers, where the body of the function constructs a value whose field is a lambda
of one integer parameter (`cloOf`): the call evaluates to a construction whose field is the
closure of the lambda in the bindings of the parameters of the function to the integers, so
that its body has an outcome (`outOf`, `linP`) where the parameters are these integers
(`Clo.env`). The check (`lamCloCheck`) holds where the outcomes of the functions make the
constraint false, as in `Inox.LamExt`: functions are equal where their outcomes are the same,
or agree at every integer, and differ where their outcomes differ at an integer that the check
tries. Its soundness is `Inox.LamInput.no_input_solution_lamClo` (`Inox.LamCloSound`).
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- A closure that an expression evaluates to: the parameter and the body of a lambda of one
integer parameter, and the integers that the bindings of its closure give its other variables
(`some`), or `none` where the lambda is the expression itself, which closes over the bindings of
the input. -/
structure Clo where
  x : Id
  b : Expr
  cs : Option (List (Id × Int))

/-- The variables of the body of the closure `c` as linear functions of its parameter. -/
def Clo.env (c : Clo) : List (Id × (Int × Int)) :=
  (c.x, (1, 0)) :: (c.cs.getD []).map fun (a, k) => (a, (0, k))

/-- The bindings of the closure `c`, where `bs` are those of the input. -/
def Clo.vars (c : Clo) (bs : List Binding) : List Binding :=
  match c.cs with
  | none => bs
  | some cs => cs.map fun (a, k) => .Binding a (.IntV k)

/-- The value of the closure `c`, where `bs` are the bindings of the input: what its lambda
captures of the bindings of the closure. -/
def Clo.val (c : Clo) (bs : List Binding) : Value :=
  .ClosureV [.Param c.x .IntegerType] c.b
    (capture (.Env [] (c.vars bs)) (.Lambda [.Param c.x .IntegerType] c.b))

/-- The integer that the expression `e` is, if it is an integer literal. -/
def intLit : Expr → Option Int
  | .IntegerLiteral k => some k
  | _ => none

/-- The integers that the expressions `es` are, if they are integer literals. -/
def intLits : List Expr → Option (List Int)
  | [] => some []
  | e :: es =>
    match intLit e, intLits es with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- The argument of the field `sel` of a construction whose fields are `fields` and arguments
are `es`. -/
def selArg : List Param → List Expr → Id → Option Expr
  | .Param f _ :: fs, e :: es, sel => if f = sel then some e else selArg fs es sel
  | _, _, _ => none

/-- The parameters of the function `f` of the input, the constructor and the arguments of the
construction that its body is, if it is one. -/
def adtFun (R : InputRead) (f : Id) : Option (List Id × Id × List Expr) :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef _ _ ps _ _ (.ADT c _ es)) => some (ps, c, es)
  | _ => none

/-- The fields of the constructor `c`, if its sort has no invariant. -/
def ctorNoInv (R : InputRead) (c : Id) : Option (List Param) :=
  match lookup_ctor R.ctors c with
  | .Ok (.Constructor _ s fields) =>
    match lookup_sort R.sorts s with
    | .Ok (.Sort _ _ none _) => some fields
    | _ => none
  | _ => none

/-- The parameter and the body of a lambda of one integer parameter. -/
def lamOf : Expr → Option (Id × Expr)
  | .Lambda [.Param x .IntegerType] b => some (x, b)
  | _ => none

/-- The closure that the expression `e` evaluates to: a lambda of one integer parameter, or the
field of a call at integers of a function whose body constructs a value whose field is such a
lambda. -/
def cloOf (R : InputRead) : Expr → Option Clo
  | .Lambda [.Param x .IntegerType] b => some ⟨x, b, none⟩
  | .ADTSelector (.FunctionInvocation f [] args) sel =>
    match intLits args, adtFun R f with
    | some ks, some (ps, c, es) =>
      if ps.length = ks.length then
        match ctorNoInv R c with
        | some fields =>
          match selArg fields es sel with
          | some e => (lamOf e).map fun (x, b) => ⟨x, b, some (ps.zip ks)⟩
          | none => none
        | none => none
      else none
    | _, _ => none
  | _ => none

/-- The closures that the set expression `s` inserts into the empty set, the last inserted
first. -/
def cloSet (R : InputRead) : Expr → Option (List Clo)
  | .FiniteSet [] _ => some []
  | .SetAdd s e =>
    match cloOf R e, cloSet R s with
    | some c, some cs => some (c :: cs)
    | _, _ => none
  | _ => none

/-- The outcome of the body `b` of a lambda whose variables are the linear functions `E` of its
parameter, and whether it is a truth (`bodyOut`). -/
def bodyOutE (funs : Id → Option Fn) (E : List (Id × (Int × Int))) (b : Expr) :
    Option (Bool × Out) :=
  match outOf funs E b with
  | some D => some (false, D)
  | none => (linP E b).map fun p => (true, (.lit true, boolPV p))

/-- How two closures compare where their bodies have outcomes of the same kind: `some true`
where the outcomes are the same or agree at every integer, `some false` where they differ at
one of `points`, and `none` elsewhere. -/
def cloCmp (R : InputRead) (c1 c2 : Clo) : Option Bool :=
  match bodyOutE (inFun R.funs) c1.env c1.b, bodyOutE (inFun R.funs) c2.env c2.b with
  | some (k1, D1), some (k2, D2) =>
    if k1 = k2 then
      if decide (D1 = D2) || agree D1 D2 then some true
      else if points.any (differAt D1 D2) then some false else none
    else none
  | _, _ => none

/-- The check of an input whose only constraint is that two functions that `cloOf` reads are
equal or differ, or that one is or isn't a member of a set of them (`cloSet`), where functions
are compared by their values: the comparisons of the closures (`cloCmp`) make the constraint
false. -/
def lamCloCheck (R : InputRead) : Bool :=
  R.extEq && match R.query with
  | [.PropNot (.ExtEquals e1 e2)] =>
    match cloOf R e1, cloOf R e2 with
    | some c1, some c2 => cloCmp R c1 c2 == some true
    | _, _ => false
  | [.ExtEquals e1 e2] =>
    match cloOf R e1, cloOf R e2 with
    | some c1, some c2 => cloCmp R c1 c2 == some false
    | _, _ => false
  | [.PropNot (.ExtElementOfSet e s)] =>
    match cloOf R e, cloSet R s with
    | some c, some cs => cs.any fun d => cloCmp R c d == some true
    | _, _ => false
  | [.ExtElementOfSet e s] =>
    match cloOf R e, cloSet R s with
    | some c, some cs => cs.all fun d => cloCmp R c d == some false
    | _, _ => false
  | _ => false

end Inox.LamInput
