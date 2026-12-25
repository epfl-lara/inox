/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Lowered.Kinds

@[expose] public section

/-!
# The names of the parameters of lambdas in the steps of simplifications

Inox compares lambdas up to the names of their parameters, so that the result of a step may have
lambdas of the expression before it with other names, while closures of these are different values.
A step is taken with the names that the expression has (`ownNames`), of a definition
(`Inox.Joined.bodyStep`) as of a constraint (`Inox.Joined.stepXC`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Simplified

/-- Whether the lambda of the parameters `ps'` and the body `b'` is that of `ps` and `b` with other
names for its parameters. -/
def renamedLam (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  ps.length == ps'.length && tysEqB (param_types ps) (param_types ps') &&
    (((param_ids ps).zip (param_ids ps')).foldlM (m := Option)
      (fun e (x, y) => if x = y then some e else subst x (.Variable y) 1000 e) b).any (exprEq 1000 · b')

/-- `e` with `f` of each of its lambdas that `f` gives another expression, the outermost first, `n`
deep. -/
def mapLams (f : List Param → Expr → Option Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let go := mapLams f n
    match e with
    | .Lambda ps b => (f ps b).getD (.Lambda ps (go b))
    | .Forall ps b => .Forall ps (go b)
    | .Let x a b => .Let x (go a) (go b)
    | .Assume a b => .Assume (go a) (go b)
    | .PropAssume a b => .PropAssume (go a) (go b)
    | .IfExpr a b c => .IfExpr (go a) (go b) (go c)
    | .Equals a b => .Equals (go a) (go b)
    | .Implies a b => .Implies (go a) (go b)
    | .Not a => .Not (go a)
    | .And es => .And (es.map go)
    | .Or es => .Or (es.map go)
    | .PropAnd es => .PropAnd (es.map go)
    | .PropOr es => .PropOr (es.map go)
    | .PropNot a => .PropNot (go a)
    | .PropImplies a b => .PropImplies (go a) (go b)
    | .PropEquals a b => .PropEquals (go a) (go b)
    | .PropIf a b c => .PropIf (go a) (go b) (go c)
    | .FunctionInvocation g tps es => .FunctionInvocation g tps (es.map go)
    | .UninterpretedCall g tps es => .UninterpretedCall g tps (es.map go)
    | .Application g es => .Application (go g) (es.map go)
    | .ADT c tps es => .ADT c tps (es.map go)
    | .IsConstructor a c => .IsConstructor (go a) c
    | .ADTSelector a g => .ADTSelector (go a) g
    | .Tuple es => .Tuple (es.map go)
    | .TupleSelect a i => .TupleSelect (go a) i
    | .FiniteSet es T => .FiniteSet (es.map go) T
    | .SetAdd a b => .SetAdd (go a) (go b)
    | .ElementOfSet a b => .ElementOfSet (go a) (go b)
    | .SubsetOf a b => .SubsetOf (go a) (go b)
    | .SetUnion a b => .SetUnion (go a) (go b)
    | .SetIntersection a b => .SetIntersection (go a) (go b)
    | .SetDifference a b => .SetDifference (go a) (go b)
    | .MapApply a b => .MapApply (go a) (go b)
    | .MapUpdated a b c => .MapUpdated (go a) (go b) (go c)
    | .MapMerge a b c => .MapMerge (go a) (go b) (go c)
    | e => e

/-- The lambdas of `e` that `mapLams` reaches, `n` deep, the outermost first. -/
def lamsAt : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .Lambda ps b => (ps, b) :: lamsAt n b
    | .Forall _ b => lamsAt n b
    | .Let _ a b | .PropAssume a b | .PropImplies a b | .PropEquals a b => lamsAt n a ++ lamsAt n b
    | .Assume a b | .Equals a b | .Implies a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
    | .SetUnion a b | .SetIntersection a b | .SetDifference a b | .MapApply a b =>
      lamsAt n a ++ lamsAt n b
    | .And es | .Or es | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es
    | .UninterpretedCall _ _ es | .ADT _ _ es | .Tuple es | .FiniteSet es _ => es.flatMap (lamsAt n)
    | .Not a | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => lamsAt n a
    | .PropIf a b c | .IfExpr a b c | .MapUpdated a b c | .MapMerge a b c =>
      lamsAt n a ++ lamsAt n b ++ lamsAt n c
    | .Application g es => lamsAt n g ++ es.flatMap (lamsAt n)
    | _ => []

/-- The result `t'` of a step of `t` with the names of `t` for the parameters of its lambdas: a step
may rename them, as Inox compares lambdas up to these names, where the closures of the two lambdas are
not the same value. The lambdas that only `t'` has stand for those that only `t` has, each for the
first with other names that no lambda before it stands for. -/
def ownNames (t t' : Expr) : Expr :=
  let same (l l' : List Param × Expr) : Bool := paramsEq 1000 l.1 l'.1 && exprEq 1000 l.2 l'.2
  let ls := lamsAt 1000 t
  if ls.isEmpty then t' else
  let ls' := lamsAt 1000 t'
  let new := ls'.filter fun l' => !ls.any (same · l')
  if new.isEmpty then t' else
  let old := ls.filter fun l => !ls'.any (same l)
  let (table, _) := new.foldl (fun (table, old) l' =>
    if table.any fun (p : (List Param × Expr) × (List Param × Expr)) => same p.1 l' then (table, old) else
    match old.find? fun (l : List Param × Expr) => renamedLam l.1 l.2 l'.1 l'.2 with
    | some l => (table ++ [(l', l)], old.filter fun m => !same l m)
    | none => (table, old)) (([] : List ((List Param × Expr) × (List Param × Expr))), old)
  mapLams (fun ps b => (table.find? fun p => same p.1 (ps, b)).map fun p => .Lambda p.2.1 p.2.2) 1000 t'

/-- The step `s` of `e`, whose result has the names of `e` for the parameters of its lambdas
(`ownNames`), where it has others. -/
def ownStep (e : Expr) (s : Step) : Option Step :=
  (Inox.Closures.subAt s.pos e).bind fun t =>
    let r := ownNames t s.result
    if exprEq 1000 r s.result then none else some { s with result := r }

end Inox.Joined
