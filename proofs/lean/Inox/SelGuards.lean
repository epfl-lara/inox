/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
import all Inox.Semantics

@[expose] public section

/-!
# The conditions under which fields exist

`selGuards k n e` has, for each field that `e` selects, `n` deep, and that not every constructor of
its datatype has, the test that the value is of the constructor `k` gives, those of inner fields
first. `sideGuard` is their conjunction for two expressions. The fields of an input are those of its
constructors (`ctorGuard`), and those of a query those of its datatypes (`dataGuard`).
-/

namespace Inox

open Inox.Semantics

/-- The tests under which the fields that `e` selects exist, `n` deep. -/
def selGuards (k : Id → Option Id) : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .ADTSelector a f => selGuards k n a ++ match k f with
      | some c => [.IsConstructor a c]
      | none => []
    | .TupleSelect a _ | .Let _ a _ => selGuards k n a
    | .Application f es => selGuards k n f ++ es.flatMap (selGuards k n)
    | .FunctionInvocation _ _ es => es.flatMap (selGuards k n)
    | _ => []

/-- The fields that `a` and `b` select exist. -/
def sideGuard (k : Id → Option Id) (a b : Expr) : Expr :=
  .And (selGuards k 100 a ++ selGuards k 100 b)

/-- The constructor of `cs` with the field `f`, where its sort has one without it. -/
def ctorGuard (cs : List Constructor) (f : Id) : Option Id :=
  let has := fun (fs : List Param) => fs.any fun | .Param g _ => g == f
  cs.findSome? fun
    | .Constructor c s fs =>
      if has fs && cs.any (fun | .Constructor _ s' fs' => s' == s && !has fs')
      then some c else none

/-- The constructor of the datatypes `D` with the field `f`, where its datatype has one without it. -/
def dataGuard (D : List Inox.Bridge.Data) (f : Id) : Option Id :=
  D.findSome? fun d => d.ctors.findSome? fun c =>
    if c.2.any (·.1 == f) && d.ctors.any (fun c' => !c'.2.any (·.1 == f)) then some c.1 else none

end Inox
