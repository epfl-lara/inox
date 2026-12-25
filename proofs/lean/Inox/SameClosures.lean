/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Classes
public import Inox.Mathlib.Forall2
import all Inox.Semantics

@[expose] public section


/-!
# Closures that capture values of the same class

A closure of a lambda, in the environment of its free variables (`capture`), is of the class of
the closure of the same lambda where these variables have values of the same classes
(`same_closure_zip`). The lowering decodes the codes of function values that a lambda captures
to a value of their class, and this is what gives the closure the class, and so the code, of the
closure of the input.
-/

namespace Inox.Classes

open Inox.Semantics
open Inox.Equivalent

/-- The bindings of the variables `xs` to the values `ws`, in order. -/
def zipBind (xs : List Id) (ws : List Value) : List Binding :=
  (xs.zip ws).map fun (x, w) => .Binding x w

end Inox.Classes
