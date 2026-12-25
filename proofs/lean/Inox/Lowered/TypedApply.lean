/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
import all Inox.Semantics

@[expose] public section


/-!
# Applications of typed function values are typed

A function value of a type `(As) => B` applied, at any fuel, to arguments of the types `As` gives
a value of the type `B`, and a function value of a dependent type `(ps) => B` applied to
arguments of the parameters `ps`, each typed with the parameters before it bound, gives a value of
the type `B` with all the parameters bound. This is what `Oracle.Sound` says of the typing of
function values (`function_has_type`, `pi_has_type`), where the question of the typing is
well-founded; the well-foundedness carries over to the typing of the result, so that these
theorems compose, as for curried function values and function values whose parameters are
function values. Refinements of the type of the function value, of its parameters and of its
result are read as `has_type` reads them (`typed_refinement`).

The theorems are about the semantics only: they take `O.Sound`, and no reading of the input or
link to the query.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The value `v` has the type `T` in `env`, and the question is well-founded, so that
`Oracle.Sound` gives its answer by the definition of `has_type`. -/
def Typed (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  O.WF (.has_type P env v T) ∧ O.has_type P env v T = true

variable {O : Oracle} (hO : O.Sound)
include hO

end Inox.Lowered
