/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetRefs

/-!
# The program and the variables that the types of the input are about

See `Inox/TypedSolutions/Sound.lean`.
-/

namespace Inox.TypedSolutions
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The query's variables of `r`, with their types. -/
abbrev varsR (r : TermSteps) : List (Id × Ty) :=
  varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query

/-- The program of the certificate, with the refinements of the fields of the constructors of the
input `R` through the link `L`. -/
abbrev progT (R : InputRead) (r : TermSteps) (L : Link) (extra : List FunDef)
    (fe : FunctionEquality) : Program :=
  programWithR (dataOf r) (L.refinements R) r.equations extra fe

end Inox.TypedSolutions
