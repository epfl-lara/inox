/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetRefs

/-!
# The check of the typed script theorem

What the check covers where the solutions of the query have the types of the certificate's input
(`typedCovered`): see `Inox/TypedSolutions/Sound.lean`.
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

/-- What the check covers where the solutions are typed (`Typed`): the facts that the recognizers
of the refinements of the input cover (`reachedCoveredT`), and those that follow from the
predicates of the members of the sets of refined integers (`Inox.SetRefs.setJustCovered`). -/
def typedCovered (R : InputRead) (r : TermSteps) (L : Link) (Lc : List Equation) (wit : Bool) :
    Eo.Term → Bool :=
  Inox.SetRefs.setJustCovered r (Inox.SetRefs.setZs R (varsR r) L)
    (Inox.Rules.coveredMix r
      (reachedCoveredT r (L.refinements R) (resultRefsOf R r L) true (appRefsOf R r L) [] Lc wit))

end Inox.TypedSolutions
