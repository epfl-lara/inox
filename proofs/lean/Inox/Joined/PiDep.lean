import Inox.Joined.Read

namespace Inox.Joined

/-!
# Dependent refinements of the parameters of Pi types

The parameters of a Pi type of integers, of which at most one is refined, whose predicate may
mention the integer parameters before it (`piNamesD`). Its soundness is in `Inox.Joined.PiDepSound`.
-/

open Inox.Semantics

/-- The refined one of the parameters `ps`, integers of which at most one is refined, with its
predicate, where its name is the variable of its refinement, the parameters after it aren't
refined and `ok` accepts its predicate as one of the variables of it and of the parameters
before it, which are `pre` (in reverse order) and those of `ps` before it. -/
def piNamesD (ok : List Id → Expr → Bool) (pre : List Id) : List Param → Option (Option (Id × Expr))
  | [] => some none
  | .Param z .IntegerType :: ps => piNamesD ok (z :: pre) ps
  | .Param x (.RefinementType x' .IntegerType q) :: ps =>
    if x == x' && (param_types ps).all (· matches .IntegerType) && ok (x :: pre) q then
      some (some (x, q))
    else none
  | _ => none

end Inox.Joined
