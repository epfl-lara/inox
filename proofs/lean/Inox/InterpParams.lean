/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# The closure of an interpretation

The calls of an uninterpreted function evaluate the body of its interpretation where its parameters are
the arguments, as the applications of a closure over no variable do (`interpClo`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- The parameters `ps`, of the types `Ts` position by position, where there are types. -/
def interpParams : List Id → List Ty → List Param
  | [], _ => []
  | x :: ps, [] => .Param x .UnitType :: interpParams ps []
  | x :: ps, T :: Ts => .Param x T :: interpParams ps Ts

theorem param_ids_interpParams : ∀ (ps : List Id) (Ts : List Ty),
    param_ids (interpParams ps Ts) = ps
  | [], _ => by simp [interpParams, param_ids]
  | x :: ps, [] => by simp [interpParams, param_ids, param_ids_interpParams ps []]
  | x :: ps, _ :: Ts => by simp [interpParams, param_ids, param_ids_interpParams ps Ts]

/-- The closure whose applications are the calls of an uninterpreted function with the interpretation `i`. -/
def interpClo : Interpretation → Value
  | .Interpretation _ _ ps pts _ b => .ClosureV (interpParams ps (erase_all pts)) b (.Env [] [])

end Inox.Joined

namespace Inox.Quotient
open Inox.Semantics

/-- The interpretations of the uninterpreted functions of a program. -/
def interps : Program → List Interpretation
  | .Program _ _ _ is _ _ => is

end Inox.Quotient
