/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# Functions of programs and primitive values

The primitive values (`IsPrim`) and that a program defines a function (`FunIn`), which the theorems on
the encoding of bags and those on the lowering are stated with.
-/

namespace Inox.Encoded

open Inox.Semantics

/-- The primitive values other than integers and booleans, whose equality is that of values
in any program. -/
def IsPrim : Value → Bool
  | .GenericV _ _ | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ => true
  | _ => false

/-- The program has the function `f`. -/
def FunIn (f : Id) (tparams params : List Id) (body : Expr) : Program → Prop
  | .Program fs _ _ _ _ _ => ∃ pts r, lookup_fun fs f = .Ok (.FunDef f tparams params pts r body)

theorem param_ids_length : ∀ (ps : List Param), (param_ids ps).length = ps.length
  | [] => by simp [param_ids]
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

end Inox.Encoded
