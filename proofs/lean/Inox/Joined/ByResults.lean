/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
import all Inox.Semantics

@[expose] public section

/-!
# The mode of the classes of functions

Whether the classes of the codes relate functions by their results (`Inox/Joined/PerClass.lean`), as
the link asks for where functions are total and the input compares ones that take functions.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- Whether `T` is an instance of `p`, a type without refinements. -/
def tyMatch : Ty → Ty → Bool
  | .TypeParameter _, _ => true
  | .FunctionType As U, .FunctionType Bs V => tysMatch As Bs && tyMatch U V
  | .TupleType As, .TupleType Bs => tysMatch As Bs
  | .SetType A, .SetType B | .BagType A, .BagType B => tyMatch A B
  | .MapType A B, .MapType A' B' => tyMatch A A' && tyMatch B B'
  | .ADTType s As, .ADTType s' Bs => s == s' && tysMatch As Bs
  | p, T => tyBeq p T
/-- `tyMatch` of each type. -/
def tysMatch : List Ty → List Ty → Bool
  | [], [] => true
  | p :: ps, T :: Ts => tyMatch p T && tysMatch ps Ts
  | _, _ => false
end

/-- Whether the type `T` of functions is an instance of a type of `lo`, those whose function values needn't
terminate at every argument. -/
def looseIn (lo : List Ty) (T : Ty) : Bool := lo.any (tyMatch · T)

mutual
/-- Whether the type `T` is made of a type of functions of `lo` (`looseIn`), itself included: a function value that
takes function values that needn't terminate needn't terminate at each of them either, even if it does at
those of its type with the refinements. -/
def looseUp (lo : List Ty) : Ty → Bool
  | .FunctionType Ts U => looseIn lo (.FunctionType Ts U) || (looseUps lo Ts || looseUp lo U)
  | .TupleType Ts | .ADTType _ Ts => looseUps lo Ts
  | .SetType T | .BagType T => looseUp lo T
  | .MapType K V => looseUp lo K || looseUp lo V
  | _ => false
/-- `looseUp` of one of the types. -/
def looseUps (lo : List Ty) : List Ty → Bool
  | [] => false
  | T :: Ts => looseUp lo T || looseUps lo Ts
end

/-- A type of functions of `lo` is made of itself. -/
theorem looseIn_up {lo : List Ty} {Ts : List Ty} {U : Ty} (h : looseUp lo (.FunctionType Ts U) = false) :
    looseIn lo (.FunctionType Ts U) = false := by
  simp only [looseUp, Bool.or_eq_false_iff] at h
  exact h.1

mutual
/-- No type is made of a type of functions of `lo` where there are none. -/
theorem looseUp_empty {lo : List Ty} (h : lo.isEmpty = true) : ∀ T : Ty, looseUp lo T = false
  | .FunctionType Ts U => by
    have hl : looseIn lo (.FunctionType Ts U) = false := by simp [looseIn, List.isEmpty_iff.1 h]
    simp only [looseUp, hl, looseUps_empty h Ts, looseUp_empty h U, Bool.or_self]
  | .TupleType Ts | .ADTType _ Ts => by simp only [looseUp, looseUps_empty h Ts]
  | .SetType T | .BagType T => by simp only [looseUp, looseUp_empty h T]
  | .MapType K V => by simp only [looseUp, looseUp_empty h K, looseUp_empty h V, Bool.or_self]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by simp only [looseUp]
theorem looseUps_empty {lo : List Ty} (h : lo.isEmpty = true) : ∀ Ts : List Ty, looseUps lo Ts = false
  | [] => by simp only [looseUps]
  | T :: Ts => by simp only [looseUps, looseUp_empty h T, looseUps_empty h Ts, Bool.or_self]
end

/-- Whether the classes of the codes relate functions by their results. -/
class ByResults where
  on : Bool
  /-- the types of functions, of infinitely many classes, whose codes are all the integers, as the
  query needs where it quantifies over their function values and compares them (`FullCodes.lean`) -/
  fulls : List Inox.Semantics.Ty
  /-- the types of functions whose function values needn't terminate at every argument where functions
  are total, as those of a type with refined parameters outside of the refinements, which their codes
  leave out: where the classes go by results, two of these function values are the same if neither has
  a result, or both have the same. A type parameter stands for every type -/
  looses : List Inox.Semantics.Ty := []

/-- Whether all the integers are codes of function values of the type `T` (`ByResults.fulls`). -/
def ByResults.full [ByResults] (T : Inox.Semantics.Ty) : Bool :=
  ByResults.fulls.any (tyBeq · T)

/-- Whether the function values of the type `T` needn't terminate: it is made of a type of
`ByResults.looses`. -/
def ByResults.looseT [ByResults] (T : Inox.Semantics.Ty) : Bool :=
  looseUp ByResults.looses T

end Inox.Joined
