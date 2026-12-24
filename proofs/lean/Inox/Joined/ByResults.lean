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

/-- Whether the classes of the codes relate functions by their results. -/
class ByResults where
  on : Bool
  /-- the types of functions, of infinitely many classes, whose codes are all the integers, as the
  query needs where it quantifies over their function values and compares them (`FullCodes.lean`) -/
  fulls : List Inox.Semantics.Ty

/-- Whether all the integers are codes of function values of the type `T` (`ByResults.fulls`). -/
def ByResults.full [ByResults] (T : Inox.Semantics.Ty) : Bool :=
  ByResults.fulls.any (tyBeq · T)

end Inox.Joined
