/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PropRead
import all Inox.PropRead
import all Inox.Input
import all Inox.Semantics

/-!
# Comparisons of functions in the input

Small inputs that show how the reader reads the comparisons of values that may contain functions
(`Inox.PropRead.propify`), and which ones it refuses (`Inox.PropRead.gaps`). Before the types of
the uninterpreted functions, of the fields of generic datatypes, of the results of generic
functions and of the maps and bags were inferred, examples 2 to 8 were read as Boolean equalities
and memberships, which the semantics is stuck on where the values are functions, and nothing was
refused.

The context has the variables `f g : Int => Int`, `b1 b2 : Box[Int => Int]` of a datatype
`Box[A]` of one field `x : A`, a map `m` of functions, a map `mf` and a bag `bf` whose keys and
elements are functions, a set `sf` of functions, and `x y : A` of a type parameter `A`; the
functions are `id[A] : A` and an uninterpreted `h : Int -> (Int => Int)`.
-/

namespace Inox.PropReadExamples

open Inox.Semantics Inox.PropRead

private def II : Ty := .FunctionType [.IntegerType] .IntegerType
private def v (x : String) : Expr := .Variable x
private def S : TySig := TySig.mk [.Constructor "box" "Box" [.Param "x" (.TypeParameter "A")]]
  [("Box", ["A"])] [("id", ["A"], .TypeParameter "A"), ("h", [], II)]
private def Γ : List (Id × Ty) := [("f", II), ("g", II), ("b1", .ADTType "Box" [II]), ("b2", .ADTType "Box" [II]),
  ("m", .MapType .IntegerType II), ("bg", .BagType II), ("mf", .MapType II .IntegerType),
  ("sf", .SetType II), ("bf", .BagType II), ("x", .TypeParameter "A"), ("y", .TypeParameter "A")]
private def isExt (e : Expr) : Bool := match e with | .ExtEquals .. | .ExtElementOfSet .. | .ExtSubsetOf .. => true | _ => false
private def ext (e : Expr) : Bool := isExt (propify true [] S [] 1000 Γ e)
private def gap (ext : Bool) (cmp : List Id) (e : Expr) : Bool := !(gaps S (fun _ => false) cmp false 1000 Γ (propify ext [] S [] 1000 Γ e)).isEmpty
private def i0 := Expr.IntegerLiteral 0
private def i1 := Expr.IntegerLiteral 1
-- 1 (= f g): extensional, and refused without extensional equality
example : ext (.Equals (v "f") (v "g")) = true ∧ gap true [] (.Equals (v "f") (v "g")) = false ∧ gap false [] (.Equals (v "f") (v "g")) = true := by decide +kernel
-- 2 uninterpreted results (= (h 0) (h 1))
example : ext (.Equals (.UninterpretedCall "h" [] [i0]) (.UninterpretedCall "h" [] [i1])) = true := by decide +kernel
-- 3 generic field (= (x b1) (x b2))
example : ext (.Equals (.ADTSelector (v "b1") "x") (.ADTSelector (v "b2") "x")) = true := by decide +kernel
-- 4 generic result (= (id[II] f) (id[II] g))
example : ext (.Equals (.FunctionInvocation "id" [II] [v "f"]) (.FunctionInvocation "id" [II] [v "g"])) = true := by decide +kernel
-- 5 map store
example : ext (.Equals (.MapUpdated (v "m") i0 (v "f")) (.MapUpdated (v "m") i0 (v "g"))) = true := by decide +kernel
-- 6 finite map
example : ext (.Equals (.FiniteMap [] (v "f") .IntegerType II) (.FiniteMap [] (v "g") .IntegerType II)) = true := by decide +kernel
-- 7 bags of functions: extensional equality, but inserting compares elements, refused
example : ext (.Equals (.BagAdd (v "bg") (v "f")) (.BagAdd (v "bg") (v "g"))) = true ∧
  gap true [] (.Equals (.BagAdd (v "bg") (v "f")) (.BagAdd (v "bg") (v "g"))) = true := by decide +kernel
-- 8 membership of an uninterpreted result
example : ext (.ElementOfSet (.UninterpretedCall "h" [] [i0]) (v "sf")) = true := by decide +kernel
-- 9 multiplicity of a function in a bag: refused
example : gap true [] (.Equals (.MultiplicityInBag (v "f") (v "bf")) i1) = true := by decide +kernel
-- 10 map with function keys: refused
example : gap true [] (.Equals (.MapApply (v "mf") (v "f")) i1) = true := by decide +kernel
-- 11 set of two functions, which is built without comparing them: kept; the difference of two sets
-- of functions: refused
example : gap true [] (.ExtElementOfSet (v "f") (.FiniteSet [v "f", v "g"] II)) = false ∧
  gap true [] (.ExtElementOfSet (v "f") (.SetUnion (.SetAdd (v "sf") (v "f")) (v "sf"))) = false ∧
  gap true [] (.ExtElementOfSet (v "f") (.SetDifference (v "sf") (v "sf"))) = true := by decide +kernel
-- a constructor of fields without functions: compared without extensional equality; not one of functions
example : gap false [] (.Equals (v "b1") (.ADT "box" [.IntegerType] [i0])) = false ∧
  gap false [] (.Equals (v "b1") (.ADT "box" [II] [v "f"])) = true := by decide +kernel
-- 12 generic comparison (= x y) at A: kept, and a call of a comparing function at functions refused
example : gap true [] (.Equals (v "x") (v "y")) = false ∧
  gap true ["eqA"] (.FunctionInvocation "eqA" [II] [v "f", v "g"]) = true ∧
  gap true ["eqA"] (.FunctionInvocation "eqA" [.IntegerType] [i0, i1]) = false := by decide +kernel
-- the function eqA[A](x y : A) = (x = y) compares values of its type parameter
example : cmpFuns S (fun _ => false) [("eqA", ["A"], [("x", .TypeParameter "A"), ("y", .TypeParameter "A")], .Equals (v "x") (v "y"))] 3 [] = ["eqA"] := by decide +kernel
-- 13 unknown operand types: refused
example : gap true [] (.Equals (v "u") (v "w")) = true := by decide +kernel
-- integers: kept
example : gap true [] (.Equals (v "u") i0) = false := by decide +kernel

end Inox.PropReadExamples
