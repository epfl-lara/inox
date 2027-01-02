/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmInput
import all Inox.Semantics

@[expose] public section

/-!
# A program that assumes something about a function value

`h(f) = assume(forall x. f(x) > 0) f(0)`, of integers, passes the check of what programs assume (`asmsChecked`), so what it
assumes holds alike of equal function values with any oracle of the theorems (`asmsAlike_example`). It
does assume something about function values (`asmsFixed`).

So does `h(f) = assume(forall x. f(x) > c(x)) f(0)`, where `c` is uninterpreted, if its interpretation calls `g`, or assumes something
about a function itself (`checked_unint`, `checked_interp`). It doesn't if the interpretation calls `h`, which assumes something of `c`
(`recursive_interp`).
-/

namespace Inox.Joined.AsmExample

open Inox.Semantics

/-- `Int => Int` -/
def fnTy : Ty := .FunctionType [.IntegerType] .IntegerType

/-- `forall x. f(x) > 0` -/
def positive : Expr :=
  .Forall [.Param "x" .IntegerType] (.GreaterThan (.Application (.Variable "f") [.Variable "x"]) (.IntegerLiteral 0))

/-- The input of the function `h`, without constraints. -/
def input : InputRead :=
  { funs := [.FunDef "h" [] ["f"] [fnTy] .IntegerType (.PropAssume positive (.Application (.Variable "f") [.IntegerLiteral 0]))]
    sigs := [], query := [], vars := [], ctors := [], sorts := [], extEq := true, total := true }

theorem not_fixed : asmsFixed input.program = false := by decide

theorem checked : asmsChecked input = true := by decide

theorem fits : input.SigsFit :=
  ⟨fun _ => ([], [], .UnitType), ⟨fun _ => rfl, fun _ _ _ _ _ _ h => by cases h⟩, ⟨fun _ h => (by cases h), fun _ => rfl⟩⟩

/-- **What `h` assumes of `f` holds alike of equal functions.** -/
theorem asmsAlike_example {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hT : O.Answered)
    (hP : AdmitsPure O input.program) (hLL : LamsListed O input.program (genSig input.program)) : AsmsAlike O input.program :=
  asmsAlike_of_checked hO hR hT hP hLL fits (InterpsPure.wf fun _ _ _ _ _ _ h => by cases h) (fun h => by cases h) checked

/-- The input of `h(f) = assume(forall x. f(x) > c(x)) f(0)` and `g(y) = y + 1`, with `c(z) = body`. -/
def unintInput (body : Expr) : InputRead :=
  { funs := [.FunDef "h" [] ["f"] [fnTy] .IntegerType (.PropAssume (.Forall [.Param "x" .IntegerType]
        (.GreaterThan (.Application (.Variable "f") [.Variable "x"]) (.UninterpretedCall "c" [] [.Variable "x"])))
        (.Application (.Variable "f") [.IntegerLiteral 0])),
      .FunDef "g" [] ["y"] [.IntegerType] .IntegerType (.Plus (.Variable "y") (.IntegerLiteral 1))]
    sigs := [], query := [], vars := [], ctors := [], sorts := [], extEq := true, total := true
    unintTys := [("c", [], .FunctionType [.IntegerType] .IntegerType)]
    interps := [.Interpretation "c" [] ["z"] [.IntegerType] .IntegerType body] }

theorem checked_unint : asmsChecked (unintInput (.FunctionInvocation "g" [] [.Variable "z"])) = true := by decide

/-- `c(z) = let f = (x => z) in assume(forall x. f(x) > 0) z` -/
def assuming : Expr :=
  .Let "f" (.Lambda [.Param "x" .IntegerType] (.Variable "z")) (.PropAssume positive (.Variable "z"))

theorem checked_interp : asmsChecked (unintInput assuming) = true := by decide

/-- `c(z) = h(x => z)` -/
theorem recursive_interp : asmsChecked (unintInput (.FunctionInvocation "h" []
    [.Lambda [.Param "x" .IntegerType] (.Variable "z")])) = false := by decide

end Inox.Joined.AsmExample
