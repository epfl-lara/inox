/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Pure expressions of integers and Booleans

The bodies of lambdas, and those of the functions of an assumption that they call, are often
pure: arithmetic, negations, equalities and comparisons of integers. Such an expression of
variables of integers and Booleans has a value wherever the variables have values of their types
(`pv_total`), the value that the semantics gives it (`feval_pv`), and that of its term where the
variables are terms of their values (`trF`, `eval_trF`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## Values -/

/-- The value `v` is an integer or a Boolean of the type `T`. -/
def SimpleV : Value → Ty → Prop
  | .IntV _, .IntegerType => True
  | .BoolV _, .BooleanType => True
  | _, _ => False

/-- The value of the pure expression `e` where the variables have the values `ρ`. -/
def pv (ρ : List (Id × Value)) : Expr → Option Value
  | .Variable x => ρ.lookup x
  | .IntegerLiteral i => some (.IntV i)
  | .BooleanLiteral b => some (.BoolV b)
  | .Plus a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.IntV (i + j))
    | _, _ => none
  | .Minus a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.IntV (i - j))
    | _, _ => none
  | .Times a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.IntV (i * j))
    | _, _ => none
  | .UMinus a => match pv ρ a with
    | some (.IntV i) => some (.IntV (-i))
    | _ => none
  | .Not a => match pv ρ a with
    | some (.BoolV b) => some (.BoolV !b)
    | _ => none
  | .Equals a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i = j)))
    | _, _ => none
  | .LessThan a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i < j)))
    | _, _ => none
  | .LessEquals a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i ≤ j)))
    | _, _ => none
  | .GreaterThan a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (j < i)))
    | _, _ => none
  | .GreaterEquals a b => match pv ρ a, pv ρ b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (j ≤ i)))
    | _, _ => none
  | _ => none

/-- `T` is the type of integers or that of Booleans. -/
def simpleT : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The type of the pure expression `e` of the variables `Γ` of integers and Booleans. -/
def pTy (Γ : List (Id × Ty)) : Expr → Option Ty
  | .Variable x => match Γ.lookup x with
    | some T => if simpleT T then some T else none
    | none => none
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Plus a b | .Minus a b | .Times a b => match pTy Γ a, pTy Γ b with
    | some .IntegerType, some .IntegerType => some .IntegerType
    | _, _ => none
  | .UMinus a => match pTy Γ a with
    | some .IntegerType => some .IntegerType
    | _ => none
  | .Not a => match pTy Γ a with
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Equals a b | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
    match pTy Γ a, pTy Γ b with
    | some .IntegerType, some .IntegerType => some .BooleanType
    | _, _ => none
  | _ => none

/-! ## Terms -/

/-- The term of the pure expression `e` where the variables are the terms `σ`. -/
def trF (σ : List (Id × SmtTerm)) : Expr → SmtTerm
  | .Variable x => (σ.lookup x).getD (.Boolean false)
  | .IntegerLiteral i => .Numeral i
  | .BooleanLiteral b => .Boolean b
  | .Plus a b => .plus (trF σ a) (trF σ b)
  | .Minus a b => .neg (trF σ a) (trF σ b)
  | .Times a b => .mult (trF σ a) (trF σ b)
  | .UMinus a => .uneg (trF σ a)
  | .Not a => .not (trF σ a)
  | .Equals a b => .eq (trF σ a) (trF σ b)
  | .LessThan a b => .lt (trF σ a) (trF σ b)
  | .LessEquals a b => .leq (trF σ a) (trF σ b)
  | .GreaterThan a b => .gt (trF σ a) (trF σ b)
  | .GreaterEquals a b => .geq (trF σ a) (trF σ b)
  | _ => .Boolean false

/-! ## Lookups in zipped lists -/

section Eval
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {n : Int}

end Eval

end Inox.Bridge
