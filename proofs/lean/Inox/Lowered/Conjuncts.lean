/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Lower

/-!
# The conjuncts of the query

An input's constraints become one conjunct of the query: the first constraint, under the
assumption of the typings of the variables (`guards`, which hold of the values of their types)
and of the other constraints, which hold in a solution. `lowerC` gives that conjunct. An
assumption that is a conjunction of one expression is that expression, as Inox prints it, and
an assumption that is `true` is left out.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- What an assumption `p'` is, as Inox prints it: a conjunction of one expression is that
expression, and `true` is no assumption. -/
def asmOf : Expr → Option Expr
  | .BooleanLiteral true => none
  | .And [.BooleanLiteral true] => none
  | .And [a] => some a
  | p => some p

/-- The assumptions `ps`, lowered, as Inox prints them. -/
def lowerAsms (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | p :: ps => do
    let p' ← atK (lower S lc n Γ p) .any
    let ps' ← lowerAsms S lc n Γ ps
    pure ((asmOf p').toList ++ ps')

/-- The conjunct of the query that the constraints `cs` of the input are lowered to, under the
typings `guards`. -/
def lowerC (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) (guards : List Expr) : List Expr → Option Expr
  | [] => none
  | c :: cs => do
    let c' ← atK (lower S lc n Γ c) .any
    let as ← lowerAsms S lc n Γ (guards ++ cs)
    pure (as.foldr .Assume c')

end Inox.Lowered
