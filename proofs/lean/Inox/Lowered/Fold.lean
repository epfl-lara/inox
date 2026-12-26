/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds

@[expose] public section

/-!
# Constructions and premises that the lowering folds

Inox lowers a function value with a precondition to a construction of the lambdas of its body and of
its precondition, and simplifies the selections of the fields of such constructions, and the
implications whose premise is a precondition `λ x. true`, at any depth: in the bodies of quantifiers
and in the propositions that the bodies of functions assume, too. The lowering reads the expressions
before these simplifications: a selection of a field of a construction is lowered as the argument of
the construction (`LSig.selAt`), an implication whose premise is `true` as its conclusion
(`LSig.trueB`), and a conditional with a Boolean literal as a branch as a conjunction or a disjunction
(`iteFold`).
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The position of the field `f` among those of the constructor `c` at the type arguments `tps`, where
no graph answers its selections. -/
def LSig.fieldAt (S : LSig) (c : Id) (tps : List Ty) (f : Id) : Option Nat :=
  if S.quotf f then none else
  match S.kinds c tps with
  | some (i, _) => match S.shapes i with
    | some cs => match cs.find? (·.1 == c) with
      | some (_, fns) => if fns.contains f && cs.all (fun p => p.1 != c || p.2 == fns) then
          some (fns.idxOf f) else none
      | none => none
    | none => none
  | none => none

/-- The argument that the field `f` of the construction of `c` with the arguments `as` is, where the
others always have values, and the construction too. -/
def LSig.selAt (S : LSig) (Γ : Id → Option (Expr × LK)) (c : Id) (tps : List Ty) (as : List Expr)
    (f : Id) : Option Expr :=
  if S.noInvB c tps then match S.fieldAt c tps f with
    | some j => if (as.take j).all (totalB 1000 Γ · .any) && (as.drop (j + 1)).all (totalB 1000 Γ · .any)
        then as[j]? else none
    | none => none
  else none

/-- The lambda that `e` is, in at most `n` selections of fields of constructions. -/
def LSig.asLam (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Option (List Param × Expr)
  | _, .Lambda ps b => if S.betas (.Lambda ps b) then some (ps, b) else none
  | n + 1, .ADTSelector (.ADT c tps as) f => match S.selAt Γ c tps as f with
    | some a => S.asLam Γ n a
    | none => none
  | _, _ => none

/-- Whether `e` is true wherever it has a value, and always has one with enough fuel: `true`, the
application of a lambda that returns it to arguments that always have values, or the conjunction of
such expressions. -/
def LSig.trueB (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Bool
  | _, .BooleanLiteral b => b
  | _, .Application g es => es.all (totalB 1000 Γ · .any) && match S.asLam Γ 100 g with
    | some (ps, .BooleanLiteral true) => ps.length == es.length
    | _ => false
  | n + 1, .And es => es.all (S.trueB Γ n)
  | _, _ => false

/-- The conjunction or the disjunction of `es`. -/
def junct (j : Bool) (es : List Expr) : Expr := if j then .And es else .Or es

/-- The two operands of the conjunction (`true`) or of the disjunction (`false`) that a conditional with
a Boolean literal as a branch is, where its other branch, the second of them, is a Boolean. -/
def iteFold : Expr → Option (Bool × Expr × Expr)
  | .IfExpr c a (.BooleanLiteral false) => some (true, c, a)
  | .IfExpr c a (.BooleanLiteral true) => some (false, .Not c, a)
  | .IfExpr c (.BooleanLiteral true) b => some (false, c, b)
  | .IfExpr c (.BooleanLiteral false) b => some (true, .Not c, b)
  | _ => none

/-- `es` is what a conjunction or a disjunction has of its operand `a`: `a` itself, or the operands of `a`,
where it is one too. -/
def Spread (j : Bool) (a : Expr) (es : List Expr) : Prop := es = [a] ∨ a = junct j es

/-- The operand that `es` is spread from. -/
def unspread (j : Bool) : List Expr → Expr
  | [a] => a
  | es => junct j es

theorem unspread_spec (j : Bool) (es : List Expr) : Spread j (unspread j es) es := by
  unfold unspread
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The operands of a conjunction or of a disjunction. -/
def junctOf (j : Bool) : Expr → Option (List Expr)
  | .And es => if j then some es else none
  | .Or es => if j then none else some es
  | _ => none

theorem junctOf_eq {j : Bool} {e : Expr} {es : List Expr} (h : junctOf j e = some es) : e = junct j es := by
  unfold junctOf at h
  split at h <;> first | cases h | (cases j <;> simp at h; subst h; rfl)

/-- The check of an expression that the lowering folds, with the check `chk` of what it folds it
to. -/
def ctorArm (S : LSig) (chk : (Id → Option (Expr × LK)) → Expr → Expr → LK → Bool)
    (Γ : Id → Option (Expr × LK)) (e e' : Expr) (k : LK) : Bool :=
  match e with
  | .ADTSelector (.ADT c tps as) f => match S.selAt Γ c tps as f with
    | some a => chk Γ a e' k
    | none => false
  | .Implies a b => Sub .bool k && S.trueB Γ 100 a && chk Γ b e' .bool
  | .IfExpr _ _ _ => Sub .prim k && match iteFold e with
    | some (j, c, a) => match junctOf j e' with
      | some es => (List.range (es.length + 1)).any fun i =>
          chk Γ c (unspread j (es.take i)) .any &&
            (chk Γ a (unspread j (es.drop i)) .bool ||
              boolHead a && chk Γ a (unspread j (es.drop i)) .any)
      | none => false
    | none => false
  | _ => false

end Inox.Lowered
