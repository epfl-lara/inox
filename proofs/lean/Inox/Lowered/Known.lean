/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BoolFacts
public import Inox.ExprEq
public import Inox.Lowered.Kinds
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Branches that the conditions around them decide

Inox simplifies a conditional whose condition is known where it is evaluated to its branch: one that
an enclosing condition repeats, or a test of a constructor that those around it leave no choice of,
such as the last case of a match on all the constructors of a sort, whose error the query then
doesn't have. `known` takes these branches in an expression of the input, which evaluates as it does
(`known_eval`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Bridge (boolFacts)

/-- The instance of a datatype that the values of an expression are of, where its variables have
values of the instances of `cx`. -/
def dataAt (S : LSig) (cx : Id → Option Id) : Expr → Option Id
  | .Variable x => cx x
  | .Assume _ a => dataAt S cx a
  | .ADTSelector a f => if S.quotf f then none else match dataAt S cx a with
    | some i => match S.fieldKinds i f with
      | some (.data j) => some j
      | _ => none
    | none => none
  | _ => none

/-- The expression is a variable. -/
def isVarE : Expr → Bool
  | .Variable _ => true
  | _ => false

/-- The fact `p` says of the value of `a` whether it is of a constructor, which `ok` accepts with the
answer. -/
def testOf (a : Expr) (ok : Id → Bool → Bool) (p : Expr × Bool) : Bool :=
  match p.1 with
  | .IsConstructor a' c => ok c p.2 && exprBeq a' a
  | _ => false

/-- The value of the condition `c` where the facts `Φ` hold, if they decide it: it is one of them, or
a test of a constructor of a value that they say is of another, or of none of the others. -/
def decided (S : LSig) (cx : Id → Option Id) (Φ : List (Expr × Bool)) (c : Expr) : Option Bool :=
  match Φ.find? (fun p => exprBeq p.1 c) with
  | some p => some p.2
  | none => match c with
    | .BooleanLiteral b => some b
    | .IsConstructor a c =>
      if Φ.any (testOf a fun c' b => b && c' != c) then some false
      else match (dataAt S cx a).bind S.shapes with
        | some cs =>
          if (isVarE a || Φ.any (testOf a fun _ _ => true)) &&
              cs.all (fun q => q.1 == c || Φ.any (testOf a fun c' b => !b && c' == q.1)) then some true
          else none
        | none => none
    | _ => none

mutual
/-- The expression with the branches of its conditionals whose conditions the facts `Φ` and the
conditions around them decide, where its variables have values of the instances of `cx`. -/
def known (S : LSig) : (Id → Option Id) → List (Expr × Bool) → Expr → Expr
  | cx, Φ, .IfExpr c a b => match decided S cx Φ c with
    | some true => known S cx Φ a
    | some false => known S cx Φ b
    | none => .IfExpr (known S cx Φ c) (known S cx (boolFacts c true ++ Φ) a)
        (known S cx (boolFacts c false ++ Φ) b)
  | cx, Φ, .Assume p a => .Assume (known S cx Φ p) (known S cx (boolFacts p true ++ Φ) a)
  | cx, Φ, .Implies a b => .Implies (known S cx Φ a) (known S cx (boolFacts a true ++ Φ) b)
  | cx, Φ, .Not a => .Not (known S cx Φ a)
  | cx, Φ, .And es => .And (knownL S true cx Φ es)
  | cx, Φ, .Or es => .Or (knownL S false cx Φ es)
  | cx, Φ, .Let x v b => .Let x (known S cx Φ v)
      (known S (fun y => if y = x then dataAt S cx v else cx y)
        (Φ.filter fun p => !occurs_free x p.1) b)
  | _, _, e => e

/-- `known` of the operands of a conjunction (`r` is `true`) or of a disjunction (`false`), each
evaluated where those before it have the value `r`. -/
def knownL (S : LSig) (r : Bool) : (Id → Option Id) → List (Expr × Bool) → List Expr → List Expr
  | _, _, [] => []
  | cx, Φ, e :: es => known S cx Φ e :: knownL S r cx (boolFacts e r ++ Φ) es
end

/-- The instances of the datatypes of the variables of a context of the lowering. -/
def dataCtx (Γ : Id → Option (Expr × LK)) : Id → Option Id := fun x => match Γ x with
  | some (_, .data i) => some i
  | _ => none

/-- Expressions that `known` reads the operands of, with the conditions of others of them. -/
def guards : Expr → Bool
  | .IfExpr _ _ _ | .Assume _ _ | .Implies _ _ | .And _ | .Or _ | .Let _ _ _ => true
  | _ => false

theorem guards_prop {e : Expr} (h : guards e = true) : Inox.FMono.propForm e = false := by
  cases e <;> first | rfl | cases h

/-- The expression with the branches that its conditions decide, where these are any. -/
def known? (S : LSig) (Γ : Id → Option (Expr × LK)) (e : Expr) : Option Expr :=
  if guards e then
    let e2 := known S (dataCtx Γ) [] e
    if exprBeq e2 e then none else some e2
  else none

theorem known?_spec {S : LSig} {Γ : Id → Option (Expr × LK)} {e e2 : Expr}
    (h : known? S Γ e = some e2) :
    Inox.FMono.propForm e = false ∧ known S (dataCtx Γ) [] e = e2 := by
  unfold known? at h
  split at h
  · next hg =>
    simp only at h
    split at h
    · cases h
    · cases h; exact ⟨guards_prop hg, rfl⟩
  · cases h

end Inox.Lowered
