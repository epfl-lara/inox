/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.StepIn

@[expose] public section

/-!
# Steps that are left out inside of lambdas

A step of a simplification that doesn't hold may be left out: any steps that hold will do. The steps
after it then rewrite another term than the simplifier did. Where the step is in a lambda, the later
results have this lambda after the step, and have what the lambda is without it in its place
(`swapLams`): the steps around the lambda hold as before, and the link reads the body of the lambda
with the steps in it (`simpBodies`). Nothing here has to be right for the theorems, as each step that is taken is
checked.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The parts of a term, and the term of other parts. -/
def termParts (e : Expr) : Option ((List Expr → Expr) × List Expr) :=
  match e with
  | .Let x v b => some (fun | [v, b] => .Let x v b | _ => e, [v, b])
  | .Lambda ps b => some (fun | [b] => .Lambda ps b | _ => e, [b])
  | .Forall ps b => some (fun | [b] => .Forall ps b | _ => e, [b])
  | .IfExpr c a b => some (fun | [c, a, b] => .IfExpr c a b | _ => e, [c, a, b])
  | .PropIf c a b => some (fun | [c, a, b] => .PropIf c a b | _ => e, [c, a, b])
  | .Implies a b => some (fun | [a, b] => .Implies a b | _ => e, [a, b])
  | .Assume a b => some (fun | [a, b] => .Assume a b | _ => e, [a, b])
  | .PropAssume a b => some (fun | [a, b] => .PropAssume a b | _ => e, [a, b])
  | .PropImplies a b => some (fun | [a, b] => .PropImplies a b | _ => e, [a, b])
  | .PropEquals a b => some (fun | [a, b] => .PropEquals a b | _ => e, [a, b])
  | .ExtEquals a b => some (fun | [a, b] => .ExtEquals a b | _ => e, [a, b])
  | .ExtElementOfSet a b => some (fun | [a, b] => .ExtElementOfSet a b | _ => e, [a, b])
  | .ExtSubsetOf a b => some (fun | [a, b] => .ExtSubsetOf a b | _ => e, [a, b])
  | .PropNot a => some (fun | [a] => .PropNot a | _ => e, [a])
  | .And es => some (.And, es)
  | .Or es => some (.Or, es)
  | .PropAnd es => some (.PropAnd, es)
  | .PropOr es => some (.PropOr, es)
  | e => view e

/-- The place among the parts of `e` where the position `p` of a step leads, and the position from
there. -/
def partPos (e : Expr) : List Nat → Option (Nat × List Nat)
  | [] => none
  | i :: p => match e, i, p with
    | .Let _ _ _, 1, 0 :: 1 :: p => some (0, p)
    | .Let _ _ _, 2, p => some (1, p)
    | .Lambda _ _, 2, p | .Forall _ _, 2, p => some (0, p)
    | .Let _ _ _, _, _ | .Lambda _ _, _, _ | .Forall _ _, _, _ | _, 0, _ => none
    | _, i + 1, p => some (i, p)

/-- The term `e` with `r` at the position `p`, to the depth `n`. -/
def putTerm (r : Expr) : Nat → List Nat → Expr → Option Expr
  | _, [], _ => some r
  | 0, _, _ => none
  | n + 1, p, e => do
    let (i, p) ← partPos e p
    let (op, es) ← termParts e
    let a ← es[i]?
    return op (es.set i (← putTerm r n p a))

/-- The outermost lambda of `e` that the position `p` is inside of, to the depth `n`. -/
def lamAbove : Nat → List Nat → Expr → Option (List Nat × Expr)
  | 0, _, _ | _, [], _ => none
  | n + 1, p, e => match e with
    | .Lambda _ _ => some ([], e)
    | _ => do
      let (i, q) ← partPos e p
      let (_, es) ← termParts e
      let (q', l) ← lamAbove n q (← es[i]?)
      return (p.take (p.length - q.length) ++ q', l)

/-- The term at the position `p` of `e`, to the depth `n`. -/
def termAt : Nat → List Nat → Expr → Option Expr
  | _, [], e => some e
  | 0, _, _ => none
  | n + 1, p, e => do
    let (i, p) ← partPos e p
    let (_, es) ← termParts e
    termAt n p (← es[i]?)

/-- The term `e` with the lambdas that `T` gives for its outermost ones. -/
def swapLams (T : List (Expr × Expr)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match e with
    | .Lambda _ _ => ((T.find? fun p => exprEq 1000 p.1 e).map (·.2)).getD e
    | _ => match termParts e with
      | some (op, es) => op (es.map (swapLams T n))
      | none => e

/-- The steps of lambdas that are left out: the term with all steps, where it is another one, and the
lambdas of it with those in their places. -/
structure LeftOut where
  all : Option Expr := none
  lams : List (Expr × Expr) := []

/-- The step `s` with the lambdas in its result that the term has. -/
def LeftOut.step (d : LeftOut) (s : Step) : Step :=
  if d.lams.isEmpty then s else { s with result := swapLams d.lams 1000 s.result }

/-- After the step `s` of `e`, which is taken. -/
def LeftOut.taken (d : LeftOut) (s : Step) : LeftOut :=
  { d with all := d.all.map fun a => (putTerm s.result 1000 s.pos a).getD a }

/-- After the step `s` of `e`, which is left out. -/
def LeftOut.leave (d : LeftOut) (e : Expr) (s : Step) : LeftOut :=
  match lamAbove 1000 s.pos e with
  | none => d.taken s
  | some (q, l) =>
    let a := d.all.getD e
    match putTerm s.result 1000 s.pos a with
    | none => d
    | some a => match termAt 1000 q a with
      | some l' => ⟨some a, (l', l) :: d.lams⟩
      | none => { d with all := some a }

end Inox.Joined
