/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section


/-!
# The kind of the value of an expression, as its operation gives it

The lowering gives the operations on primitive values the kind of any primitive value. A lambda
captures a parameter of a function at the kind of the type of the parameter, so that the arguments of
the calls of the function are of that kind: `shapeK` gives the kind of the Booleans, of the strings and
of the bit-vectors that operations give. `Lowered/ShapeSound.lean` proves that values are of
this kind.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The signedness and the width of the bit-vector that `e` gives, where it has a value, with the
variables of the kinds of `Γ`. -/
def bvShape (Γ : Id → Option (Expr × LK)) : Expr → Option (Bool × Int)
  | .Variable x => match Γ x with
    | some (_, .bv s w) => some (s, w)
    | some (_, .sbv w) => some (true, w)
    | _ => none
  | .BVLiteral s w x => if 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat then some (s, w) else none
  | .IntToBV w s _ => if 0 < w then some (s, w) else none
  | .BVUnsignedToSigned a => (bvShape Γ a).map fun p => (true, p.2)
  | .BVSignedToUnsigned a => (bvShape Γ a).map fun p => (false, p.2)
  | .BVNarrowingCast a w | .BVWideningCast a w =>
    if 0 < w then (bvShape Γ a).map fun p => (p.1, w) else none
  | .IfExpr _ a b | .BVAnd a b | .BVOr a b | .BVXor a b => match bvShape Γ a, bvShape Γ b with
    | some p, some p' => if p = p' then some p else none
    | _, _ => none
  | .Plus a _ | .Minus a _ | .Times a _ | .Division a _ | .Remainder a _ | .Modulo a _
  | .UMinus a | .BVNot a | .BVShiftLeft a _ | .BVAShiftRight a _ | .BVLShiftRight a _ => bvShape Γ a
  | _ => none

/-- The first operand of an operation that gives a bit-vector where this operand is one, with the
signedness and the width of the result where they aren't those of the operand. -/
def bvOf : Expr → Option (Expr × Option Bool × Option Int)
  | .Division a _ | .Remainder a _ | .Modulo a _ => some (a, none, none)
  | .BVNarrowingCast a v | .BVWideningCast a v => if 0 < v then some (a, none, some v) else none
  | .BVUnsignedToSigned a => some (a, some true, none)
  | .BVSignedToUnsigned a => some (a, some false, none)
  | _ => none

/-- The kind of the value of `e`, where it has one, as its operation gives it: the Booleans, the
strings for a string, or the bit-vectors of one signedness and width. -/
def shapeK (Γ : Id → Option (Expr × LK)) : Expr → Option LK
  | .And _ | .Or _ | .Implies _ _ | .Not _ | .Equals _ _ | .IsConstructor _ _ | .LessThan _ _
  | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .ElementOfSet _ _ | .SubsetOf _ _ => some .bool
  | .StringLiteral cs => if cs.all fun c => decide (0 ≤ c ∧ c < 196608) then some .str else none
  | e => (bvShape Γ e).map fun p => .bv p.1 p.2

/-- The lowering of kind `k'` of what is lowered to `a` of kind `k`: `a` itself, or its bits where
`a` is the signed view of a bit-vector. -/
def capAt (a : Expr) (k k' : LK) : Option Expr :=
  if k.eqB k' then some a else match a, k, k' with
    | .BVUnsignedToSigned a0, .bv true w, .sbv w' => if w == w' then some a0 else none
    | _, _, _ => none

theorem capAt_spec {a a0 : Expr} {k k' : LK} (h : capAt a k k' = some a0) :
    k = k' ∧ a = a0 ∨ ∃ w, k' = .sbv w ∧ k = .bv true w ∧ a = .BVUnsignedToSigned a0 := by
  unfold capAt at h
  split at h
  · next hk => exact .inl ⟨LK.eqB_eq _ _ hk, Option.some.inj h⟩
  · split at h
    · split at h
      · next hw => cases h; rw [beq_iff_eq.mp hw]; exact .inr ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h

/-- The integer of a signed bit-vector of the width `w` whose unsigned bits are `a'`, as Inox
prints it and Logos reads it: SMT-LIB's `bv2nat` is the integer of the unsigned bits, so the query
has `(ite (bvslt x #b0…0) (- (bv2nat x) 2^w) (bv2nat x))`. -/
def signedInt (a' : Expr) (w : Int) : Expr :=
  .IfExpr (.LessThan (.BVUnsignedToSigned a') (.BVUnsignedToSigned (.BVLiteral false w 0)))
    (.Minus (.BVToInt a') (.IntegerLiteral (2 ^ w.toNat))) (.BVToInt a')

end Inox.Lowered
