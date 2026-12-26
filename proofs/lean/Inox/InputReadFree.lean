/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputPrint
import all Inox.InputPrint
import all Inox.Input
import all Inox.Semantics

@[expose] public section

/-!
# The free variables of what a print reads back as

What the reader reads the print of an expression as (`readBack`) has the free variables of the
expression (`fv_readBack`): it rebuilds each node with the same operands, as the connective of
propositions or of Booleans that the reader tells (`mkIte`, …), a sum or a product nested
otherwise, a set and a map as insertions and updates, a literal as the negation or the unsigned
view of another, and the remainder and the modulo swapped, none of which changes the variables
that occur free. The only types that it changes are those of the bags of one pair, which it takes
from the context (`bagElemTy`): `BagTysOk` asks that they be the bags' own. It also asks that no
union or conditional print as the unions of a bag of several pairs (`NoChain`), which the reader
reads as the bag of the pairs, without the conditions that compare their keys.
-/

namespace Inox.InputPrint
open Inox.Semantics Inox.Input

mutual
/-- Each bag of one pair in `e` has the type of its elements that the reader gives it. -/
def BagTysOk (N : Names) (c : Ctx) : Expr → Prop
  | .Assume a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Variable _ => True
  | .Let _ a1 a2 => BagTysOk N c a1 ∧ BagTysOk N c a2
  | .Application a0 a1 => BagTysOk N c a0 ∧ BagTysOks N c a1
  | .Lambda _ a1 => BagTysOk N c a1
  | .Forall _ a1 => BagTysOk N c a1
  | .UninterpretedCall _ _ a2 => BagTysOks N c a2
  | .Error => True
  | .FunctionInvocation _ _ a2 => BagTysOks N c a2
  | .IfExpr a0 a1 a2 => NoChain N (.IfExpr a0 a1 a2) ∧ BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .CharLiteral _ => True
  | .BVLiteral _ _ _ => True
  | .IntegerLiteral _ => True
  | .FractionLiteral _ _ => True
  | .FPLiteral _ _ _ => True
  | .BooleanLiteral _ => True
  | .StringLiteral _ => True
  | .UnitLiteral => True
  | .RoundNearestTiesToEven => True
  | .RoundNearestTiesToAway => True
  | .RoundTowardPositive => True
  | .RoundTowardNegative => True
  | .RoundTowardZero => True
  | .ADT _ _ a2 => BagTysOks N c a2
  | .IsConstructor a0 _ => BagTysOk N c a0
  | .ADTSelector a0 _ => BagTysOk N c a0
  | .Equals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .And a0 => BagTysOks N c a0
  | .Or a0 => BagTysOks N c a0
  | .Implies a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Not a0 => BagTysOk N c a0
  | .StringConcat a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .SubString a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .StringLength a0 => BagTysOk N c a0
  | .Plus a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Minus a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .UMinus a0 => BagTysOk N c a0
  | .Times a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Division a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Remainder a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Modulo a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .LessThan a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .GreaterThan a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .LessEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .GreaterEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVNot a0 => BagTysOk N c a0
  | .BVAnd a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVOr a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVXor a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVShiftLeft a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVAShiftRight a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVLShiftRight a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BVNarrowingCast a0 _ => BagTysOk N c a0
  | .BVWideningCast a0 _ => BagTysOk N c a0
  | .BVUnsignedToSigned a0 => BagTysOk N c a0
  | .BVSignedToUnsigned a0 => BagTysOk N c a0
  | .BVToInt a0 => BagTysOk N c a0
  | .IntToBV _ _ a2 => BagTysOk N c a2
  | .FPEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPAdd a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .FPSub a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .FPUMinus a0 => BagTysOk N c a0
  | .FPFMA a0 a1 a2 a3 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2 ∧ BagTysOk N c a3
  | .FPMul a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .FPDiv a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .FPAbs a0 => BagTysOk N c a0
  | .FPMax a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPMin a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPRound a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .Sqrt a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPCast _ _ a2 a3 => BagTysOk N c a2 ∧ BagTysOk N c a3
  | .FPFromBinary _ _ a2 => BagTysOk N c a2
  | .FPToBV _ _ a2 a3 => BagTysOk N c a2 ∧ BagTysOk N c a3
  | .FPToReal a0 => BagTysOk N c a0
  | .FPLessThan a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPGreaterThan a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPLessEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPGreaterEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FPIsZero a0 => BagTysOk N c a0
  | .FPIsInfinite a0 => BagTysOk N c a0
  | .FPIsNaN a0 => BagTysOk N c a0
  | .FPIsNegative a0 => BagTysOk N c a0
  | .FPIsPositive a0 => BagTysOk N c a0
  | .FPIsNormal a0 => BagTysOk N c a0
  | .FPIsSubnormal a0 => BagTysOk N c a0
  | .Tuple a0 => BagTysOks N c a0
  | .TupleSelect a0 _ => BagTysOk N c a0
  | .FiniteSet a0 _ => BagTysOks N c a0
  | .SetAdd a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .ElementOfSet a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .SubsetOf a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .SetIntersection a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .SetUnion a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .SetDifference a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FiniteBag a0 a1 => BagTysPairs N c a0 ∧ (a0.length = 1 → bagElemTy c = a1)
  | .BagAdd a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .MultiplicityInBag a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BagIntersection a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BagUnion a0 a1 => NoChain N (.BagUnion a0 a1) ∧ BagTysOk N c a0 ∧ BagTysOk N c a1
  | .BagDifference a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .FiniteMap a0 a1 _ _ => BagTysPairs N c a0 ∧ BagTysOk N c a1
  | .MapApply a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .MapUpdated a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .MapMerge a0 a1 a2 => BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .PropAnd a0 => BagTysOks N c a0
  | .PropOr a0 => BagTysOks N c a0
  | .PropImplies a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .PropNot a0 => BagTysOk N c a0
  | .PropEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .PropIf a0 a1 a2 => NoChain N (.PropIf a0 a1 a2) ∧ BagTysOk N c a0 ∧ BagTysOk N c a1 ∧ BagTysOk N c a2
  | .PropAssume a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .ExtEquals a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .ExtElementOfSet a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1
  | .ExtSubsetOf a0 a1 => BagTysOk N c a0 ∧ BagTysOk N c a1

def BagTysOks (N : Names) (c : Ctx) : List Expr → Prop
  | [] => True
  | e :: es => BagTysOk N c e ∧ BagTysOks N c es

def BagTysPairs (N : Names) (c : Ctx) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => BagTysOk N c a ∧ BagTysOk N c b ∧ BagTysPairs N c ps
end

section
variable (x : Id)

theorem fv_mkAssume (a b : Expr) (props vars : List Id) :
    occurs_free x (Input.mkAssume a b props vars) = (occurs_free x a || occurs_free x b) := by
  unfold Input.mkAssume; split <;> simp only [occurs_free]

theorem fv_mkIte (a b d : Expr) (props vars : List Id) :
    occurs_free x (Input.mkIte a b d props vars) =
      (occurs_free x a || (occurs_free x b || occurs_free x d)) := by
  unfold Input.mkIte; split <;> simp only [occurs_free]

theorem fv_mkEquals (a b : Expr) (props vars : List Id) :
    occurs_free x (Input.mkEquals a b props vars) = (occurs_free x a || occurs_free x b) := by
  unfold Input.mkEquals; split <;> simp only [occurs_free]

theorem fv_mkImplies (a b : Expr) (props vars : List Id) :
    occurs_free x (Input.mkImplies a b props vars) = (occurs_free x a || occurs_free x b) := by
  unfold Input.mkImplies; split <;> simp only [occurs_free]

theorem fv_mkNot (a : Expr) (props vars : List Id) :
    occurs_free x (Input.mkNot a props vars) = occurs_free x a := by
  unfold Input.mkNot; split <;> simp only [occurs_free]

theorem fv_mkAnd (es : List Expr) (props vars : List Id) :
    occurs_free x (Input.mkAnd es props vars) = occurs_free_exprs x es := by
  unfold Input.mkAnd; split <;> simp only [occurs_free]

theorem fv_mkOr (es : List Expr) (props vars : List Id) :
    occurs_free x (Input.mkOr es props vars) = occurs_free_exprs x es := by
  unfold Input.mkOr; split <;> simp only [occurs_free]

theorem fv_plusNest : ∀ (l : List Expr), occurs_free x (plusNest l) = l.any (occurs_free x)
  | [] => by simp only [plusNest, occurs_free, List.any_nil]
  | [a] => by simp only [plusNest, List.any_cons, List.any_nil, Bool.or_false]
  | a :: b :: l => by
    simp only [plusNest, occurs_free, fv_plusNest (b :: l), List.any_cons]

theorem fv_timesNest : ∀ (l : List Expr), occurs_free x (timesNest l) = l.any (occurs_free x)
  | [] => by simp only [timesNest, occurs_free, List.any_nil]
  | [a] => by simp only [timesNest, List.any_cons, List.any_nil, Bool.or_false]
  | a :: b :: l => by
    simp only [timesNest, occurs_free, fv_timesNest (b :: l), List.any_cons]

theorem any_plusSpine : ∀ (e : Expr), (plusSpine e).any (occurs_free x) = occurs_free x e
  | .Plus a b => by rw [plusSpine, List.any_cons, any_plusSpine b, occurs_free]
  | e => by
    unfold plusSpine
    split
    · rename_i a b; rw [List.any_cons, any_plusSpine b, occurs_free]
    · rw [List.any_cons, List.any_nil, Bool.or_false]

theorem any_timesSpine : ∀ (e : Expr), (timesSpine e).any (occurs_free x) = occurs_free x e
  | .Times a b => by rw [timesSpine, List.any_cons, any_timesSpine b, occurs_free]
  | e => by
    unfold timesSpine
    split
    · rename_i a b; rw [List.any_cons, any_timesSpine b, occurs_free]
    · rw [List.any_cons, List.any_nil, Bool.or_false]

theorem any_plusSpine_if (b : Bool) (e : Expr) :
    (if b then plusSpine e else [e]).any (occurs_free x) = occurs_free x e := by
  split
  · exact any_plusSpine x e
  · simp only [List.any_cons, List.any_nil, Bool.or_false]

theorem any_timesSpine_if (b : Bool) (e : Expr) :
    (if b then timesSpine e else [e]).any (occurs_free x) = occurs_free x e := by
  split
  · exact any_timesSpine x e
  · simp only [List.any_cons, List.any_nil, Bool.or_false]

/-- A fold that adds the free variables of each element to those of the expression it builds. -/
theorem fv_foldl {α : Type} (F : Expr → α → Expr) (g : α → Bool)
    (hF : ∀ m p, occurs_free x (F m p) = (occurs_free x m || g p)) :
    ∀ (l : List α) (m : Expr), occurs_free x (l.foldl F m) = (occurs_free x m || l.any g)
  | [], m => by simp only [List.foldl_nil, List.any_nil, Bool.or_false]
  | p :: l, m => by
    rw [List.foldl_cons, fv_foldl F g hF l, hF, List.any_cons, Bool.or_assoc]

theorem exprs_any : ∀ (es : List Expr), occurs_free_exprs x es = es.any (occurs_free x)
  | [] => rfl
  | e :: es => by rw [occurs_free_exprs, exprs_any es, List.any_cons]

/-- The free variables of an entry. -/
def fvPair (p : ExprPair) : Bool :=
  match p with
  | .ExprPair a b => occurs_free x a || occurs_free x b

theorem entries_any : ∀ (ps : List ExprPair), occurs_free_entries x ps = ps.any (fvPair x)
  | [] => rfl
  | .ExprPair a b :: ps => by rw [occurs_free_entries, entries_any ps, List.any_cons, fvPair]

end

theorem readBackPairs_len (N : Names) (c : Ctx) :
    ∀ (ps : List ExprPair), (readBackPairs N c ps).length = ps.length
  | [] => rfl
  | .ExprPair _ _ :: ps => by simp only [readBackPairs, List.length_cons, readBackPairs_len N c ps]

mutual
/-- What the reader reads the print of an expression as has the free variables of the
expression. -/
theorem fv_readBack (N : Names) (c : Ctx) (x : Id) :
    ∀ (e : Expr), BagTysOk N c e → occurs_free x (readBack N c e) = occurs_free x e
  | .Assume a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkAssume, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .Variable _, _ => by simp only [readBack, occurs_free]
  | .Let _ a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a1 h.1, fv_readBack N c x a2 h.2]
  | .Application a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBacks N c x a1 h.2]
  | .Lambda _ a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a1 h]
  | .Forall _ a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a1 h]
  | .UninterpretedCall _ _ a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBacks N c x a2 h]
  | .Error, _ => by simp only [readBack, occurs_free]
  | .FunctionInvocation _ _ a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBacks N c x a2 h]
  | .IfExpr a0 a1 a2, h => by
    simp only [BagTysOk] at h
    rw [readBack, flatBag_of_noChain _ h.1]
    simp only [occurs_free, fv_mkIte, fv_readBack N c x a0 h.2.1, fv_readBack N c x a1 h.2.2.1,
      fv_readBack N c x a2 h.2.2.2]
  | .CharLiteral _, _ => by simp only [readBack, occurs_free]
  | .FractionLiteral _ _, _ => by simp only [readBack, occurs_free]
  | .FPLiteral _ _ _, _ => by simp only [readBack, occurs_free]
  | .BooleanLiteral _, _ => by simp only [readBack, occurs_free]
  | .StringLiteral _, _ => by simp only [readBack, occurs_free]
  | .UnitLiteral, _ => by simp only [readBack, occurs_free]
  | .RoundNearestTiesToEven, _ => by simp only [readBack, occurs_free]
  | .RoundNearestTiesToAway, _ => by simp only [readBack, occurs_free]
  | .RoundTowardPositive, _ => by simp only [readBack, occurs_free]
  | .RoundTowardNegative, _ => by simp only [readBack, occurs_free]
  | .RoundTowardZero, _ => by simp only [readBack, occurs_free]
  | .ADT _ _ a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBacks N c x a2 h]
  | .IsConstructor a0 _, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .ADTSelector a0 _, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .Equals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkEquals, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .And a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkAnd, fv_readBacks N c x a0 h]
  | .Or a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkOr, fv_readBacks N c x a0 h]
  | .Implies a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkImplies, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .Not a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkNot, fv_readBack N c x a0 h]
  | .StringConcat a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .SubString a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .StringLength a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .Minus a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .UMinus a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .Division a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .LessThan a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .GreaterThan a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .LessEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .GreaterEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVNot a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .BVAnd a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVOr a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVXor a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVShiftLeft a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVAShiftRight a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVLShiftRight a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BVNarrowingCast a0 _, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .BVWideningCast a0 _, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .BVUnsignedToSigned a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .BVSignedToUnsigned a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .BVToInt a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPAdd a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .FPSub a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .FPUMinus a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPFMA a0 a1 a2 a3, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2.1, fv_readBack N c x a3 h.2.2.2]
  | .FPMul a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .FPDiv a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .FPAbs a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPMax a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPMin a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPRound a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .Sqrt a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPCast _ _ a2 a3, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a2 h.1, fv_readBack N c x a3 h.2]
  | .FPFromBinary _ _ a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a2 h]
  | .FPToBV _ _ a2 a3, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a2 h.1, fv_readBack N c x a3 h.2]
  | .FPToReal a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPLessThan a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPGreaterThan a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPLessEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPGreaterEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .FPIsZero a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPIsInfinite a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPIsNaN a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPIsNegative a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPIsPositive a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPIsNormal a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .FPIsSubnormal a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .Tuple a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBacks N c x a0 h]
  | .TupleSelect a0 _, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h]
  | .SetAdd a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .ElementOfSet a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .SubsetOf a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .SetIntersection a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .SetUnion a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .SetDifference a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BagAdd a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .MultiplicityInBag a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BagIntersection a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .BagUnion a0 a1, h => by
    simp only [BagTysOk] at h
    rw [readBack, flatBag_of_noChain _ h.1]
    simp only [occurs_free, fv_readBack N c x a0 h.2.1, fv_readBack N c x a1 h.2.2]
  | .BagDifference a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .MapApply a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .MapUpdated a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .MapMerge a0 a1 a2, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2.1, fv_readBack N c x a2 h.2.2]
  | .PropAnd a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkAnd, fv_readBacks N c x a0 h]
  | .PropOr a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkOr, fv_readBacks N c x a0 h]
  | .PropImplies a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkImplies, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .PropNot a0, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkNot, fv_readBack N c x a0 h]
  | .PropEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkEquals, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .PropIf a0 a1 a2, h => by
    simp only [BagTysOk] at h
    rw [readBack, flatBag_of_noChain _ h.1]
    simp only [occurs_free, fv_mkIte, fv_readBack N c x a0 h.2.1, fv_readBack N c x a1 h.2.2.1,
      fv_readBack N c x a2 h.2.2.2]
  | .PropAssume a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkAssume, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .ExtEquals a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_mkEquals, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .ExtElementOfSet a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .ExtSubsetOf a0 a1, h => by
    simp only [BagTysOk] at h
    simp only [readBack, occurs_free, fv_readBack N c x a0 h.1, fv_readBack N c x a1 h.2]
  | .Plus a b, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    split
    · rw [fv_plusNest, List.any_append, any_plusSpine_if, any_plusSpine_if, occurs_free,
        fv_readBack N c x a h.1, fv_readBack N c x b h.2]
    · simp only [occurs_free, fv_readBack N c x a h.1, fv_readBack N c x b h.2]
  | .Times a b, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    split
    · rw [fv_timesNest, List.any_append, any_timesSpine_if, any_timesSpine_if, occurs_free,
        fv_readBack N c x a h.1, fv_readBack N c x b h.2]
    · simp only [occurs_free, fv_readBack N c x a h.1, fv_readBack N c x b h.2]
  | .Remainder a b, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    split <;> simp only [occurs_free, fv_readBack N c x a h.1, fv_readBack N c x b h.2]
  | .Modulo a b, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    split <;> simp only [occurs_free, fv_readBack N c x a h.1, fv_readBack N c x b h.2]
  | .BVLiteral s _ _, _ => by
    simp only [readBack]
    cases s <;> simp only [occurs_free, Bool.false_eq_true, ite_false, ite_true]
  | .IntegerLiteral i, _ => by
    simp only [readBack]
    split <;> simp only [occurs_free]
  | .IntToBV _ s a, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    cases s <;> simp only [occurs_free, Bool.false_eq_true, ite_false, ite_true,
      fv_readBack N c x a h]
  | .FiniteSet es t, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    rw [fv_foldl x Expr.SetAdd (occurs_free x) (fun m p => by rw [occurs_free]),
      ← exprs_any, fv_readBacks N c x es h]
    simp only [occurs_free, occurs_free_exprs, Bool.false_or, Bool.or_comm]
  | .FiniteMap ps d k v, h => by
    simp only [BagTysOk] at h
    simp only [readBack]
    rw [fv_foldl x _ (fvPair x) (fun m p => by cases p; simp only [occurs_free, fvPair]),
      ← entries_any, fv_readBackPairs N c x ps h.1]
    simp only [occurs_free, occurs_free_entries, Bool.false_or, fv_readBack N c x d h.2,
      Bool.or_comm]
  | .FiniteBag ps t, h => by
    simp only [BagTysOk] at h
    have hl := fv_readBackPairs N c x ps h.1
    have hn := readBackPairs_len N c ps
    simp only [readBack]
    rcases hq : readBackPairs N c ps with _ | ⟨p, _ | ⟨p', qs⟩⟩ <;> simp only [hq] at hl hn ⊢
    · simp only [occurs_free, ← hl]
    · rw [h.2 (by rw [← hn]; rfl)]
      simp only [occurs_free, ← hl]
    · simp only [occurs_free, ← hl]

theorem fv_readBacks (N : Names) (c : Ctx) (x : Id) :
    ∀ (es : List Expr), BagTysOks N c es →
      occurs_free_exprs x (readBacks N c es) = occurs_free_exprs x es
  | [], _ => rfl
  | e :: es, h => by
    simp only [BagTysOks] at h
    simp only [readBacks, occurs_free_exprs, fv_readBack N c x e h.1, fv_readBacks N c x es h.2]

theorem fv_readBackPairs (N : Names) (c : Ctx) (x : Id) :
    ∀ (ps : List ExprPair), BagTysPairs N c ps →
      occurs_free_entries x (readBackPairs N c ps) = occurs_free_entries x ps
  | [], _ => rfl
  | .ExprPair a b :: ps, h => by
    simp only [BagTysPairs] at h
    simp only [readBackPairs, occurs_free_entries, fv_readBack N c x a h.1,
      fv_readBack N c x b h.2.1, fv_readBackPairs N c x ps h.2.2]
end

end Inox.InputPrint
