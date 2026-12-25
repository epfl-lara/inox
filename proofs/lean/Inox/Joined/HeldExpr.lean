/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# Held expressions

An expression is held (`heldE Q B`) where its evaluation assumes no proposition, applies no closure
and calls no uninterpreted function, and calls only the functions of `B`. Its closures,
quantifiers and propositions are values, which no evaluation reads. `heldSet` gives the
functions of a program whose bodies are held, as far as it finds them. `Inox/Joined/Held.lean`
proves that held expressions have the same values in the semantics and in the evaluator of the
proofs.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The evaluation of the expression goes through no assumption of a proposition, no
application of a closure and no call of an uninterpreted function, and calls functions of `B`
only. -/
def heldE (Q : Id → Bool) (B : List Id) : Expr → Bool
  | .Assume x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Variable _ => true
  | .Let _ x1 x2 => heldE Q B x1 && heldE Q B x2
  | .Application _ _ => false
  | .Lambda _ _ => true
  | .Forall _ _ => true
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .PropAssume _ _ => false
  | .UninterpretedCall _ _ _ => false
  | .Error => true
  | .FunctionInvocation f _ x2 => B.contains f && heldL Q B x2
  | .IfExpr x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ _ x2 => heldL Q B x2
  | .IsConstructor x0 _ => heldE Q B x0
  | .ADTSelector x0 s => Q s && heldE Q B x0
  | .Equals x0 x1 => heldE Q B x0 && heldE Q B x1
  | .And x0 => heldL Q B x0
  | .Or x0 => heldL Q B x0
  | .Implies x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Not x0 => heldE Q B x0
  | .StringConcat x0 x1 => heldE Q B x0 && heldE Q B x1
  | .SubString x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .StringLength x0 => heldE Q B x0
  | .Plus x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Minus x0 x1 => heldE Q B x0 && heldE Q B x1
  | .UMinus x0 => heldE Q B x0
  | .Times x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Division x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Remainder x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Modulo x0 x1 => heldE Q B x0 && heldE Q B x1
  | .LessThan x0 x1 => heldE Q B x0 && heldE Q B x1
  | .GreaterThan x0 x1 => heldE Q B x0 && heldE Q B x1
  | .LessEquals x0 x1 => heldE Q B x0 && heldE Q B x1
  | .GreaterEquals x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVNot x0 => heldE Q B x0
  | .BVAnd x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVOr x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVXor x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVShiftLeft x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVAShiftRight x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVLShiftRight x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BVNarrowingCast x0 _ => heldE Q B x0
  | .BVWideningCast x0 _ => heldE Q B x0
  | .BVUnsignedToSigned x0 => heldE Q B x0
  | .BVSignedToUnsigned x0 => heldE Q B x0
  | .BVToInt x0 => heldE Q B x0
  | .IntToBV _ _ x2 => heldE Q B x2
  | .FPEquals x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPAdd x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .FPSub x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .FPUMinus x0 => heldE Q B x0
  | .FPFMA x0 x1 x2 x3 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2 && heldE Q B x3
  | .FPMul x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .FPDiv x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .FPAbs x0 => heldE Q B x0
  | .FPMax x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPMin x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPRound x0 x1 => heldE Q B x0 && heldE Q B x1
  | .Sqrt x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPCast _ _ x2 x3 => heldE Q B x2 && heldE Q B x3
  | .FPFromBinary _ _ x2 => heldE Q B x2
  | .FPToBV _ _ x2 x3 => heldE Q B x2 && heldE Q B x3
  | .FPToReal x0 => heldE Q B x0
  | .FPLessThan x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPGreaterThan x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPLessEquals x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPGreaterEquals x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FPIsZero x0 => heldE Q B x0
  | .FPIsInfinite x0 => heldE Q B x0
  | .FPIsNaN x0 => heldE Q B x0
  | .FPIsNegative x0 => heldE Q B x0
  | .FPIsPositive x0 => heldE Q B x0
  | .FPIsNormal x0 => heldE Q B x0
  | .FPIsSubnormal x0 => heldE Q B x0
  | .Tuple x0 => heldL Q B x0
  | .TupleSelect x0 _ => heldE Q B x0
  | .FiniteSet x0 _ => heldL Q B x0
  | .SetAdd x0 x1 => heldE Q B x0 && heldE Q B x1
  | .ElementOfSet x0 x1 => heldE Q B x0 && heldE Q B x1
  | .SubsetOf x0 x1 => heldE Q B x0 && heldE Q B x1
  | .SetIntersection x0 x1 => heldE Q B x0 && heldE Q B x1
  | .SetUnion x0 x1 => heldE Q B x0 && heldE Q B x1
  | .SetDifference x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FiniteBag x0 _ => heldP Q B x0
  | .BagAdd x0 x1 => heldE Q B x0 && heldE Q B x1
  | .MultiplicityInBag x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BagIntersection x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BagUnion x0 x1 => heldE Q B x0 && heldE Q B x1
  | .BagDifference x0 x1 => heldE Q B x0 && heldE Q B x1
  | .FiniteMap x0 x1 _ _ => heldP Q B x0 && heldE Q B x1
  | .MapApply x0 x1 => heldE Q B x0 && heldE Q B x1
  | .MapUpdated x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
  | .MapMerge x0 x1 x2 => heldE Q B x0 && heldE Q B x1 && heldE Q B x2
/-- The expressions are held. -/
def heldL (Q : Id → Bool) (B : List Id) : List Expr → Bool
  | [] => true
  | e :: es => heldE Q B e && heldL Q B es
/-- The pairs of expressions are held. -/
def heldP (Q : Id → Bool) (B : List Id) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => heldE Q B a && heldE Q B b && heldP Q B es
end

theorem heldL_mem {Q : Id → Bool} {B : List Id} : ∀ {es : List Expr} {a : Expr}, heldL Q B es = true → a ∈ es →
    heldE Q B a = true
  | e :: es, a, h, hm => by
    simp only [heldL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact heldL_mem h.2 hm

theorem heldP_mem {Q : Id → Bool} {B : List Id} : ∀ {es : List ExprPair} {a b : Expr}, heldP Q B es = true →
    ExprPair.ExprPair a b ∈ es → heldE Q B a = true ∧ heldE Q B b = true
  | .ExprPair a' b' :: es, a, b, h, hm => by
    simp only [heldP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨h.1.1, h.1.2⟩
    · exact heldP_mem h.2 hm

/-- The functions of `B` have held bodies. -/
def heldFuns (Q : Id → Bool) (fs : List FunDef) (B : List Id) : Bool :=
  B.all fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ _ _ body) => heldE Q B body
    | _ => true

/-- The functions of `B` whose bodies are held, with the functions of `B`. -/
def heldStep (Q : Id → Bool) (fs : List FunDef) (B : List Id) : List Id :=
  B.filter fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ _ _ body) => heldE Q B body
    | _ => true

/-- `heldStep` `n` times. -/
def heldIter (Q : Id → Bool) (fs : List FunDef) : Nat → List Id → List Id
  | 0, B => B
  | n + 1, B => heldIter Q fs n (heldStep Q fs B)

/-- Whether the function reads a field of a value of a quotient, whose members the solver may
choose: its body selects from its parameter, of a sort of `ss` with an equality of its own. -/
def readsQuot (ss : List ADTSort) : FunDef → Bool
  | .FunDef _ _ [x] [.ADTType s _] _ (.ADTSelector (.Variable y) _) =>
    x == y && ss.any fun | .Sort s' _ _ eq => s' == s && eq.isSome
  | _ => false

/-- Whether the field `s` is no representation of a quotient: no constructor of a sort of `ss` with
an equality of its own has it as its one field. Held expressions select no representation, which the
graph of the input answers with that of the member that the solver chooses. -/
def nonRep (cs : List Constructor) (ss : List ADTSort) (s : Id) : Bool :=
  !cs.any fun
    | .Constructor _ srt [.Param s' _] => s' == s && ss.any fun | .Sort n _ _ eq => n == srt && eq.isSome
    | _ => false

/-- The functions of the program that are held, as far as `heldStep` finds them: those whose
bodies are held, with the functions that remain. Those that read a member of a class are left out,
with their callers (`readsQuot`). -/
def heldSet (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  heldIter (nonRep cs ss) fs (fs.length + 1) ((fs.filter (!readsQuot ss ·)).map fun | .FunDef f _ _ _ _ _ => f)

/-- The invariants of the sorts `ss`. -/
def invNames (ss : List ADTSort) : List Id :=
  ss.filterMap fun | .Sort _ _ (some f) _ => some f | _ => none

/-- The functions of `heldSet` have held bodies, and the invariants of the sorts are among
them. -/
def heldOk (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Bool :=
  heldFuns (nonRep cs ss) fs (heldSet fs cs ss) && (invNames ss).all (heldSet fs cs ss).contains

end Inox.Joined
