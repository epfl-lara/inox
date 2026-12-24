/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Batteries.Data.List.Basic
public import Inox.Scoped
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Constants of the query read as calls

The query reads the constants that name the closures of lambdas as variables. Each name of `cs`
comes with the variables whose values the closures capture. Where an expression binds none of these
names, makes no closure and quantifies only where it assumes a quantifier (`subOk cs`), and the graph answers the call of
each name of `cs` at the values of its variables with the value of the variable of that name
(`ConstsOk`), the expression and the one where these variables are calls on their variables
(`substC cs`) have the same values at positive fuel (`feval_substC`).
-/

namespace Inox.Subst

open Inox.Semantics Inox.Merged Inox.Scoped

/-- `y` is a name of `cs` or one of their variables. -/
def bound (cs : List (Id × List Id)) (y : Id) : Bool := cs.any fun p => p.1 == y || p.2.contains y

mutual
/-- The expression binds no name of `cs` nor any of their variables, makes no closure and
quantifies only where it assumes that a quantifier holds (`subOkP`), which is no value. -/
def subOk (cs : List (Id × List Id)) : Expr → Bool
  | .Assume x0 x1 => subOk cs x0 && subOk cs x1
  | .Variable _x => true
  | .Let y x1 x2 => !bound cs y && subOk cs x1 && subOk cs x2
  | .Application x0 x1 => subOk cs x0 && subOkL cs x1
  | .Lambda _ _ => false
  | .Forall _ _ => false
  | .PropAssume p b => subOkP cs p && subOk cs b
  | .UninterpretedCall _ _x1 x2 => subOkL cs x2
  | .Error => true
  | .FunctionInvocation _ _x1 x2 => subOkL cs x2
  | .IfExpr x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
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
  | .ADT _ _x1 x2 => subOkL cs x2
  | .IsConstructor x0 _ => subOk cs x0
  | .ADTSelector x0 _ => subOk cs x0
  | .Equals x0 x1 => subOk cs x0 && subOk cs x1
  | .And x0 => subOkL cs x0
  | .Or x0 => subOkL cs x0
  | .Implies x0 x1 => subOk cs x0 && subOk cs x1
  | .Not x0 => subOk cs x0
  | .StringConcat x0 x1 => subOk cs x0 && subOk cs x1
  | .SubString x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .StringLength x0 => subOk cs x0
  | .Plus x0 x1 => subOk cs x0 && subOk cs x1
  | .Minus x0 x1 => subOk cs x0 && subOk cs x1
  | .UMinus x0 => subOk cs x0
  | .Times x0 x1 => subOk cs x0 && subOk cs x1
  | .Division x0 x1 => subOk cs x0 && subOk cs x1
  | .Remainder x0 x1 => subOk cs x0 && subOk cs x1
  | .Modulo x0 x1 => subOk cs x0 && subOk cs x1
  | .LessThan x0 x1 => subOk cs x0 && subOk cs x1
  | .GreaterThan x0 x1 => subOk cs x0 && subOk cs x1
  | .LessEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .GreaterEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .BVNot x0 => subOk cs x0
  | .BVAnd x0 x1 => subOk cs x0 && subOk cs x1
  | .BVOr x0 x1 => subOk cs x0 && subOk cs x1
  | .BVXor x0 x1 => subOk cs x0 && subOk cs x1
  | .BVShiftLeft x0 x1 => subOk cs x0 && subOk cs x1
  | .BVAShiftRight x0 x1 => subOk cs x0 && subOk cs x1
  | .BVLShiftRight x0 x1 => subOk cs x0 && subOk cs x1
  | .BVNarrowingCast x0 _ => subOk cs x0
  | .BVWideningCast x0 _ => subOk cs x0
  | .BVUnsignedToSigned x0 => subOk cs x0
  | .BVSignedToUnsigned x0 => subOk cs x0
  | .BVToInt x0 => subOk cs x0
  | .IntToBV _ _ x2 => subOk cs x2
  | .FPEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .FPAdd x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPSub x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPUMinus x0 => subOk cs x0
  | .FPFMA x0 x1 x2 x3 => subOk cs x0 && subOk cs x1 && subOk cs x2 && subOk cs x3
  | .FPMul x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPDiv x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .FPAbs x0 => subOk cs x0
  | .FPMax x0 x1 => subOk cs x0 && subOk cs x1
  | .FPMin x0 x1 => subOk cs x0 && subOk cs x1
  | .FPRound x0 x1 => subOk cs x0 && subOk cs x1
  | .Sqrt x0 x1 => subOk cs x0 && subOk cs x1
  | .FPCast _ _ x2 x3 => subOk cs x2 && subOk cs x3
  | .FPFromBinary _ _ x2 => subOk cs x2
  | .FPToBV _ _ x2 x3 => subOk cs x2 && subOk cs x3
  | .FPToReal x0 => subOk cs x0
  | .FPLessThan x0 x1 => subOk cs x0 && subOk cs x1
  | .FPGreaterThan x0 x1 => subOk cs x0 && subOk cs x1
  | .FPLessEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .FPGreaterEquals x0 x1 => subOk cs x0 && subOk cs x1
  | .FPIsZero x0 => subOk cs x0
  | .FPIsInfinite x0 => subOk cs x0
  | .FPIsNaN x0 => subOk cs x0
  | .FPIsNegative x0 => subOk cs x0
  | .FPIsPositive x0 => subOk cs x0
  | .FPIsNormal x0 => subOk cs x0
  | .FPIsSubnormal x0 => subOk cs x0
  | .Tuple x0 => subOkL cs x0
  | .TupleSelect x0 _ => subOk cs x0
  | .FiniteSet x0 _ => subOkL cs x0
  | .FiniteBag x0 _ => subOkE cs x0
  | .FiniteMap x0 x1 _ _ => subOkE cs x0 && subOk cs x1
  | .SetAdd x0 x1 => subOk cs x0 && subOk cs x1
  | .ElementOfSet x0 x1 => subOk cs x0 && subOk cs x1
  | .SubsetOf x0 x1 => subOk cs x0 && subOk cs x1
  | .SetIntersection x0 x1 => subOk cs x0 && subOk cs x1
  | .SetUnion x0 x1 => subOk cs x0 && subOk cs x1
  | .SetDifference x0 x1 => subOk cs x0 && subOk cs x1
  | .BagAdd x0 x1 => subOk cs x0 && subOk cs x1
  | .MultiplicityInBag x0 x1 => subOk cs x0 && subOk cs x1
  | .BagIntersection x0 x1 => subOk cs x0 && subOk cs x1
  | .BagUnion x0 x1 => subOk cs x0 && subOk cs x1
  | .BagDifference x0 x1 => subOk cs x0 && subOk cs x1
  | .MapApply x0 x1 => subOk cs x0 && subOk cs x1
  | .MapUpdated x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | .MapMerge x0 x1 x2 => subOk cs x0 && subOk cs x1 && subOk cs x2
  | _ => false
/-- The proposition is a quantifier whose parameters are no name of `cs` nor any of their variables,
of a body of `subOk` or another such quantifier. -/
def subOkP (cs : List (Id × List Id)) : Expr → Bool
  | .Forall ps b => (param_ids ps).all (!bound cs ·) && (subOk cs b || subOkP cs b)
  | _ => false
/-- `subOk` of each expression. -/
def subOkL (cs : List (Id × List Id)) : List Expr → Bool
  | [] => true
  | e :: es => subOk cs e && subOkL cs es
/-- `subOk` of both expressions of each pair. -/
def subOkE (cs : List (Id × List Id)) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => subOk cs a && subOk cs b && subOkE cs es
end

mutual
/-- The expression where the variables of `cs` are calls on their variables. -/
def substC (cs : List (Id × List Id)) : Expr → Expr
  | .Assume x0 x1 => .Assume (substC cs x0) (substC cs x1)
  | .Variable x => match cs.lookup x with
    | some as => .FunctionInvocation x [] (as.map .Variable)
    | none => .Variable x
  | .Let y x1 x2 => .Let y (substC cs x1) (substC cs x2)
  | .Application x0 x1 => .Application (substC cs x0) (substCL cs x1)
  | .Forall ps b => .Forall ps (substC cs b)
  | .PropAssume p b => .PropAssume (substC cs p) (substC cs b)
  | .UninterpretedCall y0 x1 x2 => .UninterpretedCall y0 x1 (substCL cs x2)
  | .FunctionInvocation y0 x1 x2 => .FunctionInvocation y0 x1 (substCL cs x2)
  | .IfExpr x0 x1 x2 => .IfExpr (substC cs x0) (substC cs x1) (substC cs x2)
  | .ADT y0 x1 x2 => .ADT y0 x1 (substCL cs x2)
  | .IsConstructor x0 y0 => .IsConstructor (substC cs x0) y0
  | .ADTSelector x0 y0 => .ADTSelector (substC cs x0) y0
  | .Equals x0 x1 => .Equals (substC cs x0) (substC cs x1)
  | .And x0 => .And (substCL cs x0)
  | .Or x0 => .Or (substCL cs x0)
  | .Implies x0 x1 => .Implies (substC cs x0) (substC cs x1)
  | .Not x0 => .Not (substC cs x0)
  | .StringConcat x0 x1 => .StringConcat (substC cs x0) (substC cs x1)
  | .SubString x0 x1 x2 => .SubString (substC cs x0) (substC cs x1) (substC cs x2)
  | .StringLength x0 => .StringLength (substC cs x0)
  | .Plus x0 x1 => .Plus (substC cs x0) (substC cs x1)
  | .Minus x0 x1 => .Minus (substC cs x0) (substC cs x1)
  | .UMinus x0 => .UMinus (substC cs x0)
  | .Times x0 x1 => .Times (substC cs x0) (substC cs x1)
  | .Division x0 x1 => .Division (substC cs x0) (substC cs x1)
  | .Remainder x0 x1 => .Remainder (substC cs x0) (substC cs x1)
  | .Modulo x0 x1 => .Modulo (substC cs x0) (substC cs x1)
  | .LessThan x0 x1 => .LessThan (substC cs x0) (substC cs x1)
  | .GreaterThan x0 x1 => .GreaterThan (substC cs x0) (substC cs x1)
  | .LessEquals x0 x1 => .LessEquals (substC cs x0) (substC cs x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (substC cs x0) (substC cs x1)
  | .BVNot x0 => .BVNot (substC cs x0)
  | .BVAnd x0 x1 => .BVAnd (substC cs x0) (substC cs x1)
  | .BVOr x0 x1 => .BVOr (substC cs x0) (substC cs x1)
  | .BVXor x0 x1 => .BVXor (substC cs x0) (substC cs x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (substC cs x0) (substC cs x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (substC cs x0) (substC cs x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (substC cs x0) (substC cs x1)
  | .BVNarrowingCast x0 y0 => .BVNarrowingCast (substC cs x0) y0
  | .BVWideningCast x0 y0 => .BVWideningCast (substC cs x0) y0
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (substC cs x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (substC cs x0)
  | .BVToInt x0 => .BVToInt (substC cs x0)
  | .IntToBV y0 y1 x2 => .IntToBV y0 y1 (substC cs x2)
  | .FPEquals x0 x1 => .FPEquals (substC cs x0) (substC cs x1)
  | .FPAdd x0 x1 x2 => .FPAdd (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPSub x0 x1 x2 => .FPSub (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPUMinus x0 => .FPUMinus (substC cs x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (substC cs x0) (substC cs x1) (substC cs x2) (substC cs x3)
  | .FPMul x0 x1 x2 => .FPMul (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPDiv x0 x1 x2 => .FPDiv (substC cs x0) (substC cs x1) (substC cs x2)
  | .FPAbs x0 => .FPAbs (substC cs x0)
  | .FPMax x0 x1 => .FPMax (substC cs x0) (substC cs x1)
  | .FPMin x0 x1 => .FPMin (substC cs x0) (substC cs x1)
  | .FPRound x0 x1 => .FPRound (substC cs x0) (substC cs x1)
  | .Sqrt x0 x1 => .Sqrt (substC cs x0) (substC cs x1)
  | .FPCast y0 y1 x2 x3 => .FPCast y0 y1 (substC cs x2) (substC cs x3)
  | .FPFromBinary y0 y1 x2 => .FPFromBinary y0 y1 (substC cs x2)
  | .FPToBV y0 y1 x2 x3 => .FPToBV y0 y1 (substC cs x2) (substC cs x3)
  | .FPToReal x0 => .FPToReal (substC cs x0)
  | .FPLessThan x0 x1 => .FPLessThan (substC cs x0) (substC cs x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (substC cs x0) (substC cs x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (substC cs x0) (substC cs x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (substC cs x0) (substC cs x1)
  | .FPIsZero x0 => .FPIsZero (substC cs x0)
  | .FPIsInfinite x0 => .FPIsInfinite (substC cs x0)
  | .FPIsNaN x0 => .FPIsNaN (substC cs x0)
  | .FPIsNegative x0 => .FPIsNegative (substC cs x0)
  | .FPIsPositive x0 => .FPIsPositive (substC cs x0)
  | .FPIsNormal x0 => .FPIsNormal (substC cs x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (substC cs x0)
  | .Tuple x0 => .Tuple (substCL cs x0)
  | .TupleSelect x0 y0 => .TupleSelect (substC cs x0) y0
  | .FiniteSet x0 y1 => .FiniteSet (substCL cs x0) y1
  | .FiniteBag x0 y1 => .FiniteBag (substCE cs x0) y1
  | .FiniteMap x0 x1 y2 y3 => .FiniteMap (substCE cs x0) (substC cs x1) y2 y3
  | .SetAdd x0 x1 => .SetAdd (substC cs x0) (substC cs x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (substC cs x0) (substC cs x1)
  | .SubsetOf x0 x1 => .SubsetOf (substC cs x0) (substC cs x1)
  | .SetIntersection x0 x1 => .SetIntersection (substC cs x0) (substC cs x1)
  | .SetUnion x0 x1 => .SetUnion (substC cs x0) (substC cs x1)
  | .SetDifference x0 x1 => .SetDifference (substC cs x0) (substC cs x1)
  | .BagAdd x0 x1 => .BagAdd (substC cs x0) (substC cs x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (substC cs x0) (substC cs x1)
  | .BagIntersection x0 x1 => .BagIntersection (substC cs x0) (substC cs x1)
  | .BagUnion x0 x1 => .BagUnion (substC cs x0) (substC cs x1)
  | .BagDifference x0 x1 => .BagDifference (substC cs x0) (substC cs x1)
  | .MapApply x0 x1 => .MapApply (substC cs x0) (substC cs x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (substC cs x0) (substC cs x1) (substC cs x2)
  | .MapMerge x0 x1 x2 => .MapMerge (substC cs x0) (substC cs x1) (substC cs x2)
  | e => e
/-- `substC` of each expression. -/
def substCL (cs : List (Id × List Id)) : List Expr → List Expr
  | [] => []
  | e :: es => substC cs e :: substCL cs es
/-- `substC` of both expressions of each pair. -/
def substCE (cs : List (Id × List Id)) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: es => .ExprPair (substC cs a) (substC cs b) :: substCE cs es
end

theorem subOkL_mem {cs : List (Id × List Id)} : ∀ {es : List Expr} {a : Expr}, subOkL cs es = true →
    a ∈ es → subOk cs a = true
  | e :: es, a, h, hm => by
    simp only [subOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact subOkL_mem h.2 hm

section
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {n : Int}

/-- The graph answers the call of each name of `cs` at the values in `vs` of its variables with
the value of the variable of that name in `vs`. -/
def ConstsOk (G : Id → Option (List Value → Result Value)) (cs : List (Id × List Id))
    (vs : List Binding) : Prop :=
  ∀ p ∈ cs, ∃ gc w ws, G p.1 = some gc ∧
    List.Forall₂ (fun a u => lookup_var vs a = .Ok u) p.2 ws ∧ gc ws = .Ok w ∧
    lookup_var vs p.1 = .Ok w

theorem constsOk_cons {cs : List (Id × List Id)} {vs : List Binding} (h : ConstsOk G cs vs)
    {y : Id} (hy : bound cs y = false) (v : Value) : ConstsOk G cs (.Binding y v :: vs) := by
  intro p hp
  obtain ⟨gc, w, ws, h1, h2, h3, h4⟩ := h p hp
  have hy' : p.1 ≠ y ∧ y ∉ p.2 := by
    simp only [bound, List.any_eq_false, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
      not_or] at hy
    exact hy p hp
  have hl : ∀ {as : List Id} {ws : List Value}, (∀ a ∈ as, a ≠ y) →
      List.Forall₂ (fun a u => lookup_var vs a = .Ok u) as ws →
      List.Forall₂ (fun a u => lookup_var (.Binding y v :: vs) a = .Ok u) as ws := by
    intro as ws hn h
    induction h with
    | nil => exact .nil
    | cons hh _ ih =>
      refine .cons ?_ (ih fun a ha => hn a (.tail _ ha))
      simp only [lookup_var]
      rw [dite_eq_right fun he => hn _ (.head _) he]
      exact hh
  refine ⟨gc, w, ws, h1, hl (fun a ha he => hy'.2 (he ▸ ha)) h2, h3, ?_⟩
  · simp only [lookup_var]
    rw [dite_eq_right hy'.1]
    exact h4

theorem constsOk_append {cs : List (Id × List Id)} {vs : List Binding} (h : ConstsOk G cs vs) :
    ∀ {ids : List Id} {us : List Value} {bs : List Binding}, ids.all (!bound cs ·) = true →
      bind_all ids us = .Ok bs → ConstsOk G cs (append_env bs vs)
  | [], [], _, _, hb => by cases hb; exact h
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bind_all] at hb
  | x :: ids, u :: us, bs, hy, hb => by
    simp only [bind_all] at hb
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hy
    split at hb
    · next bs' hbs => cases hb; exact constsOk_cons (constsOk_append h hy.2 hbs) hy.1 u
    · cases hb
    · cases hb

/-- An expression of `subOk cs` is evaluated, not read as a proposition, and so is its
substitute. -/
theorem subOk_leaf {cs : List (Id × List Id)} {e : Expr} (h : subOk cs e = true) :
    Inox.FMono.propForm e = false ∧ Inox.FMono.propForm (substC cs e) = false := by
  cases e <;> simp only [subOk, Bool.false_eq_true] at h <;>
    first
    | exact ⟨rfl, rfl⟩
    | (refine ⟨rfl, ?_⟩; simp only [substC]; split <;> rfl)

/-- Quantifiers of the same parameters are true, and false, alike where their instances are, and
where these get stuck alike. -/
theorem asmC_congr (hO : O.Sound) {env : Env} {ps : List Param} {b b' : Expr}
    (h : ∀ us r, (∃ m, ftinstance G O P m env ps us b = .Ok r) ↔
      ∃ m, ftinstance G O P m env ps us b' = .Ok r)
    (hs : ∀ us, (∃ m, finstance G O P m env ps us b = .Stuck) ↔
      ∃ m, finstance G O P m env ps us b' = .Stuck) :
    asmC G O P env ps b = asmC G O P env ps b' := by
  refine Option.ext fun r => ?_
  cases r with
  | true => simp only [Inox.FLocal.asmC_true_iff hO, h, hs]
  | false => simp only [Inox.FLocal.asmC_false_iff hO, h]

/-- The assumptions of propositions that are true, and false, alike are the same. -/
theorem asmC_as_congr (hO : O.Sound) {env : Env} {p p' : Expr}
    (h : ∀ r, (∃ m, ftruth G O P m env p = .Ok r) ↔ ∃ m, ftruth G O P m env p' = .Ok r) :
    (asmC G O P).as env p = (asmC G O P).as env p' :=
  Option.ext fun r => by simp only [Inox.FMono.asmC_as_iff hO, h]

theorem ftruth_leaf_eq {env : Env} {e e' : Expr} (he : Inox.FMono.propForm e = false)
    (he' : Inox.FMono.propForm e' = false) (h : feval G O P n env e = feval G O P n env e') :
    ftruth G O P n env e = ftruth G O P n env e' := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ he', h]

theorem feq_bool {env env' : Env} {e e' : Expr} (h : feval G O P n env e = feval G O P n env' e') :
    feval_bool G O P n env e = feval_bool G O P n env' e' := by
  rw [feval_boolA, feval_boolA, h]

theorem feq_int {env env' : Env} {e e' : Expr} (h : feval G O P n env e = feval G O P n env' e') :
    feval_int G O P n env e = feval_int G O P n env' e' := by
  rw [feval_intA, feval_intA, h]

theorem feq_rm {env env' : Env} {e e' : Expr} (h : feval G O P n env e = feval G O P n env' e') :
    feval_rm G O P n env e = feval_rm G O P n env' e' := by
  rw [feval_rmA, feval_rmA, h]

theorem feq_string {env env' : Env} {e e' : Expr}
    (h : feval G O P n env e = feval G O P n env' e') :
    feval_string G O P n env e = feval_string G O P n env' e' := by
  rw [feval_stringA, feval_stringA, h]

theorem feq_set {env env' : Env} {e e' : Expr} (h : feval G O P n env e = feval G O P n env' e') :
    feval_set G O P n env e = feval_set G O P n env' e' := by
  rw [feval_setA, feval_setA, h]

theorem feq_bag {env env' : Env} {e e' : Expr} (h : feval G O P n env e = feval G O P n env' e') :
    feval_bag G O P n env e = feval_bag G O P n env' e' := by
  rw [feval_bagA, feval_bagA, h]

theorem subOkE_mem {cs : List (Id × List Id)} : ∀ {es : List ExprPair} {a b : Expr},
    subOkE cs es = true → .ExprPair a b ∈ es → subOk cs a = true ∧ subOk cs b = true
  | .ExprPair _ _ :: es, a, b, h, hm => by
    simp only [subOkE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact subOkE_mem h.2 hm

theorem feq_bag_entries {env env' : Env} {cs : List (Id × List Id)} :
    ∀ {es : List ExprPair}, (∀ a b, .ExprPair a b ∈ es →
        feval G O P n env a = feval G O P n env' (substC cs a) ∧
        feval G O P n env b = feval G O P n env' (substC cs b)) → ∀ acc,
      feval_bag_entries G O P n env acc es = feval_bag_entries G O P n env' acc (substCE cs es)
  | [], _, acc => by rw [substCE, feval_bag_entriesA, feval_bag_entriesA]
  | .ExprPair a b :: rest, h, acc => by
    have ih := feq_bag_entries fun a b ha => h a b (List.mem_cons_of_mem _ ha)
    rw [substCE, feval_bag_entriesA, feval_bag_entriesA, (h a b List.mem_cons_self).1,
      feq_int (h a b List.mem_cons_self).2]
    simp only [ih]

theorem feq_map_entries {env env' : Env} {cs : List (Id × List Id)} :
    ∀ {es : List ExprPair}, (∀ a b, .ExprPair a b ∈ es →
        feval G O P n env a = feval G O P n env' (substC cs a) ∧
        feval G O P n env b = feval G O P n env' (substC cs b)) → ∀ acc,
      feval_map_entries G O P n env acc es = feval_map_entries G O P n env' acc (substCE cs es)
  | [], _, acc => by rw [substCE, feval_map_entriesA, feval_map_entriesA]
  | .ExprPair a b :: rest, h, acc => by
    have ih := feq_map_entries fun a b ha => h a b (List.mem_cons_of_mem _ ha)
    rw [substCE, feval_map_entriesA, feval_map_entriesA, (h a b List.mem_cons_self).1,
      (h a b List.mem_cons_self).2]
    simp only [ih]

theorem feq_list {env env' : Env} {cs : List (Id × List Id)} :
    ∀ {es : List Expr}, (∀ a ∈ es, feval G O P n env a = feval G O P n env' (substC cs a)) →
      feval_list G O P n env es = feval_list G O P n env' (substCL cs es)
  | [], _ => by rw [substCL, feval_listA, feval_listA]
  | e :: rest, h => by
    rw [substCL, feval_listA, feval_listA, h e List.mem_cons_self,
      feq_list fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem feq_and {env env' : Env} {cs : List (Id × List Id)} :
    ∀ {es : List Expr}, (∀ a ∈ es, feval G O P n env a = feval G O P n env' (substC cs a)) →
      feval_and G O P n env es = feval_and G O P n env' (substCL cs es)
  | [], _ => by rw [substCL, feval_andA, feval_andA]
  | e :: rest, h => by
    rw [substCL, feval_andA, feval_andA, feq_bool (h e List.mem_cons_self),
      feq_and fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem feq_or {env env' : Env} {cs : List (Id × List Id)} :
    ∀ {es : List Expr}, (∀ a ∈ es, feval G O P n env a = feval G O P n env' (substC cs a)) →
      feval_or G O P n env es = feval_or G O P n env' (substCL cs es)
  | [], _ => by rw [substCL, feval_orA, feval_orA]
  | e :: rest, h => by
    rw [substCL, feval_orA, feval_orA, feq_bool (h e List.mem_cons_self),
      feq_or fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem feval_vars {tys : List TypeBinding} {vs : List Binding} :
    ∀ {as : List Id} {ws : List Value}, List.Forall₂ (fun a u => lookup_var vs a = .Ok u) as ws →
      feval_list G O P n (.Env tys vs) (as.map .Variable) = .Ok ws
  | [], [], .nil => by simp [feval_listA]
  | _ :: _, _ :: _, .cons h1 h2 => by
    simp only [List.map_cons, feval_listA, fevalA, env_vars, h1, feval_vars h2]

theorem fcall_const {cs : List (Id × List Id)} {vs : List Binding} (h : ConstsOk G cs vs)
    {c : Id} {as : List Id} (hc : (c, as) ∈ cs) (hn : 0 < n) (tys : List TypeBinding) :
    feval G O P n (.Env tys vs) (.FunctionInvocation c [] (as.map .Variable)) =
      feval G O P n (.Env tys vs) (.Variable c) := by
  obtain ⟨gc, w, ws, h1, h2, h3, h4⟩ := h _ hc
  rw [fevalA, fevalA, feval_vars h2]
  simp only [env_vars, h4]
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), h1]
  exact h3

set_option hygiene false in
/-- One step of the proofs of `feval_substC_s`. -/
macro "subst_auto" : tactic => `(tactic| repeat' (first
  | rfl
  | rw [ih _ (by omega) (by assumption) _ _ (by first | exact hv | exact constsOk_cons hv (by assumption) _)]
  | rw [feq_bool (ih _ (by omega) (by assumption) _ _ hv)]
  | rw [feq_int (ih _ (by omega) (by assumption) _ _ hv)]
  | rw [feq_rm (ih _ (by omega) (by assumption) _ _ hv)]
  | rw [feq_string (ih _ (by omega) (by assumption) _ _ hv)]
  | rw [feq_set (ih _ (by omega) (by assumption) _ _ hv)]
  | rw [feq_bag (ih _ (by omega) (by assumption) _ _ hv)]
  | rw [feq_bag_entries fun a b ha => hpair _ (by omega) (by assumption) a b ha]
  | rw [feq_map_entries fun a b ha => hpair _ (by omega) (by assumption) a b ha]
  | rw [feq_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv]
  | rw [feq_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv]
  | rw [feq_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (subOkL_mem (by assumption) ha) _ _ hv]
  | split
  | contradiction
  | (exfalso; omega)))

set_option maxHeartbeats 4000000 in
theorem feval_substC_s (hO : O.Sound) {cs : List (Id × List Id)} : ∀ s, ∀ e : Expr, sizeOf e < s →
    (subOk cs e = true → ∀ n : Int, 0 < n → ∀ tys vs, ConstsOk G cs vs →
      feval G O P n (.Env tys vs) e = feval G O P n (.Env tys vs) (substC cs e)) ∧
    (subOkP cs e = true → ∀ m tys vs, ConstsOk G cs vs →
      ftruth G O P m (.Env tys vs) e = ftruth G O P m (.Env tys vs) (substC cs e)) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih0 =>
    intro e hs
    refine ⟨fun hsc n hn tys vs hv => ?_, fun hsc m tys vs hv => ?_⟩
    rotate_left
    · cases e <;> simp only [subOkP, Bool.false_eq_true] at hsc
      case Forall ps b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hsc
      simp only [Expr.Forall.sizeOf_spec] at hs
      simp only [substC]
      rw [ftruthA, ftruthA, asmC_congr hO (b' := substC cs b)]
      · intro us r
        simp only [ftinstanceA]
        cases hbs : bind_all (param_ids ps) us with
        | Stuck => simp
        | OutOfFuel => simp
        | Ok bs =>
          have hv' := constsOk_append hv hsc.1 hbs
          rcases hsc.2 with hb | hb
          · obtain ⟨h1, h2⟩ := subOk_leaf hb
            have hs' := fun m => ftruth_leaf_eq h1 h2
              ((ih0 b (by omega)).1 hb (max m 1) (by omega) tys _ hv')
            have hup : ∀ (a : Expr) (m : Int),
                ftruth G O P m (.Env tys (append_env bs vs)) a = .Ok r →
                ftruth G O P (max m 1) (.Env tys (append_env bs vs)) a = .Ok r := fun a m h =>
              (Inox.FMono.ftruth_mono_allA hO (Inox.Semantics.Asm.Le.refl _) (Int.le_max_left _ _) _ _).ok h
            exact ⟨fun ⟨m, hm⟩ => ⟨_, hs' m ▸ hup _ _ hm⟩, fun ⟨m, hm⟩ => ⟨_, hs' m ▸ hup _ _ hm⟩⟩
          · simp only [(ih0 b (by omega)).2 hb _ tys _ hv']
      · intro us
        simp only [finstanceA]
        cases hbs : bind_all (param_ids ps) us with
        | Stuck => simp
        | OutOfFuel => simp
        | Ok bs =>
          have hv' := constsOk_append hv hsc.1 hbs
          rcases hsc.2 with hb | hb
          · have hs' := fun m => (ih0 b (by omega)).1 hb (max m 1) (by omega) tys _ hv'
            have hup : ∀ (a : Expr) (m : Int),
                feval G O P m (.Env tys (append_env bs vs)) a = .Stuck →
                feval G O P (max m 1) (.Env tys (append_env bs vs)) a = .Stuck := fun a m h =>
              (Inox.FMono.feval_mono_all hO (Int.le_max_left _ _) _ _).stuck h
            exact ⟨fun ⟨m, hm⟩ => ⟨_, hs' m ▸ hup _ _ hm⟩, fun ⟨m, hm⟩ => ⟨_, hs' m ▸ hup _ _ hm⟩⟩
          · -- a nested quantifier is a proposition
            cases b <;> simp only [subOkP, Bool.false_eq_true] at hb
            simp only [substC, fevalA, reduceCtorEq]
    have ih := fun e hs hsc tys vs hv => (ih0 e hs).1 hsc n hn tys vs hv
    have hpair : ∀ es : List ExprPair, sizeOf es < s → subOkE cs es = true →
        ∀ a b, .ExprPair a b ∈ es →
        feval G O P n (.Env tys vs) a = feval G O P n (.Env tys vs) (substC cs a) ∧
        feval G O P n (.Env tys vs) b = feval G O P n (.Env tys vs) (substC cs b) := by
      intro es hes hok a b hm
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      have h := subOkE_mem hok hm
      exact ⟨ih a (by omega) h.1 _ _ hv, ih b (by omega) h.2 _ _ hv⟩
    cases e
    case Variable x =>
      simp only [substC]
      split
      · next as hx =>
        rw [fcall_const hv (by
          obtain ⟨l1, l2, he, -⟩ := List.lookup_eq_some_iff.mp hx
          rw [he]; simp) hn]
      · rfl
    case Assume a b =>
      simp only [subOk, Bool.and_eq_true] at hsc
      simp only [Expr.Assume.sizeOf_spec] at hs
      simp only [substC]
      rw [fevalA, fevalA, feq_bool (ih a (by omega) hsc.1 _ _ hv), ih b (by omega) hsc.2 _ _ hv]
    case Application f args =>
      simp only [subOk, Bool.and_eq_true] at hsc
      simp only [Expr.Application.sizeOf_spec] at hs
      simp only [substC]
      rw [fevalA, fevalA, ih f (by omega) hsc.1 _ _ hv, feq_list fun a ha => ih a (by
        have := List.sizeOf_lt_of_mem ha; omega) (subOkL_mem hsc.2 ha) _ _ hv]
    case PropAssume p b =>
      simp only [subOk, Bool.and_eq_true] at hsc
      simp only [Expr.PropAssume.sizeOf_spec] at hs
      simp only [substC]
      rw [fevalA, fevalA, ih b (by omega) hsc.2 _ _ hv,
        asmC_as_congr hO (p' := substC cs p) fun r => by
          simp only [(ih0 p (by omega)).2 hsc.1 _ tys vs hv]]
    all_goals (simp at hs)
    all_goals (simp only [subOk, Bool.and_eq_true, Bool.false_eq_true, Bool.not_eq_true',
      ] at hsc)
    all_goals (try (casesm* _ ∧ _))
    all_goals (simp only [substC])
    all_goals (rw [fevalA, fevalA]; (try simp only [env_types, env_bind]))
    all_goals subst_auto

/-- An expression of `subOk cs` evaluates as its substitute `substC cs` does, at positive fuel,
where the graph answers the calls of the names of `cs` with the values of their variables. -/
theorem feval_substC_eq (hO : O.Sound) {cs : List (Id × List Id)} (hn : 0 < n) {e : Expr}
    (hsc : subOk cs e = true) {tys : List TypeBinding} {vs : List Binding}
    (hv : ConstsOk G cs vs) :
    feval G O P n (.Env tys vs) e = feval G O P n (.Env tys vs) (substC cs e) :=
  (feval_substC_s (P := P) hO _ e (Nat.lt_succ_self _)).1 hsc n hn tys vs hv

end

end Inox.Subst
