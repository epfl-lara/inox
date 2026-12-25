/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncoder
import all Inox.Semantics

@[expose] public section


/-!
# Pure expressions have no gaps

`gapFree_pure`: an expression of `pure_expr` of the sorts `ss` has none of the constructs that the
encoder doesn't cover, and its annotations are declared types (`declared_type ss`); where those
don't mention the datatype of the encoder, it is `gapFree`.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section
variable {ss : List ADTSort} {q : Ty → Bool} {K : EncCfg}
set_option linter.unusedSimpArgs false

theorem any_types (hq : ∀ t, declared_type ss t = true → q t = false) :
    ∀ ts : List Ty, declared_types ss ts = true → ts.any q = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true] at h
    simp [hq t h.1, any_types hq ts h.2]

theorem any_params (hq : ∀ t, declared_type ss t = true → q t = false) :
    ∀ ps : List Param, declared_params ss ps = true → (param_types ps).any q = false
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    simp [param_types, hq t h.1, any_params hq ps h.2]

theorem all_params {p : Ty → Bool} (hk : ∀ t, declared_type ss t = true → p t = true) :
    ∀ ps : List Param, declared_params ss ps = true → (param_types ps).all p = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    simp [param_types, hk t h.1, all_params hk ps h.2]

mutual
theorem anyE_pure (hq : ∀ t, declared_type ss t = true → q t = false)
    (hk : ∀ t, declared_type ss t = true → K.paramOk t = true)
    (hy : ∀ t, declared_type ss t = true → K.keyOk t = true)
    (hc : ∀ g ts, declared_types ss ts = true → K.callOk g ts = true)
    (hu : ∀ g ts, declared_types ss ts = true → K.ucallOk g ts = true) :
    ∀ e : Expr, pure_expr ss e = true → anyE (gapE K) q e = false
  | .Assume a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Variable _, h => by simp_all [pure_expr, anyE, gapE]
  | .Let _ a1 a2, h => by have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .Application a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyL_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Lambda a0 a1, h => by
    have hp : (param_types a0).all K.paramOk = true := all_params hk a0 (by simp_all [pure_expr])
    have := any_params hq a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Forall a0 a1, h => by have := any_params hq a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .UninterpretedCall g a1 a2, h => by
    have := any_types hq a1; have := anyL_pure hq hk hy hc hu a2
    have := hu g a1 (by simp_all [pure_expr]); simp_all [pure_expr, anyE, gapE]
  | .Error, h => by simp_all [pure_expr, anyE, gapE]
  | .FunctionInvocation g a1 a2, h => by
    have := any_types hq a1; have := anyL_pure hq hk hy hc hu a2
    have := hc g a1 (by simp_all [pure_expr]); simp_all [pure_expr, anyE, gapE]
  | .IfExpr a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .CharLiteral _, h => by simp_all [pure_expr, anyE, gapE]
  | .BVLiteral _ _ _, h => by simp_all [pure_expr, anyE, gapE]
  | .IntegerLiteral _, h => by simp_all [pure_expr, anyE, gapE]
  | .FractionLiteral _ _, h => by simp_all [pure_expr, anyE, gapE]
  | .FPLiteral _ _ _, h => by simp_all [pure_expr, anyE, gapE]
  | .BooleanLiteral _, h => by simp_all [pure_expr, anyE, gapE]
  | .StringLiteral _, h => by simp_all [pure_expr, anyE, gapE]
  | .UnitLiteral, h => by simp_all [pure_expr, anyE, gapE]
  | .RoundNearestTiesToEven, h => by simp_all [pure_expr, anyE, gapE]
  | .RoundNearestTiesToAway, h => by simp_all [pure_expr, anyE, gapE]
  | .RoundTowardPositive, h => by simp_all [pure_expr, anyE, gapE]
  | .RoundTowardNegative, h => by simp_all [pure_expr, anyE, gapE]
  | .RoundTowardZero, h => by simp_all [pure_expr, anyE, gapE]
  | .ADT _ a1 a2, h => by have := any_types hq a1; have := anyL_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .IsConstructor a0 _, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .ADTSelector a0 _, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .Equals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .And a0, h => by have := anyL_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .Or a0, h => by have := anyL_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .Implies a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Not a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .StringConcat a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .SubString a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .StringLength a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .Plus a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Minus a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .UMinus a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .Times a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Division a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Remainder a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Modulo a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .LessThan a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .GreaterThan a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .LessEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .GreaterEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVNot a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .BVAnd a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVOr a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVXor a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVShiftLeft a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVAShiftRight a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVLShiftRight a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BVNarrowingCast a0 _, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .BVWideningCast a0 _, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .BVUnsignedToSigned a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .BVSignedToUnsigned a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .BVToInt a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .IntToBV _ _ a2, h => by have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .FPEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPAdd a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .FPSub a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .FPUMinus a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPFMA a0 a1 a2 a3, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; have := anyE_pure hq hk hy hc hu a3; simp_all [pure_expr, anyE, gapE]
  | .FPMul a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .FPDiv a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .FPAbs a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPMax a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPMin a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPRound a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .Sqrt a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPCast _ _ a2 a3, h => by have := anyE_pure hq hk hy hc hu a2; have := anyE_pure hq hk hy hc hu a3; simp_all [pure_expr, anyE, gapE]
  | .FPFromBinary _ _ a2, h => by have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .FPToBV _ _ a2 a3, h => by have := anyE_pure hq hk hy hc hu a2; have := anyE_pure hq hk hy hc hu a3; simp_all [pure_expr, anyE, gapE]
  | .FPToReal a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPLessThan a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPGreaterThan a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPLessEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPGreaterEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FPIsZero a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPIsInfinite a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPIsNaN a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPIsNegative a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPIsPositive a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPIsNormal a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FPIsSubnormal a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .Tuple a0, h => by have := anyL_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .TupleSelect a0 _, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .FiniteSet a0 a1, h => by have := anyL_pure hq hk hy hc hu a0; have := hq a1; simp_all [pure_expr, anyE, gapE]
  | .SetAdd a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .ElementOfSet a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .SubsetOf a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .SetIntersection a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .SetUnion a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .SetDifference a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FiniteBag a0 a1, h => by have := anyPairs_pure hq hk hy hc hu a0; have := hq a1; simp_all [pure_expr, anyE, gapE]
  | .BagAdd a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .MultiplicityInBag a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BagIntersection a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BagUnion a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .BagDifference a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .FiniteMap a0 a1 a2 a3, h => by have := anyPairs_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := hq a2; have := hy a2; have := hq a3; simp_all [pure_expr, anyE, gapE]
  | .MapApply a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .MapUpdated a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .MapMerge a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .PropAnd a0, h => by have := anyL_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .PropOr a0, h => by have := anyL_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .PropImplies a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .PropNot a0, h => by have := anyE_pure hq hk hy hc hu a0; simp_all [pure_expr, anyE, gapE]
  | .PropEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .PropIf a0 a1 a2, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; have := anyE_pure hq hk hy hc hu a2; simp_all [pure_expr, anyE, gapE]
  | .PropAssume a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .ExtEquals a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .ExtElementOfSet a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
  | .ExtSubsetOf a0 a1, h => by have := anyE_pure hq hk hy hc hu a0; have := anyE_pure hq hk hy hc hu a1; simp_all [pure_expr, anyE, gapE]
theorem anyL_pure (hq : ∀ t, declared_type ss t = true → q t = false)
    (hk : ∀ t, declared_type ss t = true → K.paramOk t = true)
    (hy : ∀ t, declared_type ss t = true → K.keyOk t = true)
    (hc : ∀ g ts, declared_types ss ts = true → K.callOk g ts = true)
    (hu : ∀ g ts, declared_types ss ts = true → K.ucallOk g ts = true) :
    ∀ es : List Expr, pure_exprs ss es = true → anyL (gapE K) q es = false
  | [], _ => rfl
  | e :: es, h => by
    have := anyE_pure hq hk hy hc hu e; have := anyL_pure hq hk hy hc hu es; simp_all [pure_exprs, anyL]
theorem anyPairs_pure (hq : ∀ t, declared_type ss t = true → q t = false)
    (hk : ∀ t, declared_type ss t = true → K.paramOk t = true)
    (hy : ∀ t, declared_type ss t = true → K.keyOk t = true)
    (hc : ∀ g ts, declared_types ss ts = true → K.callOk g ts = true)
    (hu : ∀ g ts, declared_types ss ts = true → K.ucallOk g ts = true) :
    ∀ es : List ExprPair, pure_entries ss es = true → anyPairs (gapE K) q es = false
  | [], _ => rfl
  | .ExprPair a b :: es, h => by
    have := anyE_pure hq hk hy hc hu a; have := anyE_pure hq hk hy hc hu b; have := anyPairs_pure hq hk hy hc hu es
    simp_all [pure_entries, anyPairs]
end

/-- A pure expression whose declared types don't mention the datatype of the encoder is
`gapFree`, where the declared types may be those of the parameters of lambdas (`EncCfg.paramOk`). -/
theorem gapFree_pure {N : Names} (hq : ∀ t, declared_type ss t = true → noBag N t = true)
    (hk : ∀ t, declared_type ss t = true → K.paramOk t = true)
    (hy : ∀ t, declared_type ss t = true → K.keyOk t = true)
    (hc : ∀ g ts, declared_types ss ts = true → K.callOk g ts = true)
    (hu : ∀ g ts, declared_types ss ts = true → K.ucallOk g ts = true) {e : Expr}
    (h : pure_expr ss e = true) : gapFree N K e = true := by
  simp only [gapFree, Bool.not_eq_true']
  exact anyE_pure (fun t ht => by simp [hq t ht]) hk hy hc hu e h

end

end Inox.Encoded
