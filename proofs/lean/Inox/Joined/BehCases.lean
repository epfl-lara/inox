/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehManual

/-! # The cases of evaluation (statements generated from `Semantics.lean`) -/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

variable {O : Oracle} {P : Program} (hO : O.Sound) {gd : Bool} {n : Int} (hR : HRespN O P n)
  (hpred : 0 < n → HvEval O P gd (n - 1)) {tys : List TypeBinding} {vs ws : List Binding}
  (hE : HE O P vs ws)

theorem hv_case_Assume (pred : Expr) (body : Expr)
    (hi_pred : EvH O P gd n (.Env tys vs) (.Env tys ws) pred) (hi_body : EvH O P gd n (.Env tys vs) (.Env tys ws) body) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Assume pred body) := by
  simp only [EvH, eval_bnd_Assume]
  hv_auto

theorem hv_case_Error 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Error) := by
  simp only [EvH, eval_bnd_Error]
  hv_auto

theorem hv_case_IfExpr (cond : Expr) (thenn : Expr) (elze : Expr)
    (hi_cond : EvH O P gd n (.Env tys vs) (.Env tys ws) cond) (hi_thenn : EvH O P gd n (.Env tys vs) (.Env tys ws) thenn) (hi_elze : EvH O P gd n (.Env tys vs) (.Env tys ws) elze) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.IfExpr cond thenn elze) := by
  simp only [EvH, eval_bnd_IfExpr]
  hv_auto

theorem hv_case_CharLiteral (code : Int)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.CharLiteral code) := by
  simp only [EvH, eval_bnd_CharLiteral]
  hv_auto

theorem hv_case_BVLiteral (signed : Bool) (width : Int) (bits : Int)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVLiteral signed width bits) := by
  simp only [EvH, eval_bnd_BVLiteral]
  hv_auto

theorem hv_case_IntegerLiteral (value : Int)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.IntegerLiteral value) := by
  simp only [EvH, eval_bnd_IntegerLiteral]
  hv_auto

theorem hv_case_FractionLiteral (num : Int) (den : Int)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FractionLiteral num den) := by
  simp only [EvH, eval_bnd_FractionLiteral]
  hv_auto

theorem hv_case_FPLiteral (exponent : Int) (significand : Int) (bits : Int)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPLiteral exponent significand bits) := by
  simp only [EvH, eval_bnd_FPLiteral]
  hv_auto

theorem hv_case_BooleanLiteral (value : Bool)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BooleanLiteral value) := by
  simp only [EvH, eval_bnd_BooleanLiteral]
  hv_auto

theorem hv_case_StringLiteral (chars : List Int)
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.StringLiteral chars) := by
  simp only [EvH, eval_bnd_StringLiteral]
  hv_auto

theorem hv_case_UnitLiteral 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.UnitLiteral) := by
  simp only [EvH, eval_bnd_UnitLiteral]
  hv_auto

theorem hv_case_RoundNearestTiesToEven 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.RoundNearestTiesToEven) := by
  simp only [EvH, eval_bnd_RoundNearestTiesToEven]
  hv_auto

theorem hv_case_RoundNearestTiesToAway 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.RoundNearestTiesToAway) := by
  simp only [EvH, eval_bnd_RoundNearestTiesToAway]
  hv_auto

theorem hv_case_RoundTowardPositive 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.RoundTowardPositive) := by
  simp only [EvH, eval_bnd_RoundTowardPositive]
  hv_auto

theorem hv_case_RoundTowardNegative 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.RoundTowardNegative) := by
  simp only [EvH, eval_bnd_RoundTowardNegative]
  hv_auto

theorem hv_case_RoundTowardZero 
     :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.RoundTowardZero) := by
  simp only [EvH, eval_bnd_RoundTowardZero]
  hv_auto

theorem hv_case_And (exprs : List Expr)
    (hi_exprs : ∀ a ∈ exprs, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.And exprs) := by
  simp only [EvH, eval_bnd_And]
  hv_auto

theorem hv_case_Or (exprs : List Expr)
    (hi_exprs : ∀ a ∈ exprs, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Or exprs) := by
  simp only [EvH, eval_bnd_Or]
  hv_auto

theorem hv_case_Implies (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Implies lhs rhs) := by
  simp only [EvH, eval_bnd_Implies]
  hv_auto

theorem hv_case_Not (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Not expr) := by
  simp only [EvH, eval_bnd_Not]
  hv_auto

theorem hv_case_StringConcat (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.StringConcat lhs rhs) := by
  simp only [EvH, eval_bnd_StringConcat]
  hv_auto

theorem hv_case_SubString (expr : Expr) (start : Expr) (end_ : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) (hi_start : EvH O P gd n (.Env tys vs) (.Env tys ws) start) (hi_end_ : EvH O P gd n (.Env tys vs) (.Env tys ws) end_) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.SubString expr start end_) := by
  simp only [EvH, eval_bnd_SubString]
  hv_auto

theorem hv_case_StringLength (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.StringLength expr) := by
  simp only [EvH, eval_bnd_StringLength]
  hv_auto

theorem hv_case_Plus (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Plus lhs rhs) := by
  simp only [EvH, eval_bnd_Plus]
  hv_auto

theorem hv_case_Minus (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Minus lhs rhs) := by
  simp only [EvH, eval_bnd_Minus]
  hv_auto

theorem hv_case_UMinus (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.UMinus expr) := by
  simp only [EvH, eval_bnd_UMinus]
  hv_auto

theorem hv_case_Times (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Times lhs rhs) := by
  simp only [EvH, eval_bnd_Times]
  hv_auto

theorem hv_case_Division (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Division lhs rhs) := by
  simp only [EvH, eval_bnd_Division]
  hv_auto

theorem hv_case_Remainder (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Remainder lhs rhs) := by
  simp only [EvH, eval_bnd_Remainder]
  hv_auto

theorem hv_case_Modulo (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Modulo lhs rhs) := by
  simp only [EvH, eval_bnd_Modulo]
  hv_auto

theorem hv_case_LessThan (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.LessThan lhs rhs) := by
  simp only [EvH, eval_bnd_LessThan]
  hv_auto

theorem hv_case_GreaterThan (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.GreaterThan lhs rhs) := by
  simp only [EvH, eval_bnd_GreaterThan]
  hv_auto

theorem hv_case_BVNot (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVNot expr) := by
  simp only [EvH, eval_bnd_BVNot]
  hv_auto

theorem hv_case_BVAnd (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVAnd lhs rhs) := by
  simp only [EvH, eval_bnd_BVAnd]
  hv_auto

theorem hv_case_BVOr (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVOr lhs rhs) := by
  simp only [EvH, eval_bnd_BVOr]
  hv_auto

theorem hv_case_BVXor (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVXor lhs rhs) := by
  simp only [EvH, eval_bnd_BVXor]
  hv_auto

theorem hv_case_BVShiftLeft (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVShiftLeft lhs rhs) := by
  simp only [EvH, eval_bnd_BVShiftLeft]
  hv_auto

theorem hv_case_BVAShiftRight (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVAShiftRight lhs rhs) := by
  simp only [EvH, eval_bnd_BVAShiftRight]
  hv_auto

theorem hv_case_BVLShiftRight (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVLShiftRight lhs rhs) := by
  simp only [EvH, eval_bnd_BVLShiftRight]
  hv_auto

theorem hv_case_BVNarrowingCast (expr : Expr) (width : Int)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVNarrowingCast expr width) := by
  simp only [EvH, eval_bnd_BVNarrowingCast]
  hv_auto

theorem hv_case_BVWideningCast (expr : Expr) (width : Int)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVWideningCast expr width) := by
  simp only [EvH, eval_bnd_BVWideningCast]
  hv_auto

theorem hv_case_BVUnsignedToSigned (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVUnsignedToSigned expr) := by
  simp only [EvH, eval_bnd_BVUnsignedToSigned]
  hv_auto

theorem hv_case_BVSignedToUnsigned (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVSignedToUnsigned expr) := by
  simp only [EvH, eval_bnd_BVSignedToUnsigned]
  hv_auto

theorem hv_case_BVToInt (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.BVToInt expr) := by
  simp only [EvH, eval_bnd_BVToInt]
  hv_auto

theorem hv_case_IntToBV (width : Int) (signed : Bool) (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.IntToBV width signed expr) := by
  simp only [EvH, eval_bnd_IntToBV]
  hv_auto

theorem hv_case_FPEquals (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPEquals lhs rhs) := by
  simp only [EvH, eval_bnd_FPEquals]
  hv_auto

theorem hv_case_FPAdd (rm : Expr) (lhs : Expr) (rhs : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPAdd rm lhs rhs) := by
  simp only [EvH, eval_bnd_FPAdd]
  hv_auto

theorem hv_case_FPSub (rm : Expr) (lhs : Expr) (rhs : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPSub rm lhs rhs) := by
  simp only [EvH, eval_bnd_FPSub]
  hv_auto

theorem hv_case_FPUMinus (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPUMinus expr) := by
  simp only [EvH, eval_bnd_FPUMinus]
  hv_auto

theorem hv_case_FPFMA (rm : Expr) (e1 : Expr) (e2 : Expr) (e3 : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_e1 : EvH O P gd n (.Env tys vs) (.Env tys ws) e1) (hi_e2 : EvH O P gd n (.Env tys vs) (.Env tys ws) e2) (hi_e3 : EvH O P gd n (.Env tys vs) (.Env tys ws) e3) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPFMA rm e1 e2 e3) := by
  simp only [EvH, eval_bnd_FPFMA]
  hv_auto

theorem hv_case_FPMul (rm : Expr) (lhs : Expr) (rhs : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPMul rm lhs rhs) := by
  simp only [EvH, eval_bnd_FPMul]
  hv_auto

theorem hv_case_FPDiv (rm : Expr) (lhs : Expr) (rhs : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPDiv rm lhs rhs) := by
  simp only [EvH, eval_bnd_FPDiv]
  hv_auto

theorem hv_case_FPAbs (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPAbs expr) := by
  simp only [EvH, eval_bnd_FPAbs]
  hv_auto

theorem hv_case_FPMax (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPMax lhs rhs) := by
  simp only [EvH, eval_bnd_FPMax]
  hv_auto

theorem hv_case_FPMin (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPMin lhs rhs) := by
  simp only [EvH, eval_bnd_FPMin]
  hv_auto

theorem hv_case_FPRound (rm : Expr) (expr : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPRound rm expr) := by
  simp only [EvH, eval_bnd_FPRound]
  hv_auto

theorem hv_case_Sqrt (rm : Expr) (expr : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Sqrt rm expr) := by
  simp only [EvH, eval_bnd_Sqrt]
  hv_auto

theorem hv_case_FPCast (exponent : Int) (significand : Int) (rm : Expr) (expr : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPCast exponent significand rm expr) := by
  simp only [EvH, eval_bnd_FPCast]
  hv_auto

theorem hv_case_FPFromBinary (exponent : Int) (significand : Int) (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPFromBinary exponent significand expr) := by
  simp only [EvH, eval_bnd_FPFromBinary]
  hv_auto

theorem hv_case_FPToBV (width : Int) (signed : Bool) (rm : Expr) (expr : Expr)
    (hi_rm : EvH O P gd n (.Env tys vs) (.Env tys ws) rm) (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPToBV width signed rm expr) := by
  simp only [EvH, eval_bnd_FPToBV]
  hv_auto

theorem hv_case_FPToReal (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPToReal expr) := by
  simp only [EvH, eval_bnd_FPToReal]
  hv_auto

theorem hv_case_FPLessThan (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPLessThan lhs rhs) := by
  simp only [EvH, eval_bnd_FPLessThan]
  hv_auto

theorem hv_case_FPGreaterThan (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPGreaterThan lhs rhs) := by
  simp only [EvH, eval_bnd_FPGreaterThan]
  hv_auto

theorem hv_case_FPLessEquals (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPLessEquals lhs rhs) := by
  simp only [EvH, eval_bnd_FPLessEquals]
  hv_auto

theorem hv_case_FPGreaterEquals (lhs : Expr) (rhs : Expr)
    (hi_lhs : EvH O P gd n (.Env tys vs) (.Env tys ws) lhs) (hi_rhs : EvH O P gd n (.Env tys vs) (.Env tys ws) rhs) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPGreaterEquals lhs rhs) := by
  simp only [EvH, eval_bnd_FPGreaterEquals]
  hv_auto

theorem hv_case_FPIsZero (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsZero expr) := by
  simp only [EvH, eval_bnd_FPIsZero]
  hv_auto

theorem hv_case_FPIsInfinite (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsInfinite expr) := by
  simp only [EvH, eval_bnd_FPIsInfinite]
  hv_auto

theorem hv_case_FPIsNaN (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsNaN expr) := by
  simp only [EvH, eval_bnd_FPIsNaN]
  hv_auto

theorem hv_case_FPIsNegative (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsNegative expr) := by
  simp only [EvH, eval_bnd_FPIsNegative]
  hv_auto

theorem hv_case_FPIsPositive (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsPositive expr) := by
  simp only [EvH, eval_bnd_FPIsPositive]
  hv_auto

theorem hv_case_FPIsNormal (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsNormal expr) := by
  simp only [EvH, eval_bnd_FPIsNormal]
  hv_auto

theorem hv_case_FPIsSubnormal (expr : Expr)
    (hi_expr : EvH O P gd n (.Env tys vs) (.Env tys ws) expr) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.FPIsSubnormal expr) := by
  simp only [EvH, eval_bnd_FPIsSubnormal]
  hv_auto

theorem hv_case_Tuple (exprs : List Expr)
    (hi_exprs : ∀ a ∈ exprs, EvH O P gd n (.Env tys vs) (.Env tys ws) a) :
    EvH O P gd n (.Env tys vs) (.Env tys ws) (Expr.Tuple exprs) := by
  simp only [EvH, eval_bnd_Tuple]
  hv_auto

end Inox.Joined
