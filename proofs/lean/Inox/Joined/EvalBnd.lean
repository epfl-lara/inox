/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehEval

/-! # The evaluator's cases as chains of `bnd` (generated from `Semantics.lean`) -/

namespace Inox.Joined
open Inox.Semantics

set_option maxHeartbeats 1000000

theorem eval_bnd_Assume (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (pred) (body) :
    eval O P guarded fuel env (Expr.Assume pred body) =
    (bnd (eval_bool O P guarded fuel env pred) (fun b =>
      (if _h : b = true then
        (eval O P guarded fuel env body)
      else
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Variable (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (x) :
    eval O P guarded fuel env (Expr.Variable x) =
    (lookup_var (env_vars env) x) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Let (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (x) (value) (body) :
    eval O P guarded fuel env (Expr.Let x value body) =
    (bnd (eval O P guarded fuel env value) (fun v =>
      (eval O P guarded fuel (env_bind env x v) body))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Application (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (callee) (args) :
    eval O P guarded fuel env (Expr.Application callee args) =
    (bnd (eval O P guarded fuel env callee) (fun f =>
      (bnd (eval_list O P guarded fuel env args) (fun vs =>
        (apply O P guarded fuel f vs))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Lambda (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (params) (body) :
    eval O P guarded fuel env (Expr.Lambda params body) =
    (Result.Ok (Value.ClosureV params body (capture env (Expr.Lambda params body)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Forall (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (params) (body) :
    eval O P guarded fuel env (Expr.Forall params body) =
    (Result.Ok (Value.PropV (Expr.Forall params body) (capture env (Expr.Forall params body)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_UninterpretedCall (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (f) (tps) (args) :
    eval O P guarded fuel env (Expr.UninterpretedCall f tps args) =
    (bnd (eval_list O P guarded fuel env args) (fun vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (bnd (lookup_interpretation is f (erase_all (O.resolve_all (env_types env) tps))) (fun i =>
            (match i with
            | (Interpretation.Interpretation _ _ params body) =>
              (bnd (bind_all params vs) (fun bs =>
                (eval O P guarded (fuel - (1 : Int)) (Env.Env List.nil bs) body)))))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Error (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.Error) =
    Result.Stuck := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FunctionInvocation (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (f) (tps) (args) :
    eval O P guarded fuel env (Expr.FunctionInvocation f tps args) =
    (bnd (eval_list O P guarded fuel env args) (fun vs =>
      (call O P guarded fuel f tps (env_types env) vs))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_IfExpr (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (cond) (thenn) (elze) :
    eval O P guarded fuel env (Expr.IfExpr cond thenn elze) =
    (bnd (eval_bool O P guarded fuel env cond) (fun b =>
      (if _h : b = true then
        (eval O P guarded fuel env thenn)
      else
        (eval O P guarded fuel env elze)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_CharLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (c) :
    eval O P guarded fuel env (Expr.CharLiteral c) =
    (Result.Ok (Value.CharV c)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (s) (w) (x) :
    eval O P guarded fuel env (Expr.BVLiteral s w x) =
    (Result.Ok (Value.BVV s w x)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_IntegerLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (i) :
    eval O P guarded fuel env (Expr.IntegerLiteral i) =
    (Result.Ok (Value.IntV i)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FractionLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (n) (d) :
    eval O P guarded fuel env (Expr.FractionLiteral n d) =
    (real n d) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e) (s) (x) :
    eval O P guarded fuel env (Expr.FPLiteral e s x) =
    (Result.Ok (Value.FPV e s (fp_canonical e s x))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BooleanLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (b) :
    eval O P guarded fuel env (Expr.BooleanLiteral b) =
    (Result.Ok (Value.BoolV b)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_StringLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (cs) :
    eval O P guarded fuel env (Expr.StringLiteral cs) =
    (Result.Ok (Value.StringV cs)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_UnitLiteral (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.UnitLiteral) =
    (Result.Ok Value.UnitV) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_RoundNearestTiesToEven (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.RoundNearestTiesToEven) =
    (Result.Ok (Value.RoundingModeV RoundingMode.RNE)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_RoundNearestTiesToAway (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.RoundNearestTiesToAway) =
    (Result.Ok (Value.RoundingModeV RoundingMode.RNA)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_RoundTowardPositive (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.RoundTowardPositive) =
    (Result.Ok (Value.RoundingModeV RoundingMode.RTP)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_RoundTowardNegative (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.RoundTowardNegative) =
    (Result.Ok (Value.RoundingModeV RoundingMode.RTN)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_RoundTowardZero (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env)  :
    eval O P guarded fuel env (Expr.RoundTowardZero) =
    (Result.Ok (Value.RoundingModeV RoundingMode.RTZ)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_ADT (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (c) (tps) (args) :
    eval O P guarded fuel env (Expr.ADT c tps args) =
    (bnd (eval_list O P guarded fuel env args) (fun vs =>
      (construct O P guarded fuel env c tps vs))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_IsConstructor (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (adt) (c) :
    eval O P guarded fuel env (Expr.IsConstructor adt c) =
    (bnd (eval O P guarded fuel env adt) (fun v =>
      (match v with
      | (Value.ADTV d _ _) =>
        (Result.Ok (Value.BoolV (decide (c = d))))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_ADTSelector (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (adt) (sel) :
    eval O P guarded fuel env (Expr.ADTSelector adt sel) =
    (bnd (eval O P guarded fuel env adt) (fun v =>
      (match v with
      | (Value.ADTV c _ vs) =>
        (match P with
        | (Program.Program _ cs _ _ _ _) =>
          (bnd (lookup_ctor cs c) (fun k =>
            (match k with
            | (Constructor.Constructor _ _ fields) =>
              (select_field fields vs sel)))))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Equals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Equals lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bnd (O.value_eq P fuel a b) (fun same =>
          (Result.Ok (Value.BoolV same)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_And (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es) :
    eval O P guarded fuel env (Expr.And es) =
    (eval_and O P guarded fuel env es) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Or (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es) :
    eval O P guarded fuel env (Expr.Or es) =
    (eval_or O P guarded fuel env es) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Implies (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Implies lhs rhs) =
    (bnd (eval_bool O P guarded fuel env lhs) (fun a =>
      (if _h : a = true then
        (bnd (eval_bool O P guarded fuel env rhs) (fun b =>
          (Result.Ok (Value.BoolV b))))
      else
        (Result.Ok (Value.BoolV true))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Not (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.Not expr) =
    (bnd (eval_bool O P guarded fuel env expr) (fun a =>
      (Result.Ok (Value.BoolV (!a))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_StringConcat (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.StringConcat lhs rhs) =
    (bnd (eval_string O P guarded fuel env lhs) (fun a =>
      (bnd (eval_string O P guarded fuel env rhs) (fun b =>
        (Result.Ok (Value.StringV (append_chars a b))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_SubString (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) (start) (end_) :
    eval O P guarded fuel env (Expr.SubString expr start end_) =
    (bnd (eval_string O P guarded fuel env expr) (fun cs =>
      (bnd (eval_int O P guarded fuel env start) (fun b =>
        (bnd (eval_int O P guarded fuel env end_) (fun c =>
          (if _h : (b < (0 : Int)) ∨ (c ≤ b) then
            (Result.Ok (Value.StringV List.nil))
          else
            (Result.Ok (Value.StringV (take (c - b) (drop b cs))))))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_StringLength (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.StringLength expr) =
    (bnd (eval_string O P guarded fuel env expr) (fun cs =>
      (Result.Ok (Value.IntV (length cs))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Plus (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Plus lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (arith_plus a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Minus (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Minus lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (arith_minus a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_UMinus (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.UMinus expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (arith_neg a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Times (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Times lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (arith_times a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Division (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Division lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (arith_div a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Remainder (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Remainder lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (arith_rem a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Modulo (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.Modulo lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (arith_mod a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_LessThan (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.LessThan lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bnd (arith_lt a b) (fun r =>
          (Result.Ok (Value.BoolV r)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_GreaterThan (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.GreaterThan lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bnd (arith_lt b a) (fun r =>
          (Result.Ok (Value.BoolV r)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_LessEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.LessEquals lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bnd (arith_le a b) (fun r =>
          (Result.Ok (Value.BoolV r)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_GreaterEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.GreaterEquals lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bnd (arith_le b a) (fun r =>
          (Result.Ok (Value.BoolV r)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVNot (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.BVNot expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVAnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BVAnd lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bv_binary BitOp.AndOp a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVOr (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BVOr lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bv_binary BitOp.OrOp a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVXor (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BVXor lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bv_binary BitOp.XorOp a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVShiftLeft (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BVShiftLeft lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bv_binary BitOp.ShiftLeftOp a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVAShiftRight (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BVAShiftRight lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bv_binary BitOp.AShiftRightOp a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVLShiftRight (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BVLShiftRight lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (bv_binary BitOp.LShiftRightOp a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVNarrowingCast (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) (w) :
    eval O P guarded fuel env (Expr.BVNarrowingCast expr w) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (bv_cast a w))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVWideningCast (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) (w) :
    eval O P guarded fuel env (Expr.BVWideningCast expr w) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (bv_cast a w))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVUnsignedToSigned (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.BVUnsignedToSigned expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.BVV false w x) =>
        (Result.Ok (Value.BVV true w x))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVSignedToUnsigned (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.BVSignedToUnsigned expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.BVV true w x) =>
        (Result.Ok (Value.BVV false w x))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BVToInt (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.BVToInt expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.IntV (bv_int s w x)))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_IntToBV (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (w) (s) (expr) :
    eval O P guarded fuel env (Expr.IntToBV w s expr) =
    (bnd (eval_int O P guarded fuel env expr) (fun i =>
      (Result.Ok (bv s w i)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPEquals lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_rel FPRel.FPEqRel a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPAdd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPAdd rm lhs rhs) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env lhs) (fun a =>
        (bnd (eval O P guarded fuel env rhs) (fun b =>
          (fp_binary FPOp.FPAddOp m a b))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPSub (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPSub rm lhs rhs) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env lhs) (fun a =>
        (bnd (eval O P guarded fuel env rhs) (fun b =>
          (fp_binary FPOp.FPSubOp m a b))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPUMinus (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPUMinus expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_neg e s x)))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPFMA (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (e1) (e2) (e3) :
    eval O P guarded fuel env (Expr.FPFMA rm e1 e2 e3) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env e1) (fun a =>
        (bnd (eval O P guarded fuel env e2) (fun b =>
          (bnd (eval O P guarded fuel env e3) (fun c =>
            (match a with
            | (Value.FPV e s x) =>
              (match b with
              | (Value.FPV e2 s2 y) =>
                (match c with
                | (Value.FPV e3 s3 z) =>
                  (if _h : ((e = e2) ∧ (s = s2)) ∧ ((e = e3) ∧ (s = s3)) then
                    (Result.Ok (Value.FPV e s (fp_fma m e s x y z)))
                  else
                    Result.Stuck)
                | _ =>
                  Result.Stuck)
              | _ =>
                Result.Stuck)
            | _ =>
              Result.Stuck))))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPMul (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPMul rm lhs rhs) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env lhs) (fun a =>
        (bnd (eval O P guarded fuel env rhs) (fun b =>
          (fp_binary FPOp.FPMulOp m a b))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPDiv (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPDiv rm lhs rhs) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env lhs) (fun a =>
        (bnd (eval O P guarded fuel env rhs) (fun b =>
          (fp_binary FPOp.FPDivOp m a b))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPAbs (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPAbs expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_abs e s x)))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPMax (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPMax lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPMin (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPMin lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_binary FPOp.FPMinOp RoundingMode.RNE a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPRound (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (expr) :
    eval O P guarded fuel env (Expr.FPRound rm expr) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env expr) (fun a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_round_integral m e s x)))
        | _ =>
          Result.Stuck))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Sqrt (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (rm) (expr) :
    eval O P guarded fuel env (Expr.Sqrt rm expr) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env expr) (fun a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_sqrt m e s x)))
        | _ =>
          Result.Stuck))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPCast (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e) (s) (rm) (expr) :
    eval O P guarded fuel env (Expr.FPCast e s rm expr) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env expr) (fun a =>
        (bnd (fp_cast m e s a) (fun x =>
          (Result.Ok (Value.FPV e s x)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPFromBinary (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e) (s) (expr) :
    eval O P guarded fuel env (Expr.FPFromBinary e s expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.BVV _ w x) =>
        (if _h : w = (e + s) then
          (Result.Ok (Value.FPV e s (fp_canonical e s x)))
        else
          Result.Stuck)
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPToBV (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (w) (sg) (rm) (expr) :
    eval O P guarded fuel env (Expr.FPToBV w sg rm expr) =
    (bnd (eval_rm O P guarded fuel env rm) (fun m =>
      (bnd (eval O P guarded fuel env expr) (fun a =>
        (match a with
        | (Value.FPV e s x) =>
          (let lo := (if _h : sg = true then
              ((0 : Int) - (pow2 (w - (1 : Int))))
            else
              (0 : Int))
          (let hi := (if _h : sg = true then
              ((pow2 (w - (1 : Int))) - (1 : Int))
            else
              ((pow2 w) - (1 : Int)))
          (Result.Ok (bv sg w (fp_to_int m e s x lo hi)))))
        | _ =>
          Result.Stuck))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPToReal (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPToReal expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (match a with
      | (Value.FPV e s x) =>
        (if _h : ((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true) then
          Result.Stuck
        else
          (match (fp_rat e s x) with
          | (Rat.Rat n d) =>
            (real n d)))
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPLessThan (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPLessThan lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_rel FPRel.FPLtRel a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPGreaterThan (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPGreaterThan lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_rel FPRel.FPLtRel b a))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPLessEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPLessEquals lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_rel FPRel.FPLeRel a b))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPGreaterEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.FPGreaterEquals lhs rhs) =
    (bnd (eval O P guarded fuel env lhs) (fun a =>
      (bnd (eval O P guarded fuel env rhs) (fun b =>
        (fp_rel FPRel.FPLeRel b a))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsZero (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsZero expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.ZeroClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsInfinite (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsInfinite expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.InfiniteClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsNaN (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsNaN expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.NaNClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsNegative (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsNegative expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.NegativeClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsPositive (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsPositive expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.PositiveClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsNormal (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsNormal expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.NormalClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FPIsSubnormal (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.FPIsSubnormal expr) =
    (bnd (eval O P guarded fuel env expr) (fun a =>
      (fp_class FPClass.SubnormalClass a))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_Tuple (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es) :
    eval O P guarded fuel env (Expr.Tuple es) =
    (bnd (eval_list O P guarded fuel env es) (fun vs =>
      (Result.Ok (Value.TupleV vs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_TupleSelect (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (tuple) (i) :
    eval O P guarded fuel env (Expr.TupleSelect tuple i) =
    (bnd (eval O P guarded fuel env tuple) (fun t =>
      (match t with
      | (Value.TupleV vs) =>
        (nth vs i)
      | _ =>
        Result.Stuck))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FiniteSet (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es) (base) :
    eval O P guarded fuel env (Expr.FiniteSet es base) =
    (bnd (eval_list O P guarded fuel env es) (fun vs =>
      (bnd (set_insert_all O P fuel List.nil vs) (fun xs =>
        (Result.Ok (Value.SetV (O.resolve (env_types env) base) xs)))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_SetAdd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (set) (elem) :
    eval O P guarded fuel env (Expr.SetAdd set elem) =
    (bnd (eval_set O P guarded fuel env set) (fun s =>
      (bnd (eval O P guarded fuel env elem) (fun v =>
        (bnd (set_insert O P fuel (set_elems s) v) (fun ys =>
          (Result.Ok (set_with s ys)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_ElementOfSet (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (elem) (set) :
    eval O P guarded fuel env (Expr.ElementOfSet elem set) =
    (bnd (eval O P guarded fuel env elem) (fun v =>
      (bnd (eval_set O P guarded fuel env set) (fun s =>
        (bnd (O.set_contains P fuel (set_elems s) v) (fun in_ =>
          (Result.Ok (Value.BoolV in_)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_SubsetOf (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.SubsetOf lhs rhs) =
    (bnd (eval_set O P guarded fuel env lhs) (fun s =>
      (bnd (eval_set O P guarded fuel env rhs) (fun u =>
        (bnd (O.subset P fuel (set_elems s) (set_elems u)) (fun sub =>
          (Result.Ok (Value.BoolV sub)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_SetIntersection (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.SetIntersection lhs rhs) =
    (bnd (eval_set O P guarded fuel env lhs) (fun s =>
      (bnd (eval_set O P guarded fuel env rhs) (fun u =>
        (bnd (set_filter O P fuel (set_elems s) (set_elems u) true) (fun zs =>
          (Result.Ok (set_with s zs)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_SetUnion (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.SetUnion lhs rhs) =
    (bnd (eval_set O P guarded fuel env lhs) (fun s =>
      (bnd (eval_set O P guarded fuel env rhs) (fun u =>
        (bnd (set_insert_all O P fuel (set_elems s) (set_elems u)) (fun zs =>
          (Result.Ok (set_with s zs)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_SetDifference (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.SetDifference lhs rhs) =
    (bnd (eval_set O P guarded fuel env lhs) (fun s =>
      (bnd (eval_set O P guarded fuel env rhs) (fun u =>
        (bnd (set_filter O P fuel (set_elems s) (set_elems u) false) (fun zs =>
          (Result.Ok (set_with s zs)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FiniteBag (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es) (base) :
    eval O P guarded fuel env (Expr.FiniteBag es base) =
    (bnd (eval_bag_entries O P guarded fuel env List.nil es) (fun xs =>
      (Result.Ok (Value.BagV (O.resolve (env_types env) base) xs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BagAdd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (bag) (elem) :
    eval O P guarded fuel env (Expr.BagAdd bag elem) =
    (bnd (eval_bag O P guarded fuel env bag) (fun b =>
      (bnd (eval O P guarded fuel env elem) (fun v =>
        (bnd (O.bag_get P fuel (bag_entries b) v) (fun n =>
          (bnd (bag_set O P fuel (bag_entries b) v (n + (1 : Int))) (fun ys =>
            (Result.Ok (bag_with b ys)))))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_MultiplicityInBag (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (elem) (bag) :
    eval O P guarded fuel env (Expr.MultiplicityInBag elem bag) =
    (bnd (eval O P guarded fuel env elem) (fun v =>
      (bnd (eval_bag O P guarded fuel env bag) (fun b =>
        (bnd (O.bag_get P fuel (bag_entries b) v) (fun n =>
          (Result.Ok (Value.IntV n)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BagIntersection (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BagIntersection lhs rhs) =
    (bnd (eval_bag O P guarded fuel env lhs) (fun b =>
      (bnd (eval_bag O P guarded fuel env rhs) (fun c =>
        (bnd (bag_merge O P fuel BagOp.IntersectionOp List.nil (bag_entries b) (bag_entries c)) (fun zs =>
          (Result.Ok (bag_with b zs)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BagUnion (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BagUnion lhs rhs) =
    (bnd (eval_bag O P guarded fuel env lhs) (fun b =>
      (bnd (eval_bag O P guarded fuel env rhs) (fun c =>
        (bnd (bag_add_all O P fuel (bag_entries b) (bag_entries c)) (fun zs =>
          (Result.Ok (bag_with b zs)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_BagDifference (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.BagDifference lhs rhs) =
    (bnd (eval_bag O P guarded fuel env lhs) (fun b =>
      (bnd (eval_bag O P guarded fuel env rhs) (fun c =>
        (bnd (bag_merge O P fuel BagOp.DifferenceOp List.nil (bag_entries b) (bag_entries c)) (fun zs =>
          (Result.Ok (bag_with b zs)))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_FiniteMap (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (pairs) (default) (kt) (vt) :
    eval O P guarded fuel env (Expr.FiniteMap pairs default kt vt) =
    (bnd (eval_map_entries O P guarded fuel env List.nil pairs) (fun xs =>
      (bnd (eval O P guarded fuel env default) (fun d =>
        (Result.Ok (Value.MapV (O.resolve (env_types env) kt) (O.resolve (env_types env) vt) xs d)))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_MapApply (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (map) (key) :
    eval O P guarded fuel env (Expr.MapApply map key) =
    (bnd (eval O P guarded fuel env map) (fun m =>
      (bnd (eval O P guarded fuel env key) (fun k =>
        (match m with
        | (Value.MapV _ _ xs d) =>
          (O.map_get P fuel xs k d)
        | _ =>
          Result.Stuck))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_MapUpdated (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (map) (key) (value) :
    eval O P guarded fuel env (Expr.MapUpdated map key value) =
    (bnd (eval O P guarded fuel env map) (fun m =>
      (bnd (eval O P guarded fuel env key) (fun k =>
        (bnd (eval O P guarded fuel env value) (fun v =>
          (match m with
          | (Value.MapV kt vt xs d) =>
            (bnd (map_put O P fuel xs k v) (fun ys =>
              (Result.Ok (Value.MapV kt vt ys d))))
          | _ =>
            Result.Stuck))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_MapMerge (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (mask) (map1) (map2) :
    eval O P guarded fuel env (Expr.MapMerge mask map1 map2) =
    (bnd (eval_set O P guarded fuel env mask) (fun ks =>
      (bnd (eval O P guarded fuel env map1) (fun m1 =>
        (bnd (eval O P guarded fuel env map2) (fun m2 =>
          (match m1 with
          | (Value.MapV _ _ xs d1) =>
            (match m2 with
            | (Value.MapV kt vt ys d2) =>
              (bnd (map_without O P fuel ys (set_elems ks)) (fun rest =>
                (bnd (map_take O P fuel rest (set_elems ks) xs d1) (fun zs =>
                  (Result.Ok (Value.MapV kt vt zs d2))))))
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck))))))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropAnd (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (exprs) :
    eval O P guarded fuel env (Expr.PropAnd exprs) =
    (Result.Ok (Value.PropV (Expr.PropAnd exprs) (capture env (Expr.PropAnd exprs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropOr (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (exprs) :
    eval O P guarded fuel env (Expr.PropOr exprs) =
    (Result.Ok (Value.PropV (Expr.PropOr exprs) (capture env (Expr.PropOr exprs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropImplies (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.PropImplies lhs rhs) =
    (Result.Ok (Value.PropV (Expr.PropImplies lhs rhs) (capture env (Expr.PropImplies lhs rhs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropNot (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (expr) :
    eval O P guarded fuel env (Expr.PropNot expr) =
    (Result.Ok (Value.PropV (Expr.PropNot expr) (capture env (Expr.PropNot expr)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.PropEquals lhs rhs) =
    (Result.Ok (Value.PropV (Expr.PropEquals lhs rhs) (capture env (Expr.PropEquals lhs rhs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropIf (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (cond) (thenn) (elze) :
    eval O P guarded fuel env (Expr.PropIf cond thenn elze) =
    (Result.Ok (Value.PropV (Expr.PropIf cond thenn elze) (capture env (Expr.PropIf cond thenn elze)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_PropAssume (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (pred) (body) :
    eval O P guarded fuel env (Expr.PropAssume pred body) =
    (if _h : guarded = true then
      (if _h : (O.assumption_holds P (capture env pred) pred) = true then
        (eval O P guarded fuel env body)
      else
        (if _h : (O.assumption_fails P (capture env pred) pred) = true then
          Result.Stuck
        else
          Result.OutOfFuel))
    else
      (eval O P guarded fuel env body)) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_ExtEquals (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.ExtEquals lhs rhs) =
    (Result.Ok (Value.PropV (Expr.ExtEquals lhs rhs) (capture env (Expr.ExtEquals lhs rhs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_ExtElementOfSet (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (elem) (set) :
    eval O P guarded fuel env (Expr.ExtElementOfSet elem set) =
    (Result.Ok (Value.PropV (Expr.ExtElementOfSet elem set) (capture env (Expr.ExtElementOfSet elem set)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

theorem eval_bnd_ExtSubsetOf (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (lhs) (rhs) :
    eval O P guarded fuel env (Expr.ExtSubsetOf lhs rhs) =
    (Result.Ok (Value.PropV (Expr.ExtSubsetOf lhs rhs) (capture env (Expr.ExtSubsetOf lhs rhs)))) := by
  rw [eval]; repeat' (split <;> (try simp only [bnd_ok, bnd_stuck, bnd_oof, *]))

end Inox.Joined
