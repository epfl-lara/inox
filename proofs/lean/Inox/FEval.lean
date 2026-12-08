/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.MonoAll

/-!
# The evaluator with a graph for the functions that no equation defines

`feval G` is a copy of the evaluator of the semantics (`eval`) where a call of a function `f`
with `G f = some g` has the result `g` of its arguments, whatever the program says of `f`, and
where a Boolean quantifier is evaluated as `Oracle.Sound.bool_forall_result` states, at instances
that `feval` evaluates. A function of the query that no equation defines may then be any function of its
arguments, such as the application of a closure of the input in the program of the input.
-/

set_option linter.unusedVariables false

namespace Inox.Semantics

noncomputable section

open Classical

mutual
def fcall (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) : Result Value :=
  (if _h : fuel ≤ (0 : Int) then
    Result.OutOfFuel
  else
    (match G f with
    | (Option.some g) => (g vs)
    | Option.none =>
    (match P with
    | (Program.Program fs _ _ _ _ _) =>
      (match (lookup_fun fs f) with
      | Result.Ok fd =>
        (match fd with
        | (FunDef.FunDef _ tparams params body) =>
          (match (bind_all params vs) with
          | Result.Ok bs =>
            (feval G O P (fuel - (1 : Int)) (Env.Env (bind_types tparams tps tenv) bs) body)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))))
termination_by (fuel.toNat, 0, 0)

def feval (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  match e with
  | (Expr.Assume pred body) =>
    (match (feval_bool G O P fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (feval G O P fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Variable x) =>
    (lookup_var (env_vars env) x)
  | (Expr.Let x value body) =>
    (match (feval G O P fuel env value) with
    | Result.Ok v =>
      (feval G O P fuel (env_bind env x v) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Application callee args) =>
    (match (feval G O P fuel env callee) with
    | Result.Ok f =>
      (match (feval_list G O P fuel env args) with
      | Result.Ok vs =>
        (fapply G O P fuel f vs)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Lambda params body) =>
    (Result.Ok (Value.ClosureV params body env))
  | (Expr.Forall params body) =>
    (Result.Ok (Value.PropV e env))
  | (Expr.BoolForall params body) =>
    (if _h : fuel ≤ (0 : Int) then
      Result.OutOfFuel
    else
      (if _h : (decide (∃ (vs : List Value), (decide ((ftyped G O P fuel env params vs body) = (Result.Ok (Value.BoolV false)))) = true)) = true then
        (Result.Ok (Value.BoolV false))
      else
        (if _h : (decide (∃ (vs : List Value), (decide ((ftyped G O P fuel env params vs body) = Result.OutOfFuel)) = true)) = true then
          Result.OutOfFuel
        else
          (if _h : (decide (∀ (vs : List Value), (decide ((ftyped G O P fuel env params vs body) = (Result.Ok (Value.BoolV true)))) = true)) = true then
            (Result.Ok (Value.BoolV true))
          else
            Result.Stuck))))
  | (Expr.PropAnd _) => (Result.Ok (Value.PropV e env))
  | (Expr.PropOr _) => (Result.Ok (Value.PropV e env))
  | (Expr.PropImplies _ _) => (Result.Ok (Value.PropV e env))
  | (Expr.PropNot _) => (Result.Ok (Value.PropV e env))
  | (Expr.PropEquals _ _) => (Result.Ok (Value.PropV e env))
  | (Expr.PropIf _ _ _) => (Result.Ok (Value.PropV e env))
  | (Expr.ExtEquals _ _) => (Result.Ok (Value.PropV e env))
  | (Expr.PropAssume pred body) =>
    (feval G O P fuel env body)
  | (Expr.UninterpretedCall f tps args) =>
    (match (feval_list G O P fuel env args) with
    | Result.Ok vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (match (lookup_interpretation is f (O.resolve_all (env_types env) tps)) with
          | Result.Ok i =>
            (match i with
            | (Interpretation.Interpretation _ _ params body) =>
              (match (bind_all params vs) with
              | Result.Ok bs =>
                (feval G O P (fuel - (1 : Int)) (Env.Env List.nil bs) body)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | Expr.Error =>
    Result.Stuck
  | (Expr.FunctionInvocation f tps args) =>
    (match (feval_list G O P fuel env args) with
    | Result.Ok vs =>
      (fcall G O P fuel f tps (env_types env) vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IfExpr cond thenn elze) =>
    (match (feval_bool G O P fuel env cond) with
    | Result.Ok b =>
      (if _h : b = true then
        (feval G O P fuel env thenn)
      else
        (feval G O P fuel env elze))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.CharLiteral c) =>
    (Result.Ok (Value.CharV c))
  | (Expr.BVLiteral s w x) =>
    (Result.Ok (Value.BVV s w x))
  | (Expr.IntegerLiteral i) =>
    (Result.Ok (Value.IntV i))
  | (Expr.FractionLiteral n d) =>
    (real n d)
  | (Expr.FPLiteral e s x) =>
    (Result.Ok (Value.FPV e s (fp_canonical e s x)))
  | (Expr.BooleanLiteral b) =>
    (Result.Ok (Value.BoolV b))
  | (Expr.StringLiteral cs) =>
    (Result.Ok (Value.StringV cs))
  | Expr.UnitLiteral =>
    (Result.Ok Value.UnitV)
  | Expr.RoundNearestTiesToEven =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNE))
  | Expr.RoundNearestTiesToAway =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNA))
  | Expr.RoundTowardPositive =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTP))
  | Expr.RoundTowardNegative =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTN))
  | Expr.RoundTowardZero =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTZ))
  | (Expr.ADT c tps args) =>
    (match (feval_list G O P fuel env args) with
    | Result.Ok vs =>
      (fconstruct G O P fuel env c tps vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IsConstructor adt c) =>
    (match (feval G O P fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV d _ _) =>
        (Result.Ok (Value.BoolV (decide (c = d))))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ADTSelector adt sel) =>
    (match (feval G O P fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV c _ vs) =>
        (match P with
        | (Program.Program _ cs _ _ _ _) =>
          (match (lookup_ctor cs c) with
          | Result.Ok k =>
            (match k with
            | (Constructor.Constructor _ _ fields) =>
              (select_field fields vs sel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Equals lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (match (O.value_eq P fuel a b) with
        | Result.Ok same =>
          (Result.Ok (Value.BoolV same))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.And es) =>
    (feval_and G O P fuel env es)
  | (Expr.Or es) =>
    (feval_or G O P fuel env es)
  | (Expr.Implies lhs rhs) =>
    (match (feval_bool G O P fuel env lhs) with
    | Result.Ok a =>
      (if _h : a = true then
        (match (feval_bool G O P fuel env rhs) with
        | Result.Ok b =>
          (Result.Ok (Value.BoolV b))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      else
        (Result.Ok (Value.BoolV true)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Not expr) =>
    (match (feval_bool G O P fuel env expr) with
    | Result.Ok a =>
      (Result.Ok (Value.BoolV (!a)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringConcat lhs rhs) =>
    (match (feval_string G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval_string G O P fuel env rhs) with
      | Result.Ok b =>
        (Result.Ok (Value.StringV (append_chars a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubString expr start end_) =>
    (match (feval_string G O P fuel env expr) with
    | Result.Ok cs =>
      (match (feval_int G O P fuel env start) with
      | Result.Ok b =>
        (match (feval_int G O P fuel env end_) with
        | Result.Ok c =>
          (if _h : (b < (0 : Int)) ∨ (c ≤ b) then
            (Result.Ok (Value.StringV List.nil))
          else
            (Result.Ok (Value.StringV (take (c - b) (drop b cs)))))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringLength expr) =>
    (match (feval_string G O P fuel env expr) with
    | Result.Ok cs =>
      (Result.Ok (Value.IntV (length cs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Plus lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_plus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Minus lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_minus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.UMinus expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (arith_neg a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Times lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_times a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Division lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_div a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Remainder lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_rem a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Modulo lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_mod a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessThan lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterThan lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessEquals lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterEquals lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNot expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAnd lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AndOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVOr lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.OrOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVXor lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.XorOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVShiftLeft lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.ShiftLeftOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAShiftRight lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVLShiftRight lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.LShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNarrowingCast expr w) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVWideningCast expr w) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVUnsignedToSigned expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV false w x) =>
        (Result.Ok (Value.BVV true w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVSignedToUnsigned expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV true w x) =>
        (Result.Ok (Value.BVV false w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVToInt expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.IntV (bv_int s w x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IntToBV w s expr) =>
    (match (feval_int G O P fuel env expr) with
    | Result.Ok i =>
      (Result.Ok (bv s w i))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPEquals lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPEqRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAdd rm lhs rhs) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env lhs) with
      | Result.Ok a =>
        (match (feval G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPAddOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPSub rm lhs rhs) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env lhs) with
      | Result.Ok a =>
        (match (feval G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPSubOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPUMinus expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_neg e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFMA rm e1 e2 e3) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env e1) with
      | Result.Ok a =>
        (match (feval G O P fuel env e2) with
        | Result.Ok b =>
          (match (feval G O P fuel env e3) with
          | Result.Ok c =>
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
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMul rm lhs rhs) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env lhs) with
      | Result.Ok a =>
        (match (feval G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPMulOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPDiv rm lhs rhs) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env lhs) with
      | Result.Ok a =>
        (match (feval G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPDivOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAbs expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_abs e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMax lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMin lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMinOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPRound rm expr) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_round_integral m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Sqrt rm expr) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_sqrt m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPCast e s rm expr) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env expr) with
      | Result.Ok a =>
        (match (fp_cast m e s a) with
        | Result.Ok x =>
          (Result.Ok (Value.FPV e s x))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFromBinary e s expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV _ w x) =>
        (if _h : w = (e + s) then
          (Result.Ok (Value.FPV e s (fp_canonical e s x)))
        else
          Result.Stuck)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToBV w sg rm expr) =>
    (match (feval_rm G O P fuel env rm) with
    | Result.Ok m =>
      (match (feval G O P fuel env expr) with
      | Result.Ok a =>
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
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToReal expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (if _h : ((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true) then
          Result.Stuck
        else
          (match (fp_rat e s x) with
          | (Rat.Rat n d) =>
            (real n d)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessThan lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterThan lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessEquals lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterEquals lhs rhs) =>
    (match (feval G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsZero expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.ZeroClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsInfinite expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.InfiniteClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNaN expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NaNClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNegative expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NegativeClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsPositive expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.PositiveClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNormal expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsSubnormal expr) =>
    (match (feval G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.SubnormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Tuple es) =>
    (match (feval_list G O P fuel env es) with
    | Result.Ok vs =>
      (Result.Ok (Value.TupleV vs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.TupleSelect tuple i) =>
    (match (feval G O P fuel env tuple) with
    | Result.Ok t =>
      (match t with
      | (Value.TupleV vs) =>
        (nth vs i)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteSet es base) =>
    (match (feval_list G O P fuel env es) with
    | Result.Ok vs =>
      (match (set_insert_all O P fuel List.nil vs) with
      | Result.Ok xs =>
        (Result.Ok (Value.SetV (O.resolve (env_types env) base) xs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetAdd set elem) =>
    (match (feval_set G O P fuel env set) with
    | Result.Ok s =>
      (match (feval G O P fuel env elem) with
      | Result.Ok v =>
        (match (set_insert O P fuel (set_elems s) v) with
        | Result.Ok ys =>
          (Result.Ok (set_with s ys))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ElementOfSet elem set) =>
    (match (feval G O P fuel env elem) with
    | Result.Ok v =>
      (match (feval_set G O P fuel env set) with
      | Result.Ok s =>
        (match (O.set_contains P fuel (set_elems s) v) with
        | Result.Ok in_ =>
          (Result.Ok (Value.BoolV in_))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubsetOf lhs rhs) =>
    (match (feval_set G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_set G O P fuel env rhs) with
      | Result.Ok u =>
        (match (O.subset P fuel (set_elems s) (set_elems u)) with
        | Result.Ok sub =>
          (Result.Ok (Value.BoolV sub))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetIntersection lhs rhs) =>
    (match (feval_set G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_set G O P fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) true) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetUnion lhs rhs) =>
    (match (feval_set G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_set G O P fuel env rhs) with
      | Result.Ok u =>
        (match (set_insert_all O P fuel (set_elems s) (set_elems u)) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetDifference lhs rhs) =>
    (match (feval_set G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_set G O P fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) false) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteBag es base) =>
    (match (feval_bag_entries G O P fuel env List.nil es) with
    | Result.Ok xs =>
      (Result.Ok (Value.BagV (O.resolve (env_types env) base) xs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagAdd bag elem) =>
    (match (feval_bag G O P fuel env bag) with
    | Result.Ok b =>
      (match (feval G O P fuel env elem) with
      | Result.Ok v =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (match (bag_set O P fuel (bag_entries b) v (n + (1 : Int))) with
          | Result.Ok ys =>
            (Result.Ok (bag_with b ys))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MultiplicityInBag elem bag) =>
    (match (feval G O P fuel env elem) with
    | Result.Ok v =>
      (match (feval_bag G O P fuel env bag) with
      | Result.Ok b =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (Result.Ok (Value.IntV n))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagIntersection lhs rhs) =>
    (match (feval_bag G O P fuel env lhs) with
    | Result.Ok b =>
      (match (feval_bag G O P fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.IntersectionOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagUnion lhs rhs) =>
    (match (feval_bag G O P fuel env lhs) with
    | Result.Ok b =>
      (match (feval_bag G O P fuel env rhs) with
      | Result.Ok c =>
        (match (bag_add_all O P fuel (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagDifference lhs rhs) =>
    (match (feval_bag G O P fuel env lhs) with
    | Result.Ok b =>
      (match (feval_bag G O P fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.DifferenceOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteMap pairs default kt vt) =>
    (match (feval_map_entries G O P fuel env List.nil pairs) with
    | Result.Ok xs =>
      (match (feval G O P fuel env default) with
      | Result.Ok d =>
        (Result.Ok (Value.MapV (O.resolve (env_types env) kt) (O.resolve (env_types env) vt) xs d))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapApply map key) =>
    (match (feval G O P fuel env map) with
    | Result.Ok m =>
      (match (feval G O P fuel env key) with
      | Result.Ok k =>
        (match m with
        | (Value.MapV _ _ xs d) =>
          (O.map_get P fuel xs k d)
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapUpdated map key value) =>
    (match (feval G O P fuel env map) with
    | Result.Ok m =>
      (match (feval G O P fuel env key) with
      | Result.Ok k =>
        (match (feval G O P fuel env value) with
        | Result.Ok v =>
          (match m with
          | (Value.MapV kt vt xs d) =>
            (match (map_put O P fuel xs k v) with
            | Result.Ok ys =>
              (Result.Ok (Value.MapV kt vt ys d))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapMerge mask map1 map2) =>
    (match (feval_set G O P fuel env mask) with
    | Result.Ok ks =>
      (match (feval G O P fuel env map1) with
      | Result.Ok m1 =>
        (match (feval G O P fuel env map2) with
        | Result.Ok m2 =>
          (match m1 with
          | (Value.MapV _ _ xs d1) =>
            (match m2 with
            | (Value.MapV kt vt ys d2) =>
              (match (map_without O P fuel ys (set_elems ks)) with
              | Result.Ok rest =>
                (match (map_take O P fuel rest (set_elems ks) xs d1) with
                | Result.Ok zs =>
                  (Result.Ok (Value.MapV kt vt zs d2))
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 0)

def ftyped (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (params : List Param) (vs : List Value) (body : Expr) : Result Value :=
  (match (O.params_typed_at P (fuel - 1) env vs params) with
  | (Result.Ok true) =>
    (finstance G O P fuel env params vs body)
  | (Result.Ok false) =>
    (Result.Ok (Value.BoolV true))
  | Result.Stuck =>
    Result.Stuck
  | Result.OutOfFuel =>
    Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf body, 2)

def finstance (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (params : List Param) (vs : List Value) (body : Expr) : Result Value :=
  (match env with
  | (Env.Env tys vars) =>
    (match (bind_all (param_ids params) vs) with
    | Result.Ok bs =>
      (feval G O P fuel (Env.Env tys (append_env bs vars)) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf body, 1)

def feval_list (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result (List Value) :=
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons e rest) =>
    (match (feval G O P fuel env e) with
    | Result.Ok v =>
      (match (feval_list G O P fuel env rest) with
      | Result.Ok vs =>
        (Result.Ok (List.cons v vs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def feval_int (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  (match (feval G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.IntV i) =>
      (Result.Ok i)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_bool (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Bool :=
  (match (feval G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BoolV b) =>
      (Result.Ok b)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def fconstruct (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (c : Id) (tps : List Ty) (vs : List Value) : Result Value :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match (lookup_ctor cs c) with
    | Result.Ok k =>
      (match k with
      | (Constructor.Constructor _ s _) =>
        (match (lookup_sort ss s) with
        | Result.Ok srt =>
          (match srt with
          | (ADTSort.Sort _ _ Option.none _) =>
            (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
          | (ADTSort.Sort _ _ (Option.some inv) _) =>
            (match (fcall G O P fuel inv tps (env_types env) (List.cons (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) List.nil)) with
            | Result.Ok holds =>
              (match holds with
              | (Value.BoolV true) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | (Value.PropV _ _) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, 0, 1)

def feval_and (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV true))
  | (List.cons e rest) =>
    (match (feval_bool G O P fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (feval_and G O P fuel env rest)
      else
        (Result.Ok (Value.BoolV false)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def feval_or (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV false))
  | (List.cons e rest) =>
    (match (feval_bool G O P fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (Result.Ok (Value.BoolV true))
      else
        (feval_or G O P fuel env rest))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def fapply (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (f : Value) (vs : List Value) : Result Value :=
  (match f with
  | (Value.ClosureV params body (Env.Env tys vars)) =>
    (if _h : fuel ≤ (0 : Int) then
      Result.OutOfFuel
    else
      (match (bind_all (param_ids params) vs) with
      | Result.Ok bs =>
        (feval G O P (fuel - (1 : Int)) (Env.Env tys (append_env bs vars)) body)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
  | _ =>
    Result.Stuck)
termination_by (fuel.toNat, 0, 0)

def feval_rm (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result RoundingMode :=
  (match (feval G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.RoundingModeV rm) =>
      (Result.Ok rm)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_string (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result (List Int) :=
  (match (feval G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.StringV cs) =>
      (Result.Ok cs)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_set (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (feval G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.SetV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_bag (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (feval G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BagV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_bag_entries (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (acc : List BagEntry) (es : List ExprPair) : Result (List BagEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k c) rest) =>
    (match (feval G O P fuel env k) with
    | Result.Ok v =>
      (match (feval_int G O P fuel env c) with
      | Result.Ok n =>
        (match (bag_set O P fuel acc v n) with
        | Result.Ok acc2 =>
          (feval_bag_entries G O P fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def feval_map_entries (G : Id → Option (List Value → Result Value)) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (acc : List MapEntry) (es : List ExprPair) : Result (List MapEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k v) rest) =>
    (match (feval G O P fuel env k) with
    | Result.Ok kv =>
      (match (feval G O P fuel env v) with
      | Result.Ok vv =>
        (match (map_put O P fuel acc kv vv) with
        | Result.Ok acc2 =>
          (feval_map_entries G O P fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)
end

end

/-! The value of a Boolean quantifier in the evaluator with a graph. -/

section BoolForall
variable {G : Id → Option (List Value → Result Value)} {O : Oracle} {P : Program} {fuel : Int}
  {env : Env} {ps : List Param} {body : Expr}

theorem ftyped_of {vs : List Value} {b : Bool}
    (h : O.params_typed_at P (fuel - 1) env vs ps = .Ok b) :
    ftyped G O P fuel env ps vs body =
      if b then finstance G O P fuel env ps vs body else .Ok (.BoolV true) := by
  rw [ftyped, h]
  cases b <;> rfl

open Classical in
theorem feval_bool_forall_false (hf : 0 < fuel)
    (h : ∃ vs, ftyped G O P fuel env ps vs body = .Ok (.BoolV false)) :
    feval G O P fuel env (.BoolForall ps body) = .Ok (.BoolV false) := by
  rw [feval, dif_neg (show ¬ fuel ≤ 0 by omega),
    dif_pos (show decide (∃ vs, decide (ftyped G O P fuel env ps vs body =
      .Ok (.BoolV false)) = true) = true by simpa using h)]

open Classical in
theorem feval_bool_forall_true (hf : 0 < fuel)
    (h : ∀ vs, ftyped G O P fuel env ps vs body = .Ok (.BoolV true)) :
    feval G O P fuel env (.BoolForall ps body) = .Ok (.BoolV true) := by
  rw [feval, dif_neg (show ¬ fuel ≤ 0 by omega),
    dif_neg (show ¬ decide (∃ vs, decide (ftyped G O P fuel env ps vs body =
      .Ok (.BoolV false)) = true) = true by simp [h]),
    dif_neg (show ¬ decide (∃ vs, decide (ftyped G O P fuel env ps vs body =
      .OutOfFuel) = true) = true by simp [h]),
    dif_pos (show decide (∀ vs, decide (ftyped G O P fuel env ps vs body =
      .Ok (.BoolV true)) = true) = true by simpa using h)]

theorem feval_bool_forall_inv {v : Value}
    (h : feval G O P fuel env (.BoolForall ps body) = .Ok v) :
    0 < fuel ∧ ((v = .BoolV false ∧ ∃ vs, ftyped G O P fuel env ps vs body =
      .Ok (.BoolV false)) ∨
      (v = .BoolV true ∧ ∀ vs, ftyped G O P fuel env ps vs body = .Ok (.BoolV true))) := by
  rw [feval] at h
  split at h
  · cases h
  refine ⟨by omega, ?_⟩
  split at h
  · next hA => cases h; exact .inl ⟨rfl, by simpa using hA⟩
  split at h
  · cases h
  split at h
  · next hC => cases h; exact .inr ⟨rfl, by simpa using hC⟩
  · cases h

/-- An instance of a Boolean quantifier with a value is at values typed as by the oracle. -/
theorem ftyped_ok (hO : O.Sound) {vs : List Value} {w : Value}
    (h : ftyped G O P fuel env ps vs body = .Ok w) :
    (O.params_have_types P env vs ps = true ∧ finstance G O P fuel env ps vs body = .Ok w) ∨
      (O.params_have_types P env vs ps = false ∧ w = .BoolV true) := by
  cases hq : O.params_typed_at P (fuel - 1) env vs ps with
  | Ok x =>
    rw [ftyped_of hq] at h
    have hs := Inox.Bridge.params_typed_at_sound hO hq
    cases x with
    | true => exact .inl ⟨hs, h⟩
    | false => cases h; exact .inr ⟨hs, rfl⟩
  | Stuck => rw [ftyped] at h; simp [hq] at h
  | OutOfFuel => rw [ftyped] at h; simp [hq] at h

/-- An instance of a Boolean quantifier with a value is at values whose typing is well-founded. -/
theorem ftyped_wf (hO : O.Sound) {vs : List Value} {w : Value}
    (h : ftyped G O P fuel env ps vs body = .Ok w) : O.WF (.params_have_types P env vs ps) := by
  cases hq : O.params_typed_at P (fuel - 1) env vs ps with
  | Ok x => exact (Inox.Bridge.params_typed_at_det hO hq).wf
  | Stuck => rw [ftyped] at h; simp [hq] at h
  | OutOfFuel => rw [ftyped] at h; simp [hq] at h

end BoolForall

end Inox.Semantics
