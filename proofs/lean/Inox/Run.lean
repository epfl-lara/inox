/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.FMono
public import Inox.Intended
public import Inox.ExprEqRefl
public import Inox.Joined.AnswerAsm
public import Inox.Unguarded
public import Inox.RunEq
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Running the semantics

The semantics is a definition that Lean compiles to no code. `run` is the same function, written so
that it does: `run_eq` proves that it gives the results of `fevalA`, for every expression. A checker
evaluates ground terms with it as the semantics does, with the oracle `Intended.stage`, whose answers
are those of every sound oracle up to its fuel (`runs`, `runs_ok`), and an assignment that says nothing of
the quantifiers and the assumed propositions, so that a result doesn't depend on them.
-/

namespace Inox.Run

open Inox.Semantics Inox.FMono
open Inox.Bridge (Le)

/-- The result of `f` at the value of `x`, if `x` is one. -/
@[inline] def bnd {α β : Type} (x : Result α) (f : α → Result β) : Result β :=
  match x with
  | .Ok v => f v
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The interpretation of `f` at the types `tps`. -/
def interpOf (is : List Interpretation) (f : Id) (tps : List Ty) : Result Interpretation :=
  match is with
  | [] => .Stuck
  | .Interpretation g us x y z w :: rest =>
    if f = g && tysBeq tps us then .Ok (.Interpretation g us x y z w) else interpOf rest f tps

def asInt : Value → Result Int | .IntV i => .Ok i | _ => .Stuck
def asBool : Value → Result Bool | .BoolV b => .Ok b | _ => .Stuck
def asRm : Value → Result RoundingMode | .RoundingModeV m => .Ok m | _ => .Stuck
def asString : Value → Result (List Int) | .StringV s => .Ok s | _ => .Stuck
def asSet : Value → Result Value | .SetV T xs => .Ok (.SetV T xs) | _ => .Stuck
def asBag : Value → Result Value | .BagV T xs => .Ok (.BagV T xs) | _ => .Stuck

mutual
def runCall (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) : Result Value :=
  if _h : fuel ≤ 0 then .OutOfFuel else
  match P with
  | .Program fs _ _ _ _ _ => bnd (lookup_fun fs f) fun
    | .FunDef _ tparams params _ _ body => bnd (bind_all params vs) fun bs =>
      run ui A O P (fuel - 1) (.Env (bind_types tparams tps tenv) bs) body
termination_by (fuel.toNat, 0, 0)

/-- The result of the expression `e`, as `fevalA` gives it. Without `ui`, a call of an uninterpreted function
runs out of fuel, so that the result doesn't depend on the interpretations of the program. -/
def run (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  match e with
  | .Assume p b => bnd (runBool ui A O P fuel env p) fun t => if t = true then run ui A O P fuel env b else .Stuck
  | .Variable x => lookup_var (env_vars env) x
  | .Let x a b => bnd (run ui A O P fuel env a) fun v => run ui A O P fuel (env_bind env x v) b
  | .Application f es => bnd (run ui A O P fuel env f) fun g => bnd (runList ui A O P fuel env es) fun vs =>
    runApply ui A O P fuel g vs
  | .Lambda ps b => .Ok (.ClosureV ps b (capture env (.Lambda ps b)))
  | .Forall ps b => .Ok (.PropV (.Forall ps b) (capture env (.Forall ps b)))
  | .PropAnd es => .Ok (.PropV (.PropAnd es) (capture env (.PropAnd es)))
  | .PropOr es => .Ok (.PropV (.PropOr es) (capture env (.PropOr es)))
  | .PropImplies a b => .Ok (.PropV (.PropImplies a b) (capture env (.PropImplies a b)))
  | .PropNot a => .Ok (.PropV (.PropNot a) (capture env (.PropNot a)))
  | .PropEquals a b => .Ok (.PropV (.PropEquals a b) (capture env (.PropEquals a b)))
  | .PropIf c a b => .Ok (.PropV (.PropIf c a b) (capture env (.PropIf c a b)))
  | .ExtEquals a b => .Ok (.PropV (.ExtEquals a b) (capture env (.ExtEquals a b)))
  | .ExtElementOfSet a b => .Ok (.PropV (.ExtElementOfSet a b) (capture env (.ExtElementOfSet a b)))
  | .ExtSubsetOf a b => .Ok (.PropV (.ExtSubsetOf a b) (capture env (.ExtSubsetOf a b)))
  | .PropAssume p b => match A.as env p with
    | some true => run ui A O P fuel env b
    | some false => .Stuck
    | none => .OutOfFuel
  | .UninterpretedCall f tps es => bnd (runList ui A O P fuel env es) fun vs =>
    if ui = false then .OutOfFuel else
    if _h : fuel ≤ 0 then .OutOfFuel else
    match P with
    | .Program _ _ _ is _ _ =>
      bnd (interpOf is f (erase_all (O.resolve_all (env_types env) tps))) fun
      | .Interpretation _ _ ps _ _ b => bnd (bind_all ps vs) fun bs =>
        run ui A O P (fuel - 1) (.Env [] bs) b
  | .Error => .Stuck
  | .FunctionInvocation f tps es => bnd (runList ui A O P fuel env es) fun vs =>
    runCall ui A O P fuel f tps (env_types env) vs
  | .IfExpr c a b => bnd (runBool ui A O P fuel env c) fun t =>
    if t = true then run ui A O P fuel env a else run ui A O P fuel env b
  | .CharLiteral c => .Ok (.CharV c)
  | .BVLiteral s w x => .Ok (.BVV s w x)
  | .IntegerLiteral i => .Ok (.IntV i)
  | .FractionLiteral n d => real n d
  | .FPLiteral e s x => .Ok (.FPV e s (fp_canonical e s x))
  | .BooleanLiteral b => .Ok (.BoolV b)
  | .StringLiteral cs => .Ok (.StringV cs)
  | .UnitLiteral => .Ok .UnitV
  | .RoundNearestTiesToEven => .Ok (.RoundingModeV .RNE)
  | .RoundNearestTiesToAway => .Ok (.RoundingModeV .RNA)
  | .RoundTowardPositive => .Ok (.RoundingModeV .RTP)
  | .RoundTowardNegative => .Ok (.RoundingModeV .RTN)
  | .RoundTowardZero => .Ok (.RoundingModeV .RTZ)
  | .ADT c tps es => bnd (runList ui A O P fuel env es) fun vs => runConstruct ui A O P fuel env c tps vs
  | .IsConstructor a c => bnd (run ui A O P fuel env a) fun
    | .ADTV d _ _ => .Ok (.BoolV (decide (c = d)))
    | _ => .Stuck
  | .ADTSelector a sel => bnd (run ui A O P fuel env a) fun
    | .ADTV c _ vs => match P with
      | .Program _ cs _ _ _ _ => bnd (lookup_ctor cs c) fun
        | .Constructor _ _ fields => select_field fields vs sel
    | _ => .Stuck
  | .Equals a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bnd (O.value_eq P fuel v w) fun r => .Ok (.BoolV r)
  | .And es => runAnd ui A O P fuel env es
  | .Or es => runOr ui A O P fuel env es
  | .Implies a b => bnd (runBool ui A O P fuel env a) fun t =>
    if t = true then bnd (runBool ui A O P fuel env b) fun u => .Ok (.BoolV u) else .Ok (.BoolV true)
  | .Not a => bnd (runBool ui A O P fuel env a) fun t => .Ok (.BoolV (!t))
  | .StringConcat a b => bnd (runString ui A O P fuel env a) fun s => bnd (runString ui A O P fuel env b) fun t =>
    .Ok (.StringV (append_chars s t))
  | .SubString a b c => bnd (runString ui A O P fuel env a) fun s => bnd (runInt ui A O P fuel env b) fun i =>
    bnd (runInt ui A O P fuel env c) fun j =>
      if i < 0 ∨ j ≤ i then .Ok (.StringV []) else .Ok (.StringV (take (j - i) (drop i s)))
  | .StringLength a => bnd (runString ui A O P fuel env a) fun s => .Ok (.IntV (length s))
  | .Plus a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    arith_plus v w
  | .Minus a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    arith_minus v w
  | .UMinus a => bnd (run ui A O P fuel env a) arith_neg
  | .Times a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    arith_times v w
  | .Division a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    arith_div v w
  | .Remainder a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    arith_rem v w
  | .Modulo a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    arith_mod v w
  | .LessThan a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bnd (arith_lt v w) fun r => .Ok (.BoolV r)
  | .GreaterThan a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bnd (arith_lt w v) fun r => .Ok (.BoolV r)
  | .LessEquals a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bnd (arith_le v w) fun r => .Ok (.BoolV r)
  | .GreaterEquals a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bnd (arith_le w v) fun r => .Ok (.BoolV r)
  | .BVNot a => bnd (run ui A O P fuel env a) fun
    | .BVV s w x => .Ok (.BVV s w (pow2 w - 1 - x))
    | _ => .Stuck
  | .BVAnd a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bv_binary .AndOp v w
  | .BVOr a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bv_binary .OrOp v w
  | .BVXor a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bv_binary .XorOp v w
  | .BVShiftLeft a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bv_binary .ShiftLeftOp v w
  | .BVAShiftRight a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bv_binary .AShiftRightOp v w
  | .BVLShiftRight a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    bv_binary .LShiftRightOp v w
  | .BVNarrowingCast a w => bnd (run ui A O P fuel env a) fun v => bv_cast v w
  | .BVWideningCast a w => bnd (run ui A O P fuel env a) fun v => bv_cast v w
  | .BVUnsignedToSigned a => bnd (run ui A O P fuel env a) fun
    | .BVV false w x => .Ok (.BVV true w x)
    | _ => .Stuck
  | .BVSignedToUnsigned a => bnd (run ui A O P fuel env a) fun
    | .BVV true w x => .Ok (.BVV false w x)
    | _ => .Stuck
  | .BVToInt a => bnd (run ui A O P fuel env a) fun
    | .BVV s w x => .Ok (.IntV (bv_int s w x))
    | _ => .Stuck
  | .IntToBV w s a => bnd (runInt ui A O P fuel env a) fun i => .Ok (bv s w i)
  | .FPEquals a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_rel .FPEqRel v w
  | .FPAdd m a b => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_binary .FPAddOp r v w
  | .FPSub m a b => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_binary .FPSubOp r v w
  | .FPUMinus a => bnd (run ui A O P fuel env a) fun
    | .FPV e s x => .Ok (.FPV e s (fp_neg e s x))
    | _ => .Stuck
  | .FPFMA m a b c => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun u =>
    bnd (run ui A O P fuel env b) fun v => bnd (run ui A O P fuel env c) fun w =>
      match u with
      | .FPV e s x => match v with
        | .FPV e2 s2 y => match w with
          | .FPV e3 s3 z => if (e = e2 ∧ s = s2) ∧ (e = e3 ∧ s = s3) then .Ok (.FPV e s (fp_fma r e s x y z))
            else .Stuck
          | _ => .Stuck
        | _ => .Stuck
      | _ => .Stuck
  | .FPMul m a b => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_binary .FPMulOp r v w
  | .FPDiv m a b => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_binary .FPDivOp r v w
  | .FPAbs a => bnd (run ui A O P fuel env a) fun
    | .FPV e s x => .Ok (.FPV e s (fp_abs e s x))
    | _ => .Stuck
  | .FPMax a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_binary .FPMaxOp .RNE v w
  | .FPMin a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_binary .FPMinOp .RNE v w
  | .FPRound m a => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun
    | .FPV e s x => .Ok (.FPV e s (fp_round_integral r e s x))
    | _ => .Stuck
  | .Sqrt m a => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun
    | .FPV e s x => .Ok (.FPV e s (fp_sqrt r e s x))
    | _ => .Stuck
  | .FPCast e s m a => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun v =>
    bnd (fp_cast r e s v) fun x => .Ok (.FPV e s x)
  | .FPFromBinary e s a => bnd (run ui A O P fuel env a) fun
    | .BVV _ w x => if w = e + s then .Ok (.FPV e s (fp_canonical e s x)) else .Stuck
    | _ => .Stuck
  | .FPToBV w sg m a => bnd (runRm ui A O P fuel env m) fun r => bnd (run ui A O P fuel env a) fun
    | .FPV e s x => .Ok (bv sg w (fp_to_int r e s x (if sg = true then 0 - pow2 (w - 1) else 0)
        (if sg = true then pow2 (w - 1) - 1 else pow2 w - 1)))
    | _ => .Stuck
  | .FPToReal a => bnd (run ui A O P fuel env a) fun
    | .FPV e s x => if fp_nan e s x = true ∨ fp_inf e s x = true then .Stuck
      else match fp_rat e s x with
        | .Rat n d => real n d
    | _ => .Stuck
  | .FPLessThan a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_rel .FPLtRel v w
  | .FPGreaterThan a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_rel .FPLtRel w v
  | .FPLessEquals a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_rel .FPLeRel v w
  | .FPGreaterEquals a b => bnd (run ui A O P fuel env a) fun v => bnd (run ui A O P fuel env b) fun w =>
    fp_rel .FPLeRel w v
  | .FPIsZero a => bnd (run ui A O P fuel env a) (fp_class .ZeroClass)
  | .FPIsInfinite a => bnd (run ui A O P fuel env a) (fp_class .InfiniteClass)
  | .FPIsNaN a => bnd (run ui A O P fuel env a) (fp_class .NaNClass)
  | .FPIsNegative a => bnd (run ui A O P fuel env a) (fp_class .NegativeClass)
  | .FPIsPositive a => bnd (run ui A O P fuel env a) (fp_class .PositiveClass)
  | .FPIsNormal a => bnd (run ui A O P fuel env a) (fp_class .NormalClass)
  | .FPIsSubnormal a => bnd (run ui A O P fuel env a) (fp_class .SubnormalClass)
  | .Tuple es => bnd (runList ui A O P fuel env es) fun vs => .Ok (.TupleV vs)
  | .TupleSelect a i => bnd (run ui A O P fuel env a) fun
    | .TupleV vs => nth vs i
    | _ => .Stuck
  | .FiniteSet es T => bnd (runList ui A O P fuel env es) fun vs => bnd (set_insert_all O P fuel [] vs) fun xs =>
    .Ok (.SetV (O.resolve (env_types env) T) xs)
  | .SetAdd s a => bnd (runSet ui A O P fuel env s) fun u => bnd (run ui A O P fuel env a) fun v =>
    bnd (set_insert O P fuel (set_elems u) v) fun ys => .Ok (set_with u ys)
  | .ElementOfSet a s => bnd (run ui A O P fuel env a) fun v => bnd (runSet ui A O P fuel env s) fun u =>
    bnd (O.set_contains P fuel (set_elems u) v) fun r => .Ok (.BoolV r)
  | .SubsetOf a b => bnd (runSet ui A O P fuel env a) fun u => bnd (runSet ui A O P fuel env b) fun v =>
    bnd (O.subset P fuel (set_elems u) (set_elems v)) fun r => .Ok (.BoolV r)
  | .SetIntersection a b => bnd (runSet ui A O P fuel env a) fun u => bnd (runSet ui A O P fuel env b) fun v =>
    bnd (set_filter O P fuel (set_elems u) (set_elems v) true) fun zs => .Ok (set_with u zs)
  | .SetUnion a b => bnd (runSet ui A O P fuel env a) fun u => bnd (runSet ui A O P fuel env b) fun v =>
    bnd (set_insert_all O P fuel (set_elems u) (set_elems v)) fun zs => .Ok (set_with u zs)
  | .SetDifference a b => bnd (runSet ui A O P fuel env a) fun u => bnd (runSet ui A O P fuel env b) fun v =>
    bnd (set_filter O P fuel (set_elems u) (set_elems v) false) fun zs => .Ok (set_with u zs)
  | .FiniteBag es T => bnd (runBagEntries ui A O P fuel env [] es) fun xs =>
    .Ok (.BagV (O.resolve (env_types env) T) xs)
  | .BagAdd b a => bnd (runBag ui A O P fuel env b) fun u => bnd (run ui A O P fuel env a) fun v =>
    bnd (O.bag_get P fuel (bag_entries u) v) fun n => bnd (bag_set O P fuel (bag_entries u) v (n + 1)) fun ys =>
      .Ok (bag_with u ys)
  | .MultiplicityInBag a b => bnd (run ui A O P fuel env a) fun v => bnd (runBag ui A O P fuel env b) fun u =>
    bnd (O.bag_get P fuel (bag_entries u) v) fun n => .Ok (.IntV n)
  | .BagIntersection a b => bnd (runBag ui A O P fuel env a) fun u => bnd (runBag ui A O P fuel env b) fun v =>
    bnd (bag_merge O P fuel .IntersectionOp [] (bag_entries u) (bag_entries v)) fun zs => .Ok (bag_with u zs)
  | .BagUnion a b => bnd (runBag ui A O P fuel env a) fun u => bnd (runBag ui A O P fuel env b) fun v =>
    bnd (bag_add_all O P fuel (bag_entries u) (bag_entries v)) fun zs => .Ok (bag_with u zs)
  | .BagDifference a b => bnd (runBag ui A O P fuel env a) fun u => bnd (runBag ui A O P fuel env b) fun v =>
    bnd (bag_merge O P fuel .DifferenceOp [] (bag_entries u) (bag_entries v)) fun zs => .Ok (bag_with u zs)
  | .FiniteMap es d K V => bnd (runMapEntries ui A O P fuel env [] es) fun xs => bnd (run ui A O P fuel env d) fun v =>
    .Ok (.MapV (O.resolve (env_types env) K) (O.resolve (env_types env) V) xs v)
  | .MapApply m k => bnd (run ui A O P fuel env m) fun u => bnd (run ui A O P fuel env k) fun v =>
    match u with
    | .MapV _ _ xs d => O.map_get P fuel xs v d
    | _ => .Stuck
  | .MapUpdated m k a => bnd (run ui A O P fuel env m) fun u => bnd (run ui A O P fuel env k) fun v =>
    bnd (run ui A O P fuel env a) fun w =>
      match u with
      | .MapV K V xs d => bnd (map_put O P fuel xs v w) fun ys => .Ok (.MapV K V ys d)
      | _ => .Stuck
  | .MapMerge s a b => bnd (runSet ui A O P fuel env s) fun ks => bnd (run ui A O P fuel env a) fun u =>
    bnd (run ui A O P fuel env b) fun v =>
      match u with
      | .MapV _ _ xs d1 => match v with
        | .MapV K V ys d2 => bnd (map_without O P fuel ys (set_elems ks)) fun rest =>
          bnd (map_take O P fuel rest (set_elems ks) xs d1) fun zs => .Ok (.MapV K V zs d2)
        | _ => .Stuck
      | _ => .Stuck
termination_by (fuel.toNat, sizeOf e, 0)

def runList (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result (List Value) :=
  match es with
  | [] => .Ok []
  | e :: es => bnd (run ui A O P fuel env e) fun v => bnd (runList ui A O P fuel env es) fun vs => .Ok (v :: vs)
termination_by (fuel.toNat, sizeOf es, 0)

def runInt (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  bnd (run ui A O P fuel env e) asInt
termination_by (fuel.toNat, sizeOf e, 1)

def runBool (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Bool :=
  bnd (run ui A O P fuel env e) asBool
termination_by (fuel.toNat, sizeOf e, 1)

def runRm (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result RoundingMode :=
  bnd (run ui A O P fuel env e) asRm
termination_by (fuel.toNat, sizeOf e, 1)

def runString (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result (List Int) :=
  bnd (run ui A O P fuel env e) asString
termination_by (fuel.toNat, sizeOf e, 1)

def runSet (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  bnd (run ui A O P fuel env e) asSet
termination_by (fuel.toNat, sizeOf e, 1)

def runBag (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  bnd (run ui A O P fuel env e) asBag
termination_by (fuel.toNat, sizeOf e, 1)

def runConstruct (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (c : Id) (tps : List Ty)
    (vs : List Value) : Result Value :=
  let v := Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs
  match P with
  | .Program _ cs ss _ _ _ => bnd (lookup_ctor cs c) fun
    | .Constructor _ s _ => bnd (lookup_sort ss s) fun
      | .Sort _ _ none _ => .Ok v
      | .Sort _ _ (some inv) _ => bnd (runCall ui A O P fuel inv tps (env_types env) [v]) fun
        | .BoolV true => .Ok v
        | .PropV _ _ => .Ok v
        | _ => .Stuck
termination_by (fuel.toNat, 0, 1)

def runAnd (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  match es with
  | [] => .Ok (.BoolV true)
  | e :: es => bnd (runBool ui A O P fuel env e) fun b =>
    if b = true then runAnd ui A O P fuel env es else .Ok (.BoolV false)
termination_by (fuel.toNat, sizeOf es, 0)

def runOr (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  match es with
  | [] => .Ok (.BoolV false)
  | e :: es => bnd (runBool ui A O P fuel env e) fun b =>
    if b = true then .Ok (.BoolV true) else runOr ui A O P fuel env es
termination_by (fuel.toNat, sizeOf es, 0)

def runApply (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (f : Value) (vs : List Value) : Result Value :=
  match f with
  | .ClosureV ps b (.Env tys vars) => if _h : fuel ≤ 0 then .OutOfFuel else
    bnd (bind_all (param_ids ps) vs) fun bs => run ui A O P (fuel - 1) (.Env tys (append_env bs vars)) b
  | _ => .Stuck
termination_by (fuel.toNat, 0, 0)

def runBagEntries (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (acc : List BagEntry)
    (es : List ExprPair) : Result (List BagEntry) :=
  match es with
  | [] => .Ok acc
  | .ExprPair k c :: es => bnd (run ui A O P fuel env k) fun v => bnd (runInt ui A O P fuel env c) fun n =>
    bnd (bag_set O P fuel acc v n) fun acc => runBagEntries ui A O P fuel env acc es
termination_by (fuel.toNat, sizeOf es, 0)

def runMapEntries (ui : Bool) (A : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (acc : List MapEntry)
    (es : List ExprPair) : Result (List MapEntry) :=
  match es with
  | [] => .Ok acc
  | .ExprPair k a :: es => bnd (run ui A O P fuel env k) fun v => bnd (run ui A O P fuel env a) fun w =>
    bnd (map_put O P fuel acc v w) fun acc => runMapEntries ui A O P fuel env acc es
termination_by (fuel.toNat, sizeOf es, 0)
end

theorem interpOf_eq (is : List Interpretation) (f : Id) (tps : List Ty) :
    interpOf is f tps = lookup_interpretation is f tps := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨g, us, x, y, z, w⟩ := i
    simp only [interpOf, lookup_interpretation, ih]
    by_cases h : f = g ∧ tps = us
    · obtain ⟨rfl, rfl⟩ := h
      simp [tysBeq_refl]
    · rw [ite_eq_right, dite_eq_right h]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun ⟨h1, h2⟩ => h ⟨h1, tysBeq_eq _ _ h2⟩

theorem bnd_cases {α β : Type} {x : Result α} {f : α → Result β} {r : Result β} (h1 : ∀ v, x = .Ok v → f v = r)
    (h2 : x = .Stuck → .Stuck = r) (h3 : x = .OutOfFuel → .OutOfFuel = r) : bnd x f = r := by
  cases x with
  | Ok v => exact h1 v rfl
  | Stuck => exact h2 rfl
  | OutOfFuel => exact h3 rfl

/-- Closes the equality of a result by `bnd` and one by matches, by the results of its parts. -/
local macro "byParts" : tactic =>
  `(tactic| repeat' first
    | rfl
    | (refine bnd_cases (fun v h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h])
    | (split <;> (try simp only []) <;> (try simp_all only []) <;> done)
    | split)

section
variable {A : Asm} {O O' : Oracle} {P : Program} {n : Int}

theorem runCall_eq (hpred : 0 < n → ∀ env e, run true A O P (n - 1) env e = fevalA A noGraph O' P (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    runCall true A O P n f tps tenv vs = fcallA A noGraph O' P n f tps tenv vs := by
  cases P
  rw [runCall, fcallA]
  split
  · rfl
  · next hn =>
    simp only [noGraph] at hpred ⊢
    simp only [hpred (by omega)]
    byParts

theorem runApply_eq (hpred : 0 < n → ∀ env e, run true A O P (n - 1) env e = fevalA A noGraph O' P (n - 1) env e)
    (f : Value) (vs : List Value) : runApply true A O P n f vs = fapplyA A noGraph O' P n f vs := by
  rw [fapplyA.eq_def]
  simp only [noGraph]
  split
  all_goals simp only [runApply]
  split
  · rfl
  · next hn =>
    simp only [noGraph] at hpred
    simp only [hpred (by omega)]
    byParts

theorem agree_refl (O : Oracle) (n : Int) : O.AgreeTo O n :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
/-- One step of the induction on the fuel. -/
theorem run_step (h : O.AgreeTo O' n) (hpred : 0 < n → ∀ env e, run true A O P (n - 1) env e = fevalA A noGraph O' P (n - 1) env e) :
    ∀ e env, run true A O P n env e = fevalA A noGraph O' P n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, run true A O P n env e = fevalA A noGraph O' P n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, runBool true A O P n env e = feval_boolA A noGraph O' P n env e :=
      fun e he env => by 
        rw [runBool, feval_boolA, ih e he]
        cases fevalA A noGraph O' P n env e with
        | Ok v => cases v <;> rfl
        | _ => rfl
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, runInt true A O P n env e = feval_intA A noGraph O' P n env e :=
      fun e he env => by 
        rw [runInt, feval_intA, ih e he]
        cases fevalA A noGraph O' P n env e with
        | Ok v => cases v <;> rfl
        | _ => rfl
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, runRm true A O P n env e = feval_rmA A noGraph O' P n env e :=
      fun e he env => by 
        rw [runRm, feval_rmA, ih e he]
        cases fevalA A noGraph O' P n env e with
        | Ok v => cases v <;> rfl
        | _ => rfl
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env, runString true A O P n env e = feval_stringA A noGraph O' P n env e :=
      fun e he env => by 
        rw [runString, feval_stringA, ih e he]
        cases fevalA A noGraph O' P n env e with
        | Ok v => cases v <;> rfl
        | _ => rfl
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, runSet true A O P n env e = feval_setA A noGraph O' P n env e :=
      fun e he env => by
        rw [runSet, feval_setA, ih e he]
        cases fevalA A noGraph O' P n env e with
        | Ok v => cases v <;> rfl
        | _ => rfl
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, runBag true A O P n env e = feval_bagA A noGraph O' P n env e :=
      fun e he env => by
        rw [runBag, feval_bagA, ih e he]
        cases fevalA A noGraph O' P n env e with
        | Ok v => cases v <;> rfl
        | _ => rfl
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        runList true A O P n env es = feval_listA A noGraph O' P n env es := fun es => by
      induction es with
      | nil => intro _ env; rw [runList, feval_listA]
      | cons e es IH =>
        intro hs env
        simp only [List.cons.sizeOf_spec] at hs
        rw [runList, feval_listA, ih e (by omega), IH (by omega)]
        byParts
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        runAnd true A O P n env es = feval_andA A noGraph O' P n env es := fun es => by
      induction es with
      | nil => intro _ env; rw [runAnd, feval_andA]
      | cons e es IH =>
        intro hs env
        simp only [List.cons.sizeOf_spec] at hs
        rw [runAnd, feval_andA, hb e (by omega), IH (by omega)]
        byParts
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        runOr true A O P n env es = feval_orA A noGraph O' P n env es := fun es => by
      induction es with
      | nil => intro _ env; rw [runOr, feval_orA]
      | cons e es IH =>
        intro hs env
        simp only [List.cons.sizeOf_spec] at hs
        rw [runOr, feval_orA, hb e (by omega), IH (by omega)]
        byParts
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        runBagEntries true A O P n env acc es = feval_bag_entriesA A noGraph O' P n env acc es := fun es => by
      induction es with
      | nil => intro _ env acc; rw [runBagEntries, feval_bag_entriesA]
      | cons e es IH =>
        intro hs env acc
        obtain ⟨k, c⟩ := e
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        rw [runBagEntries, feval_bag_entriesA, ih k (by omega), hi c (by omega)]
        simp only [IH (show sizeOf es < s by omega), h.bag_set_eq P]
        byParts
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        runMapEntries true A O P n env acc es = feval_map_entriesA A noGraph O' P n env acc es := fun es => by
      induction es with
      | nil => intro _ env acc; rw [runMapEntries, feval_map_entriesA]
      | cons e es IH =>
        intro hs env acc
        obtain ⟨k, c⟩ := e
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        rw [runMapEntries, feval_map_entriesA, ih k (by omega), ih c (by omega)]
        simp only [IH (show sizeOf es < s by omega), h.map_put_eq P]
        byParts
    have hC : ∀ env c tps vs, runConstruct true A O P n env c tps vs = fconstructA A noGraph O' P n env c tps vs := by
      intro env c tps vs
      rw [runConstruct, fconstructA]
      simp only [runCall_eq hpred, h.resolve_all]
      byParts
    cases e <;> simp at hs <;> rw [run, fevalA] <;>
      simp (disch := omega) only [ih, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
        runCall_eq hpred, runApply_eq hpred, hC, interpOf_eq, dite_eq_ite, reduceCtorEq, ite_false,
        h.resolve, h.resolve_all, h.ve, h.sc, h.sb, h.bg, h.mg, h.set_insert_eq,
        h.set_insert_all_eq, h.set_filter_eq, h.bag_set_eq, h.bag_merge_eq,
        h.bag_add_all_eq, h.map_put_eq, h.map_without_eq, h.map_take_eq]
    case MapUpdated =>
      refine bnd_cases (fun u h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      refine bnd_cases (fun v h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      refine bnd_cases (fun w h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      cases u <;> first | rfl | byParts
    case MapMerge =>
      refine bnd_cases (fun u h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      refine bnd_cases (fun v h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      refine bnd_cases (fun w h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      cases v <;> first | rfl | (cases w <;> first | rfl | byParts)
    case ADTSelector =>
      cases P
      refine bnd_cases (fun v h => ?_) (fun h => ?_) (fun h => ?_) <;> simp only [h]
      cases v <;> simp only []
      byParts
    all_goals byParts
    exact hpred (by omega) _ _

end

theorem run_eq_k {A : Asm} {O O' : Oracle} {P : Program} : ∀ (k : Nat) (n : Int), n.toNat ≤ k → O.AgreeTo O' n →
    ∀ env e, run true A O P n env e = fevalA A noGraph O' P n env e
  | 0, _, hk, h => fun env e => run_step h (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk, h => fun env e =>
    run_step h (fun _ => run_eq_k k (n - 1) (by omega) (h.mono (by omega))) e env

/-- `run` is the evaluation of the semantics, with any oracle that agrees with the one it runs with. -/
theorem run_eq (A : Asm) {O O' : Oracle} (P : Program) {n : Int} (h : O.AgreeTo O' n) (env : Env) (e : Expr) :
    run true A O P n env e = fevalA A noGraph O' P n env e := run_eq_k _ n (Nat.le_refl _) h env e

/-- `runApply` is the application of the semantics. -/
theorem runApply_ok (A : Asm) {O O' : Oracle} (P : Program) {n : Int} (h : O.AgreeTo O' n) (f : Value)
    (vs : List Value) : runApply true A O P n f vs = fapplyA A noGraph O' P n f vs :=
  runApply_eq (fun _ => run_eq A P (h.mono (by omega))) f vs

/-! ## The oracle that runs -/

open Intended

/-- The assignment by which the assumed propositions hold. -/
def yesAsm : Asm := ⟨fun _ _ _ => none, fun _ _ => some true⟩

/-- `run` with every assumption is the evaluation of the semantics without them. -/
theorem run_false (O : Oracle) (P : Program) (n : Int) (env : Env) (e : Expr) :
    run true yesAsm O P n env e = eval O P false n env e := by
  have hw : O.unguarded = O.withAnswers O.unguarded.answer := by cases O; rfl
  have ha : yesAsm = Inox.Joined.answerAsm O.unguarded.answer P := by
    unfold yesAsm Inox.Joined.answerAsm
    congr 1
  rw [run_eq yesAsm P (agree_refl O n), eval_false_unguarded, hw,
    Inox.Joined.eval_withAnswers_eq, ha]

theorem runCall_false (O : Oracle) (P : Program) (n : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding)
    (vs : List Value) : runCall true yesAsm O P n f tps tenv vs = call O P false n f tps tenv vs := by
  cases P
  rw [runCall, call]
  simp only [run_false]
  split
  · rfl
  · byParts

/-- `Intended.mkOracle`, that runs. -/
def runOracle (C : Program → Int → Id → List Ty → List Value → Result Value) : Oracle where
  value_eq P fuel := rveq P (C P fuel)
  values_eq P fuel := valuesEq (rveq P (C P fuel))
  set_contains P fuel := contains (rveq P (C P fuel))
  subset P fuel := subsetOf (rveq P (C P fuel))
  bag_get P fuel := bagGet (rveq P (C P fuel))
  sub_bag P fuel := subBag (rveq P (C P fuel))
  map_get P fuel := mapGet (rveq P (C P fuel))
  same_entries P fuel := sameEntries (rveq P (C P fuel))
  resolve := resolveT
  resolve_params := resolveP
  resolve_all := resolveA
  admits := fun _ _ _ => true
  lambdas := fun _ => []
  has_type := fun _ _ _ _ => false
  holds := fun _ _ _ => false
  assumption_holds := fun _ _ _ => false
  assumption_fails := fun _ _ _ => false
  invariant_holds := fun _ _ _ _ _ => false
  function_has_type := fun _ _ _ _ _ => false
  pi_has_type := fun _ _ _ _ _ => false
  function_terminates := fun _ _ _ _ => false
  pi_terminates := fun _ _ _ _ => false
  congruent := fun _ _ => false
  sigma_has_type := fun _ _ _ _ _ => false
  have_types := fun _ _ _ _ => false
  params_have_types := fun _ _ _ _ => false
  all_have_type := fun _ _ _ _ => false
  bag_has_type := fun _ _ _ _ => false
  map_has_type := fun _ _ _ _ _ => false
  prop_holds := fun _ _ _ => false
  prop_fails := fun _ _ _ => false
  fails := fun _ _ _ => false
  ext_equal := fun _ _ _ => false

theorem runOracle_eq (C : Program → Int → Id → List Ty → List Value → Result Value) :
    runOracle C = mkOracle C := by simp only [runOracle, mkOracle, rveq_is]

/-- `Intended.stage`, that runs. -/
def runStage : Nat → Oracle
  | 0 => runOracle fun _ _ _ _ _ => .OutOfFuel
  | k + 1 => runOracle fun P fuel f tps vs => runCall true yesAsm (runStage k) P fuel f tps [] vs

theorem runStage_eq : ∀ k, runStage k = stage k
  | 0 => runOracle_eq _
  | k + 1 => by simp only [runStage, stage, runStage_eq k, runCall_false, runOracle_eq]

/-- The oracle of the fuel `k` answers as every sound oracle does at the fuels up to `k`. -/
theorem stage_agree {O : Oracle} (hO : O.Sound) (k : Nat) : (stage (k + 1)).AgreeTo O k := by
  have hR := hO.toSoundRest
  have e : ∀ P m, m ≤ (k : Int) → O.value_eq P m = (stage (k + 1)).value_eq P m := fun P m hm => by
    rw [soundRest_value_eq hR _ m rfl P]
    funext a b
    refine ((mk_agree (n := (k : Int)) fun P m hm => ?_).value_eq P m hm a b)
    funext f tps vs
    simp only [baseCall]
    rw [stage_call m.toNat m rfl k (by omega)]
  refine ⟨fun tenv t => by rw [soundRest_resolve_eq hR]; rfl,
    fun tenv ts => by rw [soundRest_resolve_all_eq hR]; rfl,
    fun P m hm a b => by rw [e P m hm], fun P m hm xs v => ?_, fun P m hm xs ys => ?_,
    fun P m hm xs v => ?_, fun P m hm xs k d => ?_⟩
  · rw [(soundRest_lists hR P m).2.1, e P m hm]; rfl
  · rw [(soundRest_lists hR P m).2.2.1, e P m hm]; rfl
  · rw [(soundRest_lists hR P m).2.2.2.1, e P m hm]; rfl
  · rw [(soundRest_lists hR P m).2.2.2.2.2.1, e P m hm]; rfl

/-- The assignment that says nothing. -/
def noAsm : Asm := ⟨fun _ _ _ => none, fun _ _ => none⟩

/-- The value of `e` where its variables have the values `vs`, with the fuel `k`, if the semantics gives it
one that no quantifier and no assumed proposition decides. -/
def runs (P : Program) (k : Nat) (vs : List Binding) (e : Expr) : Result Value :=
  run true noAsm (runStage (k + 1)) P k (.Env [] vs) e

/-- The application of `f` to `vs` with the fuel `k`. -/
def runsApply (P : Program) (k : Nat) (f : Value) (vs : List Value) : Result Value :=
  runApply true noAsm (runStage (k + 1)) P k f vs

theorem noAsm_le (A : Asm) : noAsm.Le A :=
  ⟨fun _ _ _ _ h => by simp [noAsm] at h, fun _ _ _ h => by simp [noAsm] at h⟩

/-- What `runs` finds is what the semantics gives with at least as much fuel, whatever its oracle and the
truth of its quantifiers. -/
theorem runs_le {O : Oracle} (hO : O.Sound) (A : Asm) {P : Program} {k : Nat} {n : Int} (hn : k ≤ n)
    (vs : List Binding) (e : Expr) : Le (runs P k vs e) (fevalA A noGraph O P n (.Env [] vs) e) := by
  rw [runs, runStage_eq, run_eq noAsm P (stage_agree hO k)]
  exact feval_mono_allA hO (noAsm_le A) hn e _

/-- As `runs_le`, of applications. -/
theorem runsApply_le {O : Oracle} (hO : O.Sound) (A : Asm) {P : Program} {k : Nat} {n : Int} (hn : k ≤ n)
    (f : Value) (vs : List Value) : Le (runsApply P k f vs) (fapplyA A noGraph O P n f vs) := by
  rw [runsApply, runStage_eq, runApply_ok noAsm P (stage_agree hO k)]
  exact fapply_mono_allA hO (noAsm_le A) hn f vs

/-- `runs` finds the equality of values too. -/
theorem runs_value_eq {O : Oracle} (hO : O.Sound) {P : Program} {k : Nat} (a b : Value) :
    (runStage (k + 1)).value_eq P k a b = O.value_eq P k a b := by
  rw [runStage_eq]; exact (stage_agree hO k).value_eq P k (Int.le_refl _) a b

end Inox.Run
