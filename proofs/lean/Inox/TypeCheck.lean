/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
public import Inox.Joined.FreeVarsComplete
import all Inox.Semantics

@[expose] public section


/-!
# The type checker of the semantics, computed

`type_of` compares types with the equality of the semantics, which Lean doesn't compile: the types
have no derived `DecidableEq`. The definitions here are those of the semantics with `tyBeq` for the
equality of types and the free variables of `fvE` for the quantifiers over identifiers, and are equal
to them (`typeOfC_eq`, `instancesOkC_eq`). The equalities are `csimp` lemmas: the compiler reads the
definitions here where a check uses those of the semantics.
-/

namespace Inox.TypeCheck

open Inox.Semantics

/-- The equality of types, computed. -/
scoped instance decTy : DecidableEq Ty := fun a b => decidable_of_iff (tyBeq a b = true) ⟨tyBeq_eq a b, fun h => h ▸ tyBeq_refl a⟩

/-- The variables that `e` reads have types in `ctx`. -/
def ctxVarsC (ctx : List Param) (e : Expr) : Bool :=
  (Joined.fvE e).all fun z => is_some_type (ctx_type ctx z)

/-- The variables that `e` reads have types with an equality in `ctx`. -/
def eqVarsC (cs : List Constructor) (ss : List ADTSort) (ctx : List Param) (e : Expr) : Bool :=
  (Joined.fvE e).all fun z => match ctx_type ctx z with
    | some t => eq_type ss (eq_sorts cs ss false) false t
    | none => false

def allSameTypeC (t : Ty) (ts : List Ty) : Bool :=
  (match ts with
  | List.nil =>
    true
  | (List.cons u rest) =>
    ((decide (u = t)) && (allSameTypeC t rest)))

def selectorTypeC (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (sel : Id) : Option Ty :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
    (if _h : (same_arity tparams tps) = true then
      (match (selector_types cs s (zip_params tparams tps) sel) with
      | (List.cons t rest) =>
        (if _h : (allSameTypeC t rest) = true then
          (Option.some t)
        else
          Option.none)
      | List.nil =>
        Option.none)
    else
      Option.none)
  | _ =>
    Option.none)

def isTypeC (u : Ty) (a : Option Ty) : Bool :=
  (match a with
  | (Option.some t) =>
    (decide (t = u))
  | Option.none =>
    false)

def scalar2C (a : Option Ty) (b : Option Ty) : Option Ty :=
  (match a with
  | (Option.some t) =>
    (match b with
    | (Option.some u) =>
      (if _h : ((scalar_type t) = true) ∧ (u = t) then
        (Option.some t)
      else
        Option.none)
    | Option.none =>
      Option.none)
  | Option.none =>
    Option.none)

def allBooleanC (ts : List Ty) : Bool :=
  (match ts with
  | List.nil =>
    true
  | (List.cons t rest) =>
    ((decide (t = Ty.BooleanType)) && (allBooleanC rest)))

def setOpTypeC (a : Option Ty) (b : Option Ty) : Option Ty :=
  (match a with
  | (Option.some (Ty.SetType t)) =>
    (match b with
    | (Option.some (Ty.SetType u)) =>
      (if _h : u = t then
        (Option.some (Ty.SetType t))
      else
        Option.none)
    | _ =>
      Option.none)
  | _ =>
    Option.none)

def bagOpTypeC (P : Program) (a : Option Ty) (b : Option Ty) : Option Ty :=
  (match a with
  | (Option.some (Ty.BagType t)) =>
    (match b with
    | (Option.some (Ty.BagType u)) =>
      (if _h : (u = t) ∧ ((bag_elem_type P t) = true) then
        (Option.some (Ty.BagType t))
      else
        Option.none)
    | _ =>
      Option.none)
  | _ =>
    Option.none)

def findInstanceC (gt : List Inst) (g : Id) (tps : List Ty) : Option Inst :=
  (match gt with
  | List.nil =>
    Option.none
  | (List.cons i rest) =>
    (match i with
    | (Inst.Instance h us _ _) =>
      (if _h : (h = g) ∧ ((erase_all us) = tps) then
        (Option.some i)
      else
        (findInstanceC rest g tps))
    | (Inst.Interp _ _ _ _) =>
      (findInstanceC rest g tps)))

def lookupInterpC (is : List Interpretation) (f : Id) (tps : List Ty) : Result Interpretation :=
  (match is with
  | List.nil =>
    Result.Stuck
  | (List.cons i rest) =>
    (match i with
    | (Interpretation.Interpretation g us _ _ _ _) =>
      (if _h : (f = g) ∧ (tps = us) then
        (Result.Ok i)
      else
        (lookupInterpC rest f tps))))

def findInterpC (gt : List Inst) (f : Id) (tps : List Ty) : Option Inst :=
  (match gt with
  | List.nil =>
    Option.none
  | (List.cons i rest) =>
    (match i with
    | (Inst.Instance _ _ _ _) =>
      (findInterpC rest f tps)
    | (Inst.Interp h us _ _) =>
      (if _h : (h = f) ∧ ((erase_all us) = tps) then
        (Option.some i)
      else
        (findInterpC rest f tps))))

def invariantOkC (ss : List ADTSort) (gt : List Inst) (s : Id) (tps : List Ty) : Bool :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ _ inv _)) =>
    (match inv with
    | Option.none =>
      true
    | (Option.some f) =>
      (match (findInstanceC gt f tps) with
      | (Option.some (Inst.Instance _ _ ts r)) =>
        ((decide ((erase r) = Ty.BooleanType)) && (decide ((erase_all ts) = (List.cons (Ty.ADTType s tps) List.nil))))
      | _ =>
        false))
  | _ =>
    false)

def equalityOkC (ss : List ADTSort) (gt : List Inst) (s : Id) (tps : List Ty) (fs : List Ty) : Bool :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ _ _ eq)) =>
    (match eq with
    | Option.none =>
      true
    | (Option.some f) =>
      (match (findInstanceC gt f tps) with
      | (Option.some (Inst.Instance _ _ ts r)) =>
        ((decide ((erase r) = Ty.BooleanType)) && (decide ((erase_all ts) = (append_types (erase_all fs) (erase_all fs)))))
      | _ =>
        false))
  | _ =>
    false)

mutual
def typeOfC (P : Program) (gt : List Inst) (sub : List Param) (ctx : List Param) (e : Expr) : Option Ty :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match e with
    | (Expr.IntegerLiteral _) =>
      (Option.some Ty.IntegerType)
    | (Expr.BooleanLiteral _) =>
      (Option.some Ty.BooleanType)
    | Expr.UnitLiteral =>
      (Option.some Ty.UnitType)
    | (Expr.Variable x) =>
      (erase_type (ctx_type ctx x))
    | (Expr.Let y v b) =>
      (match (typeOfC P gt sub ctx v) with
      | (Option.some t) =>
        (typeOfC P gt sub (List.cons (Param.Param y t) ctx) b)
      | Option.none =>
        Option.none)
    | (Expr.IfExpr c t f) =>
      (if _h : (isTypeC Ty.BooleanType (typeOfC P gt sub ctx c)) = true then
        (if _h : (is_error t) = true then
          (typeOfC P gt sub ctx f)
        else
          (if _h : (is_error f) = true then
            (typeOfC P gt sub ctx t)
          else
            (match (typeOfC P gt sub ctx t) with
            | (Option.some a) =>
              (match (typeOfC P gt sub ctx f) with
              | (Option.some b) =>
                (if _h : a = b then
                  (Option.some a)
                else
                  Option.none)
              | Option.none =>
                Option.none)
            | Option.none =>
              Option.none)))
      else
        Option.none)
    | (Expr.Assume p b) =>
      (if _h : (isTypeC Ty.BooleanType (typeOfC P gt sub ctx p)) = true then
        (typeOfC P gt sub ctx b)
      else
        Option.none)
    | (Expr.And es) =>
      (match (typeOfListC P gt sub ctx es) with
      | (Option.some ts) =>
        (if _h : (allBooleanC ts) = true then
          (Option.some Ty.BooleanType)
        else
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.Or es) =>
      (match (typeOfListC P gt sub ctx es) with
      | (Option.some ts) =>
        (if _h : (allBooleanC ts) = true then
          (Option.some Ty.BooleanType)
        else
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.ADTSelector a sel) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.ADTType s tps)) =>
        (selectorTypeC cs ss s tps sel)
      | _ =>
        Option.none)
    | (Expr.CharLiteral c) =>
      (if _h : (value_in_range (Value.CharV c)) = true then
        (Option.some Ty.CharType)
      else
        Option.none)
    | (Expr.BVLiteral sg w x) =>
      (if _h : (value_in_range (Value.BVV sg w x)) = true then
        (Option.some (Ty.BVType sg w))
      else
        Option.none)
    | (Expr.FractionLiteral _ _) =>
      (Option.some Ty.RealType)
    | (Expr.FPLiteral ex m x) =>
      (if _h : (fp_bits_ok ex m x) = true then
        (Option.some (Ty.FPType ex m))
      else
        Option.none)
    | (Expr.StringLiteral cs) =>
      (if _h : (value_in_range (Value.StringV cs)) = true then
        (Option.some Ty.StringType)
      else
        Option.none)
    | Expr.RoundNearestTiesToEven =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundNearestTiesToAway =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundTowardPositive =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundTowardNegative =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundTowardZero =>
      (Option.some Ty.RoundingModeType)
    | (Expr.Plus a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.Minus a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.Times a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.Division a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.Remainder a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.Modulo a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BVAnd a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BVOr a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BVXor a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BVShiftLeft a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BVAShiftRight a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BVLShiftRight a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.FPMax a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.FPMin a b) =>
      (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.UMinus a) =>
      (scalar_1 (typeOfC P gt sub ctx a))
    | (Expr.BVNot a) =>
      (scalar_1 (typeOfC P gt sub ctx a))
    | (Expr.FPUMinus a) =>
      (scalar_1 (typeOfC P gt sub ctx a))
    | (Expr.FPAbs a) =>
      (scalar_1 (typeOfC P gt sub ctx a))
    | (Expr.LessThan a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.LessEquals a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.GreaterThan a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.GreaterEquals a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FPEquals a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FPLessThan a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FPGreaterThan a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FPLessEquals a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FPGreaterEquals a b) =>
      (boolean_of (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FPIsZero a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.FPIsInfinite a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.FPIsNaN a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.FPIsNegative a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.FPIsPositive a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.FPIsNormal a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.FPIsSubnormal a) =>
      (boolean_of (scalar_1 (typeOfC P gt sub ctx a)))
    | (Expr.BVNarrowingCast a w) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.BVType sg _)) =>
        (if _h : (0 : Int) < w then
          (Option.some (Ty.BVType sg w))
        else
          Option.none)
      | _ =>
        Option.none)
    | (Expr.BVWideningCast a w) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.BVType sg _)) =>
        (if _h : (0 : Int) < w then
          (Option.some (Ty.BVType sg w))
        else
          Option.none)
      | _ =>
        Option.none)
    | (Expr.BVUnsignedToSigned a) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.BVType _ w)) =>
        (Option.some (Ty.BVType true w))
      | _ =>
        Option.none)
    | (Expr.BVSignedToUnsigned a) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.BVType _ w)) =>
        (Option.some (Ty.BVType false w))
      | _ =>
        Option.none)
    | (Expr.BVToInt a) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.BVType _ _)) =>
        (Option.some Ty.IntegerType)
      | _ =>
        Option.none)
    | (Expr.IntToBV w sg a) =>
      (if _h : ((0 : Int) < w) ∧ ((isTypeC Ty.IntegerType (typeOfC P gt sub ctx a)) = true) then
        (Option.some (Ty.BVType sg w))
      else
        Option.none)
    | (Expr.StringConcat a b) =>
      (if _h : ((isTypeC Ty.StringType (typeOfC P gt sub ctx a)) = true) ∧ ((isTypeC Ty.StringType (typeOfC P gt sub ctx b)) = true) then
        (Option.some Ty.StringType)
      else
        Option.none)
    | (Expr.SubString a b c) =>
      (if _h : (((isTypeC Ty.StringType (typeOfC P gt sub ctx a)) = true) ∧ ((isTypeC Ty.IntegerType (typeOfC P gt sub ctx b)) = true)) ∧ ((isTypeC Ty.IntegerType (typeOfC P gt sub ctx c)) = true) then
        (Option.some Ty.StringType)
      else
        Option.none)
    | (Expr.StringLength a) =>
      (if _h : (isTypeC Ty.StringType (typeOfC P gt sub ctx a)) = true then
        (Option.some Ty.IntegerType)
      else
        Option.none)
    | (Expr.FPAdd r a b) =>
      (if _h : (isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true then
        (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPSub r a b) =>
      (if _h : (isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true then
        (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPMul r a b) =>
      (if _h : (isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true then
        (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPDiv r a b) =>
      (if _h : (isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true then
        (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPFMA r a b c) =>
      (if _h : ((isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true) ∧ ((is_some_type (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx c))) = true) then
        (scalar2C (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPRound r a) =>
      (if _h : (isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true then
        (scalar_1 (typeOfC P gt sub ctx a))
      else
        Option.none)
    | (Expr.Sqrt r a) =>
      (if _h : (isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true then
        (scalar_1 (typeOfC P gt sub ctx a))
      else
        Option.none)
    | (Expr.FPCast ex m r a) =>
      (if _h : ((fp_format ex m) = true) ∧ (((isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true) ∧ ((is_some_type (scalar_1 (typeOfC P gt sub ctx a))) = true)) then
        (Option.some (Ty.FPType ex m))
      else
        Option.none)
    | (Expr.FPFromBinary ex m a) =>
      (if _h : ((fp_format ex m) = true) ∧ ((is_some_type (scalar_1 (typeOfC P gt sub ctx a))) = true) then
        (Option.some (Ty.FPType ex m))
      else
        Option.none)
    | (Expr.FPToBV w sg r a) =>
      (if _h : ((0 : Int) < w) ∧ (((isTypeC Ty.RoundingModeType (typeOfC P gt sub ctx r)) = true) ∧ ((is_some_type (scalar_1 (typeOfC P gt sub ctx a))) = true)) then
        (Option.some (Ty.BVType sg w))
      else
        Option.none)
    | (Expr.FPToReal a) =>
      (if _h : (is_some_type (scalar_1 (typeOfC P gt sub ctx a))) = true then
        (Option.some Ty.RealType)
      else
        Option.none)
    | (Expr.Implies a b) =>
      (if _h : ((isTypeC Ty.BooleanType (typeOfC P gt sub ctx a)) = true) ∧ ((isTypeC Ty.BooleanType (typeOfC P gt sub ctx b)) = true) then
        (Option.some Ty.BooleanType)
      else
        Option.none)
    | (Expr.Equals a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some t) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some u) =>
          (if _h : u = t then
            (comparing cs ss t Ty.BooleanType)
          else
            Option.none)
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.Not a) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some Ty.BooleanType) =>
        (Option.some Ty.BooleanType)
      | _ =>
        Option.none)
    | (Expr.Tuple es) =>
      (map_tuple_type (typeOfListC P gt sub ctx es))
    | (Expr.TupleSelect t i) =>
      (match (typeOfC P gt sub ctx t) with
      | (Option.some (Ty.TupleType ts)) =>
        (if _h : (1 : Int) ≤ i then
          (type_at ts i)
        else
          Option.none)
      | _ =>
        Option.none)
    | (Expr.ADT c tps args) =>
      (let tps2 := (erase_all (subst_types sub tps))
      (match (ctor_sort cs c) with
      | (Option.some s) =>
        (match (field_types cs ss s tps2 c) with
        | (Option.some fs) =>
          (match (typeOfListC P gt sub ctx args) with
          | (Option.some ats) =>
            (if _h : ((((invariantOkC ss gt s tps2) = true) ∧ ((equalityOkC ss gt s tps2 fs) = true)) ∧ (ats = (erase_all fs))) ∧ ((¬ ((sort_has_equality ss s) = true)) ∨ ((eq_types ss (eq_sorts cs ss true) true (erase_all fs)) = true)) then
              (Option.some (Ty.ADTType s tps2))
            else
              Option.none)
          | Option.none =>
            Option.none)
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none))
    | (Expr.IsConstructor a _) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.ADTType _ _)) =>
        (Option.some Ty.BooleanType)
      | _ =>
        Option.none)
    | (Expr.Lambda ps b) =>
      (let ts := (subst_types sub (param_types ps))
      (match (typeOfC P gt sub (append_params (zip_params (param_ids ps) (erase_all ts)) ctx) b) with
      | (Option.some u) =>
        (Option.some (Ty.FunctionType (erase_all ts) u))
      | Option.none =>
        Option.none))
    | (Expr.Application f args) =>
      (match (typeOfC P gt sub ctx f) with
      | (Option.some (Ty.FunctionType ts u)) =>
        (match (typeOfListC P gt sub ctx args) with
        | (Option.some ats) =>
          (if _h : ats = ts then
            (Option.some u)
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.FunctionInvocation g tps args) =>
      (match (findInstanceC gt g (erase_all (subst_types sub tps))) with
      | (Option.some (Inst.Instance _ _ ts u)) =>
        (match (typeOfListC P gt sub ctx args) with
        | (Option.some ats) =>
          (if _h : ats = (erase_all ts) then
            (Option.some (erase u))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.UninterpretedCall f tps args) =>
      (match (findInterpC gt f (erase_all (subst_types sub tps))) with
      | (Option.some (Inst.Interp _ _ ts u)) =>
        (match (typeOfListC P gt sub ctx args) with
        | (Option.some ats) =>
          (if _h : ats = (erase_all ts) then
            (Option.some (erase u))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.FiniteSet es base) =>
      (let t := (erase (subst_type sub base))
      (match (typeOfListC P gt sub ctx es) with
      | (Option.some ats) =>
        (if _h : (allSameTypeC t ats) = true then
          (Option.some (Ty.SetType t))
        else
          Option.none)
      | Option.none =>
        Option.none))
    | (Expr.SetAdd a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.SetType t)) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some u) =>
          (if _h : u = t then
            (Option.some (Ty.SetType t))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.ElementOfSet a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some u) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some (Ty.SetType t)) =>
          (if _h : u = t then
            (comparing cs ss t Ty.BooleanType)
          else
            Option.none)
        | _ =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.SubsetOf a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.SetType t)) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some (Ty.SetType u)) =>
          (if _h : u = t then
            (comparing cs ss t Ty.BooleanType)
          else
            Option.none)
        | _ =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.SetIntersection a b) =>
      (comparing_set cs ss (setOpTypeC (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.SetUnion a b) =>
      (setOpTypeC (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.SetDifference a b) =>
      (comparing_set cs ss (setOpTypeC (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b)))
    | (Expr.FiniteBag es base) =>
      (let t := (erase (subst_type sub base))
      (if _h : ((bag_elem_type P t) = true) ∧ ((typeOfPairsC P gt sub ctx t Ty.IntegerType es) = true) then
        (Option.some (Ty.BagType t))
      else
        Option.none))
    | (Expr.BagAdd a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.BagType t)) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some u) =>
          (if _h : (u = t) ∧ ((bag_elem_type P t) = true) then
            (Option.some (Ty.BagType t))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.MultiplicityInBag a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some u) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some (Ty.BagType t)) =>
          (if _h : (u = t) ∧ ((bag_elem_type P t) = true) then
            (Option.some Ty.IntegerType)
          else
            Option.none)
        | _ =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.BagIntersection a b) =>
      (bagOpTypeC P (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BagUnion a b) =>
      (bagOpTypeC P (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.BagDifference a b) =>
      (bagOpTypeC P (typeOfC P gt sub ctx a) (typeOfC P gt sub ctx b))
    | (Expr.FiniteMap es d kt vt) =>
      (let k := (erase (subst_type sub kt))
      (let v := (erase (subst_type sub vt))
      (match (typeOfC P gt sub ctx d) with
      | (Option.some v2) =>
        (if _h : ((typeOfPairsC P gt sub ctx k v es) = true) ∧ (v2 = v) then
          (comparing cs ss k (Ty.MapType k v))
        else
          Option.none)
      | Option.none =>
        Option.none)))
    | (Expr.MapApply a b) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.MapType k v)) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some k2) =>
          (if _h : k2 = k then
            (comparing cs ss k v)
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.MapUpdated a b c) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.MapType k v)) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some k2) =>
          (match (typeOfC P gt sub ctx c) with
          | (Option.some v2) =>
            (if _h : (k2 = k) ∧ (v2 = v) then
              (comparing cs ss k (Ty.MapType k v))
            else
              Option.none)
          | Option.none =>
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.MapMerge a b c) =>
      (match (typeOfC P gt sub ctx a) with
      | (Option.some (Ty.SetType k0)) =>
        (match (typeOfC P gt sub ctx b) with
        | (Option.some (Ty.MapType k v)) =>
          (match (typeOfC P gt sub ctx c) with
          | (Option.some (Ty.MapType k2 v2)) =>
            (if _h : (((k0 = k) ∧ (k2 = k)) ∧ (v2 = v)) ∧ ((fo_type ss (fo_sorts cs ss) k) = true) then
              (Option.some (Ty.MapType k v))
            else
              Option.none)
          | _ =>
            Option.none)
        | _ =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.PropAnd _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropOr _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropImplies _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropNot _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropEquals _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropIf _ _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.Forall _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.ExtEquals _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.ExtElementOfSet _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.ExtSubsetOf _ _) =>
      (if _h : (ctxVarsC ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropAssume p b) =>
      (if _h : (eqVarsC cs ss ctx p) = true then
        (typeOfC P gt sub ctx b)
      else
        Option.none)
    | _ =>
      Option.none))

def typeOfListC (P : Program) (gt : List Inst) (sub : List Param) (ctx : List Param) (es : List Expr) : Option (List Ty) :=
  (match es with
  | List.nil =>
    (Option.some List.nil)
  | (List.cons e rest) =>
    (match (typeOfC P gt sub ctx e) with
    | (Option.some t) =>
      (match (typeOfListC P gt sub ctx rest) with
      | (Option.some ts) =>
        (Option.some (List.cons t ts))
      | Option.none =>
        Option.none)
    | Option.none =>
      Option.none))

def typeOfPairsC (P : Program) (gt : List Inst) (sub : List Param) (ctx : List Param) (k : Ty) (v : Ty) (es : List ExprPair) : Bool :=
  (match es with
  | List.nil =>
    true
  | (List.cons (ExprPair.ExprPair a b) rest) =>
    (((isTypeC k (typeOfC P gt sub ctx a)) && (isTypeC v (typeOfC P gt sub ctx b))) && (typeOfPairsC P gt sub ctx k v rest)))

end

def instancesOkC (P : Program) (gt : List Inst) (insts : List Inst) : Bool :=
  (match insts with
  | List.nil =>
    true
  | (List.cons (Inst.Instance g tps ts u) rest) =>
    ((match P with
    | (Program.Program fs _ _ _ _ _) =>
      (match (lookup_fun fs g) with
      | (Result.Ok (FunDef.FunDef _ tparams ids pts r body)) =>
        (let sub := (zip_params tparams tps)
        (((((ids_fit_exactly ids ts) && (ids_fit_exactly tparams tps)) && (declared_types (program_sorts P) tps)) && ((decide ((erase_all ts) = (erase_all (subst_types sub pts)))) && (decide ((erase u) = (erase (subst_type sub r)))))) && (isTypeC (erase u) (typeOfC P gt sub (zip_params ids ts) body))))
      | _ =>
        false)) && (instancesOkC P gt rest))
  | (List.cons (Inst.Interp f tps ts u) rest) =>
    (((declared_types (program_sorts P) tps) && (match P with
    | (Program.Program _ _ _ is _ _) =>
      (match (lookupInterpC is f (erase_all tps)) with
      | (Result.Ok (Interpretation.Interpretation _ _ params pts r body)) =>
        (((ids_fit_exactly params ts) && ((decide ((erase_all ts) = (erase_all pts))) && (decide ((erase u) = (erase r))))) && (isTypeC (erase u) (typeOfC P gt List.nil (zip_params params ts) body)))
      | _ =>
        false))) && (instancesOkC P gt rest)))

/-! ## They are those of the semantics -/

/-- Closes equalities of terms that differ in how they decide the equality of types. -/
syntax "dec_eq" : tactic
local macro_rules
  | `(tactic| dec_eq) => `(tactic| first | rfl | (congr; done) | (split <;> dec_eq) | simp_all)

theorem ctxVarsC_eq (ctx : List Param) (e : Expr) : ctxVarsC ctx e = ctx_vars ctx e := by
  rw [Bool.eq_iff_iff]
  simp only [ctxVarsC, ctx_vars, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨fun h z => by
    cases hz : occurs_free z e with
    | false => exact .inl rfl
    | true => exact .inr (h z (Joined.fvE_sound e hz)), fun h z hz => by
    rcases h z with h | h
    · rw [Joined.fvE_complete e hz] at h; cases h
    · exact h⟩

theorem eqVarsC_eq (cs : List Constructor) (ss : List ADTSort) (ctx : List Param) (e : Expr) :
    eqVarsC cs ss ctx e = eq_vars cs ss ctx e := by
  rw [Bool.eq_iff_iff]
  simp only [eqVarsC, eq_vars, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨fun h z => by
    cases hz : occurs_free z e with
    | false => exact .inl rfl
    | true => exact .inr (h z (Joined.fvE_sound e hz)), fun h z hz => by
    rcases h z with h | h
    · rw [Joined.fvE_complete e hz] at h; cases h
    · exact h⟩

theorem allSameTypeC_eq (t : Ty) : ∀ ts, allSameTypeC t ts = all_same_type t ts
  | [] => rfl
  | u :: ts => by
    simp only [allSameTypeC, all_same_type, allSameTypeC_eq t ts]
    dec_eq

theorem allBooleanC_eq : ∀ ts, allBooleanC ts = all_boolean ts
  | [] => rfl
  | u :: ts => by
    simp only [allBooleanC, all_boolean, allBooleanC_eq ts]
    dec_eq

theorem selectorTypeC_eq (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (sel : Id) :
    selectorTypeC cs ss s tps sel = selector_type cs ss s tps sel := by
  simp only [selectorTypeC, selector_type, allSameTypeC_eq]
  dec_eq

theorem isTypeC_eq (u : Ty) (a : Option Ty) : isTypeC u a = is_type u a := by
  simp only [isTypeC, is_type]
  dec_eq

theorem scalar2C_eq (a b : Option Ty) : scalar2C a b = scalar_2 a b := by
  simp only [scalar2C, scalar_2]
  dec_eq

theorem setOpTypeC_eq (a b : Option Ty) : setOpTypeC a b = set_op_type a b := by
  simp only [setOpTypeC, set_op_type]
  dec_eq

theorem bagOpTypeC_eq (P : Program) (a b : Option Ty) : bagOpTypeC P a b = bag_op_type P a b := by
  simp only [bagOpTypeC, bag_op_type]
  dec_eq

theorem findInstanceC_eq (g : Id) (tps : List Ty) : ∀ gt, findInstanceC gt g tps = find_instance gt g tps
  | [] => rfl
  | .Instance h us ts r :: gt => by
    simp only [findInstanceC, find_instance, findInstanceC_eq g tps gt]
    dec_eq
  | .Interp h us ts r :: gt => by
    simp only [findInstanceC, find_instance, findInstanceC_eq g tps gt]

theorem lookupInterpC_eq (f : Id) (tps : List Ty) :
    ∀ is, lookupInterpC is f tps = lookup_interpretation is f tps
  | [] => rfl
  | .Interpretation g us ps pts r b :: is => by
    simp only [lookupInterpC, lookup_interpretation, lookupInterpC_eq f tps is]
    dec_eq

theorem findInterpC_eq (f : Id) (tps : List Ty) : ∀ gt, findInterpC gt f tps = find_interp gt f tps
  | [] => rfl
  | .Instance h us ts r :: gt => by
    simp only [findInterpC, find_interp, findInterpC_eq f tps gt]
  | .Interp h us ts r :: gt => by
    simp only [findInterpC, find_interp, findInterpC_eq f tps gt]
    dec_eq

theorem invariantOkC_eq (ss : List ADTSort) (gt : List Inst) (s : Id) (tps : List Ty) :
    invariantOkC ss gt s tps = invariant_ok ss gt s tps := by
  simp only [invariantOkC, invariant_ok, findInstanceC_eq]
  rcases lookup_sort ss s with ⟨_, _, _ | f, _⟩ | _ | _ <;> try rfl
  dsimp only
  rcases find_instance gt f tps with _ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> (try dsimp only) <;> dec_eq

theorem equalityOkC_eq (ss : List ADTSort) (gt : List Inst) (s : Id) (tps fs : List Ty) :
    equalityOkC ss gt s tps fs = equality_ok ss gt s tps fs := by
  simp only [equalityOkC, equality_ok, findInstanceC_eq]
  rcases lookup_sort ss s with ⟨_, _, _, _ | f⟩ | _ | _ <;> try rfl
  dsimp only
  rcases find_instance gt f tps with _ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> (try dsimp only) <;> dec_eq

/-- The definitions of the mutual block are those of the semantics, at arguments below a size. -/
theorem typeOfC_eq_lt (P : Program) (gt : List Inst) (sub : List Param) : ∀ n : Nat,
    (∀ e ctx, sizeOf e < n → typeOfC P gt sub ctx e = type_of P gt sub ctx e) ∧
      (∀ es ctx, sizeOf es < n → typeOfListC P gt sub ctx es = type_of_list P gt sub ctx es) ∧
      ∀ es ctx k v, sizeOf es < n → typeOfPairsC P gt sub ctx k v es = type_of_pairs P gt sub ctx k v es
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨he, hl, hp⟩ := typeOfC_eq_lt P gt sub n
    refine ⟨fun e ctx h => ?_, fun es ctx h => ?_, fun es ctx k v h => ?_⟩
    · obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
      cases e <;> (try simp at h) <;>
        (first
          | simp (disch := omega) only [typeOfC, type_of, he, hl, hp, isTypeC_eq, scalar2C_eq, setOpTypeC_eq,
          bagOpTypeC_eq, findInstanceC_eq, findInterpC_eq, invariantOkC_eq, equalityOkC_eq, selectorTypeC_eq,
          allBooleanC_eq, allSameTypeC_eq, ctxVarsC_eq, eqVarsC_eq]
          | (unfold typeOfC type_of; rfl)) <;>
        dec_eq <;>
        first
          | (rename_i x; exact absurd rfl (x _ _ _ _ rfl rfl rfl))
          | (rename_i x _ _ _; exact absurd rfl (x _ _ _ _ rfl rfl rfl))
    · cases es <;> (try simp at h) <;> simp (disch := omega) only [typeOfListC, type_of_list, he, hl] <;> dec_eq
    · cases es with
      | nil => simp only [typeOfPairsC, type_of_pairs]
      | cons p es =>
        obtain ⟨a, b⟩ := p
        simp at h
        simp (disch := omega) only [typeOfPairsC, type_of_pairs, he, hp, isTypeC_eq]

@[csimp] theorem typeOfC_eq : @type_of = @typeOfC := by
  funext P gt sub ctx e
  exact ((typeOfC_eq_lt P gt sub (sizeOf e + 1)).1 e ctx (Nat.lt_succ_self _)).symm

theorem instancesOkC_eq_list (P : Program) (gt : List Inst) :
    ∀ insts, instancesOkC P gt insts = instances_ok P gt insts
  | [] => rfl
  | .Instance g tps ts u :: rest => by
    obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
    simp only [instancesOkC, instances_ok, instancesOkC_eq_list _ gt rest, isTypeC_eq, typeOfC_eq]
    congr 1
    rcases lookup_fun fs g with ⟨_, _, _, _, _, _⟩ | _ | _ <;> try rfl
    refine congrArg (· && _) (congrArg (_ && ·) ?_)
    exact congr (congrArg _ (decide_eq_decide.2 .rfl)) (decide_eq_decide.2 .rfl)
  | .Interp f tps ts u :: rest => by
    obtain ⟨fs, cs, ss, is', eqv, ft⟩ := P
    simp only [instancesOkC, instances_ok, instancesOkC_eq_list _ gt rest, isTypeC_eq, typeOfC_eq,
      lookupInterpC_eq]
    congr 2
    rcases lookup_interpretation is' f (erase_all tps) with ⟨_, _, _, _, _, _⟩ | _ | _ <;> try rfl
    refine congrArg (· && _) (congrArg (_ && ·) ?_)
    exact congr (congrArg _ (decide_eq_decide.2 .rfl)) (decide_eq_decide.2 .rfl)

@[csimp] theorem instancesOkC_eq : @instances_ok = @instancesOkC := by
  funext P gt insts
  exact (instancesOkC_eq_list P gt insts).symm

end Inox.TypeCheck
