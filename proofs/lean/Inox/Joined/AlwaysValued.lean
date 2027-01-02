/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgSteps
public import Inox.Joined.CtorInv
public import Inox.Joined.CtorLin
public import Inox.Joined.InvFacts
public import Inox.Joined.Never
public import Inox.Joined.TypedEval
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.FoTotal
public import Inox.Joined.CollTotal
public import Inox.Joined.TotalOps
public import Inox.MonoAll
public import Inox.Lowered.Mk
public import Inox.Joined.Known
public import Inox.Joined.NonZero
public import Inox.Joined.ApplyAdmitted
public import Inox.TypeSubst
public import Inox.Joined.ShTy
public import Inox.Joined.LamsMono
public import Inox.Joined.GTCombine
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Expressions that always have a value

`valued fs cs ss GT A n q σ F Γ e` checks that the expression `e` has a value, in a program of the
functions `fs`, the constructors `cs` and the sorts `ss`, wherever its free variables have values
of their types in `Γ`, and the function values of the variables of `F` have values at every
argument of the types that `F` gives (`valued_sound`): it assumes nothing, it divides integers and
reals by literals only, the elements of its sets and bags and the keys of its maps are of first-order
types (`foTy`), it selects only fields that every constructor has, it applies only the variables of
`F`, lambdas, and what is said below, and it calls only functions whose bodies are themselves so,
within `n` of its nested expressions and calls. `valuedIn` also lets it call functions that are known to have values
at arguments of given types, as those of a termination proof do (`CallsV`). The operands are of the types that their operation
takes, as `tcE` finds them.

With `q`, it also applies any function value to arguments that are functions, or hold them, where
`A` holds of the expressions of both: `Rich` says of `A` that such expressions have values that are
rich at their types, whenever the values of their variables are, and that a rich function value has
a value at rich arguments, as the functions that `A` names do.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The types of sums, differences, products and opposites. -/
def numTy : Ty → Bool
  | .IntegerType | .RealType | .BVType _ _ => true
  | _ => false

/-- The types of operands that are ordered. -/
def ordTy : Ty → Bool
  | .IntegerType | .RealType | .BVType _ _ | .CharType => true
  | _ => false

/-- Both are one type, of `f`. -/
def bothTy (f : Ty → Bool) (a b : Option Ty) : Bool :=
  match a, b with
  | some T, some U => ebeq T U && f T
  | _, _ => false

/-- The types of bit-vectors. -/
def bvTy : Ty → Bool
  | .BVType _ _ => true
  | _ => false

/-- The types of floating-point numbers. -/
def fpTy : Ty → Bool
  | .FPType _ _ => true
  | _ => false

/-- The types of the values that are cast to floating-point numbers. -/
def castTy : Ty → Bool
  | .FPType _ _ | .BVType _ _ | .RealType => true
  | _ => false

/-- The type is one of sets or bags of elements, or of maps of keys, of `f`. -/
def collArg (f : Ty → Bool) : Option Ty → Bool
  | some (.SetType T) | some (.BagType T) | some (.MapType T _) => f T
  | _ => false

/-- The sort of the constructor `c` has no invariant. -/
def plainCtor (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false
  | _ => false

/-- Every constructor of the sort `s`, but those of `no`, has the field `f`. -/
def everyField (cs : List Constructor) (s f : Id) (no : Id → Bool) : Bool :=
  cs.all fun | .Constructor c s' fs => s' != s || no c || fs.any fun | .Param g _ => g == f

/-- `V` holds of the expressions of `es` in turn, each where those before it have the value `b`. -/
def inTurn (V : Known → Expr → Bool) (b : Bool) : Known → List Expr → Bool
  | _, [] => true
  | F, e :: es => V F e && inTurn V b (F.assume b e) es

/-- The type that `tcE` gives `e`, where it is of `shTy` and `b`, that `e` has a value, holds: the
semantics then gives the value this type. -/
@[macro_inline] def shOf (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (e : Expr) (b : Bool) : Option Ty :=
  match tcE cs ss GT σ Γ e with
  | some T => if shTy ss (shSorts cs ss) true (fun _ => true) T && b then some T else none
  | none => none

/-- The type of the first parameter `f` of `ps`. -/
def selParamTy : List Param → Id → Option Ty
  | [], _ => none
  | .Param g T :: ps, f => if g = f then some T else selParamTy ps f

/-- The type of the field `f` of the values of the sort `s` at the type arguments `As`, where the
constructors of the sort that have the field have it of the same type, that reads no variable. -/
def semFieldTy (cs : List Constructor) (ss : List ADTSort) (s : Id) (As : List Ty) (f : Id) : Option Ty :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tps _ _) =>
    match cs.findSome? fun | .Constructor _ s' fs => if s' = s then selParamTy fs f else none with
    | some F =>
      if (cs.all fun | .Constructor _ s' fs => s' != s || match selParamTy fs f with
            | some G => ebeq G F
            | none => true) && As.all (closedIn 1000 []) && closedIn 1000 [] F then
        some (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tps As [])) F)
      else none
    | none => none
  | _ => none

/-- The sort of the constructor `c`, without an invariant, and the types of its fields at the type arguments `As`, where
these and the types of the fields read no variable. -/
def semCtorTys (cs : List Constructor) (ss : List ADTSort) (c : Id) (As : List Ty) : Option (Id × List Ty) :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s fs) => match lookup_sort ss s with
    | .Ok (.Sort _ tps none _) =>
      if Inox.Local.tysGround As && As.all (closedIn 1000 []) && (param_types fs).all (closedIn 1000 []) then
        some (s, (param_types fs).map (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tps As []))))
      else none
    | _ => none
  | _ => none

/-- The types `S` for the semantics where `y` is bound to a value, of the type `o` for the semantics if there is one. -/
def letS (y : Id) (o : Option Ty) (S : List (Id × Ty)) : List (Id × Ty) :=
  match o with
  | some U => (y, U) :: S.filter (·.1 != y)
  | none => S.filter (·.1 != y)

/-- The value of `b`, of the type `T`, isn't zero: a literal, or a number that `K` knows isn't. -/
def nzK (Γ : List (Id × Ty)) (K : Known) (T : Option Ty) (b : Expr) : Bool :=
  nzLit b || match T with
    | some .IntegerType => K.nzNum false (fun _ => true) b
    | some .RealType => K.nzNum true (lowestTerms Γ) b
    | _ => false

/-- The types for the semantics of arguments `es` that the checker gives the types `As`: these themselves where they are of
`sh`, and those of `H` otherwise. -/
def semArgs (sh : Ty → Bool) (H : Expr → Option Ty) : List Expr → List Ty → List (Option Ty)
  | a :: es, T :: As => (if sh T then some T else H a) :: semArgs sh H es As
  | _, _ => []

/-- The types for the semantics of the parameters `ids`, where those of the arguments are `l`. -/
def semPars (ids : List Id) (l : List (Option Ty)) : List (Id × Ty) :=
  if ids.Nodup then (ids.zip l).filterMap fun p => p.2.map (p.1, ·) else []

/-- The types of `l` are all there, and are `Ts`. -/
def allTys : List (Option Ty) → List Ty → Bool
  | [], [] => true
  | some T :: l, U :: Ts => ebeq T U && allTys l Ts
  | _, _ => false

/-- What is known of a call of `g` at the type arguments `θ`, whose arguments are of the types `As` for the checker and `l`
for the semantics. -/
def Known.semCall (K : Known) (g : Callee) (θ As : List Ty) (l : List (Option Ty)) : Option ValuedCall :=
  K.calls.find? fun w => w.fn == g && ebeqs w.θ θ && ebeqs w.Ts As && allTys l w.Ts

/-- The construction of `c` with the arguments `es` has a value by the arithmetic of what `F` knows (`ctorLinB`), and of
the invariants of the values whose fields the arguments read, where `sem` tells their types for the semantics. The
multiplicities of bags are at least zero if `pos`, or where `sem` types the bag. -/
def ctorLinT (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (pos : Bool) (sem : Expr → Option Ty) (σ : List (Id × Ty)) (F : Known) (Γ : List (Id × Ty)) (c : Id)
    (es : List Expr) : Bool :=
  let ty := tcE cs ss GT σ Γ
  let isBag := fun | some (.BagType _) => true | _ => false
  ctorLinB fs cs ss (fun a => isTy .IntegerType (ty a))
    (fun e => match e with
      | .MultiplicityInBag _ b => (ty e).isSome && collArg (foTy ss (foSorts cs ss)) (ty b)
      | _ => false)
    (fun b => pos && isBag (ty b) || isBag (sem b)) Γ
    (F.withTrues ((es.flatMap (selBases 20)).flatMap fun a => match sem a with
      | some T => invTrues fs ss T a
      | none => [])) c es

mutual
/-- The expression has a value, as found within `n` of its nested expressions and calls, where the
variables of `S` have values of their types for the semantics. -/
def valuedS (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × Ty) → Known → List (Id × Ty) → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, σ, S, F, Γ, e =>
    let ty := tcE cs ss GT σ Γ
    let V := valuedS fs cs ss GT n σ S F Γ
    let coll := fun a => collArg (foTy ss (foSorts cs ss)) (ty a)
    F.hasVal e || match e with
    | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral | .CharLiteral _ | .StringLiteral _
    | .BVLiteral _ _ _ | .FPLiteral _ _ _ | .Lambda _ _ | .RoundNearestTiesToEven
    | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
    | .FractionLiteral _ d => d != 0
    | .Variable x => (ibVarTy Γ x).isSome
    | .Let y v b => V v && match ty v with
      | some T => valuedS fs cs ss GT n σ (letS y (hasTyE fs cs ss GT n σ S F Γ v) S) (F.keep (· != y)) ((y, T) :: Γ) b
      | none => false
    | .IfExpr c t f => isTy .BooleanType (ty c) && V c &&
      valuedS fs cs ss GT n σ S (F.assume true c) Γ t && valuedS fs cs ss GT n σ S (F.assume false c) Γ f
    | .And es => inTurn (fun F a => isTy .BooleanType (ty a) && valuedS fs cs ss GT n σ S F Γ a) true F es
    | .Or es => inTurn (fun F a => isTy .BooleanType (ty a) && valuedS fs cs ss GT n σ S F Γ a) false F es
    | .Implies a b => isTy .BooleanType (ty a) && isTy .BooleanType (ty b) && V a &&
      valuedS fs cs ss GT n σ S (F.assume true a) Γ b
    | .Not a => isTy .BooleanType (ty a) && V a
    | .Equals a b => bothTy (foTy ss (foSorts cs ss)) (ty a) (ty b) && V a && V b
    | .Plus a b | .Minus a b | .Times a b => bothTy numTy (ty a) (ty b) && V a && V b
    | .UMinus a => bothTy numTy (ty a) (ty a) && V a
    | .Division a b => (bothTy bvTy (ty a) (ty b) || nzK Γ F (ty b) b && bothTy numTy (ty a) (ty b)) && V a && V b
    | .Remainder a b | .Modulo a b =>
      (bothTy bvTy (ty a) (ty b) || nzK Γ F (ty b) b && bothTy (ebeq .IntegerType) (ty a) (ty b)) && V a && V b
    | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b => bothTy bvTy (ty a) (ty b) && V a && V b
    | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a =>
      bothTy bvTy (ty a) (ty a) && V a
    | .BVUnsignedToSigned a => bothTy (fun | .BVType s _ => !s | _ => false) (ty a) (ty a) && V a
    | .BVSignedToUnsigned a => bothTy (fun | .BVType s _ => s | _ => false) (ty a) (ty a) && V a
    | .IntToBV _ _ a => isTy .IntegerType (ty a) && V a
    | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b =>
      isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty b) && V a && V b)
    | .FPFMA r a b c => isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty b) && V a && V b) &&
      (bothTy fpTy (ty a) (ty c) && V a && V c)
    | .FPMax a b | .FPMin a b | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b
    | .FPLessEquals a b | .FPGreaterEquals a b => bothTy fpTy (ty a) (ty b) && V a && V b
    | .FPUMinus a | .FPAbs a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
    | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a => bothTy fpTy (ty a) (ty a) && V a
    | .FPRound r a | .Sqrt r a =>
      isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty a) && V a)
    | .FPCast _ _ r a => isTy .RoundingModeType (ty r) && V r && (bothTy castTy (ty a) (ty a) && V a)
    | .SubString a b c => isTy .StringType (ty a) && isTy .IntegerType (ty b) &&
      isTy .IntegerType (ty c) && V a && V b && V c
    | .FiniteSet es _ => coll e && es.all V
    | .SetAdd a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
    | .BagAdd a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
      (ty e).isSome && coll a && V a && V b
    | .ElementOfSet a b | .MultiplicityInBag a b => (ty e).isSome && coll b && V a && V b
    | .FiniteBag es _ => coll e && es.all fun | .ExprPair k v => V k && V v
    | .FiniteMap es d _ _ => coll e && V d && es.all fun | .ExprPair k v => V k && V v
    | .MapUpdated a b c | .MapMerge a b c => (ty e).isSome && coll a && V a && V b && V c
    | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
      bothTy ordTy (ty a) (ty b) && V a && V b
    | .StringLength a => isTy .StringType (ty a) && V a
    | .StringConcat a b => isTy .StringType (ty a) && isTy .StringType (ty b) && V a && V b
    | .Tuple es => es.all V && (tcL cs ss GT σ Γ es).isSome
    | .TupleSelect a _ => (ty e).isSome && V a
    | .ADT c _ es => (plainCtor cs ss c || ctorLinT fs cs ss GT false (hasTyE fs cs ss GT n σ S F Γ) σ F Γ c es) && es.all V && (tcL cs ss GT σ Γ es).isSome
    | .IsConstructor a _ => (ty e).isSome && V a
    | .ADTSelector a f => V a && match ty a with
      | some (.ADTType s _) => everyField cs s f fun c => F.notCtor a c
      | _ => false
    | .Application f es => (hasTyE fs cs ss GT n σ S F Γ e).isSome || appValued fs cs ss GT n σ S F Γ f es
    | .FunctionInvocation f tps es => es.all V && match tcL cs ss GT σ Γ es with
      | some As =>
        let l := if S.isEmpty then [] else semArgs (shTy ss (shSorts cs ss) true fun _ => true) (hasTyE fs cs ss GT n σ S F Γ) es As
        let θ := erase_all (tps.map (esubst fun x => σ.lookup x))
        !S.isEmpty && (F.semCall (.DefinedFun f) θ As l).isSome || !F.seen.contains f && match lookup_fun fs f with
        | .Ok (.FunDef _ tparams xs _ _ b) => xs.length == As.length &&
          valuedS fs cs ss GT n (tparams.zip θ) (semPars xs l) (F.inBody f tparams) (xs.zip As) b
        | _ => false
      | none => false
    | .UninterpretedCall f tps es => !S.isEmpty && es.all V && match tcL cs ss GT σ Γ es with
      | some As => (F.semCall (.UninterpretedFun f) (erase_all (tps.map (esubst fun x => σ.lookup x))) As
          (semArgs (shTy ss (shSorts cs ss) true fun _ => true) (hasTyE fs cs ss GT n σ S F Γ) es As)).isSome
      | none => false
    | _ => false

/-- The application of the function value `f` to `es` has a value, where `f` isn't of a type of functions for the semantics
(`hasTyE`): `f` is a variable of `F.funs`, or a lambda whose body has a value at the arguments. -/
def appValued (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × Ty) → Known → List (Id × Ty) → Expr → List Expr → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, σ, S, F, Γ, f, es =>
    es.all (valuedS fs cs ss GT n σ S F Γ) && match tcL cs ss GT σ Γ es with
    | some As => match f with
      | .Variable x => match F.funs.lookup x with
        | some Ts => (ibVarTy Γ x).isSome && ebeqs As Ts
        | none => false
      | .Lambda ps b => (param_ids ps).length == As.length &&
        (tcE cs ss GT σ Γ (.Application f es)).isSome &&
        valuedS fs cs ss GT n σ
          ((S.filter fun p => occurs_free p.1 (.Lambda ps b)).filter fun p => !mem_id p.1 (param_ids ps))
          (F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps))
          ((param_ids ps).zip As ++ Γ) b
      | _ => false
    | none => false

/-- A type that the semantics gives the value of the expression, as found within `n` of its nested
expressions, where the variables of `S` have values of their types: the variables of `S`, the
applications of expressions of types of functions to arguments of the types of their parameters,
curried ones too, lets and conditionals of such, datatypes and tuples of such, the fields of datatypes, the components of tuples
and the values of maps that have such types, the lambdas that `F` types, and the expressions of `valuedS` of types of `shTy`. None
where `S` is empty. -/
def hasTyE (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × Ty) → Known → List (Id × Ty) → Expr → Option Ty
  | 0, _, _, _, _, _ => none
  | n + 1, σ, S, F, Γ, e =>
    if S.isEmpty then none else (F.tyOf e).or <|
    match e with
    | .Variable x => match S.lookup x with
      | some T => some T
      | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .Application f es =>
      match hasTyE fs cs ss GT n σ S F Γ f, es.mapM (hasTyE fs cs ss GT n σ S F Γ) with
      | some (.FunctionType Ts U), some As =>
        if ebeqs As Ts then some U else shOf cs ss GT σ Γ e (appValued fs cs ss GT n σ S F Γ f es)
      | _, _ => shOf cs ss GT σ Γ e (appValued fs cs ss GT n σ S F Γ f es)
    | .Let y v b => match hasTyE fs cs ss GT n σ S F Γ v, tcE cs ss GT σ Γ v with
      | some T, some Tc =>
        match hasTyE fs cs ss GT n σ ((y, T) :: S.filter (·.1 != y)) (F.keep (· != y)) ((y, Tc) :: Γ) b with
        | some U => some U
        | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _, _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .IfExpr c t f =>
      if isTy .BooleanType (tcE cs ss GT σ Γ c) && valuedS fs cs ss GT n σ S F Γ c then
        match hasTyE fs cs ss GT n σ S (F.assume true c) Γ t, hasTyE fs cs ss GT n σ S (F.assume false c) Γ f with
        | some T, some U => if ebeq T U then some T else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
        | _, _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .ADTSelector a f => match hasTyE fs cs ss GT n σ S F Γ a with
      | some (.ADTType s As) => match semFieldTy cs ss s As f with
        | some T => if valuedS fs cs ss GT n σ S F Γ e then some T else none
        | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .TupleSelect a i => match hasTyE fs cs ss GT n σ S F Γ a with
      | some (.TupleType Ts) => if i < 1 then shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e) else match Ts[(i - 1).toNat]? with
        | some T => some T
        | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .Tuple es => match es.mapM (hasTyE fs cs ss GT n σ S F Γ) with
      | some As => some (.TupleType As)
      | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .ADT c tps es => match semCtorTys cs ss c tps, es.mapM (hasTyE fs cs ss GT n σ S F Γ) with
      | some (s, Ts), some As =>
        if ebeqs As Ts then some (.ADTType s tps) else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _, _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .MapApply a _ => match hasTyE fs cs ss GT n σ S F Γ a with
      | some (.MapType _ T) =>
        if valuedS fs cs ss GT n σ S F Γ e then some T else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .Lambda _ _ => F.lams F.trues S e
    | .FunctionInvocation f tps es =>
      if (tcE cs ss GT σ Γ e).any (shTy ss (shSorts cs ss) true fun _ => true) then
        shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      else if es.all (valuedS fs cs ss GT n σ S F Γ) then match tcL cs ss GT σ Γ es with
        | some As =>
          let l := semArgs (shTy ss (shSorts cs ss) true fun _ => true) (hasTyE fs cs ss GT n σ S F Γ) es As
          let θ := erase_all (tps.map (esubst fun x => σ.lookup x))
          match (F.semCall (.DefinedFun f) θ As l).bind (·.U) with
          | some U => some U
          | none => if F.seen.contains f then none else match lookup_fun fs f with
            | .Ok (.FunDef _ tparams xs _ _ b) => if xs.length == As.length then
                hasTyE fs cs ss GT n (tparams.zip θ) (semPars xs l) (F.inBody f tparams) (xs.zip As) b
              else none
            | _ => none
        | none => none
      else none
    | .UninterpretedCall f tps es =>
      if (tcE cs ss GT σ Γ e).any (shTy ss (shSorts cs ss) true fun _ => true) then
        shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      else if es.all (valuedS fs cs ss GT n σ S F Γ) then match tcL cs ss GT σ Γ es with
        | some As => (F.semCall (.UninterpretedFun f) (erase_all (tps.map (esubst fun x => σ.lookup x))) As
            (semArgs (shTy ss (shSorts cs ss) true fun _ => true) (hasTyE fs cs ss GT n σ S F Γ) es As)).bind (·.U)
        | none => none
      else none
    | _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
end

/-- The expression has a value, as found within `n` of its nested expressions and calls (`valuedS`
without variables of semantic types). -/
def valued (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (n : Nat) (σ : List (Id × Ty))
    (F : Known) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  valuedS fs cs ss GT n σ [] F Γ e

variable {A : Ask} {O : Oracle} {P : Program}

theorem eval_up (hO : EvalOk O P) {m k : Int} {env : Env} {e : Expr} {v : Value} (hm : m ≤ k)
    (h : eval O P true m env e = .Ok v) : eval O P true k env e = .Ok v :=
  (hO.eval hm e env).ok h

theorem up_list (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {xs : List Value} (h : eval_list O P true m env es = .Ok xs) :
    eval_list O P true k env es = .Ok xs :=
  (le_list fun a _ => hO.eval hm a env).ok h

theorem up_and (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {v : Value} (h : eval_and O P true m env es = .Ok v) : eval_and O P true k env es = .Ok v :=
  (le_and fun a _ => hO.eval hm a env).ok h

theorem up_or (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {v : Value} (h : eval_or O P true m env es = .Ok v) : eval_or O P true k env es = .Ok v :=
  (le_or fun a _ => hO.eval hm a env).ok h

/-- The value of a typed expression, of its type. -/
def Val (A : Ask) (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (tys : List TypeBinding) (Γ : List (Id × Ty)) (vs : List Binding) (e : Expr) : Prop :=
  ∃ v, (∃ m, eval O P true m (.Env tys vs) e = .Ok v) ∧
    ∀ T, tcE (pCs P) (pSs P) GT σ Γ e = some T → TCVA A P T v

section
variable {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {tys : List TypeBinding}
  {Γ : List (Id × Ty)} {vs : List Binding}

theorem valued_list (hO : EvalOk O P) : ∀ {es : List Expr} {As : List Ty}, (∀ e ∈ es, Val A O P GT σ tys Γ vs e) →
    tcL (pCs P) (pSs P) GT σ Γ es = some As →
    ∃ xs, (∃ m, eval_list O P true m (.Env tys vs) es = .Ok xs) ∧ TCVLA A P As xs
  | [], As, _, h => by
    simp only [tcL, Option.some.injEq] at h; subst h
    exact ⟨[], ⟨0, by simp [eval_list]⟩, .nil⟩
  | e :: es, As, hV, h => by
    simp only [tcL] at h
    split at h
    · next T Ts hT hTs =>
      cases h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := hV e (.head _)
      obtain ⟨xs, ⟨k, hk⟩, hx⟩ := valued_list hO (fun a ha => hV a (.tail _ ha)) hTs
      refine ⟨v :: xs, ⟨max m k, ?_⟩, .cons (hv T hT) hx⟩
      rw [eval_list, eval_up hO (le_max_left m k) hm]
      simp only [(up_list hO (le_max_right m k) es) hk]
    · cases h

theorem val_bool {e : Expr} (hT : isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ b m, eval O P true m (.Env tys vs) e = .Ok (.BoolV b) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

theorem val_int {e : Expr} (hT : isTy .IntegerType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ i m, eval O P true m (.Env tys vs) e = .Ok (.IntV i) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

theorem val_rm {e : Expr} (hT : isTy .RoundingModeType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ r m, eval O P true m (.Env tys vs) e = .Ok (.RoundingModeV r) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

theorem val_string {e : Expr} (hT : isTy .StringType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ s m, eval O P true m (.Env tys vs) e = .Ok (.StringV s) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

/-- The values of two operands of one type of `f`, with one fuel. -/
theorem val_two (hO : EvalOk O P) {f : Ty → Bool} {a b : Expr}
    (hT : bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ b) = true)
    (ha : Val A O P GT σ tys Γ vs a) (hb : Val A O P GT σ tys Γ vs b) :
    ∃ T v w, f T = true ∧ TCVA A P T v ∧ TCVA A P T w ∧ ∃ m, eval O P true m (.Env tys vs) a = .Ok v ∧
      eval O P true m (.Env tys vs) b = .Ok w := by
  unfold bothTy at hT
  split at hT
  · next T U hTa hTb =>
    simp only [Bool.and_eq_true] at hT
    obtain rfl := ebeq_sound hT.1
    obtain ⟨v, ⟨m, hm⟩, hv⟩ := ha
    obtain ⟨w, ⟨k, hk⟩, hw⟩ := hb
    exact ⟨T, v, w, hT.2, hv T hTa, hw T hTb, max m k, eval_up hO (le_max_left _ _) hm,
      eval_up hO (le_max_right _ _) hk⟩
  · cases hT

theorem num_ops {T : Ty} (hT : numTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    (∃ r, arith_plus v w = .Ok r) ∧ (∃ r, arith_minus v w = .Ok r) ∧
      (∃ r, arith_times v w = .Ok r) ∧ ∃ r, arith_neg v = .Ok r := by
  cases T <;> simp only [numTy, Bool.false_eq_true] at hT <;> cases hv <;> cases hw <;>
    rename_i hv hw <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> cases w <;>
    simp only [baseV, Bool.false_eq_true] at hw
  · simp [arith_plus, arith_minus, arith_times, arith_neg]
  · simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hv hw
    have := mul_ne_zero (ne_of_gt hv.1) (ne_of_gt hw.1)
    simp [arith_plus, arith_minus, arith_times, arith_neg, real, this]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    simp [arith_plus, arith_minus, arith_times, arith_neg, same_bv]

theorem ord_ops {T : Ty} (hT : ordTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    (∃ r, arith_lt v w = .Ok r) ∧ (∃ r, arith_le v w = .Ok r) := by
  suffices h : ∀ {v w : Value}, TCVA A P T v → TCVA A P T w → ∃ r, arith_lt v w = .Ok r by
    obtain ⟨r, hr⟩ := h hw hv
    exact ⟨h hv hw, _, by rw [arith_le, hr]⟩
  intro v w hv hw
  cases T <;> simp only [ordTy, Bool.false_eq_true] at hT <;> cases hv <;> cases hw <;>
    rename_i hv hw <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> cases w <;>
    simp only [baseV, Bool.false_eq_true] at hw
  case BVType =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    exact ⟨_, by simp only [arith_lt, same_bv, decide_true, Bool.and_self, dite_true]; rfl⟩
  all_goals exact ⟨_, by simp only [arith_lt]; rfl⟩

theorem bv_vals {T : Ty} (hT : bvTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    ∃ s k x y, v = .BVV s k x ∧ w = .BVV s k y ∧ T = .BVType s k := by
  cases T <;> simp only [bvTy, Bool.false_eq_true] at hT
  cases hv; cases hw; rename_i hv hw
  cases v <;> simp only [baseV, Bool.false_eq_true] at hv
  cases w <;> simp only [baseV, Bool.false_eq_true] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
  exact ⟨_, _, _, _, rfl, rfl, rfl⟩

theorem fp_vals {T : Ty} (hT : fpTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    ∃ e s x y, v = .FPV e s x ∧ w = .FPV e s y := by
  cases T <;> simp only [fpTy, Bool.false_eq_true] at hT
  cases hv; cases hw; rename_i hv hw
  cases v <;> simp only [baseV, Bool.false_eq_true] at hv
  cases w <;> simp only [baseV, Bool.false_eq_true] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
  exact ⟨_, _, _, _, rfl, rfl⟩

/-- The quotients and remainders of bit-vectors. -/
theorem bv_div_ops (s : Bool) (k x y : Int) :
    (∃ r, arith_div (.BVV s k x) (.BVV s k y) = .Ok r) ∧
      (∃ r, arith_rem (.BVV s k x) (.BVV s k y) = .Ok r) ∧
      ∃ r, arith_mod (.BVV s k x) (.BVV s k y) = .Ok r := by
  simp only [arith_div, arith_rem, arith_mod, same_bv, decide_true, Bool.and_self, dite_true]
  refine ⟨?_, ?_, ?_⟩ <;> repeat' split
  all_goals exact ⟨_, rfl⟩

/-- The quotients by a literal other than zero. -/
theorem num_div {T : Ty} (hT : numTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w)
    (hn : NzV w) : ∃ r, arith_div v w = .Ok r := by
  cases T <;> simp only [numTy, Bool.false_eq_true] at hT <;> cases hv <;> cases hw <;>
    rename_i hv hw <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> cases w <;>
    simp only [baseV, Bool.false_eq_true] at hw <;> simp only [NzV] at hn
  · simp [arith_div, hn]
  · simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hv hw
    have := mul_ne_zero (ne_of_gt hv.1) hn
    simp [arith_div, real, this, hn]

theorem int_rem {T : Ty} (hT : ebeq .IntegerType T = true) {v w : Value} (hv : TCVA A P T v)
    (hw : TCVA A P T w) (hn : NzV w) :
    (∃ r, arith_rem v w = .Ok r) ∧ ∃ r, arith_mod v w = .Ok r := by
  obtain rfl := ebeq_sound hT
  cases hv; cases hw; rename_i hv hw
  cases v <;> simp only [baseV, Bool.false_eq_true] at hv
  cases w <;> simp only [baseV, Bool.false_eq_true] at hw
  simp only [NzV] at hn
  simp [arith_rem, arith_mod, hn]

/-- The value of a literal other than zero. -/
theorem nzLit_sem {e : Expr} (h : nzLit e = true) {m : Int} {env : Env} {v : Value}
    (hv : eval O P true m env e = .Ok v) : NzV v := by
  cases e <;> simp only [nzLit, Bool.false_eq_true, decide_eq_true_eq] at h
  case IntegerLiteral => rw [eval] at hv; cases hv; exact h
  case FractionLiteral n d =>
    obtain ⟨n', d', hr, -, hn⟩ := real_total n h.2
    rw [eval, hr] at hv; cases hv; exact hn h.1

/-- The value of an expression of `nzK` isn't zero. -/
theorem nzK_sem (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {tys : List TypeBinding}
    {Γ : List (Id × Ty)} {K : Known} {vs : List Binding} (hK : KnownV A O P tys K vs) {e : Expr}
    (hC : CtxVA A P Γ vs)
    (h : nzK Γ K (tcE (pCs P) (pSs P) GT σ Γ e) e = true) (hV : Val A O P GT σ tys Γ vs e) {m : Int} {v : Value}
    (he : eval O P true m (.Env tys vs) e = .Ok v) : NzV v := by
  unfold nzK at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact nzLit_sem h he
  obtain ⟨v', ⟨m', he'⟩, hv⟩ := hV
  have h1 := (hO.eval (le_max_left m m') _ _).ok he
  rw [(hO.eval (le_max_right m m') _ _).ok he'] at h1
  cases h1
  split at h
  · next hT =>
    have hv := hv _ hT
    cases hv; rename_i hv
    cases v <;> simp only [baseV, Bool.false_eq_true] at hv
    rename_i i _
    exact fun h0 => Known.nzNum_ok hO hK (fun _ _ _ _ _ h => by cases h) _ h he (numQ_int i) (fun h => by cases h)
      (by rw [h0]; rfl)
  · next hT =>
    have hv := hv _ hT
    cases hv; rename_i hv
    cases v <;> simp only [baseV, Bool.false_eq_true] at hv
    rename_i n d _
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hv
    refine fun h0 => Known.nzNum_ok hO hK (lowestTerms_ok fun x hx n d hl => ?_) _ h he (numQ_real hv.1)
      (fun _ n d h => by cases h; exact hv) (by rw [h0]; simp)
    have h1 := hC x _ _ hx hl
    rw [show erase .RealType = .RealType by simp [erase]] at h1
    cases h1; rename_i h1
    simpa only [baseV, value_in_range, Bool.and_eq_true, decide_eq_true_eq] using h1
  · cases h

/-- The values of a first-order type compare. -/
theorem cmp_fo (hO : EvalOk O P) {T : Ty} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (m : Int) : Cmp O P m (TCVA A P T) := fun _ _ hx hy =>
  value_eq_ok_fo hO.rest hT (tcv_valTy hx) (tcv_valTy hy)
end

theorem nth_get : ∀ {xs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < xs.length →
    ∃ v, nth xs i = .Ok v
  | [], _, _, h => by simp at h
  | x :: xs, i, h1, h => by
    rw [nth]
    split
    · exact ⟨_, rfl⟩
    · exact nth_get (by omega) (by simp only [List.length_cons] at h; omega)

theorem tcvl_length : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → Ts.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [tcvl_length t]

theorem select_field_any : ∀ {fs : List Param} {xs : List Value} {f : Id},
    (param_types fs).length = xs.length → (fs.any fun | .Param g _ => g == f) = true →
    ∃ v, select_field fs xs f = .Ok v
  | [], _, _, _, h => by simp at h
  | .Param g T :: fs, [], _, hl, _ => by simp [param_types] at hl
  | .Param g T :: fs, x :: xs, f, hl, h => by
    rw [select_field]
    by_cases hg : g = f
    · exact ⟨x, by simp [hg]⟩
    · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq, hg, false_or] at h
      obtain ⟨v, hv⟩ := select_field_any (xs := xs) (by simpa [param_types] using hl) h
      exact ⟨v, by simp only [hg, dite_false, hv]⟩

theorem tcvl_same {T : Ty} : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → (∀ A ∈ Ts, A = T) →
    ∀ x ∈ xs, TCVA A P T x
  | [], _, h, _, _, hm => by cases h; cases hm
  | A :: Ts, _, h, hA, x, hm => by
    cases h with
    | cons h hs =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hA A (.head _) ▸ h
      · exact tcvl_same hs (fun B hB => hA B (.tail _ hB)) x hm

/-- The keys and the values of the entries have values with the same fuel. -/
theorem pairs_up (hO : EvalOk O P) {env : Env} {K V : Ty} : ∀ {es : List ExprPair},
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v m, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
      ∃ v m, eval O P true m env c = .Ok v ∧ TCVA A P V v) →
    ∃ m, ∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
      ∃ v, eval O P true m env c = .Ok v ∧ TCVA A P V v
  | [], _ => ⟨0, fun _ _ h => by cases h⟩
  | .ExprPair a b :: es, h => by
    obtain ⟨⟨v, m, hm, hv⟩, w, k, hk, hw⟩ := h a b (.head _)
    obtain ⟨l, hl⟩ := pairs_up hO fun a b hm => h a b (.tail _ hm)
    refine ⟨max m (max k l), fun a' b' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with he | hm'
    · cases he
      exact ⟨⟨v, eval_up hO (by omega) hm, hv⟩, w, eval_up hO (by omega) hk, hw⟩
    · obtain ⟨⟨v, h1, h2⟩, w, h3, h4⟩ := hl a' b' hm'
      exact ⟨⟨v, eval_up hO (by omega) h1, h2⟩, w, eval_up hO (by omega) h3, h4⟩

theorem bag_entries_val {m : Int} {env : Env} {K : Ty} (hC : Cmp O P m (TCVA A P K)) :
    ∀ {es : List ExprPair},
      (∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
        ∃ v, eval O P true m env c = .Ok v ∧ TCVA A P .IntegerType v) →
      ∀ {acc : List BagEntry}, EltsOf (TCVA A P K) acc →
        ∃ ys, eval_bag_entries O P true m env acc es = .Ok ys
  | [], _, _, _ => ⟨_, by rw [eval_bag_entries]⟩
  | .ExprPair a b :: es, h, acc, ha => by
    obtain ⟨⟨v, h1, hv⟩, w, h2, hw⟩ := h a b (.head _)
    cases hw; rename_i hw
    cases w <;> simp only [baseV, Bool.false_eq_true] at hw
    rename_i c
    obtain ⟨zs, hz⟩ := bag_set_val hC hv (k := c) ha
    obtain ⟨ys, hy⟩ := bag_entries_val hC (fun a b hm => h a b (.tail _ hm))
      (all_bag_set_elems hz ha hv)
    exact ⟨ys, by rw [eval_bag_entries]; simp only [h1, eval_int, h2, hz, hy]⟩

theorem map_entries_val {m : Int} {env : Env} {K V : Ty} (hC : Cmp O P m (TCVA A P K)) :
    ∀ {es : List ExprPair},
      (∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
        ∃ v, eval O P true m env c = .Ok v ∧ TCVA A P V v) →
      ∀ {acc : List MapEntry}, KeysOf (TCVA A P K) acc →
        ∃ ys, eval_map_entries O P true m env acc es = .Ok ys
  | [], _, _, _ => ⟨_, by rw [eval_map_entries]⟩
  | .ExprPair a b :: es, h, acc, ha => by
    obtain ⟨⟨v, h1, hv⟩, w, h2, -⟩ := h a b (.head _)
    obtain ⟨zs, hz⟩ := map_put_val hC (v := w) hv ha
    obtain ⟨ys, hy⟩ := map_entries_val hC (fun a b hm => h a b (.tail _ hm))
      (all_map_put_kv (p := fun k _ => TCVA A P K k) hz ha hv)
    exact ⟨ys, by rw [eval_map_entries]; simp only [h1, h2, hz, hy]⟩

/-- The operand is one of `valKids`. -/
macro "kid_mem" : tactic => `(tactic| first
  | (simp [valKids]; done)
  | (simp only [valKids]; assumption)
  | (simp only [valKids, List.mem_flatMap]; exact ⟨_, by assumption, by simp⟩)
  | (simp only [valKids, List.mem_cons, List.mem_flatMap]; exact .inr ⟨_, by assumption, by simp⟩)
  | (simp only [valKids, List.mem_cons]; exact .inr (by assumption))
  | (simp only [valKids]; exact fun _ h => .tail _ h)
  | (simp only [valKids, List.mem_flatMap]; exact fun a h => ⟨_, h, by simp⟩))

theorem tysV_nil {vs : List Binding} : TysV O P [] vs :=
  ⟨fun h => absurd rfl h, fun _ _ h => by simp at h⟩

/-- `TysV` of the variables of `S` that `q` keeps, in an environment that gives them the same values. -/
theorem tysV_filter {S : List (Id × Ty)} {vs vs' : List Binding} (h : TysV O P S vs) {q : Id → Bool}
    (hl : ∀ x, q x = true → lookup_var vs' x = lookup_var vs x) :
    TysV O P (S.filter fun p => q p.1) vs' :=
  ⟨fun hne => h.1 fun h0 => hne (by simp [h0]), fun x T hx => by
    obtain ⟨h1, h2⟩ := lookup_filter_some hx
    rw [hl x h1]; exact h.2 x T h2⟩

/-- `TysV` of a variable bound to a value of its type, and the others of `S`. -/
theorem tysV_cons {S : List (Id × Ty)} {vs : List Binding} (h : TysV O P S vs) (hne : S ≠ [])
    {y : Id} {T : Ty} {w : Value} (hw : O.has_type P (.Env [] []) w T = true) :
    TysV O P ((y, T) :: S.filter (·.1 != y)) (.Binding y w :: vs) := by
  refine ⟨fun _ => h.1 hne, fun x U hx => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
    subst hx
    exact ⟨w, by simp [lookup_var], hw⟩
  · have hb : (x == y) = false := by simpa using hxy
    rw [List.lookup_cons, hb] at hx
    obtain ⟨-, h2⟩ := lookup_filter_some (q := fun z => z != y) hx
    obtain ⟨v, hv, ht⟩ := h.2 x U h2
    exact ⟨v, by simp [lookup_var, hxy, hv], ht⟩

/-- The values `xs` are of the types that `l` gives for the semantics. -/
def OptTys (O : Oracle) (P : Program) (l : List (Option Ty)) (xs : List Value) : Prop :=
  List.Forall₂ (fun o x => ∀ T, o = some T → O.has_type P (.Env [] []) x T = true) l xs

theorem allTys_ok : ∀ {l : List (Option Ty)} {Ts : List Ty} {xs : List Value}, allTys l Ts = true → OptTys O P l xs →
    List.Forall₂ (fun x T => O.has_type P (.Env [] []) x T = true) xs Ts
  | [], [], _, _, h => by cases h; exact .nil
  | some T :: l, U :: Ts, _, h, hx => by
    simp only [allTys, Bool.and_eq_true] at h
    obtain rfl := ebeq_sound h.1
    cases hx with
    | cons h1 h2 => exact .cons (h1 _ rfl) (allTys_ok h.2 h2)
  | none :: _, _, _, h, _ => by simp [allTys] at h
  | [], _ :: _, _, h, _ => by simp [allTys] at h
  | some _ :: _, [], _, h, _ => by simp [allTys] at h

/-- The types of `semArgs` are those of the values of the arguments. -/
theorem semArgs_ok (hO : EvalOk O P) {sh : Ty → Bool} {H : Expr → Option Ty} {env : Env}
    (hsh : ∀ {T : Ty} {v : Value}, sh T = true → TCVA A P T v → O.has_type P (.Env [] []) v T = true) :
    ∀ {es : List Expr} {As : List Ty} {xs : List Value} {m : Int},
      (∀ a ∈ es, ∀ T, H a = some T → ∃ v m, eval O P true m env a = .Ok v ∧ O.has_type P (.Env [] []) v T = true) →
      eval_list O P true m env es = .Ok xs → TCVLA A P As xs → OptTys O P (semArgs sh H es As) xs
  | [], _, xs, m, _, h, hx => by
    rw [eval_list] at h; cases h; exact .nil
  | a :: es, As, xs, m, hH, h, hx => by
    rw [eval_list] at h
    split at h
    rotate_left
    · cases h
    · cases h
    next v hv =>
    split at h
    rotate_left
    · cases h
    · cases h
    next ws hws =>
    cases h
    cases hx with
    | @cons T Ts _ _ h1 h2 =>
      refine .cons (fun U hU => ?_) (semArgs_ok hO hsh (fun a ha => hH a (.tail _ ha)) hws h2)
      split at hU
      · next hs => cases hU; exact hsh hs h1
      · obtain ⟨w, k, hw, hT⟩ := hH a (.head _) U hU
        have h1 := eval_up hO (le_max_left m k) hv
        rw [eval_up hO (le_max_right m k) hw] at h1
        cases h1; exact hT

/-- The parameters of `semPars` are bound to values of the types that it gives. -/
theorem semPars_ok : ∀ {ids : List Id} {l : List (Option Ty)} {xs : List Value} {bs : List Binding}, OptTys O P l xs →
    bind_all ids xs = .Ok bs → ∀ x T, (semPars ids l).lookup x = some T →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type P (.Env [] []) v T = true := by
  intro ids l xs bs hl hb x T h
  unfold semPars at h
  split at h
  rotate_left
  · simp at h
  next hnd =>
  induction ids generalizing l xs bs with
  | nil => simp at h
  | cons y ids ih =>
    cases hl with
    | nil => simp at h
    | @cons o v l xs hv hl =>
      simp only [bind_all] at hb
      split at hb
      rotate_left
      · cases hb
      · cases hb
      next bs' hbs =>
      cases hb
      obtain ⟨hy, hnd⟩ := List.nodup_cons.mp hnd
      have hz : ((ids.zip l).filterMap fun p => p.2.map (p.1, ·)).lookup y = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
        obtain ⟨T, -, rfl⟩ := Option.map_eq_some_iff.mp he
        have := (List.of_mem_zip (a := q.1) (b := q.2) hq).1
        simpa using fun h : y = q.1 => hy (h ▸ this)
      by_cases hxy : x = y
      · subst hxy
        cases o with
        | none => rw [List.zip_cons_cons, List.filterMap_cons_none (by rfl), hz] at h; cases h
        | some U =>
          rw [List.zip_cons_cons, List.filterMap_cons_some (b := (x, U)) (by rfl)] at h
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
          subst h
          exact ⟨v, by simp [lookup_var], hv _ rfl⟩
      · have hb : (x == y) = false := by simpa using hxy
        have h' : ((ids.zip l).filterMap fun p => p.2.map (p.1, ·)).lookup x = some T := by
          cases o with
          | none => rwa [List.zip_cons_cons, List.filterMap_cons_none (by rfl)] at h
          | some U =>
            rw [List.zip_cons_cons, List.filterMap_cons_some (b := (y, U)) (by rfl)] at h
            simpa only [List.lookup_cons, hb] using h
        obtain ⟨w, hw, hT⟩ := ih hl hbs hnd h'
        exact ⟨w, by simp [lookup_var, hxy, hw], hT⟩

theorem semPars_nil {ids : List Id} : semPars ids [] = [] := by simp [semPars]

theorem Known.semCall_ok {tys : List TypeBinding} {K : Known} {vs : List Binding} (h : KnownV A O P tys K vs)
    {g : Callee} {θ As : List Ty} {l : List (Option Ty)} {w : ValuedCall} (hw : K.semCall g θ As l = some w)
    {σ : List (Id × Ty)} (hag : TyAgree σ tys) {tps : List Ty} (hθ : erase_all (tps.map (esubst fun x => σ.lookup x)) = θ)
    {xs : List Value} (hx : TCVLA A P As xs) (hl : OptTys O P l xs) :
    ∃ n r, calledAt O P n g tps tys xs = .Ok r ∧ ∀ U, w.U = some U → O.has_type P (.Env [] []) r U = true := by
  have hm := List.mem_of_find?_eq_some hw
  have hc := List.find?_some hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hc
  exact h.calls w hm tps tys xs ((tyAgree_map hag tps).trans (hθ.trans (ebeqs_sound h1).symm))
    ((ebeqs_sound h2).symm ▸ hx.weak) (allTys_ok h3 hl)

/-- A call has the value of the body of the function. -/
theorem eval_call_body (hO : EvalOk O P) {f nm : Id} {tparams ids : List Id} {tps ptys : List Ty} {res : Ty} {b : Expr}
    (hg : lookup_fun (pFs P) f = .Ok (.FunDef nm tparams ids ptys res b)) {xs : List Value} {bs : List Binding}
    (hbs : bind_all ids xs = .Ok bs) {tys : List TypeBinding} {vs : List Binding} {es : List Expr} {m : Int}
    (hm : eval_list O P true m (.Env tys vs) es = .Ok xs) {k : Int} {r : Value}
    (hk : eval O P true k (.Env (bind_types tparams tps tys) bs) b = .Ok r) :
    ∃ m, eval O P true m (.Env tys vs) (.FunctionInvocation f tps es) = .Ok r := by
  refine ⟨max m (max k 0 + 1), ?_⟩
  rw [eval, up_list hO (le_max_left _ _) es hm]
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  simp only [pFs] at hg
  have hn : ¬ (max m (max k 0 + 1) ≤ 0) := by omega
  simp only [call, hn, hg, hbs, dite_false, env_types]
  exact eval_up hO (by omega) hk

/-- A function value that terminates, of a program of total functions, has a value at arguments of
the types of its parameters. -/
theorem terminates_apply (hO : O.Sound) (hTW : O.Answered) {env : Env} {f : Value} {As : List Ty}
    {vs : List Value} (hft : TotalFns P)
    (h : O.function_terminates P env f As = true) (hvs : O.have_types P env vs As = true) :
    ∃ n r, apply O P true n f vs = .Ok r := by
  (rw [(hTW.so hO).function_terminates] at h <;> try twf)
  obtain ⟨_, _, _, _, _, ft⟩ := P
  simp only [TotalFns] at hft
  subst hft
  simp only [decide_eq_true_eq] at h
  have := h vs
  simp only [hvs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  exact this

/-- A type that mentions no variable pairs with itself without pairing variables, in any
environment of types. -/
theorem pair_closedIn {n : Nat} {tys : List TypeBinding} {T : Ty} (h : closedIn n [] T = true) :
    pair_type tys tys [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Equivalent.fr_all (tys1 := tys) (tys2 := tys) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd (fv_closedIn n [] T h hf.2.2.1) (by simp)

/-- The type of a component of a tuple. -/
theorem nth_comp_typed {E : Env} : ∀ {xs : List Value} {Ts : List Ty} {i : Int} {T : Ty},
    List.Forall₂ (fun v T => O.has_type P E v T = true) xs Ts → 1 ≤ i →
    Ts[(i - 1).toNat]? = some T → ∃ v, nth xs i = .Ok v ∧ O.has_type P E v T = true
  | [], _, _, _, .nil, _, h => by simp at h
  | x :: xs, U :: Ts, i, T, .cons hx hxs, h1, h => by
    rw [nth]
    by_cases hi : i = 1
    · subst hi
      simp only [sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨x, by simp, hx⟩
    · have he : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
      rw [he, List.getElem?_cons_succ] at h
      obtain ⟨v, hv, ht⟩ := nth_comp_typed hxs (by omega) h
      exact ⟨v, by simp [hi, hv], ht⟩

/-- The field of the parameter `f` of fields of their types is of the type of the parameter, in an
environment of the same types. -/
theorem select_param_typed : ∀ {fs : List Param} {xs : List Value} {E : Env} {f : Id} {T : Ty},
    Inox.Lowered.ParamsTyped O P E xs fs → selParamTy fs f = some T →
    ∃ v E', select_field fs xs f = .Ok v ∧ env_types E' = env_types E ∧ O.has_type P E' v T = true
  | [], _, _, _, _, _, h => by simp [selParamTy] at h
  | .Param g U :: fs, [], E, f, T, h, _ => by simp [Inox.Lowered.ParamsTyped] at h
  | .Param g U :: fs, x :: xs, E, f, T, h, hf => by
    simp only [Inox.Lowered.ParamsTyped] at h
    simp only [selParamTy] at hf
    by_cases hg : g = f
    · simp only [hg, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact ⟨x, E, by simp [select_field, hg], rfl, h.1⟩
    · simp only [hg, ↓reduceIte] at hf
      obtain ⟨v, E', h1, h2, h3⟩ := select_param_typed h.2 hf
      exact ⟨v, E', by simp [select_field, hg, h1], by rw [h2]; cases E; rfl, h3⟩

/-- The value of a field is that of the constructor of the value. -/
theorem eval_select {m : Int} {env : Env} {a : Expr} {f : Id} {r v : Value}
    (h : eval O P true m env (.ADTSelector a f) = .Ok r) (ha : eval O P true m env a = .Ok v) :
    ∃ c vtps xs k s fs, v = .ADTV c vtps xs ∧ lookup_ctor (pCs P) c = .Ok (.Constructor k s fs) ∧
      select_field fs xs f = .Ok r := by
  obtain ⟨_, cs, _, _, _, _⟩ := P
  rw [eval, ha] at h
  simp only [pCs]
  cases v
  case ADTV c tps xs =>
    dsimp only at h
    cases hq : lookup_ctor cs c with
    | Ok q => rw [hq] at h; exact ⟨_, _, _, _, _, _, rfl, hq, h⟩
    | Stuck => rw [hq] at h; cases h
    | OutOfFuel => rw [hq] at h; cases h
  all_goals cases h

theorem select_param_none : ∀ {fs : List Param} {xs : List Value} {f : Id} {r : Value},
    selParamTy fs f = none → select_field fs xs f ≠ .Ok r
  | [], _, _, _, _ => by simp [select_field]
  | .Param _ _ :: _, [], _, _, _ => by simp [select_field]
  | .Param g U :: fs, x :: xs, f, r, h => by
    by_cases hg : g = f
    · simp [selParamTy, hg] at h
    · simp only [selParamTy, hg, ↓reduceIte] at h
      simpa [select_field, hg] using select_param_none h

/-- The field `f` of a value of a datatype, where it has one, is of the type of `semFieldTy`. -/
theorem semFieldTy_sound (hO : O.Sound) (hTW : O.TypingWF P) {s f : Id} {As : List Ty} {T : Ty} {v : Value}
    (h : semFieldTy (pCs P) (pSs P) s As f = some T)
    (hv : O.has_type P (.Env [] []) v (.ADTType s As) = true) {r : Value}
    (hr : ∃ c vtps xs k s' fs, v = .ADTV c vtps xs ∧ lookup_ctor (pCs P) c = .Ok (.Constructor k s' fs) ∧
      select_field fs xs f = .Ok r) : O.has_type P (.Env [] []) r T = true := by
  obtain ⟨c1, vtps1, xs1, k1, s1, fs1, rfl, hc1, hr1⟩ := hr
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [pCs, pSs] at h hc1
  obtain ⟨c, vtps, xs, c0, fs, s0, tps, inv, eq, he, hc, hs, -, hp, -⟩ :=
    (Inox.Lowered.has_type_adt hO hTW.toAnswered).mp hv
  cases he
  rw [hc] at hc1
  cases hc1
  unfold semFieldTy at h
  rw [hs] at h
  dsimp only at h
  split at h
  · next F hF =>
    split at h
    · next hb =>
      cases h
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      have hf := List.all_eq_true.mp h1 _ (lookup_ctor_mem' hc)
      simp only [bne_self_eq_false, Bool.false_or] at hf
      split at hf
      · next G hG =>
        obtain rfl := ebeq_sound hf
        obtain ⟨r, E', hr, hE, ht⟩ := select_param_typed hp hG
        obtain ⟨tys', w⟩ := E'
        simp only [env_types] at hE
        subst hE
        rw [hr] at hr1
        cases hr1
        rw [← ht]
        exact (Inox.TypeSubst.has_type_dsubst_closed hTW.toAnswered
          (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tps As fun U hU => pair_closedIn (List.all_eq_true.mp h2 U hU))
          w [] r G (pair_closedIn h3)).symm
      · next hG => exact absurd hr1 (select_param_none hG)
    · cases h
  · cases h

/-- Values of the types of the fields `fs` at the type arguments are of these types where the type parameters are bound
to the arguments. -/
theorem paramsTyped_dsubst (hTW : O.Answered) {σ : Id → Option Ty} {tenv : List TypeBinding}
    (hE : Inox.TypeSubst.ERc σ tenv) : ∀ (fs : List Param) (w : List Binding) {xs : List Value},
      (param_types fs).all (closedIn 1000 []) = true →
      List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) xs
        ((param_types fs).map (Inox.TypeSubst.dsubst σ)) →
      Inox.Lowered.ParamsTyped O P (.Env tenv w) xs fs
  | [], _, _, _, h => by
    simp only [param_types, List.map_nil] at h
    cases h
    simp [Inox.Lowered.ParamsTyped]
  | .Param x T :: fs, w, _, hc, h => by
    simp only [param_types, List.map_cons] at h
    simp only [param_types, List.all_cons, Bool.and_eq_true] at hc
    cases h with
    | cons h1 h2 =>
      refine ⟨?_, paramsTyped_dsubst hTW hE fs (.Binding x _ :: w) hc.2 h2⟩
      rw [← h1]
      exact Inox.TypeSubst.has_type_dsubst_closed hTW hE w [] _ T (pair_closedIn hc.1)

/-- The value of a constructor at values of the types of `semCtorTys` is of its sort. -/
theorem semCtorTys_sound (hO : O.Sound) (hTW : O.TypingWF P) {c s : Id} {As Ts : List Ty}
    (h : semCtorTys (pCs P) (pSs P) c As = some (s, Ts)) {xs : List Value}
    (hx : List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) xs Ts) (fuel : Int) (tys : List TypeBinding)
    (vs : List Binding) : ∃ v, construct O P true fuel (.Env tys vs) c As xs = .Ok v ∧
      O.has_type P (.Env [] []) v (.ADTType s As) = true := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [pCs, pSs, semCtorTys] at h
  split at h
  · next k s' fs hk =>
    split at h
    · next s0 tps e hs =>
      split at h
      · next hb =>
        cases h
        simp only [Bool.and_eq_true] at hb
        obtain ⟨⟨h1, h2⟩, h3⟩ := hb
        refine ⟨.ADTV c (erase_all As) xs, ?_, ?_⟩
        · simp only [construct, hk, hs, Inox.Local.resolve_all_ground hO _ h1]
        · refine (Inox.Lowered.has_type_adt hO hTW.toAnswered).mpr
            ⟨c, erase_all As, xs, k, fs, s0, tps, none, e, rfl, hk, hs, ?_, ?_, by simp⟩
          · rw [Inox.Local.resolve_all_ground hO _ h1]
          · exact paramsTyped_dsubst hTW.toAnswered
              (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tps As fun U hU => pair_closedIn (List.all_eq_true.mp h2 U hU))
              fs [] h3 hx
      · cases h
    · cases h
  · cases h

/-- `tcva_eval_at`, with instances of `GTSub`. -/
theorem tcva_eval_sub [EvalAdmits A P] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P) (n : Int)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ Γ0 : List (Id × Ty)} {e : Expr}
    {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T)
    (hL : LamsAt A P GT σ Γ0 tys vs0 Γ e) (hRt : Rooted Γ0 vs0 Γ vs) (hV : CtxVA A P Γ vs)
    (hB : CtxBound Γ vs e) (hag : TyAgree σ tys) (v : Value)
    (hv : eval O P true n (.Env tys vs) e = .Ok v) : TCVA A P (erase T) v := by
  obtain ⟨GT', h, hA⟩ := hGT
  exact tcva_eval_at hO hM n GT' h σ Γ e T tys vs Γ0 vs0 (tcE_mono hA _ _ _ hT) (hL.up hA hT) hRt hV hB hag v hv

/-- `tcv_eval`, with instances of `GTSub`. -/
theorem tcv_eval_sub (hO : O.SoundRest) (hM : CallMono O P) (n : Int)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} {tys : List TypeBinding} {vs : List Binding} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T)
    (hV : CtxW O P Γ vs) (hB : CtxBound Γ vs e) (hag : TyAgree σ tys) {v : Value}
    (hv : eval O P true n (.Env tys vs) e = .Ok v) : TCW O P (erase T) v := by
  obtain ⟨GT', h, hA⟩ := hGT
  exact tcv_eval hO hM n GT' h σ Γ e T tys vs (tcE_mono hA _ _ _ hT) hV hB hag v hv

theorem hasTyE_ne {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {n : Nat} {σ S Γ : List (Id × Ty)} {F : Known} {e : Expr} {T : Ty}
    (h : hasTyE fs cs ss GT n σ S F Γ e = some T) : S ≠ [] := by
  rintro rfl
  cases n
  · simp [hasTyE] at h
  · cases e <;> simp [hasTyE] at h

/-- The construction of `ctorLinT` has a value. -/
theorem ctorLinT_ok [EvalAdmits A P] [CollsOk A O P] (hO : EvalOk O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ Γ0 : List (Id × Ty)} {tys : List TypeBinding}
    {vs vs0 : List Binding} {F : Known} {pos : Bool} {sem : Expr → Option Ty}
    (hpos : pos = true → ∀ T t xs, A (.BagType T) (.BagV t xs) → ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k)
    (hsem : ∀ a T, sem a = some T → LamsAt A P GT σ Γ0 tys vs0 Γ a → CtxBound Γ vs a → O.Sound ∧ O.TypingWF P ∧
      ∃ v m, eval O P true m (.Env tys vs) a = .Ok v ∧ O.has_type P (.Env [] []) v T = true)
    {c : Id} {tps : List Ty} {es : List Expr}
    (h : ctorLinT (pFs P) (pCs P) (pSs P) GT pos sem σ F Γ c es = true) (hag : TyAgree σ tys)
    (hL : LamsAt A P GT σ Γ0 tys vs0 Γ (.ADT c tps es)) (hRt : Rooted Γ0 vs0 Γ vs) (hV : CtxVA A P Γ vs)
    (hB : CtxBound Γ vs (.ADT c tps es)) (hF : KnownV A O P tys F vs) (hes : ∀ a ∈ es, Val A O P GT σ tys Γ vs a)
    {m : Int} {xs : List Value} (hm : eval_list O P true m (.Env tys vs) es = .Ok xs) :
    ∃ v j, eval O P true j (.Env tys vs) (.ADT c tps es) = .Ok v := by
  have hlit : ∀ n, Val A O P GT σ tys Γ vs (.IntegerLiteral n) := fun n =>
    ⟨.IntV n, ⟨0, by rw [eval]⟩, fun T hT => by simp only [tcE] at hT; cases hT; exact .base rfl⟩
  have hkid : ∀ a ∈ es, a ∈ valKids (.ADT c tps es) := fun a ha => by simpa [valKids] using ha
  let Q : Expr → Prop := fun e => LamsAt A P GT σ Γ0 tys vs0 Γ e ∧ ∀ x, occurs_free x e = true → occurs_free x (.ADT c tps es) = true
  have hQ : ∀ e, Q e → ∀ a ∈ valKids e, Q a := fun e he a ha =>
    ⟨he.1.kid ha, fun x hx => he.2 x (occurs_kid ha hx)⟩
  -- the value of a bag is of positive multiplicities
  have hbag : ∀ {b : Expr} {T : Ty} {t : Ty} {ys : List BagEntry}, pos = true → TCVA A P (.BagType T) (.BagV t ys) →
      ∀ x k, BagEntry.BagEntry x k ∈ ys → 0 < k := by
    intro b T t ys hp hv
    obtain ⟨t', ys', he, -, -, ha⟩ := tcva_bag hv
    cases he
    exact hpos hp _ _ _ ha
  have hev : ∀ {x b : Expr}, (pos && (match tcE (pCs P) (pSs P) GT σ Γ b with | some (.BagType _) => true | _ => false) ||
        (match sem b with | some (.BagType _) => true | _ => false)) = true →
      LamsAt A P GT σ Γ0 tys vs0 Γ b → CtxBound Γ vs b →
      ∀ j n, eval O P true j (.Env tys vs) (.MultiplicityInBag x b) = .Ok (.IntV n) → 0 ≤ n := by
    intro x b hp hLb hBb j n hj
    obtain ⟨v, t, ys, k, -, h2, h3, h4⟩ := eval_mult hj
    cases h4
    rcases Bool.or_eq_true _ _ ▸ hp with hp | hp
    · simp only [Bool.and_eq_true] at hp
      obtain ⟨hp, hb⟩ := hp
      split at hb
      swap
      · cases hb
      next T hT =>
      have := tcva_eval_sub hO.rest hO.call j hGT hT hLb hRt hV hBb hag _ h2
      exact bag_get_nonneg hO.rest (hbag (b := b) (T := erase T) hp (by simpa [erase] using this)) h3
    · split at hp
      swap
      · cases hp
      next T hT =>
      obtain ⟨hS, hTW, v', m', e1, ht⟩ := hsem b _ hT hLb hBb
      cases eval_same hO e1 h2
      exact bag_get_nonneg hO.rest (bagTyped_pos hS hTW ht) h3
  have hF' := knownV_withTrues hF (l := (es.flatMap (selBases 20)).flatMap fun a => match sem a with
      | some T => invTrues (pFs P) (pSs P) T a
      | none => []) (by
    intro p hp
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    have hq := selBases_ok hQ 20 (e := e) ⟨hL.kid (hkid e he), fun x hx => occurs_kid (hkid e he) hx⟩ a ha
    split at hp
    · next T hT =>
      obtain ⟨hS, hTW, v, m, hm, ht⟩ := hsem a T hT hq.1 (fun x hx => hB x (hq.2 x hx))
      exact invTrues_ok hS hO hTW ht hm p hp
    · cases hp)
  obtain ⟨j, hj⟩ := construct_lin hO hF' (intCtx_of hV) h hm
    (fun a ha hi v hv => by
      obtain ⟨w, ⟨j, hj⟩, hw⟩ := hes a ha
      cases eval_same hO hv hj
      cases hT : tcE (pCs P) (pSs P) GT σ Γ a with
      | none => simp [hT, isTy] at hi
      | some T =>
        rw [hT] at hi
        have hT' : .IntegerType = T := by exact (ebeq_sound hi).symm
        subst hT'
        cases hw _ hT with
        | base h => cases v <;> simp_all [baseV])
    (fun a ha n hn t ht => by
      refine ⟨(linOf_ok hO a hn).1 t ht, fun x b he hp j k hj => ?_⟩
      have hq := linOf_atoms hQ a ⟨hL.kid (hkid a ha), fun x hx => occurs_kid (hkid a ha) hx⟩ t ht
      rw [he] at hq hj
      have hqb := hQ _ hq b (by simp [valKids])
      exact hev hp hqb.1 (fun x hx => hB x (hqb.2 x hx)) j k hj)
    (fun a b hab ha hb => by
      rcases hb with ⟨n, rfl⟩ | hb
      · simp [tcE, collArg] at hab
      have hlb : LamsAt A P GT σ Γ0 tys vs0 Γ b ∧ CtxBound Γ vs b :=
        ⟨hL.kid (hkid b hb), fun x hx => hB x (occurs_kid (hkid b hb) hx)⟩
      have va : Val A O P GT σ tys Γ vs a := ha.elim (fun ⟨n, h⟩ => h ▸ hlit n) (hes a)
      have vb : Val A O P GT σ tys Γ vs b := hes b hb
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hab
      obtain ⟨⟨R, hR⟩, hc⟩ := hab
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := va
      obtain ⟨w, ⟨k, hk⟩, hw⟩ := vb
      replace hv := hv _ ha
      replace hw := hw _ hb
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hw
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hv hx
      have he := mult_eval (upTo hO hm (le_max_left m k)) (upTo hO hk (le_max_right m k)) hj
      refine ⟨⟨_, _, he⟩, fun x b' hx hp i n hi => ?_⟩
      cases hx
      exact hev hp hlb.1 hlb.2 i n hi)
    tps (.Env tys vs)
  refine ⟨.ADTV c (erase_all (O.resolve_all (env_types (.Env tys vs)) tps)) xs, max m j, ?_⟩
  rw [eval]
  simp only [(up_list hO (le_max_left m j) es hm)]
  exact hj _ (le_max_right m j)

/-- `EvalLams.apply`, with instances of `GTSub`. -/
theorem lamsAt_apply [EvalAdmits A P] {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding} {U : Ty}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hB : CtxBound Γ vs (.Lambda ps b)) (hV : CtxVA A P Γ vs) (hag : TyAgree σ tys)
    (ha : CloAsk A (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs))) :
    LamsAt A P GT σ Γ tys vs ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b := by
  obtain ⟨GT', h, hA⟩ := hGT
  exact (EvalLams.apply h (tcE_mono hA _ _ _ hb) hB hV hag ha).down hA

/-- The types of type parameters and these without refinements agree. -/
theorem substAgree_zip (tparams : List Id) (θ : List Ty) :
    SubstAgree (tparams.zip (erase_all θ)) (tparams.zip θ) := fun T => by
  have h := tyAgree_bind (σ := []) (tenv := []) tyAgree_nil tparams θ
  have he : erase_all (θ.map (esubst fun y => ([] : List (Id × Ty)).lookup y)) = erase_all θ := by
    rw [List.map_congr_left fun T _ => esubst_nil T, erase_all_map_erase]
  rw [he] at h
  exact (tyAgree_erase (tyAgree_zip_erase h) T).symm.trans (tyAgree_erase h T)

/-- The lambdas that the evaluation of an expression comes to are those with types of the type parameters that agree. -/
theorem lamIn_subst {GT : List (Callee × List Ty × List Ty × Ty)} {σ σ' Γ Δ : List (Id × Ty)} (hσ : SubstAgree σ σ')
    {e : Expr} {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) : LamIn P GT σ' Γ e Δ ps b := by
  induction h with
  | lam => exact .lam
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letV ha _ ih => exact .letV (tcE_mono_of (instAgree_refl GT) hσ _ (ctxAgree_refl _) _ ha) ih

/-- The assumptions that the evaluation of an expression comes to are those with types of the type parameters that
agree. -/
theorem asmOf_subst {GT : List (Callee × List Ty × List Ty × Ty)} {σ σ' Γ Δ : List (Id × Ty)} (hσ : SubstAgree σ σ')
    {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) : AsmOf P GT σ' Γ e Δ p := by
  induction h with
  | here => exact .here
  | kid ha _ ih => exact .kid ha ih
  | letA _ ih => exact .letA ih
  | letV ha _ ih => exact .letV (tcE_mono_of (instAgree_refl GT) hσ _ (ctxAgree_refl _) _ ha) ih
  | lam _ ih => exact .lam (by rwa [← hσ.all] at ih)

/-- `LamsOk` with types of the type parameters that agree. -/
theorem lamsOk_subst {GT : List (Callee × List Ty × List Ty × Ty)} {σ σ' Γ : List (Id × Ty)} (hσ : SubstAgree σ σ')
    (hn : σ' = [] → σ = []) {e : Expr} (h : LamsOk A P GT σ' Γ e) : LamsOk A P GT σ Γ e := by
  refine ⟨?_, fun Δ p hp => h.asms Δ p (asmOf_subst hσ hp)⟩
  intro Δ ps b hm U hU tys vs hag hty hB hV
  have hc := tcE_mono_of (instAgree_refl GT) hσ _ (ctxAgree_refl _) _ hU
  rw [← hσ.all] at hc ⊢
  exact h.lams Δ ps b (lamIn_subst hσ hm) U hc tys vs (fun x => (hag x).trans (hσ _).symm)
    ⟨fun hz => hty.1 (hn hz), hty.2⟩ hB hV

/-- `EvalLams.call`, with instances of `GTSub`: the type arguments, which are as many as the type parameters, are of
declared types. -/
theorem lamsOk_call [EvalAdmits A P] {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {g nm : Id} {tparams ids : List Id} {tps Ts pts : List Ty} {U r : Ty} {b : Expr}
    (hf : findK GT (.DefinedFun g) tps = some (Ts, U))
    (hg : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r b)) :
    (∀ {tys : List TypeBinding} {tps0 : List Ty}, erase_all (Intended.resolveA tys tps0) = tps →
      TysOk P (tparams.zip tps) (bind_types tparams tps0 tys)) ∧
      LamsOk A P GT (tparams.zip tps) (ids.zip Ts) b := by
  obtain ⟨GT', h, hA, he⟩ := hGT.erased
  obtain ⟨Ts', U', hf', hT, -⟩ := hA _ _ _ _ hf
  obtain ⟨q, hq, h1, h3, h2⟩ := findK_some hf'
  obtain ⟨_, _, _, _, _, _, hl, -, ⟨-, -, hd, hlt⟩, -⟩ := h.fn hq h1
  cases hg.symm.trans hl
  have := EvalLams.call (A := A) h q hq _ h1 _ _ _ _ _ _ hg
  have hq2 : q.2.2.1 = erase_all Ts := by rw [← he q hq, h2]; exact hT
  rw [hq2] at this
  have hn : tparams.zip q.2.1 = [] ↔ tparams.zip tps = [] := by
    rw [List.zip_eq_nil_iff, List.zip_eq_nil_iff, ← List.length_eq_zero_iff (l := q.2.1),
      ← List.length_eq_zero_iff (l := tps), ← h3, erase_all_len]
  refine ⟨fun hr => ?_, lamsOk_subst (h3 ▸ substAgree_zip _ _) hn.1 (LamsOk.of_erased hA ?_)⟩
  · have := tysOk_bind (P := P) hlt (hr.trans h3.symm) hd
    exact ⟨fun hz => this.1 (hn.2 hz), this.2⟩
  · rw [zip_map_erase]
    exact this

theorem callInterp_up (hO : EvalOk O P) {m k : Int} {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {xs : List Value} {v : Value} (hm : m ≤ k) (h : callInterp O P true m f tps tenv xs = .Ok v) :
    callInterp O P true k f tps tenv xs = .Ok v := by
  obtain ⟨_, _, _, is, _, _⟩ := P
  unfold callInterp at h ⊢
  split at h
  · cases h
  next hn =>
  rw [dite_eq_right (show ¬ k ≤ 0 by omega)]
  dsimp only at h ⊢
  split at h
  · next hl =>
    split at h
    · next hb => exact eval_up hO (by omega) h
    all_goals cases h
  all_goals cases h

/-- The parameters of a function bound to values of the types of the arguments, for its body. -/
theorem callArgsCtx {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {es : List Expr} {As : List Ty}
    (hAs : tcL (pCs P) (pSs P) GT σ Γ es = some As) {xs : List Value} (hx : TCVLA A P As xs) {ids : List Id}
    (hl : ids.length = As.length) {bs : List Binding} (hbs : bind_all ids xs = .Ok bs) {b : Expr} :
    CtxVA (.none O) P (ids.zip As) bs ∧ CtxBound (ids.zip As) bs b := by
  have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
  constructor
  · have := ctxV_bind (A := .none O) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := As)
      (by rw [tcL_erased' hAs]; exact hx.weak) hbs
    rwa [List.append_nil, hap] at this
  · have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by
      simp [ibVarTy, lookup_var]
    rwa [List.append_nil, hap] at this

set_option maxHeartbeats 1600000 in
mutual
/-- An expression of `valuedS` has a value, where the type parameters of `σ` are bound as in `tys`,
and the closures that its evaluation makes are as `A` asks. -/
theorem valuedS_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (S : List (Id × Ty)) (F : Known) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ e = true → LamsAt A P GT σ Γ0 tys vs0 Γ e →
      Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
      CtxBound Γ vs e → KnownV A O P tys F vs → TysV O P S vs → Val A O P GT σ tys Γ vs e
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [valuedS] at h
  | n + 1, A, _, _, σ, tys, hag, hTI, S, F, Γ, e, vs, Γ0, vs0, h, hL, hRt, hV, hB, hF, hS => by
    -- it has a value, whose type is that of the expression
    suffices hv : ∃ v m, eval O P true m (.Env tys vs) e = .Ok v by
      obtain ⟨v, m, hm⟩ := hv
      refine ⟨v, ⟨m, hm⟩, fun T hT => ?_⟩
      have := tcva_eval_sub hO.rest hO.call m hGT hT hL hRt hV hB hag v hm
      rwa [tcE_erased' hT] at this
    have hsem : S ≠ [] → ∀ {l : List Expr} {As : List Ty} {xs : List Value} {m : Int}, (∀ a ∈ l, a ∈ valKids e) →
        eval_list O P true m (.Env tys vs) l = .Ok xs → TCVLA A P As xs →
        OptTys O P (semArgs (shTy (pSs P) (shSorts (pCs P) (pSs P)) true fun _ => true)
          (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) l As) xs := fun hne _ _ _ _ hl h hx =>
      semArgs_ok hO (fun {T v} hT hv => (has_type_sh (hS.1 hne).1 (hS.1 hne).2.1 (hS.1 hne).2.1 _ T v []
          (Nat.lt_succ_self _) hT).mpr (tcv_valTy hv))
        (fun a ha T hT => hasTyE_sound hO hGT n hag hTI S F Γ a vs hT (hL.kid (hl a ha))
          hRt hV (fun x hx => hB x (occurs_kid (hl a ha) hx)) hF hS) h hx
    have IH : ∀ {a : Expr}, valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → Val A O P GT σ tys Γ vs a :=
      fun ha hs hk => valuedS_sound hO hGT n hag hTI S F Γ _ vs ha (hL.kid hk) hRt hV (fun x hx => hB x (hs x hx)) hF hS
    have IHL : ∀ {es : List Expr}, es.all (valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = true →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        (_ : ∀ a ∈ es, a ∈ valKids e := by kid_mem) →
        ∀ a ∈ es, Val A O P GT σ tys Γ vs a := fun ha hs hk a hm =>
      IH (List.all_eq_true.mp ha a hm) (fun x hx => hs x (occurs_free_exprs_of_mem hx hm)) (hk a hm)
    have two : ∀ {f : Ty → Bool} {a b : Expr},
        (bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ b) &&
          valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a && valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ b) = true →
        (∀ x, occurs_free x a = true ∨ occurs_free x b = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → (_ : b ∈ valKids e := by kid_mem) →
        ∃ T v w, f T = true ∧ TCVA A P T v ∧ TCVA A P T w ∧ ∃ m,
          eval O P true m (.Env tys vs) a = .Ok v ∧ eval O P true m (.Env tys vs) b = .Ok w := by
      intro f a b h hs ka kb
      simp only [Bool.and_eq_true] at h
      exact val_two hO h.1.1 (IH h.1.2 (fun x hx => hs x (.inl hx)) ka)
        (IH h.2 (fun x hx => hs x (.inr hx)) kb)
    have one : ∀ {f : Ty → Bool} {a : Expr},
        (bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ a) &&
          valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a) = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) →
        ∃ T v, f T = true ∧ TCVA A P T v ∧ ∃ m, eval O P true m (.Env tys vs) a = .Ok v := by
      intro f a h hs ka
      obtain ⟨T, v, _, hT, hv, _, m, h1, _⟩ := two (a := a) (b := a) (by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h, h.2⟩) (fun x hx => hs x (hx.elim id id)) ka ka
      exact ⟨T, v, hT, hv, m, h1⟩
    have typed : ∀ {a : Expr} {T : Ty}, tcE (pCs P) (pSs P) GT σ Γ a = some T →
        valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) →
        ∃ v m, eval O P true m (.Env tys vs) a = .Ok v ∧ TCVA A P T v := by
      intro a T hT ha hs ka
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH ha hs ka
      exact ⟨v, m, hm, hv T hT⟩
    have up := fun {m k : Int} {a : Expr} {v : Value} (hm : m ≤ k) =>
      eval_up (P := P) (env := .Env tys vs) (e := a) (v := v) hO hm
    -- the same where more is known
    have IH' : ∀ {K : Known} {a : Expr}, KnownV A O P tys K vs →
        valuedS (pFs P) (pCs P) (pSs P) GT n σ S K Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → Val A O P GT σ tys Γ vs a :=
      fun hK ha hs hk => valuedS_sound hO hGT n hag hTI S _ Γ _ vs ha (hL.kid hk) hRt hV
        (fun x hx => hB x (hs x hx)) hK hS
    cases hk : F.hasVal e
    rotate_left
    · exact Known.hasVal_ok hF hk
    unfold valuedS at h
    simp only [hk, Bool.false_or] at h
    cases e <;> simp only [Bool.false_eq_true] at h
    case Variable x =>
      obtain ⟨a, ha⟩ := (hB x (by simp [occurs_free])).1 h
      exact ⟨a, 0, by simp [eval, env_vars, ha]⟩
    case IntegerLiteral | BooleanLiteral | UnitLiteral | CharLiteral | StringLiteral | BVLiteral
        | FPLiteral | Lambda | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
        | RoundTowardNegative | RoundTowardZero => exact ⟨_, 0, by rw [eval]⟩
    case FractionLiteral p d =>
      have hd : d ≠ 0 := by simpa using h
      exact ⟨_, 0, by rw [eval, real, dite_eq_right hd]⟩
    case Let y v b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      split at h
      rotate_left
      · cases h
      next T hT =>
      obtain ⟨w, ⟨m, hm⟩, hw⟩ := valuedS_sound hO hGT n hag hTI S F Γ v vs hv
        hL.letA hRt hV (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
      have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound hO hGT n hag hTI _ _ _ b (.Binding y w :: vs) h
        (hL.letV hT) (hRt.cons y T w)
        (ctxV_cons hV y (by rw [tcE_erased' hT]; exact hw T hT))
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (knownV_keep hF fun x hx => by
              have hxy : x ≠ y := by simpa using hx
              simp [lookup_var, hxy])
        (by
          unfold letS
          split
          · next U hU =>
            obtain ⟨w', m', hm', hw'⟩ := hasTyE_sound hO hGT n hag hTI S F Γ v vs hU
              hL.letA hRt hV (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
            have h1 := eval_up hO (le_max_left m m') hm
            rw [eval_up hO (le_max_right m m') hm'] at h1
            cases h1
            refine tysV_cons hS (fun h0 => ?_) hw'
            subst h0
            cases n <;> simp [hasTyE] at hU
          · exact tysV_filter (q := fun x => x != y) hS fun x hx => by
              have hxy : x ≠ y := by simpa using hx
              simp [lookup_var, hxy])
      refine ⟨r, max m k, ?_⟩
      rw [eval, eval_up hO (le_max_left m k) hm]
      exact eval_up hO (le_max_right m k) hk
    case IfExpr c t f =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨b, m, hm⟩ := val_bool hc (IH h1 fun x hx => by simp [occurs_free, hx])
      cases b
      · obtain ⟨w, ⟨l, hl⟩, -⟩ := IH' (knownV_assume hF hm) h3 fun x hx => by simp [occurs_free, hx]
        refine ⟨w, max m l, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
        exact eval_up hO (le_max_right m l) hl
      · obtain ⟨v, ⟨k, hk⟩, -⟩ := IH' (knownV_assume hF hm) h2 fun x hx => by simp [occurs_free, hx]
        refine ⟨v, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
        exact eval_up hO (le_max_right m k) hk
    case And es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV A O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun F a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a) true K l = true →
          ∃ v m, eval_and O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_and]⟩
        | cons a l ih =>
          intro K hK hl h
          simp only [inTurn, Bool.and_eq_true] at h
          have ha := hl a (.head _)
          obtain ⟨b, m, hm⟩ := val_bool h.1.1 (IH' hK h.1.2 fun x hx => by
            simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
          cases b
          · exact ⟨.BoolV false, m, by rw [eval_and]; simp [eval_bool, hm]⟩
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h.2
            refine ⟨v, max m k, ?_⟩
            rw [eval_and]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
            exact (up_and hO (le_max_right m k) l) hk
      obtain ⟨v, m, hm⟩ := H es F hF (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    case Or es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV A O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun F a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a) false K l = true →
          ∃ v m, eval_or O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_or]⟩
        | cons a l ih =>
          intro K hK hl h
          simp only [inTurn, Bool.and_eq_true] at h
          have ha := hl a (.head _)
          obtain ⟨b, m, hm⟩ := val_bool h.1.1 (IH' hK h.1.2 fun x hx => by
            simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
          cases b
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h.2
            refine ⟨v, max m k, ?_⟩
            rw [eval_or]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, Bool.false_eq_true, dite_false]
            exact (up_or hO (le_max_right m k) l) hk
          · exact ⟨.BoolV true, m, by rw [eval_or]; simp [eval_bool, hm]⟩
      obtain ⟨v, m, hm⟩ := H es F hF (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    case Implies a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
      obtain ⟨c, m, hm⟩ := val_bool ha (IH h1 fun x hx => by simp [occurs_free, hx])
      cases c
      · exact ⟨_, m, by rw [eval]; simp [eval_bool, hm]; rfl⟩
      · obtain ⟨d, k, hk⟩ := val_bool hb (IH' (knownV_assume hF hm) h2 fun x hx => by
          simp [occurs_free, hx])
        refine ⟨.BoolV d, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk,
          dite_true]
    case Not a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_bool h.1 (IH h.2 fun x hx => by simp [occurs_free, hx])
      exact ⟨_, m, by rw [eval]; simp only [eval_bool, hm]; rfl⟩
    case Equals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, this⟩ := value_eq_ok_fo (n := m) hO.rest hT (tcv_valTy hv) (tcv_valTy hw)
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, this]; rfl⟩
    case Plus a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case Minus a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case Times a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.2.1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case UMinus a =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two (a := a) (b := a) (by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h, h.2⟩) fun x hx => by
          simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.2.2
      exact ⟨r, m, by rw [eval]; simp only [h1, hr]⟩
    case Division a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := numTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := num_div hT hv hw (nzK_sem hO hF hV hn (IH h2 fun x hx => by simp [occurs_free, hx]) e2)
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case Remainder a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).2.1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := ebeq .IntegerType) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := (int_rem hT hv hw (nzK_sem hO hF hV hn (IH h2 fun x hx => by simp [occurs_free, hx]) e2)).1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case Modulo a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).2.2
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := ebeq .IntegerType) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := (int_rem hT hv hw (nzK_sem hO hF hV hn (IH h2 fun x hx => by simp [occurs_free, hx]) e2)).2
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b
        | BVLShiftRight a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
      exact ⟨_, m, by
        rw [eval]
        simp only [e1, e2, bv_binary, same_bv, decide_true, Bool.and_self, dite_true]
        rfl⟩
    case BVNot a | BVNarrowingCast a _ | BVWideningCast a _ | BVToInt a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨s, k, x, y, rfl, -, -⟩ := bv_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1, bv_cast]; rfl⟩
    case BVUnsignedToSigned a | BVSignedToUnsigned a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      have hb : bvTy T = true := by clear * - hT; cases T <;> simp [bvTy] at hT ⊢
      obtain ⟨s, k, x, y, rfl, -, rfl⟩ := bv_vals hb hv hv
      cases s <;> simp at hT
      exact ⟨_, m, by rw [eval]; simp only [e1]; rfl⟩
    case IntToBV w s a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_int h.1 (IH h.2 fun x hx => by simpa [occurs_free] using hx)
      exact ⟨_, m, by rw [eval]; simp only [eval_int, hm]; rfl⟩
    case FPAdd r a b | FPSub r a b | FPMul r a b | FPDiv r a b =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      exact ⟨_, max k m, by
        rw [eval]
        simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1, up (le_max_right k m) e2,
          fp_binary, and_self, dite_true]
        rfl⟩
    case FPFMA r a b c =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hr, h0⟩, h⟩, h'⟩ := h
      obtain ⟨c', k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨T', v', w', hT', hv', hw', m', e1', e3⟩ := two h' fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      obtain ⟨e', s', x', z, rfl, rfl⟩ := fp_vals hT' hv' hw'
      have h1 : m ≤ max k (max m m') := by omega
      have h2 : m' ≤ max k (max m m') := by omega
      have := up h1 e1
      rw [up h2 e1'] at this
      cases this
      exact ⟨_, max k (max m m'), by
        rw [eval]
        simp only [eval_rm, up (le_max_left k _) hk, up h1 e1, up h1 e2, up h2 e3, and_self, dite_true]
        rfl⟩
    case FPMax a b | FPMin a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      exact ⟨_, m, by rw [eval]; simp only [e1, e2, fp_binary, and_self, dite_true]; rfl⟩
    case FPEquals a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b
        | FPGreaterEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      rw [exists_comm]
      refine ⟨m, ?_⟩
      rw [eval]
      simp only [e1, e2, fp_rel, and_self, dite_true]
      split <;> exact ⟨_, rfl⟩
    case FPUMinus a | FPAbs a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1]; rfl⟩
    case FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a
        | FPIsSubnormal a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1, fp_class]; rfl⟩
    case FPRound r a | Sqrt r a =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, max k m, by
        rw [eval]
        simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1]
        rfl⟩
    case FPCast e s r a =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simp [occurs_free, hx]
      obtain ⟨y, hy⟩ : ∃ y, fp_cast c e s v = .Ok y := by
        cases T <;> simp only [castTy, Bool.false_eq_true] at hT <;> cases hv <;> rename_i hv <;>
          cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> simp only [fp_cast]
        all_goals repeat' split
        all_goals exact ⟨_, rfl⟩
      refine ⟨.FPV e s y, max k m, ?_⟩
      rw [eval]
      simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1, hy]
    case SubString a b c =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨x, m, hm⟩ := val_string ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨y, k, hk⟩ := val_int hb (IH h2 fun x hx => by simp [occurs_free, hx])
      obtain ⟨z, l, hl⟩ := val_int hc (IH h3 fun x hx => by simp [occurs_free, hx])
      have h1 : m ≤ max m (max k l) := by omega
      have h2 : k ≤ max m (max k l) := by omega
      have h3 : l ≤ max m (max k l) := by omega
      rw [exists_comm]
      refine ⟨max m (max k l), ?_⟩
      rw [eval]
      simp only [eval_string, eval_int, up h1 hm, up h2 hk, up h3 hl]
      split <;> exact ⟨_, rfl⟩
    case SetAdd a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound hU
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨ys, hy⟩ := insert_val hO.rest hC hx hw
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hy]
        rfl⟩
    case SubsetOf a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := subset_val hO.rest hC hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetIntersection a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := filter_val hO.rest hC (keep := true) hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetUnion a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound hU
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := insert_all_val hO.rest hC hx hy
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetDifference a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := filter_val hO.rest hC (keep := false) hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case ElementOfSet a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hw
      obtain ⟨b, hy⟩ := contains_val hO.rest hC hv hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hy]
        rfl⟩
    case BagAdd a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hw hx
      obtain ⟨ys, hy⟩ := bag_set_val hC hw (k := j + 1) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hj, hy]
        rfl⟩
    case MultiplicityInBag a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hw
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hv hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hj]
        rfl⟩
    case BagIntersection a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_merge_val hO.rest hC (op := .IntersectionOp) hy (acc := []) (fun _ _ h => by cases h) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case BagUnion a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_add_all_val hO.rest hC hx hy
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case BagDifference a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_merge_val hO.rest hC (op := .DifferenceOp) hy (acc := []) (fun _ _ h => by cases h) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case MapApply a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K V K' ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hv
      obtain ⟨r, hr⟩ := map_get_val hO.rest hC (d := d) hw fun k w hm => (hx k w hm).1
      exact ⟨r, max m k, by
        rw [eval]
        simp only [up (le_max_left m k) hm, up (le_max_right m k) hk, hr]⟩
    case MapUpdated a b c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K V K' V' ha hb hd =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      simp only [Bool.and_eq_true] at hU
      obtain rfl := ebeq_sound hU.1.1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨u, l, hl, hu⟩ := typed hd h3 fun x hx => by simp [occurs_free, hx]
      have i1 : m ≤ max m (max k l) := by omega
      have i2 : k ≤ max m (max k l) := by omega
      have i3 : l ≤ max m (max k l) := by omega
      have hC := cmp_fo (A := A) (P := P) hO hc (max m (max k l))
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hv
      obtain ⟨ys, hy⟩ := map_put_val hC (v := u) hw fun k w hm => (hx k w hm).1
      exact ⟨_, max m (max k l), by
        rw [eval]
        simp only [up i1 hm, up i2 hk, up i3 hl, hy]
        rfl⟩
    case MapMerge a b c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K0 K V K2 V2 ha hb hd =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      simp only [Bool.and_eq_true] at hU
      obtain rfl := ebeq_sound hU.1.1.1
      obtain rfl := ebeq_sound hU.1.1.2
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨u, l, hl, hu⟩ := typed hd h3 fun x hx => by simp [occurs_free, hx]
      have i1 : m ≤ max m (max k l) := by omega
      have i2 : k ≤ max m (max k l) := by omega
      have i3 : l ≤ max m (max k l) := by omega
      have hC := cmp_fo (A := A) (P := P) hO hc (max m (max k l))
      obtain ⟨st, ks, rfl, hks, -⟩ := tcv_set hv
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hw
      obtain ⟨kt', t', ys, d', rfl, hy, -⟩ := tcv_map hu
      obtain ⟨rs, hr⟩ := map_without_val hO.rest hC hks (xs := ys) fun k w hm => (hy k w hm).1
      obtain ⟨zs, hz⟩ := map_take_val hO.rest hC (xs := xs) (d := d) (fun k w hm => (hx k w hm).1) hks
        (all_map_without_kv (p := fun k _ => TCVA A P _ k) hr fun k w hm => (hy k w hm).1)
      exact ⟨_, max m (max k l), by
        rw [eval]
        simp only [eval_set, up i1 hm, up i2 hk, up i3 hl, set_elems, hr, hz]
        rfl⟩
    case FiniteSet es base =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es base) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es base) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next As hAs =>
      split at hR
      rotate_left
      · cases hR
      next hA =>
      cases hR
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      obtain ⟨ys, hy⟩ := insert_all_val hO.rest (cmp_fo (A := A) (P := P) hO hc m) (xs := [])
        (fun _ h => by cases h) (tcvl_same hx fun A hm => ebeq_sound (List.all_eq_true.mp hA A hm))
      exact ⟨_, m, by rw [eval]; simp only [hm, hy]; rfl⟩
    case FiniteBag es base =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag es base) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag es base) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next hP =>
      cases hR
      obtain ⟨m, hm⟩ := pairs_up (K := _) (V := .IntegerType) (O := O) (P := P) hO (env := .Env tys vs) fun k c hk => by
        have h0 := List.all_eq_true.mp h1 _ hk
        simp only [Bool.and_eq_true] at h0
        obtain ⟨t1, t2⟩ := tcP_mem (by simp only [Bool.and_eq_true] at hP; exact hP.2) hk
        exact ⟨typed t1 h0.1 fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hk],
          typed t2 h0.2 fun x hx => by simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hk]⟩
      obtain ⟨ys, hy⟩ := bag_entries_val (cmp_fo (A := A) (P := P) hO hc m) hm (acc := []) (fun _ _ h => by cases h)
      exact ⟨_, m, by rw [eval]; simp only [hy]; rfl⟩
    case FiniteMap es d kt vt =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hc, h2⟩, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap es d kt vt) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap es d kt vt) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next V' hV' =>
      split at hR
      rotate_left
      · cases hR
      next hP =>
      cases hR
      simp only [Bool.and_eq_true] at hP
      obtain ⟨m, hm⟩ := pairs_up (O := O) (P := P) hO (env := .Env tys vs) fun k c hk => by
        have h0 := List.all_eq_true.mp h1 _ hk
        simp only [Bool.and_eq_true] at h0
        obtain ⟨t1, t2⟩ := tcP_mem hP.1.1 hk
        exact ⟨typed t1 h0.1 fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hk],
          typed t2 h0.2 fun x hx => by simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hk]⟩
      obtain ⟨v, k, hk, -⟩ := typed hV' h2 fun x hx => by simp [occurs_free, hx]
      have hm' := fun a c h => (hm a c h).imp
        (Exists.imp fun _ => And.imp_left (up (le_max_left m k)))
        (Exists.imp fun _ => And.imp_left (up (le_max_left m k)))
      obtain ⟨ys, hy⟩ := map_entries_val (cmp_fo (A := A) (P := P) hO hc (max m k)) hm' (acc := []) (fun _ _ h => by cases h)
      exact ⟨_, max m k, by rw [eval]; simp only [hy, up (le_max_right m k) hk]; rfl⟩
    case LessThan a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hv hw).1
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case LessEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hv hw).2
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case GreaterThan a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hw hv).1
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case GreaterEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hw hv).2
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case StringLength a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_string h.1 (IH h.2 fun x hx => by simp [occurs_free, hx])
      exact ⟨_, m, by rw [eval]; simp only [eval_string, hm]; rfl⟩
    case StringConcat a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
      obtain ⟨c, m, hm⟩ := val_string ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨d, k, hk⟩ := val_string hb (IH h2 fun x hx => by simp [occurs_free, hx])
      refine ⟨.StringV (append_chars c d), max m k, ?_⟩
      rw [eval]
      simp only [eval_string, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk]
    case Tuple es =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨h1, As, hAs⟩ := h
      obtain ⟨xs, ⟨m, hm⟩, -⟩ := valued_list hO (IHL h1 fun x hx => by simpa [occurs_free] using hx) hAs
      exact ⟨_, m, by rw [eval]; simp only [hm]; rfl⟩
    case TupleSelect a i =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨T, hT⟩, h1⟩ := h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simpa [occurs_free] using hx
      simp only [tcE] at hT
      split at hT
      rotate_left
      · cases hT
      next Ts ha =>
      split at hT
      rotate_left
      · cases hT
      next hi =>
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple (hv _ ha)
      obtain ⟨r, hr⟩ := nth_get (xs := xs) hi (by
        rw [← tcvl_length hx]; exact (List.getElem?_eq_some_iff.mp hT).1)
      exact ⟨r, m, by rw [eval]; simp only [hm, hr]⟩
    case ADT c tps es =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨hc, h1⟩, As, hAs⟩ := h
      obtain ⟨xs, ⟨m, hm⟩, -⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      rw [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      swap
      · exact ctorLinT_ok hO hGT (fun h => by cases h) (fun a T hT hLa hBa =>
            have hne : S ≠ [] := hasTyE_ne hT
            ⟨(hS.1 hne).1, (hS.1 hne).2.1, hasTyE_sound hO hGT n hag hTI S F Γ a vs hT hLa hRt hV hBa hF hS⟩) hc hag hL hRt hV hB hF
          (IHL h1 fun x hx => by simp [occurs_free, hx]) hm
      refine ⟨.ADTV c (erase_all (O.resolve_all (env_types (.Env tys vs)) tps)) xs, m, ?_⟩
      rw [eval]
      simp only [hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      unfold plainCtor at hc
      simp only [pCs, pSs] at hc
      split at hc
      · next hk =>
        split at hc
        · next hs => simp only [construct, hk, hs]
        · cases hc
      · cases hc
    case IsConstructor a c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨T, hT⟩, h1⟩ := h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simpa [occurs_free] using hx
      simp only [tcE] at hT
      split at hT
      · next s tps ha =>
        cases hv _ ha with
        | base h => simp [baseV] at h
        | adt => exact ⟨_, m, by rw [eval]; simp only [hm]; rfl⟩
      · cases hT
    case ADTSelector a f =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next s tps ha =>
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨c, xs, Fs, rfl, hFs, hx⟩ := tcv_adt (hv _ ha)
      suffices hs : ∃ k s' fs r, lookup_ctor (pCs P) c = .Ok (.Constructor k s' fs) ∧
          select_field fs xs f = .Ok r by
        obtain ⟨k, s', fs, r, hk, hr⟩ := hs
        refine ⟨r, m, ?_⟩
        rw [eval]
        obtain ⟨_, cs, _, _, _, _⟩ := P
        simp only [pCs] at hk
        simp only [hm, hk, hr]
      unfold ctorTys at hFs
      split at hFs
      rotate_left
      · cases hFs
      next k s' fs _ tparams _ _ hk _ =>
      split at hFs
      rotate_left
      · cases hFs
      next hss =>
      cases hFs
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      have hf := List.all_eq_true.mp h _ (lookup_ctor_mem' hk)
      have hck : k = c := lookup_ctor_name hk
      have hnc : F.notCtor a k = false := by
        cases hn : F.notCtor a k
        · rfl
        · exact absurd hck.symm (Known.notCtor_ok hO hF hn hm)
      simp only [hss.1, bne_self_eq_false, Bool.false_or, hnc] at hf
      obtain ⟨r, hr⟩ := select_field_any (xs := xs) (by
        rw [← tcvl_length hx, erase_all_len, List.length_map]) hf
      exact ⟨k, s', fs, r, hk, hr⟩
    case Application f es =>
      rw [Bool.or_eq_true] at h
      rcases h with ht | h
      · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
        obtain ⟨v, m, hm, -⟩ := hasTyE_sound hO hGT n hag hTI S F Γ _ vs hT hL hRt hV hB hF hS
        exact ⟨v, m, hm⟩
      obtain ⟨v, ⟨m, hm⟩, -⟩ := appValued_sound hO hGT n hag hTI S F Γ f es vs h hL hRt hV hB hF hS
      exact ⟨v, m, hm⟩
    case FunctionInvocation f tps es =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨hne, h⟩ := h
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hw
        obtain ⟨k, r, hr, -⟩ := Known.semCall_ok hF hw hag rfl hx
          (hsem (by simpa using hne) (fun a ha => by simp [valKids, ha]) hm hx)
        refine ⟨r, max m k, ?_⟩
        rw [eval, up_list hO (le_max_left _ _) es hm]
        exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hr
      obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
      split at h
      rotate_left
      · cases h
      next g tparams ids ptys res b hg =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hln, h⟩ := h
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hln.trans (tcvl_length hx))
      obtain ⟨hV', hB'⟩ := callArgsCtx hAs hx hln hbs (b := b)
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound (A := .none O) hO hGT n (tyAgree_bind (by assumption) tparams tps) (.inl fun _ _ _ => trivial) _ _ (ids.zip As) b bs h
        (lamsOk_none.root (.inl fun _ _ _ => trivial)) rooted_self hV' hB' (knownV_inBody hF) (by
          split
          · rw [semPars_nil]; exact tysV_nil
          · next h0 =>
            have hne : S ≠ [] := by simpa using h0
            exact ⟨fun _ => hS.1 hne, semPars_ok (hsem hne (fun a ha => by simp [valKids, ha]) hm hx) hbs⟩)
      exact ⟨r, eval_call_body hO hg hbs hm hk⟩
    case UninterpretedCall f tps es =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hne, h1⟩, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨k, r, hr, -⟩ := Known.semCall_ok hF hw hag rfl hx (hsem (by simpa using hne) (fun a ha => by simp [valKids, ha]) hm hx)
      refine ⟨r, max m k, ?_⟩
      rw [eval_uninterpreted, up_list hO (le_max_left _ _) es hm]
      exact callInterp_up hO (le_max_right _ _) hr
  termination_by n => n

theorem appValued_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (S : List (Id × Ty)) (F : Known) (Γ : List (Id × Ty)) (f : Expr) (es : List Expr)
      (vs : List Binding) {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      appValued (pFs P) (pCs P) (pSs P) GT n σ S F Γ f es = true → LamsAt A P GT σ Γ0 tys vs0 Γ (.Application f es) →
      Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs → CtxBound Γ vs (.Application f es) → KnownV A O P tys F vs → TysV O P S vs →
      Val A O P GT σ tys Γ vs (.Application f es)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [appValued] at h
  | n + 1, A, _, _, σ, tys, hag, hTI, S, F, Γ, f, es, vs, Γ0, vs0, h, hL, hRt, hV, hB, hF, hS => by
    suffices hv : ∃ v m, eval O P true m (.Env tys vs) (.Application f es) = .Ok v by
      obtain ⟨v, m, hm⟩ := hv
      refine ⟨v, ⟨m, hm⟩, fun T hT => ?_⟩
      have := tcva_eval_sub hO.rest hO.call m hGT hT hL hRt hV hB hag v hm
      rwa [tcE_erased' hT] at this
    unfold appValued at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    split at h
    rotate_left
    · cases h
    next As hAs =>
    obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (fun a ha =>
      valuedS_sound hO hGT n hag hTI S F Γ a vs (List.all_eq_true.mp h1 a ha)
        (hL.kid (by simp [valKids, ha])) hRt hV
        (fun x hx => hB x (by simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hF hS) hAs
    -- the function value has a value at them
    suffices hf : ∃ w k r, eval O P true k (.Env tys vs) f = .Ok w ∧ Has O P w xs r by
      obtain ⟨w, k, r, hw, l, hl⟩ := hf
      refine ⟨r, max (max m k) l, ?_⟩
      rw [eval, eval_up hO (le_trans (le_max_right m k) (le_max_left _ l)) hw]
      simp only [(up_list hO (le_trans (le_max_left m k) (le_max_left _ l)) es) hm]
      exact (hO.apply (le_max_right _ l) w xs).ok hl
    split at h
    · next x =>
      split at h
      rotate_left
      · cases h
      next Ts hTs =>
      simp only [Bool.and_eq_true] at h
      obtain rfl := ebeqs_sound h.2
      obtain ⟨w, hw⟩ := (hB x (by simp [occurs_free])).1 h.1
      obtain ⟨r, hr⟩ := hF.funs x _ w hTs hw xs hx
      exact ⟨w, 0, r, by simp [eval, env_vars, hw], hr⟩
    · next ps b =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
      obtain ⟨⟨hl, T, hT⟩, h⟩ := h
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
      have hocc : ∀ x, mem_id x (param_ids ps) = false → occurs_free x b = true →
          occurs_free x (.Lambda ps b) = true := fun x h1 h2 => by simp [occurs_free, h1, h2]
      have hB' : CtxBound Γ vs (.Lambda ps b) := fun x hx => hB x (by
        rw [occurs_free, hx, Bool.true_or])
      have hLb : LamsAt A P GT σ Γ tys (sort_bindings (trim_vars (.Lambda ps b) [] vs))
          ((param_ids ps).zip As ++ Γ) b := by
        simp only [tcE, hAs] at hT
        split at hT
        rotate_left
        · cases hT
        next Ts' U' As' hU hA' =>
        cases hA'
        obtain ⟨V, hb, he⟩ := Option.map_eq_some_iff.mp (ite_none_some hU)
        cases he
        split at hT
        rotate_left
        · cases hT
        next he =>
        have he := ebeqs_sound he
        subst he
        exact lamsAt_apply (tys := tys) hGT hb hB'.trim (ctxV_trim hV _) hag
          (hL.at (.kid (by simp [valKids]) .lam) hb hag hB'.trim (ctxV_trim hV _)
            (hRt.at fun x hx => Inox.Canon.lookup_sort_trim hx vs))
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound hO hGT n hag hTI _ _ _ b
        (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) h hLb
        (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hl hbs)
        (ctxV_bind (ctxV_trim hV _) (by rw [tcL_erased' hAs]; exact hx) hbs)
        (CtxBound.bind hl hbs fun x h1 h2 => hB'.trim x (hocc x h1 h2))
        (knownV_keep hF fun x hx => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
          rw [Inox.Bridge.lookup_bind_not _ hbs fun hm => by
            simp [Inox.Canon.mem_id_iff.mpr hm] at hx]
          exact Inox.Canon.lookup_sort_trim hx.1 vs)
        (tysV_filter (q := fun x => !mem_id x (param_ids ps))
          (tysV_filter (q := fun x => occurs_free x (.Lambda ps b)) hS
            fun x hx => Inox.Canon.lookup_sort_trim hx vs)
          fun x hx => Inox.Bridge.lookup_bind_not _ hbs fun hm => by
            simp [Inox.Canon.mem_id_iff.mpr hm] at hx)
      refine ⟨_, 0, r, by rw [eval], max k 0 + 1, ?_⟩
      have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
      simp only [apply, capture, hn, hbs, dite_false, add_sub_cancel_right]
      exact eval_up hO (le_max_left _ _) hk
    · cases h
  termination_by n => n

theorem hasTyE_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (S : List (Id × Ty)) (F : Known) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding} {T : Ty},
      hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ e = some T → LamsAt A P GT σ Γ0 tys vs0 Γ e →
      Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
      CtxBound Γ vs e → KnownV A O P tys F vs → TysV O P S vs →
      ∃ v m, eval O P true m (.Env tys vs) e = .Ok v ∧ O.has_type P (.Env [] []) v T = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [hasTyE] at h
  | n + 1, A, _, _, σ, tys, hag, hTI, S, F, Γ, e, vs, Γ0, vs0, T, h, hL, hRt, hV, hB, hF, hS => by
    have hne : S.isEmpty = false := by
      cases hS0 : S.isEmpty
      · rfl
      · exfalso; cases e <;> simp [hasTyE, hS0] at h
    have hne' : S ≠ [] := fun h0 => by simp [h0] at hne
    obtain ⟨hSo, hTW, hft⟩ := hS.1 hne'
    have hsh' : ∀ {T : Ty} {b : Bool}, (b = true → Val A O P GT σ tys Γ vs e) → shOf (pCs P) (pSs P) GT σ Γ e b = some T →
        ∃ v m, eval O P true m (.Env tys vs) e = .Ok v ∧ O.has_type P (.Env [] []) v T = true := by
      intro T b hb h
      unfold shOf at h
      cases hTc : tcE (pCs P) (pSs P) GT σ Γ e with
      | none => rw [hTc] at h; cases h
      | some Tc =>
        rw [hTc] at h
        by_cases hc : (shTy (pSs P) (shSorts (pCs P) (pSs P)) true (fun _ => true) Tc && b) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨v, ⟨m, hm⟩, hv⟩ := hb hc.2
          exact ⟨v, m, hm, (has_type_sh hSo hTW hTW _ Tc v [] (Nat.lt_succ_self _) hc.1).mpr
            (tcv_valTy (hv Tc hTc))⟩
        · simp [hc] at h
    have hsh : ∀ {T : Ty}, shOf (pCs P) (pSs P) GT σ Γ e (valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ e) = some T →
        ∃ v m, eval O P true m (.Env tys vs) e = .Ok v ∧ O.has_type P (.Env [] []) v T = true := fun h =>
      hsh' (fun hc => valuedS_sound hO hGT n hag hTI S F Γ e vs hc hL hRt hV hB hF hS) h
    have hargs : ∀ (l : List Expr) (Bs : List Ty), (∀ a ∈ l, a ∈ valKids e) →
        (∀ a ∈ l, ∀ x, occurs_free x a = true → occurs_free x e = true) →
        l.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = some Bs →
        ∃ xs m, eval_list O P true m (.Env tys vs) l = .Ok xs ∧
          List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) xs Bs := by
      intro l
      induction l with
      | nil =>
        intro Bs _ _ h
        simp only [List.mapM_nil] at h
        cases h
        exact ⟨[], 0, by simp [eval_list], .nil⟩
      | cons a l ih =>
        intro Bs hm hf h
        rw [List.mapM_cons] at h
        cases ha : hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ a with
        | none => simp [ha] at h
        | some B =>
        cases hl : l.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) with
        | none => simp [ha, hl] at h
        | some Bs' =>
        simp [ha, hl] at h
        subst h
        have hae := hm a (.head _)
        obtain ⟨v, m, hv, htv⟩ := hasTyE_sound hO hGT n hag hTI S F Γ a vs ha
          (hL.kid hae) hRt hV
          (fun x hx => hB x (hf a (.head _) x hx)) hF hS
        obtain ⟨xs, k, hk, hxs⟩ := ih Bs' (fun b hb => hm b (.tail _ hb)) (fun b hb => hf b (.tail _ hb)) hl
        refine ⟨v :: xs, max m k, ?_, .cons htv hxs⟩
        rw [eval_list, eval_up hO (le_max_left m k) hv]
        simp only [(up_list hO (le_max_right m k) l) hk]
    have hvals : ∀ {l : List Expr} {As : List Ty}, (∀ a ∈ l, a ∈ valKids e) →
        l.all (valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = true → tcL (pCs P) (pSs P) GT σ Γ l = some As →
        ∃ xs, (∃ m, eval_list O P true m (.Env tys vs) l = .Ok xs) ∧ TCVLA A P As xs := fun hl h hAs =>
      valued_list hO (fun a ha => valuedS_sound hO hGT n hag hTI S F Γ a vs (List.all_eq_true.mp h a ha)
        (hL.kid (hl a ha)) hRt hV (fun x hx => hB x (occurs_kid (hl a ha) hx)) hF hS) hAs
    have hsem : ∀ {l : List Expr} {As : List Ty} {xs : List Value} {m : Int}, (∀ a ∈ l, a ∈ valKids e) →
        eval_list O P true m (.Env tys vs) l = .Ok xs → TCVLA A P As xs →
        OptTys O P (semArgs (shTy (pSs P) (shSorts (pCs P) (pSs P)) true fun _ => true)
          (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) l As) xs := fun hl h hx =>
      semArgs_ok hO (fun {T v} hT hv => (has_type_sh hSo hTW hTW _ T v [] (Nat.lt_succ_self _) hT).mpr (tcv_valTy hv))
        (fun a ha T hT => hasTyE_sound hO hGT n hag hTI S F Γ a vs hT (hL.kid (hl a ha))
          hRt hV (fun x hx => hB x (occurs_kid (hl a ha) hx)) hF hS) h hx
    rw [hasTyE.eq_def] at h
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    rcases Option.or_eq_some_iff.mp h with h' | ⟨-, h'⟩
    · exact Known.tyOf_ok hF h'
    replace h := h'
    clear h'
    cases e <;> dsimp only at h
    case Variable x =>
      cases hU : S.lookup x with
      | some U =>
        rw [hU] at h
        dsimp only at h
        cases h
        obtain ⟨v, hv, ht⟩ := hS.2 x _ hU
        exact ⟨v, 0, by simp [eval, env_vars, hv], ht⟩
      | none =>
        rw [hU] at h
        exact hsh h
    case Application f es =>
      split at h
      · next Ts U As hf hes =>
        split at h
        · next he =>
          cases h
          obtain rfl := ebeqs_sound he
          obtain ⟨w, k, hw, htw⟩ := hasTyE_sound hO hGT n hag hTI S F Γ f vs hf
            (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
          obtain ⟨xs, m, hm, hxs⟩ := hargs es As (fun a ha => by simp [valKids, ha]) (fun a ha x hx => by
              simp [occurs_free, occurs_free_exprs_of_mem hx ha]) hes
          have hav : O.have_types P (.Env [] []) xs As = true :=
            (Inox.Lowered.have_types_iff hSo hTW.toAnswered).mpr hxs
          obtain ⟨ps, body, cenv, rfl, -, hfh, hfr, -⟩ :=
            (Inox.Lowered.has_type_fn hSo hTW.toAnswered).mp htw
          obtain ⟨l, r, hl⟩ := terminates_apply hSo hTW.toAnswered hft hfr hav
          refine ⟨r, max (max m k) l, ?_,
            Inox.Lowered.function_has_type_apply hSo hTW.toAnswered hfh hl hav⟩
          rw [eval, eval_up hO (le_trans (le_max_right m k) (le_max_left _ l)) hw]
          simp only [(up_list hO (le_trans (le_max_left m k) (le_max_left _ l)) es) hm]
          exact (hO.apply (le_max_right _ l) _ xs).ok hl
        · exact hsh' (fun hc => appValued_sound hO hGT n hag hTI S F Γ f es vs hc hL hRt hV hB hF hS) h
      · exact hsh' (fun hc => appValued_sound hO hGT n hag hTI S F Γ f es vs hc hL hRt hV hB hF hS) h
    case Let y v b =>
      split at h
      · next T0 Tc hv hTc =>
        split at h
        · next U hb =>
          cases h
          have hLv : LamsAt A P GT σ Γ0 tys vs0 Γ v := hL.letA
          have hBv : CtxBound Γ vs v := fun x hx => hB x (by simp [occurs_free, hx])
          obtain ⟨w, m, hm, hw⟩ := hasTyE_sound hO hGT n hag hTI S F Γ v vs hv hLv hRt hV hBv hF hS
          have hwc := tcva_eval_sub hO.rest hO.call m hGT hTc hLv hRt hV hBv hag
            w hm
          have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
          obtain ⟨r, k, hk, hr⟩ := hasTyE_sound hO hGT n hag hTI _ _ _ b (.Binding y w :: vs) hb
            (hL.letV hTc) (hRt.cons y Tc w) (ctxV_cons hV y hwc)
            (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) Tc w)
            (knownV_keep hF fun x hx => by
              have hxy : x ≠ y := by simpa using hx
              simp [lookup_var, hxy])
            (tysV_cons hS hne' hw)
          refine ⟨r, max m k, ?_, hr⟩
          rw [eval, eval_up hO (le_max_left m k) hm]
          exact eval_up hO (le_max_right m k) hk
        · exact hsh h
      · exact hsh h
    case IfExpr c t f =>
      split at h
      · next hc =>
        split at h
        · next T1 U ht hf =>
          split at h
          · next he =>
            cases h
            obtain rfl := ebeq_sound he
            simp only [Bool.and_eq_true] at hc
            obtain ⟨b, m, hm⟩ := val_bool hc.1 (valuedS_sound hO hGT n hag hTI S F Γ c vs hc.2
              (hL.kid (by simp [valKids])) hRt hV
              (fun x hx => hB x (by simp [occurs_free, hx])) hF hS)
            cases b
            · obtain ⟨w, l, hl, hwT⟩ := hasTyE_sound hO hGT n hag hTI S _ Γ f vs hf
                (hL.kid (by simp [valKids])) hRt hV
                (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF hm) hS
              refine ⟨w, max m l, ?_, hwT⟩
              rw [eval]
              simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
              exact eval_up hO (le_max_right m l) hl
            · obtain ⟨v, k, hk, hvT⟩ := hasTyE_sound hO hGT n hag hTI S _ Γ t vs ht
                (hL.kid (by simp [valKids])) hRt hV
                (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF hm) hS
              refine ⟨v, max m k, ?_, hvT⟩
              rw [eval]
              simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
              exact eval_up hO (le_max_right m k) hk
          · exact hsh h
        · exact hsh h
      · exact hsh h
    case ADTSelector a f =>
      split at h
      · next s As ha =>
        split at h
        · next T' hT =>
          split at h
          rotate_left
          · cases h
          next hv0 =>
          cases h
          obtain ⟨r, ⟨k, hk0⟩, -⟩ := valuedS_sound hO hGT n hag hTI S F Γ _ vs hv0 hL hRt hV hB hF hS
          obtain ⟨v, m, hm, hv⟩ := hasTyE_sound hO hGT n hag hTI S F Γ a vs ha
            (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
          refine ⟨r, k, hk0, ?_⟩
          exact semFieldTy_sound hSo hTW hT hv
            (eval_select (eval_up hO (le_max_left k m) hk0) (eval_up hO (le_max_right k m) hm))
        · exact hsh h
      · exact hsh h
    case TupleSelect a i =>
      split at h
      · next Ts ha =>
        split at h
        · exact hsh h
        · next hi =>
          split at h
          · next T' hT =>
            cases h
            obtain ⟨v, m, hm, hv⟩ := hasTyE_sound hO hGT n hag hTI S F Γ a vs ha
              (hL.kid (by simp [valKids])) hRt hV
              (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
            obtain ⟨xs, rfl, hx⟩ := (Inox.Lowered.has_type_tuple hSo hTW.toAnswered).mp hv
            obtain ⟨r, hr, ht⟩ := nth_comp_typed hx (by omega) hT
            exact ⟨r, m, by rw [eval]; simp only [hm, hr], ht⟩
          · exact hsh h
      · exact hsh h
    case Tuple es =>
      split at h
      · next As hes =>
        cases h
        obtain ⟨xs, m, hm, hxs⟩ := hargs es As (fun a ha => by simp [valKids, ha]) (fun a ha x hx => by
          simp [occurs_free, occurs_free_exprs_of_mem hx ha]) hes
        exact ⟨.TupleV xs, m, by rw [eval]; simp only [hm],
          (Inox.Lowered.has_type_tuple hSo hTW.toAnswered).mpr ⟨xs, rfl, hxs⟩⟩
      · exact hsh h
    case ADT c tps es =>
      split at h
      · next s Ts As hc hes =>
        split at h
        · next he =>
          cases h
          obtain rfl := ebeqs_sound he
          obtain ⟨xs, m, hm, hxs⟩ := hargs es As (fun a ha => by simp [valKids, ha]) (fun a ha x hx => by
            simp [occurs_free, occurs_free_exprs_of_mem hx ha]) hes
          obtain ⟨v, hv, ht⟩ := semCtorTys_sound hSo hTW hc hxs m tys vs
          exact ⟨v, m, by rw [eval]; simp only [hm, hv], ht⟩
        · exact hsh h
      · exact hsh h
    case MapApply a b =>
      split at h
      · next K T' ha =>
        split at h
        · next hv =>
          cases h
          obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound hO hGT n hag hTI S F Γ _ vs hv hL hRt hV hB hF hS
          obtain ⟨v, m, hm, hv⟩ := hasTyE_sound hO hGT n hag hTI S F Γ a vs ha
            (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
          obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ :=
            (Inox.Lowered.has_type_map hSo hTW.toAnswered).mp hv
          refine ⟨r, k, hk, ?_⟩
          rw [eval] at hk
          split at hk
          rotate_left
          · cases hk
          · cases hk
          next v' hv' =>
          have h1 := eval_up hO (le_max_left k m) hv'
          rw [eval_up hO (le_max_right k m) hm] at h1
          cases h1
          split at hk
          rotate_left
          · cases hk
          · cases hk
          next w hw =>
          rcases Inox.Bridge.map_get_val hO.rest (show O.map_get P k xs w d = .Ok r from hk) with rfl | ⟨x, hx⟩
          · exact hd
          · exact (hxs _ _ hx).2
        · exact hsh h
      · exact hsh h
    case Lambda ps b => exact hF.lams _ S _ _ vs _ h hne' hS (.inl rfl) hF.trues
    case FunctionInvocation f tps es =>
      split at h
      · exact hsh h
      split at h
      rotate_left
      · cases h
      next hes =>
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := hvals (fun a ha => by simp [valKids, ha]) hes hAs
      have hl := hsem (fun a ha => by simp [valKids, ha]) hm hx
      split at h
      · next U hU =>
        cases h
        obtain ⟨w, hw, hU⟩ := Option.bind_eq_some_iff.mp hU
        obtain ⟨k, r, hr, hT⟩ := Known.semCall_ok hF hw hag rfl hx hl
        refine ⟨r, max m k, ?_, hT _ hU⟩
        rw [eval, up_list hO (le_max_left _ _) es hm]
        exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hr
      split at h
      · cases h
      split at h
      rotate_left
      · cases h
      next g tparams ids ptys res b hg =>
      split at h
      rotate_left
      · cases h
      next hln =>
      replace hln := beq_iff_eq.mp hln
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hln.trans (tcvl_length hx))
      obtain ⟨hV', hB'⟩ := callArgsCtx (O := O) hAs hx hln hbs (b := b)
      obtain ⟨r, k, hk, hT⟩ := hasTyE_sound (A := .none O) hO hGT n (tyAgree_bind (by assumption) tparams tps) (.inl fun _ _ _ => trivial) _ _ (ids.zip As) b bs h
        (lamsOk_none.root (.inl fun _ _ _ => trivial)) rooted_self hV' hB' (knownV_inBody hF)
        ⟨fun _ => hS.1 hne', semPars_ok hl hbs⟩
      obtain ⟨k, hk⟩ := eval_call_body hO hg hbs hm hk
      exact ⟨r, k, hk, hT⟩
    case UninterpretedCall f tps es =>
      split at h
      · exact hsh h
      split at h
      rotate_left
      · cases h
      next hes =>
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := hvals (fun a ha => by simp [valKids, ha]) hes hAs
      obtain ⟨w, hw, hU⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, r, hr, hT⟩ := Known.semCall_ok hF hw hag rfl hx (hsem (fun a ha => by simp [valKids, ha]) hm hx)
      refine ⟨r, max m k, ?_, hT _ hU⟩
      rw [eval_uninterpreted, up_list hO (le_max_left _ _) es hm]
      exact callInterp_up hO (le_max_right _ _) hr
    all_goals exact hsh h
  termination_by n => n
end

theorem valued_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (F : Known) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding),
      valued (pFs P) (pCs P) (pSs P) GT n σ F Γ e = true → LamsOk A P GT σ Γ e → CtxVA A P Γ vs → CtxBound Γ vs e → KnownV A O P tys F vs →
      Val A O P GT σ tys Γ vs e := by
  intro n A _ _ σ tys hag hTI F Γ e vs h hL hV hB hF
  exact valuedS_sound hO hGT n hag hTI [] F Γ e vs h (hL.root (Γ0 := []) (vs0 := vs) hTI) rooted_self hV hB
    hF tysV_nil

/-- The types whose values are rich by their type alone: first-order, with maps whose keys are of
infinite types (`foKeys`). -/
def foArg (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  foTy ss (foSorts cs ss) T && foKeys cs ss T

theorem foArg_fo {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : foArg cs ss T = true) :
    foTy ss (foSorts cs ss) T = true := by
  simp only [foArg, Bool.and_eq_true] at h; exact h.1

theorem foArg_keys {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : foArg cs ss T = true) :
    foKeys cs ss T = true := by
  simp only [foArg, Bool.and_eq_true] at h; exact h.2

/-- The values of the expressions `es`, of the types `As`, are first-order (`foArg`) or of `A`. -/
def richArgs (cs : List Constructor) (ss : List ADTSort) (A : List (Id × Ty) → Expr → Bool)
    (Γ : List (Id × Ty)) (As : List Ty) (es : List Expr) : Bool :=
  (As.zip es).all fun p => foArg cs ss p.1 || A Γ p.2

/-- The expressions whose values are rich, given the types of the type parameters and of the variables, the
uninterpreted functions without type parameters that have values at rich arguments, given their types, and the
functions of the program that do, given the types of the type parameters, their type arguments and these types. -/
structure RichOn where
  expr : List (Id × Ty) → List (Id × Ty) → Expr → Bool
  unint : Id → List Ty → Bool
  call : List (Id × Ty) → Id → List Ty → List Ty → Bool

/-- No expression, and no function. -/
def noRich : RichOn := ⟨fun _ _ _ => false, fun _ _ => false, fun _ _ _ _ => false⟩

/-- A type of function values. -/
def arrowTy : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- The expressions `es`, of the types `As`, that are function values are of `A`. -/
def arrowArgs (A : List (Id × Ty) → Expr → Bool) (Γ : List (Id × Ty)) (As : List Ty) (es : List Expr) : Bool :=
  (As.zip es).all fun p => !arrowTy p.1 || A Γ p.2

/-- The expression has a value, as found within `n` of its nested expressions and calls, where the
functions of `W`, instantiated at the types that it gives, have values at arguments of its types, of which the
function values are of `A`. -/
def valuedIn (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (A : RichOn) :
    Nat → Bool → List (Id × Ty) → Known → List (Id × Ty) → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, q, σ, F, Γ, e =>
    let ty := tcE cs ss GT σ Γ
    let V := valuedIn W fs cs ss GT A n q σ F Γ
    let coll := fun a => collArg (foTy ss (foSorts cs ss)) (ty a)
    F.hasVal e || match e with
    | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral | .CharLiteral _ | .StringLiteral _
    | .BVLiteral _ _ _ | .FPLiteral _ _ _ | .Lambda _ _ | .RoundNearestTiesToEven
    | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
    | .FractionLiteral _ d => d != 0
    | .Variable x => (ibVarTy Γ x).isSome
    | .Let y v b => V v && match ty v with
      | some T => valuedIn W fs cs ss GT A n (q && richArgs cs ss (A.expr σ) Γ [T] [v]) σ (F.keep (· != y)) ((y, T) :: Γ) b
      | none => false
    | .IfExpr c t f => isTy .BooleanType (ty c) && V c &&
      valuedIn W fs cs ss GT A n q σ (F.assume true c) Γ t &&
      valuedIn W fs cs ss GT A n q σ (F.assume false c) Γ f
    | .And es => inTurn (fun F a => isTy .BooleanType (ty a) && valuedIn W fs cs ss GT A n q σ F Γ a) true F es
    | .Or es => inTurn (fun F a => isTy .BooleanType (ty a) && valuedIn W fs cs ss GT A n q σ F Γ a) false F es
    | .Implies a b => isTy .BooleanType (ty a) && isTy .BooleanType (ty b) && V a &&
      valuedIn W fs cs ss GT A n q σ (F.assume true a) Γ b
    | .Not a => isTy .BooleanType (ty a) && V a
    | .Equals a b => bothTy (foTy ss (foSorts cs ss)) (ty a) (ty b) && V a && V b
    | .Plus a b | .Minus a b | .Times a b => bothTy numTy (ty a) (ty b) && V a && V b
    | .UMinus a => bothTy numTy (ty a) (ty a) && V a
    | .Division a b => (bothTy bvTy (ty a) (ty b) || nzK Γ F (ty b) b && bothTy numTy (ty a) (ty b)) && V a && V b
    | .Remainder a b | .Modulo a b =>
      (bothTy bvTy (ty a) (ty b) || nzK Γ F (ty b) b && bothTy (ebeq .IntegerType) (ty a) (ty b)) && V a && V b
    | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b => bothTy bvTy (ty a) (ty b) && V a && V b
    | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a =>
      bothTy bvTy (ty a) (ty a) && V a
    | .BVUnsignedToSigned a => bothTy (fun | .BVType s _ => !s | _ => false) (ty a) (ty a) && V a
    | .BVSignedToUnsigned a => bothTy (fun | .BVType s _ => s | _ => false) (ty a) (ty a) && V a
    | .IntToBV _ _ a => isTy .IntegerType (ty a) && V a
    | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b =>
      isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty b) && V a && V b)
    | .FPFMA r a b c => isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty b) && V a && V b) &&
      (bothTy fpTy (ty a) (ty c) && V a && V c)
    | .FPMax a b | .FPMin a b | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b
    | .FPLessEquals a b | .FPGreaterEquals a b => bothTy fpTy (ty a) (ty b) && V a && V b
    | .FPUMinus a | .FPAbs a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
    | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a => bothTy fpTy (ty a) (ty a) && V a
    | .FPRound r a | .Sqrt r a =>
      isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty a) && V a)
    | .FPCast _ _ r a => isTy .RoundingModeType (ty r) && V r && (bothTy castTy (ty a) (ty a) && V a)
    | .SubString a b c => isTy .StringType (ty a) && isTy .IntegerType (ty b) &&
      isTy .IntegerType (ty c) && V a && V b && V c
    | .FiniteSet es _ => coll e && es.all V
    | .SetAdd a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
    | .BagAdd a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
      (ty e).isSome && coll a && V a && V b
    | .ElementOfSet a b | .MultiplicityInBag a b => (ty e).isSome && coll b && V a && V b
    | .FiniteBag es _ => coll e && es.all fun | .ExprPair k v => V k && V v
    | .FiniteMap es d _ _ => coll e && V d && es.all fun | .ExprPair k v => V k && V v
    | .MapUpdated a b c | .MapMerge a b c => (ty e).isSome && coll a && V a && V b && V c
    | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
      bothTy ordTy (ty a) (ty b) && V a && V b
    | .StringLength a => isTy .StringType (ty a) && V a
    | .StringConcat a b => isTy .StringType (ty a) && isTy .StringType (ty b) && V a && V b
    | .Tuple es => es.all V && (tcL cs ss GT σ Γ es).isSome
    | .TupleSelect a _ => (ty e).isSome && V a
    | .ADT c _ es => (plainCtor cs ss c || ctorLinT fs cs ss GT true (fun _ => none) σ F Γ c es) && es.all V && (tcL cs ss GT σ Γ es).isSome
    | .IsConstructor a _ => (ty e).isSome && V a
    | .ADTSelector a f => V a && match ty a with
      | some (.ADTType s _) => everyField cs s f fun c => F.notCtor a c
      | _ => false
    | .Application f es => es.all V && match tcL cs ss GT σ Γ es with
      | some As => (match f with
        | .Variable x => match F.funs.lookup x with
          | some Ts => (ibVarTy Γ x).isSome && ebeqs As Ts
          | none => false
        | .Lambda ps b => (param_ids ps).length == As.length && (ty e).isSome &&
          valuedIn W fs cs ss GT A n (q && richArgs cs ss (A.expr σ) Γ As es) σ
            (F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)) ((param_ids ps).zip As ++ Γ) b
        | _ => false) || q && richArgs cs ss (A.expr σ) Γ As es && V f && A.expr σ Γ f && match ty f with
          | some (.FunctionType Ts _) => ebeqs As Ts
          | _ => false
      | none => false
    | .FunctionInvocation f tps es => es.all V && match tcL cs ss GT σ Γ es with
      | some As => W.any (fun w => w.1 == .DefinedFun f && ebeqs tps w.2.1 && ebeqs As w.2.2) &&
          (!As.any arrowTy || q && arrowArgs (A.expr σ) Γ As es) ||
        q && richArgs cs ss (A.expr σ) Γ As es && A.call σ f tps As ||
        let θ := erase_all (tps.map (esubst fun x => σ.lookup x))
        match lookup_fun fs f with
        | .Ok (.FunDef _ tparams xs _ _ b) => (match findInst GT f θ with
          | some (Ts, _) => xs.length == As.length && ebeqs As (erase_all Ts) &&
            valuedIn (if tps.isEmpty then W else W.filter (·.2.1.isEmpty)) fs cs ss GT A n
              (tps.isEmpty && (q && richArgs cs ss (A.expr σ) Γ As es)) (tparams.zip θ) {} (xs.zip Ts) b
          | none => false)
        | _ => false
      | none => false
    | .UninterpretedCall f tps es => es.all V && match tcL cs ss GT σ Γ es with
      | some As => W.any (fun w => w.1 == .UninterpretedFun f && ebeqs tps w.2.1 && ebeqs As w.2.2) &&
          (!As.any arrowTy || q && arrowArgs (A.expr σ) Γ As es) ||
        q && richArgs cs ss (A.expr σ) Γ As es && tps.isEmpty && A.unint f As
      | none => false
    | _ => false

/-- The expression has a value, as found within `n` of its nested expressions and calls. -/
def valuedR (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (A : RichOn) :
    Nat → Bool → List (Id × Ty) → Known → List (Id × Ty) → Expr → Bool :=
  valuedIn [] fs cs ss GT A

/-- What `valuedR` needs of the expressions of `A`: `R` says of the values of each type that they are
rich, and `E` of environments that their values of the types of the variables are. -/
structure Rich (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
    (A : RichOn) (R : Ty → Value → Prop)
    (E : List (Id × Ty) → List Binding → Prop) (N : Prop := True) : Prop where
  fo : ∀ T v, FoTy P T → foKeys (pCs P) (pSs P) T = true → TCV O P T v → R T v
  nil : E [] []
  bind : ∀ Γ vs ids Ts xs bs, E Γ vs → List.Forall₂ R (erase_all Ts) xs → bind_all ids xs = .Ok bs →
    E (ids.zip Ts ++ Γ) (append_env bs vs)
  trim : ∀ Γ vs e, E Γ vs → E Γ (sort_bindings (trim_vars e [] vs))
  eval : ∀ σ Γ e T tys vs m v Γ0 vs0, A.expr σ Γ e = true → tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → (σ = [] → tys = []) → TyAgree σ tys → N ∨ tys = [] → CtxV O P Γ vs → CtxBound Γ vs e → E Γ vs →
    eval O P true m (.Env tys vs) e = .Ok v → R T v
  app : ∀ Ts U w xs, R (.FunctionType Ts U) w → List.Forall₂ R Ts xs → ∃ r, Has O P w xs r
  interp : ∀ f As xs, A.unint f As = true → List.Forall₂ R As xs → ∃ n r, callInterp O P true n f [] [] xs = .Ok r
  call : ∀ σ tys f tps As xs, A.call σ f tps As = true → (σ = [] → tys = []) → List.Forall₂ R As xs →
    ∃ n r, call O P true n f tps tys xs = .Ok r

/-- First-order values are rich, where no expression is of `A`. -/
theorem rich_none {GT : List (Callee × List Ty × List Ty × Ty)} :
    Rich O P GT noRich (fun T v => FoTy P T ∧ TCV O P T v) fun _ _ => True where
  fo _ _ h1 _ h2 := ⟨h1, h2⟩
  nil := trivial
  bind _ _ _ _ _ _ _ _ _ := trivial
  trim _ _ _ _ := trivial
  eval _ _ _ _ _ _ _ _ _ _ h := by simp [noRich] at h
  app _ _ _ _ h := by simp [FoTy, foTy] at h
  interp _ _ _ h := by simp [noRich] at h
  call _ _ _ _ _ _ h := by simp [noRich] at h

/-- The call of a function of the program, or the one of the interpretation of an uninterpreted function,
at the type arguments `tps`. -/
noncomputable def calleeCall (O : Oracle) (P : Program) (n : Int) (g : Callee) (tps : List Ty)
    (xs : List Value) : Result Value :=
  match g with
  | .DefinedFun f => call O P true n f tps [] xs
  | .UninterpretedFun f => callInterp O P true n f tps [] xs
  | .Assumption .. => .Stuck

/-- The function values among the values `xs`, of the types `Ts`, are of `R`. -/
def ArrowArgs (R : Ty → Value → Prop) (Ts : List Ty) (xs : List Value) : Prop :=
  List.Forall₂ (fun T x => arrowTy T = true → R T x) Ts xs

/-- The functions of `W`, at the type arguments that it gives, have values at every argument of the types
that it gives, of which the function values are of `R`. -/
def CallsV (O : Oracle) (P : Program) (R : Ty → Value → Prop) (W : List (Callee × List Ty × List Ty)) : Prop :=
  ∀ q ∈ W, ∀ xs, TCVL O P q.2.2 xs → ArrowArgs R q.2.2 xs → ∃ n r, calleeCall O P n q.1 q.2.1 xs = .Ok r

theorem arrowArgs_none {R : Ty → Value → Prop} : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    Ts.any arrowTy = false → ArrowArgs R Ts xs
  | [], _, h, _ => by cases h; exact .nil
  | T :: Ts, _, h, hT => by
    cases h with
    | cons _ hs =>
      rw [List.any_cons, Bool.or_eq_false_iff] at hT
      exact .cons (fun h => by rw [hT.1] at h; cases h) (arrowArgs_none hs hT.2)

theorem callsV_append {R : Ty → Value → Prop} {W W' : List (Callee × List Ty × List Ty)} (h : CallsV O P R W)
    (h' : CallsV O P R W') : CallsV O P R (W ++ W') := fun q hq =>
  (List.mem_append.mp hq).elim (h q) (h' q)

/-- A call of a function of the program without type arguments reads no type bindings. -/
theorem call_no_tys {n : Int} {f : Id} {tenv : List TypeBinding} {xs : List Value} :
    call O P true n f [] [] xs = call O P true n f [] tenv xs := by
  obtain ⟨_, _, _, _, _, _⟩ := P
  have h : ∀ tparams : List Id, bind_types tparams [] ([] : List TypeBinding) = bind_types tparams [] tenv := fun tparams => by
    cases tparams <;> simp [bind_types]
  unfold call
  simp only [h]

/-- A call of an uninterpreted function without type arguments reads no type bindings. -/
theorem callInterp_no_tys (hO : O.SoundRest) {n : Int} {f : Id} {tenv : List TypeBinding} {xs : List Value} :
    callInterp O P true n f [] [] xs = callInterp O P true n f [] tenv xs := by
  obtain ⟨_, _, _, _, _, _⟩ := P
  unfold callInterp
  simp only [hO.resolve_all, erase_all]

/-- The call of the interpretation of an uninterpreted function is the application of its closure. -/
theorem callInterp_of_apply {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {x : FunctionTypes} {n : Int} {f g : Id} {tps θ : List Ty} {tenv : List TypeBinding}
    {ids : List Id} {pts : List Ty} {rt : Ty} {b : Expr}
    (hl : lookup_interpretation is f (erase_all (O.resolve_all tenv tps)) = .Ok (.Interpretation g θ ids pts rt b))
    {ps : List Param} (hp : param_ids ps = ids) {xs : List Value} {v : Value}
    (h : apply O (.Program fs cs ss is eq x) true n (.ClosureV ps b (.Env [] [])) xs = .Ok v) :
    callInterp O (.Program fs cs ss is eq x) true n f tps tenv xs = .Ok v := by
  unfold callInterp
  rw [apply] at h
  split at h
  · cases h
  next hn =>
  rw [dite_eq_right hn]
  simp only [hl]
  rw [hp] at h
  split at h
  · next hb => simp only [hb]; simpa only [append_env_list, List.append_nil] using h
  all_goals cases h

/-- The application of the closure of an interpretation is a call of its function. -/
theorem apply_of_callInterp {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {x : FunctionTypes} {n : Int} {f g : Id} {tps θ : List Ty} {tenv : List TypeBinding}
    {ids : List Id} {pts : List Ty} {rt : Ty} {b : Expr}
    (hl : lookup_interpretation is f (erase_all (O.resolve_all tenv tps)) = .Ok (.Interpretation g θ ids pts rt b))
    {ps : List Param} (hp : param_ids ps = ids) {xs : List Value} {v : Value}
    (h : callInterp O (.Program fs cs ss is eq x) true n f tps tenv xs = .Ok v) :
    apply O (.Program fs cs ss is eq x) true n (.ClosureV ps b (.Env [] [])) xs = .Ok v := by
  unfold callInterp at h
  rw [apply]
  split at h
  · cases h
  next hn =>
  rw [dite_eq_right hn]
  simp only [hl] at h
  rw [hp]
  split at h
  · next hb => simp only [hb]; simpa only [append_env_list, List.append_nil] using h
  all_goals cases h

set_option maxHeartbeats 800000 in
/-- An expression of `valuedR` has a value, where the type parameters of `σ` are bound as in `tys`. -/
theorem valuedIn_sound [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {W : List (Callee × List Ty × List Ty)} {R : Ty → Value → Prop} (hW : CallsV O P R W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {A : RichOn}
    {E : List (Id × Ty) → List Binding → Prop} {N : Prop} (hA : Rich O P GT A R E N) :
    ∀ (n : Nat) (q : Bool) {σ : List (Id × Ty)} {tys : List TypeBinding} 
      (_ : ((∀ w ∈ W, w.2.1 = []) ∧ (q = true → N) ∨ tys = []) ∧ (σ = [] → tys = []))
      (_ : TyAgree σ tys)
      (F : Known) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ e = true →
      LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxV O P Γ vs → CtxBound Γ vs e → KnownV (.admitted O P) O P tys F vs →
      (q = true → E Γ vs) → Val (.admitted O P) O P GT σ tys Γ vs e
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [valuedIn] at h
  | n + 1, q, σ, tys, hwt, hag, F, Γ, e, vs, Γ0, vs0, h, hL, hRt, hV, hB, hF, hE => by
    replace hE : q = true → E Γ vs ∧ (N ∨ tys = []) := fun h => ⟨hE h, hwt.1.imp_left fun h' => h'.2 h⟩
    have hwt' : ∀ b, ((∀ w ∈ W, w.2.1 = []) ∧ ((q && b) = true → N) ∨ tys = []) ∧ (σ = [] → tys = []) := fun b =>
      ⟨hwt.1.imp_left fun h => ⟨h.1, fun h' => h.2 (Bool.and_eq_true_iff.mp h').1⟩, hwt.2⟩
    -- it has a value, whose type is that of the expression
    suffices hv : ∃ v m, eval O P true m (.Env tys vs) e = .Ok v by
      obtain ⟨v, m, hm⟩ := hv
      refine ⟨v, ⟨m, hm⟩, fun T hT => ?_⟩
      have := tcva_eval_sub hO.rest hO.call m hGT hT hL hRt hV hB hag v hm
      rwa [tcE_erased' hT] at this
    have IH : ∀ {a : Expr}, valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → Val (.admitted O P) O P GT σ tys Γ vs a :=
      fun ha hs hk => valuedIn_sound hO hW hGT hA n q hwt hag F Γ _ vs ha (hL.kid hk) hRt hV (fun x hx => hB x (hs x hx)) hF fun h => (hE h).1
    have IHL : ∀ {es : List Expr}, es.all (valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ) = true →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        (_ : ∀ a ∈ es, a ∈ valKids e := by kid_mem) →
        ∀ a ∈ es, Val (.admitted O P) O P GT σ tys Γ vs a := fun ha hs hk a hm =>
      IH (List.all_eq_true.mp ha a hm) (fun x hx => hs x (occurs_free_exprs_of_mem hx hm)) (hk a hm)
    have two : ∀ {f : Ty → Bool} {a b : Expr},
        (bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ b) &&
          valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ a && valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ b) = true →
        (∀ x, occurs_free x a = true ∨ occurs_free x b = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → (_ : b ∈ valKids e := by kid_mem) →
        ∃ T v w, f T = true ∧ TCV O P T v ∧ TCV O P T w ∧ ∃ m,
          eval O P true m (.Env tys vs) a = .Ok v ∧ eval O P true m (.Env tys vs) b = .Ok w := by
      intro f a b h hs ka kb
      simp only [Bool.and_eq_true] at h
      exact val_two hO h.1.1 (IH h.1.2 (fun x hx => hs x (.inl hx)) ka)
        (IH h.2 (fun x hx => hs x (.inr hx)) kb)
    have one : ∀ {f : Ty → Bool} {a : Expr},
        (bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ a) &&
          valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ a) = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) →
        ∃ T v, f T = true ∧ TCV O P T v ∧ ∃ m, eval O P true m (.Env tys vs) a = .Ok v := by
      intro f a h hs ka
      obtain ⟨T, v, _, hT, hv, _, m, h1, _⟩ := two (a := a) (b := a) (by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h, h.2⟩) (fun x hx => hs x (hx.elim id id)) ka ka
      exact ⟨T, v, hT, hv, m, h1⟩
    have typed : ∀ {a : Expr} {T : Ty}, tcE (pCs P) (pSs P) GT σ Γ a = some T →
        valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) →
        ∃ v m, eval O P true m (.Env tys vs) a = .Ok v ∧ TCV O P T v := by
      intro a T hT ha hs ka
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH ha hs ka
      exact ⟨v, m, hm, hv T hT⟩
    -- arguments of `A` and first-order ones have rich values
    have rich : ∀ {As : List Ty} {es : List Expr} {xs : List Value} {m : Int},
        richArgs (pCs P) (pSs P) (A.expr σ) Γ As es = true → tcL (pCs P) (pSs P) GT σ Γ es = some As →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        (∀ a ∈ es, LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ a) → TCVL O P As xs →
        eval_list O P true m (.Env tys vs) es = .Ok xs → E Γ vs ∧ (N ∨ tys = []) → List.Forall₂ R As xs := by
      intro As es
      induction es generalizing As with
      | nil =>
        intro xs m _ hAs _ _ hx _ _
        cases hAs; cases hx; exact .nil
      | cons a es ih =>
        intro xs m hr hAs hs hLs hx hm hEv
        simp only [tcL] at hAs
        split at hAs
        · next T Ts h1 h2 =>
          cases hAs
          cases hx with
          | cons hx hxs =>
          simp only [richArgs, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
            Bool.or_eq_true] at hr
          rw [eval_list] at hm
          split at hm
          · next v hv =>
            split at hm
            · next vs' hvs =>
              cases hm
              refine .cons (hr.1.elim (fun h => hA.fo _ _ (foArg_fo h) (foArg_keys h) hx) fun h =>
                hA.eval σ Γ a T tys vs m _ Γ0 vs0 h h1 (hLs a (.head _)) hRt hwt.2 hag hEv.2 hV (fun x hx => hB x (hs x ?_)) hEv.1 hv)
                (ih hr.2 h2 (fun x hx => hs x ?_) (fun a ha => hLs a (.tail _ ha)) hxs hvs hEv)
              · simp [occurs_free_exprs, hx]
              · simp [occurs_free_exprs, hx]
            all_goals cases hm
          all_goals cases hm
        · cases hAs
    -- the function values among the arguments are rich
    have arrows : ∀ {As : List Ty} {es : List Expr} {xs : List Value} {m : Int},
        (!As.any arrowTy || q && arrowArgs (A.expr σ) Γ As es) = true → tcL (pCs P) (pSs P) GT σ Γ es = some As →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        (∀ a ∈ es, LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ a) → TCVL O P As xs →
        eval_list O P true m (.Env tys vs) es = .Ok xs → ArrowArgs R As xs := by
      intro As es xs m hr hAs hs hLs hx hm
      rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hr
      rcases hr with hr | ⟨hq, hr⟩
      · exact arrowArgs_none hx hr
      induction es generalizing As xs with
      | nil => cases hAs; cases hx; exact .nil
      | cons a es ih =>
        simp only [tcL] at hAs
        split at hAs
        · next T Ts h1 h2 =>
          cases hAs
          cases hx with
          | cons hx hxs =>
          simp only [arrowArgs, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
            Bool.or_eq_true, Bool.not_eq_true'] at hr
          rw [eval_list] at hm
          split at hm
          · next v hv =>
            split at hm
            · next vs' hvs =>
              cases hm
              refine .cons (fun hT => hr.1.elim (fun h => by rw [hT] at h; cases h) fun h =>
                hA.eval σ Γ a T tys vs m _ Γ0 vs0 h h1 (hLs a (.head _)) hRt hwt.2 hag (hE hq).2 hV (fun x hx => hB x (hs x ?_)) (hE hq).1 hv)
                (ih h2 (fun x hx => hs x ?_) (fun a ha => hLs a (.tail _ ha)) hxs hvs hr.2)
              · simp [occurs_free_exprs, hx]
              · simp [occurs_free_exprs, hx]
            all_goals cases hm
          all_goals cases hm
        · cases hAs
    have up := fun {m k : Int} {a : Expr} {v : Value} (hm : m ≤ k) =>
      eval_up (P := P) (env := .Env tys vs) (e := a) (v := v) hO hm
    -- the same where more is known
    have IH' : ∀ {K : Known} {a : Expr}, KnownV (.admitted O P) O P tys K vs →
        valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ K Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → Val (.admitted O P) O P GT σ tys Γ vs a :=
      fun hK ha hs hk => valuedIn_sound hO hW hGT hA n q hwt hag _ Γ _ vs ha (hL.kid hk) hRt hV
        (fun x hx => hB x (hs x hx)) hK fun h => (hE h).1
    cases hk : F.hasVal e
    rotate_left
    · exact Known.hasVal_ok hF hk
    unfold valuedIn at h
    simp only [hk, Bool.false_or] at h
    cases e <;> simp only [Bool.false_eq_true] at h
    case Variable x =>
      obtain ⟨a, ha⟩ := (hB x (by simp [occurs_free])).1 h
      exact ⟨a, 0, by simp [eval, env_vars, ha]⟩
    case IntegerLiteral | BooleanLiteral | UnitLiteral | CharLiteral | StringLiteral | BVLiteral
        | FPLiteral | Lambda | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
        | RoundTowardNegative | RoundTowardZero => exact ⟨_, 0, by rw [eval]⟩
    case FractionLiteral p d =>
      have hd : d ≠ 0 := by simpa using h
      exact ⟨_, 0, by rw [eval, real, dite_eq_right hd]⟩
    case Let y v b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      split at h
      rotate_left
      · cases h
      next T hT =>
      obtain ⟨w, ⟨m, hm⟩, hw⟩ := valuedIn_sound hO hW hGT hA n q hwt hag F Γ _ vs hv
        hL.letA hRt hV (fun x hx => hB x (by simp [occurs_free, hx])) hF fun h => (hE h).1
      have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedIn_sound hO hW hGT hA n _ (hwt' _) hag _ _ b (.Binding y w :: vs) h
        (hL.letV hT) (hRt.cons y T w)
        (ctxV_cons hV y (by rw [tcE_erased' hT]; exact hw T hT))
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (knownV_keep hF fun x hx => by
          have hxy : x ≠ y := by simpa using hx
          simp [lookup_var, hxy])
        (fun hq => by
          simp only [Bool.and_eq_true] at hq
          have := hA.bind Γ vs [y] [T] [w] _ (hE hq.1).1 (by
            rw [erase_all_cons, tcE_erased' hT]
            exact rich (es := [v]) (m := m) hq.2 (by simp only [tcL, hT, erase_all_nil]) (fun x hx => by
              simp only [occurs_free_exprs, Bool.or_false] at hx; simp [occurs_free, hx])
              (fun a ha => by
                obtain rfl := List.mem_singleton.1 ha
                exact hL.letA) (.cons (hw T hT) .nil) (by simp only [eval_list, hm]) (hE hq.1)) hb1
          simpa [append_env] using this)
      refine ⟨r, max m k, ?_⟩
      rw [eval, eval_up hO (le_max_left m k) hm]
      exact eval_up hO (le_max_right m k) hk
    case IfExpr c t f =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨b, m, hm⟩ := val_bool hc (IH h1 fun x hx => by simp [occurs_free, hx])
      cases b
      · obtain ⟨w, ⟨l, hl⟩, -⟩ := IH' (knownV_assume hF hm) h3 fun x hx => by simp [occurs_free, hx]
        refine ⟨w, max m l, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
        exact eval_up hO (le_max_right m l) hl
      · obtain ⟨v, ⟨k, hk⟩, -⟩ := IH' (knownV_assume hF hm) h2 fun x hx => by simp [occurs_free, hx]
        refine ⟨v, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
        exact eval_up hO (le_max_right m k) hk
    case And es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV (.admitted O P) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun F a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ a) true K l = true →
          ∃ v m, eval_and O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_and]⟩
        | cons a l ih =>
          intro K hK hl h
          simp only [inTurn, Bool.and_eq_true] at h
          have ha := hl a (.head _)
          obtain ⟨b, m, hm⟩ := val_bool h.1.1 (IH' hK h.1.2 fun x hx => by
            simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
          cases b
          · exact ⟨.BoolV false, m, by rw [eval_and]; simp [eval_bool, hm]⟩
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h.2
            refine ⟨v, max m k, ?_⟩
            rw [eval_and]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
            exact (up_and hO (le_max_right m k) l) hk
      obtain ⟨v, m, hm⟩ := H es F hF (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    case Or es =>
      have H : ∀ (l : List Expr) (K : Known), KnownV (.admitted O P) O P tys K vs → (∀ a ∈ l, a ∈ es) →
          inTurn (fun F a => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ a) &&
            valuedIn W (pFs P) (pCs P) (pSs P) GT A n q σ F Γ a) false K l = true →
          ∃ v m, eval_or O P true m (.Env tys vs) l = .Ok v := by
        intro l
        induction l with
        | nil => exact fun _ _ _ _ => ⟨_, 0, by rw [eval_or]⟩
        | cons a l ih =>
          intro K hK hl h
          simp only [inTurn, Bool.and_eq_true] at h
          have ha := hl a (.head _)
          obtain ⟨b, m, hm⟩ := val_bool h.1.1 (IH' hK h.1.2 fun x hx => by
            simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
          cases b
          · obtain ⟨v, k, hk⟩ := ih _ (knownV_assume hK hm) (fun c hc => hl c (.tail _ hc)) h.2
            refine ⟨v, max m k, ?_⟩
            rw [eval_or]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, Bool.false_eq_true, dite_false]
            exact (up_or hO (le_max_right m k) l) hk
          · exact ⟨.BoolV true, m, by rw [eval_or]; simp [eval_bool, hm]⟩
      obtain ⟨v, m, hm⟩ := H es F hF (fun _ h => h) h
      exact ⟨v, m, by rw [eval]; exact hm⟩
    case Implies a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
      obtain ⟨c, m, hm⟩ := val_bool ha (IH h1 fun x hx => by simp [occurs_free, hx])
      cases c
      · exact ⟨_, m, by rw [eval]; simp [eval_bool, hm]; rfl⟩
      · obtain ⟨d, k, hk⟩ := val_bool hb (IH' (knownV_assume hF hm) h2 fun x hx => by
          simp [occurs_free, hx])
        refine ⟨.BoolV d, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk,
          dite_true]
    case Not a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_bool h.1 (IH h.2 fun x hx => by simp [occurs_free, hx])
      exact ⟨_, m, by rw [eval]; simp only [eval_bool, hm]; rfl⟩
    case Equals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, this⟩ := value_eq_ok_fo (n := m) hO.rest hT (tcv_valTy hv) (tcv_valTy hw)
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, this]; rfl⟩
    case Plus a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case Minus a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case Times a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.2.1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case UMinus a =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two (a := a) (b := a) (by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h, h.2⟩) fun x hx => by
          simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.2.2
      exact ⟨r, m, by rw [eval]; simp only [h1, hr]⟩
    case Division a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := numTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := num_div hT hv hw (nzK_sem hO hF hV hn (IH h2 fun x hx => by simp [occurs_free, hx]) e2)
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case Remainder a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).2.1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := ebeq .IntegerType) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := (int_rem hT hv hw (nzK_sem hO hF hV hn (IH h2 fun x hx => by simp [occurs_free, hx]) e2)).1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case Modulo a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).2.2
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := ebeq .IntegerType) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := (int_rem hT hv hw (nzK_sem hO hF hV hn (IH h2 fun x hx => by simp [occurs_free, hx]) e2)).2
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b
        | BVLShiftRight a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
      exact ⟨_, m, by
        rw [eval]
        simp only [e1, e2, bv_binary, same_bv, decide_true, Bool.and_self, dite_true]
        rfl⟩
    case BVNot a | BVNarrowingCast a _ | BVWideningCast a _ | BVToInt a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨s, k, x, y, rfl, -, -⟩ := bv_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1, bv_cast]; rfl⟩
    case BVUnsignedToSigned a | BVSignedToUnsigned a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      have hb : bvTy T = true := by clear * - hT; cases T <;> simp [bvTy] at hT ⊢
      obtain ⟨s, k, x, y, rfl, -, rfl⟩ := bv_vals hb hv hv
      cases s <;> simp at hT
      exact ⟨_, m, by rw [eval]; simp only [e1]; rfl⟩
    case IntToBV w s a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_int h.1 (IH h.2 fun x hx => by simpa [occurs_free] using hx)
      exact ⟨_, m, by rw [eval]; simp only [eval_int, hm]; rfl⟩
    case FPAdd r a b | FPSub r a b | FPMul r a b | FPDiv r a b =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      exact ⟨_, max k m, by
        rw [eval]
        simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1, up (le_max_right k m) e2,
          fp_binary, and_self, dite_true]
        rfl⟩
    case FPFMA r a b c =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hr, h0⟩, h⟩, h'⟩ := h
      obtain ⟨c', k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨T', v', w', hT', hv', hw', m', e1', e3⟩ := two h' fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      obtain ⟨e', s', x', z, rfl, rfl⟩ := fp_vals hT' hv' hw'
      have h1 : m ≤ max k (max m m') := by omega
      have h2 : m' ≤ max k (max m m') := by omega
      have := up h1 e1
      rw [up h2 e1'] at this
      cases this
      exact ⟨_, max k (max m m'), by
        rw [eval]
        simp only [eval_rm, up (le_max_left k _) hk, up h1 e1, up h1 e2, up h2 e3, and_self, dite_true]
        rfl⟩
    case FPMax a b | FPMin a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      exact ⟨_, m, by rw [eval]; simp only [e1, e2, fp_binary, and_self, dite_true]; rfl⟩
    case FPEquals a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b
        | FPGreaterEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      rw [exists_comm]
      refine ⟨m, ?_⟩
      rw [eval]
      simp only [e1, e2, fp_rel, and_self, dite_true]
      split <;> exact ⟨_, rfl⟩
    case FPUMinus a | FPAbs a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1]; rfl⟩
    case FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a
        | FPIsSubnormal a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1, fp_class]; rfl⟩
    case FPRound r a | Sqrt r a =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, max k m, by
        rw [eval]
        simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1]
        rfl⟩
    case FPCast e s r a =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simp [occurs_free, hx]
      obtain ⟨y, hy⟩ : ∃ y, fp_cast c e s v = .Ok y := by
        cases T <;> simp only [castTy, Bool.false_eq_true] at hT <;> cases hv <;> rename_i hv <;>
          cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> simp only [fp_cast]
        all_goals repeat' split
        all_goals exact ⟨_, rfl⟩
      refine ⟨.FPV e s y, max k m, ?_⟩
      rw [eval]
      simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1, hy]
    case SubString a b c =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨x, m, hm⟩ := val_string ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨y, k, hk⟩ := val_int hb (IH h2 fun x hx => by simp [occurs_free, hx])
      obtain ⟨z, l, hl⟩ := val_int hc (IH h3 fun x hx => by simp [occurs_free, hx])
      have h1 : m ≤ max m (max k l) := by omega
      have h2 : k ≤ max m (max k l) := by omega
      have h3 : l ≤ max m (max k l) := by omega
      rw [exists_comm]
      refine ⟨max m (max k l), ?_⟩
      rw [eval]
      simp only [eval_string, eval_int, up h1 hm, up h2 hk, up h3 hl]
      split <;> exact ⟨_, rfl⟩
    case SetAdd a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound hU
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨ys, hy⟩ := insert_val hO.rest hC hx hw
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hy]
        rfl⟩
    case SubsetOf a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := subset_val hO.rest hC hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetIntersection a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := filter_val hO.rest hC (keep := true) hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetUnion a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound hU
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := insert_all_val hO.rest hC hx hy
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetDifference a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := filter_val hO.rest hC (keep := false) hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case ElementOfSet a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hw
      obtain ⟨b, hy⟩ := contains_val hO.rest hC hv hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hy]
        rfl⟩
    case BagAdd a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hw hx
      obtain ⟨ys, hy⟩ := bag_set_val hC hw (k := j + 1) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hj, hy]
        rfl⟩
    case MultiplicityInBag a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hw
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hv hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hj]
        rfl⟩
    case BagIntersection a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_merge_val hO.rest hC (op := .IntersectionOp) hy (acc := []) (fun _ _ h => by cases h) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case BagUnion a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_add_all_val hO.rest hC hx hy
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case BagDifference a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_merge_val hO.rest hC (op := .DifferenceOp) hy (acc := []) (fun _ _ h => by cases h) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case MapApply a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K V K' ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hv
      obtain ⟨r, hr⟩ := map_get_val hO.rest hC (d := d) hw fun k w hm => (hx k w hm).1
      exact ⟨r, max m k, by
        rw [eval]
        simp only [up (le_max_left m k) hm, up (le_max_right m k) hk, hr]⟩
    case MapUpdated a b c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K V K' V' ha hb hd =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      simp only [Bool.and_eq_true] at hU
      obtain rfl := ebeq_sound hU.1.1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨u, l, hl, hu⟩ := typed hd h3 fun x hx => by simp [occurs_free, hx]
      have i1 : m ≤ max m (max k l) := by omega
      have i2 : k ≤ max m (max k l) := by omega
      have i3 : l ≤ max m (max k l) := by omega
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m (max k l))
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hv
      obtain ⟨ys, hy⟩ := map_put_val hC (v := u) hw fun k w hm => (hx k w hm).1
      exact ⟨_, max m (max k l), by
        rw [eval]
        simp only [up i1 hm, up i2 hk, up i3 hl, hy]
        rfl⟩
    case MapMerge a b c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K0 K V K2 V2 ha hb hd =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      simp only [Bool.and_eq_true] at hU
      obtain rfl := ebeq_sound hU.1.1.1
      obtain rfl := ebeq_sound hU.1.1.2
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨u, l, hl, hu⟩ := typed hd h3 fun x hx => by simp [occurs_free, hx]
      have i1 : m ≤ max m (max k l) := by omega
      have i2 : k ≤ max m (max k l) := by omega
      have i3 : l ≤ max m (max k l) := by omega
      have hC := cmp_fo (P := P) (A := .admitted O P) hO hc (max m (max k l))
      obtain ⟨st, ks, rfl, hks, -⟩ := tcv_set hv
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hw
      obtain ⟨kt', t', ys, d', rfl, hy, -⟩ := tcv_map hu
      obtain ⟨rs, hr⟩ := map_without_val hO.rest hC hks (xs := ys) fun k w hm => (hy k w hm).1
      obtain ⟨zs, hz⟩ := map_take_val hO.rest hC (xs := xs) (d := d) (fun k w hm => (hx k w hm).1) hks
        (all_map_without_kv (p := fun k _ => TCV O P _ k) hr fun k w hm => (hy k w hm).1)
      exact ⟨_, max m (max k l), by
        rw [eval]
        simp only [eval_set, up i1 hm, up i2 hk, up i3 hl, set_elems, hr, hz]
        rfl⟩
    case FiniteSet es base =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es base) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es base) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next As hAs =>
      split at hR
      rotate_left
      · cases hR
      next hA =>
      cases hR
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      have hr := fun h hEv => rich (es := es) h hAs (fun x hx => by simp [occurs_free, hx])
        (fun a ha => hL.kid (by simp [valKids, ha])) hx hm hEv
      obtain ⟨ys, hy⟩ := insert_all_val hO.rest (cmp_fo (P := P) (A := .admitted O P) hO hc m) (xs := [])
        (fun _ h => by cases h) (tcvl_same hx fun A hm => ebeq_sound (List.all_eq_true.mp hA A hm))
      exact ⟨_, m, by rw [eval]; simp only [hm, hy]; rfl⟩
    case FiniteBag es base =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag es base) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag es base) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next hP =>
      cases hR
      obtain ⟨m, hm⟩ := pairs_up (K := _) (V := .IntegerType) (O := O) (P := P) hO (env := .Env tys vs) fun k c hk => by
        have h0 := List.all_eq_true.mp h1 _ hk
        simp only [Bool.and_eq_true] at h0
        obtain ⟨t1, t2⟩ := tcP_mem (Bool.and_eq_true_iff.mp hP).2 hk
        exact ⟨typed t1 h0.1 fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hk],
          typed t2 h0.2 fun x hx => by simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hk]⟩
      obtain ⟨ys, hy⟩ := bag_entries_val (cmp_fo (P := P) (A := .admitted O P) hO hc m) hm (acc := []) (fun _ _ h => by cases h)
      exact ⟨_, m, by rw [eval]; simp only [hy]; rfl⟩
    case FiniteMap es d kt vt =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hc, h2⟩, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap es d kt vt) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap es d kt vt) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next V' hV' =>
      split at hR
      rotate_left
      · cases hR
      next hP =>
      cases hR
      simp only [Bool.and_eq_true] at hP
      obtain ⟨m, hm⟩ := pairs_up (O := O) (P := P) hO (env := .Env tys vs) fun k c hk => by
        have h0 := List.all_eq_true.mp h1 _ hk
        simp only [Bool.and_eq_true] at h0
        obtain ⟨t1, t2⟩ := tcP_mem hP.1.1 hk
        exact ⟨typed t1 h0.1 fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hk],
          typed t2 h0.2 fun x hx => by simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hk]⟩
      obtain ⟨v, k, hk, -⟩ := typed hV' h2 fun x hx => by simp [occurs_free, hx]
      have hm' := fun a c h => (hm a c h).imp
        (Exists.imp fun _ => And.imp_left (up (le_max_left m k)))
        (Exists.imp fun _ => And.imp_left (up (le_max_left m k)))
      obtain ⟨ys, hy⟩ := map_entries_val (cmp_fo (P := P) (A := .admitted O P) hO hc (max m k)) hm' (acc := []) (fun _ _ h => by cases h)
      exact ⟨_, max m k, by rw [eval]; simp only [hy, up (le_max_right m k) hk]; rfl⟩
    case LessThan a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hv hw).1
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case LessEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hv hw).2
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case GreaterThan a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hw hv).1
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case GreaterEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hw hv).2
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case StringLength a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_string h.1 (IH h.2 fun x hx => by simp [occurs_free, hx])
      exact ⟨_, m, by rw [eval]; simp only [eval_string, hm]; rfl⟩
    case StringConcat a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
      obtain ⟨c, m, hm⟩ := val_string ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨d, k, hk⟩ := val_string hb (IH h2 fun x hx => by simp [occurs_free, hx])
      refine ⟨.StringV (append_chars c d), max m k, ?_⟩
      rw [eval]
      simp only [eval_string, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk]
    case Tuple es =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨h1, As, hAs⟩ := h
      obtain ⟨xs, ⟨m, hm⟩, -⟩ := valued_list hO (IHL h1 fun x hx => by simpa [occurs_free] using hx) hAs
      exact ⟨_, m, by rw [eval]; simp only [hm]; rfl⟩
    case TupleSelect a i =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨T, hT⟩, h1⟩ := h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simpa [occurs_free] using hx
      simp only [tcE] at hT
      split at hT
      rotate_left
      · cases hT
      next Ts ha =>
      split at hT
      rotate_left
      · cases hT
      next hi =>
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple (hv _ ha)
      obtain ⟨r, hr⟩ := nth_get (xs := xs) hi (by
        rw [← tcvl_length hx]; exact (List.getElem?_eq_some_iff.mp hT).1)
      exact ⟨r, m, by rw [eval]; simp only [hm, hr]⟩
    case ADT c tps es =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨hc, h1⟩, As, hAs⟩ := h
      obtain ⟨xs, ⟨m, hm⟩, -⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      rw [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      swap
      · exact ctorLinT_ok hO hGT (fun _ T t xs h => h.2.1) (fun _ _ h => by cases h) hc hag hL hRt hV hB hF
          (IHL h1 fun x hx => by simp [occurs_free, hx]) hm
      refine ⟨.ADTV c (erase_all (O.resolve_all (env_types (.Env tys vs)) tps)) xs, m, ?_⟩
      rw [eval]
      simp only [hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      unfold plainCtor at hc
      simp only [pCs, pSs] at hc
      split at hc
      · next hk =>
        split at hc
        · next hs => simp only [construct, hk, hs]
        · cases hc
      · cases hc
    case IsConstructor a c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨T, hT⟩, h1⟩ := h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simpa [occurs_free] using hx
      simp only [tcE] at hT
      split at hT
      · next s tps ha =>
        cases hv _ ha with
        | base h => simp [baseV] at h
        | adt => exact ⟨_, m, by rw [eval]; simp only [hm]; rfl⟩
      · cases hT
    case ADTSelector a f =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next s tps ha =>
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨c, xs, Fs, rfl, hFs, hx⟩ := tcv_adt (hv _ ha)
      suffices hs : ∃ k s' fs r, lookup_ctor (pCs P) c = .Ok (.Constructor k s' fs) ∧
          select_field fs xs f = .Ok r by
        obtain ⟨k, s', fs, r, hk, hr⟩ := hs
        refine ⟨r, m, ?_⟩
        rw [eval]
        obtain ⟨_, cs, _, _, _, _⟩ := P
        simp only [pCs] at hk
        simp only [hm, hk, hr]
      unfold ctorTys at hFs
      split at hFs
      rotate_left
      · cases hFs
      next k s' fs _ tparams _ _ hk _ =>
      split at hFs
      rotate_left
      · cases hFs
      next hss =>
      cases hFs
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      have hf := List.all_eq_true.mp h _ (lookup_ctor_mem' hk)
      have hck : k = c := lookup_ctor_name hk
      have hnc : F.notCtor a k = false := by
        cases hn : F.notCtor a k
        · rfl
        · exact absurd hck.symm (Known.notCtor_ok hO hF hn hm)
      simp only [hss.1, bne_self_eq_false, Bool.false_or, hnc] at hf
      obtain ⟨r, hr⟩ := select_field_any (xs := xs) (by
        rw [← tcvl_length hx, erase_all_len, List.length_map]) hf
      exact ⟨k, s', fs, r, hk, hr⟩
    case Application f es =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      have hr := fun h hEv => rich (es := es) h hAs (fun x hx => by simp [occurs_free, hx])
        (fun a ha => hL.kid (by simp [valKids, ha])) hx hm hEv
      -- the function value has a value at them
      suffices hf : ∃ w k r, eval O P true k (.Env tys vs) f = .Ok w ∧ Has O P w xs r by
        obtain ⟨w, k, r, hw, l, hl⟩ := hf
        refine ⟨r, max (max m k) l, ?_⟩
        rw [eval, eval_up hO (le_trans (le_max_right m k) (le_max_left _ l)) hw]
        simp only [(up_list hO (le_trans (le_max_left m k) (le_max_left _ l)) es) hm]
        exact (hO.apply (le_max_right _ l) w xs).ok hl
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      rotate_left
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨hq, ha⟩, hf⟩, hAf⟩, h⟩ := h
        split at h
        rotate_left
        · cases h
        next Ts U hT =>
        obtain rfl := ebeqs_sound h
        have hs : ∀ x, occurs_free x f = true → occurs_free x (.Application f es) = true :=
          fun x hx => by simp [occurs_free, hx]
        obtain ⟨w, ⟨k, hw⟩, -⟩ := IH hf hs
        obtain ⟨r, hr⟩ := hA.app _ _ _ _ (hA.eval σ Γ f _ tys vs k w Γ0 vs0 hAf hT
          (hL.kid (by simp [valKids])) hRt hwt.2 hag (hE hq).2 hV
          (fun x hx => hB x (hs x hx)) (hE hq).1 hw) (hr ha (hE hq))
        exact ⟨w, k, r, hw, hr⟩
      split at h
      · next x =>
        split at h
        rotate_left
        · cases h
        next Ts hTs =>
        simp only [Bool.and_eq_true] at h
        obtain rfl := ebeqs_sound h.2
        obtain ⟨w, hw⟩ := (hB x (by simp [occurs_free])).1 h.1
        obtain ⟨r, hr⟩ := hF.funs x _ w hTs hw xs hx
        exact ⟨w, 0, r, by simp [eval, env_vars, hw], hr⟩
      · next ps b =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
        obtain ⟨⟨hl, T, hT⟩, h⟩ := h
        obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
        have hocc : ∀ x, mem_id x (param_ids ps) = false → occurs_free x b = true →
            occurs_free x (.Lambda ps b) = true := fun x h1 h2 => by simp [occurs_free, h1, h2]
        have hB' : CtxBound Γ vs (.Lambda ps b) := fun x hx => hB x (by
          rw [occurs_free, hx, Bool.true_or])
        have hLb : LamsAt (.admitted O P) P GT σ Γ tys (sort_bindings (trim_vars (.Lambda ps b) [] vs))
            ((param_ids ps).zip As ++ Γ) b := by
          simp only [tcE, hAs] at hT
          split at hT
          rotate_left
          · cases hT
          next Ts' U' As' hU hA' =>
          cases hA'
          obtain ⟨V, hb, he⟩ := Option.map_eq_some_iff.mp (ite_none_some hU)
          cases he
          split at hT
          rotate_left
          · cases hT
          next he =>
          have he := ebeqs_sound he
          subst he
          exact lamsAt_apply (tys := tys) hGT hb hB'.trim (ctxV_trim hV _) hag
            (hL.at (.kid (by simp [valKids]) .lam) hb hag hB'.trim (ctxV_trim hV _)
              (hRt.at fun x hx => Inox.Canon.lookup_sort_trim hx vs))
        obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedIn_sound hO hW hGT hA n _ (hwt' _) hag _ _ b
          (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) h hLb
          (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hl hbs)
          (ctxV_bind (ctxV_trim hV _) (by rw [tcL_erased' hAs]; exact hx) hbs)
          (CtxBound.bind hl hbs fun x h1 h2 => hB'.trim x (hocc x h1 h2))
          (knownV_keep hF fun x hx => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
            rw [Inox.Bridge.lookup_bind_not _ hbs fun hm => by
              simp [Inox.Canon.mem_id_iff.mpr hm] at hx]
            exact Inox.Canon.lookup_sort_trim hx.1 vs)
          (fun hq => by
            simp only [Bool.and_eq_true] at hq
            exact hA.bind _ _ _ _ _ _ (hA.trim _ _ _ (hE hq.1).1)
              (by rw [tcL_erased' hAs]; exact hr hq.2 (hE hq.1)) hbs)
        refine ⟨_, 0, r, by rw [eval], max k 0 + 1, ?_⟩
        have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
        simp only [apply, capture, hn, hbs, dite_false, add_sub_cancel_right]
        exact eval_up hO (le_max_left _ _) hk
      · cases h
    case FunctionInvocation f tps es =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      have hr := fun h hEv => rich (es := es) h hAs (fun x hx => by simp [occurs_free, hx])
        (fun a ha => hL.kid (by simp [valKids, ha])) hx hm hEv
      replace h := (or_congr_left (Bool.or_eq_true _ _).to_iff).1 (Bool.or_eq_true _ _ ▸ h)
      rcases h with (h | h) | h
      · obtain ⟨h, ha⟩ := Bool.and_eq_true_iff.mp h
        replace ha := arrows ha hAs (fun x hx => by simp [occurs_free, hx])
          (fun a ha => hL.kid (by simp [valKids, ha])) hx hm
        obtain ⟨w, hq, h⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hf, hθ⟩, hAw⟩ := h
        obtain rfl := ebeqs_sound hθ
        obtain ⟨k, r, hr'⟩ := hW w hq xs (ebeqs_sound hAw ▸ hx) (ebeqs_sound hAw ▸ ha)
        rw [hf] at hr'
        simp only [calleeCall] at hr'
        have hr : call O P true k f w.2.1 tys xs = .Ok r := by
          rcases hwt.1 with h | rfl
          · rw [h.1 w hq] at hr' ⊢; rw [← call_no_tys]; exact hr'
          · exact hr'
        refine ⟨r, max m k, ?_⟩
        rw [eval, up_list hO (le_max_left _ _) es hm]
        exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hr
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hq, hri⟩, hA'⟩ := h
        obtain ⟨k, r, hr⟩ := hA.call σ tys f tps As xs hA' hwt.2 (hr hri (hE hq))
        refine ⟨r, max m k, ?_⟩
        rw [eval, up_list hO (le_max_left _ _) es hm]
        exact (hO.call _ _ _ (le_max_right _ _) _ _ _ _).ok hr
      split at h
      rotate_left
      · cases h
      next g' tparams ids ptys res b hg =>
      split at h
      rotate_left
      · cases h
      next Ts U hfi =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, hAT⟩, h⟩ := h
      have hAT := ebeqs_sound hAT
      have hlT : ids.length = Ts.length := by rw [hl, hAT, erase_all_len]
      -- the program's own functions make closures that the semantics admits
      obtain ⟨hTO, hLb⟩ := lamsOk_call (A := .admitted O P) hGT hfi hg
      have hTO := hTO (tyAgree_map hag tps)
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
      have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
      have hW' : CallsV O P R (if tps.isEmpty then W else W.filter (·.2.1.isEmpty)) := by
        split
        · exact hW
        · exact fun q hq => hW q (List.mem_filter.mp hq).1
      have hw : ((∀ w ∈ (if tps.isEmpty then W else W.filter (·.2.1.isEmpty)), w.2.1 = []) ∧
          ((tps.isEmpty && (q && richArgs (pCs P) (pSs P) (A.expr σ) Γ As es)) = true → N) ∨
            bind_types tparams tps tys = []) := by
        cases tps with
        | nil => exact .inr (by cases tparams <;> simp [bind_types])
        | cons => exact .inl ⟨fun w hw => List.isEmpty_iff.mp (List.mem_filter.mp hw).2, fun h => by simp at h⟩
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedIn_sound hO hW' hGT hA n _ ⟨hw, hTO.1⟩ (tyAgree_bind hag tparams tps) {} (ids.zip Ts) b bs h
        (hLb.root (.inr hTO)) rooted_self
        (by
          have := ctxV_bind (A := .admitted O P) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := Ts)
            (hAT ▸ hx) hbs
          rwa [List.append_nil, hap] at this)
        (by
          have := CtxBound.bind (Γ := []) (vs := []) (b := b) hlT hbs fun x _ _ => by
            simp [ibVarTy, lookup_var]
          rwa [List.append_nil, hap] at this)
        knownV_nil
        (fun hq => by
          simp only [Bool.and_eq_true] at hq
          have := hA.bind [] [] ids Ts xs bs hA.nil
            (hAT ▸ hr hq.2.2 (hE hq.2.1)) hbs
          rwa [List.append_nil, hap] at this)
      refine ⟨r, max m (max k 0 + 1), ?_⟩
      rw [eval, up_list hO (le_max_left _ _) es hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only [pFs] at hg
      have hn : ¬ (max m (max k 0 + 1) ≤ 0) := by omega
      simp only [call, hn, hg, hbs, dite_false, env_types]
      exact eval_up hO (by omega) hk
    case UninterpretedCall f tps es =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      swap
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨⟨hq, hr⟩, rfl⟩, hA'⟩ := h
        obtain ⟨k, r, hr⟩ := hA.interp f As xs hA' (rich (es := es) hr hAs (fun x hx => by simp [occurs_free, hx])
          (fun a ha => hL.kid (by simp [valKids, ha])) hx hm (hE hq))
        refine ⟨r, max m k, ?_⟩
        rw [eval_uninterpreted, up_list hO (le_max_left _ _) es hm]
        exact callInterp_up hO (le_max_right _ _) (callInterp_no_tys hO.rest ▸ hr)
      obtain ⟨h, ha⟩ := Bool.and_eq_true_iff.mp h
      replace ha := arrows ha hAs (fun x hx => by simp [occurs_free, hx])
        (fun a ha => hL.kid (by simp [valKids, ha])) hx hm
      obtain ⟨w, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hf, hθ⟩, hAw⟩ := h
      obtain rfl := ebeqs_sound hθ
      obtain ⟨k, r, hr⟩ := hW w hq xs (ebeqs_sound hAw ▸ hx) (ebeqs_sound hAw ▸ ha)
      rw [hf] at hr
      simp only [calleeCall] at hr
      replace hr : callInterp O P true k f w.2.1 tys xs = .Ok r := by
        rcases hwt.1 with h | rfl
        · rw [h.1 w hq] at hr ⊢; rw [← callInterp_no_tys hO.rest]; exact hr
        · exact hr
      refine ⟨r, max m k, ?_⟩
      rw [eval_uninterpreted, up_list hO (le_max_left _ _) es hm]
      exact callInterp_up hO (le_max_right _ _) hr
  termination_by n => n

/-- An expression that `valuedR` accepts has a value of its type. -/
theorem valuedR_sound [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {A : RichOn} {R : Ty → Value → Prop}
    {E : List (Id × Ty) → List Binding → Prop} (hA : Rich O P GT A R E)
    (n : Nat) (q : Bool) {σ : List (Id × Ty)} {tys : List TypeBinding} (h0 : σ = [] → tys = []) (hag : TyAgree σ tys)
    (F : Known) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
    {Γ0 : List (Id × Ty)} {vs0 : List Binding}
    (h : valuedR (pFs P) (pCs P) (pSs P) GT A n q σ F Γ e = true)
    (hL : LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e) (hRt : Rooted Γ0 vs0 Γ vs) (hV : CtxV O P Γ vs)
    (hB : CtxBound Γ vs e) (hF : KnownV (.admitted O P) O P tys F vs) (hE : q = true → E Γ vs) :
    Val (.admitted O P) O P GT σ tys Γ vs e :=
  valuedIn_sound hO (fun _ h => by cases h) hGT hA n q ⟨.inl ⟨fun _ h => (by cases h), fun _ => trivial⟩, h0⟩ hag F Γ e vs h hL hRt hV hB hF hE

end Inox.Joined
