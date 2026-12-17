import Inox.Joined.RelOracle
import Inox.BoundTyping

/-!
# A type check of bodies and a typed relation of values

Stage 2, step 3b of the lowering function: a lambda may pass its captured functions anywhere, as
long as its body, and the instances of the program functions that it reaches, type check
(`tcE`). Captured functions are then only applied to arguments of their types, so the closure
with the decoded functions behaves as the captured one.

`TR T v w` relates values at a type: the same value of a scalar type, tuples and values of a
datatype field by field, sets, bags and maps element by element, captured functions (closures)
that, at arguments of types whose related values are the same, eventually give related results
(`fo`), and closures of type-checked lambdas in
related environments (`clo`). The relation on closures is syntactic, so that evaluation keeps it
by induction on the fuel.

The types of program functions come from no part of the semantics (`FunDef` has none): the check
takes them as instances `(g, tps, Ts, U)` and type checks the bodies (`GTOk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- A value of the scalar type `T`. -/
def baseV : Ty → Value → Bool
  | .IntegerType, .IntV _ | .BooleanType, .BoolV _ | .UnitType, .UnitV | .CharType, .CharV _
  | .RealType, .RealV _ _ | .StringType, .StringV _ | .RoundingModeType, .RoundingModeV _ => true
  | .BVType s w, .BVV s' w' _ => s == s' && w == w'
  | .FPType e m, .FPV e' m' _ => e == e' && m == m'
  | _, _ => false

/-- The constructors of the program. -/
def pCs : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- The types of the fields of the constructor `c` of the sort `s` at the type arguments `tps`. -/
def ctorTys (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (c : Id) :
    Option (List Ty) :=
    match lookup_ctor cs c, lookup_sort ss s with
    | .Ok (.Constructor _ s' fs), .Ok (.Sort _ tparams _ _) =>
      if s' == s then
        some ((param_types fs).map (Inox.Local.tsubst fun x => (tparams.zip tps).lookup x))
      else none
    | _, _ => none

/-- The sort `s` has no invariant. -/
def sortNoInv (ss : List ADTSort) (s : Id) : Bool :=
    match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false

mutual
/-- Types whose related values are the same: integers, Booleans, unit, tuples of such types and,
in a program with a custom equality, data values, which the typed relation then relates only to
themselves: the fields of data values must then be of such types. -/
def eqTy (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType Ts => eqTys ss Ts
  | .SetType T | .BagType T => eqTy ss T
  | .MapType K V => eqTy ss K && eqTy ss V
  | .ADTType _ _ => anyEq ss
  | _ => false

def eqTys (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => eqTy ss T && eqTys ss Ts
end

mutual
/-- `v` is a value of the type `T`, as far as its shape goes: scalars of their types, tuples,
data values and collections of values of the types of their parts, and closures at function
types. The typed relation relates values of `valTy` (`tr_valTy`). -/
def valTy (cs : List Constructor) (ss : List ADTSort) : Ty → Value → Bool
  | .TupleType Ts, .TupleV xs => valTys cs ss Ts xs
  | .ADTType s tps, .ADTV c _ xs => match ctorTys cs ss s tps c with
    | some Fs => valTys cs ss Fs xs
    | none => false
  | .SetType T, .SetV _ xs => valAll cs ss T xs
  | .BagType T, .BagV _ xs => valBag cs ss T xs
  | .MapType K V, .MapV _ _ xs d => valMap cs ss K V xs && valTy cs ss V d
  | .FunctionType _ _, .ClosureV _ _ _ => true
  | T, v => baseV T v

/-- `valTy` position by position. -/
def valTys (cs : List Constructor) (ss : List ADTSort) : List Ty → List Value → Bool
  | [], [] => true
  | T :: Ts, x :: xs => valTy cs ss T x && valTys cs ss Ts xs
  | _, _ => false

/-- `valTy` of each value. -/
def valAll (cs : List Constructor) (ss : List ADTSort) (T : Ty) : List Value → Bool
  | [] => true
  | x :: xs => valTy cs ss T x && valAll cs ss T xs

/-- `valTy` of each element of a bag. -/
def valBag (cs : List Constructor) (ss : List ADTSort) (T : Ty) : List BagEntry → Bool
  | [] => true
  | .BagEntry x _ :: xs => valTy cs ss T x && valBag cs ss T xs

/-- `valTy` of each key and value of a map. -/
def valMap (cs : List Constructor) (ss : List ADTSort) (K V : Ty) : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => valTy cs ss K k && valTy cs ss V v && valMap cs ss K V xs
end

/-- The scalar types: their values hold no other values, and related values are the same. -/
def scalarTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | _ => false

/-- The type of an operator of a scalar type on operands of that type. -/
def sc1 : Option Ty → Option Ty
  | some T => if scalarTy T then some T else none
  | none => none

/-- The type of an operator of a scalar type on two operands of that type. -/
def sc2 : Option Ty → Option Ty → Option Ty
  | some T, some U => if scalarTy T && Inox.Lowered.tyEq 100 U T then some T else none
  | _, _ => none

/-- `T` is the type `U`, given as the type of an operand. -/
def isTy (U : Ty) : Option Ty → Bool
  | some T => Inox.Lowered.tyEq 100 T U
  | none => false

/-- The sort of the constructor `c`. -/
def ctorSortP (cs : List Constructor) (c : Id) : Option Id :=
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => some s
    | _ => none

/-- The instance of the function `g` at the type arguments `tps`, with the types of its
parameters and of its result. -/
def findInst (GT : List (Id × List Ty × List Ty × Ty)) (g : Id) (tps : List Ty) :
    Option (List Ty × Ty) :=
  (GT.find? fun q => q.1 == g && Inox.Lowered.tysEqB q.2.1 tps).map (·.2.2)

/-- `Ts` and `Us` are the same types. -/
def tysSame (Ts Us : List Ty) : Bool := Inox.Lowered.tysEqB Ts Us

mutual
/-- The type of `e` in the context `Γ`, with the type parameters of `σ` replaced by their types,
where the functions are called at the instances of `GT`: for the forms whose values the typed
relation follows. -/
def tcE (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (Γ : List (Id × Ty)) (e : Expr) : Option Ty :=
  match e with
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .UnitLiteral => some .UnitType
  | .Variable x => ibVarTy Γ x
  | .Let y v b => match tcE cs ss GT σ Γ v with
    | some T => tcE cs ss GT σ ((y, T) :: Γ) b
    | none => none
  | .IfExpr c t f => match tcE cs ss GT σ Γ c, tcE cs ss GT σ Γ t, tcE cs ss GT σ Γ f with
    | some .BooleanType, some T, some U => if Inox.Lowered.tyEq 100 T U then some T else none
    | _, _, _ => none
  | .CharLiteral _ => some .CharType
  | .BVLiteral sg w _ => some (.BVType sg w)
  | .FractionLiteral _ _ => some .RealType
  | .FPLiteral e m _ => some (.FPType e m)
  | .StringLiteral _ => some .StringType
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .RoundingModeType
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b | .FPMax a b | .FPMin a b =>
    sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b)
  | .UMinus a | .BVNot a | .FPUMinus a | .FPAbs a => sc1 (tcE cs ss GT σ Γ a)
  | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b | .FPEquals a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b =>
    (sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b)).map fun _ => .BooleanType
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
  | .FPIsNormal a | .FPIsSubnormal a => (sc1 (tcE cs ss GT σ Γ a)).map fun _ => .BooleanType
  | .BVNarrowingCast a w | .BVWideningCast a w => match tcE cs ss GT σ Γ a with
    | some (.BVType sg _) => some (.BVType sg w)
    | _ => none
  | .BVUnsignedToSigned a => match tcE cs ss GT σ Γ a with
    | some (.BVType _ w) => some (.BVType true w)
    | _ => none
  | .BVSignedToUnsigned a => match tcE cs ss GT σ Γ a with
    | some (.BVType _ w) => some (.BVType false w)
    | _ => none
  | .BVToInt a => match tcE cs ss GT σ Γ a with
    | some (.BVType _ _) => some .IntegerType
    | _ => none
  | .IntToBV w sg a => if isTy .IntegerType (tcE cs ss GT σ Γ a) then some (.BVType sg w) else none
  | .StringConcat a b =>
    if isTy .StringType (tcE cs ss GT σ Γ a) && isTy .StringType (tcE cs ss GT σ Γ b) then
      some .StringType else none
  | .SubString a b c =>
    if isTy .StringType (tcE cs ss GT σ Γ a) && isTy .IntegerType (tcE cs ss GT σ Γ b) &&
      isTy .IntegerType (tcE cs ss GT σ Γ c) then some .StringType else none
  | .StringLength a => if isTy .StringType (tcE cs ss GT σ Γ a) then some .IntegerType else none
  | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) then
      sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b) else none
  | .FPFMA r a b c =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) &&
      (sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ c)).isSome then
      sc2 (tcE cs ss GT σ Γ a) (tcE cs ss GT σ Γ b) else none
  | .FPRound r a | .Sqrt r a =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) then sc1 (tcE cs ss GT σ Γ a) else none
  | .FPCast e m r a =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) && (sc1 (tcE cs ss GT σ Γ a)).isSome then
      some (.FPType e m) else none
  | .FPFromBinary e m a => if (sc1 (tcE cs ss GT σ Γ a)).isSome then some (.FPType e m) else none
  | .FPToBV w sg r a =>
    if isTy .RoundingModeType (tcE cs ss GT σ Γ r) && (sc1 (tcE cs ss GT σ Γ a)).isSome then
      some (.BVType sg w) else none
  | .FPToReal a => if (sc1 (tcE cs ss GT σ Γ a)).isSome then some .RealType else none
  | .Implies a b =>
    if isTy .BooleanType (tcE cs ss GT σ Γ a) && isTy .BooleanType (tcE cs ss GT σ Γ b) then
      some .BooleanType else none
  | .Equals a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some _, some _ => some .BooleanType
    | _, _ => none
  | .Not a => match tcE cs ss GT σ Γ a with
    | some .BooleanType => some .BooleanType
    | _ => none
  | .Tuple es => (tcL cs ss GT σ Γ es).map .TupleType
  | .TupleSelect t i => match tcE cs ss GT σ Γ t with
    | some (.TupleType Ts) => if 1 ≤ i then Ts[(i - 1).toNat]? else none
    | _ => none
  | .ADT c tps args =>
    let tps' := tps.map (Inox.Local.tsubst fun x => σ.lookup x)
    match ctorSortP cs c with
    | some s => match ctorTys cs ss s tps' c, tcL cs ss GT σ Γ args with
      | some Fs, some As => if sortNoInv ss s && tysSame As Fs && (!anyEq ss || eqTys ss Fs) then
          some (.ADTType s tps')
        else none
      | _, _ => none
    | none => none
  | .IsConstructor a _ => match tcE cs ss GT σ Γ a with
    | some (.ADTType _ _) => some .BooleanType
    | _ => none
  | .Lambda ps b =>
    let Ts := (param_types ps).map (Inox.Local.tsubst fun x => σ.lookup x)
    (tcE cs ss GT σ ((param_ids ps).zip Ts ++ Γ) b).map (.FunctionType Ts)
  | .Application f args => match tcE cs ss GT σ Γ f, tcL cs ss GT σ Γ args with
    | some (.FunctionType Ts U), some As => if tysSame As Ts then some U else none
    | _, _ => none
  | .FunctionInvocation g tps args =>
    let tps' := tps.map (Inox.Local.tsubst fun x => σ.lookup x)
    match findInst GT g tps', tcL cs ss GT σ Γ args with
    | some (Ts, U), some As => if tysSame As Ts then some U else none
    | _, _ => none
  | .FiniteSet es base =>
    let T := Inox.Local.tsubst (fun x => σ.lookup x) base
    match tcL cs ss GT σ Γ es with
    | some As => if As.all (fun A => Inox.Lowered.tyEq 100 A T) then some (.SetType T) else none
    | none => none
  | .SetAdd a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some U => if Inox.Lowered.tyEq 100 U T then some (.SetType T) else none
    | _, _ => none
  | .ElementOfSet a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some _, some (.SetType _) => some .BooleanType
    | _, _ => none
  | .SubsetOf a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType _), some (.SetType _) => some .BooleanType
    | _, _ => none
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.SetType T), some (.SetType U) =>
      if Inox.Lowered.tyEq 100 U T then some (.SetType T) else none
    | _, _ => none
  | .FiniteBag es base =>
    let T := Inox.Local.tsubst (fun x => σ.lookup x) base
    if tcP cs ss GT σ Γ T .IntegerType es then some (.BagType T) else none
  | .BagAdd a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.BagType T), some U => if Inox.Lowered.tyEq 100 U T then some (.BagType T) else none
    | _, _ => none
  | .MultiplicityInBag a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some _, some (.BagType _) => some .IntegerType
    | _, _ => none
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.BagType T), some (.BagType U) =>
      if Inox.Lowered.tyEq 100 U T then some (.BagType T) else none
    | _, _ => none
  | .FiniteMap es d kt vt =>
    let K := Inox.Local.tsubst (fun x => σ.lookup x) kt
    let V := Inox.Local.tsubst (fun x => σ.lookup x) vt
    match tcE cs ss GT σ Γ d with
    | some V' => if tcP cs ss GT σ Γ K V es && Inox.Lowered.tyEq 100 V' V then
        some (.MapType K V) else none
    | none => none
  | .MapApply a b => match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b with
    | some (.MapType K V), some K' => if Inox.Lowered.tyEq 100 K' K then some V else none
    | _, _ => none
  | .MapUpdated a b c =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b, tcE cs ss GT σ Γ c with
    | some (.MapType K V), some K', some V' =>
      if Inox.Lowered.tyEq 100 K' K && Inox.Lowered.tyEq 100 V' V then some (.MapType K V)
      else none
    | _, _, _ => none
  | .MapMerge a b c =>
    match tcE cs ss GT σ Γ a, tcE cs ss GT σ Γ b, tcE cs ss GT σ Γ c with
    | some (.SetType K0), some (.MapType K V), some (.MapType K2 V2) =>
      if Inox.Lowered.tyEq 100 K0 K && Inox.Lowered.tyEq 100 K2 K && Inox.Lowered.tyEq 100 V2 V
      then some (.MapType K V) else none
    | _, _, _ => none
  | _ => none

/-- The pairs `es` have keys of the type `K` and values of the type `V`. -/
def tcP (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))
    (σ : List (Id × Ty)) (Γ : List (Id × Ty)) (K V : Ty) (es : List ExprPair) : Bool :=
  match es with
  | [] => true
  | .ExprPair k v :: rest =>
    (match tcE cs ss GT σ Γ k with
      | some K' => Inox.Lowered.tyEq 100 K' K
      | none => false) &&
    (match tcE cs ss GT σ Γ v with
      | some V' => Inox.Lowered.tyEq 100 V' V
      | none => false) &&
    tcP cs ss GT σ Γ K V rest

/-- `tcE` of each expression. -/
def tcL (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (Γ : List (Id × Ty)) (es : List Expr) : Option (List Ty) :=
  match es with
  | [] => some []
  | e :: rest => match tcE cs ss GT σ Γ e, tcL cs ss GT σ Γ rest with
    | some T, some Ts => some (T :: Ts)
    | _, _ => none
end

/-- The bodies of the instances of `GT` type check at their result types, in the context of the
types of their parameters, with their type parameters bound to the type arguments. -/
def GTOk (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ GT, ∀ nm tparams ids body,
    lookup_fun (progFuns P) q.1 = .Ok (.FunDef nm tparams ids body) →
    ids.length = q.2.2.1.length ∧
    tcE (pCs P) (pSs P) GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body = some q.2.2.2

theorem gtOk_nil {P : Program} : GTOk P [] := fun q hq => by cases hq

mutual
/-- Values related at a type. -/
inductive TR (O : Oracle) (P : Program) : Ty → Value → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TR O P T v v
  | tuple {Ts : List Ty} {xs ys : List Value} (h : TRL O P Ts xs ys) :
      TR O P (.TupleType Ts) (.TupleV xs) (.TupleV ys)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs ys : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TRL O P Fs xs ys)
      (heq : anyEq (pSs P) = true → ys = xs) :
      TR O P (.ADTType s tps) (.ADTV c t xs) (.ADTV c t ys)
  | fo {Ts : List Ty} {U : Ty} {f g : Value} (hTs : eqTys (pSs P) Ts = true)
      (res : Int → List Value → Value → Value) (bnd : Int → List Value → Value → Int)
      (hrel : ∀ n xs r, valTys (pCs P) (pSs P) Ts xs = true → apply O P true n f xs = .Ok r →
        TR O P U r (res n xs r))
      (hev : ∀ n xs r, valTys (pCs P) (pSs P) Ts xs = true → apply O P true n f xs = .Ok r →
        ∀ m, bnd n xs r ≤ m → apply O P true m g xs = .Ok (res n xs r))
      (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
      TR O P (.FunctionType Ts U) f g
  | set {T t : Ty} {xs ys : List Value} (h : TRE O P T xs ys) :
      TR O P (.SetType T) (.SetV t xs) (.SetV t ys)
  | bag {T t : Ty} {xs ys : List BagEntry} (h : TRB O P T xs ys) :
      TR O P (.BagType T) (.BagV t xs) (.BagV t ys)
  | map {K V k t : Ty} {xs ys : List MapEntry} {d d' : Value} (h : TRM O P K V xs ys)
      (hd : TR O P V d d') : TR O P (.MapType K V) (.MapV k t xs d) (.MapV k t ys d')
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
      (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        ((param_types ps).map (Inox.Local.tsubst fun x => σ.lookup x)) ++ Γ) b = some U)
      (hdom : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x ≠ .Stuck)
      (hval : ∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a →
        lookup_var vs2 x = .Ok a' → TR O P T a a') :
      TR O P (.FunctionType ((param_types ps).map (Inox.Local.tsubst fun x => σ.lookup x)) U)
        (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))

/-- Lists of values related at their types, position by position. -/
inductive TRL (O : Oracle) (P : Program) : List Ty → List Value → List Value → Prop where
  | nil : TRL O P [] [] []
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : TR O P T a b)
      (t : TRL O P Ts as bs) : TRL O P (T :: Ts) (a :: as) (b :: bs)

/-- Elements of sets related at the type `T`, position by position. -/
inductive TRE (O : Oracle) (P : Program) : Ty → List Value → List Value → Prop where
  | nil {T : Ty} : TRE O P T [] []
  | cons {T : Ty} {a b : Value} {as bs : List Value} (h : TR O P T a b) (t : TRE O P T as bs) :
      TRE O P T (a :: as) (b :: bs)

/-- Entries of bags related at the type `T`, with the same multiplicities. -/
inductive TRB (O : Oracle) (P : Program) : Ty → List BagEntry → List BagEntry → Prop where
  | nil {T : Ty} : TRB O P T [] []
  | cons {T : Ty} {a b : Value} {k : Int} {as bs : List BagEntry} (h : TR O P T a b)
      (t : TRB O P T as bs) : TRB O P T (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- Entries of maps whose keys are related at `K` and values at `V`. -/
inductive TRM (O : Oracle) (P : Program) : Ty → Ty → List MapEntry → List MapEntry → Prop where
  | nil {K V : Ty} : TRM O P K V [] []
  | cons {K V : Ty} {a b c d : Value} {as bs : List MapEntry} (h : TR O P K a b)
      (hv : TR O P V c d) (t : TRM O P K V as bs) :
      TRM O P K V (.MapEntry a c :: as) (.MapEntry b d :: bs)
end

/-- Environments whose variables of `Γ` have related values. -/
def TEnv (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  (∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x ≠ .Stuck) ∧
  (∀ x T a a', ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → lookup_var vs2 x = .Ok a' →
    TR O P T a a')

/-- Type-checked bodies in environments of `TEnv` have related values with the fuel `n`. -/
def TvH (O : Oracle) (P : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnv O P Γ vs1 vs2 →
    ER (TR O P T) (eval O P true n (.Env tys vs1) e) (fun m => eval O P true m (.Env tys vs2) e)

section
variable {O : Oracle} {P : Program}

theorem tenv_nil (vs1 vs2 : List Binding) : TEnv O P [] vs1 vs2 :=
  ⟨fun x T a h => by simp [ibVarTy] at h, fun x T a a' h => by simp [ibVarTy] at h⟩

theorem tenv_cons {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2)
    (y : Id) {T : Ty} {a b : Value} (hab : TR O P T a b) :
    TEnv O P ((y, T) :: Γ) (.Binding y a :: vs1) (.Binding y b :: vs2) := by
  refine ⟨fun x U w hx hw => ?_, fun x U w w' hx hw hw' => ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp [lookup_var]
    · simp only [ibVarTy, hxy, if_false] at hx
      simp only [lookup_var, hxy, dite_false] at hw ⊢
      exact h.1 x U w hx hw
  · by_cases hxy : x = y
    · subst hxy
      simp only [ibVarTy, if_true, Option.some.injEq] at hx
      simp only [lookup_var, dite_true, Result.Ok.injEq] at hw hw'
      subst hx hw hw'; exact hab
    · simp only [ibVarTy, hxy, if_false] at hx
      simp only [lookup_var, hxy, dite_false] at hw hw'
      exact h.2 x U w w' hx hw hw'

theorem TRL.length : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    xs.length = Ts.length ∧ ys.length = Ts.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ t => by simp [(TRL.length t).1, (TRL.length t).2]

/-- Related arguments bound to parameters of their types keep `TEnv`. -/
theorem tenv_bind {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnv O P Γ vs1 vs2) :
    ∀ {ids : List Id} {Ts : List Ty} {xs ys : List Value} {bs : List Binding},
      TRL O P Ts xs ys → bind_all ids xs = .Ok bs →
      ∃ bs', bind_all ids ys = .Ok bs' ∧
        TEnv O P (ids.zip Ts ++ Γ) (append_env bs vs1) (append_env bs' vs2)
  | [], _, [], [], bs, .nil, hb => by
    rw [bind_all] at hb; cases hb
    exact ⟨[], by rw [bind_all], by simpa [append_env] using h⟩
  | [], _, _ :: _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, _, [], _, _, _, hb => by simp [bind_all] at hb
  | x :: ids, T :: Ts, a :: xs, b :: ys, bs, .cons hab t, hb => by
    rw [bind_all] at hb
    try dsimp only at hb
    split at hb
    · rename_i bs1 hbs
      cases hb
      obtain ⟨bs', hbs', h'⟩ := tenv_bind h t hbs
      refine ⟨.Binding x b :: bs', by rw [bind_all]; simp only [hbs'], ?_⟩
      simp only [List.zip_cons_cons, List.cons_append, append_env]
      exact tenv_cons h' x hab
    · cases hb
    · cases hb

mutual
/-- At the types of `eqTy`, related values are the same. -/
theorem tr_eq : ∀ {T : Ty} {a b : Value}, TR O P T a b → eqTy (pSs P) T = true → b = a
  | _, _, _, .base _, _ => rfl
  | _, _, _, .tuple h, hT => by
    simp only [eqTy] at hT
    rw [trl_eq h hT]
  | _, _, _, .adt _ _ heq, hT => by
    simp only [eqTy] at hT
    rw [heq hT]
  | _, _, _, .set h, hT => by
    simp only [eqTy] at hT
    rw [tre_eq h hT]
  | _, _, _, .bag h, hT => by
    simp only [eqTy] at hT
    rw [trb_eq h hT]
  | _, _, _, .map h hd, hT => by
    simp only [eqTy, Bool.and_eq_true] at hT
    rw [trm_eq h hT.1 hT.2, tr_eq hd hT.2]
  | _, _, _, .fo .., hT | _, _, _, .clo .., hT => by simp [eqTy] at hT

theorem trl_eq : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    eqTys (pSs P) Ts = true → ys = xs
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by
    simp only [eqTys, Bool.and_eq_true] at hT
    rw [tr_eq h hT.1, trl_eq t hT.2]

theorem tre_eq : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys → eqTy (pSs P) T = true → ys = xs
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by rw [tr_eq h hT, tre_eq t hT]

theorem trb_eq : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys →
    eqTy (pSs P) T = true → ys = xs
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by rw [tr_eq h hT, trb_eq t hT]

theorem trm_eq : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    eqTy (pSs P) K = true → eqTy (pSs P) V = true → ys = xs
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons h hv t, hK, hV => by rw [tr_eq h hK, tr_eq hv hV, trm_eq t hK hV]
end

mutual
/-- Related values are values of their type. -/
theorem tr_valTy : ∀ {T : Ty} {a b : Value}, TR O P T a b → valTy (pCs P) (pSs P) T a = true
  | T, _, _, .base h => by cases T <;> simp_all [valTy, baseV] <;> (rename_i v; cases v <;> simp_all [baseV])
  | _, _, _, .tuple h => by simp only [valTy]; exact trl_valTys h
  | _, _, _, .adt hF h _ => by simp only [valTy, hF]; exact trl_valTys h
  | _, _, _, .set h => by simp only [valTy]; exact tre_valAll h
  | _, _, _, .bag h => by simp only [valTy]; exact trb_valBag h
  | _, _, _, .map h hd => by simp only [valTy, Bool.and_eq_true]; exact ⟨trm_valMap h, tr_valTy hd⟩
  | _, _, _, .fo _ _ _ _ _ hf _ => by obtain ⟨_, _, _, rfl⟩ := hf; simp [valTy]
  | _, _, _, .clo .. => by simp [valTy]

theorem trl_valTys : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    valTys (pCs P) (pSs P) Ts xs = true
  | _, _, _, .nil => by simp [valTys]
  | _, _, _, .cons h t => by simp only [valTys, Bool.and_eq_true]; exact ⟨tr_valTy h, trl_valTys t⟩

theorem tre_valAll : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    valAll (pCs P) (pSs P) T xs = true
  | _, _, _, .nil => by simp [valAll]
  | _, _, _, .cons h t => by simp only [valAll, Bool.and_eq_true]; exact ⟨tr_valTy h, tre_valAll t⟩

theorem trb_valBag : ∀ {T : Ty} {xs ys : List BagEntry}, TRB O P T xs ys →
    valBag (pCs P) (pSs P) T xs = true
  | _, _, _, .nil => by simp [valBag]
  | _, _, _, .cons h t => by simp only [valBag, Bool.and_eq_true]; exact ⟨tr_valTy h, trb_valBag t⟩

theorem trm_valMap : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    valMap (pCs P) (pSs P) K V xs = true
  | _, _, _, _, .nil => by simp [valMap]
  | _, _, _, _, .cons h hv t => by
    simp only [valMap, Bool.and_eq_true]; exact ⟨⟨tr_valTy h, tr_valTy hv⟩, trm_valMap t⟩
end

/-- At the scalar types, related values are the same. -/
theorem tr_base_eq {T : Ty} {a b : Value} (h : TR O P T a b)
    (hT : T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType) : b = a :=
  tr_eq h (by rcases hT with rfl | rfl | rfl <;> rfl)

theorem ibv_baseV {T : Ty} {v : Value} (h : IBV T v) : baseV T v = true := by
  cases T <;> cases v <;> simp_all [IBV, baseV]

end

theorem trl_nth : ∀ {Ts : List Ty} {xs ys : List Value} {i : Int} {T : Ty} {v : Value},
    TRL O P Ts xs ys → 1 ≤ i → Ts[(i - 1).toNat]? = some T → nth xs i = .Ok v →
    ∃ w, nth ys i = .Ok w ∧ TR O P T v w
  | _, _, _, _, _, _, .nil, _, _, h => by simp [nth] at h
  | U :: Us, a :: as, b :: bs, i, T, v, .cons hab t, hi, hT, h => by
    simp only [nth] at h ⊢
    by_cases h1 : i = 1
    · subst h1
      simp only [dite_true, Result.Ok.injEq] at h ⊢
      subst h
      simp at hT
      subst hT
      exact ⟨b, rfl, hab⟩
    · simp only [h1, dite_false] at h ⊢
      have hT' : Us[(i - 1 - 1).toNat]? = some T := by
        have : (i - 1).toNat = (i - 1 - 1).toNat + 1 := by omega
        rw [this] at hT; simpa using hT
      exact trl_nth t (by omega) hT' h

/-! ## Applications and calls, given evaluation with less fuel -/

section
variable {O : Oracle} {P : Program} {n : Int} (hpred : 0 < n → TvH O P (n - 1))
include hpred

/-- Related function values applied to related arguments. -/
theorem tr_apply {Ts : List Ty} {U : Ty} {f g : Value} (hfg : TR O P (.FunctionType Ts U) f g)
    {xs ys : List Value} (hxy : TRL O P Ts xs ys) :
    ER (TR O P U) (apply O P true n f xs) (fun m => apply O P true m g ys) := by
  intro r hr
  cases hfg with
  | base h => simp [baseV] at h
  | fo hTs res bnd hrel hev _ _ =>
    rw [trl_eq hxy hTs]
    exact ⟨_, _, hrel n xs r (trl_valTys hxy) hr, hev n xs r (trl_valTys hxy) hr⟩
  | clo GT hGT σ Γ hb hdom hval =>
    rw [apply] at hr
    split at hr
    · cases hr
    · rename_i hn
      split at hr
      · rename_i bs hbs
        obtain ⟨bs', hbs', hE⟩ := tenv_bind ⟨hdom, hval⟩ hxy hbs
        obtain ⟨N, r', hrr, hN⟩ := hpred (by omega) GT hGT σ _ _ U _ _ _ hb hE r hr
        refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
        dsimp only
        rw [apply, dif_neg (by omega), hbs']
        exact hN (m - 1) (by omega)
      · cases hr
      · cases hr

/-- A call of an instance of `GT` on related arguments. -/
theorem tr_call {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {g : Id}
    {tps : List Ty} {Ts : List Ty} {U : Ty} (hg : findInst GT g tps = some (Ts, U))
    (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value} (hxy : TRL O P Ts xs ys) :
    ER (TR O P U) (call O P true n g tps0 tenv xs) (fun m => call O P true m g tps0 tenv ys) := by
  intro r hr
  unfold findInst at hg
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hg
  have hmem := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hqp
  obtain ⟨hq1, hq2⟩ := hqp
  have hq2 := Inox.Lowered.tysEqB_eq hq2
  rw [call] at hr
  split at hr
  · cases hr
  · rename_i hn
    cases P with
    | Program fs cs ss is eq x =>
      dsimp only at hr
      split at hr
      · rename_i fd hfd
        cases fd with
        | FunDef nm tparams params body =>
          dsimp only at hr
          split at hr
          · rename_i bs hbs
            obtain ⟨-, hok⟩ := hGT q hmem nm tparams params body (by rw [hq1]; exact hfd)
            rw [hqe] at hok
            obtain ⟨bs', hbs', hE⟩ := tenv_bind (tenv_nil (O := O) (P := .Program fs cs ss is eq x)
              [] []) hxy hbs
            simp only [append_env_nil, List.append_nil] at hE
            obtain ⟨N, r', hrr, hN⟩ := hpred (by omega) GT hGT _ _ _ U _ _ _ hok hE r hr
            refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
            dsimp only
            rw [call, dif_neg (by omega)]
            simp only [hfd, hbs']
            exact hN (m - 1) (by omega)
          · cases hr
          · cases hr
      · cases hr
      · cases hr

end

end Inox.Joined
