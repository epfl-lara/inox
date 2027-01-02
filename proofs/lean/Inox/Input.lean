/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reading
public import Inox.VarRefs
public import Inox.ElemCheck
public import Inox.Refined
public import Inox.PropRead
public import Inox.EncodesTruth
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The input of a certificate in the semantics

The `input` section of a certificate holds the definitions of the program that the solver was
given and each constraint with the term that the encoders make of it, and the body of each
function after the encoders. This module reads them as expressions of the semantics
(`readExpr`), for the expressions that the theorem on the encoder of bags covers
(`Inox.Encoded.Encodes`), decides whether an encoded expression is what the encoder makes of
its expression (`encodesCheck`), and states what that gives for a certificate
(`covers_encoded`): where its constraints all evaluate to `true` in a program that has the
functions of the input, so do their encoded terms in a program that has their bodies after the
encoders and that defines the datatype of the encoder as the encoder does, on values of the
free variables that relate.

`covers` says of a certificate which of its constraints the theorem covers, and what the first
of the others has that isn't read.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing Logos

/-! ## Kinds of types -/

instance : Inhabited Kind := ⟨.int⟩

/-- The type `T` where the type parameters are the types that `σ` gives. -/
partial def substTy (σ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (σ.lookup a).getD (.TypeParameter a)
  | .TupleType ts => .TupleType (ts.map (substTy σ))
  | .SetType t => .SetType (substTy σ t)
  | .BagType t => .BagType (substTy σ t)
  | .MapType k v => .MapType (substTy σ k) (substTy σ v)
  | .FunctionType ts t => .FunctionType (ts.map (substTy σ)) (substTy σ t)
  | .ADTType s ts => .ADTType s (ts.map (substTy σ))
  | t => t

/-- The parts of a type without refinements that are types: its own, and those of its parts. -/
partial def partsTy (T : Ty) : List Ty :=
  T :: match T with
    | .TupleType ts | .ADTType _ ts => ts.flatMap partsTy
    | .SetType t | .BagType t => partsTy t
    | .MapType k v => partsTy k ++ partsTy v
    | .FunctionType ts t => ts.flatMap partsTy ++ partsTy t
    | _ => []

/-- The types `l` with those of `ts` that are not among them. -/
def addTys (l ts : List Ty) : List Ty :=
  ts.foldl (fun l t => if l.any (tyEq t) then l else l ++ [t]) l

/-- A datatype of the input: its type parameters, and its constructors with the names of their
fields and the types of these without refinements. -/
structure Data where
  name : Id
  tparams : List Id
  ctors : List (Id × List (Id × Ty))

/-- The datatypes that the definitions of the input declare. A constructor with a field of a sort
that isn't read is left out. -/
def datasOf (c : Ctx) (definitions : List Sexp) : List Data :=
  definitions.flatMap fun
    | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
      (sorts.zip decls).filterMap fun
      | (.expr [.atom sort, _], decl) =>
        let (tps, ctors) : List String × List Sexp := match decl with
          | .expr [.atom "par", .expr tps, .expr ctors] =>
            (tps.filterMap fun | .atom a => some a | _ => none, ctors)
          | .expr ctors => ([], ctors)
          | _ => ([], [])
        let c := { c with params := c.params ++ tps }
        some ⟨c.table.id sort, tps, ctors.filterMap fun (ctor : Sexp) => match ctor with
          | .expr (.atom k :: fields) => (fields.mapM fun (field : Sexp) => match field with
              | .expr [.atom f, s] => (erasedTy c s).map (c.table.field f, ·)
              | _ => none).map (c.table.id k, ·)
          | _ => none⟩
      | _ => none
    | _ => []

/-- Of each datatype with type parameters, these and the types of bags in the fields of its values
that depend on them, whose kinds the type arguments don't determine by their own. -/
abbrev Inner := List (Id × List Id × List Ty)

/-- The types of bags in the values of a type without refinements. -/
def bagsOf (I : Inner) (T : Ty) : List Ty :=
  (partsTy T).flatMap fun
    | .BagType t => [.BagType t]
    | .ADTType s args => match I.lookup s with
      | some (tps, bs) => bs.map (substTy (tps.zip args))
      | none => []
    | _ => []

/-- Whether a type has one of the type parameters `tps`. -/
def mentions (tps : List Id) (T : Ty) : Bool :=
  (partsTy T).any fun | .TypeParameter a => tps.contains a | _ => false

/-- The types of bags in the fields of the datatypes, adding those of the datatypes of the fields until
there are no more. -/
def innerOf (ds : List Data) : Inner :=
  go 20 ((ds.filter fun d => !d.tparams.isEmpty).map fun d => (d.name, d.tparams, []))
where
  go : Nat → Inner → Inner
    | 0, I => I
    | n + 1, I =>
      let I' := I.map fun (s, tps, bs) =>
        (s, tps, (ds.filter (·.name == s)).foldl (fun bs d => d.ctors.foldl (fun bs (_, fs) =>
          fs.foldl (fun bs (_, T) => addTys bs ((bagsOf I T).filter (mentions tps))) bs) bs) bs)
      if (I'.map (·.2.2.length)).sum == (I.map (·.2.2.length)).sum || (I'.map (·.2.2.length)).sum > 200
      then I' else go n I'

/-- The types of the elements of the bags in the values of the types `Ts`. -/
def elemsOf (I : Inner) (Ts : List Ty) : List Ty :=
  Ts.foldl (fun l T => addTys l ((bagsOf I T).filterMap fun | .BagType t => some t | _ => none)) []

/-- The types that expressions of a context are of: those of the elements of bags, and the kinds of the
values of other types, which are type parameters. -/
structure Scope where
  types : Types
  vars : List (Ty × Kind) := []

/-- What the kinds of types depend on: the types of bags in datatypes, the kinds of the elements of
bags, and the kinds of the arguments of a datatype at the type arguments that `Sig.paramKind` is of. -/
structure Kinds where
  inner : Inner := []
  elems : List Kind := []
  tops : List (Id × List Kind) := []

/-- The kind of the values of a type, where its bags are of elements of the scope. The values of a
datatype are of the kinds of its type arguments and of the bags in them that depend on these. -/
partial def Kinds.of (E : Kinds) (C : Scope) (T : Ty) : Option Kind :=
  match C.vars.find? (tyEq ·.1 T) with
  | some p => some p.2
  | none => match T with
    | .RefinementType _ t _ => E.of C t
    | .TypeParameter a => match C.types.find? (tyEq ·.2 T) with
      | some (i, _) => some ((E.elems[i]?).getD (.elem i))
      | none => some (.other a)
    | .BagType t =>
      let t := erase t
      (C.types.find? (tyEq ·.2 t)).map (.bag ·.1)
    | .ADTType s args => do
      let ks ← match E.inner.lookup s with
        | some (tps, bs) => (args ++ bs.map (substTy (tps.zip (args.map erase)))).mapM (E.of C)
        | none => args.mapM (E.of C)
      if args.isEmpty || (E.tops.lookup s).any (fun ls => kindEq (.tuple ls) (.tuple ks)) then pure (.adt s)
      else pure (.app s ks)
    | .TupleType ts => do pure (.tuple (← ts.mapM (E.of C)))
    | .SigmaType _ _ | .PiType _ _ => E.of C (erase T)
    | .FunctionType ts t => do pure (.fn (← ts.mapM (E.of C)) (← E.of C t))
    | .SetType t => do pure (.set (← E.of C t))
    | .MapType k v => do pure (.map (← E.of C k) (← E.of C v))
    | .IntegerType => some .int
    | .BooleanType => some .bool
    | .UnitType => some (.prim .unit)
    | .CharType => some (.prim .char)
    | .RealType => some (.prim .real)
    | .StringType => some (.prim .string)
    | .BVType s w => some (.prim (.bv s w))
    | .FPType e s => some (.prim (.fp e s))
    | .RoundingModeType => some (.prim .rm)
    | .PropType => some .prop

/-- The kind of a field of some constructor of the sort `s`. -/
def fieldOf (S : CSig) (s sel : Id) : Option Kind :=
  S.ctors.findSome? fun (_, s2, fs) => if s2 == s then fieldKind fs sel else none

/-- `fieldOf` for a sort with type parameters, whose fields refer to them by position. -/
def fieldOfP (S : CSig) (s sel : Id) : Option Kind :=
  S.pctors.findSome? fun (_, s2, fs) => if s2 == s then fieldKind fs sel else none

/-- The kind that an expression of the input has, where it is of the fragment. -/
partial def kindOf (E : Kinds) (S : CSig) (C : Scope) (Γ : List (Id × Kind)) : Expr → Kind
  | .Variable x => (Γ.lookup x).getD .int
  | .BooleanLiteral _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _
  | .GreaterEquals _ _ | .Equals _ _ | .Not _ | .And _ | .Or _ | .Implies _ _
  | .IsConstructor _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .FPEquals _ _ | .FPLessThan _ _
  | .FPGreaterThan _ _ | .FPLessEquals _ _ | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _
  | .FPIsNaN _ | .FPIsNegative _ | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _ => .bool
  | .Forall _ _ | .PropNot _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropEquals _ _
  | .PropIf _ _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => .prop
  | .FiniteSet _ t => .set ((E.of C t).getD .int)
  | .FractionLiteral _ _ | .FPToReal _ => .prim .real
  | .StringLiteral _ | .StringConcat _ _ | .SubString _ _ _ => .prim .string
  | .CharLiteral _ => .prim .char
  | .UnitLiteral => .prim .unit
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => .prim .rm
  | .BVLiteral sg w _ | .IntToBV w sg _ | .FPToBV w sg _ _ => .prim (.bv sg w)
  | .BVUnsignedToSigned a => .prim (.bv true (bvWidth (kindOf E S C Γ a)))
  | .BVSignedToUnsigned a => .prim (.bv false (bvWidth (kindOf E S C Γ a)))
  | .BVNarrowingCast a w | .BVWideningCast a w => .prim (.bv (bvSign (kindOf E S C Γ a)) w)
  | .BVNot a | .BVAnd a _ | .BVOr a _ | .BVXor a _ | .BVShiftLeft a _ | .BVAShiftRight a _
  | .BVLShiftRight a _ => kindOf E S C Γ a
  | .FPLiteral e s _ | .FPCast e s _ _ | .FPFromBinary e s _ => .prim (.fp e s)
  | .FPAdd _ a _ | .FPSub _ a _ | .FPMul _ a _ | .FPDiv _ a _ | .FPFMA _ a _ _ | .FPUMinus a
  | .FPAbs a | .FPMax a _ | .FPMin a _ | .FPRound _ a | .Sqrt _ a => kindOf E S C Γ a
  | .StringLength _ | .BVToInt _ => .int
  | .Division a _ | .Plus a _ | .Minus a _ | .Times a _ | .Remainder a _ | .Modulo a _
  | .UMinus a => kindOf E S C Γ a
  | .FiniteMap _ _ kt vt => .map ((E.of C kt).getD .int) ((E.of C vt).getD .int)
  | .MapApply m _ => match kindOf E S C Γ m with | .map _ v => v | _ => .int
  | .MapUpdated m _ _ => kindOf E S C Γ m
  | .MapMerge _ a _ => kindOf E S C Γ a
  | .SetAdd a _ | .SetUnion a _ | .SetIntersection a _ | .SetDifference a _ => kindOf E S C Γ a
  | .FiniteBag _ t => (E.of C (.BagType t)).getD .int
  | .BagAdd a _ | .BagUnion a _ | .BagDifference a _ | .BagIntersection a _ => kindOf E S C Γ a
  | .IfExpr _ a b => match a with | .Error => kindOf E S C Γ b | _ => kindOf E S C Γ a
  | .Let x a b => kindOf E S C ((x, kindOf E S C Γ a) :: Γ) b
  | .Assume _ b | .PropAssume _ b => kindOf E S C Γ b
  | .Tuple es => .tuple (es.map (kindOf E S C Γ))
  | .TupleSelect t i =>
    match kindOf E S C Γ t with
    | .tuple ks => (nthKind ks i).getD .int
    | _ => .int
  | .ADT c tps _ =>
    match S.allCtors.lookup c with
    | some (s, _) => (E.of C (.ADTType s tps)).getD (.adt s)
    | none => .adt ""
  | .ADTSelector e sel =>
    match kindOf E S C Γ e with
    | .adt s => (fieldOf S s sel).getD .int
    | .app s ks => ((fieldOfP S s sel).map (substKind ks)).getD .int
    | _ => .int
  | .FunctionInvocation f tps _ =>
    match S.entry S.funs C.types f tps false false with
    | some (_, k) => k
    | none => ((entryOf S.funsAt f tps).map (·.2)).getD .int
  | .UninterpretedCall f tps _ => ((S.entry S.unint C.types f tps false false).map (·.2)).getD .int
  | .Lambda ps b =>
    let ks := ps.map fun | .Param _ t => (E.of C t).getD .int
    .fn ks (kindOf E S C ((param_ids ps).zip ks ++ Γ) b)
  | .Application f _ =>
    match kindOf E S C Γ f with
    | .fn _ k => k
    | _ => .int
  | _ => .int

/-- The row of the table of the kind `kind` that Inox names `name`: among the symbols `made`,
which the encoders made, if one of them is such a row, as the input may use the same name. -/
def Table.named (t : Table) (made : List String) (kind name : String) :
    Option (String × String × List String) :=
  let rows := t.rows.filter fun (_, k, ds) => k == kind &&
    (ds.head?.map fun d => String.ofList (d.toList.takeWhile (· != '$'))) == some name
  (rows.find? fun (a, _, _) => made.contains a).or rows.head?

/-- The names of the encoder: the identifiers of its sorts, of their constructors, of the field
`tree` of its bags and of `treeGet` in the table of the encoded program, where the encoders made
the symbols `made`. The other names are not in the terms that are checked. -/
def namesOf (t : Table) (made : List String := []) : Names :=
  let find (kind name : String) := ((t.named made kind name).map fun (a, _, _) => t.id a).getD name
  let bag := find "sort" "BagTree"
  let wbag := find "sort" "Bag"
  -- the constructor of the sort `sort` that Inox names `name`
  let ctor (sort name : String) :=
    ((t.rows.find? fun (_, k, ds) => k == "constructor" && ds.getLast? == some sort &&
      (ds.head?.map fun d => String.ofList (d.toList.takeWhile (· != '$'))) == some name).map
        fun (a, _, _) => t.id a).getD name
  let wrap := ctor wbag "Bag"
  let tree := ((t.rows.find? fun (_, k, ds) => k == "selector" && ds.head? == some wrap).map
    fun (a, _, _) => t.field a).getD "tree"
  { bag, wbag, wrap, tree,
    node := ctor bag "Node", elem := ctor bag "Elem", leaf := ctor bag "Leaf", op := "op", left := "left", right := "right",
    key := "key", value := "value", get := find "function" "treeGet", T := "T", b := "b",
    x := "x", v1 := "v1", v2 := "v2" }

/-! ## The sorts of bags of one element

Inox prints a bag of one element without its sort, which its encoded term has. -/

/-- The first part of a term, from the left, that `f` gives a result of. -/
partial def findIn {α : Type} (f : Sexp → Option α) (s : Sexp) : Option α :=
  (f s).orElse fun _ => match s with
    | .expr xs => xs.findSome? (findIn f)
    | _ => none

/-- The arguments of the first call of the constructor `k` of the encoder in a term. -/
def argsOf (t : Table) (k : Id) : Sexp → Option (List Sexp) := findIn fun (s : Sexp) => match s with
  | .expr (.expr [.atom "as", .atom a, _] :: args) =>
    if t.kind a == "constructor" && t.id a == k then some args else none
  | _ => none

/-- The sort of the input that a sort after the encoders is of. -/
partial def sortBack (N : Names) (tin tout : Table) : Sexp → Sexp
  | .atom a =>
    if tout.kind a != "sort" then .atom a
    else if tout.id a == N.wbag then .atom "Bag"
    else match tin.rows.find? fun (b, k, _) => k == "sort" && tin.id b == tout.id a with
      | some (b, _, _) => .atom b
      | none => .atom a
  | .expr xs => .expr (xs.map (sortBack N tin tout))

/-- A term of the input where its bags of one element are `(bag.singletonOf s x n)`, with the sort `s`
of the element, which the encoded term `e` has. -/
partial def annotate (N : Names) (tin tout : Table) (i e : Sexp) : Sexp :=
  let go := annotate N tin tout
  match i with
  | .expr [.atom "bag.singleton", x, k] =>
    -- `(ite false leaf (node 0 leaf x'))`, where `x'` is that of the element and its number
    let sort := findIn (fun
      | .expr [.atom "as", .atom a, .expr [.atom _, s]] =>
        if tout.kind a == "constructor" && [N.wrap, N.leaf, N.node].contains (tout.id a) then some s
        else none
      | _ => none) e
    let (x, k) := match argsOf tout N.elem e with
      | some [x', k'] => (go x x', go k k')
      | _ => (x, k)
    match sort with
    | some s => .expr [.atom "bag.singletonOf", sortBack N tin tout s, x, k]
    | none => .expr [.atom "bag.singleton", x, k]
  | .expr [.atom "bag.insert", b, x] =>
    match argsOf tout N.node e with
    | some [_, b', x'] => match argsOf tout N.elem x' with
      | some (x' :: _) => .expr [.atom "bag.insert", go b b', go x x']
      | _ => i
    | _ => i
  | .expr [.atom "bag.multiplicity", x, b] => match e with
    | .expr [_, x', b'] => .expr [.atom "bag.multiplicity", go x x', go b b']
    | _ => i
  | .expr [.atom op, a, b] =>
    if ["bag.union", "bag.difference", "bag.intersection"].contains op then
      match argsOf tout N.node e with
      | some [_, a', b'] => .expr [.atom op, go a a', go b b']
      | _ => i
    else match e with
      | .expr [_, a', b'] => .expr [.atom op, go a a', go b b']
      | _ => i
  | .expr xs => match e with
    | .expr ys => if xs.length == ys.length then .expr ((xs.zip ys).map fun (x, y) => go x y) else i
    | _ => i
  | i => i

/-! ## The coverage of a certificate -/

/-- The signature without the predicates of refined types. -/
def CSig.noPreds (S : CSig) : CSig := { S with preds := [] }

/-- The signature of the predicates of refined types: with the functions `fs` and those of `gs`, which have
values in the input where their encodings do, and without predicates. Their truth may read any answers,
so they assume no proposition. -/
def CSig.low (S : CSig) (fs : List (Id × List Nat)) (gs : List (Id × List Ty)) : CSig :=
  { S with
    funs := S.funs.filter fun e => fs.contains (e.1, e.2.1)
    funsAt := S.funsAt.filter fun e => gs.any fun g => g.1 == e.1 && tysEq g.2 e.2.1
    unint := [], flat := [], totalFns := true, asms := false, total := fs, totalAt := gs, preds := []
    fns := [] }

/-- The signature `CSig.low`, without quantifiers over the types of elements, for the invariants of sorts and
the predicates of the types of their fields: whether a value is of its type depends on their truth. -/
def CSig.bare (S : CSig) (fs : List (Id × List Nat)) (gs : List (Id × List Ty)) : CSig :=
  { S.low fs gs with elems := S.elems.map fun e => (e.1, e.2.1, false), drop := none, dropTys := [] }

/-- What `covers_encoded` is about for a certificate: the names of the encoder, the signature
of the input, its functions with their type parameters, their parameters and their bodies in the
input and after the encoders, the types of the elements of bags in these bodies where the functions are
at the elements or at the types of the signature, the types of the elements and the kinds of the free
variables of the constraints, and the constraints that are read and that the check accepts, with
their encoded terms. It also gives the number of constraints, and what the first that isn't covered
has that isn't read. -/
structure Coverage where
  names : Names
  sig : CSig
  kinds : Kinds
  defs : List (Id × List Id × List Id × Expr × Expr)
  scopes : List (Id × List Nat × Scope)
  scopesAt : List (Id × List Ty × Scope)
  elems : Types
  vars : List (Id × Kind)
  covered : List (Expr × Expr)
  constraints : Nat
  first : Option String
  /-- The sorts whose fields may hold bags that quantifiers range over, with their type arguments and
  the kinds of their values. -/
  ranges : List (Id × List Ty × Kind) := []
  /-- The functions that the predicates of refined types on values that hold bags may call, at elements and
  at type arguments. -/
  low : List (Id × List Nat) := []
  lowAt : List (Id × List Ty) := []
  /-- The elements of bags of which every value that the bags may hold is of its type, which types of
  functions need. -/
  own : List Nat := []
  /-- The elements of which every value that relates to a value of its type is of the encoded type, which the types
  of the results of functions need. -/
  pairs : List Nat := []
  /-- The sorts of `fnSorts` of which every value that relates to a value of its type is of the encoded type. Functions may
  give their values, and take those of the others. -/
  fullSorts : List (Id × List Ty × Kind) := []
  /-- The types of functions that quantifiers range over, as the environments of these quantifiers
  make them, and the kinds of their values. -/
  fnKinds : List (Ty × Kind) := []
  /-- The sorts at type arguments whose fields hold functions, in the values of the types that
  quantifiers range over, with the kinds of their values (`Inox.Encoded.DataSortsInv`). -/
  fnSorts : List (Id × List Ty × Kind) := []
  /-- The predicates that refine the types of the fields of the sorts of `ranges`. -/
  refs : List SortRefs := []
  /-- The functions that these predicates and the invariants of the sorts of `ranges` may call, at elements
  and at type arguments. -/
  bare : List (Id × List Nat) := []
  bareAt : List (Id × List Ty) := []
  /-- The types that hold functions of the variables of the input, as `CSig.fns` gives those that
  quantifiers range over, where no quantifier needs to range over them, with the variables before them,
  with their kinds, that the types may mention. -/
  varFns : List (Types × List (Id × Kind) × Kind × Ty × Ty) := []
  /-- These types as they are read, for `varFns`: a quantifier may not be able to range over them. -/
  varTypes : List (Types × List (Id × Kind) × Kind × Ty × Ty) := []
  /-- The type parameters of functions with type parameters that the body of the function compares or
  makes bags of (`bag_elem_type`), so that every typed instance of the function has arguments with an
  equality there (`BagInput.baggedCheck`). -/
  bagged : List (Id × List Id) := []
  /-- The functions whose calls give equivalent values at type arguments and at their erasures in both
  programs (`Inox.TypeFree.erasedOfAt`), which the encoder may then call at the erasures of refined type
  arguments (`Sig.erased`). -/
  erased : List Id := []

/-- The types of the elements of bags of the coverage, by their number. -/
def elemTy (elems : Types) (i : Nat) : Ty := (elems.lookup i).getD .IntegerType

/-- Whether each function that predicates may call is a function of the signature without
type parameters, whose body is of `CallExpr` and the same before and after the encoders. -/
def callsCheck (S : CSig) (defs : List (Id × List Id × List Id × Expr × Expr)) : Bool :=
  S.calls.all fun (f, ps, body) =>
    Inox.CallPred.callCheck S.sig.calls ps body body && (entryAt S.funs f []).isSome &&
    match defs.lookup f with
    | some ([], ps', b, b') =>
      ps' == ps && Inox.CallPred.callCheck S.sig.calls ps body b &&
        Inox.CallPred.callCheck S.sig.calls ps body b'
    | _ => false

/-- Whether the body after the encoders of each function of the signature is what the
encoder makes of its body in the input, at type arguments for those of `ats`. -/
def bodiesCheck (N : Names) (S : CSig) (E : Kinds) (defs : List (Id × List Id × List Id × Expr × Expr))
    (scopes : List (Id × List Nat × Scope)) (scopesAt : List (Id × List Ty × Scope))
    (ats : List (Id × List Ty × List Kind × Kind) := S.funsAt) : Bool :=
  (S.funs.all fun (f, is, ks, k) =>
    match defs.lookup f, entryAt scopes f is with
    | some (_, params, body, body'), some C =>
      encodesCheck N S C.types (kindOf E S C) (S.total.contains (f, is)) (params.zip ks) body body' k
        (S.flat.contains (f, is))
    | _, _ => false) &&
  ats.all fun (f, tps, ks, k) =>
    match defs.lookup f, entryOf scopesAt f tps with
    | some (_, params, body, body'), some C =>
      encodesCheck N S C.types (kindOf E S C) (S.sig.totalAt f tps) (params.zip ks) body body' k false
    | _, _ => false

/-- Whether an entry at type arguments has a scope, in which its body is checked. The entries without one are of
functions with type parameters, whose bodies are checked at the elements of these (`Inox.BagInput.AtsOk`). -/
def scopedAt (scopesAt : List (Id × List Ty × Scope)) (e : Id × List Ty × List Kind × Kind) : Bool :=
  (entryOf scopesAt e.1 e.2.1).isSome

/-- Whether the bodies of the functions of the signature are encoded (`bodiesCheck`), at type arguments where these
have a scope, and the functions that predicates may call are checked (`callsCheck`). -/
def defsCheck (N : Names) (S : CSig) (E : Kinds) (defs : List (Id × List Id × List Id × Expr × Expr))
    (scopes : List (Id × List Nat × Scope)) (scopesAt : List (Id × List Ty × Scope)) : Bool :=
  bodiesCheck N S E defs scopes scopesAt (S.funsAt.filter (scopedAt scopesAt)) && callsCheck S defs

/-- Whether a predicate of a refined type on values that hold bags, which may mention the variables before
it (the components before it of a dependent tuple), is encoded for the signature `S`, whose functions have
values where their encodings do. -/
def predOk (N : Names) (S : CSig) (E : Kinds)
    (p : List (Nat × Ty) × List (Id × Kind) × Kind × Id × Expr × Expr) : Bool :=
  foCheck S p.2.2.1 && p.2.1.all (foCheck S ·.2) &&
    encodesCheck N S p.1 (kindOf E S ⟨p.1, []⟩) true ((p.2.2.2.1, p.2.2.1) :: p.2.1)
      p.2.2.2.2.1 p.2.2.2.2.2 .bool false

/-- Whether the predicates of the signature `S` are encoded for the signature `low` of the functions that
they may call, which are encoded too. -/
def predsCheck (N : Names) (S low : CSig) (E : Kinds) (defs : List (Id × List Id × List Id × Expr × Expr))
    (scopes : List (Id × List Nat × Scope)) (scopesAt : List (Id × List Ty × Scope)) : Bool :=
  S.preds.isEmpty || (S.elems.all (foCheck S ·.1) &&
    bodiesCheck N low E defs scopes scopesAt && S.preds.all (predOk N low E))

mutual
/-- Whether two types differ, other than in the predicates and the parameters of dependent types. -/
def tyNe : Ty → Ty → Bool
  | .TypeParameter a, .TypeParameter b => a != b
  | .BVType s w, .BVType s' w' => s != s' || w != w'
  | .FPType e s, .FPType e' s' => e != e' || s != s'
  | .SetType t, .SetType u | .BagType t, .BagType u | .RefinementType _ t _, .RefinementType _ u _ =>
    tyNe t u
  | .MapType t u, .MapType t' u' => tyNe t t' || tyNe u u'
  | .TupleType ts, .TupleType us => tysNe ts us
  | .ADTType s ts, .ADTType s' us => s != s' || tysNe ts us
  | .FunctionType ts t, .FunctionType us u => tysNe ts us || tyNe t u
  | t, u => t.ctorIdx != u.ctorIdx
/-- Whether two lists of types differ (`tyNe`). -/
def tysNe : List Ty → List Ty → Bool
  | [], [] => false
  | t :: ts, u :: us => tyNe t u || tysNe ts us
  | _, _ => true
end

mutual
theorem tyNe_self : ∀ t : Ty, tyNe t t = false
  | .TypeParameter _ | .BVType _ _ | .FPType _ _ => by simp [tyNe]
  | .SetType t | .BagType t | .RefinementType _ t _ => by simp only [tyNe]; exact tyNe_self t
  | .MapType t u => by simp [tyNe, tyNe_self t, tyNe_self u]
  | .TupleType ts => by simp only [tyNe]; exact tysNe_self ts
  | .ADTType _ ts => by simp [tyNe, tysNe_self ts]
  | .FunctionType ts t => by simp [tyNe, tysNe_self ts, tyNe_self t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .PropType | .PiType _ _ | .SigmaType _ _ => by simp [tyNe]
theorem tysNe_self : ∀ ts : List Ty, tysNe ts ts = false
  | [] => rfl
  | t :: ts => by simp [tysNe, tyNe_self t, tysNe_self ts]
end

/-- Whether the elements of the type `t` are of `prs`, and those of a type of bags of `own` (`PartOk`). -/
def partCheck (Te : Types) (own prs : List Nat) (t : Ty) : Bool :=
  (Te.all fun p => tyNe p.2 t || prs.contains p.1) &&
    match t with
    | .BagType A => Te.all fun p => tyNe p.2 A || own.contains p.1
    | _ => true

/-- Whether the parts of the type `t` are of `partCheck` (`PartsOf`). -/
def partsCheck (Te : Types) (own prs : List Nat) : Ty → Bool
  | .BagType t => partCheck Te own prs (.BagType t)
  | .SetType t => partCheck Te own prs (.SetType t) && partsCheck Te own prs t
  | .RefinementType x t p => partCheck Te own prs (.RefinementType x t p) && partsCheck Te own prs t
  | .MapType k v => partCheck Te own prs (.MapType k v) && (partsCheck Te own prs k && partsCheck Te own prs v)
  | .TupleType [] => partCheck Te own prs (.TupleType [])
  | .TupleType (t :: ts) =>
    partCheck Te own prs (.TupleType (t :: ts)) && (partsCheck Te own prs t && partsCheck Te own prs (.TupleType ts))
  | t => partCheck Te own prs t

@[local simp] theorem size_ty_pos (t : Ty) : 0 < sizeOf t := by cases t <;> simp <;> omega

/-- What an environment makes of a type that it has of itself, or that is one of elements. -/
def elemAt (T0 : Nat → Ty) (Te : Types) (t : Ty) : Option Ty :=
  if closedTy t then some t else (Te.find? fun p => tyEq p.2 t).map fun p => T0 p.1

/-- The type of the tuples of a value of the type `t` and of those of a tuple of the second type. -/
def consTy (t : Ty) : Ty → Ty
  | .TupleType ts => .TupleType (t :: ts)
  | u => u

/-- The type of the functions of the components of a tuple of the first type. -/
def fnOf : Ty → Ty → Ty
  | .TupleType ts, u => .FunctionType ts u
  | t, _ => t

/-- What the environments that make the types of elements `Te` those of `T0` make of the type `t` of
`FnsTy` (`atTy_eq`). -/
def atTy (T0 : Nat → Ty) (Te : Types) : Ty → Ty
  | .RefinementType x t p =>
    (elemAt T0 Te (.RefinementType x t p)).getD (.RefinementType x (atTy T0 Te t) p)
  | .SetType t => (elemAt T0 Te (.SetType t)).getD (.SetType (atTy T0 Te t))
  | .BagType t => (elemAt T0 Te (.BagType t)).getD (.BagType (atTy T0 Te t))
  | .MapType t u => (elemAt T0 Te (.MapType t u)).getD (.MapType (atTy T0 Te t) (atTy T0 Te u))
  | .TupleType (t :: ts) => (elemAt T0 Te (.TupleType (t :: ts))).getD
      (consTy (atTy T0 Te t) (atTy T0 Te (.TupleType ts)))
  | .FunctionType ts u => (elemAt T0 Te (.FunctionType ts u)).getD
      (fnOf (atTy T0 Te (.TupleType ts)) (atTy T0 Te u))
  | t => (elemAt T0 Te t).getD t
termination_by t => sizeOf t

/-- Whether a quantifier may range over the values of the type `t`, of the kind `k`, that may hold
functions, of the types and the kinds `G`, and the sorts `F` at type arguments, of the kinds of `F` (`FnsTyAt`):
where `b`, the elements of the bags in it are of `own`, and its sorts are those that `F` tells by `true`, but in the
arguments of functions. -/
def fnTyCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own prs : List Nat)
    (G : List (Ty × Kind)) (F : List (Bool × Id × List Ty × Kind)) : Bool → Ty → Kind → Bool
  | b, t, k =>
    (argTyCheck N S Te t k && (!b || partsCheck Te own prs t)) ||
    match t, k with
    | .ADTType s args, k => F.any fun r => r.2.1 == s && tysEq r.2.2.1 args && kindEq r.2.2.2 k && (!b || r.1)
    | .FunctionType ts u, .fn ks k =>
      (G.any fun p => tyEq p.1 (atTy T0 Te (.FunctionType ts u)) && kindEq p.2 (.fn ks k)) &&
        (!S.sig.cmpArgs ks || argTyCheck N S Te (.TupleType ts) (.tuple ks)) &&
        fnTyCheck N S T0 Te own prs G F false (.TupleType ts) (.tuple ks) && fnTyCheck N S T0 Te own prs G F true u k
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      fnTyCheck N S T0 Te own prs G F b t k && fnTyCheck N S T0 Te own prs G F b (.TupleType ts) (.tuple ks)
    | _, _ => false
termination_by _ t => sizeOf t

/-- Whether the type `t` of the kind `k` is one that `base` accepts, one of the sorts `F` at type
arguments, of the kinds of `F`, or a tuple of such types (`Inox.Encoded.DataTy`). -/
def dataCheck (base : Ty → Kind → Bool) (F : List (Id × List Ty × Kind)) : Ty → Kind → Bool
  | t, k =>
    base t k ||
    match t, k with
    | .ADTType s args, k => F.any fun r => r.1 == s && tysEq r.2.1 args && kindEq r.2.2 k
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      dataCheck base F t k && dataCheck base F (.TupleType ts) (.tuple ks)
    | _, _ => false
termination_by t => sizeOf t

/-- Whether the kind of the results `u` of functions is that of a literal, where `u` is the type of
one. -/
def litKind : Ty → Kind → Bool
  | .IntegerType, .int | .BooleanType, .bool | .UnitType, .prim .unit => true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ => false
  | _, _ => true

/-- `litKind`, where the kind may also be the one of the elements `i` of bags. -/
def litKindAt (S : CSig) (u : Ty) (k : Kind) : Bool :=
  litKind u k || match k with | .elem i => litKind u (elemKindAt S i) | _ => false

/-- Whether the types of functions `G`, which mention no bags of the encoder, are of one kind each, and their
results are of the kinds of literals where they are of their types (`litKindAt`). -/
def fnsCheck (N : Names) (S : CSig) (G : List (Ty × Kind)) : Bool :=
  G.all fun p => noBag N p.1 && (match p with | (.FunctionType _ u, .fn _ k) => litKindAt S u k | _ => true) &&
    G.all fun q => tyNe p.1 q.1 || kindEq p.2 q.2

/-- Whether quantifiers may range over the types `S.fns`, that may hold functions, which the encoder makes the
types `t'` of, where the values of the elements `own` of bags are of their types: they are of `FnsTy`, with the
types of functions `G` and the sorts `F`, but for those with refinements, which other checks decide. -/
def quantFnsCheck (N : Names) (S : CSig) (elems : Types) (own : List Nat) (G : List (Ty × Kind))
    (F : List (Bool × Id × List Ty × Kind)) : Bool :=
  S.fns.all fun (Te, k, t, t') => !tyEq (erase t) t || S.totalFns && tyEq (encTy N t) t' &&
    fnTyCheck N S (elemTy elems) Te own (Te.map (·.1)) G F true t k

/-- The types of functions in the type `t` of the kind `k`, as `atTy` makes them. -/
def fnKindsIn (T0 : Nat → Ty) (Te : Types) : Ty → Kind → List (Ty × Kind)
  | .FunctionType ts u, .fn ks k =>
    (atTy T0 Te (.FunctionType ts u), .fn ks k) :: fnKindsIn T0 Te (.TupleType ts) (.tuple ks) ++
      fnKindsIn T0 Te u k
  | .TupleType (t :: ts), .tuple (k :: ks) =>
    fnKindsIn T0 Te t k ++ fnKindsIn T0 Te (.TupleType ts) (.tuple ks)
  | .SetType t, .set k => fnKindsIn T0 Te t k
  | .MapType t u, .map kk kv => fnKindsIn T0 Te t kk ++ fnKindsIn T0 Te u kv
  | _, _ => []
termination_by t => sizeOf t

/-- Whether the invariant of a sort of `ranges`, if it has one, is encoded for the signature `S`, whose
functions have values where their encodings do and don't range over the types of elements. -/
def invOk (N : Names) (S : CSig) (Te : Types) (E : Kinds) (r : Id × List Ty × Kind) : Bool :=
  match S.invs.lookup r.1 with
  | none => true
  | some g => foCheck S r.2.2 && encodesCheck N S Te (kindOf E S ⟨Te, []⟩) true [("x", r.2.2)]
      (Inox.Encoded.invCall g r.2.1 "x") (Inox.Encoded.invCall g (encTys N r.2.1) "x") .bool false

/-- Whether the predicates of the types of the fields of a sort at type arguments are encoded for the
signature `S`, like the invariants in `invOk`. The types of the elements of bags in terms of the type
parameters are, at the type arguments, those of `Te`. -/
def refOk (N : Names) (S : CSig) (Te : Types) (E : Kinds) : SortRefs → Bool
  | (_, args, tps, L, rs) => noBags N args &&
    L.all (fun (i, V) => tyEq (erase V) V && Te.any fun (j, T) => j == i && tyEq (fieldAt tps args V) T) &&
    rs.all fun (k, x, p, p') => foCheck S k &&
      encodesCheck N S L (kindOf E S ⟨L, []⟩) true [(x, k)] p p' .bool false

/-- Whether the invariants of the sorts of `ranges` and the predicates `refs` of the types of their fields are
encoded for the signature `bare` of the functions that they may call, which are encoded too. -/
def invsCheck (N : Names) (S bare : CSig) (Te : Types) (E : Kinds)
    (defs : List (Id × List Id × List Id × Expr × Expr)) (scopes : List (Id × List Nat × Scope))
    (scopesAt : List (Id × List Ty × Scope)) (ranges : List (Id × List Ty × Kind)) (refs : List SortRefs) :
    Bool :=
  (ranges.all (fun r => (S.invs.lookup r.1).isNone) && refs.all (·.2.2.2.2.isEmpty)) || (S.elems.all (foCheck S ·.1) &&
    bodiesCheck N bare E defs scopes scopesAt && ranges.all (invOk N bare Te E) &&
    refs.all (refOk N bare Te E))

/-- The signature without anything. -/
def CSig.empty : CSig :=
  { ctors := [], funs := [], unint := [], flat := [], sorts := [], elems := [], paramKind := .int }

def Coverage.none (n : Nat) (why : String) : Coverage :=
  { names := namesOf { rows := [] }, sig := .empty, kinds := {}, defs := [], scopes := [], scopesAt := [],
    elems := [], vars := [], covered := [], constraints := n, first := some why }

/-- The check of a proposition in a position where its truth is read, such as a constraint (`TruthEnc`): its
encoding with the converse where bodies may assume propositions, or else, where they may, the connectives and
quantifiers on the way to the parts that are so encoded. A quantifier there may range over the types of
functions of `CSig.fns` (`paramsCheck` without the converse), as it is only read as a truth: its parameters
needn't have values that the encoded ones give back. Elsewhere, such as in the bodies of functions, in the
arguments of calls or in a proposition that is passed on or compared, a quantifier encoded with the converse
may not range over these: the input's typing of functions whose bodies have assumptions need not be
determined, as an assumption in the body of a closure may be undetermined, so the converse of determination
fails (see `doc/input.md`). -/
def truthCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind)
    (Γ : List (Id × Kind)) (e e' : Expr) : Bool :=
  encodesCheck N S Te g S.asms Γ e e' (truthKind (g Γ e) e false S.asms) false ||
    S.asms && match e, e' with
    | .Forall ps body, .Forall ps' body' =>
      match paramsCheck N S Te false ps ps' with
      | some ks =>
        truthCheck N S Te g ((param_ids ps).zip ks ++ Γ) body body' &&
          (!S.skips || encodesCheck N S Te g true ((param_ids ps).zip ks ++ Γ) body body'
            (truthKind (g ((param_ids ps).zip ks ++ Γ) body) body false true) false)
      | none =>
        paramsEq ps ps' && ps.all (fun p => inhabCheck S Te (paramTy p)) &&
          truthCheck N S Te g (dropIds (param_ids ps) Γ) body body' &&
          (!S.skips || encodesCheck N S Te g true (dropIds (param_ids ps) Γ) body body'
            (truthKind (g (dropIds (param_ids ps) Γ) body) body false true) false)
    | .PropNot a, .PropNot a' => truthCheck N S Te g Γ a a'
    | .PropImplies a b, .PropImplies a' b' => truthCheck N S Te g Γ a a' && truthCheck N S Te g Γ b b'
    | .PropEquals a b, .PropEquals a' b' => truthCheck N S Te g Γ a a' && truthCheck N S Te g Γ b b'
    | .PropIf c a b, .PropIf c' a' b' =>
      truthCheck N S Te g Γ c c' && truthCheck N S Te g Γ a a' && truthCheck N S Te g Γ b b'
    | .PropAnd [], .PropAnd [] => true
    | .PropAnd (a :: es), .PropAnd (a' :: es') =>
      truthCheck N S Te g Γ a a' && truthCheck N S Te g Γ (.PropAnd es) (.PropAnd es')
    | .PropOr [], .PropOr [] => true
    | .PropOr (a :: es), .PropOr (a' :: es') =>
      truthCheck N S Te g Γ a a' && truthCheck N S Te g Γ (.PropOr es) (.PropOr es')
    | _, _ => false
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem truthCheck_sound {N : Names} {S : CSig} {Te : Types} {g : List (Id × Kind) → Expr → Kind} :
    ∀ (n : Nat) {Γ : List (Id × Kind)} {e e' : Expr}, sizeOf e < n → truthCheck N S Te g Γ e e' = true →
      TruthEnc N S.sig (TeOf Te) (fun x => Γ.lookup x) e e'
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Γ, e, e', hn, h => by
    have ih := @truthCheck_sound N S Te g n
    rw [truthCheck.eq_def] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hA, h⟩
    · exact .enc (encodesCheck_sound h) (fun h => by simpa [CSig.sig] using h) (truthKind_ok _ _ _ _)
    have hsk : ∀ {Γ' : List (Id × Kind)} {body body' : Expr},
        (!S.skips || encodesCheck N S Te g true Γ' body body' (truthKind (g Γ' body) body false true) false) = true →
        S.sig.skips = true → ∃ kb ub, TruthKind kb body ub true ∧
          Encodes N S.sig (TeOf Te) true (fun x => Γ'.lookup x) body body' kb ub := by
      intro Γ' body body' h hs
      have hs' : S.skips = true := by simpa [CSig.sig] using hs
      simp only [hs', Bool.not_true, Bool.false_or] at h
      exact ⟨_, _, truthKind_ok _ _ _ _, encodesCheck_sound h⟩
    split at h
    · next ps body ps' body' =>
      simp only [Expr.Forall.sizeOf_spec] at hn
      split at h
      · next ks hks =>
        simp only [Bool.and_eq_true] at h
        have hb := ih (by omega) h.1
        have hs := hsk h.2
        simp only [List.lookup_append] at hb hs
        exact .forall_ (paramsCheck_sound hks) hb hs
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        obtain ⟨⟨⟨hp, hi⟩, hb⟩, hs⟩ := h
        cases paramsEq_eq hp
        have hb := ih (by omega) hb
        have hs := hsk hs
        simp only [lookup_drop] at hb hs
        exact .forallUnused (fun p hp => inhabCheck_sound (hi p hp)) hb hs
    · simp only [Expr.PropNot.sizeOf_spec] at hn
      exact .not (ih (by omega) h)
    · simp only [Expr.PropImplies.sizeOf_spec] at hn
      simp only [Bool.and_eq_true] at h
      exact .implies (ih (by omega) h.1) (ih (by omega) h.2)
    · simp only [Expr.PropEquals.sizeOf_spec] at hn
      simp only [Bool.and_eq_true] at h
      exact .equals (ih (by omega) h.1) (ih (by omega) h.2)
    · simp only [Expr.PropIf.sizeOf_spec] at hn
      simp only [Bool.and_eq_true] at h
      exact .ite (ih (by omega) h.1.1) (ih (by omega) h.1.2) (ih (by omega) h.2)
    · exact .andNil
    · simp only [Expr.PropAnd.sizeOf_spec, List.cons.sizeOf_spec] at hn
      simp only [Bool.and_eq_true] at h
      exact .andCons (ih (by omega) h.1) (ih (by simp only [Expr.PropAnd.sizeOf_spec]; omega) h.2)
    · exact .orNil
    · simp only [Expr.PropOr.sizeOf_spec, List.cons.sizeOf_spec] at hn
      simp only [Bool.and_eq_true] at h
      exact .orCons (ih (by omega) h.1) (ih (by simp only [Expr.PropOr.sizeOf_spec]; omega) h.2)
    · cases h

/-- What the checks give of a coverage. -/
def Coverage.Ok (C : Coverage) : Prop :=
  sigOk C.sig = true ∧ defsCheck C.names C.sig C.kinds C.defs C.scopes C.scopesAt = true ∧
    (∀ p ∈ C.covered, truthCheck C.names C.sig C.elems (kindOf C.kinds C.sig ⟨C.elems, []⟩) C.vars p.1 p.2 = true) ∧
    predsCheck C.names C.sig (C.sig.low C.low C.lowAt) C.kinds C.defs C.scopes C.scopesAt = true ∧
    invsCheck C.names C.sig (C.sig.bare C.bare C.bareAt) C.elems C.kinds C.defs C.scopes C.scopesAt
      C.ranges C.refs = true ∧
    fnsCheck C.names C.sig C.fnKinds = true

/-- The coverage `C` with the constraints among `C.covered` that the check accepts, where the
functions are checked. -/
def gate (C : Coverage) : Coverage :=
  if sigOk C.sig && defsCheck C.names C.sig C.kinds C.defs C.scopes C.scopesAt &&
      predsCheck C.names C.sig (C.sig.low C.low C.lowAt) C.kinds C.defs C.scopes C.scopesAt &&
      invsCheck C.names C.sig (C.sig.bare C.bare C.bareAt) C.elems C.kinds C.defs C.scopes C.scopesAt
        C.ranges C.refs &&
      fnsCheck C.names C.sig C.fnKinds then
    let covered := C.covered.filter fun p =>
      truthCheck C.names C.sig C.elems (kindOf C.kinds C.sig ⟨C.elems, []⟩) C.vars p.1 p.2
    { C with covered := covered, first := if covered.length == C.constraints then none else C.first }
  else Coverage.none C.constraints "its functions are not checked"

theorem gate_ok (C : Coverage) : (gate C).Ok := by
  unfold gate
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, fun p hp => (List.mem_filter.1 hp).2, h.1.1.2, h.1.2, h.2⟩
  · exact ⟨by simp [Coverage.none, CSig.empty, sigOk],
      by simp [Coverage.none, CSig.empty, defsCheck, bodiesCheck, callsCheck],
      fun p hp => by simp [Coverage.none] at hp, by simp [Coverage.none, CSig.empty, predsCheck],
      by simp [Coverage.none, invsCheck], by simp [Coverage.none, CSig.empty, fnsCheck]⟩

/-- A function that is read on both sides of the encoders, with the types of elements of bags in its
sorts and its body, and with its calls, each with its type arguments. -/
structure ReadFun where
  name : Id
  tparams : List Id
  params : List Id
  sorts : List Ty
  ret : Ty
  body : Expr
  body' : Expr
  elems : List Ty
  calls : List (Id × List Ty)
  /-- The types of the parameters of the lambdas in the body. -/
  lams : List (List Ty)
  /-- The types of the parameters of the quantifiers in the body, with those after the encoders. -/
  quants : List (Ty × Ty)

/-- What is read of a certificate. -/
structure Read where
  names : Names
  datas : List Data
  inner : Inner
  sorts : List (Id × List Id × List (Id × List Param))
  /-- The same, where each constructor also has its fields after the encoders. -/
  sortsEnc : List (Id × List Id × List (Id × List Param × List Param))
  /-- For the predicates of the types of the fields of the datatypes with type parameters, these, the types of
  elements of bags and the calls. -/
  fieldUses : List (Id × List Id × List Ty × List (Id × List Ty))
  /-- The functions, and those of the invariants of the datatypes. -/
  funs : List ReadFun
  /-- The uninterpreted functions: their type parameters and the types of their parameters and of
  their results. -/
  unints : List (Id × List Id × List Ty × Ty)
  /-- The types of the uninterpreted functions, with the refinements inside of them, and those after the encoders. -/
  unintTys : List (Ty × Ty) := []
  invs : List (Id × Id)
  merge : Option (Id × Id)
  extEq : Bool
  /-- Whether the values of function types are total, or may be partial: quantifiers then skip the
  instances that get stuck. -/
  totalFuns : Bool
  vars : List (Id × Ty)
  /-- The types of the variables with the refinements inside of them, and those after the encoders. -/
  varTys : List (Id × Ty × Ty) := []
  /-- The types of the variables of refinements of types without functions at the top, with these refinements, and
  their encodings. -/
  refTys : List (Ty × Ty) := []
  constraints : List (Except String (Expr × Expr))
  /-- The types of elements of bags in the constraints and in the variables, and the type parameters. -/
  elems : List Ty
  calls : List (Id × List Ty)
  /-- The types of the parameters of the lambdas in the constraints. -/
  lams : List (List Ty)
  /-- The types of the parameters of the quantifiers in the constraints, with those after the encoders. -/
  quants : List (Ty × Ty)
  /-- The equalities of their own of the datatypes (`datatype-equality`): the sort and the function. -/
  eqs : List (Id × Id) := []

/-- The types of the parameters of the lambdas in a term. -/
partial def lamsIn (c : Ctx) : Sexp → List (List Ty)
  | .expr [.atom "lambda", .expr ps, b] =>
    (ps.mapM fun (p : Sexp) => match p with
      | .expr [_, s] => paramTyOf c s
      | _ => none).toList ++ lamsIn c b
  | .expr xs => xs.flatMap (lamsIn c)
  | _ => []

/-- The types of the parameters of the quantifiers in a term of the input, with those in its encoding,
which has the same quantifiers. -/
def quantsIn (cin cout : Ctx) (i e : Sexp) : List (Ty × Ty) :=
  ((quantTysIn cin i).zip (quantTysIn cout e)).filterMap fun
    | (some T, some T') => some (T, T')
    | _ => none

/-- The predicates of the refined types of the fields of a datatype. -/
partial def fieldPreds : Sexp → List Sexp
  | .expr [.atom "!", base, .atom ":var", _, .atom ":restrict", p] => p :: fieldPreds base
  | .expr xs => xs.flatMap fieldPreds
  | .atom _ => []

/-- The type of a field after the encoders, where that in the input is `T` and that in the encoded program
is `T'`, if it is read: its predicates are those of `T'`. -/
def encField (N : Names) : Ty → Option Ty → Ty
  | .RefinementType x T _, some (.RefinementType _ T' p') => .RefinementType x (encField N T (some T')) p'
  | T, _ => encTy N T

/-- The types of the arguments of the functions in the values of the types `Ts`. -/
def argsIn (Ts : List Ty) : List (List Ty) :=
  (Ts.flatMap partsTy).filterMap fun | .FunctionType ts _ => some ts | _ => none

/-- The datatypes whose fields hold bags, or values of the datatypes `seeds`, with these. -/
def bagDatas (ds : List Data) (seeds : List Id) : List Id :=
  go ds.length []
where
  go : Nat → List Id → List Id
    | 0, l => l
    | n + 1, l => go n ((ds.filter fun d => seeds.contains d.name || d.ctors.any fun (_, fs) => fs.any fun (_, T) =>
        (partsTy T).any fun
          | .BagType _ => true
          | .ADTType s _ => l.contains s
          | _ => false).map (·.name))

/-- The types of datatypes in a type of parameters of quantifiers that hold bags, or may at some type
arguments. Quantifiers range over them as over types of elements of bags. -/
def rangesOf (withBags : List Id) (T : Ty) : List Ty :=
  let open_ (T : Ty) : Bool := (partsTy T).any fun
    | .BagType _ | .TypeParameter _ => true
    | .ADTType s _ => withBags.contains s
    | _ => false
  (partsTy T).filter fun
    | .ADTType s args => withBags.contains s || args.any open_
    | _ => false

/-- The types of datatypes at type arguments in the arguments of the functions of the type `T`. The functions
take their values as they do elements of bags. -/
def fnArgsOf (T : Ty) : List Ty :=
  (partsTy T).flatMap fun
    | .FunctionType ts _ => (ts.flatMap partsTy).filter fun
      | .ADTType _ args => !args.isEmpty
      | _ => false
    | _ => []

/-- The types of elements of bags and the calls of functions at type arguments in a term, with the types
of datatypes that hold bags and that quantifiers range over. -/
partial def usesIn (c : Ctx) (I : Inner) (withBags : List Id) (s : Sexp) (acc : List Ty × List (Id × List Ty)) :
    List Ty × List (Id × List Ty) :=
  let addTy (T : Option Ty) := (addTys acc.1 (elemsOf I T.toList), acc.2)
  let callOf (k : String) (tps : List Ty) (acc : List Ty × List (Id × List Ty)) :=
    let f := c.table.id k
    if ["function", "uninterpreted"].contains (c.table.kind k) &&
      !acc.2.any (fun e => e.1 == f && tysEq e.2 tps) then (acc.1, acc.2 ++ [(f, tps)]) else acc
  match s with
  | .atom a => callOf a [] acc
  | .expr [.atom "Bag", _] => addTy (erasedTy c s)
  | .expr [.atom "as", .atom "bag.empty", t] => addTy (erasedTy c (.expr [.atom "Bag", t]))
  | .expr [.atom "bag.singletonOf", t, x, k] =>
    usesIn c I withBags k (usesIn c I withBags x (addTy (erasedTy c (.expr [.atom "Bag", t]))))
  | .expr [.atom "as", .atom k, .expr ts] =>
    if ["function", "uninterpreted"].contains (c.table.kind k) then
      let acc := ts.foldl (fun acc t => usesIn c I withBags t acc) acc
      callOf k (ts.map fun t => (tyOf c t).getD (readTy t)) acc
    else usesIn c I withBags (.expr ts) acc
  | .expr [.atom "forall", .expr ps, b] | .expr [.atom "exists", .expr ps, b] =>
    let acc := ps.foldl (fun acc p => match p with
      | .expr [.atom _, t] =>
        let acc := usesIn c I withBags t acc
        (addTys acc.1 ((erasedTy c t).toList.flatMap (rangesOf withBags)), acc.2)
      | _ => acc) acc
    usesIn c I withBags b acc
  | .expr (.atom a :: args) =>
    if c.table.kind a == "sort" then addTy (erasedTy c s)
    else args.foldl (fun acc t => usesIn c I withBags t acc) (callOf a [] acc)
  | .expr xs => xs.foldl (fun acc t => usesIn c I withBags t acc) acc

/-- The sorts in a term: those of its symbols and of its variables. -/
partial def sortsIn : Sexp → List Sexp
  | .expr [.atom "as", _, s] => [s]
  | .expr [.atom q, .expr ps, b] =>
    (if ["forall", "exists", "lambda"].contains q then
      ps.filterMap fun | .expr [_, s] => some s | _ => none
    else ps.flatMap sortsIn) ++ sortsIn b
  | .expr xs => xs.flatMap sortsIn
  | _ => []

/-- The declarations of the datatypes of a declaration of mutually recursive ones, one by one,
which are the same sorts of the program. -/
def splitDatatypes : Sexp → List Sexp
  | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
    if sorts.length == decls.length && sorts.length > 1 then
      (sorts.zip decls).map fun (s, d) =>
        .expr [.atom "declare-datatypes", .expr [s], .expr [d]]
    else [.expr [.atom "declare-datatypes", .expr sorts, .expr decls]]
  | d => [d]

/-- What `s`, `n` deep, says of the sorts of the symbols: the sorts `R` under which it names each
symbol `f`, `(as f R)`; the type parameters that a `par` binds in it, but those of the
declarations of uninterpreted functions `(declare-fun (par (A …) (f (S …) R)))`; and these
declarations, with their type parameters and the sort of their results. None where `s` is deeper
than `n`. -/
def sortsNamed : Nat → Sexp → Option (List (String × Sexp) × List String × List (String × List Sexp × Sexp))
  | 0, _ => none
  | _ + 1, .atom _ => some ([], [], [])
  | n + 1, .expr items => do
    -- the parts of `items` that are looked into, and what `items` itself says
    let (parts, own) : List Sexp × (List (String × Sexp) × List String × List (String × List Sexp × Sexp)) :=
      match items with
      | [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr [.atom f, .expr ps, ret]]] =>
        (ret :: ps, [], [], [(f, tps, ret)])
      | [.atom "as", .atom f, R] => (items, [(f, R)], [], [])
      | .atom "par" :: .expr tps :: _ => (items, [], tps.filterMap (fun | .atom a => some a | _ => none), [])
      | _ => (items, [], [], [])
    let rs ← parts.mapM (sortsNamed n)
    pure (own.1 ++ rs.flatMap (·.1), own.2.1 ++ rs.flatMap (·.2.1), own.2.2 ++ rs.flatMap (·.2.2))

/-- The table where the uninterpreted functions without type arguments (`Table.unkeyed`) whose
calls the certificate `cert` doesn't name at a single instance are of no kind that the reader
reads, so that their calls are refused. A call of one of them reads as the call of the function
`UninterpretedCall f []` whatever the sort `R` that it is under, `(as f R)`, which picks the
instance of the function, and so must be the same for all its calls. The instance is single where
every call is under the same sort `R`, where `R` mentions no type parameter that a `par` binds,
whose instances may be several (those of the function of a `define-fun` of `par`, whose body calls
it, at each type argument), and where every type parameter of the declaration of the function is
in the sort of its result, so that `R` gives each (the sorts of the arguments, which the reader
doesn't read, give no other). -/
def Table.oneInstance (cert : Sexp) (t : Table) : Table :=
  let ok : String → Bool := match sortsNamed 100000 cert with
    | none => fun _ => false
    | some (keys, pars, decls) => fun f =>
      let at1 := match (keys.filter (·.1 == f)).map (·.2) with
        | [] => true
        | r :: rs => rs.all (sexpEq r) && !pars.any (sexpMentions · r)
      at1 && (decls.filter (·.1 == f)).all fun (_, tps, ret) => tps.all fun
        | .atom a => sexpMentions a ret
        | _ => false
  let bad := t.unkeyed.filter (!ok ·)
  { t with
    rows := t.rows.map fun (a, k, d) =>
      if bad.contains a then (a, "uninterpreted at several instances", d) else (a, k, d)
    unkeyed := t.unkeyed.filter ok }

/-- The input of a certificate as it is read, with the names `names` of the encoder where they are
given, and otherwise those that `namesOf` finds by the names Inox gives them. -/
def readInput (certificate : Sexp) (names : Option Names := none) : Read :=
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds.flatMap splitDatatypes | _ => []
  -- the uninterpreted functions that are functions of their own, without the other declarations at instances
  let insts := instUnints symbols definitions
  let definitions := definitions.filter fun
    | .expr [.atom "declare-fun", .atom f, _, _] => insts.contains f
    | _ => true
  let us : List (String × List Sexp) := definitions.filterMap fun
    | .expr [.atom "declare-fun", .atom f, _, _] => some (f, [])
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr (.atom f :: _)]] =>
      some (f, tps)
    | _ => none
  -- whether the input may compare functions: unless the certificate says that it doesn't
  let extEq := !(sectionOf certificate "simplifications").contains
    (.expr [.atom "function-equality", .atom "none"])
  -- whether the values of function types are total, where the certificate says so
  let totalFuns := (sectionOf certificate "simplifications").contains
    (.expr [.atom "function-types", .atom "total"])
  let constraints := input.filterMap fun
    | .expr (.atom "constraint" :: i :: .expr [.atom "encoded", e] :: _) =>
      some (unintArgs us i, unintArgs us e)
    | _ => none
  let tin := (Table.of symbols).oneInstance certificate
  let same := tin.sameUnints.filter insts.contains
  let tin := tin.unints same
  let tout := (Table.of (sectionOf certificate "source-symbols")).oneInstance certificate
  let made := encoderSymbols certificate
  let N := names.getD (namesOf tout made)
  let dts := (datasOf ⟨tin, [], none, fun _ => none⟩ definitions).map (·.name)
  -- treat undeclared sort symbols as uninterpreted sorts (`usort`), matching `Inox.Joined.readInput`
  let tin : Table := { tin with rows := tin.rows.map fun (a, k, d) =>
    if k == "sort" && !dts.contains (tin.id a) && tin.id a != N.wbag && tin.id a != N.bag
    then (a, "usort", d) else (a, k, d) }
  let bound := definitions.flatMap fun
    | .expr [_, .expr (.atom "par" :: .expr tps :: _)] => tps
    | _ => []
  let sorts := symbols.filterMap fun
    | .expr [.atom x, .atom "variable", _, _, sort] => some (x, sort)
    | _ => none
  -- abstract sorts mentioned in top-level constant/function signatures, excluding each
  -- declaration's own `par`-bound type parameters
  let defOpen (d : Sexp) : List String :=
    let (tps, ss) : List String × List Sexp := match d with
      | .expr [.atom "declare-const", _, s] => ([], [s])
      | .expr [.atom "declare-fun", _, .expr ps, ret] => ([], ret :: ps)
      | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr [_, .expr ps, ret]]] =>
        (tps.filterMap fun | .atom a => some a | _ => none, ret :: ps)
      | .expr [.atom def_, _, .expr ps, ret, _] =>
        if def_ == "define-fun" || def_ == "define-fun-rec" then
          ([], ret :: ps.filterMap fun | .expr [_, s] => some s | _ => none)
        else ([], [])
      | .expr [.atom def_, .expr [.atom "par", .expr tps, .expr [_, .expr ps, ret, _]]] =>
        if def_ == "define-fun" || def_ == "define-fun-rec" then
          (tps.filterMap fun | .atom a => some a | _ => none,
           ret :: ps.filterMap fun | .expr [_, s] => some s | _ => none)
        else ([], [])
      | _ => ([], [])
    (openAtoms tin (eraseSort (.expr ss))).filter (!tps.contains ·)
  -- the type parameters of the input: the symbols of its sorts that it doesn't declare, where
  -- the definitions don't bind them
  let used := openAtoms tin (eraseSort (.expr (sorts.map (·.2) ++ constraints.flatMap (sortsIn ·.1))))
  let used := (openAtoms tin (eraseSort (.expr (definitions.flatMap sortsIn)))).foldl
    (fun l a => if bound.contains (.atom a) then l else l.insert a) used
  let used := (definitions.flatMap defOpen).foldl (fun l a => l.insert a) used
  let used := (tin.rows.filterMap fun (a, k, _) => if k == "usort" then some a else none).foldl
    (fun l a => l.insert a) used
  let cin : Ctx := ⟨tin, used, none, fun _ => none⟩
  let cout : Ctx := ⟨tout.unints same, used, none, fun _ => none⟩
  let datas := datasOf cin definitions
  let I := innerOf datas
  -- the datatypes with type parameters and an invariant are read as those with bags: predicates of
  -- refined types can't call their invariants, which are functions with type parameters
  let withBags := bagDatas datas (((invsOf cin definitions).map (tin.id ·.1)).filter fun s =>
    datas.any fun d => d.name == s && !d.tparams.isEmpty)
  let ann := annotate N tin tout
  -- the function that the encoder of merges of maps calls, and the function that it calls
  let merge : Option (Id × Id) :=
    let find := tout.named made
    match find "function" "mapMerge", find "uninterpreted" "merged" with
    | some (f, _, _), some (g, _, _) => some (tout.id f, tout.id g)
    | _, _ => none
  let bodies := encodedBodies input
  let unints := definitions.filterMap fun d =>
    let read (tps : List String) (f : String) (params : List Sexp) (ret : Sexp) :=
      let c := { cin with params := tps ++ used }
      do pure (tin.id f, tps, ← params.mapM (fun p => (erasedTy c p).orElse fun _ => match p with
        | .expr [.atom _, sort] => erasedTy c sort
        | _ => none), ← erasedTy c ret)
    match d with
    | .expr [.atom "declare-fun", .atom f, .expr params, ret] => read [] f params ret
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps,
        .expr [.atom f, .expr params, ret]]] =>
      read (tps.filterMap fun | .atom a => some a | _ => none) f params ret
    | _ => none
  let encoded := (sectionOf certificate "source-definitions").flatMap splitDatatypes
  let funsOut : List Fun := funsOf cout encoded
  let declared (c : Ctx) (d : Sexp) : Option (String × Ty) :=
    let read (tps : List String) (f : String) (params : List Sexp) (ret : Sexp) := do
      let c := { c with params := tps ++ used }
      let ts ← params.mapM fun p => (readSortTy c [] 100 p).orElse fun _ => match p with
        | .expr [.atom _, sort] => readSortTy c [] 100 sort
        | _ => none
      pure (f, .FunctionType ts (← readSortTy c [] 100 ret))
    match d with
    | .expr [.atom "declare-fun", .atom f, .expr params, ret] => read [] f params ret
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr [.atom f, .expr params, ret]]] =>
      read (tps.filterMap fun | .atom a => some a | _ => none) f params ret
    | _ => none
  let unintsOut := encoded.filterMap (declared cout)
  let unintTys : List (Ty × Ty) := definitions.filterMap fun d => do
    let (f, T) ← declared cin d
    some (T, ← unintsOut.lookup f)
  -- a function read on both sides, where its body after the encoders is `body'`; a body whose result has refinements
  -- binds the result to the variable of each, innermost first, and assumes its predicate, as `Inox.Joined.readInput` does
  let readFun (f : Fun) (body' : Sexp) : Option ReadFun := do
    let body' := unintArgs us body'
    let body := ann (unintArgs us f.body) body'
    let refs := (Inox.Joined.peelRefs 100 f.ret).2.map fun (y, p) => (y, unintArgs us p)
    let refs' := (((funsOut.find? (·.name == f.name)).map (Inox.Joined.peelRefs 100 ·.ret |>.2)).getD []).map
      fun (y, p) => (y, unintArgs us p)
    let refs := if refs'.length == refs.length then
      (refs.zip refs').map fun ((y, p), (_, p')) => (y, ann p p') else refs
    let post (c : Ctx) (refs : List (String × Sexp)) (e : Expr) : Option Expr :=
      refs.foldlM (init := e) fun b (y, p) => do
        some (.Let y b (.Assume (← (readExpr c 1000 p).toOption) (.Variable y)))
    let sorts ← f.sorts.mapM (erasedTy f.ctx)
    let ret ← erasedTy f.ctx f.ret
    let e ← post f.ctx refs (← (readExpr f.ctx 1000 body).toOption)
    let cout := { cout with table := { cout.table with sorts := f.ctx.table.sorts }, params := f.ctx.params }
    let e' ← post cout refs' (← (readExpr cout 1000 body').toOption)
    let (elems, calls) := (body :: refs.map (·.2)).foldl (fun acc b => usesIn f.ctx I withBags b acc)
      (elemsOf I (ret :: sorts), [])
    pure ⟨f.name, f.tparams, f.params, sorts, ret, e, e', elems, calls,
      (body :: refs.map (·.2)).flatMap (lamsIn f.ctx),
      quantsIn f.ctx cout body body' ++ (refs.zip refs').flatMap fun (p, p') => quantsIn f.ctx cout p.2 p'.2⟩
  -- the invariants of the datatypes, whose functions are named after the sort where `names` is given, as
  -- `Inox.Joined.readInput` names them, or else are those that the certificate names, by the sort, or that
  -- the encoded program defines with the same body, or named after the sort
  let invNames : List (String × String) := (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "invariants" :: rows) => rows.filterMap fun
      | .expr [.atom sort, .atom g] => some (sort, g)
      | _ => none
    | _ => []
  let invsOut : List (String × Fun) := invsOf cout encoded
  let invs : List (Id × Fun × Option Fun) := (invsOf cin definitions).map fun ((sort, f) : String × Fun) =>
    let out : Option Fun := (invsOut.find? fun (a, _) => tout.id a == tin.id sort).map (·.2)
    let g := if names.isSome then tin.id sort ++ "$inv" else match invNames.lookup sort with
      | some g => tout.id g
      | none => match out.bind fun f' => funsOut.find? fun h =>
          h.body == f'.body && h.params == f'.params && h.sorts == f'.sorts with
        | some h => h.name
        | none => tin.id sort ++ "$inv"
    (tin.id sort, { f with name := g }, out)
  let invFuns := invs.filterMap fun (_, f, out) => out.bind fun f' => readFun f f'.body
  let funs := invFuns ++ (funsOf cin definitions).filterMap fun f =>
    (tin.rows.findSome? fun (a, k, ds) =>
      if k == "function" && ds.head? == some f.name then bodies.lookup a else none).bind (readFun f)
  let vars := sorts.filterMap fun (x, s) => (erasedTy cin s).map (x, ·)
  let pairs := constraints.map fun (i, e) => (ann i e, e)
  -- the sorts of the variables with those after the encoders, their types without the refinements of
  -- their own values, and the predicates of these, which are constraints of the input
  let outs : List (String × Sexp) := (sectionOf certificate "source-symbols").filterMap fun
    | .expr [.atom x, .atom "variable", _, _, sort] => some (x, sort)
    | _ => none
  let varSorts : List (String × Sexp × Option Sexp) := sorts.map fun (x, s) =>
    match outs.lookup x with
    | some s' => (x, ann s s', some s')
    | none => (x, s, none)
  let varTys : List (Id × Ty × Ty) := varSorts.filterMap fun (x, s, s') => do
    let T0 ← erasedTy cin s
    -- a tuple with refined components is of its dependent type, which `Inox.Joined.readInput` gives it too
    let base (c : Ctx) (s : Sexp) := match s, Inox.Joined.varRefs (readSortTy c [] 100) x s with
      | .expr (.atom "Tuple" :: _), some (T, _, _) => match readSortTy c [] 100 s with
        | some (.SigmaType ps U) => some (.SigmaType ps U)
        | _ => some T
      | _, _ => readSortTy c [] 100 (Inox.Joined.peelRefs 100 s).1
    match base cin s, s'.bind (base cout) with
    | some T, some T' => some (x, T, T')
    | _, _ => some (x, T0, encTy N T0)
  let refTys : List (Ty × Ty) := varSorts.filterMap fun (_, s, s') => do
    match readSortTy cin [] 100 s, readSortTy cout [] 100 (← s') with
    | some (.RefinementType x T p), some (.RefinementType x' T' p') =>
      match T with
      | .FunctionType _ _ | .PiType _ _ => none
      | _ => some (.RefinementType x T p, .RefinementType x' T' p')
    | _, _ => none
  let varRefs : List ((List Expr → Expr) × List (Sexp × Sexp)) := varSorts.filterMap fun (x, s, s') => do
    let s' ← s'
    let (_, rs, mk) ← Inox.Joined.varRefs (readSortTy cin [] 100) x s
    let (_, rs', _) ← Inox.Joined.varRefs (readSortTy cout [] 100) x s'
    some (mk, (rs.map (·.2)).zip (rs'.map (·.2)))
  let refPairs := varSorts.flatMap fun (_, s, s') =>
    (fieldPreds s).zip ((s'.map fieldPreds).getD [])
  -- the datatypes, with their fields after the encoders
  let datasEnc := encoded.filterMap fun d => match d with
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom sort, _]], _] => some (tout.id sort, d)
    | _ => none
  let datasIn := definitions.map fun d => match d with
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom sort, _]], _] =>
      match datasEnc.lookup (tin.id sort) with
      | some d' => ann d d'
      | none => d
    | _ => d
  let sortsIn := sortsOf cin datasIn
  let sortsOut := sortsOf { cout with table := { cout.table with sorts := tin.sorts } }
    (datasEnc.map (·.2))
  let sortsEnc := sortsIn.map fun (s, tps, ctors) =>
    let outs := ((sortsOut.lookup s).map (·.2)).getD []
    (s, tps, ctors.map fun (c, ps) => (c, ps, ps.zipIdx.map fun (p, i) => match p with
      | .Param x T => .Param x (encField N T (((outs.lookup c).bind (·[i]?)).map paramTy))))
  let predsIn (par : Bool) := datasIn.filterMap fun d => match d with
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom sort, _]], .expr [decl]] => match decl with
      | .expr (.atom "par" :: .expr tps :: _) => if par then
          some (tin.id sort, tps.filterMap fun | .atom a => some a | _ => none, fieldPreds d) else none
      | _ => if par then none else some (tin.id sort, ([] : List String), fieldPreds d)
    | _ => none
  let fieldUses := (predsIn true).filterMap fun (s, tps, ps) => if ps.isEmpty then none else
    some (s, tps, ps.foldl (fun acc p => usesIn { cin with params := tps ++ cin.params } I withBags p acc)
      ([], []))
  let (elems, calls) := ((predsIn false).flatMap (·.2.2) ++ (pairs ++ refPairs).map (·.1)).foldl
    (fun acc i => usesIn cin I withBags i acc)
    (addTys (addTys (used.map .TypeParameter) (elemsOf I (vars.map (·.2))))
      (vars.flatMap fun x => rangesOf withBags x.2 ++ fnArgsOf x.2), [])
  -- the comparisons of values that hold functions are propositions, on both sides, as are the
  -- calls of functions whose bodies are (`Inox.PropRead.propify`)
  let ctors (enc : Ty → Ty) : List Constructor := datas.flatMap fun d => d.ctors.map fun (c, fs) =>
    .Constructor c d.name (fs.map fun (f, T) => .Param f (enc T))
  let tySig (enc : Ty → Ty) : Inox.PropRead.TySig :=
    { ctors := ctors enc, sorts := sortsIn.map fun (s, tps, _) => (s, tps)
      fns := funs.map fun f => (f.name, f.tparams, enc f.ret) }
  let props := Inox.PropRead.propFuns extEq [] (tySig id)
    (funs.map fun f => (f.name, f.params.zip f.sorts, f.body)) (funs.length + 1) []
  let prop (enc : Ty → Ty) (Γ : List (Id × Ty)) (e : Expr) : Expr :=
    Inox.PropRead.propify extEq [] (tySig enc) props 1000 (Γ.map fun (x, T) => (x, enc T)) e
  let funs := funs.map fun f => { f with
    body := prop id (f.params.zip f.sorts) f.body
    body' := prop (encTy N) (f.params.zip f.sorts) f.body' }
  let readCon (mk : List Expr → Expr) (ps : List (Sexp × Sexp)) : Except String (Expr × Expr) := do
    let es ← ps.mapM fun (i, _) => (readExpr cin 1000 i).mapError fun what => s!"`{what}` is not read"
    let es' ← ps.mapM fun (_, e) => (readExpr cout 1000 e).mapError fun what =>
      s!"`{what}` is not read in its encoded term"
    pure (prop id vars (mk es), prop (encTy N) vars (mk es'))
  -- the equalities of their own of the datatypes: the datatype and the function
  let eqs := definitions.filterMap fun
    | .expr [.atom "datatype-equality", .atom sort, .atom f] => some (tin.id sort, tin.id f)
    | _ => none
  { names := N, datas := datas, inner := I, sorts := sortsIn, sortsEnc := sortsEnc, fieldUses := fieldUses, funs := funs
    unints := unints, unintTys := unintTys, invs := invs.map fun (s, f, _) => (s, f.name), eqs := eqs
    merge := merge, extEq := extEq, totalFuns := totalFuns, vars := vars
    varTys := varTys, refTys := refTys
    constraints := (pairs.map fun p => readCon (·.headD (.BooleanLiteral true)) [p]) ++
      varRefs.map fun (mk, ps) => readCon mk ps
    elems := elems, calls := calls, lams := (pairs ++ refPairs).flatMap fun (i, _) => lamsIn cin i
    quants := (pairs ++ refPairs).flatMap fun (i, e) => quantsIn cin cout i e }

/-- A function at type arguments: at elements of bags where these are types of them. -/
structure FunInst where
  fn : ReadFun
  tps : List Ty
  atElems : Bool

/-- A function at type arguments with its kinds, and with the elements that these are of. -/
structure Entry extends FunInst where
  is : List Nat
  scope : Scope
  kinds : List Kind
  kind : Kind

/-- The functions of the input at the type arguments at which the constraints and the functions
without type parameters call them, and those at which these functions do in turn, with the types of
elements of bags there, and the invariants of the datatypes in these types. The type arguments are types of
elements too where `ok` holds of them. -/
def instsOf (R : Read) (ok : Ty → Bool) : List FunInst × List Ty × List (Id × List Ty) :=
  let start := (R.funs.filter (·.tparams.isEmpty)).map fun f => (f, ([] : List Ty))
  let closed := R.datas.foldl (fun l d => d.ctors.foldl (fun l (_, fs) => fs.foldl (fun l (_, T) =>
    addTys l ((elemsOf R.inner [T]).filter (!mentions d.tparams ·))) l) l) R.elems
  let closed := addTys closed (usesAt closed).1
  let (insts, elems, calls) :=
    go 400 (start ++ (R.calls ++ (usesAt closed).2).flatMap at_) [] (closed.filter ok) (R.calls.filter uninterpreted)
  -- the uninterpreted functions that are called take and return bags of their types
  let own := calls.flatMap fun ((f, args) : Id × List Ty) => (R.unints.filter (·.1 == f)).flatMap fun (_, tps, ts, t) =>
    (t :: ts).map fun T => erase (substTy (tps.zip args) T)
  (insts, addTys elems ((elemsOf R.inner own).filter ok), calls)
where
  uninterpreted (c : Id × List Ty) : Bool := R.unints.any (·.1 == c.1)
  at_ (c : Id × List Ty) : List (ReadFun × List Ty) :=
    if c.2.isEmpty then [] else (R.funs.filter (·.name == c.1)).map fun f => (f, c.2)
  /-- The types of elements of bags and the calls in the predicates of the types of the fields of the
  datatypes in the types, with the calls of their invariants. -/
  usesAt (Ts : List Ty) : List Ty × List (Id × List Ty) :=
    let uses : List (List Ty × List (Id × List Ty)) := (Ts.flatMap partsTy).map fun
      | .ADTType s args =>
        let inv := ((R.invs.lookup s).map (·, args)).toList
        match R.fieldUses.lookup s with
        | some (tps, es, cs) =>
          let σ := substTy (tps.zip args)
          (es.map (erase <| σ ·), inv ++ cs.map fun ((g, us) : Id × List Ty) => (g, us.map σ))
        | none => ([], inv)
      | _ => ([], [])
    (uses.flatMap (·.1), uses.flatMap (·.2))
  go : Nat → List (ReadFun × List Ty) → List FunInst → List Ty → List (Id × List Ty) →
      List FunInst × List Ty × List (Id × List Ty)
    | 0, _, done, elems, us => (done, elems, us)
    | _, [], done, elems, us => (done, elems, us)
    | n + 1, (f, tps) :: rest, done, elems, us =>
      if f.tparams.length != tps.length ||
          done.any (fun i => i.fn.name == f.name && tysEq i.tps tps) then go n rest done elems us
      else
        let σ := f.tparams.zip tps
        let atElems := tps.all fun t => tyEq (erase t) t && ok t
        let calls := f.calls.map fun (g, us) => (g, us.map (substTy σ))
        let own := (f.elems.map fun T => erase (substTy σ T)).filter ok
        let own := own ++ (usesAt own).1.filter ok
        -- the parts of the types of elements that are bags have elements too
        go n (rest ++ (calls ++ (usesAt own).2).flatMap at_) (done ++ [⟨f, tps, atElems⟩])
          (addTys (addTys elems (if atElems then tps else [])) (addTys own (elemsOf R.inner own)))
          (us ++ calls.filter fun c => uninterpreted c && !us.any fun d => d.1 == c.1 && tysEq d.2 c.2)

/-- The predicates of the refined types in the type `t` of a parameter of a quantifier that the check of
types needs (`predCheck`), with what the encoder makes of them in `t'`, those of the values in a value
first. The types of elements of bags are `Te`. -/
partial def predsIn (N : Names) (S : CSig) (Te : Types) (t t' : Ty) :
    List (List (Nat × Ty) × Kind × Id × Expr × Expr) :=
  match t, t' with
  | .RefinementType x A p, .RefinementType _ A' p' =>
    let ps := predsIn N S Te A A'
    if pureCheck S [] t then [] else
      match paramKindCheck N { S with preds := ps.map (fun (L, e) => (L, [], e)) ++ S.preds } Te A A' with
      | some k => ps ++ [(Te, k, x, p, p')]
      | none => ps
  | .BagType A, .ADTType _ [A'] | .SetType A, .SetType A' => predsIn N S Te A A'
  | .MapType A B, .MapType A' B' => predsIn N S Te A A' ++ predsIn N S Te B B'
  | .TupleType ts, .TupleType ts' => (ts.zip ts').flatMap fun (t, t') => predsIn N S Te t t'
  | _, _ => []

/-- The predicates that refine the type `t`, encoded as `t'`, or its parts, also the parameters and results of functions,
on values of the kinds that `kindOf` gives, each with the variables in scope and their kinds, the last first: those of
the lists `Γs`, and the parameters and components before it. Those in types of parts are also given without the
variables in scope. -/
partial def refPreds (kindOf : Ty → Option Kind) (Te : Types) (Γs : List (List (Id × Kind))) (t t' : Ty) :
    List (List (Nat × Ty) × List (Id × Kind) × Kind × Id × Expr × Expr) :=
  let inner := if Γs.any (·.isEmpty) then Γs else [] :: Γs
  -- the types of parameters or components in turn, and that of the result or of the last component
  let rec go (Γs : List (List (Id × Kind))) (U U' : Ty) :
      List (Param × Param) → List (List (Nat × Ty) × List (Id × Kind) × Kind × Id × Expr × Expr)
    | [] => refPreds kindOf Te Γs U U'
    | (.Param x A, .Param _ A') :: rest => refPreds kindOf Te Γs A A' ++ match kindOf A with
      | some k => go (Γs.map ((x, k) :: ·)) U U' rest
      | none => []
  match t, t' with
  | .RefinementType x A p, .RefinementType _ A' p' =>
    refPreds kindOf Te inner A A' ++ (kindOf A).toList.flatMap fun k => Γs.map (Te, ·, k, x, p, p')
  | .BagType A, .ADTType _ [A'] | .SetType A, .SetType A' => refPreds kindOf Te inner A A'
  | .MapType A B, .MapType A' B' => refPreds kindOf Te inner A A' ++ refPreds kindOf Te inner B B'
  | .TupleType ts, .TupleType ts' => (ts.zip ts').flatMap fun (t, t') => refPreds kindOf Te inner t t'
  | .ADTType _ ts, .ADTType _ ts' => (ts.zip ts').flatMap fun (t, t') => refPreds kindOf Te inner t t'
  | .FunctionType ts u, .FunctionType ts' u' =>
    (ts.zip ts').flatMap (fun (t, t') => refPreds kindOf Te inner t t') ++ refPreds kindOf Te Γs u u'
  -- the first parameter of a name is the one that the result is on
  | .PiType ps u, .PiType ps' u' => go Γs .UnitType .UnitType (ps.zip ps') ++
      match ps.mapM fun p => kindOf (paramTy p) with
      | some ks => refPreds kindOf Te (Γs.map ((param_ids ps).zip ks ++ ·)) u u'
      | none => []
  | .SigmaType ps u, .SigmaType ps' u' => go Γs u u' (ps.zip ps')
  | _, _ => []

/-- The predicates `es` without those that are among the ones before them. -/
def dedupPreds (es : List (Types × List (Id × Kind) × Kind × Id × Expr × Expr)) :
    List (Types × List (Id × Kind) × Kind × Id × Expr × Expr) :=
  (es.foldl (fun l e => if l.any fun d => ctxEq d.2.1 e.2.1 && kindEq d.2.2.1 e.2.2.1 && d.2.2.2.1 == e.2.2.2.1 &&
    exprEq d.2.2.2.2.1 e.2.2.2.2.1 && exprEq d.2.2.2.2.2 e.2.2.2.2.2 && typesEq d.1 e.1 then l else e :: l) []).reverse

/-- Whether functions may be parts of the values of the type `t`, other than in the fields of sorts. -/
def mentionsFns (t : Ty) : Bool := (partsTy (erase t)).any fun | .FunctionType _ _ | .PiType _ _ => true | _ => false

/-- Whether the values of the kind of the type `t` of elements of bags are all of the type: it has no
types that don't show in the kinds, such as those of bit vectors of a width. -/
def ownTy (t : Ty) : Bool := (partsTy t).all fun
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ => true
  | _ => false

/-- The functions of the input among `F` whose bodies depend on their type parameters only by what these
resolve to (`Inox.TypeFree.tyFree`), removing the others until none is removed. The functions of the
encoder that they call do. -/
def Read.freeFuns (R : Read) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, F =>
    let free := Inox.TypeFree.tyFree (fun _ => true) (fun f => F.contains f || !R.funs.any (·.name == f)) fun _ => true
    let kept := F.filter fun f => R.funs.all fun g => g.name != f || (free g.body && free g.body')
    if kept.length == F.length then F else R.freeFuns n kept

mutual
/-- What `p` gives of each subexpression, but in the predicates of refinements. -/
def allE {α : Type} (p : Expr → List α) (e : Expr) : List α :=
  p e ++ match e with
  | .Assume a0 a1 => allE p a0 ++ allE p a1
  | .Variable _ => []
  | .Let _ a1 a2 => allE p a1 ++ allE p a2
  | .Application a0 a1 => allE p a0 ++ allL p a1
  | .Lambda _ a1 => allE p a1
  | .Forall _ a1 => allE p a1
  | .UninterpretedCall _ _ a2 => allL p a2
  | .Error => []
  | .FunctionInvocation _ _ a2 => allL p a2
  | .IfExpr a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .CharLiteral _ => []
  | .BVLiteral _ _ _ => []
  | .IntegerLiteral _ => []
  | .FractionLiteral _ _ => []
  | .FPLiteral _ _ _ => []
  | .BooleanLiteral _ => []
  | .StringLiteral _ => []
  | .UnitLiteral => []
  | .RoundNearestTiesToEven => []
  | .RoundNearestTiesToAway => []
  | .RoundTowardPositive => []
  | .RoundTowardNegative => []
  | .RoundTowardZero => []
  | .ADT _ _ a2 => allL p a2
  | .IsConstructor a0 _ => allE p a0
  | .ADTSelector a0 _ => allE p a0
  | .Equals a0 a1 => allE p a0 ++ allE p a1
  | .And a0 => allL p a0
  | .Or a0 => allL p a0
  | .Implies a0 a1 => allE p a0 ++ allE p a1
  | .Not a0 => allE p a0
  | .StringConcat a0 a1 => allE p a0 ++ allE p a1
  | .SubString a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .StringLength a0 => allE p a0
  | .Plus a0 a1 => allE p a0 ++ allE p a1
  | .Minus a0 a1 => allE p a0 ++ allE p a1
  | .UMinus a0 => allE p a0
  | .Times a0 a1 => allE p a0 ++ allE p a1
  | .Division a0 a1 => allE p a0 ++ allE p a1
  | .Remainder a0 a1 => allE p a0 ++ allE p a1
  | .Modulo a0 a1 => allE p a0 ++ allE p a1
  | .LessThan a0 a1 => allE p a0 ++ allE p a1
  | .GreaterThan a0 a1 => allE p a0 ++ allE p a1
  | .LessEquals a0 a1 => allE p a0 ++ allE p a1
  | .GreaterEquals a0 a1 => allE p a0 ++ allE p a1
  | .BVNot a0 => allE p a0
  | .BVAnd a0 a1 => allE p a0 ++ allE p a1
  | .BVOr a0 a1 => allE p a0 ++ allE p a1
  | .BVXor a0 a1 => allE p a0 ++ allE p a1
  | .BVShiftLeft a0 a1 => allE p a0 ++ allE p a1
  | .BVAShiftRight a0 a1 => allE p a0 ++ allE p a1
  | .BVLShiftRight a0 a1 => allE p a0 ++ allE p a1
  | .BVNarrowingCast a0 _ => allE p a0
  | .BVWideningCast a0 _ => allE p a0
  | .BVUnsignedToSigned a0 => allE p a0
  | .BVSignedToUnsigned a0 => allE p a0
  | .BVToInt a0 => allE p a0
  | .IntToBV _ _ a2 => allE p a2
  | .FPEquals a0 a1 => allE p a0 ++ allE p a1
  | .FPAdd a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .FPSub a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .FPUMinus a0 => allE p a0
  | .FPFMA a0 a1 a2 a3 => allE p a0 ++ allE p a1 ++ allE p a2 ++ allE p a3
  | .FPMul a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .FPDiv a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .FPAbs a0 => allE p a0
  | .FPMax a0 a1 => allE p a0 ++ allE p a1
  | .FPMin a0 a1 => allE p a0 ++ allE p a1
  | .FPRound a0 a1 => allE p a0 ++ allE p a1
  | .Sqrt a0 a1 => allE p a0 ++ allE p a1
  | .FPCast _ _ a2 a3 => allE p a2 ++ allE p a3
  | .FPFromBinary _ _ a2 => allE p a2
  | .FPToBV _ _ a2 a3 => allE p a2 ++ allE p a3
  | .FPToReal a0 => allE p a0
  | .FPLessThan a0 a1 => allE p a0 ++ allE p a1
  | .FPGreaterThan a0 a1 => allE p a0 ++ allE p a1
  | .FPLessEquals a0 a1 => allE p a0 ++ allE p a1
  | .FPGreaterEquals a0 a1 => allE p a0 ++ allE p a1
  | .FPIsZero a0 => allE p a0
  | .FPIsInfinite a0 => allE p a0
  | .FPIsNaN a0 => allE p a0
  | .FPIsNegative a0 => allE p a0
  | .FPIsPositive a0 => allE p a0
  | .FPIsNormal a0 => allE p a0
  | .FPIsSubnormal a0 => allE p a0
  | .Tuple a0 => allL p a0
  | .TupleSelect a0 _ => allE p a0
  | .FiniteSet a0 _ => allL p a0
  | .SetAdd a0 a1 => allE p a0 ++ allE p a1
  | .ElementOfSet a0 a1 => allE p a0 ++ allE p a1
  | .SubsetOf a0 a1 => allE p a0 ++ allE p a1
  | .SetIntersection a0 a1 => allE p a0 ++ allE p a1
  | .SetUnion a0 a1 => allE p a0 ++ allE p a1
  | .SetDifference a0 a1 => allE p a0 ++ allE p a1
  | .FiniteBag a0 _ => allPairs p a0
  | .BagAdd a0 a1 => allE p a0 ++ allE p a1
  | .MultiplicityInBag a0 a1 => allE p a0 ++ allE p a1
  | .BagIntersection a0 a1 => allE p a0 ++ allE p a1
  | .BagUnion a0 a1 => allE p a0 ++ allE p a1
  | .BagDifference a0 a1 => allE p a0 ++ allE p a1
  | .FiniteMap a0 a1 _ _ => allPairs p a0 ++ allE p a1
  | .MapApply a0 a1 => allE p a0 ++ allE p a1
  | .MapUpdated a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .MapMerge a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .PropAnd a0 => allL p a0
  | .PropOr a0 => allL p a0
  | .PropImplies a0 a1 => allE p a0 ++ allE p a1
  | .PropNot a0 => allE p a0
  | .PropEquals a0 a1 => allE p a0 ++ allE p a1
  | .PropIf a0 a1 a2 => allE p a0 ++ allE p a1 ++ allE p a2
  | .PropAssume a0 a1 => allE p a0 ++ allE p a1
  | .ExtEquals a0 a1 => allE p a0 ++ allE p a1
  | .ExtElementOfSet a0 a1 => allE p a0 ++ allE p a1
  | .ExtSubsetOf a0 a1 => allE p a0 ++ allE p a1
def allL {α : Type} (p : Expr → List α) : List Expr → List α
  | [] => []
  | e :: es => allE p e ++ allL p es
def allPairs {α : Type} (p : Expr → List α) : List ExprPair → List α
  | [] => []
  | .ExprPair a b :: es => allE p a ++ allE p b ++ allPairs p es
end

/-- The type arguments of the calls of `f` in an expression, erased. -/
def callTysIn (f : Id) : Expr → List (List Ty) :=
  allE fun
    | .FunctionInvocation g tps _ => if g == f then [erase_all tps] else []
    | _ => []

/-- The type arguments of the merges of maps of the encoded constraints and of the bodies of the functions
after the encoders: the calls of the encoder's function of merges there. -/
def Read.mergeAt (R : Read) : List (List Ty) :=
  match R.merge with
  | some (f, _) =>
    let all := (R.constraints.filterMap (·.toOption)).flatMap (callTysIn f ·.2) ++
      R.funs.flatMap (callTysIn f ·.body')
    all.foldl (fun l tps => if l.any (tysEq tps) then l else l ++ [tps]) []
  | none => []

/-- Whether an expression assumes a proposition. An assumption of a boolean (`Assume`) is evaluated, so whether it
holds is determined. -/
def assumesIn (e : Expr) : Bool :=
  !(allE (fun | .PropAssume _ _ => [()] | _ => []) e).isEmpty

/-- Whether the type `t` holds functions: in types of functions or in sorts of `withFns`. -/
def holdsFnsIn (withFns : List Id) (t : Ty) : Bool := mentionsFns t || (partsTy (erase t)).any fun
  | .ADTType s _ => withFns.contains s
  | _ => false

/-- The sorts at type arguments that hold functions among the parts of the types `ts` without refinements,
once each. -/
def fnSortsIn (withFns : List Id) (ts : List Ty) : List (Id × List Ty) :=
  (ts.flatMap fun t => partsTy (erase t)).foldl (fun l t => match t with
    | .ADTType s args =>
      if (withFns.contains s || args.any (holdsFnsIn withFns)) && !l.any (fun q => q.1 == s && tysEq q.2 args)
      then l ++ [(s, args)] else l
    | _ => l) []

/-- The types of the fields of the constructors of the sort `s` at the type arguments `args`, in the
input, as `sorts` defines them. -/
def fieldTysAt (sorts : List (Id × List Id × List (Id × List Param × List Param))) (s : Id)
    (args : List Ty) : List Ty :=
  match sorts.lookup s with
  | some (tps, ctors) => ctors.flatMap fun (_, ps, _) => ps.map fun | .Param _ T => Inox.Local.tsubst (Inox.Local.argS tps args) T
  | none => []

/-- The sorts `l` of `withFns` at type arguments, with those in their fields, to the depth `n`. -/
def sortsClosure (sorts : List (Id × List Id × List (Id × List Param × List Param)))
    (withFns : List Id) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, l => l
  | n + 1, l =>
    let new := (fnSortsIn withFns (l.flatMap fun (s, args) => fieldTysAt sorts s args)).filter
      fun p => !l.any fun q => q.1 == p.1 && tysEq q.2 p.2
    if new.isEmpty then l else sortsClosure sorts withFns n (l ++ new)

/-- Whether values of the type `T` may be refined: it has refined types, or datatypes with invariants or with
fields of such types, looking `n` datatypes deep: as many as the input has reach every datatype of the fields. -/
def refinedIn (R : Read) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => (partsTy T).any fun
    | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => true
    | .ADTType s _ => (R.invs.lookup s).isSome ||
      R.sorts.any fun (s', _, cs) => s' == s && cs.any fun (_, ps) => ps.any fun | .Param _ T => refinedIn R n T
    | _ => false

/-- The type and the types of the elements of the encoder's bags that it is of, along the chain of these bags: the
encoder drops the keys of multiplicity 0 of the inner bags too. -/
def wbagChain (N : Names) : Ty → List Ty
  | .ADTType s [Y] => if s == N.wbag then .ADTType s [Y] :: wbagChain N Y else [.ADTType s [Y]]
  | T => [T]

/-- The encoded types of the refined elements of the bags that the functions of the variables and of the
quantifiers, and the uninterpreted functions, give: the encoder drops the keys of multiplicity 0 of these bags, which the models of the solver
may give elements that aren't values of the refined types. -/
def dropTysOf (R : Read) : List Ty :=
  let tys := R.vars.map (·.2) ++ R.varTys.map (·.2.1) ++ R.unintTys.map (base ·.1) ++ R.quants.map (·.1) ++ R.funs.flatMap (·.quants.map (·.1))
  addTys [] (((tys.flatMap fun T => (partsTy T).flatMap fun
    | .FunctionType _ (.BagType B) => refinedBag B
    | .FunctionType _ (.TupleType us) => us.flatMap fun
      | .BagType B => refinedBag B
      | _ => []
    | _ => []).flatMap (wbagChain R.names)).filter closedTy)
where
  /-- The type of functions without the refinements of the results at the top. -/
  base : Ty → Ty
    | .FunctionType ts (.RefinementType _ u _) => base (.FunctionType ts u)
    | t => t
  /-- The encoded type of the elements of a bag of refined elements. -/
  refinedBag (B : Ty) : List Ty :=
    if refinedIn R (R.sorts.length + 1) B then [erase (encTy R.names B)] else []

/-- A name that isn't among `taken`. -/
def freshId (taken : List Id) (base : Id) : Id :=
  ((List.range (taken.length + 1)).map fun i => s!"{base}{i}").find? (!taken.contains ·) |>.getD base

/-- The coverage of an input, where the type parameters of the sorts of quantifiers are of the kind of
the type `top`. Where `cmp`, the input may compare functions, whose bodies then have values where
their encodings do. Quantifiers don't range over the sorts `skip` where their fields hold bags. It also
gives the other such sorts whose invariants, or the predicates of whose fields, the check doesn't accept. -/
def coversSkip (R : Read) (cmp : Bool) (top : Ty) (skip : List Id) : Coverage × List Id :=
  let N := R.names
  -- the datatypes that have functions in their values, which aren't elements of bags
  let withFns := fnDatas (R.datas.length + 1) []
  let ok (T : Ty) : Bool := (partsTy T).all fun
    | .FunctionType _ _ | .PropType => false
    | .ADTType s _ => !withFns.contains s
    | _ => true
  let (insts, elems, calls) := instsOf R ok
  let holdsFns := holdsFnsIn withFns
  -- the type parameters that some functions have bags of, or compare, while others only pass their values
  -- around, where the input may hold closures: the latter have elements of their own, at the end, which
  -- may be those of any type
  let mayHold := !R.unints.isEmpty || R.vars.any (holdsFns ·.2) || R.quants.any (holdsFns ·.1) ||
    R.funs.any (·.quants.any (holdsFns ·.1))
  let compares (f : ReadFun) (a : Id) : Bool := f.elems.any (mentions [a])
  let generics := (insts.filter fun i => i.atElems && !i.fn.tparams.isEmpty &&
    tysEq i.tps (i.fn.tparams.map .TypeParameter)).map (·.fn)
  let clash : List Id := if !mayHold then [] else
    (generics.flatMap fun f => f.tparams.filter fun a => !compares f a && generics.any fun g =>
      g.tparams.contains a && compares g a).eraseDups.filter fun a => elems.any (tyEq (.TypeParameter a))
  let firsts := elems.length
  let elems := elems ++ clash.map .TypeParameter
  let Te : Types := elems.zipIdx.map fun (T, i) => (i, T)
  let closed : Scope := ⟨Te, []⟩
  -- the kinds of the type arguments of the datatypes, at `top` and in general
  let E : Kinds := { inner := R.inner, elems := elems.zipIdx.map fun
    | (.TypeParameter a, _) => .other a
    | (_, i) => .elem i }
  let E := { E with tops := R.inner.filterMap fun ((s, tps, bs) : Id × List Id × List Ty) =>
    let σ := tps.map (·, top)
    ((tps.map (fun _ => top) ++ bs.map (substTy σ)).mapM (E.of closed)).map (s, ·) }
  let own (T : Ty) (i : Nat) : Kind := match T with
    | .TypeParameter a => .other a
    | _ => (E.of closed T).getD (.elem i)
  let E := { E with elems := elems.zipIdx.map fun (T, i) => own T i }
  let paramKind := (E.of closed top).getD (.other "")
  let ctors := R.datas.flatMap fun d => d.ctors.filterMap fun (c, fs) =>
    (fs.mapM fun ((f, T) : Id × Ty) =>
      (E.of closed (substTy (d.tparams.map (·, top)) T)).map (f, ·)).map (c, d.name, ·)
  let pctors := R.datas.flatMap fun d => match R.inner.lookup d.name with
    | some (tps, bs) =>
      let vars := (tps.map Ty.TypeParameter ++ bs).zipIdx.map fun (T, i) => (T, Kind.param i)
      d.ctors.filterMap fun (c, fs) =>
        (fs.mapM fun ((f, T) : Id × Ty) => (E.of ⟨Te, vars⟩ T).map (f, ·)).map (c, d.name, ·)
    | none => []
  let S : CSig :=
    { ctors := ctors, pctors := pctors, funs := [], unint := [], flat := [], sorts := []
      arities := R.inner.map fun (s, tps, _) => (s, tps.length)
      elems := E.elems.map (·, true, false), paramKind := paramKind
      merge := R.merge, mergeAt := R.mergeAt, invs := R.invs
      -- the equalities of the sorts of the constructors, which leaves out those of the encoder
      eqs := R.eqs.filter fun (s, _) => ctors.any (·.2.1 == s) }
  -- the elements without bags, and those that quantifiers may range over
  let nb := (nbSorts S).contains
  let flatElem (T : Ty) (k : Kind) : Bool := match T with
    | .TypeParameter _ => true
    | _ => nbKind (fun i => match elems[i]? with | some (.TypeParameter _) => true | _ => false) nb k
  -- the functions among `fs` that predicates may call: those without type parameters whose bodies are
  -- the same on both sides and call only such functions, removing the others until none is removed
  let rec keepCalls : Nat → List (Id × List Id × Expr) → List (Id × List Id × Expr)
    | 0, cs => cs
    | n + 1, cs =>
      let kept := cs.filter fun (_, ps, body) =>
        Inox.CallPred.callCheck (fun f => cs.lookup f) ps body body
      if kept.length == cs.length then cs else keepCalls n kept
  let callsOf (fs : List ReadFun) := keepCalls (fs.length + 1) (fs.filterMap fun f =>
    if f.tparams.isEmpty && Inox.CallPred.callCheck (fun _ => some ([], f.body)) f.params f.body f.body'
    then some (f.name, f.params, f.body) else none)
  -- the sorts without an invariant, or with one that predicates may call, and without an equality
  -- of their own (`Inox.Typing.SortsIn`)
  let withInvs (calls : List (Id × List Id × Expr)) (ss : List (Id × List Id × List (Id × List Param))) :=
    ss.filter fun (s, _, _) => !R.eqs.any (·.1 == s) && match R.invs.lookup s with
      | some g => calls.any (·.1 == g)
      | none => true
  -- the sorts that are checked, removing the others until none is removed
  let rec okSorts (S : CSig) : Nat → List (Id × List Id × List (Id × List Param)) →
      List (Id × List Id × List (Id × List Param))
    | 0, ss => ss
    | n + 1, ss =>
      let kept := ss.filter (sortOk { S with sorts := ss })
      if kept.length == ss.length then ss else okSorts S n kept
  let S := { S with sorts := okSorts S (R.sorts.length + 1) (withInvs (callsOf (insts.map (·.fn))) R.sorts) }
  -- the sorts whose fields may hold bags that quantifiers may range over, those of the elements and
  -- of their fields, removing the others until none is removed
  let sorts := R.sortsEnc.filter fun (s, tps, _) =>
    !skip.contains s && (tps.isEmpty || match R.invs.lookup s with
      | some g => (R.freeFuns (R.funs.length + 1) (R.funs.map (·.name))).contains g
      | none => true)
  let T0 (i : Nat) : Ty := elems[i]?.getD .IntegerType
  let rec ranges : Nat → List Ty → List Ty → List Ty
    | 0, _, done => done
    | _, [], done => done
    | n + 1, T :: rest, done => match T with
      | .ADTType s args =>
        if done.any (tyEq T) then ranges n rest done else
          let fields := match sorts.lookup s with
            | some (tps, ctors) => ctors.flatMap fun (_, ps, _) =>
              ps.flatMap fun p => partsTy (fieldAt tps args (erase (paramTy p)))
            | none => []
          ranges n (rest ++ fields) (done ++ [T])
      | _ => ranges n rest done
  -- the predicates of the types of the fields of a sort at type arguments
  let refsAt : Id × List Ty × Kind → Option SortRefs := fun (s, args, k) => match sorts.lookup s with
    | some (tps, ctors) =>
      let rs := ctors.flatMap fun (c, ps, ps') =>
        ((ps.zip ps').zip ((ctorKinds S c s args k).getD [])).flatMap fun ((p, p'), k) =>
          fieldRefs k (paramTy p) (paramTy p')
      if rs.isEmpty then none else
      let own := addTys (addTys (tps.map .TypeParameter) ((R.fieldUses.lookup s).map (·.2.1)).toList.flatten)
        (elemsOf R.inner (ctors.flatMap fun (_, ps, _) => ps.map fun p => erase (paramTy p)))
      let L := (addTys own (elems.filter (!mentions tps ·))).filterMap fun V =>
        (elems.findIdx? (tyEq (fieldAt tps args V))).map (·, V)
      some (s, args, tps, L, rs)
    | _ => none
  let rec okRanges : Nat → List (Id × List Ty × Kind) → List (Id × List Ty × Kind)
    | 0, F => F
    | n + 1, F =>
      let kept := F.filter (sortCheck N S (F.filterMap refsAt) T0 F sorts)
      if kept.length == F.length then F else okRanges n kept
  let F := (ranges 400 (elems.flatMap partsTy) []).filterMap fun
    | .ADTType s args => (E.of closed (.ADTType s args)).map (s, args, ·)
    | _ => none
  let F := okRanges (F.length + 1) F
  let refs := F.filterMap refsAt
  let S := { S with elems := (elems.zip E.elems).map fun (T, k) => (k, flatElem T k, match T with
    | .TypeParameter _ => true
    | _ => (pureCheck S [] T && noBag N T) || elemOfCheck N S T0 F 1000 T k) }
  let index (T : Ty) : Option Nat := elems.findIdx? (tyEq T)
  -- the element of its own of the type parameter `a`, in the functions that only pass its values around
  let ownElem (a : Id) : Option Nat := (clash.findIdx? (· == a)).map (firsts + ·)
  -- the functions at their type arguments, with the types of elements in their bodies
  let entries : List Entry := (insts.flatMap fun i =>
      if i.atElems && tysEq i.tps (i.fn.tparams.map .TypeParameter) &&
        i.fn.tparams.any (fun a => clash.contains a && !compares i.fn a) then [(i, true), (i, false)]
      else [(i, false)]).filterMap fun (i, apart) => do
    let f := i.fn
    let index (T : Ty) : Option Nat := match T with
      | .TypeParameter a => if apart && !compares f a then (ownElem a).or (index T) else index T
      | _ => index T
    let σ := f.tparams.zip i.tps
    let is ← if i.atElems then i.tps.mapM index else some []
    -- the types of elements in its body, which may read some from the fields of a value; a type
    -- parameter at itself, that no call, quantifier or lambda of the body mentions and that it has no
    -- bags of, is of the kind `.other` without one
    let used (a : Id) : Bool := f.calls.any (fun c => c.2.any (mentions [a])) ||
      f.quants.any (fun q => mentions [a] q.1) || f.lams.any (·.any (mentions [a]))
    let types := addTys (addTys (if i.atElems then (σ.filter fun (a, T) => apart || used a || !tyEq T (.TypeParameter a)).map
      (.TypeParameter ·.1) else []) f.elems) (elems.filter (!mentions f.tparams ·))
    let scope : Scope := ⟨types.filterMap fun T => (index (substTy σ T)).map (·, T),
      if i.atElems then [] else
        (f.tparams.zip i.tps).filterMap fun (a, T) => (E.of closed T).map (.TypeParameter a, ·)⟩
    -- a function whose body is a proposition has one as its result
    let kind ← if Inox.FMono.propForm f.body then some .prop else E.of scope f.ret
    pure { i with is := is, scope := scope, kinds := ← f.sorts.mapM (E.of scope)
                  kind := kind }
  let unints := (R.unints.flatMap fun (f, tps, ts, t) =>
    (if tps.isEmpty then [[]] else (calls.filter (·.1 == f)).map (·.2)).filterMap fun args => do
      if args.length != tps.length then none
      let σ := tps.zip args
      pure (f, ← args.mapM index, ← ts.mapM (fun T => E.of closed (substTy σ T)),
        ← E.of closed (substTy σ t)))
  -- the arguments of the functions that are compared, of the types of `ArgTy` wherever the input
  -- has such functions; none where functions aren't compared by their values
  let args : List (List Kind × Bool) := if !cmp || !R.extEq then [] else
    let at_ (C : Scope) (l : List (List Ty)) := l.filterMap fun ts => (ts.mapM (E.of C)).map fun ks =>
      (ks, argTyCheck N S C.types (.TupleType ts) (.tuple ks))
    at_ closed (R.lams ++ argsIn (R.vars.map (·.2) ++ R.quants.map (·.1) ++
        R.datas.flatMap fun d => d.ctors.flatMap fun (_, fs) => fs.map (·.2))) ++
      entries.flatMap fun e => at_ e.scope (e.fn.lams ++
        argsIn (e.fn.ret :: e.fn.sorts ++ e.fn.quants.map (·.1)))
  let cmpArgs := (args.map (·.1)).filter fun ks => args.all fun a => a.2 || !kindsEq a.1 ks
  -- where functions may be partial, quantifiers skip the instances that get stuck, so their bodies have to
  -- get stuck where their encodings do, which takes the converse
  let skips := !R.totalFuns
  -- whether the encodings of bodies keep the converse, and may assume propositions and keep it
  let conv := cmp || (skips && !(R.quants.isEmpty && R.funs.all (·.quants.isEmpty)))
  let asms := conv && (R.constraints.any (fun | .ok p => assumesIn p.1 | .error _ => false) ||
    R.funs.any (assumesIn ·.body))
  let S := { S with unint := unints, totalFns := cmp, cmpArgs := cmpArgs, asms := asms, skips := skips }
  -- the functions that drop the keys of multiplicity 0 from the bags of refined elements that functions give,
  -- with names apart from those of the uninterpreted functions and of merges
  let dropTys := dropTysOf R
  let taken := unints.map (·.1) ++ (match R.merge with | some (f, g) => [f, g] | none => []) ++ R.funs.map (·.name)
  let S := if dropTys.isEmpty then S else
    { S with drop := some (freshId taken "$walk", freshId taken "$drop"), dropTys := dropTys }
  -- the functions that have values in the input where their encodings do, which the predicates of
  -- refined types on values that hold bags may call, removing the others until none is removed, and
  -- these predicates
  let lowOf (es : List Entry) : List (Id × List Nat) × List (Id × List Ty) :=
    ((es.filter (·.atElems)).map fun e => (e.fn.name, e.is),
      (es.filter (!·.atElems)).map fun e => (e.fn.name, e.tps))
  let quants := R.quants.map ((closed, ·)) ++ entries.flatMap fun e => e.fn.quants.map ((e.scope, ·))
  -- the types with refinements that quantifiers range over
  let refQuants := (quants.filter fun (_, t, _) => !tyEq (erase t) t).map (·.2)
  let preds := dedupPreds <|
    (quants.flatMap fun (C, t, t') => (predsIn N S C.types t t').map fun (L, e) => (L, [], e)) ++
      (R.varTys.map (·.2) ++ R.refTys ++ R.unintTys ++ refQuants).flatMap fun (t, t') => refPreds (E.of closed) closed.types [[]] t t'
  let rec keepLow (sigOf : CSig → List (Id × List Nat) → List (Id × List Ty) → CSig) :
      Nat → List Entry → List Entry
    | 0, es => es
    | n + 1, es =>
      let own : CSig := { S with
        funs := (es.filter (·.atElems)).map fun e => (e.fn.name, e.is, e.kinds, e.kind)
        funsAt := (es.filter (!·.atElems)).map fun e => (e.fn.name, e.tps, e.kinds, e.kind) }
      let low := sigOf own (lowOf es).1 (lowOf es).2
      let kept := es.filter fun e => encodesCheck N low e.scope.types (kindOf E low e.scope) true
        (e.fn.params.zip e.kinds) e.fn.body e.fn.body' e.kind false
      if kept.length == es.length then es else keepLow sigOf n kept
  let lows := if preds.isEmpty then [] else keepLow .low (entries.length + 1) entries
  -- the same for the invariants of the sorts that quantifiers range over, and the predicates of their fields
  let bares := if F.all (fun r => (R.invs.lookup r.1).isNone) && refs.isEmpty then [] else
    keepLow .bare (entries.length + 1) entries
  -- the types with functions that quantifiers range over and those of the variables
  let own := (elems.zipIdx.filter fun e => ownTy e.1).map (·.2)
  -- the sorts at type arguments whose fields hold functions, in these types and in the fields of these
  -- sorts, and the types of functions in their fields
  let fnSorts := (sortsClosure R.sortsEnc withFns (R.datas.length + 1)
      (fnSortsIn withFns (R.vars.map (·.2) ++ quants.map (·.2.1)))).filterMap fun (s, args) =>
    (E.of closed (.ADTType s args)).map (s, args, ·)
  let fieldKinds := fnSorts.flatMap fun (s, args, k) => match R.sortsEnc.lookup s with
    | some (tps, ctors) => ctors.flatMap fun (c, ps, _) => match ctorKinds S c s args k with
      | some ks => (ps.zip ks).flatMap fun
        | (.Param _ T, kf) => fnKindsIn (elemTy Te) closed.types (erase (Inox.Local.tsubst (Inox.Local.argS tps args) T)) kf
      | none => []
    | none => []
  -- the variables of the input with their kinds, which the types of the others may mention
  let varKinds := R.vars.filterMap fun (x, T) => (E.of closed T).map (x, ·)
  -- the variables that the type `t` of the variable `x` mentions
  let deps (x : Id) (t : Ty) := varKinds.filter fun p => p.1 != x && occurs_free_type p.1 t
  let fnTypes (l : List (Scope × Ty × Ty)) := l.filterMap
    fun (C, t, t') => (E.of C t).map fun k => (C.types, k, t, t')
  -- quantifiers range over the types of the variables that mention no other variables
  let varTys := (R.varTys.filter fun v => (deps v.1 v.2.1).isEmpty).map ((closed, ·.2))
  -- the types that hold functions, and those with refinements that quantifiers range over and that
  -- `paramKindCheck` doesn't take
  let SP := { S with preds := preds }
  let fns := (fnTypes ((varTys.filter fun q => holdsFns q.2.1) ++ quants.filter fun (c, t, t') =>
      holdsFns t || !tyEq (erase t) t && (paramKindCheck N SP c.types t t').isNone)).filter fun f =>
    let G := fnKindsIn (elemTy Te) f.1 (erase f.2.2.1) f.2.1 ++ fieldKinds
    fnsCheck N S G && quantFnsCheck N { S with fns := [f] } Te own G (fnSorts.map (true, ·))
  let S := { S with preds := preds, fns := fns }
  let fnKinds := S.fns.flatMap (fun f => fnKindsIn (elemTy Te) f.1 (erase f.2.2.1) f.2.1) ++ fieldKinds
  -- where the input may hold closures, which may call functions with type parameters at any type, the
  -- elements of the type parameters of the functions whose bodies have elements that mention them, but
  -- no bags of them, are only passed around: no bag holds them, nothing compares them and no quantifier
  -- ranges over them
  let passTPs := (entries.filter fun e => e.atElems && e.scope.types.any fun p => mentions e.fn.tparams p.2).flatMap
    fun e => e.fn.tparams.filter fun a => !e.fn.elems.any (mentions [a])
  let nonFo := if fnKinds.isEmpty && unints.isEmpty then [] else
    (elems.zipIdx.filter fun
      | (.TypeParameter a, i) => passTPs.contains a && (!clash.contains a || firsts ≤ i)
      | _ => false).map (·.2)
  let S := { S with nonFo := nonFo, elems := S.elems.zipIdx.map fun ((e : Kind × Bool × Bool), i) =>
    if nonFo.contains i then (e.1, e.2.1, false) else e }
  -- the functions with type parameters at type arguments that aren't elements, such as types of functions,
  -- where the coverage has them at their type parameters (`Read.withGenerics`): their bodies are checked at these,
  -- and their entries are those of any instance (`Inox.BagInput.atOk`)
  let genericOf (e g : Entry) : Bool := g.atElems && g.fn.name == e.fn.name &&
    tysEq g.tps (e.fn.tparams.map .TypeParameter)
  let isInst (e : Entry) : Bool := !e.atElems && !e.fn.tparams.isEmpty && entries.any (genericOf e)
  let instances := entries.filter isInst
  let entries := entries.filter (!isInst ·)
  -- the signature of the functions `es`
  let sigOf (es : List Entry) (flat : List (Id × List Nat)) (total : List (Id × List Ty)) : CSig :=
    let isTotal (e : Entry) := total.any fun t => t.1 == e.fn.name && tysEq t.2 e.tps
    { S with total := if !conv then [] else unints.map (fun u => (u.1, u.2.1)) ++
               (es.filter fun e => e.atElems && isTotal e).map fun e => (e.fn.name, e.is)
             totalAt := (total.filter fun t => es.any fun e => !e.atElems && e.fn.name == t.1 && tysEq t.2 e.tps) ++
               (instances.filter fun e => es.any fun g => genericOf e g && isTotal g).map fun e => (e.fn.name, e.tps)
             funs := (es.filter (·.atElems)).map fun e => (e.fn.name, e.is, e.kinds, e.kind)
             funsAt := (es.filter (!·.atElems) ++ instances.filter fun e => es.any (genericOf e)).map
               fun e => (e.fn.name, e.tps, e.kinds, e.kind)
             -- the uninterpreted functions aren't flat: their interpretations may have bags
             flat := flat }
  -- those whose encoded bodies are what the encoder makes of them, given the others, and
  -- among them those whose bodies have no operations of bags (`flat`), and, where the input
  -- compares functions, those whose bodies have values where their encodings do (`total`)
  let rec keep : Nat → List Entry → List (Id × List Nat) → List (Id × List Ty) →
      List Entry × List (Id × List Nat) × List (Id × List Ty)
    | 0, es, flat, total => (es, flat, total)
    | n + 1, es, flat, total =>
      let S := sigOf es flat total
      let check (cl u : Bool) (e : Entry) : Bool :=
        encodesCheck N S e.scope.types (kindOf E S e.scope) cl (e.fn.params.zip e.kinds)
          e.fn.body e.fn.body' e.kind u
      let flat' := (es.filter fun e => e.atElems && check false true e).map fun e => (e.fn.name, e.is)
      let isFlat (e : Entry) := e.atElems && flat'.contains (e.fn.name, e.is)
      let total' := if !conv then [] else
        (es.filter fun e => check true (isFlat e) e).map fun e => (e.fn.name, e.tps)
      let kept := es.filter fun e => isFlat e || check false false e
      if kept.length == es.length && flat'.length == flat.length && total'.length == total.length
      then (es, flat, total) else keep n kept flat' total'
  let (es, flat, total) := keep (3 * entries.length + 2) entries
    ((entries.filter (·.atElems)).map fun e => (e.fn.name, e.is))
    (if conv then entries.map fun e => (e.fn.name, e.tps) else [])
  let S := sigOf es flat total
  let calls := callsOf (es.map (·.fn))
  let S := { S with calls := calls }
  let S := { S with sorts := okSorts S (S.sorts.length + 1) (withInvs calls S.sorts) }
  let kept (l : List Entry) := lowOf (l.filter fun e => es.any fun e' =>
    e'.fn.name == e.fn.name && e'.is == e.is && tysEq e'.tps e.tps)
  let (low, lowAt) := kept lows
  let (bare, bareAt) := kept bares
  let checked := S.preds.filter (predOk N (S.low low lowAt) E)
  let S := { S with preds := if S.elems.all (foCheck S ·.1) then checked else [] }
  let bad := F.filter fun r => !invOk N (S.bare bare bareAt) Te E r ||
    !(refsAt r).all (refOk N (S.bare bare bareAt) Te E)
  (gate
    { names := N, sig := S, kinds := E, ranges := F, refs := refs, low := low, lowAt := lowAt
      bare := bare, bareAt := bareAt, own := own, fnKinds := fnKinds, fnSorts := fnSorts
      varTypes := (R.varTys.filter fun v => holdsFns v.2.1 || !tyEq (erase v.2.1) v.2.1).flatMap fun (x, t, t') =>
        -- a type of functions whose result mentions other variables may also be read as that of dependent
        -- functions, with parameters named after their positions, as `Inox.Joined.readPiSort` reads them
        let dep (t : Ty) : Ty := match t with
          | .FunctionType Ts U => .PiType (Ts.zipIdx.map fun (T, i) => .Param s!"$arg{i}" T) U
          | _ => t
        let forms := match t with
          | .FunctionType _ _ => if (deps x t).isEmpty then [(t, t')] else [(t, t'), (dep t, dep t')]
          | _ => [(t, t')]
        match E.of closed t with
        | some k => forms.map fun (t, t') => (closed.types, deps x t, k, t, t')
        | none => []
      defs := es.map fun e => (e.fn.name, e.fn.tparams, e.fn.params, e.fn.body, e.fn.body')
      scopes := (es.filter (·.atElems)).map fun e => (e.fn.name, e.is, e.scope)
      scopesAt := (es.filter (!·.atElems)).map fun e => (e.fn.name, e.tps, e.scope)
      elems := Te, vars := varKinds
      covered := R.constraints.filterMap (·.toOption), constraints := R.constraints.length
      first := (R.constraints.findSome? fun | .error why => some why | .ok _ => none).or
        (some "it is read, and its encoded term is not what the theorem expects") }, bad.map (·.1))
where
  fnDatas : Nat → List Id → List Id
    | 0, l => l
    | n + 1, l =>
      let l' := (R.datas.filter fun d => d.ctors.any fun (_, fs) => fs.any fun (_, T) =>
        (partsTy T).any fun
          | .FunctionType _ _ | .PropType => true
          | .ADTType s _ => l.contains s
          | _ => false).map (·.name)
      if l'.length == l.length then l else fnDatas n l'

/-- The coverage of an input (`coversSkip`), where the sorts whose invariants, or the predicates of
whose fields, the check doesn't accept are skipped, until there are none. -/
def coversAt (R : Read) (cmp : Bool) (top : Ty) : Coverage :=
  go (R.invs.length + 1) []
where
  go : Nat → List Id → Coverage
    | 0, skip => (coversSkip R cmp top skip).1
    | n + 1, skip =>
      let (C, bad) := coversSkip R cmp top skip
      if bad.isEmpty then C else go n (skip ++ bad)

attribute [local irreducible] dropTysOf in
theorem coversSkip_ok (R : Read) (cmp : Bool) (top : Ty) (skip : List Id) :
    (coversSkip R cmp top skip).1.Ok := by
  unfold coversSkip
  exact gate_ok _

theorem coversAt_ok (R : Read) (cmp : Bool) (top : Ty) : (coversAt R cmp top).Ok := by
  unfold coversAt
  generalize R.invs.length + 1 = n
  generalize ([] : List Id) = skip
  induction n generalizing skip with
  | zero => exact coversSkip_ok _ _ _ _
  | succ n ih =>
    simp only [coversAt.go]
    split
    · exact coversSkip_ok _ _ _ _
    · exact ih _

/-- The coverage that covers the most constraints among `C` and those at the types `tops`. -/
def bestAt (R : Read) (C : Coverage) (tops : List (Bool × Ty)) : Coverage :=
  tops.foldl (fun C T =>
    if C.covered.length == C.constraints then C else
    let C' := coversAt R T.1 T.2
    if C.covered.length < C'.covered.length then C' else C) C

theorem bestAt_ok (R : Read) : ∀ (tops : List (Bool × Ty)) {C : Coverage}, C.Ok → (bestAt R C tops).Ok
  | [], _, h => h
  | a :: tops, C, h => by
    unfold bestAt
    simp only [List.foldl_cons]
    apply bestAt_ok R tops
    split
    · exact h
    · split
      · exact coversAt_ok _ _ _
      · exact h

/-- The types whose kind the type parameters of the sorts of quantifiers may have: the type arguments
of these sorts, integers, the elements, or no type. -/
def topsOf (R : Read) : List Ty :=
  let args := R.vars.foldl (fun l (_, T) => addTys l ((partsTy T).flatMap fun
    | .ADTType _ ts => ts
    | _ => [])) []
  addTys (addTys args [.IntegerType]) R.elems ++ [.TypeParameter ""]

/-- The input with a call of each function that it reaches with type parameters, at these: its coverage then
has the entry of the function at every type (`polyOf`). It reaches the invariants of its sorts, at the
types of the values that it constructs. -/
def Read.withGenerics (R : Read) : Read :=
  { R with calls := R.calls ++ (go (R.funs.length + 1) (names (R.calls ++
      (R.funs.filter (·.tparams.isEmpty)).flatMap (·.calls)) ++ R.invs.map (·.2))).filterMap fun f =>
    (R.funs.find? (·.name == f)).bind fun f =>
      if f.tparams.isEmpty then none else some (f.name, f.tparams.map .TypeParameter) }
where
  names (cs : List (Id × List Ty)) : List Id := (cs.map (·.1)).eraseDups
  go : Nat → List Id → List Id
    | 0, l => l
    | n + 1, l =>
      let l' := (l ++ names ((R.funs.filter fun f => l.contains f.name).flatMap (·.calls))).eraseDups
      if l'.length == l.length then l else go n l'

/-- The coverages of the input where the bodies of functions have values where their encodings do, as they need where
a solution may give any functions to the input, at each of the types that the type parameters of the sorts of
quantifiers may be of the kind of: the first that `f` accepts, given that they cover every constraint. -/
def coversFirst {α : Type} (R : Read) (f : Coverage → Option α) : Option α :=
  (topsOf R).findSome? fun top =>
    let C := coversAt R true top
    if C.covered.length == C.constraints then f C else none

theorem coversFirst_some {α : Type} {R : Read} {f : Coverage → Option α} {a : α} (h : coversFirst R f = some a) :
    ∃ C : Coverage, C.Ok ∧ f C = some a := by
  obtain ⟨top, -, h⟩ := List.exists_of_findSome?_eq_some h
  simp only at h
  split at h
  · exact ⟨_, coversAt_ok _ _ _, h⟩
  · cases h

/-- The coverage of the input that covers the most constraints among those where the bodies of functions
have values where their encodings do, as they need where a solution may give any functions to the
input. The type parameters of the sorts of quantifiers are first of the kind of the first type argument of
these sorts, so that ties keep it rather than no type. -/
def coversTotal (R : Read) : Coverage :=
  let tops := topsOf R
  bestAt R (coversAt R true (tops.headD .IntegerType)) ((tops.drop 1).map (true, ·))

theorem coversTotal_ok (R : Read) : (coversTotal R).Ok := bestAt_ok _ _ (coversAt_ok _ _ _)

/-- The coverage of the input that covers the most constraints, where the type parameters of the sorts
of quantifiers are of the kind of one of the type arguments of these sorts, or of no type, and where
the bodies of functions have values where their encodings do, as the input may compare functions or
quantify over them, or need not have them. -/
def coversRead (R : Read) : Coverage :=
  let tops := topsOf R
  bestAt R (coversAt R false (tops.headD .IntegerType)) ((tops.drop 1).map (false, ·) ++
    if R.extEq || (R.quants ++ R.funs.flatMap (·.quants)).any (mentionsFns ·.1) then tops.map (true, ·)
    else [])

theorem coversRead_ok (R : Read) : (coversRead R).Ok := bestAt_ok _ _ (coversAt_ok _ _ _)

/-- The coverage of a certificate. -/
def covers (certificate : Sexp) : Coverage := coversRead (readInput certificate)

theorem covers_ok (certificate : Sexp) : (covers certificate).Ok := coversRead_ok _

/-- What `Coverage.encoded` assumes of the functions of the input and of the encoded program: both have
each function that is read, with its body in the input and after the encoders, and the types of
the elements of bags in these bodies are of the elements that the check takes them for. -/
def Coverage.FunsIn (C : Coverage) (O : Oracle) (Ps P : Program) (T0 : Nat → Ty) : Prop :=
  (∀ f is ks k tparams params body body' c, C.sig.sig.funs f is = some (ks, k) →
    C.defs.lookup f = some (tparams, params, body, body') → entryAt C.scopes f is = some c →
      FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
        ∀ Q tys tps, ResElems Q T0 is (O.resolve_all tys tps) →
          (∀ i T, (i, T) ∈ c.types → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
            ∀ i T, (i, T) ∈ c.types → ((Q = C.sig.sig.quant ∧ C.sig.sig.quant i = true) ∨ tparams = []) →
              O.resolve (bind_types tparams tps tys) T = T0 i) ∧
  (∀ f is ks k, C.sig.sig.unint f is = some (ks, k) →
    ∃ Tu params body body', InterpIn f (is.map T0) params body Ps ∧
      InterpIn f (is.map fun i => encTy C.names (T0 i)) params body' P ∧
      Encodes C.names C.sig.sig Tu (C.sig.sig.total f is) (fun x => (params.zip ks).lookup x)
        body body' k (C.sig.sig.flat f is) ∧ (∀ i T, Tu i T → erase (O.resolve [] T) = T0 i) ∧
          ∀ i T, Tu i T → C.sig.sig.quant i = true → O.resolve [] T = T0 i) ∧
  ∀ f tps ks k tparams params body body' c, C.sig.sig.funsAt f tps = some (ks, k) →
    C.defs.lookup f = some (tparams, params, body, body') → entryOf C.scopesAt f tps = some c →
      FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
        ∀ tys, (∀ i T, (i, T) ∈ c.types → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
          ∀ i T, (i, T) ∈ c.types → C.sig.sig.quant i = true → O.resolve (bind_types tparams tps tys) T = T0 i

/-- `Coverage.FunsIn` without its uninterpreted functions. -/
def Coverage.FunsDefs (C : Coverage) (O : Oracle) (Ps P : Program) (T0 : Nat → Ty) : Prop :=
  (∀ f is ks k tparams params body body' c, C.sig.sig.funs f is = some (ks, k) →
    C.defs.lookup f = some (tparams, params, body, body') → entryAt C.scopes f is = some c →
      FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
        ∀ Q tys tps, ResElems Q T0 is (O.resolve_all tys tps) →
          (∀ i T, (i, T) ∈ c.types → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
            ∀ i T, (i, T) ∈ c.types → ((Q = C.sig.sig.quant ∧ C.sig.sig.quant i = true) ∨ tparams = []) →
              O.resolve (bind_types tparams tps tys) T = T0 i) ∧
  ∀ f tps ks k tparams params body body' c, C.sig.sig.funsAt f tps = some (ks, k) →
    C.defs.lookup f = some (tparams, params, body, body') → entryOf C.scopesAt f tps = some c →
      FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
        ∀ tys, (∀ i T, (i, T) ∈ c.types → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
          ∀ i T, (i, T) ∈ c.types → C.sig.sig.quant i = true → O.resolve (bind_types tparams tps tys) T = T0 i

theorem Coverage.FunsIn.defs {C : Coverage} {O : Oracle} {Ps P : Program} {T0 : Nat → Ty}
    (h : C.FunsIn O Ps P T0) : C.FunsDefs O Ps P T0 := ⟨h.1, h.2.2⟩

/-- The functions of a coverage but its uninterpreted ones are what the theorems assume of them,
from the first and the last parts of `Coverage.FunsIn`. -/
theorem Coverage.funs_parts {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program} {T0 : Nat → Ty}
    (h : C.FunsDefs O Ps P T0) :
    (∀ f is ks k, C.sig.sig.funs f is = some (ks, k) →
      ∃ Tf tparams params body body', FunIn f tparams params body Ps ∧
        FunIn f tparams params body' P ∧
        Encodes C.names C.sig.sig Tf (C.sig.sig.total f is) (fun x => (params.zip ks).lookup x) body body' k
          (C.sig.sig.flat f is) ∧
        ∀ tys tps, ResElems C.sig.sig.quant T0 is (O.resolve_all tys tps) →
          (∀ i T, Tf i T → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
            ∀ i T, Tf i T → C.sig.sig.quant i = true → O.resolve (bind_types tparams tps tys) T = T0 i) ∧
    (∀ f tps ks k, C.sig.sig.funsAt f tps = some (ks, k) → (entryOf C.scopesAt f tps).isSome = true →
      ∃ Tf tparams params body body', FunIn f tparams params body Ps ∧
        FunIn f tparams params body' P ∧
        Encodes C.names C.sig.sig Tf (C.sig.sig.totalAt f tps) (fun x => (params.zip ks).lookup x) body
          body' k false ∧
        ∀ tys, (∀ i T, Tf i T → erase (O.resolve (bind_types tparams tps tys) T) = T0 i) ∧
          ∀ i T, Tf i T → C.sig.sig.quant i = true → O.resolve (bind_types tparams tps tys) T = T0 i) ∧
    Inox.CallPred.Same C.sig.sig.calls Ps P := by
  obtain ⟨hdefs, hinsts⟩ := h
  have hD := hC.2.1
  simp only [defsCheck, bodiesCheck, Bool.and_eq_true] at hD
  have hfun : ∀ f is ks k, C.sig.sig.funs f is = some (ks, k) → ∃ tparams params body body' c,
      C.defs.lookup f = some (tparams, params, body, body') ∧ entryAt C.scopes f is = some c ∧
        encodesCheck C.names C.sig c.types (kindOf C.kinds C.sig c) (C.sig.total.contains (f, is))
          (params.zip ks) body body' k (C.sig.flat.contains (f, is)) = true := by
    intro f is ks k hf
    have hall := List.all_eq_true.1 hD.1.1 _ (entryAt_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd hc => exact ⟨tparams, params, body, body', c, hd, hc, hall⟩
    · cases hall
  refine ⟨fun f is ks k hf => ?_, fun f tps ks k hf hsc => ?_, ?_⟩
  rotate_left 2
  · have hc : ∀ f ps body, C.sig.sig.calls f = some (ps, body) →
        Inox.CallPred.CallExpr C.sig.sig.calls ps body ∧ FunIn f [] ps body Ps ∧
          FunIn f [] ps body P := by
      intro f ps body hf
      have hall := List.all_eq_true.1 hD.2 _ (mem_of_lookup hf)
      simp only [Bool.and_eq_true] at hall
      obtain ⟨⟨hb, hfun'⟩, hdef⟩ := hall
      have hcall := (Inox.CallPred.callCheck_sound hb).2
      split at hdef
      · next ps' b b' hd =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hdef
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hdef
        obtain ⟨rfl, -⟩ := Inox.CallPred.callCheck_sound h1
        obtain ⟨rfl, -⟩ := Inox.CallPred.callCheck_sound h2
        obtain ⟨⟨ks, k⟩, hl⟩ := Option.isSome_iff_exists.1 hfun'
        obtain ⟨_, _, _, _, c, hd', he, -⟩ := hfun f [] ks k hl
        obtain ⟨g1, g2, -⟩ := hdefs f [] ks k _ _ _ _ c hl hd he
        exact ⟨hcall, g1, g2⟩
      · cases hdef
    refine ⟨fun f ps body hf => ⟨(hc f ps body hf).1, ?_⟩,
      fun f ps body hf => ⟨(hc f ps body hf).1, ?_⟩⟩
    · have := (hc f ps body hf).2.1
      cases Ps; exact this
    · have := (hc f ps body hf).2.2
      cases P; exact this
  · obtain ⟨tparams, params, body, body', c, hd, he, hall⟩ := hfun f is ks k hf
    obtain ⟨h1, h2, h3⟩ := hdefs f is ks k tparams params body body' c hf hd he
    exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, fun tys tps hr =>
      ⟨(h3 _ tys tps hr).1, fun i T hT hq => (h3 _ tys tps hr).2 i T hT (.inl ⟨rfl, hq⟩)⟩⟩
  · have hall := List.all_eq_true.1 hD.1.2 _ (List.mem_filter.2 ⟨entryOf_mem hf, hsc⟩)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd he =>
      obtain ⟨h1, h2, h3⟩ := hinsts f tps ks k tparams params body body' c hf hd he
      exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
    · cases hall

/-- Whether the coverage checks the bodies of its functions at type arguments there (`scopedAt`). -/
def Coverage.scoped (C : Coverage) : Bool := C.sig.funsAt.all (scopedAt C.scopesAt)

/-- The functions of a coverage are what the theorems assume of them, where it checks their bodies at their
type arguments. -/
theorem Coverage.funs {C : Coverage} (hC : C.Ok) (hs : C.scoped = true) {O : Oracle} {Ps P : Program} {T0 : Nat → Ty}
    (h : C.FunsIn O Ps P T0) : Funs O Ps P C.names T0 C.sig.sig :=
  have hp := Coverage.funs_parts hC h.defs
  ⟨hp.1, fun f is ks k hf => .inl (h.2.1 f is ks k hf),
    fun f tps ks k hf => hp.2.1 f tps ks k hf (List.all_eq_true.1 hs _ (entryOf_mem hf)), hp.2.2⟩

/-- Where the constraints of the input that are covered all evaluate to `true` in the program
`Ps` of the input, so do their encoded terms in the encoded program `P`: `P` defines the
datatype of the encoder as the encoder does, both programs have the constructors that are
read and each function that is read, with its body in the input for `Ps` and its body after
the encoders for `P` (`hF`), and the values of the free variables relate (`hΓ`). -/
theorem Coverage.encoded {C : Coverage} (hC : C.Ok) (hs : C.scoped = true) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P C.names R E T0 C.sig.sig inv bi eq b1 b2)
    (hF : C.FunsIn O Ps P T0) (hW : OneWay O Ps P C.names R E T0 C.sig.sig)
    (hpe : partialFns P = partialFns Ps) (hsk : partialFns P = true → C.sig.skips = true) {env env' : Env}
    (hT : TysAt O C.names C.sig.sig.quant (TeOf C.elems) T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, C.vars.lookup x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P C.names R E T0 C.sig.sig k v v')
    (hsol : ∀ p ∈ C.covered, ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ C.covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true := by
  intro p hp
  obtain ⟨n, hn⟩ := hsol p hp
  obtain ⟨m, hm⟩ := encodes_truth_at hB (sigOk_sound hC.1) (C.funs hC hs hF) hW
    (ext_alike hB (sigOk_sound hC.1) (C.funs hC hs hF)) hpe hsk
    (truthCheck_sound _ (Nat.lt_succ_self _) (hC.2.2.1 p hp)) hT hΓ hn
  exact ⟨m, hm m (Int.le_refl m)⟩

/-- `Coverage.encoded` for the constraints of a certificate that `covers` gives. -/
theorem covers_encoded (certificate : Sexp) (hs : (covers certificate).scoped = true) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P (covers certificate).names R E T0 (covers certificate).sig.sig
      inv bi eq b1 b2)
    (hF : (covers certificate).FunsIn O Ps P T0)
    (hW : OneWay O Ps P (covers certificate).names R E T0 (covers certificate).sig.sig)
    (hpe : partialFns P = partialFns Ps)
    (hsk : partialFns P = true → (covers certificate).sig.skips = true)
    {env env' : Env}
    (hT : TysAt O (covers certificate).names (covers certificate).sig.sig.quant (TeOf (covers certificate).elems) T0 (env_types env)
      (env_types env'))
    (hΓ : ∀ x k, (covers certificate).vars.lookup x = some k → ∃ v v',
      lookup_var (env_vars env) x = .Ok v ∧ lookup_var (env_vars env') x = .Ok v' ∧
        Rel O P (covers certificate).names R E T0 (covers certificate).sig.sig k v v')
    (hsol : ∀ p ∈ (covers certificate).covered,
      ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ (covers certificate).covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true :=
  Coverage.encoded (covers_ok certificate) hs hB hF hW hpe hsk hT hΓ hsol

end Inox.Input
