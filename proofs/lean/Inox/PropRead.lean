/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reading
import all Inox.Semantics

@[expose] public section


/-!
# Propositions of the input

The reader of the input makes the connectives, conditionals and assumptions over quantifiers
propositional ones (`Inox.Input.mkAnd` and the others), as the embedding of Inox in the semantics
does. A call of a function whose body is a proposition evaluates to a proposition value too, which
`feval_bool` is stuck on but whose truth the semantics reads (`ftruth`): `propify` reads every
constraint and every body with such calls as propositions, where the functions whose bodies are
propositions are the least fixpoint of `propFuns` over the calls.

## Equalities of functions

Where the solver compares functions by their values (`function-equality extensional`), Inox's
equality of two values of a type that contains functions is extensional: the semantics doesn't
compare closures with `Equals`, which is stuck on them, but with the proposition `ExtEquals`
(`ext_equal`), which compares closures by their values at the arguments of the types of their
parameters, and tuples and values of datatypes by their components. The reader of the input reads
such an equality as `ExtEquals` (`propify`), where the types of its operands, as `tyOfE` infers
them, contain functions (`hasFn`). The connectives, conditionals and assumptions over such a
proposition are then propositional ones, made as the reader makes those over quantifiers
(`Inox.Input.mkAnd` and the others), whose truth is that of the semantics (`ftruth`).
## Equalities of quotients by propositions

The equivalence of a quotient may be a function whose body is a proposition, such as a
quantifier. `value_eq` is stuck on its values, but `ext_equal` compares them by the truth of the
call of the equivalence on their representations. So the reader reads an equality of values of a
type that holds such a quotient as `ExtEquals` too, whatever the solver says of functions, and so
for memberships and inclusions.
-/

namespace Inox.PropRead

open Inox.Semantics

/-- The solver compares functions by their values, as the simplifications of the certificate say:
neither `function-equality none`, where functions aren't compared, nor `function-equality
intensional`, where they are compared as they are written, which the semantics doesn't do. -/
def extensional (simplifications : List Logos.Sexp) : Bool :=
  !simplifications.contains (.expr [.atom "function-equality", .atom "none"]) &&
  !simplifications.contains (.expr [.atom "function-equality", .atom "intensional"])

/-- The constraint `e` is a proposition: an expression that the semantics evaluates to a
proposition, of a propositional connective, a quantifier or an extensional equality, maybe under
bindings, assumptions and conditionals. -/
def isPropE : Expr → Bool
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .Forall _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .Let _ _ b | .Assume _ b | .PropAssume _ b => isPropE b
  | .IfExpr _ a b => isPropE a || isPropE b
  | _ => false

/-- The type `T` contains functions, where `fn`, or values of the sorts of `q`: it is of
function values or of a sort of `q`, or of tuples, datatypes, sets, bags or maps that have
components, fields, type arguments or elements that are. A datatype contains them where a field of
one of its constructors does; `seen` are the sorts already looked at. A type parameter contains
them where `tp` says so. -/
def hasFn (cs : List Constructor) (fn : Bool) (q : Id → Bool) (tp : Bool := false) :
    Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, seen, T => match T with
    | .FunctionType _ _ | .PiType _ _ => fn
    | .TupleType Ts => Ts.any (hasFn cs fn q tp n seen)
    | .SigmaType ps U => (U :: param_types ps).any (hasFn cs fn q tp n seen)
    | .RefinementType _ B _ => hasFn cs fn q tp n seen B
    | .SetType A | .BagType A => hasFn cs fn q tp n seen A
    | .MapType K V => hasFn cs fn q tp n seen K || hasFn cs fn q tp n seen V
    | .ADTType s tps => q s || tps.any (hasFn cs fn q tp n seen) || (!seen.contains s &&
        cs.any fun
          | .Constructor _ s' fs => s' == s && (param_types fs).any (hasFn cs fn q tp n (s :: seen)))
    | .TypeParameter _ => tp
    | _ => false

/-- What the types of expressions are inferred from: the constructors, the type parameters of the
sorts, and the type parameters and results of the functions and of the uninterpreted functions. -/
structure TySig where
  ctors : List Constructor
  sorts : List (Id × List Id) := []
  fns : List (Id × List Id × Ty) := []

mutual
/-- The type `T` where the type parameters of `σ` are their types. -/
def instTy (σ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (σ.lookup a).getD (.TypeParameter a)
  | .ADTType s args => .ADTType s (instTys σ args)
  | .TupleType Ts => .TupleType (instTys σ Ts)
  | .SetType T => .SetType (instTy σ T)
  | .BagType T => .BagType (instTy σ T)
  | .MapType K V => .MapType (instTy σ K) (instTy σ V)
  | .FunctionType Ts U => .FunctionType (instTys σ Ts) (instTy σ U)
  | .RefinementType x T p => .RefinementType x (instTy σ T) p
  | .PiType ps U => .PiType (instPs σ ps) (instTy σ U)
  | .SigmaType ps U => .SigmaType (instPs σ ps) (instTy σ U)
  | T => T
/-- The types `Ts` where the type parameters of `σ` are their types. -/
def instTys (σ : List (Id × Ty)) : List Ty → List Ty
  | [] => []
  | T :: Ts => instTy σ T :: instTys σ Ts
/-- The parameters `ps` where the type parameters of `σ` are their types. -/
def instPs (σ : List (Id × Ty)) : List Param → List Param
  | [] => []
  | .Param f T :: ps => .Param f (instTy σ T) :: instPs σ ps
end

/-- The type of the field `sel` of the constructors `cs`, as it is declared. -/
def fieldTy (cs : List Constructor) (sel : Id) : Option Ty :=
  cs.findSome? fun
    | .Constructor _ _ fs => fs.findSome? fun
      | .Param f T => if f == sel then some T else none

/-- The type of the field `sel` of the constructors of the sort `s`, at the type arguments `tps`. -/
def fieldTyAt (S : TySig) (s : Id) (tps : List Ty) (sel : Id) : Option Ty := do
  let tparams ← S.sorts.lookup s
  if tparams.length != tps.length then none
  let T ← fieldTy (S.ctors.filter fun | .Constructor _ s' _ => s' == s) sel
  pure (instTy (tparams.zip tps) T)

/-- The result of the function or the uninterpreted function `f` at the type arguments `tps`: that of
a function without type parameters, or of one with as many as `tps`. -/
def resultAt (S : TySig) (f : Id) (tps : List Ty) : Option Ty := do
  let (tparams, U) ← S.fns.lookup f
  if tparams.length != tps.length then none
  pure (instTy (tparams.zip tps) U)

/-- The sort of the constructor `c`. -/
def ctorSort (cs : List Constructor) (c : Id) : Option Id :=
  cs.findSome? fun
    | .Constructor c' s _ => if c' == c then some s else none

/-- The type of the elements of a set or a bag of type `T`. -/
def elemTy : Option Ty → Option Ty
  | some (.SetType A) | some (.BagType A) => some A
  | _ => none

/-- The type of the keys of a map of type `T`. -/
def keyTy : Option Ty → Option Ty
  | some (.MapType K _) => some K
  | _ => none

/-- The type of `e`, where the variables of `Γ` are of their types, and the constructors, the
functions and the uninterpreted functions of `S` of theirs at the type arguments of `e`. A type
parameter that is left is one of the function that `e` is in. -/
def tyOfE (S : TySig) : Nat → List (Id × Ty) → Expr → Option Ty
  | 0, _, _ => none
  | n + 1, Γ, e =>
    let go := tyOfE S n Γ
    let either (a b : Expr) := go a <|> go b
    match e with
    | .Variable x => Γ.lookup x
    | .IntegerLiteral _ => some .IntegerType
    | .BooleanLiteral _ => some .BooleanType
    | .CharLiteral _ => some .CharType
    | .StringLiteral _ => some .StringType
    | .UnitLiteral => some .UnitType
    | .FractionLiteral _ _ => some .RealType
    | .BVLiteral s w _ => some (.BVType s w)
    | .FPLiteral ex sg _ => some (.FPType ex sg)
    | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
    | .RoundTowardNegative | .RoundTowardZero => some .RoundingModeType
    | .Lambda ps b => some (.FunctionType (param_types ps)
        ((tyOfE S n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b).getD .UnitType))
    | .Application f _ => match go f with
      | some (.FunctionType _ U) | some (.PiType _ U) => some U
      | _ => none
    | .FunctionInvocation f tps _ | .UninterpretedCall f tps _ => resultAt S f tps
    | .ADT c tps _ => do
      let s ← ctorSort S.ctors c
      if (S.sorts.lookup s).map List.length != some tps.length then none
      pure (.ADTType s tps)
    | .ADTSelector a sel => match go a with
      | some (.ADTType s tps) => fieldTyAt S s tps sel
      | _ => none
    | .Tuple es => (es.mapM go).map .TupleType
    | .TupleSelect t i => match go t with
      | some (.TupleType Ts) => Ts[(i - 1).toNat]?
      | _ => none
    | .IfExpr _ a b => either a b
    | .Let x a b => match go a with
      | some T => tyOfE S n ((x, T) :: Γ) b
      | none => tyOfE S n Γ b
    | .Assume _ b => go b
    | .Equals .. | .And _ | .Or _ | .Implies .. | .Not _ | .IsConstructor .. | .LessThan ..
    | .GreaterThan .. | .LessEquals .. | .GreaterEquals .. | .ElementOfSet .. | .SubsetOf ..
    | .FPEquals .. | .FPLessThan .. | .FPGreaterThan .. | .FPLessEquals .. | .FPGreaterEquals ..
    | .FPIsZero _ | .FPIsInfinite _ | .FPIsNaN _ | .FPIsNegative _ | .FPIsPositive _
    | .FPIsNormal _ | .FPIsSubnormal _ => some .BooleanType
    | .PropAnd _ | .PropOr _ | .PropImplies .. | .PropNot _ | .PropEquals .. | .PropIf ..
    | .PropAssume .. | .Forall .. | .ExtEquals .. | .ExtElementOfSet .. | .ExtSubsetOf .. =>
      some .PropType
    | .StringConcat .. | .SubString .. => some .StringType
    | .StringLength _ | .BVToInt _ | .MultiplicityInBag .. => some .IntegerType
    | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
    | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b => either a b
    | .UMinus a | .BVNot a => go a
    | .BVNarrowingCast a w | .BVWideningCast a w => match go a with
      | some (.BVType s _) => some (.BVType s w)
      | _ => none
    | .BVUnsignedToSigned a => match go a with
      | some (.BVType _ w) => some (.BVType true w)
      | _ => none
    | .BVSignedToUnsigned a => match go a with
      | some (.BVType _ w) => some (.BVType false w)
      | _ => none
    | .IntToBV w s _ => some (.BVType s w)
    | .FPAdd _ a b | .FPSub _ a b | .FPMul _ a b | .FPDiv _ a b | .FPMax a b | .FPMin a b =>
      either a b
    | .FPUMinus a | .FPAbs a | .FPRound _ a | .Sqrt _ a => go a
    | .FPFMA _ a b c => go a <|> go b <|> go c
    | .FPCast ex sg _ _ | .FPFromBinary ex sg _ => some (.FPType ex sg)
    | .FPToBV w s _ _ => some (.BVType s w)
    | .FPToReal _ => some .RealType
    | .MapApply m _ => match go m with
      | some (.MapType _ V) => some V
      | _ => none
    | .FiniteSet _ T => some (.SetType T)
    | .SetAdd s x => go s <|> (go x).map .SetType
    | .SetUnion a b | .SetIntersection a b | .SetDifference a b => either a b
    | .FiniteBag _ T => some (.BagType T)
    | .BagAdd s x => go s <|> (go x).map .BagType
    | .BagUnion a b | .BagIntersection a b | .BagDifference a b => either a b
    | .FiniteMap _ _ K V => some (.MapType K V)
    | .MapUpdated m k v => go m <|> (do pure (.MapType (← go k) (← go v)))
    | .MapMerge _ a b => either a b
    | .Error => none

/-- `S` where the calls of the functions of `props` are propositions. -/
def TySig.withProps (S : TySig) (props : List Id) : TySig :=
  { S with fns := S.fns.map fun (f, tps, U) => (f, tps, if props.contains f then .PropType else U) }

/-- Whether `e` applies a function value whose results are propositions, as the type of the function
value says (`tyOfE`), maybe under bindings, assumptions and conditionals. -/
def appliesProp (S : TySig) : List (Id × Ty) → Expr → Bool
  | Γ, .Application f _ => match tyOfE S 1000 Γ f with
    | some (.FunctionType _ .PropType) | some (.PiType _ .PropType) => true
    | _ => false
  | Γ, .IfExpr _ a b | Γ, .PropIf _ a b => appliesProp S Γ a || appliesProp S Γ b
  | Γ, .Assume _ b | Γ, .PropAssume _ b => appliesProp S Γ b
  | Γ, .Let x a b => appliesProp S (match tyOfE S 1000 Γ a with
    | some T => (x, T) :: Γ
    | none => Γ) b
  | _, _ => false

/-- `e` with the connectives, conditionals, equalities and assumptions over propositions read as
propositional ones (`Inox.Input.isProp`), where the calls of the functions of `props` are
propositions, as are the variables of `vars`, which lets around `e` bind to propositions. With
`ext`, where the solver compares functions by their values, its equalities of values of types that
contain functions are also read as `ExtEquals`, its memberships of such values in sets as
`ExtElementOfSet` and its inclusions of sets of such values as `ExtSubsetOf`, which are
propositions too. So are applications of function values whose results are propositions (`appliesProp`),
and those of values of types that hold quotients of `eqs`, the sorts with their
equivalences, whose equivalences are of `props`. Otherwise, an expression without calls of functions
of `props` and without lets of propositions is read as it is. -/
def propify (ext : Bool) (eqs : List (Id × Id)) (S : TySig) (props : List Id) :
    Nat → List (Id × Ty) → Expr → (vars : List Id := []) → Expr
  | 0, _, e, _ => e
  | n + 1, Γ, e, vars =>
    let go := fun a => propify ext eqs S props n Γ a vars
    let under (ps : List Param) : Expr → Expr :=
      fun b => propify ext eqs S props n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b
        (vars.filter fun x => !(param_ids ps).contains x)
    -- the quotients whose equivalences are propositions
    let pq : Id → Bool := fun s => eqs.any fun (s', f) => s' == s && props.contains f
    let fnTy : Expr → Bool := fun a => match tyOfE S 1000 Γ a with
      | some T => hasFn S.ctors ext pq false 100 [] T
      | none => false
    let isProp : Expr → Bool := fun a =>
      Inox.Input.isProp a props vars || appliesProp (S.withProps props) Γ a
    match e with
    | .Equals a b =>
      let a' := go a
      let b' := go b
      if isProp a' || isProp b' then .PropEquals a' b'
      else if fnTy a || fnTy b then .ExtEquals a' b'
      else .Equals a' b'
    | .ElementOfSet a s => if fnTy a || fnTy s then .ExtElementOfSet (go a) (go s) else .ElementOfSet (go a) (go s)
    | .SubsetOf a b => if fnTy a || fnTy b then .ExtSubsetOf (go a) (go b) else .SubsetOf (go a) (go b)
    | .Not a =>
      let a' := go a
      if isProp a' then .PropNot a' else .Not a'
    | .And es =>
      let es' := es.attach.map fun ⟨x, _⟩ => go x
      if es'.any isProp then .PropAnd es' else .And es'
    | .Or es =>
      let es' := es.attach.map fun ⟨x, _⟩ => go x
      if es'.any isProp then .PropOr es' else .Or es'
    | .Implies a b =>
      let a' := go a
      let b' := go b
      if isProp a' || isProp b' then .PropImplies a' b' else .Implies a' b'
    | .IfExpr c a b =>
      let c' := go c
      if isProp c' then .PropIf c' (go a) (go b) else .IfExpr c' (go a) (go b)
    | .Assume p b =>
      let p' := go p
      if isProp p' then .PropAssume p' (go b) else .Assume p' (go b)
    | .PropNot a => .PropNot (go a)
    | .PropAnd es => .PropAnd (es.attach.map fun ⟨x, _⟩ => go x)
    | .PropOr es => .PropOr (es.attach.map fun ⟨x, _⟩ => go x)
    | .PropImplies a b => .PropImplies (go a) (go b)
    | .PropEquals a b => .PropEquals (go a) (go b)
    | .PropIf c a b => .PropIf (go c) (go a) (go b)
    | .PropAssume p b => .PropAssume (go p) (go b)
    | .Let x a b =>
      let a' := go a
      let Γ' := match tyOfE (S.withProps props) 1000 Γ a' with
        | some T => (x, T) :: Γ
        | none => Γ
      .Let x a' (propify ext eqs S props n Γ' b
        (Inox.Input.isProp.letVars x (isProp a') vars))
    | .Forall ps b => .Forall ps (under ps b)
    | .Lambda ps b => .Lambda ps (under ps b)
    | .Application f args => .Application (go f) (args.attach.map fun ⟨x, _⟩ => go x)
    | .FunctionInvocation f tps args =>
      .FunctionInvocation f tps (args.attach.map fun ⟨x, _⟩ => go x)
    | .UninterpretedCall f tps args =>
      .UninterpretedCall f tps (args.attach.map fun ⟨x, _⟩ => go x)
    | .ADT c tps args => .ADT c tps (args.attach.map fun ⟨x, _⟩ => go x)
    | .IsConstructor a k => .IsConstructor (go a) k
    | .ADTSelector a sel => .ADTSelector (go a) sel
    | .Tuple es => .Tuple (es.attach.map fun ⟨x, _⟩ => go x)
    | .TupleSelect t i => .TupleSelect (go t) i
    | .StringConcat a b => .StringConcat (go a) (go b)
    | .SubString a b c => .SubString (go a) (go b) (go c)
    | .StringLength a => .StringLength (go a)
    | .Plus a b => .Plus (go a) (go b)
    | .Minus a b => .Minus (go a) (go b)
    | .UMinus a => .UMinus (go a)
    | .Times a b => .Times (go a) (go b)
    | .Division a b => .Division (go a) (go b)
    | .Remainder a b => .Remainder (go a) (go b)
    | .Modulo a b => .Modulo (go a) (go b)
    | .LessThan a b => .LessThan (go a) (go b)
    | .GreaterThan a b => .GreaterThan (go a) (go b)
    | .LessEquals a b => .LessEquals (go a) (go b)
    | .GreaterEquals a b => .GreaterEquals (go a) (go b)
    | .BVNot a => .BVNot (go a)
    | .BVAnd a b => .BVAnd (go a) (go b)
    | .BVOr a b => .BVOr (go a) (go b)
    | .BVXor a b => .BVXor (go a) (go b)
    | .BVShiftLeft a b => .BVShiftLeft (go a) (go b)
    | .BVAShiftRight a b => .BVAShiftRight (go a) (go b)
    | .BVLShiftRight a b => .BVLShiftRight (go a) (go b)
    | .BVNarrowingCast a w => .BVNarrowingCast (go a) w
    | .BVWideningCast a w => .BVWideningCast (go a) w
    | .BVUnsignedToSigned a => .BVUnsignedToSigned (go a)
    | .BVSignedToUnsigned a => .BVSignedToUnsigned (go a)
    | .BVToInt a => .BVToInt (go a)
    | .IntToBV w sg a => .IntToBV w sg (go a)
    | .FPEquals a b => .FPEquals (go a) (go b)
    | .FPAdd rm a b => .FPAdd (go rm) (go a) (go b)
    | .FPSub rm a b => .FPSub (go rm) (go a) (go b)
    | .FPUMinus a => .FPUMinus (go a)
    | .FPFMA rm a b c => .FPFMA (go rm) (go a) (go b) (go c)
    | .FPMul rm a b => .FPMul (go rm) (go a) (go b)
    | .FPDiv rm a b => .FPDiv (go rm) (go a) (go b)
    | .FPAbs a => .FPAbs (go a)
    | .FPMax a b => .FPMax (go a) (go b)
    | .FPMin a b => .FPMin (go a) (go b)
    | .FPRound rm a => .FPRound (go rm) (go a)
    | .Sqrt rm a => .Sqrt (go rm) (go a)
    | .FPCast ex sg rm a => .FPCast ex sg (go rm) (go a)
    | .FPFromBinary ex sg a => .FPFromBinary ex sg (go a)
    | .FPToBV w sg rm a => .FPToBV w sg (go rm) (go a)
    | .FPToReal a => .FPToReal (go a)
    | .FPLessThan a b => .FPLessThan (go a) (go b)
    | .FPGreaterThan a b => .FPGreaterThan (go a) (go b)
    | .FPLessEquals a b => .FPLessEquals (go a) (go b)
    | .FPGreaterEquals a b => .FPGreaterEquals (go a) (go b)
    | .FPIsZero a => .FPIsZero (go a)
    | .FPIsInfinite a => .FPIsInfinite (go a)
    | .FPIsNaN a => .FPIsNaN (go a)
    | .FPIsNegative a => .FPIsNegative (go a)
    | .FPIsPositive a => .FPIsPositive (go a)
    | .FPIsNormal a => .FPIsNormal (go a)
    | .FPIsSubnormal a => .FPIsSubnormal (go a)
    | .FiniteSet es base => .FiniteSet (es.map go) base
    | .SetAdd s x => .SetAdd (go s) (go x)
    | .SetIntersection a b => .SetIntersection (go a) (go b)
    | .SetUnion a b => .SetUnion (go a) (go b)
    | .SetDifference a b => .SetDifference (go a) (go b)
    | .FiniteBag es base => .FiniteBag (es.map fun | .ExprPair k v => .ExprPair (go k) (go v)) base
    | .BagAdd b x => .BagAdd (go b) (go x)
    | .MultiplicityInBag x b => .MultiplicityInBag (go x) (go b)
    | .BagIntersection a b => .BagIntersection (go a) (go b)
    | .BagUnion a b => .BagUnion (go a) (go b)
    | .BagDifference a b => .BagDifference (go a) (go b)
    | .FiniteMap ps d k v =>
      .FiniteMap (ps.map fun | .ExprPair a b => .ExprPair (go a) (go b)) (go d) k v
    | .MapApply m k => .MapApply (go m) (go k)
    | .MapUpdated m k v => .MapUpdated (go m) (go k) (go v)
    | .MapMerge mask m1 m2 => .MapMerge (go mask) (go m1) (go m2)
    | .ExtEquals a b => .ExtEquals (go a) (go b)
    | .ExtElementOfSet a s => .ExtElementOfSet (go a) (go s)
    | .ExtSubsetOf a b => .ExtSubsetOf (go a) (go b)
    | e => e

/-- The functions whose bodies are propositions once they are read by `propify`, where the calls
of these functions are propositions: the least fixpoint from no function, which `bodies` reach
in as many rounds as they have functions. Each body comes with the types of the parameters of its
function. -/
def propFuns (ext : Bool) (eqs : List (Id × Id)) (S : TySig)
    (bodies : List (Id × List (Id × Ty) × Expr)) : Nat → List Id → List Id
  | 0, props => props
  | n + 1, props =>
    let props' := bodies.filterMap fun (f, Γ, b) =>
      let b' := propify ext eqs S props 1000 Γ b
      if props.contains f || Inox.Input.isProp b' props || appliesProp (S.withProps props) Γ b' then some f
      else none
    if props'.length == props.length then props else propFuns ext eqs S bodies n props'

/-- The expressions that `e` is made of, one level down. -/
def subs : Expr → List Expr
  | .Assume pred body => [pred] ++ [body]
  | .Variable _ => []
  | .Let _ value body => [value] ++ [body]
  | .Application callee args => [callee] ++ args
  | .Lambda _ body => [body]
  | .Forall _ body => [body]
  | .UninterpretedCall _ _ args => args
  | .Error => []
  | .FunctionInvocation _ _ args => args
  | .IfExpr cond thenn elze => [cond] ++ [thenn] ++ [elze]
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
  | .ADT _ _ args => args
  | .IsConstructor expr _ => [expr]
  | .ADTSelector adt _ => [adt]
  | .Equals lhs rhs => [lhs] ++ [rhs]
  | .And exprs => exprs
  | .Or exprs => exprs
  | .Implies lhs rhs => [lhs] ++ [rhs]
  | .Not expr => [expr]
  | .StringConcat lhs rhs => [lhs] ++ [rhs]
  | .SubString expr start end_ => [expr] ++ [start] ++ [end_]
  | .StringLength expr => [expr]
  | .Plus lhs rhs => [lhs] ++ [rhs]
  | .Minus lhs rhs => [lhs] ++ [rhs]
  | .UMinus expr => [expr]
  | .Times lhs rhs => [lhs] ++ [rhs]
  | .Division lhs rhs => [lhs] ++ [rhs]
  | .Remainder lhs rhs => [lhs] ++ [rhs]
  | .Modulo lhs rhs => [lhs] ++ [rhs]
  | .LessThan lhs rhs => [lhs] ++ [rhs]
  | .GreaterThan lhs rhs => [lhs] ++ [rhs]
  | .LessEquals lhs rhs => [lhs] ++ [rhs]
  | .GreaterEquals lhs rhs => [lhs] ++ [rhs]
  | .BVNot expr => [expr]
  | .BVAnd lhs rhs => [lhs] ++ [rhs]
  | .BVOr lhs rhs => [lhs] ++ [rhs]
  | .BVXor lhs rhs => [lhs] ++ [rhs]
  | .BVShiftLeft lhs rhs => [lhs] ++ [rhs]
  | .BVAShiftRight lhs rhs => [lhs] ++ [rhs]
  | .BVLShiftRight lhs rhs => [lhs] ++ [rhs]
  | .BVNarrowingCast expr _ => [expr]
  | .BVWideningCast expr _ => [expr]
  | .BVUnsignedToSigned expr => [expr]
  | .BVSignedToUnsigned expr => [expr]
  | .BVToInt expr => [expr]
  | .IntToBV _ _ expr => [expr]
  | .FPEquals lhs rhs => [lhs] ++ [rhs]
  | .FPAdd rm lhs rhs => [rm] ++ [lhs] ++ [rhs]
  | .FPSub rm lhs rhs => [rm] ++ [lhs] ++ [rhs]
  | .FPUMinus expr => [expr]
  | .FPFMA rm e1 e2 e3 => [rm] ++ [e1] ++ [e2] ++ [e3]
  | .FPMul rm lhs rhs => [rm] ++ [lhs] ++ [rhs]
  | .FPDiv rm lhs rhs => [rm] ++ [lhs] ++ [rhs]
  | .FPAbs expr => [expr]
  | .FPMax lhs rhs => [lhs] ++ [rhs]
  | .FPMin lhs rhs => [lhs] ++ [rhs]
  | .FPRound rm expr => [rm] ++ [expr]
  | .Sqrt rm expr => [rm] ++ [expr]
  | .FPCast _ _ rm expr => [rm] ++ [expr]
  | .FPFromBinary _ _ expr => [expr]
  | .FPToBV _ _ rm expr => [rm] ++ [expr]
  | .FPToReal expr => [expr]
  | .FPLessThan lhs rhs => [lhs] ++ [rhs]
  | .FPGreaterThan lhs rhs => [lhs] ++ [rhs]
  | .FPLessEquals lhs rhs => [lhs] ++ [rhs]
  | .FPGreaterEquals lhs rhs => [lhs] ++ [rhs]
  | .FPIsZero expr => [expr]
  | .FPIsInfinite expr => [expr]
  | .FPIsNaN expr => [expr]
  | .FPIsNegative expr => [expr]
  | .FPIsPositive expr => [expr]
  | .FPIsNormal expr => [expr]
  | .FPIsSubnormal expr => [expr]
  | .Tuple exprs => exprs
  | .TupleSelect tuple _ => [tuple]
  | .FiniteSet elems _ => elems
  | .SetAdd set elem => [set] ++ [elem]
  | .ElementOfSet elem set => [elem] ++ [set]
  | .SubsetOf lhs rhs => [lhs] ++ [rhs]
  | .SetIntersection lhs rhs => [lhs] ++ [rhs]
  | .SetUnion lhs rhs => [lhs] ++ [rhs]
  | .SetDifference lhs rhs => [lhs] ++ [rhs]
  | .FiniteBag elems _ => (elems.flatMap fun | .ExprPair x y => [x, y])
  | .BagAdd bag elem => [bag] ++ [elem]
  | .MultiplicityInBag elem bag => [elem] ++ [bag]
  | .BagIntersection lhs rhs => [lhs] ++ [rhs]
  | .BagUnion lhs rhs => [lhs] ++ [rhs]
  | .BagDifference lhs rhs => [lhs] ++ [rhs]
  | .FiniteMap pairs default _ _ => (pairs.flatMap fun | .ExprPair x y => [x, y]) ++ [default]
  | .MapApply map key => [map] ++ [key]
  | .MapUpdated map key value => [map] ++ [key] ++ [value]
  | .MapMerge mask map1 map2 => [mask] ++ [map1] ++ [map2]
  | .PropAnd exprs => exprs
  | .PropOr exprs => exprs
  | .PropImplies lhs rhs => [lhs] ++ [rhs]
  | .PropNot expr => [expr]
  | .PropEquals lhs rhs => [lhs] ++ [rhs]
  | .PropIf cond thenn elze => [cond] ++ [thenn] ++ [elze]
  | .PropAssume pred body => [pred] ++ [body]
  | .ExtEquals lhs rhs => [lhs] ++ [rhs]
  | .ExtElementOfSet elem set => [elem] ++ [set]
  | .ExtSubsetOf lhs rhs => [lhs] ++ [rhs]

/-- Whether the values of `e` contain functions or values of the sorts of `q`, as far as its type
tells (`tyOfE`), where type parameters contain them where `tp` says so: `none` where its type
isn't known. -/
def fnOf (S : TySig) (q : Id → Bool) (tp : Bool) (Γ : List (Id × Ty)) (e : Expr) : Option Bool :=
  (tyOfE S 1000 Γ e).map (hasFn S.ctors true q tp 100 [])

/-- Whether the elements of the sets or bags `e` contain functions (`fnOf`). -/
def elemFnOf (S : TySig) (q : Id → Bool) (tp : Bool) (Γ : List (Id × Ty)) (e : Expr) : Option Bool :=
  (elemTy (tyOfE S 1000 Γ e)).map (hasFn S.ctors true q tp 100 [])

/-- Whether the keys of the map `e` contain functions (`fnOf`). -/
def keyFnOf (S : TySig) (q : Id → Bool) (tp : Bool) (Γ : List (Id × Ty)) (e : Expr) : Option Bool :=
  (keyTy (tyOfE S 1000 Γ e)).map (hasFn S.ctors true q tp 100 [])

/-- Whether `e` is a constructor at fields whose values contain no functions, as `fn` says: its value
is equal to that of the same constructor at equal fields only, and the values of the other
constructors, whatever they contain, differ from it. -/
def plainCtor (fn : Expr → Option Bool) (e : Expr) : Bool :=
  match e with
  | .ADT _ _ args => args.all fun a => fn a == some false
  | _ => false

/-- The comparisons of `e` that the semantics can't make as Inox does, which the reader refuses:
the Boolean equalities, memberships and inclusions (those that `propify` doesn't make extensional)
whose operands contain functions or values of the quotients of `q`, or whose types aren't known,
and the operations on sets, bags and maps that compare elements or keys that may contain them,
which the semantics compares with `value_eq`, stuck on them. `cmp` are the functions with type parameters that compare values
of their type parameters, whose calls at types with functions are such comparisons too. With `tp`,
type parameters are taken to contain functions, which tells whether `e` compares their values.
Sets are built of elements with functions without comparing them (`set_insert`), so that
insertions, unions and literals of sets are none of these comparisons unless their elements may be
values of the quotients of `q`, and an equality with a constructor whose fields have no functions
(`plainCtor`) compares the constructors first. -/
def gaps (S : TySig) (q : Id → Bool) (cmp : List Id) (tp : Bool) : Nat → List (Id × Ty) → Expr → List Expr
  | 0, _, _ => []
  | n + 1, Γ, e =>
    let bad : Option Bool → Bool := fun o => o != some false
    let fn := fnOf S q tp Γ
    let elem := elemFnOf S q tp Γ
    let key := keyFnOf S q tp Γ
    -- the values of the quotients of `q`, which `set_insert` compares
    let qOf := fun e => (tyOfE S 1000 Γ e).map (hasFn S.ctors false q tp 100 [])
    let elemQ := fun e => (elemTy (tyOfE S 1000 Γ e)).map (hasFn S.ctors false q tp 100 [])
    let here : Bool := match e with
      | .Equals a b => ((fn a).isNone && (fn b).isNone || fn a == some true || fn b == some true) &&
        !plainCtor fn a && !plainCtor fn b
      | .ElementOfSet a s => bad (fn a <|> elem s)
      | .SubsetOf a b | .SetIntersection a b | .SetDifference a b
      | .BagUnion a b | .BagIntersection a b | .BagDifference a b => bad (elem a <|> elem b)
      | .SetUnion a b => bad (elemQ a <|> elemQ b)
      | .SetAdd s x => bad (elemQ s <|> qOf x)
      | .BagAdd s x | .MultiplicityInBag x s => bad (elem s <|> fn x)
      | .FiniteSet es T => es.length ≥ 2 && hasFn S.ctors false q tp 100 [] T
      | .FiniteBag ps T => ps.length ≥ 2 && hasFn S.ctors true q tp 100 [] T
      | .FiniteMap ps _ K _ => ps.length ≥ 2 && hasFn S.ctors true q tp 100 [] K
      | .MapApply m k | .MapUpdated m k _ => bad (key m <|> fn k)
      | .MapMerge _ a b => bad (key a <|> key b)
      | .FunctionInvocation f tps _ => cmp.contains f && tps.any (hasFn S.ctors true q tp 100 [])
      | _ => false
    let rest := match e with
      | .Let x a b => gaps S q cmp tp n Γ a ++ gaps S q cmp tp n
          (match tyOfE S 1000 Γ a with | some T => (x, T) :: Γ | none => Γ) b
      | .Lambda ps b | .Forall ps b =>
        gaps S q cmp tp n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b
      | e => (subs e).flatMap (gaps S q cmp tp n Γ)
    if here then e :: rest else rest

/-- The functions with type parameters that compare values of their type parameters (`gaps`), or
call such functions at them: the least fixpoint from no function. Each body comes with the types
of the parameters of its function. -/
def cmpFuns (S : TySig) (q : Id → Bool) (bodies : List (Id × List Id × List (Id × Ty) × Expr)) :
    Nat → List Id → List Id
  | 0, cmp => cmp
  | n + 1, cmp =>
    let cmp' := bodies.filterMap fun (f, tps, Γ, b) =>
      if cmp.contains f || !tps.isEmpty && !(gaps S q cmp true 1000 Γ b).isEmpty then some f
      else none
    if cmp'.length == cmp.length then cmp else cmpFuns S q bodies n cmp'

end Inox.PropRead
