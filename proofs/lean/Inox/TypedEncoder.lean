/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded
public import Inox.LocalTyping
public import Inox.TidyDef
import all Inox.Semantics

@[expose] public section


/-!
# An encoding of every expression that type checks

A solution of the input may hold any function value that type checks, so each needs a counterpart
in the encoded program. This module gives an encoder of the expressions that type check
(`type_of`), `TypedEnc.enc`, the kind of the values of every type (`kindOf`), and shows that the
encoder makes of an expression of a type `T` what the encoder of bags makes of it, at the kind of
`T`, with `cl = true` (`enc_encodes`): the encoding evaluates only where the expression does.

The encoder is ours, not that of the solver: it binds the element of a bag of one element to a
variable before it tests the multiplicity, where the solver's would drop an element that fails.

The theorem takes as hypotheses what `Encodes` doesn't cover yet (`Missing`): the operators on
scalar values at every scalar kind that `type_of` accepts, and the bags of one element whose
multiplicity isn't a positive literal, bound as above. It takes the signature to describe the
program (`Fit`): the kinds of the fields of constructors and of the parameters of the functions
at the instances that the expression calls, the types of elements of bags. It doesn't cover, by
`gapFree`, quantifiers and the other propositions, whose subterms `type_of` doesn't type,
set and map literals with elements, bag literals with several elements, assumptions of
propositions, which have no encoding with `cl = true`, merges of maps where the encoder has no
function of its own for them (`EncCfg.merge`), and types that mention the datatype of the encoder.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- The type of the elements of a type of bags, possibly refined. -/
def bagElemOf : Ty → Option Ty
  | .BagType t => some t
  | .RefinementType _ u _ => bagElemOf u
  | _ => none

/-- How the encoder reads types: the index of the elements of the bags of each type of elements,
the type of elements that it gives the trees of these, the kind of each type parameter, the sorts
whose constructors `Sig.pctors` describes, a variable that doesn't occur free in an
expression, and the function that it makes merges of maps calls of, if any. -/
structure EncCfg where
  bag : Ty → Nat
  elemTy : Ty → Ty
  tparam : Id → Kind
  gen : Id → Bool
  fresh : Expr → Id
  merge : Option Id := none
  /-- The uninterpreted function that drops the keys of multiplicity 0 from the encodings of bags, which the
  encoder calls on the bodies of the lambdas that give bags whose encoded types of elements are of `dropTys`. -/
  drop : Option Id := none
  dropTys : Ty → Bool := fun _ => false
  /-- The types of elements whose bags the encoder takes: those with an equality. -/
  elemOk : Ty → Bool := fun _ => true
  /-- The types that the encoder takes as those of the parameters of lambdas. -/
  paramOk : Ty → Bool := fun _ => true
  /-- The kinds of the bags in the values of a datatype at erased type arguments that depend on these. -/
  inner : Id → List Ty → List Kind := fun _ _ => []
  /-- The calls that the encoder takes, by function and type arguments as written. -/
  callOk : Id → List Ty → Bool := fun _ _ => true
  /-- The calls of uninterpreted functions that the encoder takes, by function and type arguments as
  written. -/
  ucallOk : Id → List Ty → Bool := fun _ _ => true
  /-- The types of the keys of maps that the encoder takes, as written (`Sig.keyTy`). -/
  keyOk : Ty → Bool := fun _ => true
  /-- Whether the encoder takes quantifiers and propositions, in the bodies of lambdas whose types it doesn't
  know beforehand, such as those of the interpretations of uninterpreted functions. -/
  quant : Bool := false
  /-- The types of the parameters of quantifiers that the encoder takes, where it takes quantifiers. -/
  qParamOk : Ty → Bool := fun _ => false
  /-- `elemTy` gives bags at the types of bags, possibly refined, only, of the types of their elements: the
  encoder rebuilds the components of tuples at these (`encLamBody`). -/
  elemBag : ∀ u A, elemTy u = .BagType A → ∃ t, bagElemOf u = some t ∧ A = elemTy t

mutual
/-- The kind of the values of a type. -/
def kindOf (K : EncCfg) : Ty → Kind
  | .IntegerType => .int
  | .BooleanType => .bool
  | .UnitType => .prim .unit
  | .CharType => .prim .char
  | .RealType => .prim .real
  | .StringType => .prim .string
  | .BVType s w => .prim (.bv s w)
  | .FPType e s => .prim (.fp e s)
  | .RoundingModeType => .prim .rm
  | .TypeParameter a => K.tparam a
  | .TupleType ts => .tuple (kindsOf K ts)
  | .SetType t => .set (kindOf K t)
  | .BagType t => .bag (K.bag (erase t))
  | .MapType k v => .map (kindOf K k) (kindOf K v)
  | .FunctionType ts t => .fn (kindsOf K ts) (kindOf K t)
  | .ADTType s ts => if K.gen s then .app s (kindsOf K ts ++ K.inner s (erase_all ts)) else .adt s
  | .RefinementType _ t _ => kindOf K t
  | .PropType => .prop
  | .PiType ps t => .fn (kindsOfP K ps) (kindOf K t)
  | .SigmaType ps t => .tuple (kindsOfP K ps ++ [kindOf K t])
def kindsOf (K : EncCfg) : List Ty → List Kind
  | [] => []
  | t :: ts => kindOf K t :: kindsOf K ts
def kindsOfP (K : EncCfg) : List Param → List Kind
  | [] => []
  | .Param _ t :: ps => kindOf K t :: kindsOfP K ps
end

/-- A bag type, possibly refined, is of the kind of the bags of its elements. -/
theorem kindOf_bagElemOf (K : EncCfg) {u t : Ty} (h : bagElemOf u = some t) : kindOf K u = .bag (K.bag (erase t)) := by
  cases u <;> simp only [bagElemOf, reduceCtorEq] at h
  · cases h; rfl
  · simp only [kindOf]; exact kindOf_bagElemOf K h

private theorem erase_ne_ref0 : ∀ (t : Ty) {x : Id} {u : Ty} {p : Expr}, erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, _, _, _ => by simpa only [erase] using erase_ne_ref0 t
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ | .IntegerType, _, _, _ | .BooleanType, _, _, _
  | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .PropType, _, _, _ => by simp [erase]

/-- An erased bag type, possibly refined, is a bag type. -/
theorem bagElemOf_erased {u t : Ty} (he : erase u = u) (h : bagElemOf u = some t) : u = .BagType t := by
  cases u <;> simp only [bagElemOf, reduceCtorEq] at h
  · cases h; rfl
  · simp only [erase] at he; exact absurd he (erase_ne_ref0 _)

/-- The kinds that a datatype `s` with type parameters has at the type arguments `ts`: those of these, and
of the bags in its values that depend on them. -/
def argKinds (K : EncCfg) (s : Id) (ts : List Ty) : List Kind := kindsOf K ts ++ K.inner s (erase_all ts)

mutual
/-- The kinds of types depend only on the bags, the kinds of type parameters and the sorts with
type arguments of the configuration. -/
theorem kindOf_congr {K K' : EncCfg} (hb : K.bag = K'.bag) (ht : K.tparam = K'.tparam)
    (hg : K.gen = K'.gen) (hn : K.inner = K'.inner) : ∀ t, kindOf K t = kindOf K' t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => rfl
  | .TypeParameter _ => by simp only [kindOf, ht]
  | .TupleType ts => by simp only [kindOf, kindsOf_congr hb ht hg hn ts]
  | .SetType t => by simp only [kindOf, kindOf_congr hb ht hg hn t]
  | .BagType _ => by simp only [kindOf, hb]
  | .MapType k v => by simp only [kindOf, kindOf_congr hb ht hg hn k, kindOf_congr hb ht hg hn v]
  | .FunctionType ts t => by simp only [kindOf, kindsOf_congr hb ht hg hn ts, kindOf_congr hb ht hg hn t]
  | .ADTType _ ts => by simp only [kindOf, kindsOf_congr hb ht hg hn ts, hg, hn]
  | .RefinementType _ t _ => by simp only [kindOf, kindOf_congr hb ht hg hn t]
  | .PiType ps t => by simp only [kindOf, kindsOfP_congr hb ht hg hn ps, kindOf_congr hb ht hg hn t]
  | .SigmaType ps t => by simp only [kindOf, kindsOfP_congr hb ht hg hn ps, kindOf_congr hb ht hg hn t]
theorem kindsOf_congr {K K' : EncCfg} (hb : K.bag = K'.bag) (ht : K.tparam = K'.tparam)
    (hg : K.gen = K'.gen) (hn : K.inner = K'.inner) : ∀ ts, kindsOf K ts = kindsOf K' ts
  | [] => rfl
  | t :: ts => by simp only [kindsOf, kindOf_congr hb ht hg hn t, kindsOf_congr hb ht hg hn ts]
theorem kindsOfP_congr {K K' : EncCfg} (hb : K.bag = K'.bag) (ht : K.tparam = K'.tparam)
    (hg : K.gen = K'.gen) (hn : K.inner = K'.inner) : ∀ ps, kindsOfP K ps = kindsOfP K' ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [kindsOfP, kindOf_congr hb ht hg hn t, kindsOfP_congr hb ht hg hn ps]
end

mutual
/-- Whether a subexpression satisfies `p`, or a type that a subexpression is annotated with `q`.
The predicates of refinements are not read. -/
def anyE (p : Expr → Bool) (q : Ty → Bool) (e : Expr) : Bool :=
  p e || match e with
  | .Assume a0 a1 => anyE p q a0 || anyE p q a1
  | .Variable _ => false
  | .Let _ a1 a2 => anyE p q a1 || anyE p q a2
  | .Application a0 a1 => anyE p q a0 || anyL p q a1
  | .Lambda a0 a1 => (param_types a0).any q || anyE p q a1
  | .Forall a0 a1 => (param_types a0).any q || anyE p q a1
  | .UninterpretedCall _ a1 a2 => a1.any q || anyL p q a2
  | .Error => false
  | .FunctionInvocation _ a1 a2 => a1.any q || anyL p q a2
  | .IfExpr a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .CharLiteral _ => false
  | .BVLiteral _ _ _ => false
  | .IntegerLiteral _ => false
  | .FractionLiteral _ _ => false
  | .FPLiteral _ _ _ => false
  | .BooleanLiteral _ => false
  | .StringLiteral _ => false
  | .UnitLiteral => false
  | .RoundNearestTiesToEven => false
  | .RoundNearestTiesToAway => false
  | .RoundTowardPositive => false
  | .RoundTowardNegative => false
  | .RoundTowardZero => false
  | .ADT _ a1 a2 => a1.any q || anyL p q a2
  | .IsConstructor a0 _ => anyE p q a0
  | .ADTSelector a0 _ => anyE p q a0
  | .Equals a0 a1 => anyE p q a0 || anyE p q a1
  | .And a0 => anyL p q a0
  | .Or a0 => anyL p q a0
  | .Implies a0 a1 => anyE p q a0 || anyE p q a1
  | .Not a0 => anyE p q a0
  | .StringConcat a0 a1 => anyE p q a0 || anyE p q a1
  | .SubString a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .StringLength a0 => anyE p q a0
  | .Plus a0 a1 => anyE p q a0 || anyE p q a1
  | .Minus a0 a1 => anyE p q a0 || anyE p q a1
  | .UMinus a0 => anyE p q a0
  | .Times a0 a1 => anyE p q a0 || anyE p q a1
  | .Division a0 a1 => anyE p q a0 || anyE p q a1
  | .Remainder a0 a1 => anyE p q a0 || anyE p q a1
  | .Modulo a0 a1 => anyE p q a0 || anyE p q a1
  | .LessThan a0 a1 => anyE p q a0 || anyE p q a1
  | .GreaterThan a0 a1 => anyE p q a0 || anyE p q a1
  | .LessEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .GreaterEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .BVNot a0 => anyE p q a0
  | .BVAnd a0 a1 => anyE p q a0 || anyE p q a1
  | .BVOr a0 a1 => anyE p q a0 || anyE p q a1
  | .BVXor a0 a1 => anyE p q a0 || anyE p q a1
  | .BVShiftLeft a0 a1 => anyE p q a0 || anyE p q a1
  | .BVAShiftRight a0 a1 => anyE p q a0 || anyE p q a1
  | .BVLShiftRight a0 a1 => anyE p q a0 || anyE p q a1
  | .BVNarrowingCast a0 _ => anyE p q a0
  | .BVWideningCast a0 _ => anyE p q a0
  | .BVUnsignedToSigned a0 => anyE p q a0
  | .BVSignedToUnsigned a0 => anyE p q a0
  | .BVToInt a0 => anyE p q a0
  | .IntToBV _ _ a2 => anyE p q a2
  | .FPEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .FPAdd a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .FPSub a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .FPUMinus a0 => anyE p q a0
  | .FPFMA a0 a1 a2 a3 => anyE p q a0 || anyE p q a1 || anyE p q a2 || anyE p q a3
  | .FPMul a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .FPDiv a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .FPAbs a0 => anyE p q a0
  | .FPMax a0 a1 => anyE p q a0 || anyE p q a1
  | .FPMin a0 a1 => anyE p q a0 || anyE p q a1
  | .FPRound a0 a1 => anyE p q a0 || anyE p q a1
  | .Sqrt a0 a1 => anyE p q a0 || anyE p q a1
  | .FPCast _ _ a2 a3 => anyE p q a2 || anyE p q a3
  | .FPFromBinary _ _ a2 => anyE p q a2
  | .FPToBV _ _ a2 a3 => anyE p q a2 || anyE p q a3
  | .FPToReal a0 => anyE p q a0
  | .FPLessThan a0 a1 => anyE p q a0 || anyE p q a1
  | .FPGreaterThan a0 a1 => anyE p q a0 || anyE p q a1
  | .FPLessEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .FPGreaterEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .FPIsZero a0 => anyE p q a0
  | .FPIsInfinite a0 => anyE p q a0
  | .FPIsNaN a0 => anyE p q a0
  | .FPIsNegative a0 => anyE p q a0
  | .FPIsPositive a0 => anyE p q a0
  | .FPIsNormal a0 => anyE p q a0
  | .FPIsSubnormal a0 => anyE p q a0
  | .Tuple a0 => anyL p q a0
  | .TupleSelect a0 _ => anyE p q a0
  | .FiniteSet a0 a1 => anyL p q a0 || q a1
  | .SetAdd a0 a1 => anyE p q a0 || anyE p q a1
  | .ElementOfSet a0 a1 => anyE p q a0 || anyE p q a1
  | .SubsetOf a0 a1 => anyE p q a0 || anyE p q a1
  | .SetIntersection a0 a1 => anyE p q a0 || anyE p q a1
  | .SetUnion a0 a1 => anyE p q a0 || anyE p q a1
  | .SetDifference a0 a1 => anyE p q a0 || anyE p q a1
  | .FiniteBag a0 a1 => anyPairs p q a0 || q a1
  | .BagAdd a0 a1 => anyE p q a0 || anyE p q a1
  | .MultiplicityInBag a0 a1 => anyE p q a0 || anyE p q a1
  | .BagIntersection a0 a1 => anyE p q a0 || anyE p q a1
  | .BagUnion a0 a1 => anyE p q a0 || anyE p q a1
  | .BagDifference a0 a1 => anyE p q a0 || anyE p q a1
  | .FiniteMap a0 a1 a2 a3 => anyPairs p q a0 || anyE p q a1 || q a2 || q a3
  | .MapApply a0 a1 => anyE p q a0 || anyE p q a1
  | .MapUpdated a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .MapMerge a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .PropAnd a0 => anyL p q a0
  | .PropOr a0 => anyL p q a0
  | .PropImplies a0 a1 => anyE p q a0 || anyE p q a1
  | .PropNot a0 => anyE p q a0
  | .PropEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .PropIf a0 a1 a2 => anyE p q a0 || anyE p q a1 || anyE p q a2
  | .PropAssume a0 a1 => anyE p q a0 || anyE p q a1
  | .ExtEquals a0 a1 => anyE p q a0 || anyE p q a1
  | .ExtElementOfSet a0 a1 => anyE p q a0 || anyE p q a1
  | .ExtSubsetOf a0 a1 => anyE p q a0 || anyE p q a1
def anyL (p : Expr → Bool) (q : Ty → Bool) : List Expr → Bool
  | [] => false
  | e :: es => anyE p q e || anyL p q es
def anyPairs (p : Expr → Bool) (q : Ty → Bool) : List ExprPair → Bool
  | [] => false
  | .ExprPair a b :: es => anyE p q a || anyE p q b || anyPairs p q es
end

/-- The expressions that `enc_encodes` doesn't cover: the propositions, lambdas over parameters that
the encoder doesn't take, and calls of functions and of uninterpreted functions that it doesn't take
(`EncCfg.callOk`, `EncCfg.ucallOk`), and maps with keys of other types than those of `EncCfg.keyOk`. -/
def gapE (K : EncCfg) : Expr → Bool
  | .Lambda ps _ => !(param_types ps).all K.paramOk
  | .FunctionInvocation g tps _ => !K.callOk g tps
  | .UninterpretedCall f tps _ => !K.ucallOk f tps
  | .FiniteMap _ _ kt _ => !K.keyOk kt
  | .Forall ps _ => !(K.quant && (param_types ps).all K.qParamOk)
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _ => !K.quant
  | .PropAssume _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | _ => false

/-- The expression has none of the constructs that `enc_encodes` doesn't cover, and its types
don't mention the datatype of the encoder. -/
def gapFree (N : Names) (K : EncCfg) (e : Expr) : Bool := !anyE (gapE K) (fun t => !noBag N t) e

/-- The expression has no subexpression of `p` where it has none at all. -/
theorem gapE_of_anyE {p : Expr → Bool} {q : Ty → Bool} {e : Expr} (h : anyE p q e = false) : p e = false := by
  cases e <;> simp_all [anyE]

/-- The expressions that `gapE` leaves are no propositions. -/
theorem propForm_of_gapE {K : EncCfg} (hq : K.quant = false) {e : Expr} (h : gapE K e = false) :
    Inox.FMono.propForm e = false := by
  cases e <;> simp_all [gapE, Inox.FMono.propForm]

/-- The tree of a bag, as the encoder reads the operand of an operation: its field `tree`, which
keeps the free variables of the operand. -/
def treeOf (N : Names) (e : Expr) : Expr := .ADTSelector e N.tree

/-- The tree of a bag of one element `e'` of multiplicity `m'`, at the type `A`. -/
def singleTree (N : Names) (A : Ty) (e' m' : Expr) : Expr :=
  .ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
    (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [],
      .IfExpr (.GreaterThan m' (.IntegerLiteral 0)) (.ADT N.elem [A] [e', m'])
        (.ADT N.leaf [A] [])])]

/-- The encoding of a bag of one element, of the encoding `e'` and the multiplicity `m`, encoded
as `m'`: a positive literal gives the element directly, any other multiplicity binds the element
to a variable before it tests the multiplicity. -/
def encSingle (N : Names) (K : EncCfg) (A : Ty) (m e' m' : Expr) : Expr :=
  match m with
  | .IntegerLiteral n =>
    if 0 < n then
      .ADT N.wrap [A] [.IfExpr (.BooleanLiteral false) (.ADT N.leaf [A] [])
        (.ADT N.node [A] [.IntegerLiteral 0, .ADT N.leaf [A] [], .ADT N.elem [A] [e', .IntegerLiteral n]])]
    else
      .Let (K.fresh (.IntegerLiteral n)) e' (singleTree N A (.Variable (K.fresh (.IntegerLiteral n)))
        (.IntegerLiteral n))
  | _ => .Let (K.fresh m') e' (singleTree N A (.Variable (K.fresh m')) m')

/-- The encoding of a bag `acc` with one more element, of the encoding `e'` and the encoded
multiplicity `m'`, which set the multiplicity of the element in the tree of `acc` (`setTree`). -/
def snocStep (N : Names) (K : EncCfg) (A : Ty) (acc e' m' : Expr) : Expr :=
  .Let (K.fresh (.Tuple [e', m'])) acc
    (.Let (K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m'])) e'
      (.Let (K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])),
          .Variable (K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']))])) m'
        (setTree N A (K.fresh (.Tuple [e', m'])) (K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']))
          (K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])),
            .Variable (K.fresh (.Tuple [.Variable (K.fresh (.Tuple [e', m'])), m']))])))))

/-- `snocStep` for each of the encoded elements in turn. -/
def snocs (N : Names) (K : EncCfg) (A : Ty) : Expr → List ExprPair → Expr
  | acc, [] => acc
  | acc, .ExprPair e' m' :: qs => snocs N K A (snocStep N K A acc e' m') qs

/-- The components `cs` of a tuple, where those of an element type `some A` are given to `drop` at the type `A`. -/
def dropComps (drop : Id) : List Expr → List (Option Ty) → List Expr
  | c :: cs, T :: Ts => (match T with
      | some A => .UninterpretedCall drop [A] [c]
      | none => c) :: dropComps drop cs Ts
  | cs, [] => cs
  | [], _ :: _ => []

/-- The encoding `e'` of the body `b` of a lambda that gives tuples, rebuilt with the keys of multiplicity 0 dropped
from the bags of the components whose types of elements `Ts` has: component by component where the body is a tuple,
and by rebuilding the tuple that the encoding gives (`rebuildTuple`) otherwise. -/
def tupleBody (drop : Id) (Ts : List (Option Ty)) (b e' : Expr) : Expr :=
  match b, e' with
  | .Tuple _, .Tuple cs => .Tuple (dropComps drop cs Ts)
  | _, _ => rebuildTuple drop Ts e'

section Enc
variable (N : Names) (K : EncCfg) (P : Program) (gt : List Inst) (sub : List Param)

/-- The type of the elements of the bag `b`, as the encoder gives it to the trees. -/
noncomputable def bagElemTy (ctx : List Param) (b : Expr) : Ty :=
  match type_of P gt sub ctx b with
  | some (.BagType t) => K.elemTy t
  | _ => .IntegerType

/-- The type arguments of the encoder's function of merges at a merge of the map `m`: the
encodings of the types of its keys and of its values. -/
noncomputable def mergeTys (ctx : List Param) (m : Expr) : List Ty :=
  match type_of P gt sub ctx m with
  | some (.MapType k v) => [encTy N (erase k), encTy N (erase v)]
  | _ => []

mutual
/-- What the encoder makes of an expression in the context `ctx` of the types of its variables. -/
noncomputable def enc (ctx : List Param) : Expr → Expr
  | .Let y v b => .Let y (enc ctx v) (enc (match type_of P gt sub ctx v with
      | some t => .Param y t :: ctx
      | none => ctx) b)
  | .Lambda ps b => .Lambda (encParams N ps)
    (match type_of P gt sub (append_params (zip_params (param_ids ps)
        (erase_all (subst_types sub (param_types ps)))) ctx) b with
      | some (.BagType t) => match K.drop with
        | some d => if K.dropTys (encTy N (K.elemTy t)) && noBag N (K.elemTy t) then
            .UninterpretedCall d [encTy N (K.elemTy t)] [enc (append_params (zip_params (param_ids ps)
              (erase_all (subst_types sub (param_types ps)))) ctx) b]
          else enc (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) b
        | none => enc (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) b
      | some (.TupleType us) => match K.drop with
        | some d => if dropTuple N K.dropTys (us.map K.elemTy) then
            tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b (enc (append_params (zip_params (param_ids ps)
              (erase_all (subst_types sub (param_types ps)))) ctx) b)
          else enc (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) b
        | none => enc (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) b
      | _ => enc (append_params (zip_params (param_ids ps)
          (erase_all (subst_types sub (param_types ps)))) ctx) b)
  | .FiniteBag [] base => .ADT N.wrap [encTy N (K.elemTy base)] [.ADT N.leaf [encTy N (K.elemTy base)] []]
  | .FiniteBag [.ExprPair e m] base =>
    encSingle N K (encTy N (K.elemTy base)) m (enc ctx e) (enc ctx m)
  | .FiniteBag (.ExprPair e m :: q :: qs) base =>
    snocs N K (encTy N (K.elemTy base))
      (encSingle N K (encTy N (K.elemTy base)) m (enc ctx e) (enc ctx m)) (encPairs ctx (q :: qs))
  | .BagAdd b e =>
    .ADT N.wrap [encTy N (bagElemTy K P gt sub ctx b)] [.ADT N.node [encTy N (bagElemTy K P gt sub ctx b)]
      [.IntegerLiteral 0, treeOf N (enc ctx b),
        .ADT N.elem [encTy N (bagElemTy K P gt sub ctx b)] [enc ctx e, .IntegerLiteral 1]]]
  | .MultiplicityInBag e b =>
    .FunctionInvocation N.get [encTy N (bagElemTy K P gt sub ctx b)] [enc ctx e, treeOf N (enc ctx b)]
  | .BagUnion a b =>
    .ADT N.wrap [encTy N (bagElemTy K P gt sub ctx a)] [.ADT N.node [encTy N (bagElemTy K P gt sub ctx a)]
      [.IntegerLiteral 0, treeOf N (enc ctx a), treeOf N (enc ctx b)]]
  | .BagDifference a b =>
    .ADT N.wrap [encTy N (bagElemTy K P gt sub ctx a)] [.ADT N.node [encTy N (bagElemTy K P gt sub ctx a)]
      [.IntegerLiteral 1, treeOf N (enc ctx a), treeOf N (enc ctx b)]]
  | .BagIntersection a b =>
    .ADT N.wrap [encTy N (bagElemTy K P gt sub ctx a)] [.ADT N.node [encTy N (bagElemTy K P gt sub ctx a)]
      [.IntegerLiteral 2, treeOf N (enc ctx a), treeOf N (enc ctx b)]]
  | .Assume a0 a1 => .Assume (enc ctx a0) (enc ctx a1)
  | .Variable a0 => .Variable a0
  | .Application a0 a1 => .Application (enc ctx a0) (encL ctx a1)
  | .Forall a0 a1 => .Forall (encParams N a0) (enc (append_params (zip_params (param_ids a0)
      (erase_all (subst_types sub (param_types a0)))) ctx) a1)
  | .UninterpretedCall a0 a1 a2 => .UninterpretedCall a0 (encTys N a1) (encL ctx a2)
  | .Error => .Error
  | .FunctionInvocation a0 a1 a2 => .FunctionInvocation a0 (encTys N a1) (encL ctx a2)
  | .IfExpr a0 a1 a2 => .IfExpr (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .CharLiteral a0 => .CharLiteral a0
  | .BVLiteral a0 a1 a2 => .BVLiteral a0 a1 a2
  | .IntegerLiteral a0 => .IntegerLiteral a0
  | .FractionLiteral a0 a1 => .FractionLiteral a0 a1
  | .FPLiteral a0 a1 a2 => .FPLiteral a0 a1 a2
  | .BooleanLiteral a0 => .BooleanLiteral a0
  | .StringLiteral a0 => .StringLiteral a0
  | .UnitLiteral => .UnitLiteral
  | .RoundNearestTiesToEven => .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => .RoundNearestTiesToAway
  | .RoundTowardPositive => .RoundTowardPositive
  | .RoundTowardNegative => .RoundTowardNegative
  | .RoundTowardZero => .RoundTowardZero
  | .ADT a0 a1 a2 => .ADT a0 (encTys N a1) (encL ctx a2)
  | .IsConstructor a0 a1 => .IsConstructor (enc ctx a0) a1
  | .ADTSelector a0 a1 => .ADTSelector (enc ctx a0) a1
  | .Equals a0 a1 => .Equals (enc ctx a0) (enc ctx a1)
  | .And a0 => .And (encL ctx a0)
  | .Or a0 => .Or (encL ctx a0)
  | .Implies a0 a1 => .Implies (enc ctx a0) (enc ctx a1)
  | .Not a0 => .Not (enc ctx a0)
  | .StringConcat a0 a1 => .StringConcat (enc ctx a0) (enc ctx a1)
  | .SubString a0 a1 a2 => .SubString (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .StringLength a0 => .StringLength (enc ctx a0)
  | .Plus a0 a1 => .Plus (enc ctx a0) (enc ctx a1)
  | .Minus a0 a1 => .Minus (enc ctx a0) (enc ctx a1)
  | .UMinus a0 => .UMinus (enc ctx a0)
  | .Times a0 a1 => .Times (enc ctx a0) (enc ctx a1)
  | .Division a0 a1 => .Division (enc ctx a0) (enc ctx a1)
  | .Remainder a0 a1 => .Remainder (enc ctx a0) (enc ctx a1)
  | .Modulo a0 a1 => .Modulo (enc ctx a0) (enc ctx a1)
  | .LessThan a0 a1 => .LessThan (enc ctx a0) (enc ctx a1)
  | .GreaterThan a0 a1 => .GreaterThan (enc ctx a0) (enc ctx a1)
  | .LessEquals a0 a1 => .LessEquals (enc ctx a0) (enc ctx a1)
  | .GreaterEquals a0 a1 => .GreaterEquals (enc ctx a0) (enc ctx a1)
  | .BVNot a0 => .BVNot (enc ctx a0)
  | .BVAnd a0 a1 => .BVAnd (enc ctx a0) (enc ctx a1)
  | .BVOr a0 a1 => .BVOr (enc ctx a0) (enc ctx a1)
  | .BVXor a0 a1 => .BVXor (enc ctx a0) (enc ctx a1)
  | .BVShiftLeft a0 a1 => .BVShiftLeft (enc ctx a0) (enc ctx a1)
  | .BVAShiftRight a0 a1 => .BVAShiftRight (enc ctx a0) (enc ctx a1)
  | .BVLShiftRight a0 a1 => .BVLShiftRight (enc ctx a0) (enc ctx a1)
  | .BVNarrowingCast a0 a1 => .BVNarrowingCast (enc ctx a0) a1
  | .BVWideningCast a0 a1 => .BVWideningCast (enc ctx a0) a1
  | .BVUnsignedToSigned a0 => .BVUnsignedToSigned (enc ctx a0)
  | .BVSignedToUnsigned a0 => .BVSignedToUnsigned (enc ctx a0)
  | .BVToInt a0 => .BVToInt (enc ctx a0)
  | .IntToBV a0 a1 a2 => .IntToBV a0 a1 (enc ctx a2)
  | .FPEquals a0 a1 => .FPEquals (enc ctx a0) (enc ctx a1)
  | .FPAdd a0 a1 a2 => .FPAdd (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .FPSub a0 a1 a2 => .FPSub (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .FPUMinus a0 => .FPUMinus (enc ctx a0)
  | .FPFMA a0 a1 a2 a3 => .FPFMA (enc ctx a0) (enc ctx a1) (enc ctx a2) (enc ctx a3)
  | .FPMul a0 a1 a2 => .FPMul (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .FPDiv a0 a1 a2 => .FPDiv (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .FPAbs a0 => .FPAbs (enc ctx a0)
  | .FPMax a0 a1 => .FPMax (enc ctx a0) (enc ctx a1)
  | .FPMin a0 a1 => .FPMin (enc ctx a0) (enc ctx a1)
  | .FPRound a0 a1 => .FPRound (enc ctx a0) (enc ctx a1)
  | .Sqrt a0 a1 => .Sqrt (enc ctx a0) (enc ctx a1)
  | .FPCast a0 a1 a2 a3 => .FPCast a0 a1 (enc ctx a2) (enc ctx a3)
  | .FPFromBinary a0 a1 a2 => .FPFromBinary a0 a1 (enc ctx a2)
  | .FPToBV a0 a1 a2 a3 => .FPToBV a0 a1 (enc ctx a2) (enc ctx a3)
  | .FPToReal a0 => .FPToReal (enc ctx a0)
  | .FPLessThan a0 a1 => .FPLessThan (enc ctx a0) (enc ctx a1)
  | .FPGreaterThan a0 a1 => .FPGreaterThan (enc ctx a0) (enc ctx a1)
  | .FPLessEquals a0 a1 => .FPLessEquals (enc ctx a0) (enc ctx a1)
  | .FPGreaterEquals a0 a1 => .FPGreaterEquals (enc ctx a0) (enc ctx a1)
  | .FPIsZero a0 => .FPIsZero (enc ctx a0)
  | .FPIsInfinite a0 => .FPIsInfinite (enc ctx a0)
  | .FPIsNaN a0 => .FPIsNaN (enc ctx a0)
  | .FPIsNegative a0 => .FPIsNegative (enc ctx a0)
  | .FPIsPositive a0 => .FPIsPositive (enc ctx a0)
  | .FPIsNormal a0 => .FPIsNormal (enc ctx a0)
  | .FPIsSubnormal a0 => .FPIsSubnormal (enc ctx a0)
  | .Tuple a0 => .Tuple (encL ctx a0)
  | .TupleSelect a0 a1 => .TupleSelect (enc ctx a0) a1
  | .FiniteSet a0 a1 => .FiniteSet (encL ctx a0) (encTy N a1)
  | .SetAdd a0 a1 => .SetAdd (enc ctx a0) (enc ctx a1)
  | .ElementOfSet a0 a1 => .ElementOfSet (enc ctx a0) (enc ctx a1)
  | .SubsetOf a0 a1 => .SubsetOf (enc ctx a0) (enc ctx a1)
  | .SetIntersection a0 a1 => .SetIntersection (enc ctx a0) (enc ctx a1)
  | .SetUnion a0 a1 => .SetUnion (enc ctx a0) (enc ctx a1)
  | .SetDifference a0 a1 => .SetDifference (enc ctx a0) (enc ctx a1)
  | .FiniteMap a0 a1 a2 a3 => .FiniteMap (encPairs ctx a0) (enc ctx a1) (encTy N a2) (encTy N a3)
  | .MapApply a0 a1 => .MapApply (enc ctx a0) (enc ctx a1)
  | .MapUpdated a0 a1 a2 => .MapUpdated (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .MapMerge a0 a1 a2 => match K.merge with
    | some f => .FunctionInvocation f (mergeTys N P gt sub ctx a1) [enc ctx a0, enc ctx a1, enc ctx a2]
    | none => .MapMerge (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .PropAnd a0 => .PropAnd (encL ctx a0)
  | .PropOr a0 => .PropOr (encL ctx a0)
  | .PropImplies a0 a1 => .PropImplies (enc ctx a0) (enc ctx a1)
  | .PropNot a0 => .PropNot (enc ctx a0)
  | .PropEquals a0 a1 => .PropEquals (enc ctx a0) (enc ctx a1)
  | .PropIf a0 a1 a2 => .PropIf (enc ctx a0) (enc ctx a1) (enc ctx a2)
  | .PropAssume a0 a1 => .PropAssume (enc ctx a0) (enc ctx a1)
  | .ExtEquals a0 a1 => .ExtEquals (enc ctx a0) (enc ctx a1)
  | .ExtElementOfSet a0 a1 => .ExtElementOfSet (enc ctx a0) (enc ctx a1)
  | .ExtSubsetOf a0 a1 => .ExtSubsetOf (enc ctx a0) (enc ctx a1)
noncomputable def encL (ctx : List Param) : List Expr → List Expr
  | [] => []
  | e :: es => enc ctx e :: encL ctx es
noncomputable def encPairs (ctx : List Param) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: es => .ExprPair (enc ctx a) (enc ctx b) :: encPairs ctx es
end

/-- What the encoder makes of the body `b` of a lambda, in the context `ctx` of the body: where the
body gives bags whose encodings drop their keys of multiplicity 0 (`EncCfg.drop`, at the types of `EncCfg.dropTys`), the call of that
function on its encoding. -/
noncomputable def encLamBody (ctx : List Param) (b : Expr) : Expr :=
  match type_of P gt sub ctx b with
  | some (.BagType t) => match K.drop with
    | some d => if K.dropTys (encTy N (K.elemTy t)) && noBag N (K.elemTy t) then
        .UninterpretedCall d [encTy N (K.elemTy t)] [enc N K P gt sub ctx b]
      else enc N K P gt sub ctx b
    | none => enc N K P gt sub ctx b
  | some (.TupleType us) => match K.drop with
    | some d => if dropTuple N K.dropTys (us.map K.elemTy) then
        tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b (enc N K P gt sub ctx b)
      else enc N K P gt sub ctx b
    | none => enc N K P gt sub ctx b
  | _ => enc N K P gt sub ctx b

theorem enc_lambda (ctx : List Param) (ps : List Param) (b : Expr) :
    enc N K P gt sub ctx (.Lambda ps b) = .Lambda (encParams N ps) (encLamBody N K P gt sub (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b) := by
  simp only [enc, encLamBody]

/-- The encoding of a body is that of the body, a call of the function that drops keys on it, or the tuple that it
gives rebuilt with the keys dropped from the bags of some components (`tupleBody`). -/
theorem encLamBody_cases (ctx : List Param) (b : Expr) :
    encLamBody N K P gt sub ctx b = enc N K P gt sub ctx b ∨
      (∃ t d, type_of P gt sub ctx b = some (.BagType t) ∧ K.drop = some d ∧
        K.dropTys (encTy N (K.elemTy t)) = true ∧
        encLamBody N K P gt sub ctx b = .UninterpretedCall d [encTy N (K.elemTy t)] [enc N K P gt sub ctx b]) ∨
      ∃ us d, type_of P gt sub ctx b = some (.TupleType us) ∧ K.drop = some d ∧
        dropTuple N K.dropTys (us.map K.elemTy) = true ∧
        encLamBody N K P gt sub ctx b =
          tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b (enc N K P gt sub ctx b) := by
  unfold encLamBody
  split
  · rename_i t ht
    split
    · rename_i d hd
      split
      · rename_i hT; exact .inr (.inl ⟨t, d, ht, hd, (Bool.and_eq_true _ _ ▸ hT).1, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · rename_i us ht
    split
    · rename_i d hd
      split
      · rename_i hT; exact .inr (.inr ⟨us, d, ht, hd, hT, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- `encLamBody_cases`, where the encoder drops keys only at types of elements without the datatype of the encoder. -/
theorem encLamBody_cases_nb (ctx : List Param) (b : Expr) :
    encLamBody N K P gt sub ctx b = enc N K P gt sub ctx b ∨
      (∃ t d, type_of P gt sub ctx b = some (.BagType t) ∧ K.drop = some d ∧
        K.dropTys (encTy N (K.elemTy t)) = true ∧ noBag N (K.elemTy t) = true ∧
        encLamBody N K P gt sub ctx b = .UninterpretedCall d [encTy N (K.elemTy t)] [enc N K P gt sub ctx b]) ∨
      ∃ us d, type_of P gt sub ctx b = some (.TupleType us) ∧ K.drop = some d ∧
        dropTuple N K.dropTys (us.map K.elemTy) = true ∧
        encLamBody N K P gt sub ctx b =
          tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b (enc N K P gt sub ctx b) := by
  unfold encLamBody
  split
  · rename_i t ht
    split
    · rename_i d hd
      split
      · rename_i hT
        rw [Bool.and_eq_true] at hT
        exact .inr (.inl ⟨t, d, ht, hd, hT.1, hT.2, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · rename_i us ht
    split
    · rename_i d hd
      split
      · rename_i hT; exact .inr (.inr ⟨us, d, ht, hd, hT, rfl⟩)
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- Without functions that drop keys, the encoding of a body is that of the expression. -/
theorem encLamBody_of_none (hK : K.drop = none) (ctx : List Param) (b : Expr) :
    encLamBody N K P gt sub ctx b = enc N K P gt sub ctx b := by
  rcases encLamBody_cases N K P gt sub ctx b with h | ⟨t, d, -, hd, -, -⟩ | ⟨us, d, -, hd, -, -⟩
  · exact h
  · simp [hK] at hd
  · simp [hK] at hd

theorem encL_length (ctx : List Param) : ∀ es : List Expr, (encL N K P gt sub ctx es).length = es.length
  | [] => rfl
  | _ :: es => by simp only [encL, List.length_cons, encL_length ctx es]

/-- A rebuilt body of a lambda that gives tuples is the tuple of the encoded components, some given to the function
that drops keys, where the body is a tuple, or the rebuilding of its encoding. -/
theorem tupleBody_cases (ctx : List Param) (d : Id) (Ts : List (Option Ty)) (b : Expr) :
    (∃ es, b = .Tuple es ∧
      tupleBody d Ts b (enc N K P gt sub ctx b) = .Tuple (dropComps d (encL N K P gt sub ctx es) Ts)) ∨
    ((∀ es, b ≠ .Tuple es) ∧ tupleBody d Ts b (enc N K P gt sub ctx b) = rebuildTuple d Ts (enc N K P gt sub ctx b)) := by
  by_cases hb : ∃ es, b = .Tuple es
  · obtain ⟨es, rfl⟩ := hb
    exact .inl ⟨es, rfl, by simp only [enc, tupleBody]⟩
  · refine .inr ⟨fun es h => hb ⟨es, h⟩, ?_⟩
    unfold tupleBody
    split
    · rename_i es _ _; exact absurd ⟨es, rfl⟩ hb
    · rfl

end Enc

theorem anyL_dropComps {p : Expr → Bool} {q : Ty → Bool} {d : Id}
    (hpU : ∀ A c, p (.UninterpretedCall d [A] [c]) = false) :
    ∀ {cs : List Expr} {Ts : List (Option Ty)}, (∀ A, some A ∈ Ts → q A = false) → anyL p q cs = false →
    anyL p q (dropComps d cs Ts) = false
  | [], [], _, h | [], _ :: _, _, h | _ :: _, [], _, h => by
    exact h
  | c :: cs, T :: Ts, hq, h => by
    simp only [anyL, Bool.or_eq_false_iff] at h
    simp only [dropComps, anyL, Bool.or_eq_false_iff]
    refine ⟨?_, anyL_dropComps hpU (fun A hA => hq A (List.mem_cons_of_mem _ hA)) h.2⟩
    cases T with
    | none => exact h.1
    | some A => simp [anyE, anyL, hpU, hq A List.mem_cons_self, h.1]

theorem anyL_rebuildComps {p : Expr → Bool} {q : Ty → Bool} {d : Id} {e : Expr}
    (hpU : ∀ A c, p (.UninterpretedCall d [A] [c]) = false) (hpS : ∀ t i, p (.TupleSelect t i) = false)
    (he : anyE p q e = false) :
    ∀ (j : Int) {Ts : List (Option Ty)}, (∀ A, some A ∈ Ts → q A = false) → anyL p q (rebuildComps d e j Ts) = false
  | _, [], _ => rfl
  | j, T :: Ts, hq => by
    simp only [rebuildComps, anyL, Bool.or_eq_false_iff]
    refine ⟨?_, anyL_rebuildComps hpU hpS he (j + 1) (fun A hA => hq A (List.mem_cons_of_mem _ hA))⟩
    cases T with
    | none => simp [anyE, hpS, he]
    | some A => simp [anyE, anyL, hpU, hpS, hq A List.mem_cons_self, he]

/-- `anyE` of a rebuilt body of a lambda that gives tuples is that of the encoding, where `p` takes no tuples, calls
of the function that drops keys and selections of components, and `q` none of the types of the rebuilt components. -/
theorem anyE_tupleBody {p : Expr → Bool} {q : Ty → Bool} {d : Id} {Ts : List (Option Ty)} {b e' : Expr}
    (hpT : ∀ es, p (.Tuple es) = false) (hpU : ∀ A c, p (.UninterpretedCall d [A] [c]) = false)
    (hpS : ∀ t i, p (.TupleSelect t i) = false) (hq : ∀ A, some A ∈ Ts → q A = false)
    (he : anyE p q e' = false) : anyE p q (tupleBody d Ts b e') = false := by
  unfold tupleBody
  split
  · rename_i cs
    simp only [anyE, hpT, Bool.false_or] at he ⊢
    exact anyL_dropComps hpU hq he
  · simp only [rebuildTuple, anyE, hpT, Bool.false_or]
    exact anyL_rebuildComps hpU hpS he 1 hq

theorem dropComps_dropComp {drop : Id} : ∀ {cs : List Expr} {Ts : List (Option Ty)}, cs.length = Ts.length →
    Pairs (DropComp drop) (dropComps drop cs Ts) Ts
  | [], [], _ => .nil
  | _ :: _, T :: _, h => .cons (by rintro A rfl; exact ⟨_, rfl⟩) (dropComps_dropComp (by simpa using h))

theorem type_of_list_len {P : Program} {gt : List Inst} {sub ctx : List Param} :
    ∀ {es : List Expr} {us : List Ty}, type_of_list P gt sub ctx es = some us → es.length = us.length
  | [], us, h => by simp only [type_of_list, Option.some.injEq] at h; subst h; rfl
  | e :: es, us, h => by
    simp only [type_of_list] at h
    split at h
    · split at h
      · rename_i ts hr; cases h; simp only [List.length_cons, type_of_list_len hr]
      · cases h
    · cases h

section Enc
variable (N : Names) (K : EncCfg) (P : Program) (gt : List Inst) (sub : List Param)

/-- **The encoding of the body of a lambda that gives tuples whose bags the encoder rebuilds** is a tuple whose
components at the types of elements of bags that it drops keys of are calls of the function that drops them. -/
theorem encLamBody_tuple {ctx : List Param} {b : Expr} {us : List Ty} {d : Id}
    (hT : type_of P gt sub ctx b = some (.TupleType us)) (hd : K.drop = some d)
    (hdt : dropTuple N K.dropTys (us.map K.elemTy) = true) :
    ∃ cs, encLamBody N K P gt sub ctx b = .Tuple cs ∧
      Pairs (DropComp d) cs ((us.map K.elemTy).map (rebuildT N K.dropTys)) := by
  have he : encLamBody N K P gt sub ctx b =
      tupleBody d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b (enc N K P gt sub ctx b) := by
    unfold encLamBody; simp only [hT, hd, hdt, ↓reduceIte]
  rw [he]
  rcases tupleBody_cases N K P gt sub ctx d ((us.map K.elemTy).map (rebuildT N K.dropTys)) b with
    ⟨es, rfl, h⟩ | ⟨-, h⟩ <;> rw [h]
  · refine ⟨_, rfl, dropComps_dropComp ?_⟩
    rcases P with ⟨fs, cs, ss, is, eqv, ft⟩
    simp only [type_of] at hT
    cases hl : type_of_list (.Program fs cs ss is eqv ft) gt sub ctx es with
    | none => rw [hl] at hT; cases hT
    | some ts =>
      rw [hl] at hT
      simp only [map_tuple_type, Option.some.injEq, Ty.TupleType.injEq] at hT
      subst hT
      simp only [encL_length, List.length_map, type_of_list_len hl]
  · exact ⟨_, rfl, rebuildComps_dropComp 1 _⟩

/-- A type at which the encoder rebuilds a component of a tuple of the type `u` is the encoding of the type that it
gives the elements of the bags of `u`. -/
theorem rebuildT_elem {N : Names} {K : EncCfg} {u A : Ty} (h : rebuildT N K.dropTys (K.elemTy u) = some A) :
    ∃ t, bagElemOf u = some t ∧ A = encTy N (K.elemTy t) ∧ K.dropTys (encTy N (K.elemTy t)) = true ∧
      noBag N (K.elemTy t) = true := by
  obtain ⟨A0, h0, rfl, hd, hn⟩ := rebuildT_some h
  obtain ⟨t, ht, rfl⟩ := K.elemBag u A0 h0
  exact ⟨t, ht, rfl, hd, hn⟩

/-- `rebuildT_elem` at a type of the list of types of elements of a tuple. -/
theorem rebuildTs_elem {N : Names} {K : EncCfg} {us : List Ty} {A : Ty}
    (h : some A ∈ (us.map K.elemTy).map (rebuildT N K.dropTys)) :
    ∃ u ∈ us, ∃ t, bagElemOf u = some t ∧ A = encTy N (K.elemTy t) ∧ K.dropTys (encTy N (K.elemTy t)) = true ∧
      noBag N (K.elemTy t) = true := by
  simp only [List.map_map, List.mem_map, Function.comp] at h
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, rebuildT_elem h⟩

/-- A tuple whose bags the encoder rebuilds has a component of a type of bags, possibly refined. -/
theorem dropTuple_bag {N : Names} {K : EncCfg} {us : List Ty} (h : dropTuple N K.dropTys (us.map K.elemTy) = true) :
    ∃ u ∈ us, ∃ t, bagElemOf u = some t := by
  simp only [dropTuple, Bool.and_eq_true, List.any_eq_true, List.mem_map] at h
  obtain ⟨⟨_, ⟨u, hu, rfl⟩, hs⟩, -⟩ := h
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨t, ht, -⟩ := rebuildT_elem hA
  exact ⟨u, hu, t, ht⟩

/-- The list of the types at which the encoder rebuilds the components of a tuple isn't empty. -/
theorem rebuildTs_ne {N : Names} {D : Ty → Bool} {ts : List Ty} (h : dropTuple N D ts = true) :
    ts.map (rebuildT N D) ≠ [] := by
  intro he
  simp only [List.map_eq_nil_iff] at he
  subst he
  simp [dropTuple] at h

/-- The elements of the operand `b` of an operation on bags pass `K.elemOk`. -/
noncomputable def bagOkAt (ctx : List Param) (b : Expr) : Bool :=
  match type_of P gt sub ctx b with
  | some (.BagType t) => K.elemOk t
  | _ => true

/-- An operand of a proposition has a truth that the encoding keeps: it is a Boolean, or a proposition by its
form (`Inox.FMono.propForm`), as `TruthKind` asks with `cl = true`. -/
noncomputable def truthOk (ctx : List Param) (a : Expr) : Bool :=
  match type_of P gt sub ctx a with
  | some .BooleanType => true
  | some .PropType => Inox.FMono.propForm a
  | _ => false

/-- `truthOk` of each operand. -/
noncomputable def truthsOk (ctx : List Param) : List Expr → Bool
  | [] => true
  | a :: es => truthOk P gt sub ctx a && truthsOk ctx es

mutual
/-- Whether the elements of the bags that the expression builds or reads, in the context `ctx`,
pass `K.elemOk`: the type of the elements of the operands of the operations on bags and the type
`base` of the literals, with the substitution `sub`. The rule of typing that asks the elements of
bags to have an equality (`bag_elem_type`) is to replace this check. -/
noncomputable def bagsOk (ctx : List Param) : Expr → Bool
  | .Let y v b => bagsOk ctx v && bagsOk (match type_of P gt sub ctx v with
      | some t => .Param y t :: ctx
      | none => ctx) b
  | .Lambda ps b => bagsOk (append_params (zip_params (param_ids ps)
      (erase_all (subst_types sub (param_types ps)))) ctx) b
  | .FiniteBag es base => K.elemOk (erase (subst_type sub base)) && bagsOkP ctx es
  | .BagAdd b e => bagOkAt K P gt sub ctx b && bagsOk ctx b && bagsOk ctx e
  | .MultiplicityInBag e b => bagOkAt K P gt sub ctx b && bagsOk ctx e && bagsOk ctx b
  | .BagUnion a b => bagOkAt K P gt sub ctx a && bagsOk ctx a && bagsOk ctx b
  | .BagDifference a b => bagOkAt K P gt sub ctx a && bagsOk ctx a && bagsOk ctx b
  | .BagIntersection a b => bagOkAt K P gt sub ctx a && bagsOk ctx a && bagsOk ctx b
  | .Assume a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Variable _ => true
  | .Application a0 a1 => bagsOk ctx a0 && bagsOkL ctx a1
  | .Forall ps a1 => truthOk P gt sub (append_params (zip_params (param_ids ps)
      (erase_all (subst_types sub (param_types ps)))) ctx) a1 && bagsOk (append_params (zip_params (param_ids ps)
      (erase_all (subst_types sub (param_types ps)))) ctx) a1
  | .UninterpretedCall _ _ a2 => bagsOkL ctx a2
  | .Error => true
  | .FunctionInvocation _ _ a2 => bagsOkL ctx a2
  | .IfExpr a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ _ a2 => bagsOkL ctx a2
  | .IsConstructor a0 _ => bagsOk ctx a0
  | .ADTSelector a0 _ => bagsOk ctx a0
  | .Equals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .And a0 => bagsOkL ctx a0
  | .Or a0 => bagsOkL ctx a0
  | .Implies a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Not a0 => bagsOk ctx a0
  | .StringConcat a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .SubString a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .StringLength a0 => bagsOk ctx a0
  | .Plus a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Minus a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .UMinus a0 => bagsOk ctx a0
  | .Times a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Division a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Remainder a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Modulo a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .LessThan a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .GreaterThan a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .LessEquals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .GreaterEquals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVNot a0 => bagsOk ctx a0
  | .BVAnd a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVOr a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVXor a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVShiftLeft a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVAShiftRight a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVLShiftRight a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .BVNarrowingCast a0 _ => bagsOk ctx a0
  | .BVWideningCast a0 _ => bagsOk ctx a0
  | .BVUnsignedToSigned a0 => bagsOk ctx a0
  | .BVSignedToUnsigned a0 => bagsOk ctx a0
  | .BVToInt a0 => bagsOk ctx a0
  | .IntToBV _ _ a2 => bagsOk ctx a2
  | .FPEquals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPAdd a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .FPSub a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .FPUMinus a0 => bagsOk ctx a0
  | .FPFMA a0 a1 a2 a3 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2 && bagsOk ctx a3
  | .FPMul a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .FPDiv a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .FPAbs a0 => bagsOk ctx a0
  | .FPMax a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPMin a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPRound a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .Sqrt a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPCast _ _ a2 a3 => bagsOk ctx a2 && bagsOk ctx a3
  | .FPFromBinary _ _ a2 => bagsOk ctx a2
  | .FPToBV _ _ a2 a3 => bagsOk ctx a2 && bagsOk ctx a3
  | .FPToReal a0 => bagsOk ctx a0
  | .FPLessThan a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPGreaterThan a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPLessEquals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPGreaterEquals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FPIsZero a0 => bagsOk ctx a0
  | .FPIsInfinite a0 => bagsOk ctx a0
  | .FPIsNaN a0 => bagsOk ctx a0
  | .FPIsNegative a0 => bagsOk ctx a0
  | .FPIsPositive a0 => bagsOk ctx a0
  | .FPIsNormal a0 => bagsOk ctx a0
  | .FPIsSubnormal a0 => bagsOk ctx a0
  | .Tuple a0 => bagsOkL ctx a0
  | .TupleSelect a0 _ => bagsOk ctx a0
  | .FiniteSet a0 _ => bagsOkL ctx a0
  | .SetAdd a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .ElementOfSet a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .SubsetOf a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .SetIntersection a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .SetUnion a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .SetDifference a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .FiniteMap a0 a1 _ _ => bagsOkP ctx a0 && bagsOk ctx a1
  | .MapApply a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .MapUpdated a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .MapMerge a0 a1 a2 => bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .PropAnd a0 => truthsOk P gt sub ctx a0 && bagsOkL ctx a0
  | .PropOr a0 => truthsOk P gt sub ctx a0 && bagsOkL ctx a0
  | .PropImplies a0 a1 => truthOk P gt sub ctx a0 && truthOk P gt sub ctx a1 && bagsOk ctx a0 && bagsOk ctx a1
  | .PropNot a0 => truthOk P gt sub ctx a0 && bagsOk ctx a0
  | .PropEquals a0 a1 => truthOk P gt sub ctx a0 && truthOk P gt sub ctx a1 && bagsOk ctx a0 && bagsOk ctx a1
  | .PropIf a0 a1 a2 => truthOk P gt sub ctx a0 && truthOk P gt sub ctx a1 && truthOk P gt sub ctx a2 &&
      bagsOk ctx a0 && bagsOk ctx a1 && bagsOk ctx a2
  | .PropAssume a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .ExtEquals a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .ExtElementOfSet a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
  | .ExtSubsetOf a0 a1 => bagsOk ctx a0 && bagsOk ctx a1
noncomputable def bagsOkL (ctx : List Param) : List Expr → Bool
  | [] => true
  | e :: es => bagsOk ctx e && bagsOkL ctx es
noncomputable def bagsOkP (ctx : List Param) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => bagsOk ctx a && bagsOk ctx b && bagsOkP ctx es
end

end Enc

/-! ## The free variables of encodings -/

mutual
theorem fvT_enc (N : Names) (x : Id) : ∀ t : Ty, occurs_free_type x (encTy N t) = occurs_free_type x t
  | .BagType t => by simp only [encTy, occurs_free_type, occurs_free_types, fvT_enc N x t, Bool.or_false]
  | .TupleType ts => by simp only [encTy, occurs_free_type, fvTs_enc N x ts]
  | .SetType t => by simp only [encTy, occurs_free_type, fvT_enc N x t]
  | .MapType k v => by simp only [encTy, occurs_free_type, fvT_enc N x k, fvT_enc N x v]
  | .FunctionType ts t => by simp only [encTy, occurs_free_type, fvTs_enc N x ts, fvT_enc N x t]
  | .ADTType _ ts => by simp only [encTy, occurs_free_type, fvTs_enc N x ts]
  | .RefinementType _ t _ => by simp only [encTy, occurs_free_type, fvT_enc N x t]
  | .PiType ps t => by
    simp only [encTy, occurs_free_type, fvPs_enc N x ps, fvT_enc N x t, param_ids_encParams]
  | .SigmaType ps t => by
    simp only [encTy, occurs_free_type, fvPs_enc N x ps, fvT_enc N x t, param_ids_encParams]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by simp [encTy]
theorem fvTs_enc (N : Names) (x : Id) : ∀ ts : List Ty,
    occurs_free_types x (encTys N ts) = occurs_free_types x ts
  | [] => by simp [encTys]
  | t :: ts => by simp only [encTys, occurs_free_types, fvT_enc N x t, fvTs_enc N x ts]
theorem fvPs_enc (N : Names) (x : Id) : ∀ ps : List Param,
    occurs_free_params x (encParams N ps) = occurs_free_params x ps
  | [] => by simp [encParams]
  | .Param y t :: ps => by simp only [encParams, occurs_free_params, fvT_enc N x t, fvPs_enc N x ps]
end

section Fv
variable (N : Names) (K : EncCfg) (P : Program) (gt : List Inst) (sub : List Param)

theorem fv_encSingle {N : Names} {K : EncCfg} {A : Ty} {m e' m' : Expr} {x : Id}
    (hA : occurs_free_type x A = false) (h : occurs_free x (encSingle N K A m e' m') = true) :
    occurs_free x e' = true ∨ occurs_free x m' = true := by
  unfold encSingle at h
  split at h
  · split at h <;> simp_all [occurs_free, occurs_free_exprs, occurs_free_types, singleTree]
  · simp only [occurs_free, occurs_free_exprs, occurs_free_types, singleTree, hA,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_false, Bool.false_or] at h
    grind

theorem fv_snocStep {N : Names} {K : EncCfg} {A : Ty} {acc e' m' : Expr} {x : Id}
    (hA : occurs_free_type x A = false) (h : occurs_free x (snocStep N K A acc e' m') = true) :
    occurs_free x acc = true ∨ occurs_free x e' = true ∨ occurs_free x m' = true := by
  simp only [snocStep, setTree, occurs_free, occurs_free_exprs, occurs_free_types, hA,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_false, Bool.false_or] at h
  grind

theorem fv_snocs {N : Names} {K : EncCfg} {A : Ty} {x : Id} (hA : occurs_free_type x A = false) :
    ∀ (l : List ExprPair) (acc : Expr), occurs_free x (snocs N K A acc l) = true →
      occurs_free x acc = true ∨ occurs_free_entries x l = true
  | [], acc, h => .inl h
  | .ExprPair e' m' :: l, acc, h => by
    rcases fv_snocs hA l _ h with h | h
    · rcases fv_snocStep hA h with h | h | h
      · exact .inl h
      · right; simp [occurs_free_entries, h]
      · right; simp [occurs_free_entries, h]
    · right; simp [occurs_free_entries, h]

/-- The free variables of what the encoder makes of an expression are of the expression, where
the types that the encoder gives the trees of bags have none (`hK`). -/
macro "fv_tac" : tactic => `(tactic| (
  intro h
  simp only [enc, encL, encPairs, occurs_free, occurs_free_exprs, occurs_free_entries,
    occurs_free_types, fvT_enc, fvTs_enc, fvPs_enc, param_ids_encParams, treeOf, singleTree, *,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_false, Bool.false_or] at h ⊢
  (first | grind | simp_all)))

theorem fv_mergeTys (ctx : List Param) (m : Expr) (x : Id) :
    occurs_free_types x (mergeTys N P gt sub ctx m) = false := by
  unfold mergeTys; split <;> simp [occurs_free_types, fvT_enc, Inox.Local.fv_erase]

variable {N K P gt sub} in
theorem fv_bagElemTy (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) (ctx : List Param) (b : Expr)
    (x : Id) : occurs_free_type x (bagElemTy K P gt sub ctx b) = false := by
  unfold bagElemTy; split
  · exact hK _ _
  · rfl

theorem fv_dropComps_of {x d : Id} : ∀ {cs : List Expr} {Ts : List (Option Ty)},
    occurs_free_exprs x cs = true → occurs_free_exprs x (dropComps d cs Ts) = true
  | [], _, h => by simp [occurs_free_exprs] at h
  | _ :: _, [], h => h
  | c :: cs, T :: Ts, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true] at h
    simp only [dropComps, occurs_free_exprs, Bool.or_eq_true]
    rcases h with h | h
    · refine .inl ?_
      cases T <;> simp [occurs_free, occurs_free_exprs, h]
    · exact .inr (fv_dropComps_of h)

theorem fv_dropComps {x d : Id} : ∀ {cs : List Expr} {Ts : List (Option Ty)},
    (∀ A, some A ∈ Ts → occurs_free_type x A = false) →
    occurs_free_exprs x (dropComps d cs Ts) = occurs_free_exprs x cs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | c :: cs, T :: Ts, h => by
    have ih := fv_dropComps (cs := cs) (d := d) fun A hA => h A (List.mem_cons_of_mem _ hA)
    cases T with
    | none => simp only [dropComps, occurs_free_exprs, ih]
    | some A => simp [dropComps, occurs_free_exprs, occurs_free, occurs_free_types, h A List.mem_cons_self, ih]

theorem fv_rebuildComps_of {x d : Id} {e : Expr} (h : occurs_free x e = true) :
    ∀ (j : Int) {Ts : List (Option Ty)}, Ts ≠ [] → occurs_free_exprs x (rebuildComps d e j Ts) = true
  | _, [], hT => absurd rfl hT
  | j, T :: Ts, _ => by
    cases T <;> simp [rebuildComps, occurs_free_exprs, occurs_free, h]

theorem fv_rebuildComps {x d : Id} {e : Expr} : ∀ (j : Int) {Ts : List (Option Ty)},
    (∀ A, some A ∈ Ts → occurs_free_type x A = false) → Ts ≠ [] →
    occurs_free_exprs x (rebuildComps d e j Ts) = occurs_free x e
  | _, [], _, hT => absurd rfl hT
  | j, T :: Ts, h, _ => by
    have ih : occurs_free_exprs x (rebuildComps d e (j + 1) Ts) = true → occurs_free x e = true := by
      cases Ts with
      | nil => simp [rebuildComps, occurs_free_exprs]
      | cons T' Ts =>
        rw [fv_rebuildComps (j + 1) (fun A hA => h A (List.mem_cons_of_mem _ hA)) (List.cons_ne_nil _ _)]; exact id
    have fin : ∀ c, occurs_free x c = occurs_free x e →
        (occurs_free x c || occurs_free_exprs x (rebuildComps d e (j + 1) Ts)) = occurs_free x e := by
      intro c hc
      rw [hc]
      cases ha : occurs_free x e
      · simp only [Bool.false_or]; exact Bool.eq_false_iff.2 fun hr => absurd (ih hr) (by simp [ha])
      · simp
    cases T with
    | none => exact fin _ (by simp [occurs_free])
    | some A => exact fin _ (by simp [occurs_free, occurs_free_types, occurs_free_exprs, h A List.mem_cons_self])

variable {N K P gt sub} in
/-- The variables free in a rebuilt body are those free in its encoding, where the types of the rebuilt components
mention none. -/
theorem fv_tupleBody {ctx : List Param} {x d : Id} {Ts : List (Option Ty)} (b : Expr)
    (hT : ∀ A, some A ∈ Ts → occurs_free_type x A = false) (hne : Ts ≠ []) :
    occurs_free x (tupleBody d Ts b (enc N K P gt sub ctx b)) = occurs_free x (enc N K P gt sub ctx b) := by
  rcases tupleBody_cases N K P gt sub ctx d Ts b with ⟨es, rfl, h⟩ | ⟨-, h⟩ <;> rw [h]
  · simp only [occurs_free, enc, fv_dropComps hT]
  · simp only [rebuildTuple, occurs_free, fv_rebuildComps 1 hT hne]

variable {N K P gt sub} in
theorem fv_tupleBody_of {ctx : List Param} {x d : Id} {Ts : List (Option Ty)} (b : Expr) (hne : Ts ≠ [])
    (h : occurs_free x (enc N K P gt sub ctx b) = true) :
    occurs_free x (tupleBody d Ts b (enc N K P gt sub ctx b)) = true := by
  rcases tupleBody_cases N K P gt sub ctx d Ts b with ⟨es, rfl, e⟩ | ⟨-, e⟩ <;> rw [e]
  · simp only [occurs_free, enc] at h ⊢; exact fv_dropComps_of h
  · simp only [rebuildTuple, occurs_free]; exact fv_rebuildComps_of h 1 hne

/-- The types at which the encoder rebuilds components mention no variables, where those of the elements don't. -/
theorem fv_rebuildTs (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) {us : List Ty} (x : Id) :
    ∀ A, some A ∈ (us.map K.elemTy).map (rebuildT N K.dropTys) → occurs_free_type x A = false := by
  intro A hA
  obtain ⟨u, -, t, -, rfl, -⟩ := rebuildTs_elem hA
  rw [fvT_enc]; exact hK x t

/-- The variables free in the encoding of a body are those free in the encoding of the expression. -/
theorem fv_encLamBody (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) (ctx : List Param) (b : Expr)
    (x : Id) : occurs_free x (encLamBody N K P gt sub ctx b) = occurs_free x (enc N K P gt sub ctx b) := by
  rcases encLamBody_cases N K P gt sub ctx b with h | ⟨t, d, -, -, -, h⟩ | ⟨us, d, -, -, hdt, h⟩ <;> rw [h]
  · simp [occurs_free, occurs_free_types, occurs_free_exprs, fvT_enc, hK]
  · exact fv_tupleBody b (fv_rebuildTs N K hK x) (rebuildTs_ne hdt)

/-- The variables free in the encoding of the expression are free in the encoding of the body. -/
theorem fv_encLamBody_of (ctx : List Param) (b : Expr) (x : Id)
    (h : occurs_free x (enc N K P gt sub ctx b) = true) : occurs_free x (encLamBody N K P gt sub ctx b) = true := by
  rcases encLamBody_cases N K P gt sub ctx b with e | ⟨t, d, -, -, -, e⟩ | ⟨us, d, -, -, hdt, e⟩ <;> rw [e]
  · exact h
  · simp [occurs_free, occurs_free_exprs, h]
  · exact fv_tupleBody_of b (rebuildTs_ne hdt) h

variable {N K P gt sub} in
mutual
theorem fv_enc (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) :
    ∀ (e : Expr) (ctx : List Param) (x : Id),
    occurs_free x (enc N K P gt sub ctx e) = true → occurs_free x e = true
  | .Let y v b, ctx, x => by
    have h0 := fv_enc hK v ctx x
    have h1 := fv_enc hK b (match type_of P gt sub ctx v with
      | some t => .Param y t :: ctx
      | none => ctx) x
    fv_tac
  | .Lambda ps b, ctx, x => by
    have h1 := fv_enc hK b (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) x
    rw [enc_lambda]
    have h2 := fv_encLamBody N K P gt sub hK (append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx) b x
    fv_tac
  | .FiniteBag [] base, ctx, x => by
    intro h; simp [enc, occurs_free, occurs_free_exprs, occurs_free_types, fvT_enc, hK] at h
  | .FiniteBag [.ExprPair e m] base, ctx, x => by
    have he := fv_enc hK e ctx x
    have hm := fv_enc hK m ctx x
    have hA : occurs_free_type x (encTy N (K.elemTy base)) = false := by rw [fvT_enc]; exact hK x base
    intro h
    simp only [enc] at h
    rcases fv_encSingle hA h with h | h
    · simp [occurs_free, occurs_free_entries, he h]
    · simp [occurs_free, occurs_free_entries, hm h]
  | .FiniteBag (.ExprPair e m :: q :: qs) base, ctx, x => by
    have he := fv_enc hK e ctx x
    have hm := fv_enc hK m ctx x
    have hq := fv_encPairs hK (q :: qs) ctx x
    have hA : occurs_free_type x (encTy N (K.elemTy base)) = false := by rw [fvT_enc]; exact hK x base
    intro h
    simp only [enc] at h
    rcases fv_snocs hA _ _ h with h | h
    · rcases fv_encSingle hA h with h | h
      · simp [occurs_free, occurs_free_entries, he h]
      · simp [occurs_free, occurs_free_entries, hm h]
    · have := hq h
      simp only [occurs_free, occurs_free_entries] at this ⊢
      simp [this]
  | .BagAdd a0 a1, ctx, x => by
    have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x
    have h2 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a0 x; have h3 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a1 x
    fv_tac
  | .MultiplicityInBag a0 a1, ctx, x => by
    have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x
    have h2 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a0 x; have h3 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a1 x
    fv_tac
  | .BagUnion a0 a1, ctx, x => by
    have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x
    have h2 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a0 x; have h3 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a1 x
    fv_tac
  | .BagIntersection a0 a1, ctx, x => by
    have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x
    have h2 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a0 x; have h3 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a1 x
    fv_tac
  | .BagDifference a0 a1, ctx, x => by
    have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x
    have h2 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a0 x; have h3 := fv_bagElemTy (P := P) (gt := gt) (sub := sub) hK ctx a1 x
    fv_tac
  | .Assume a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Variable _, ctx, x => by fv_tac
  | .Application a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_encL hK a1 ctx x; fv_tac
  | .Forall a0 a1, ctx, x => by
    have h1 := fv_enc hK a1 (append_params (zip_params (param_ids a0) (erase_all (subst_types sub (param_types a0)))) ctx) x
    fv_tac
  | .UninterpretedCall _ a1 a2, ctx, x => by have h2 := fv_encL hK a2 ctx x; fv_tac
  | .Error, ctx, x => by fv_tac
  | .FunctionInvocation _ a1 a2, ctx, x => by have h2 := fv_encL hK a2 ctx x; fv_tac
  | .IfExpr a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .CharLiteral _, ctx, x => by fv_tac
  | .BVLiteral _ _ _, ctx, x => by fv_tac
  | .IntegerLiteral _, ctx, x => by fv_tac
  | .FractionLiteral _ _, ctx, x => by fv_tac
  | .FPLiteral _ _ _, ctx, x => by fv_tac
  | .BooleanLiteral _, ctx, x => by fv_tac
  | .StringLiteral _, ctx, x => by fv_tac
  | .UnitLiteral, ctx, x => by fv_tac
  | .RoundNearestTiesToEven, ctx, x => by fv_tac
  | .RoundNearestTiesToAway, ctx, x => by fv_tac
  | .RoundTowardPositive, ctx, x => by fv_tac
  | .RoundTowardNegative, ctx, x => by fv_tac
  | .RoundTowardZero, ctx, x => by fv_tac
  | .ADT _ a1 a2, ctx, x => by have h2 := fv_encL hK a2 ctx x; fv_tac
  | .IsConstructor a0 _, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .ADTSelector a0 _, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .Equals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .And a0, ctx, x => by have h0 := fv_encL hK a0 ctx x; fv_tac
  | .Or a0, ctx, x => by have h0 := fv_encL hK a0 ctx x; fv_tac
  | .Implies a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Not a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .StringConcat a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .SubString a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .StringLength a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .Plus a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Minus a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .UMinus a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .Times a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Division a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Remainder a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Modulo a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .LessThan a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .GreaterThan a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .LessEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .GreaterEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVNot a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .BVAnd a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVOr a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVXor a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVShiftLeft a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVAShiftRight a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVLShiftRight a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .BVNarrowingCast a0 _, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .BVWideningCast a0 _, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .BVUnsignedToSigned a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .BVSignedToUnsigned a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .BVToInt a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .IntToBV _ _ a2, ctx, x => by have h2 := fv_enc hK a2 ctx x; fv_tac
  | .FPEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPAdd a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .FPSub a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .FPUMinus a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPFMA a0 a1 a2 a3, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; have h3 := fv_enc hK a3 ctx x; fv_tac
  | .FPMul a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .FPDiv a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .FPAbs a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPMax a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPMin a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPRound a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .Sqrt a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPCast _ _ a2 a3, ctx, x => by have h2 := fv_enc hK a2 ctx x; have h3 := fv_enc hK a3 ctx x; fv_tac
  | .FPFromBinary _ _ a2, ctx, x => by have h2 := fv_enc hK a2 ctx x; fv_tac
  | .FPToBV _ _ a2 a3, ctx, x => by have h2 := fv_enc hK a2 ctx x; have h3 := fv_enc hK a3 ctx x; fv_tac
  | .FPToReal a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPLessThan a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPGreaterThan a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPLessEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPGreaterEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FPIsZero a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPIsInfinite a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPIsNaN a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPIsNegative a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPIsPositive a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPIsNormal a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FPIsSubnormal a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .Tuple a0, ctx, x => by have h0 := fv_encL hK a0 ctx x; fv_tac
  | .TupleSelect a0 _, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .FiniteSet a0 a1, ctx, x => by have h0 := fv_encL hK a0 ctx x; fv_tac
  | .SetAdd a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .ElementOfSet a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .SubsetOf a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .SetIntersection a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .SetUnion a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .SetDifference a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .FiniteMap a0 a1 a2 a3, ctx, x => by have h0 := fv_encPairs hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .MapApply a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .MapUpdated a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .MapMerge a0 a1 a2, ctx, x => by
    have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x
    have h3 := fv_mergeTys N P gt sub ctx a1 x
    cases hm : K.merge <;> fv_tac
  | .PropAnd a0, ctx, x => by have h0 := fv_encL hK a0 ctx x; fv_tac
  | .PropOr a0, ctx, x => by have h0 := fv_encL hK a0 ctx x; fv_tac
  | .PropImplies a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .PropNot a0, ctx, x => by have h0 := fv_enc hK a0 ctx x; fv_tac
  | .PropEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .PropIf a0 a1 a2, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; have h2 := fv_enc hK a2 ctx x; fv_tac
  | .PropAssume a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .ExtEquals a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .ExtElementOfSet a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
  | .ExtSubsetOf a0 a1, ctx, x => by have h0 := fv_enc hK a0 ctx x; have h1 := fv_enc hK a1 ctx x; fv_tac
theorem fv_encL (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) :
    ∀ (es : List Expr) (ctx : List Param) (x : Id),
    occurs_free_exprs x (encL N K P gt sub ctx es) = true → occurs_free_exprs x es = true
  | [], _, _ => by simp [encL, occurs_free_exprs]
  | e :: es, ctx, x => by have h0 := fv_enc hK e ctx x; have h1 := fv_encL hK es ctx x; fv_tac
theorem fv_encPairs (hK : ∀ x t, occurs_free_type x (K.elemTy t) = false) :
    ∀ (es : List ExprPair) (ctx : List Param) (x : Id),
    occurs_free_entries x (encPairs N K P gt sub ctx es) = true → occurs_free_entries x es = true
  | [], _, _ => by simp [encPairs, occurs_free_entries]
  | .ExprPair a b :: es, ctx, x => by
    have h0 := fv_enc hK a ctx x; have h1 := fv_enc hK b ctx x; have h2 := fv_encPairs hK es ctx x; fv_tac
end

end Fv

/-! ## Kinds -/

theorem kindsOf_append (K : EncCfg) : ∀ ts us : List Ty,
    kindsOf K (append_types ts us) = kindsOf K ts ++ kindsOf K us
  | [], us => by simp [append_types, kindsOf]
  | t :: ts, us => by simp [append_types, kindsOf, kindsOf_append K ts us]

mutual
theorem kindOf_erase (K : EncCfg) : ∀ t : Ty, kindOf K (erase t) = kindOf K t
  | .BagType t => by simp only [erase, kindOf, erase_erase]
  | .TupleType ts => by simp only [erase, kindOf, kindsOf_erase K ts]
  | .SetType t => by simp only [erase, kindOf, kindOf_erase K t]
  | .MapType k v => by simp only [erase, kindOf, kindOf_erase K k, kindOf_erase K v]
  | .FunctionType ts t => by simp only [erase, kindOf, kindsOf_erase K ts, kindOf_erase K t]
  | .ADTType s ts => by simp only [erase, kindOf, kindsOf_erase K ts, erase_all_erase_all]
  | .RefinementType _ t _ => by simp only [erase, kindOf, kindOf_erase K t]
  | .PiType ps t => by simp only [erase, kindOf, kindsOf_eraseP K ps, kindOf_erase K t]
  | .SigmaType ps t => by
    simp only [erase, kindOf, kindsOf_append, kindsOf_eraseP K ps, kindsOf, kindOf_erase K t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by simp [erase]
theorem kindsOf_erase (K : EncCfg) : ∀ ts : List Ty, kindsOf K (erase_all ts) = kindsOf K ts
  | [] => by simp [erase_all]
  | t :: ts => by simp only [erase_all, kindsOf, kindOf_erase K t, kindsOf_erase K ts]
theorem kindsOf_eraseP (K : EncCfg) : ∀ ps : List Param, kindsOf K (erase_params ps) = kindsOfP K ps
  | [] => by simp [erase_params, kindsOf, kindsOfP]
  | .Param _ t :: ps => by simp only [erase_params, kindsOf, kindsOfP, kindOf_erase K t, kindsOf_eraseP K ps]
end

/-- The kinds of the scalar values. -/
def IsScalarK (k : Kind) : Prop := k = .int ∨ k = .bool ∨ ∃ c, k = .prim c

theorem scalar_kind (K : EncCfg) {t : Ty} (h : scalar_type t = true) : IsScalarK (kindOf K t) := by
  cases t <;> simp [scalar_type, kindOf, IsScalarK] at h ⊢

/-! ## What `Encodes` doesn't cover yet -/

/-- The operators of two scalar operands of one type, whose value is of that type. -/
inductive Arith2 : (Expr → Expr → Expr) → Prop where
  | plus : Arith2 .Plus
  | minus : Arith2 .Minus
  | times : Arith2 .Times
  | division : Arith2 .Division
  | remainder : Arith2 .Remainder
  | modulo : Arith2 .Modulo
  | bvAnd : Arith2 .BVAnd
  | bvOr : Arith2 .BVOr
  | bvXor : Arith2 .BVXor
  | bvShl : Arith2 .BVShiftLeft
  | bvAShr : Arith2 .BVAShiftRight
  | bvLShr : Arith2 .BVLShiftRight
  | fpMax : Arith2 .FPMax
  | fpMin : Arith2 .FPMin

/-- The operators of one scalar operand, whose value is of its type. -/
inductive Arith1 : (Expr → Expr) → Prop where
  | uminus : Arith1 .UMinus
  | bvNot : Arith1 .BVNot
  | fpNeg : Arith1 .FPUMinus
  | fpAbs : Arith1 .FPAbs

/-- The comparisons of two scalar operands of one type. -/
inductive Cmp2 : (Expr → Expr → Expr) → Prop where
  | lt : Cmp2 .LessThan
  | le : Cmp2 .LessEquals
  | gt : Cmp2 .GreaterThan
  | ge : Cmp2 .GreaterEquals
  | fpEq : Cmp2 .FPEquals
  | fpLt : Cmp2 .FPLessThan
  | fpGt : Cmp2 .FPGreaterThan
  | fpLe : Cmp2 .FPLessEquals
  | fpGe : Cmp2 .FPGreaterEquals

/-- The tests of a scalar operand. -/
inductive Test1 : (Expr → Expr) → Prop where
  | isZero : Test1 .FPIsZero
  | isInfinite : Test1 .FPIsInfinite
  | isNaN : Test1 .FPIsNaN
  | isNegative : Test1 .FPIsNegative
  | isPositive : Test1 .FPIsPositive
  | isNormal : Test1 .FPIsNormal
  | isSubnormal : Test1 .FPIsSubnormal

/-- The operators of a rounding mode and two scalar operands of one type. -/
inductive Rnd2 : (Expr → Expr → Expr → Expr) → Prop where
  | add : Rnd2 .FPAdd
  | sub : Rnd2 .FPSub
  | mul : Rnd2 .FPMul
  | div : Rnd2 .FPDiv

/-- The operators of a rounding mode and a scalar operand, whose value is of its type. -/
inductive Rnd1 : (Expr → Expr → Expr) → Prop where
  | round : Rnd1 .FPRound
  | sqrt : Rnd1 .Sqrt

section Missing
variable (N : Names) (S : Sig) (Te : Nat → Ty → Prop)

/-- The rules for the operators on scalar values at every scalar kind that `type_of` accepts them
at, in the form that `enc_encodes` uses. `Missing.holds`: `Encodes` has them, by `Encodes.prim1`
to `Encodes.prim4` at any kind of the operands. -/
structure Missing : Prop where
  arith2 : ∀ {f : Expr → Expr → Expr}, Arith2 f → ∀ {Γ : Id → Option Kind} {a a' b b' : Expr} {k : Kind},
    IsScalarK k → Encodes N S Te true Γ a a' k false → Encodes N S Te true Γ b b' k false →
    Encodes N S Te true Γ (f a b) (f a' b') k false
  arith1 : ∀ {f : Expr → Expr}, Arith1 f → ∀ {Γ : Id → Option Kind} {a a' : Expr} {k : Kind},
    IsScalarK k → Encodes N S Te true Γ a a' k false → Encodes N S Te true Γ (f a) (f a') k false
  cmp2 : ∀ {f : Expr → Expr → Expr}, Cmp2 f → ∀ {Γ : Id → Option Kind} {a a' b b' : Expr} {k : Kind},
    IsScalarK k → Encodes N S Te true Γ a a' k false → Encodes N S Te true Γ b b' k false →
    Encodes N S Te true Γ (f a b) (f a' b') .bool false
  test1 : ∀ {f : Expr → Expr}, Test1 f → ∀ {Γ : Id → Option Kind} {a a' : Expr} {k : Kind},
    IsScalarK k → Encodes N S Te true Γ a a' k false → Encodes N S Te true Γ (f a) (f a') .bool false
  rnd2 : ∀ {f : Expr → Expr → Expr → Expr}, Rnd2 f → ∀ {Γ : Id → Option Kind} {r r' a a' b b' : Expr}
    {k : Kind}, IsScalarK k → Encodes N S Te true Γ r r' (.prim .rm) false →
    Encodes N S Te true Γ a a' k false → Encodes N S Te true Γ b b' k false →
    Encodes N S Te true Γ (f r a b) (f r' a' b') k false
  fma : ∀ {Γ : Id → Option Kind} {r r' a a' b b' c c' : Expr} {k : Kind}, IsScalarK k →
    Encodes N S Te true Γ r r' (.prim .rm) false → Encodes N S Te true Γ a a' k false →
    Encodes N S Te true Γ b b' k false → Encodes N S Te true Γ c c' k false →
    Encodes N S Te true Γ (.FPFMA r a b c) (.FPFMA r' a' b' c') k false
  rnd1 : ∀ {f : Expr → Expr → Expr}, Rnd1 f → ∀ {Γ : Id → Option Kind} {r r' a a' : Expr} {k : Kind},
    IsScalarK k → Encodes N S Te true Γ r r' (.prim .rm) false → Encodes N S Te true Γ a a' k false →
    Encodes N S Te true Γ (f r a) (f r' a') k false
  fpCast : ∀ (ex m : Int), 1 ≤ ex ∧ 2 ≤ m → ∀ {Γ : Id → Option Kind} {r r' a a' : Expr} {k : Kind}, IsScalarK k →
    Encodes N S Te true Γ r r' (.prim .rm) false → Encodes N S Te true Γ a a' k false →
    Encodes N S Te true Γ (.FPCast ex m r a) (.FPCast ex m r' a') (.prim (.fp ex m)) false
  fpFromBinary : ∀ (ex m : Int), 1 ≤ ex ∧ 2 ≤ m → ∀ {Γ : Id → Option Kind} {a a' : Expr} {k : Kind}, IsScalarK k →
    Encodes N S Te true Γ a a' k false →
    Encodes N S Te true Γ (.FPFromBinary ex m a) (.FPFromBinary ex m a') (.prim (.fp ex m)) false
  fpToBV : ∀ (w : Int) (sg : Bool) {Γ : Id → Option Kind} {r r' a a' : Expr} {k : Kind}, IsScalarK k →
    Encodes N S Te true Γ r r' (.prim .rm) false → Encodes N S Te true Γ a a' k false →
    Encodes N S Te true Γ (.FPToBV w sg r a) (.FPToBV w sg r' a') (.prim (.bv sg w)) false
  fpToReal : ∀ {Γ : Id → Option Kind} {a a' : Expr} {k : Kind}, IsScalarK k →
    Encodes N S Te true Γ a a' k false →
    Encodes N S Te true Γ (.FPToReal a) (.FPToReal a') (.prim .real) false

variable {N S Te} in
theorem Missing.holds : Missing N S Te where
  arith2 := by
    intro f hf Γ a a' b b' k hk ha hb
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    cases hf <;> exact .prim2 (pa := pk) (pb := pk) (k := pk) (by constructor) ha hb
  arith1 := by
    intro f hf Γ a a' k hk ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    cases hf <;> exact .prim1 (pa := pk) (k := pk) (by constructor) ha
  cmp2 := by
    intro f hf Γ a a' b b' k hk ha hb
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    cases hf <;> exact .prim2 (pa := pk) (pb := pk) (k := .bool) (by constructor) ha hb
  test1 := by
    intro f hf Γ a a' k hk ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    cases hf <;> exact .prim1 (pa := pk) (k := .bool) (by constructor) ha
  rnd2 := by
    intro f hf Γ r r' a a' b b' k hk hr ha hb
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    cases hf <;> exact .prim3 (pa := .prim .rm) (pb := pk) (pc := pk) (k := pk) (by constructor) hr ha hb
  fma := by
    intro Γ r r' a a' b b' c c' k hk hr ha hb hc
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    exact .prim4 (pa := .prim .rm) (pb := pk) (pc := pk) (pd := pk) (k := pk) (by constructor) hr ha hb hc
  rnd1 := by
    intro f hf Γ r r' a a' k hk hr ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    cases hf <;> exact .prim2 (pa := .prim .rm) (pb := pk) (k := pk) (by constructor) hr ha
  fpCast := by
    intro ex m hf Γ r r' a a' k hk hr ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    exact .prim2 (pa := .prim .rm) (pb := pk) (k := .prim (.fp ex m)) (.fpCast ex m _ _ _ _ hf) hr ha
  fpFromBinary := by
    intro ex m hf Γ a a' k hk ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    exact .prim1 (pa := pk) (k := .prim (.fp ex m)) (.fpFromBinary ex m _ _ hf) ha
  fpToBV := by
    intro w sg Γ r r' a a' k hk hr ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    exact .prim2 (pa := .prim .rm) (pb := pk) (k := .prim (.bv sg w)) (by constructor) hr ha
  fpToReal := by
    intro Γ a a' k hk ha
    obtain ⟨pk, rfl⟩ := primKind_of_scalar hk
    exact .prim1 (pa := pk) (k := .prim .real) (by constructor) ha

end Missing

/-! ## The signature of the program -/

/-- The results of the instances `gt`, of functions and of uninterpreted functions, are of types with
`p`. -/
def InstResults (p : Ty → Bool) (gt : List Inst) : Prop :=
  (∀ g us ts u, Inst.Instance g us ts u ∈ gt → p u = true) ∧
    ∀ f us ts u, Inst.Interp f us ts u ∈ gt → p u = true

theorem InstResults.mono {p q : Ty → Bool} {gt : List Inst} (h : InstResults p gt)
    (hpq : ∀ u, p u = true → q u = true) : InstResults q gt :=
  ⟨fun g us ts u hm => hpq u (h.1 g us ts u hm), fun f us ts u hm => hpq u (h.2 f us ts u hm)⟩

/-- The signature `S` describes the constructors `cs` of the sorts `ss`, the instances `gt` of the
functions that the expression calls in the substitution `sub` of its type parameters, and the
types of the elements of bags, at the kinds of `K`. The trees of bags have types without free
variables, and `K.fresh` gives variables that don't occur free. -/
structure Fit (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (K : EncCfg) (cs : List Constructor)
    (ss : List ADTSort) (gt : List Inst) (sub : List Param) : Prop where
  totalFns : S.totalFns = true
  flatFns : S.flatFns = false
  ctor : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
    (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
    (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
      (substFields (argKinds K s tps) fs).map Prod.snd = kindsOf K fts)
  /-- The invariants of sorts are functions of the signature that the encoding may call, at the type
  arguments of the constructions of the sort, where the construction is typed (`invariant_ok`). -/
  inv : ∀ s g tps c fts, S.invs s = some g → field_types cs ss s (erase_all (subst_types sub tps)) c = some fts →
    invariant_ok ss gt s (erase_all (subst_types sub tps)) = true →
    (K.gen s = false → InvCall S Te true false g tps (.adt s)) ∧
    (K.gen s = true → InvCall S Te true false g tps (.app s (argKinds K s (erase_all (subst_types sub tps)))))
  sel : ∀ s tps sel T, selector_type cs ss s tps sel = some T →
    (K.gen s = false → ∀ c fs, S.ctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' →
      k' = kindOf K T) ∧
    (K.gen s = true → ∀ c fs, S.pctors c = some (s, fs) → ∀ k', fieldKind fs sel = some k' →
      substKind (argKinds K s tps) k' = kindOf K T)
  call : ∀ g tps nm itps ts u, K.callOk g tps = true → find_instance gt g (erase_all (subst_types sub tps)) =
      some (.Instance nm itps ts u) →
    (∃ is, S.funs g is = some (kindsOf K ts, kindOf K u) ∧ ElemTys Te is tps ∧ S.total g is = true) ∨
    (S.funsAt g tps = some (kindsOf K ts, kindOf K u) ∧ S.totalAt g tps = true) ∨
    (∃ is, S.funs g is = some (kindsOf K ts, kindOf K u) ∧ S.erased g = true ∧
      ElemTys Te is (erase_all tps) ∧ NoFn S (kindOf K u) ∧ S.total g is = true)
  /-- The calls of uninterpreted functions that the encoder takes, as `call`. -/
  ucall : ∀ f tps nm itps ts u, K.ucallOk f tps = true → find_interp gt f (erase_all (subst_types sub tps)) =
      some (.Interp nm itps ts u) →
    ∃ is, S.unint f is = some (kindsOf K ts, kindOf K u) ∧ ElemTys Te is (erase_all tps) ∧ S.total f is = true
  bagOp : ∀ t, K.elemOk t = true → Te (K.bag (erase t)) (K.elemTy t)
  bagLit : ∀ base, K.elemOk (erase (subst_type sub base)) = true →
    Te (K.bag (erase (subst_type sub base))) (K.elemTy base) ∧ Refines (K.elemTy base) base
  bagKind : ∀ t, K.elemOk t = true → BagKind S (K.bag (erase t)) (kindOf K t)
  cmp : ∀ ps, (param_types ps).all K.paramOk = true →
    S.cmpArgs (kindsOf K (erase_all (subst_types sub (param_types ps)))) = true →
    ArgTyAt S N Te (.TupleType (param_types ps)) (.tuple (kindsOf K (erase_all (subst_types sub (param_types ps)))))
  lam : ∀ ps, (param_types ps).all K.paramOk = true →
    S.lamTys Te (param_types ps) (kindsOf K (erase_all (subst_types sub (param_types ps))))
  /-- The types of the keys of maps that the encoder takes are types of keys of their kinds. -/
  keyTy : ∀ kt, K.keyOk kt = true → S.keyTy Te (kindOf K (erase (subst_type sub kt))) kt
  closed : ∀ x t, occurs_free_type x (K.elemTy t) = false
  fresh : ∀ x e, K.fresh e = x → occurs_free x e = false
  /-- The function of merges of the encoder is that of the signature. -/
  merge : ∀ f, K.merge = some f → ∃ g, S.merge = some (f, g)
  /-- Where the encoder has a function of merges, the signature interprets the merge at the type
  arguments that the encodings of the types of keys and values resolve to. -/
  mergeTys : K.merge.isSome = true → ∀ k v (O : Oracle), O.Sound → ∀ T0 tys tys',
    TysAt O N (fun _ => false) Te T0 tys tys' → S.mergeTys T0 (erase_all (O.resolve_all tys' [encTy N k, encTy N v]))
  /-- The functions of the encoder that drop the keys of multiplicity 0 are those of the signature. -/
  drop : ∀ d, K.drop = some d → S.drop = some d
  dropTys : ∀ T, K.dropTys T = true → S.dropTys T = true
  /-- Where the encoder drops the keys of the bags of elements `t`, the encoder gives these elements the
  type of the elements of their bags. -/
  dropTy : ∀ t d, K.drop = some d → K.dropTys (encTy N (K.elemTy t)) = true → noBag N (K.elemTy t) = true →
    Te (K.bag (erase t)) (K.elemTy t)
  /-- The types of the parameters of quantifiers that the encoder takes are types of parameters of quantifiers of the
  signature (`ParamKind`), at the kinds of their erasures. -/
  quant : ∀ t, K.qParamOk t = true → ParamKind S N Te t (encTy N t) (kindOf K (erase (subst_type sub t)))

/-- An operand that `truthOk` accepts has a type, and a truth that its encoding keeps, as `TruthKind` asks of the
operands of propositions with `cl = true`. -/
theorem truthOk_spec {K : EncCfg} {P : Program} {gt : List Inst} {sub ctx : List Param} {a : Expr}
    (h : truthOk P gt sub ctx a = true) :
    ∃ U, type_of P gt sub ctx a = some U ∧ TruthKind (kindOf K U) a false true := by
  unfold truthOk at h
  split at h
  · next hU => exact ⟨_, hU, .inl rfl⟩
  · next hU => exact ⟨_, hU, .inr (.inl h)⟩
  · cases h

/-- `Γ` gives the variables that are free in `e'` the kinds of their types in `ctx`. -/
def Agree (K : EncCfg) (Γ : Id → Option Kind) (ctx : List Param) (e' : Expr) : Prop :=
  ∀ x t, occurs_free x e' = true → ctx_type ctx x = some t → Γ x = some (kindOf K t)

theorem Agree.of {K : EncCfg} {Γ : Id → Option Kind} {ctx : List Param} {e e' : Expr}
    (h : Agree K Γ ctx e') (hs : ∀ x, occurs_free x e = true → occurs_free x e' = true) :
    Agree K Γ ctx e := fun x t hx ht => h x t (hs x hx) ht

end Inox.Encoded
