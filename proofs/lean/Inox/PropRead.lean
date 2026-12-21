/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input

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
-/

namespace Inox.PropRead

open Inox.Semantics

/-- The constraint `e` is a proposition: an expression that the semantics evaluates to a
proposition, of a propositional connective, a quantifier or an extensional equality, maybe under
bindings, assumptions and conditionals. -/
def isPropE : Expr → Bool
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .Forall _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .Let _ _ b | .Assume _ b | .PropAssume _ b => isPropE b
  | .IfExpr _ a b => isPropE a || isPropE b
  | _ => false

/-- The type `T` contains functions: of function values, or of tuples, datatypes, sets, bags or
maps that have components, fields, type arguments or elements that do. A datatype contains
functions where a field of one of its constructors does; `seen` are the sorts already looked at. -/
def hasFn (cs : List Constructor) : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, seen, T => match T with
    | .FunctionType _ _ | .PiType _ _ => true
    | .TupleType Ts => Ts.any (hasFn cs n seen)
    | .SigmaType ps U => (U :: param_types ps).any (hasFn cs n seen)
    | .RefinementType _ B _ => hasFn cs n seen B
    | .SetType A | .BagType A => hasFn cs n seen A
    | .MapType K V => hasFn cs n seen K || hasFn cs n seen V
    | .ADTType s tps => tps.any (hasFn cs n seen) || (!seen.contains s &&
        cs.any fun
          | .Constructor _ s' fs => s' == s && (param_types fs).any (hasFn cs n (s :: seen)))
    | _ => false

/-- The type of the field `sel` of the constructors `cs`. -/
def fieldTy (cs : List Constructor) (sel : Id) : Option Ty :=
  cs.findSome? fun
    | .Constructor _ _ fs => fs.findSome? fun
      | .Param f T => if f == sel then some T else none

/-- The sort of the constructor `c`. -/
def ctorSort (cs : List Constructor) (c : Id) : Option Id :=
  cs.findSome? fun
    | .Constructor c' s _ => if c' == c then some s else none

/-- The type of `e`, where the variables of `Γ` are of their types and the functions of `fns`
have the results of their types, as far as it is needed to tell whether it contains functions: a
type of a datatype of a constructor doesn't have its type arguments where the expression doesn't
give them. -/
def tyOfE (cs : List Constructor) (fns : List (Id × Ty)) : Nat → List (Id × Ty) → Expr → Option Ty
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .Variable x => Γ.lookup x
    | .IntegerLiteral _ => some .IntegerType
    | .BooleanLiteral _ => some .BooleanType
    | .Lambda ps b => some (.FunctionType (param_types ps)
        ((tyOfE cs fns n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b).getD .UnitType))
    | .Application f _ => match tyOfE cs fns n Γ f with
      | some (.FunctionType _ U) | some (.PiType _ U) => some U
      | _ => none
    | .FunctionInvocation f _ _ => fns.lookup f
    | .ADT c tps _ => (ctorSort cs c).map (.ADTType · tps)
    | .ADTSelector _ sel => fieldTy cs sel
    | .Tuple es => (es.mapM (tyOfE cs fns n Γ)).map .TupleType
    | .TupleSelect t i => match tyOfE cs fns n Γ t with
      | some (.TupleType Ts) => Ts[(i - 1).toNat]?
      | _ => none
    | .IfExpr _ a b => tyOfE cs fns n Γ a <|> tyOfE cs fns n Γ b
    | .Let x a b => match tyOfE cs fns n Γ a with
      | some T => tyOfE cs fns n ((x, T) :: Γ) b
      | none => tyOfE cs fns n Γ b
    | .Assume _ b => tyOfE cs fns n Γ b
    | .MapApply m _ => match tyOfE cs fns n Γ m with
      | some (.MapType _ V) => some V
      | _ => none
    | .FiniteSet _ T => some (.SetType T)
    | .SetAdd s x => tyOfE cs fns n Γ s <|> (tyOfE cs fns n Γ x).map .SetType
    | .SetUnion a b | .SetIntersection a b | .SetDifference a b =>
      tyOfE cs fns n Γ a <|> tyOfE cs fns n Γ b
    | _ => none

/-- `e` with the connectives, conditionals, equalities and assumptions over propositions read as
propositional ones (`Inox.Input.isProp`), where the calls of the functions of `props` are
propositions. With `ext`, where the solver compares functions by their values, its equalities of
values of types that contain functions are also read as `ExtEquals`, its memberships of such
values in sets as `ExtElementOfSet` and its inclusions of sets of such values as `ExtSubsetOf`,
which are propositions too. Without `ext`, an expression without calls of functions of `props`
is read as it is. -/
def propify (ext : Bool) (cs : List Constructor) (fns : List (Id × Ty)) (props : List Id) :
    Nat → List (Id × Ty) → Expr → Expr
  | 0, _, e => e
  | n + 1, Γ, e =>
    let go := propify ext cs fns props n Γ
    let under (ps : List Param) :=
      propify ext cs fns props n (ps.map (fun | .Param x T => (x, T)) ++ Γ)
    let fnTy : Expr → Bool := fun a => ext && match tyOfE cs fns 100 Γ a with
      | some T => hasFn cs 100 [] T
      | none => false
    match e with
    | .Equals a b =>
      let a' := go a
      let b' := go b
      if Inox.Input.isProp a' props || Inox.Input.isProp b' props then .PropEquals a' b'
      else if fnTy a || fnTy b then .ExtEquals a' b'
      else .Equals a' b'
    | .ElementOfSet a s => if fnTy a then .ExtElementOfSet (go a) (go s) else .ElementOfSet (go a) (go s)
    | .SubsetOf a b => if fnTy a || fnTy b then .ExtSubsetOf (go a) (go b) else .SubsetOf (go a) (go b)
    | .Not a => Inox.Input.mkNot (go a) props
    | .And es => Inox.Input.mkAnd (es.attach.map fun ⟨x, _⟩ => go x) props
    | .Or es => Inox.Input.mkOr (es.attach.map fun ⟨x, _⟩ => go x) props
    | .Implies a b => Inox.Input.mkImplies (go a) (go b) props
    | .IfExpr c a b => Inox.Input.mkIte (go c) (go a) (go b) props
    | .Assume p b => Inox.Input.mkAssume (go p) (go b) props
    | .PropNot a => .PropNot (go a)
    | .PropAnd es => .PropAnd (es.attach.map fun ⟨x, _⟩ => go x)
    | .PropOr es => .PropOr (es.attach.map fun ⟨x, _⟩ => go x)
    | .PropImplies a b => .PropImplies (go a) (go b)
    | .PropEquals a b => .PropEquals (go a) (go b)
    | .PropIf c a b => .PropIf (go c) (go a) (go b)
    | .PropAssume p b => .PropAssume (go p) (go b)
    | .Let x a b =>
      let Γ' := match tyOfE cs fns 100 Γ a with
        | some T => (x, T) :: Γ
        | none => Γ
      .Let x (go a) (propify ext cs fns props n Γ' b)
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
def propFuns (ext : Bool) (cs : List Constructor) (fns : List (Id × Ty))
    (bodies : List (Id × List (Id × Ty) × Expr)) : Nat → List Id → List Id
  | 0, props => props
  | n + 1, props =>
    let props' := bodies.filterMap fun (f, Γ, b) =>
      if props.contains f || Inox.Input.isProp (propify ext cs fns props 1000 Γ b) props then some f
      else none
    if props'.length == props.length then props else propFuns ext cs fns bodies n props'

end Inox.PropRead
