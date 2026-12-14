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
    | .ADT c tps args => .ADT c tps (args.attach.map fun ⟨x, _⟩ => go x)
    | .Tuple es => .Tuple (es.attach.map fun ⟨x, _⟩ => go x)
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
