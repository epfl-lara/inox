/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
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
# The default function values of types of functions

The function value of a type of functions that the integers stand for that are the code of none of
its function values (`Inox.Joined.CodeOf`): one whose body is a closed literal of the type of the
result (`dfltE`), where a type parameter has a variable that the function value captures.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The type parameters of a type without refinements. -/
def tyPars : Ty → List Id
  | .TypeParameter a => [a]
  | .TupleType Ts => tysPars Ts
  | .SetType T | .BagType T => tyPars T
  | .MapType K V => tyPars K ++ tyPars V
  | .FunctionType Ts U => tysPars Ts ++ tyPars U
  | .ADTType _ Us => tysPars Us
  | _ => []
/-- The type parameters of each type. -/
def tysPars : List Ty → List Id
  | [] => []
  | T :: Ts => tyPars T ++ tysPars Ts
end

/-- The values of the sorts `S` give one of each value of a type without refinements. -/
def dfltTyOk (S : List (Id × Id)) : Ty → Bool
  | .TupleType Ts => Ts.attach.all fun ⟨T, _⟩ => dfltTyOk S T
  | .FunctionType _ U => dfltTyOk S U
  | .MapType _ V => dfltTyOk S V
  | .ADTType s _ => (S.lookup s).isSome
  | .PropType => false
  | _ => true

/-- The sorts without invariants that have finite values, each with a constructor whose fields are of
the ones before it, after `n` rounds. -/
def dfltCtors (cs : List Constructor) (ss : List ADTSort) : Nat → List (Id × Id)
  | 0 => []
  | n + 1 =>
    let S := dfltCtors cs ss n
    S ++ ss.filterMap fun (d : ADTSort) => match d with
      | .Sort s _ none _ => if (S.lookup s).isSome then none else
          (cs.find? fun (k : Constructor) => match k with
            | .Constructor _ s' fs => s' == s && (erase_all (param_types fs)).all (dfltTyOk S)).map
              fun (k : Constructor) => match k with | .Constructor c _ _ => (s, c)
      | _ => none

/-- The variable that stands for a value of the type parameter `a` in a default function value. -/
def dfltN (a : Id) : Id := "%" ++ a

/-- The results of `f` on each element, where it has one on all of them. -/
def allSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a, allSome f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- An expression of a type without refinements, whose variables stand for values of the type parameters
`L` (`dfltN`), where there is one within `n` levels: `S` gives the constructors of the sorts
(`dfltCtors`), and `seen` are the types of the data around it. -/
def dfltE (cs : List Constructor) (ss : List ADTSort) (S : List (Id × Id)) (L : List Id) :
    Nat → List Ty → Ty → Option Expr
  | 0, _, _ => none
  | n + 1, seen, T => match T with
    | .IntegerType => some (.IntegerLiteral 0)
    | .BooleanType => some (.BooleanLiteral false)
    | .UnitType => some .UnitLiteral
    | .CharType => some (.CharLiteral 0)
    | .RealType => some (.FractionLiteral 0 1)
    | .StringType => some (.StringLiteral [])
    | .RoundingModeType => some .RoundTowardZero
    | .BVType s w => some (.BVLiteral s w 0)
    | .FPType e m => some (.FPLiteral e m 0)
    | .TypeParameter a => if L.contains a then some (.Variable (dfltN a)) else none
    | .SetType T => some (.FiniteSet [] T)
    | .BagType T => some (.FiniteBag [] T)
    | .MapType K V => (dfltE cs ss S L n seen V).map fun d => .FiniteMap [] d K V
    | .TupleType Ts => (allSome (dfltE cs ss S L n seen) Ts).map .Tuple
    | .FunctionType Ts U => (dfltE cs ss S L n seen U).map (.Lambda (Ts.map (.Param "$x")))
    | .ADTType s Us => if seen.any (ebeq (.ADTType s Us)) then none else
      match S.lookup s with
      | some c => match ctorTys cs ss s Us c with
        | some Fs => (allSome (dfltE cs ss S L n (.ADTType s Us :: seen)) (erase_all Fs)).map (.ADT c Us)
        | none => none
      | none => none
    | _ => none

/-- The types of the variables of `dfltN`. -/
def dfltCtx (L : List Id) : List (Id × Ty) := L.map fun a => (dfltN a, .TypeParameter a)

/-- The values of the variables of `dfltN`. -/
def dfltVars (L : List Id) : List Binding := L.map fun a => .Binding (dfltN a) (.GenericV a 0)

/-- The body of the default function value of the type of functions of the parameters `Ts` and of the
result `U`: `dfltE`, where it is of the type (`tcE`), which leaves out those with bags or maps of
elements that evaluation doesn't compare, and bit-vectors and floating-point numbers of no width. -/
def dfltB (cs : List Constructor) (ss : List ADTSort) (Ts : List Ty) (U : Ty) : Option Expr :=
  (dfltE cs ss (dfltCtors cs ss (ss.length + 1)) (tyPars (erase U)) 100 [] (erase U)).filter fun b =>
    match tcE cs ss [] [] ((param_ids (Ts.map (.Param "$x"))).zip
      (erase_all ((param_types (Ts.map (.Param "$x"))).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++
        dfltCtx (tyPars (erase U))) b with
    | some T => ebeq T (erase U)
    | none => false

/-- The default function value of a type of functions: one of any arguments whose body is `dfltB`. -/
def dfltV (cs : List Constructor) (ss : List ADTSort) : Ty → Option Value
  | .FunctionType Ts U => (dfltB cs ss Ts U).map fun b =>
      .ClosureV (Ts.map (.Param "$x")) b (.Env [] (dfltVars (tyPars (erase U))))
  | _ => none

end Inox.Joined
