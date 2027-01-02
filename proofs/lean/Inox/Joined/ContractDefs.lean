/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Joined.LamTR
public import Inox.Joined.KnownTy
public import Inox.Joined.TypedTy
public import Inox.Joined.LamsPure
public import Inox.Joined.FreeVars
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
# The checks of the contracts inside a type

The definitions of the checks, which the link reads too. What they say is in
`Inox.Joined.ContractCheck`:

- `ctOk`: the contracts of the type say the same of all values of one class at the erased type.
- `freeFnTy`: the contracts of the type are all in the types of parameters of functions, so that
  every value of the erased type is of the type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The type has no refinements and no dependent types. -/
def isErased (T : Ty) : Bool := ebeq T (erase T)

mutual
/-- The check of `domOk`. -/
def domCheck (total : Bool) : Ty → Bool
  | .RefinementType _ B _ => domCheck total B
  | .TupleType Ts => domChecks total Ts
  | .FunctionType As _ => !total || As.all isErased
  | .PiType _ _ => !total
  | .SigmaType ps U => domCheckP total ps && domCheck total U
  | T => isErased T
/-- `domCheck` of each type. -/
def domChecks (total : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => domCheck total T && domChecks total Ts
/-- `domCheck` of the type of each parameter. -/
def domCheckP (total : Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => domCheck total T && domCheckP total ps
end

mutual
/-- The check of `FreeTy`: the contracts of the type are all in the types of parameters of
functions. An argument of the erased type is of such a type (`typed_of_freeFnTy`). -/
def freeFnTy (total : Bool) : Ty → Bool
  | .RefinementType _ _ _ => false
  | .TupleType Ts => freeFnTys total Ts
  | .FunctionType As U => domChecks total As && freeFnTy total U
  | .PiType ps U => domCheckP total ps && freeFnTy total U
  | .SigmaType ps U => freeFnTyP total ps && freeFnTy total U
  | T => isErased T
/-- `freeFnTy` of each type. -/
def freeFnTys (total : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => freeFnTy total T && freeFnTys total Ts
/-- `freeFnTy` of the type of each parameter. -/
def freeFnTyP (total : Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => freeFnTy total T && freeFnTyP total ps
end

/-- The variables that the components of a dependent tuple are typed in, the last one first. -/
def sctx (Γ : List (Id × Ty)) : List Param → List (Id × Ty)
  | [] => Γ
  | .Param x T :: ps => sctx ((x, T) :: Γ) ps

mutual
/-- A type of values of which type-checked closures alone say that they are of it (`typed_of_raw`):
one of `argTyOk0`, or of tuples of such types. -/
def rawTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => rawTys cs ss Ts
  | T => argTyOk0 cs ss T
/-- `rawTy` of each type. -/
def rawTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => rawTy cs ss T && rawTys cs ss Ts
end

mutual
/-- `rawTy`, or the type of functions whose results are of such types: where functions are total, a
function value of the type is known by one of its class that is of it (`raw_csame`). The parameters
and the results of the functions are of types whose values evaluation tells apart (`congTy`), so that
all type-checked closures of the type are congruent. -/
def rawFn (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType As U => tcvTys ss (tcvSorts cs ss) As && congTys cs ss As && congTy cs ss U &&
    rawFn cs ss U
  | .TupleType Ts => rawFns cs ss Ts
  | T => argTyOk0 cs ss T
/-- `rawFn` of each type. -/
def rawFns (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => rawFn cs ss T && rawFns cs ss Ts
end

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))

/-- The predicate type checks at the Booleans in `Γ`, which has its free variables, and the semantics
admits the closures that it makes (`lamsPure`). -/
def predCheck (Γ : List (Id × Ty)) (p : Expr) : Bool :=
  (match tcE cs ss GT [] Γ p with
  | some .BooleanType => true
  | _ => false) && lamsPure cs ss GT [] Γ p && (fvE p).all fun z => (ibVarTy Γ z).isSome

mutual
/-- The check of `PredEnvOk`. -/
def envCheck (Γ : List (Id × Ty)) : Ty → Bool
  | .RefinementType x B p => envCheck Γ B && predCheck cs ss GT ((x, B) :: Γ) p &&
    tcvTy ss (tcvSorts cs ss) (erase B)
  | .TupleType Ts => envChecks Γ Ts
  | .SigmaType ps U => envCheckP Γ ps && envCheck (sctx Γ ps) U
  | T => isErased T
/-- `envCheck` of each type. -/
def envChecks (Γ : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | T :: Ts => envCheck Γ T && envChecks Γ Ts
/-- `envCheck` of the types of parameters, each in the variables of those before it. -/
def envCheckP (Γ : List (Id × Ty)) : List Param → Bool
  | [] => true
  | .Param x T :: ps => envCheck Γ T && tcvTy ss (tcvSorts cs ss) (erase T) &&
    envCheckP ((x, T) :: Γ) ps
end

/-- The check of `RawRes`. -/
def rawResCheck (As : List Ty) (U : Ty) : Bool :=
  congTys cs ss (erase_all As) && congTy cs ss (erase U) &&
    (As.all isErased && rawFn cs ss (erase U) || rawTy cs ss (erase U))

mutual
/-- The check of `CtOk`, with functions that are `total` or partial, where the oracle
has no opaque closures if `nf`. -/
def ctCheck (total nf er opn both same : Bool) (Γ : List (Id × Ty)) : Ty → Bool
  | .RefinementType x B p => ctCheck total nf er opn both same Γ B &&
    predCheck cs ss GT ((x, B) :: Γ) p && (both || foTy ss (foSorts cs ss) (erase B) && foKeys cs ss (erase B))
  | .TupleType Ts => ctChecks total nf er opn both same Γ Ts
  | .FunctionType As U => er && freeFnTy total (.FunctionType As U) ||
    (tcvTys ss (tcvSorts cs ss) (erase_all As) &&
      (same || opn && envChecks cs ss GT Γ As) && (total || opn) &&
      (er || nf && rawResCheck cs ss As U) && (er && domChecks total As || total) &&
      ctCheck total nf (er && domChecks total As) opn total same Γ U)
  | .PiType ps U => er && freeFnTy total (.PiType ps U) ||
    (tcvTys ss (tcvSorts cs ss) (erase_params ps) &&
      (same || opn && envCheckP cs ss GT Γ ps) && (total || opn) &&
      (er || nf && rawResCheck cs ss (param_types ps) U) && (er && domCheckP total ps || total) &&
      ctCheck total nf (er && domCheckP total ps) opn total same
        ((param_ids ps).zip (param_types ps) ++ Γ) U)
  | .SigmaType ps U => ctCheckP total nf er opn both same Γ ps &&
    ctCheck total nf er opn both (same && ps.isEmpty) (sctx Γ ps) U
  | T => isErased T && (er || argTyOk0 cs ss T)
/-- `ctCheck` of each type. -/
def ctChecks (total nf er opn both same : Bool) (Γ : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | T :: Ts => ctCheck total nf er opn both same Γ T && ctChecks total nf er opn both same Γ Ts
/-- `ctCheck` of the components of a dependent tuple but the last. -/
def ctCheckP (total nf er opn both same : Bool) (Γ : List (Id × Ty)) : List Param → Bool
  | [] => true
  | .Param x T :: ps => ctCheck total nf er opn both same Γ T &&
    (both || foTy ss (foSorts cs ss) (erase T) && foKeys cs ss (erase T)) && ctCheckP total nf er opn both false ((x, T) :: Γ) ps
end

/-- **The check of the contracts inside a type**: its predicates type check, and the parameters of
its function types are of types whose values their typings tell. With `opn`, the program doesn't
compare functions, so that values of one class are of one class with the answers of `openAns`
too. -/
def ctOk (total nf opn : Bool) (T : Ty) : Bool := ctCheck cs ss GT total nf true opn true true [] T
end

mutual
/-- The predicates of the refinements anywhere in a type. -/
def tyPreds : Ty → List Expr
  | .RefinementType _ B p => p :: tyPreds B
  | .TupleType Ts | .ADTType _ Ts => tysPreds Ts
  | .FunctionType As U => tysPreds As ++ tyPreds U
  | .PiType ps U | .SigmaType ps U => paramsPreds ps ++ tyPreds U
  | .SetType T | .BagType T => tyPreds T
  | .MapType K V => tyPreds K ++ tyPreds V
  | _ => []
/-- `tyPreds` of each type. -/
def tysPreds : List Ty → List Expr
  | [] => []
  | T :: Ts => tyPreds T ++ tysPreds Ts
/-- `tyPreds` of the type of each parameter. -/
def paramsPreds : List Param → List Expr
  | [] => []
  | .Param _ T :: ps => tyPreds T ++ paramsPreds ps
end

end Inox.Joined
