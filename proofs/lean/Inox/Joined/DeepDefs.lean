/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ContractDefs
public import Inox.Joined.ExtTypes
public import Inox.Joined.TypedTy
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.RankTy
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
# Checks of the types of arguments that hold function values

The checks of the types of parameters whose arguments hold function values in sets, maps and tuples,
which the typing symbols of the query decide (`Inox.Joined.param_typed_deep`), and of the kinds of the
lowerings of such arguments with the types of the query (`rk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

mutual
/-- The types of function values in the erased type are none of `qf`, up to those in the fields of
data, which has none. -/
def noDflt (cs : List Constructor) (ss : List ADTSort) (qf : Ty → Bool) : Ty → Bool
  | .FunctionType Ts U => !qf (erase (.FunctionType Ts U))
  | .TupleType Ts => noDflts cs ss qf Ts
  | .SetType T => noDflt cs ss qf T
  | .MapType _ B => noDflt cs ss qf B
  | .ADTType s tps => foTy ss (foSorts cs ss) (.ADTType s tps)
  | _ => true
/-- `noDflt` of each type. -/
def noDflts (cs : List Constructor) (ss : List ADTSort) (qf : Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => noDflt cs ss qf T && noDflts cs ss qf Ts
end

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
  (total nf opn : Bool)

mutual
/-- The check of `typed_of_low`: the contracts of the type are in the elements of its sets, the values
of its maps, whose keys are of a first-order type without contracts, the components of its tuples,
and in types of `ctOk`. -/
def deepOk : Ty → Bool
  | .RefinementType x B p => deepOk B && predCheck cs ss GT [(x, B)] p
  | .TupleType Ts => deepOks Ts
  | .SetType A => deepOk A
  | .MapType A B => isErased A && (foTy ss (foSorts cs ss) A && foKeys cs ss A) && deepOk B
  | T => ctOk cs ss GT total nf opn T
/-- `deepOk` of each type. -/
def deepOks : List Ty → Bool
  | [] => true
  | T :: Ts => deepOk T && deepOks Ts
end
end

mutual
/-- The values of the type hold a function value each: a map holds its default value. The semantics
doesn't compare such values as elements of a set. -/
def fnEl : Ty → Bool
  | .FunctionType _ _ => true
  | .TupleType Ts => fnEls Ts
  | .MapType _ V => fnEl V
  | _ => false
/-- `fnEl` of one of the types. -/
def fnEls : List Ty → Bool
  | [] => false
  | T :: Ts => fnEl T || fnEls Ts
end

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial: of `typedPart`, and tuples, sets and maps of such types, where the elements
of a set and the keys of a map are primitive or hold a function value each, which makes them distinct
for the semantics. -/
def deepTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => deepTys cs ss Ts
  | .SetType T => deepTy cs ss T && (keyTy T || fnEl T)
  | .MapType K V => deepTy cs ss K && keyTy K && deepTy cs ss V
  | T => typedPart cs ss T
/-- `deepTy` of each type. -/
def deepTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => deepTy cs ss T && deepTys cs ss Ts
end

/-- The primitive types that Inox and the query have both. -/
def bothPrim : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

/-- The type of the elements of a type of sets that may be unknown. -/
def elemO : Option Ty → Option Ty
  | some (.SetType T) => some T
  | _ => none

/-- The types of the components of tuples of a type that may be unknown, of the kinds `ks`. -/
def compsO (ks : List LK) : Option Ty → List (Option Ty)
  | some (.TupleType Ts) => Ts.map some
  | _ => ks.map fun _ => none

mutual
/-- The values of the kind `k`, of the type `T` of the input where it is known, are lowered to values
of the type `A` of the query up to the types that sets, maps and constructions store. `Dk` accepts the
instances of datatypes at the types of the input with the datatypes of the query. -/
def rk (D : List Data) (Dk : Id → Option Ty → Id → Bool) : LK → Option Ty → Ty → Bool
  | .int, _, .IntegerType | .bool, _, .BooleanType | .real, _, .RealType | .str, _, .StringType
  | .code _, _, .IntegerType => true
  | .bv s w, _, .BVType s' w' => s == s' && w == w'
  | .char, _, .BVType s w => !s && w == 16
  | .rm, _, .BVType s w => !s && w == 3
  | .sbv w, _, .BVType s w' => !s && w == w'
  | .fp e m, _, .BVType s w => !s && e + m == w
  | .unit, _, .TupleType Ts => Ts.isEmpty
  | .wrap c, _, .ADTType s [] => wrapOk D c.2 s
  | .data i, T, .ADTType s [] => Dk i T s
  | .tuple ks, T, .TupleType As => rks D Dk ks (compsO ks T) As
  | .mset _ e, T, .SetType A => rk D Dk e (elemO T) A
  | .mmap _ _ k w, _, .MapType A B => rk D Dk k none A && rk D Dk w none B
  | .any, some T, A | .prim, some T, A => bothPrim T && tyBeq T A
  | _, _, _ => false
/-- `rk` position by position. -/
def rks (D : List Data) (Dk : Id → Option Ty → Id → Bool) : List LK → List (Option Ty) → List Ty → Bool
  | [], [], [] => true
  | k :: ks, T :: Ts, A :: As => rk D Dk k T A && rks D Dk ks Ts As
  | _, _, _ => false
end

/-- The types of the fields of the construction by `c` of a type that may be unknown, of the kinds
`ks`. -/
def fieldsO (cs : List Constructor) (ss : List ADTSort) (ks : List LK) (c : Id) : Option Ty → List (Option Ty)
  | some (.ADTType s tps) => match ctorTys cs ss s tps c with
    | some Fs => (erase_all Fs).map some
    | none => ks.map fun _ => none
  | _ => ks.map fun _ => none

/-- The instances of datatypes of `M`: each with a type of the input, or none, and a datatype of the
query. An entry without a type accepts values of any. -/
def rkIn (M : List (Id × Option Ty × Id)) (i : Id) (T : Option Ty) (s : Id) : Bool :=
  M.any fun (i', T', s') => i' == i && s' == s && match T', T with
    | none, _ => true
    | some U', some U => tyBeq U' U
    | some _, none => false

/-- The constructors of the instance of the entry are of the datatype of the query, of fields of
`rk` with the instances of `M`. The type arguments of the instance `i` are `tg i`. -/
def rkEnt (cs : List Constructor) (ss : List ADTSort) (K : CMap) (tg : Id → List Ty) (D : List Data)
    (M : List (Id × Option Ty × Id)) : Id × Option Ty × Id → Bool
  | (i, T, s) => cs.all fun
    | .Constructor c _ _ => match K.kinds c (tg i), K c (tg i) with
      | some (i', ks), some c' => i' != i || match findCtor D c' with
        | some (d, _, fs) => d.name == s && rks D (rkIn M) ks (fieldsO cs ss ks c T) (fs.map Prod.snd)
        | none => false
      | _, _ => true

/-- The entries of `M` that are of `rkEnt` with each other, looked for in `n` steps. -/
def rkFix (cs : List Constructor) (ss : List ADTSort) (K : CMap) (tg : Id → List Ty) (D : List Data) :
    Nat → List (Id × Option Ty × Id) → List (Id × Option Ty × Id)
  | 0, _ => []
  | n + 1, M => if M.all (rkEnt cs ss K tg D M) then M
    else rkFix cs ss K tg D n (M.filter (rkEnt cs ss K tg D M))

end Inox.Joined
