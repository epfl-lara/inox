/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTypes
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
# The kinds and types of values with function values that the query tells apart by their classes

The query compares arguments of function values by the values that they are lowered to, with the
codes of the classes of the function values inside. `ck` says at which kinds and types two values
that are lowered to equal ones are of one class (`Inox/Joined/KindClasses.lean`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

mutual
/-- The kind `k` of values of the erased type `T` whose class the query knows from the values that
they are lowered to: function values at kinds that `Fn` accepts, values of first-order types and
kinds, of datatypes of `G`, tuples and sets of such values, maps of primitive keys to such values,
and the instances of datatypes that `D` accepts, each with the datatype and the type arguments that
it is an instance at. -/
def ck (cs : List Constructor) (ss : List ADTSort) (G : Id → Bool) (Fn : LK → Ty → Bool)
    (D : Id → Id → List Ty → Bool) : LK → Ty → Bool
  | .tuple ks, .TupleType Ts => cks cs ss G Fn D ks Ts
  | .data i, .ADTType s tps => D i s tps ||
      G i && (foTy ss (foSorts cs ss) (.ADTType s tps) && foKeys cs ss (.ADTType s tps))
  | .mset A k, .SetType T => ck cs ss G Fn D k T ||
      foK G (.mset A k) && (foTy ss (foSorts cs ss) (.SetType T) && foKeys cs ss (.SetType T))
  | .mmap A B k w, .MapType K V =>
      foK G k && A.any countless && (keyTy K && countless K) && ck cs ss G Fn D w V ||
      foK G (.mmap A B k w) && (foTy ss (foSorts cs ss) (.MapType K V) && foKeys cs ss (.MapType K V))
  | k, .FunctionType Ts U => Fn k (.FunctionType Ts U)
  | k, T => foK G k && (foTy ss (foSorts cs ss) T && foKeys cs ss T)
/-- `ck` of each kind and of the type at its position. -/
def cks (cs : List Constructor) (ss : List ADTSort) (G : Id → Bool) (Fn : LK → Ty → Bool)
    (D : Id → Id → List Ty → Bool) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => ck cs ss G Fn D k T && cks cs ss G Fn D ks Ts
  | _, _ => false
end

/-- The datatype `s`, whose instance at the type arguments `tps` is `i`, has no equality of its own,
and `K` gives the fields of its constructors kinds at these type arguments, those of the instance
`i`, that are of `ck` at the types of the fields. -/
def ckSort (P : Program) (G : Id → Bool) (Fn : LK → Ty → Bool) (D : Id → Id → List Ty → Bool)
    (K : Id → List Ty → Option (Id × List LK)) (i s : Id) (tps : List Ty) : Bool :=
  !sortEq (pSs P) s && (pCs P).all fun | .Constructor c s' _ => s' != s ||
    (match K c tps, ctorTys (pCs P) (pSs P) s tps c with
      | some (i', ks), some Fs => i' == i && cks (pCs P) (pSs P) G Fn D ks (erase_all Fs)
      | _, _ => false)

end Inox.Joined
