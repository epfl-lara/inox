/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassTypes
import all Inox.Semantics

@[expose] public section

/-!
# The types of values of one class, with values that are the same

`ck` says at which kinds and types two values that are lowered to equal ones are of one class. `ckT` extends it to
tuples and datatypes that hold values of types whose values are the same where they are lowered to one value
(`toldB`), such as the bags of an encoded input, whose sort has an equality of its own, next to function values.
The elements of sets and the values of maps stay those of `ck`: a set compares its elements by their equality.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

mutual
/-- The kind `k` of values of the erased type `T` whose class the query knows from the values that they are lowered
to: those of `ck`, values of datatypes of `Td`, whose values are the same where they are lowered to one value,
tuples of such values, and the instances of datatypes that `DT` accepts. -/
def ckT (cs : List Constructor) (ss : List ADTSort) (G : Id → Bool) (Fn : LK → Ty → Bool)
    (D DT : Id → Id → List Ty → Bool) (Td : Ty → Bool) : LK → Ty → Bool
  | .tuple ks, .TupleType Ts => ckTs cs ss G Fn D DT Td ks Ts
  | .data i, .ADTType s tps => DT i s tps || Td (.ADTType s tps) || ck cs ss G Fn D (.data i) (.ADTType s tps)
  | k, T => ck cs ss G Fn D k T
/-- `ckT` of each kind and of the type at its position. -/
def ckTs (cs : List Constructor) (ss : List ADTSort) (G : Id → Bool) (Fn : LK → Ty → Bool)
    (D DT : Id → Id → List Ty → Bool) (Td : Ty → Bool) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => ckT cs ss G Fn D DT Td k T && ckTs cs ss G Fn D DT Td ks Ts
  | _, _ => false
end

/-- The datatype `s`, whose instance at the type arguments `tps` is `i`, has no equality of its own,
and `K` gives the fields of its constructors kinds at these type arguments, those of the instance
`i`, that are of `ckT` at the types of the fields. -/
def ckTSort (P : Program) (G : Id → Bool) (Fn : LK → Ty → Bool) (D DT : Id → Id → List Ty → Bool) (Td : Ty → Bool)
    (K : Id → List Ty → Option (Id × List LK)) (i s : Id) (tps : List Ty) : Bool :=
  !sortEq (pSs P) s && (pCs P).all fun | .Constructor c s' _ => s' != s ||
    (match K c tps, ctorTys (pCs P) (pSs P) s tps c with
      | some (i', ks), some Fs => i' == i && ckTs (pCs P) (pSs P) G Fn D DT Td ks (erase_all Fs)
      | _, _ => false)

end Inox.Joined
