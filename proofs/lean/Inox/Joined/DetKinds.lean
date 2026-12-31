/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PropKinds

@[expose] public section


/-!
# The kinds whose values are lowered to one value

A value of the input may be lowered to several values: the code of a function value that the query quantifies over
is any integer that stands for it, and a set is any list of its elements. The kinds of `detP` have values that are
lowered to one: primitive values, the codes of the other function values, and tuples and datatypes of these
(`vk_detP`, [`LamDet.lean`](LamDet.lean)).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

mutual
/-- The kinds whose values are lowered to one value of Logos, whatever their types: those of primitive
values, of the codes of the function values of the functions of `q`, and of the datatypes of `S`,
and tuples of these. -/
def detP (q S : Id → Bool) : LK → Bool
  | .int | .prim | .bool | .bv _ _ | .real | .str | .char | .unit | .sbv _ | .fp _ _ | .rm => true
  | .code h => q h
  | .data s => S s
  | .tuple ks => detPs q S ks
  | _ => false
/-- `detP` of each kind. -/
def detPs (q S : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => detP q S k && detPs q S ks
end

/-- The instances of datatypes of the input whose fields are of kinds of `detP`. -/
def Link.detSorts (L : Link) (R : InputRead) : List Id :=
  filterFix (fun S s => L.κ.all fun ((c, i), _) => match (L.sig R).kinds c (L.instTargs R i) with
      | some (s0, ks) => s0 != s || detPs (fun h => !L.jfTy (erase (L.dTy R h))) S.contains ks
      | none => true)
    (L.κ.length + 1) (L.κ.map (·.1.2))

/-- `detP` of the kinds of the link `L`: those of the codes of the function values that the query doesn't quantify
over, and of the datatypes of fields of such kinds. -/
def Link.detK (L : Link) (R : InputRead) (k : LK) : Bool :=
  detP (fun h => !L.jfTy (erase (L.dTy R h))) (L.detSorts R).contains k

end Inox.Joined
