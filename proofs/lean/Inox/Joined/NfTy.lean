/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# Types without functions

The types of `nfTy` are those of `foTy` and bags, anywhere in them, with sorts of any set `E` whose fields are of
such types. `nfSorts` computes the greatest one among the sorts that satisfy `q`. `Inox/Joined/NoFnTy.lean` proves
what this says of their values.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The types without functions and propositions whose sorts are of `E`. -/
def nfTy (E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType Ts => nfTys E Ts
  | .SetType T | .BagType T | .RefinementType _ T _ => nfTy E T
  | .MapType K W => nfTy E K && nfTy E W
  | .ADTType s tps => decide (s ∈ E) && nfTys E tps
  | .SigmaType ps T => nfTysP E ps && nfTy E T
  | .FunctionType _ _ | .PiType _ _ | .PropType => false
/-- `nfTy` of each type. -/
def nfTys (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => nfTy E T && nfTys E Ts
/-- `nfTy` of the type of each parameter. -/
def nfTysP (E : List Id) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => nfTy E T && nfTysP E ps
end

/-- The sort `s` satisfies `q`, and the fields of each of its constructors are of `nfTy` types, given the sorts
`E`. -/
def sortNf (q : Id → Bool) (cs : List Constructor) (E : List Id) (s : Id) : Bool :=
  q s && cs.all fun
    | .Constructor _ s' fs => s' != s || nfTys E (param_types fs)

/-- Removes, `k` times, the sorts of `E` that `sortNf` refuses given `E`. -/
def nfSortsIter (q : Id → Bool) (cs : List Constructor) : Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => nfSortsIter q cs k (E.filter (sortNf q cs E))

/-- The greatest set of sorts that `sortNf` accepts given the set. -/
def nfSorts (q : Id → Bool) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let E := nfSortsIter q cs (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if E.all (sortNf q cs E) then E else []

theorem nfSorts_nf {q : Id → Bool} {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (hs : s ∈ nfSorts q cs ss) : sortNf q cs (nfSorts q cs ss) s = true := by
  unfold nfSorts at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

end Inox.Joined
