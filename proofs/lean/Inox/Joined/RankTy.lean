/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
public import Inox.Joined.KnownTy
public import Inox.Quotient.Match
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The ranks of types

Inox gives a function value its type if its results have theirs, and if it takes arguments that are
the same to results that are the same (`congruent`). `rankedOk` checks a list of types, each with a
rank and a `Mark`: for the types that values of type-checked closures must have, and for those whose
values must be told apart by what evaluation finds of them (`SameTyW`), which asks in turn that the
parameters of their functions have their types. Both are proved by one induction on the
ranks (`typed_of_tcad_terminates`). `rankTypes` collects such a list from a type: for enough steps
and a rank that is large enough, at types from which finitely many types are reached, and none of
whose function values has a result that holds a function value of its own type, at any depth.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The equality of types is decided by `tyBeq`. -/
local instance tyDecEq : DecidableEq Ty := fun a b =>
  if h : tyBeq a b = true then .isTrue (tyBeq_eq a b h)
  else .isFalse fun e => h (e ▸ tyBeq_refl a)

/-- The types of the parts of the values of a type, outside of functions. -/
def holdTys (cs : List Constructor) (ss : List ADTSort) : Ty → List Ty
  | .TupleType Ts => Ts
  | .SetType T | .BagType T => [T]
  | .MapType K V => [K, V]
  | .ADTType s tps => cs.flatMap fun
    | .Constructor c _ _ => ((ctorTys cs ss s tps c).map erase_all).getD []
  | _ => []

/-- Types whose values are values of type-checked closures for any answers that agree with
determination: those of `HasTyOk` whose data types reach no sort with an equality of its own
(`eqFreeB`), and those of `knTy`. -/
def opensTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  decide (erase T = T) && (HasTyOk ss T && eqFreeB cs ss T || knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T)

/-- What `rankedOk` checks of a type: that values of type-checked closures have it (`typed`), that
its values are told apart by what evaluation finds of them, as arguments (`arg`) or as results
(`res`, where `sets` says whether sets of values that hold functions are among them), or that the
equality compares its values without closures by their normal forms (`cmp`). -/
inductive Mark where
  | typed | arg | res (sets : Bool) | cmp
deriving DecidableEq

/-- Types with their ranks and marks. -/
abbrev Ranks := List (Nat × Mark × Ty)

/-- What `rankedOk` asks of a type `T` whose values must have the type, at the rank `n`: the parts
of its values have theirs at the rank `n`, the results of its function values at a smaller one, and
the arguments and the results of its function values are told apart at the rank `n`. -/
def typedOk (cs : List Constructor) (ss : List ADTSort) (L : Ranks) (n : Nat) (T : Ty) : Bool :=
  (holdTys cs ss T).all (fun U => decide ((n, .typed, U) ∈ L)) && match T with
    | .FunctionType Ts U => L.any (fun (m, b, V) => decide (m < n) && decide (b = .typed) && decide (V = U)) &&
        decide ((n, .res (foTys ss (foSorts cs ss) Ts && Ts.all (foKeys cs ss)), U) ∈ L) &&
        Ts.all fun V => decide ((n, .arg, V) ∈ L) && opensTy cs ss V
    | _ => true

/-- What `rankedOk` asks of a type `T` whose values must be told apart by what evaluation finds of
them, at the rank `n`: that it is first-order, or that the parts of its values and the results of its
function values are told apart, and the parameters of the latter have their types at a smaller
rank; the keys of maps must be first-order, and maps must have keys of infinite types (`foKeys`).
Results may be data of an equality of `eqs`. -/
def toldOk (cs : List Constructor) (ss : List ADTSort) (eqs : Id → Bool) (L : Ranks) (n : Nat) (b : Mark)
    (T : Ty) : Bool :=
  foTy ss (foSorts cs ss) T && foKeys cs ss T || match T with
    | .TupleType Ts => Ts.all fun U => decide ((n, b, U) ∈ L)
    | .ADTType s _ => if sortEq ss s = true then decide (b ≠ .arg) && eqs s else
        (holdTys cs ss T).all fun U => decide ((n, b, U) ∈ L)
    | .MapType K V => foTy ss (foSorts cs ss) K && foKeys cs ss (.MapType K V) && decide ((n, b, V) ∈ L) &&
        (decide (b ≠ .arg) || decide ((n, .cmp, V) ∈ L))
    | .SetType V => foKeys cs ss (.SetType V) && decide (b ≠ .res false) && decide ((n, b, V) ∈ L) &&
        decide ((n, .cmp, V) ∈ L)
    | .FunctionType Ts U => decide ((n, b, U) ∈ L) && Ts.all fun V => opensTy cs ss V &&
        L.any fun (m, b, W) => decide (m < n) && decide (b = .typed) && decide (W = V)
    | _ => false

/-- What `rankedOk` asks of a type `T` of the mark `cmp`. -/
def cmpOk (cs : List Constructor) (ss : List ADTSort) (L : Ranks) (n : Nat) (T : Ty) : Bool :=
  foTy ss (foSorts cs ss) T && foKeys cs ss T || match T with
    | .TupleType Ts => Ts.all fun U => decide ((n, .cmp, U) ∈ L)
    | .ADTType s _ => !sortEq ss s &&
        (holdTys cs ss T).all fun U => decide ((n, .cmp, U) ∈ L)
    | .MapType K V => foTy ss (foSorts cs ss) K && foKeys cs ss (.MapType K .UnitType) &&
        decide ((n, .cmp, V) ∈ L)
    | .SetType V => decide ((n, .cmp, V) ∈ L)
    | .FunctionType _ _ => true
    | _ => false

/-- The ranked types `L` hold the types that `typedOk`, `toldOk` and `cmpOk` ask for. The equalities
of the sorts of `eqs` are taken to be reflexive. -/
def rankedOk (cs : List Constructor) (ss : List ADTSort) (eqs : Id → Bool) (L : Ranks) : Bool :=
  L.all fun
    | (n, .typed, T) => typedOk cs ss L n T
    | (n, .cmp, T) => cmpOk cs ss L n T
    | (n, b, T) => toldOk cs ss eqs L n b T

/-- The types that `typedOk`, `toldOk` and `cmpOk` ask for. -/
def rankNext (cs : List Constructor) (ss : List ADTSort) : Nat × Mark × Ty → Ranks
  | (n, .typed, .FunctionType Ts U) =>
    (n - 1, .typed, U) :: (n, .res (foTys ss (foSorts cs ss) Ts && Ts.all (foKeys cs ss)), U) :: Ts.map fun V => (n, .arg, V)
  | (n, .typed, T) => (holdTys cs ss T).map fun U => (n, .typed, U)
  | (n, b, T) => if foTy ss (foSorts cs ss) T = true then [] else match T with
    | .FunctionType Ts U =>
      if b = .cmp then [] else (n, b, U) :: Ts.map fun V => (n - 1, .typed, V)
    | .MapType _ V => (n, b, V) :: if b = .arg then [(n, .cmp, V)] else []
    | .SetType V => [(n, b, V), (n, .cmp, V)]
    | .ADTType s _ => if sortEq ss s = true then [] else (holdTys cs ss T).map fun U => (n, b, U)
    | T => (holdTys cs ss T).map fun U => (n, b, U)

/-- The types that the types `w` reach, with their ranks, added to `L`, in some steps. -/
def rankClose (cs : List Constructor) (ss : List ADTSort) : Nat → Ranks → Ranks → Ranks
  | 0, _, L | _ + 1, [], L => L
  | k + 1, r :: w, L =>
    if r ∈ L then rankClose cs ss k w L else rankClose cs ss k (rankNext cs ss r ++ w) (r :: L)

/-- The ranked types that `T` reaches at the rank `n`, in `k` steps, if `rankedOk` accepts them. -/
def rankTypes (cs : List Constructor) (ss : List ADTSort) (eqs : Id → Bool) (k n : Nat)
    (T : Ty) : Option Ranks :=
  let L := rankClose cs ss k [(n, .typed, T)] []
  if (n, .typed, T) ∈ L ∧ rankedOk cs ss eqs L = true then some L else none

/-- The sort `s` has no invariant, and the fields of its constructors have no refinement. -/
def bareSort (cs : List Constructor) (ss : List ADTSort) (s : Id) : Bool :=
  (cs.all fun | .Constructor _ s' fs => s' != s || Quotient.simpleA (param_types fs)) &&
    match lookup_sort ss s with
    | .Ok (.Sort _ _ inv _) => inv.isNone
    | _ => false

/-- The datatypes among the ranked types `L` are of sorts of `bareSort`. -/
def bareTypes (cs : List Constructor) (ss : List ADTSort) (L : Ranks) : Bool :=
  L.all fun
    | (_, .typed, .ADTType s _) => bareSort cs ss s
    | _ => true

/-- The types that `T` reaches are ranked (`rankTypes`), their data has no invariants and refinements,
and is of fields of `HasTyOk`; none is of functions, unless they are partial (`part`). Function
values may return data of the sorts of `eqs`, whose equalities are taken to be reflexive. -/
def rankTy (cs : List Constructor) (ss : List ADTSort) (eqs : Id → Bool) (part : Bool)
    (T : Ty) : Bool :=
  (cs.all fun | .Constructor _ _ fs => HasPsOk ss fs) && match rankTypes cs ss eqs 2000 8 T with
    | some L => bareTypes cs ss L && (part || L.all fun
        | (_, .typed, .FunctionType _ _) => false
        | _ => true)
    | none => false

/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial (`typed_of_tcv`): of `flatTy`, or of ranked types (`rankTy`). -/
def typedTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  flatTy cs ss T || rankTy cs ss (fun _ => false) true T

/-- A type of `typedTy` whose values keep no function values: they are those of type-checked
closures, as Inox types them, where functions are total too. -/
def totalTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  noFun T && flatTy cs ss T || rankTy cs ss (fun _ => false) false T

end Inox.Joined
