/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientCheck
public import Inox.Quotient.Table
import all Inox.Semantics

@[expose] public section

/-!
# The signature of a program with quotients

`withQuots` adds to a signature the functions that construct and read the quotients of the input
(`Quots`): the class function that each constructor of a quotient is lowered to at type arguments,
and the field that each function that reads a representation is lowered to at an instance. It keeps
only those that it finds to be of quotients of the input, so nothing is trusted of them. The graph `quotGraph` answers the class functions, and the others as another graph
does. `quotSig_of` proves what the lowering needs of the reading of quotients (`QuotSig`) of these.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (readFn readB readChosen classGraph readGraph resultGraph)

/-- The functions that the quotients of the input are lowered to. -/
structure Quots where
  /-- each constructor of a quotient at type arguments, with its class function -/
  abs : List (Id × List Ty × Id) := []
  /-- each function that reads the representation of the values of an instance, with the field that
  it is lowered to -/
  reads : List (Id × Id × Id) := []

/-- The class function of the constructor `c` at `tps`, which no other entry has. -/
def Quots.absAt (Q : Quots) (c : Id) (tps : List Ty) : Option Id :=
  match Q.abs.find? fun e => e.1 == c && tysEqB e.2.1 tps with
  | some (_, _, g) => match Q.abs.find? (·.2.2 == g) with
    | some (c', tps', _) => if c' == c && tysEqB tps' tps then some g else none
    | none => none
  | none => none

/-- The constructors of the instance `s` in `tab` are of quotients of one field, `sel`, of the kind
`k`, and are lowered to constructors of the field `f'` of `P`. -/
def readEntryB (Ps P : Program) (K : Id → List Ty → Option Id) (sel f' s : Id) (k : LK) :
    Id × List Ty × Id × List LK → Bool
  | (c, tps, s', ks) => s' != s || (match ks with | [k'] => LK.eqB k' k | _ => false) && (sort_equality Ps c).isSome &&
      ctorFieldB Ps c sel && match K c tps with
        | some c' => ctorFieldB P c' f'
        | none => true
where
  /-- The constructor `c` of `P` has the one field `f`. -/
  ctorFieldB : Program → Id → Id → Bool
    | .Program _ cs _ _ _ _, c, f => match lookup_ctor cs c with
      | .Ok (.Constructor c0 _ ps) => c0 == c && fieldNames ps == [f]
      | _ => false

/-- The signature `S` with the functions `Q` of the quotients of the input, where the constructors
at type arguments that have a kind are those of `tab`. -/
def withQuots (Ps P : Program) (S : LSig) (Q : Quots) (tab : List (Id × List Ty × Id × List LK)) :
    LSig :=
  { S with
    quots := fun c => (sort_equality Ps c).isSome
    quotf := fun f => Inox.Quotient.isRepB Ps f
    absf := fun c tps => match S.kinds c tps with
      | some (s, [k]) => if (sort_equality Ps c).isSome then
          (Q.absAt c tps).map fun g => (g, s, k) else none
      | _ => none
    reads := fun f s => match readB Ps f, Q.reads.find? (fun e => e.1 == f && e.2.1 == s),
        tab.find? (·.2.2.1 == s) with
      | some sel, some (_, _, f'), some (_, _, _, [k]) =>
        if tab.all (readEntryB Ps P S.ctors sel f' s k) then some (f', k) else none
      | _, _, _ => none }

/-- The graph that answers the class functions of `Q`, and the others as `G`. -/
noncomputable def quotGraph (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (Q : Quots)
    (G : Graph) : Graph := fun g =>
  match Q.abs.find? (·.2.2 == g) with
  | some (c, tps, _) => match S.kinds c tps with
    | some (s, [k]) => some (absBy S.cmap Cd C CT c tps s k)
    | _ => G g
  | none => G g

end Inox.Lowered
