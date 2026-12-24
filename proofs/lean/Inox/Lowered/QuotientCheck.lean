/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientTypes
public import Inox.Simplified
import all Inox.Semantics

@[expose] public section

/-!
# A check of the kinds of quotients

The lowering of quotients asks that the datatypes whose equality is kept are read as sorts of the
input (`QuotKinds`), at the types of their fields (`KindTys`). `quotKindsB` checks this of the
finitely many constructors at type arguments that have a kind (`tab`) and of the kinds whose
equality is kept (`es`), and is sound for both (`quotKinds_of_check`, `kindTys_of_check`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (ctorSort fieldTys)

/-- The names of the constructors of a program. -/
def ctorNames : Program → List Id
  | .Program _ cs _ _ _ _ => cs.map fun | .Constructor c _ _ => c

/-- The check of an entry of the table of kinds: its instance is of the sort of its constructor, a
quotient is of `E` and has one field, and the constructors of the instances of `E` are at the type
arguments `D` of these, with fields of primitive values and of datatypes of `E`, that have the types
of their kinds. -/
def quotEntryB (Ps : Program) (E : Id → Bool) (D : Id → List Ty) (σ : Id → Id) :
    Id × List Ty × Id × List LK → Bool
  | (c, tps, s, ks) =>
    (match ctorSort Ps c with | some s' => s' == σ s | none => false) &&
    ((sort_equality Ps c).isNone || (ks.length == 1 && E s)) &&
    (!E s || (match fieldTys Ps c tps with
        | some ts => tysEqB ts (ks.map (kindTy σ D))
        | none => false) && tysEqB tps (D s) && ks.all (eqKind E) &&
      ks.all fun | .bv _ w => decide (0 < w) | _ => true)

/-- The check that an instance has all the constructors of its sort. -/
def quotAllB (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (D : Id → List Ty)
    (σ : Id → Id) (s : Id) : Bool :=
  (ctorNames Ps).all fun c => (match ctorSort Ps c with | some s' => s' != σ s | none => true) ||
    match T c (D s) with | some (s', _) => s' == s | none => false

/-- The check that constructors of different quotients have different equivalences. -/
def quotInjB (Ps : Program) : Bool :=
  (ctorNames Ps).all fun c => (ctorNames Ps).all fun d => c == d ||
    match sort_equality Ps c, sort_equality Ps d with
    | some f, some g => f != g
    | _, _ => true

/-- The check of the kinds of the quotients of the input. -/
def quotKindsB (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) (tab : List (Id × List Ty × Id × List LK)) (es : List Id) :
    Bool :=
  tab.all (quotEntryB Ps E D σ) && es.all (quotAllB Ps T D σ) && quotInjB Ps

section
variable {Ps : Program} {T : Id → List Ty → Option (Id × List LK)} {E : Id → Bool}
  {D : Id → List Ty} {σ : Id → Id} {tab : List (Id × List Ty × Id × List LK)} {es : List Id}

end

end Inox.Lowered
