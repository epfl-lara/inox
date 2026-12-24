/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ByResults
public import Inox.Joined.KnownSorts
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
# The types of function values whose extensional equalities the link lowers

Extensional equality compares the results of two function values at every argument that the
semantics gives the types of their parameters. The link lowers it to the equality of the codes of
their classes, which only compare results at arguments that are values of type-checked closures. At
the types of `extTy` these are the same arguments, and the results are extensionally equal exactly
when they are of one class (`Inox/Joined/ExtFo.lean`): first-order types, tuples, and types of
functions, curried ones included, whose parameters are of the types of `shTy`: the primitive types,
type parameters, tuples, sets of elements and maps of keys that the semantics compares as values,
and datatypes without invariants, custom equalities nor refined fields, whose fields are of such
types. Where functions are partial, or the classes go by results, the parameters may also be functions
between such types, of any order, and tuples of these (`knTy`), and, where the classes go by results,
datatypes that hold such functions (`knR`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- Whether the functions of the program are partial. -/
def partFns : Program → Bool
  | .Program _ _ _ _ _ ft => match ft with
    | .PartialFunctions => true
    | _ => false

theorem partFns_iff {P : Program} : partFns P = true ↔ Inox.Typing.PartialFns P := by
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases ft <;> simp [partFns, Inox.Typing.PartialFns]

theorem partFns_program (R : InputRead) : partFns R.program = !R.total := by
  cases h : R.total <;> simp [InputRead.program, partFns, h]

/-- Types that the semantics gives exactly the values of type-checked closures, given whether
functions are partial (`part`), whether the classes go by results (`on`), the constructors `cs` and
the sorts `ss`: of `shTy`, where functions are partial, of `knTy`, and, where the classes go by
results, of `knR`. -/
def toldTy (part on : Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  shTy ss (shSorts cs ss) true (fun _ => true) T ||
    part && knTy ss (shSorts cs ss) (tcvSorts cs ss) T || on && knR cs ss T

theorem toldTy_cases {part on : Bool} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : toldTy part on cs ss T = true) : shTy ss (shSorts cs ss) true (fun _ => true) T = true ∨
      part = true ∧ knTy ss (shSorts cs ss) (tcvSorts cs ss) T = true ∨
        on = true ∧ knR cs ss T = true := by
  simpa only [toldTy, Bool.or_eq_true, Bool.and_eq_true, or_assoc] using h

/-- The types of `toldTy` have no refinements. -/
theorem toldTy_erase {part on : Bool} {P : Program} {T : Ty}
    (h : toldTy part on (pCs P) (pSs P) T = true) : erase T = T := by
  rcases toldTy_cases h with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact sh_erase h
  · exact knTy_erase T h
  · exact knR_erase T h

mutual
/-- First-order types, tuples, and types of functions whose parameters are of `toldTy`, curried ones
included, given the constructors `cs` and the sorts `ss`. -/
def extTyOf (part on : Bool) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (toldTy part on cs ss) && extTyOf part on cs ss U
  | .TupleType Ts => extTysOf part on cs ss Ts
  | T => foTy ss (foSorts cs ss) T
/-- `extTyOf` of each type. -/
def extTysOf (part on : Bool) (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => extTyOf part on cs ss T && extTysOf part on cs ss Ts
end

theorem extTysOf_iff {part on : Bool} {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    extTysOf part on cs ss Ts = true ↔ ∀ T ∈ Ts, extTyOf part on cs ss T = true
  | [] => by simp [extTysOf]
  | T :: Ts => by simp [extTysOf, extTysOf_iff (Ts := Ts)]

/-- `extTyOf` of a program. -/
def extTy [ByResults] (P : Program) : Ty → Bool := extTyOf (partFns P) ByResults.on (pCs P) (pSs P)

/-- The types of `toldTy` in the program. -/
abbrev Told (P : Program) (T : Ty) : Prop := toldTy (partFns P) false (pCs P) (pSs P) T = true

/-- The types of `toldTy` in the program, where the classes go by results too: those that the
semantics gives exactly the values that the classes speak of. -/
abbrev ToldR [ByResults] (P : Program) (T : Ty) : Prop :=
  toldTy (partFns P) ByResults.on (pCs P) (pSs P) T = true

/-- Where the input has extensional equalities of function values, those of the type `T` are
compared by their codes: the type is of `extTy`. -/
def InputRead.extOk [ByResults] (R : InputRead) (T : Ty) : Bool := !R.extEq || extTy R.program (erase T)

/-! ## The kinds of tuples and datatypes with function values -/

open Inox.Lowered in
mutual
/-- The kind `k` of values of the erased type `T` whose extensional equality is the equality of the
values that they are lowered to: codes of function values that `Fn` accepts, values of first-order
types whose equality the lowering keeps, tuples and sets of such values, and the instances of
datatypes of `D`, with their sorts and type arguments. -/
def xk (cs : List Constructor) (ss : List ADTSort) (E : Id → Bool) (Fn : Id → Ty → Bool)
    (D : Id → Id → List Ty → Bool) : LK → Ty → Bool
  | .code g, T => Fn g T
  | .tuple ks, .TupleType Ts => xks cs ss E Fn D ks Ts
  | .data i, .ADTType s' tps => D i s' tps ||
      eqLK E E (.data i) && foTy ss (foSorts cs ss) (.ADTType s' tps)
  | .mset A k, .SetType T => xk cs ss E Fn D k T ||
      eqLK E E (.mset A k) && foTy ss (foSorts cs ss) (.SetType T)
  | k, T => eqLK E E k && foTy ss (foSorts cs ss) T
/-- `xk` of each kind and of the type at its position. -/
def xks (cs : List Constructor) (ss : List ADTSort) (E : Id → Bool) (Fn : Id → Ty → Bool)
    (D : Id → Id → List Ty → Bool) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => xk cs ss E Fn D k T && xks cs ss E Fn D ks Ts
  | _, _ => false
end

open Inox.Lowered in
/-- The datatype `s` at the type arguments `tps` has no equality of its own, and the fields of its
constructors are of kinds and types of `xk`. -/
def xSort (P : Program) (E : Id → Bool) (Fn : Id → Ty → Bool) (D : Id → Id → List Ty → Bool)
    (K : Id → List Ty → Option (Id × List LK)) (s : Id) (tps : List Ty) : Bool :=
  (pCs P).all fun | .Constructor c s' _ => s' != s || (sort_equality P c).isNone &&
    (match K c tps, ctorTys (pCs P) (pSs P) s tps c with
      | some (_, ks), some Fs => xks (pCs P) (pSs P) E Fn D ks (erase_all Fs)
      | _, _ => false)

end Inox.Joined
