/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ByResults
public import Inox.Joined.FcTy
public import Inox.Joined.KnownSorts
public import Inox.Joined.TightTy
public import Inox.Joined.FoKeys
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
when they are of one class (`Inox/Joined/ExtFo.lean`): first-order types, tuples, datatypes without
an equality of their own that don't come back to themselves through the result of a function, and types
of functions, curried ones included, whose parameters are of the types of `fcTy`: the
primitive types, type parameters, tuples, sets and maps of such types, and datatypes without
invariants, custom equalities nor refined fields, whose fields are of such types. Where functions are partial, or the classes go by results, the parameters may also be functions
between such types, of any order, tuples of these, and datatypes and maps that hold such functions
(`knR`).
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
the sorts `ss`: of `fcTy`, and, where functions are partial or the classes go by results, of
`knR`. Where they go by results, the function values of the types that `T` is made of all terminate: none of
these is of `lo` (`tightTy`). -/
def toldTy (lo : List Ty) (part on : Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (fcTy ss (fcSorts cs ss) (fun _ => true) T && foKeys cs ss T ||
    (part || on) && knR on cs ss T) && (!on || tightTy lo cs ss T)

theorem toldTy_tight {lo : List Ty} {part : Bool} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : toldTy lo part true cs ss T = true) : tightTy lo cs ss T = true := by
  simpa only [toldTy, Bool.not_true, Bool.false_or, Bool.and_eq_true] using (Bool.and_eq_true_iff.1 h).2

theorem toldTy_cases {lo : List Ty} {part on : Bool} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : toldTy lo part on cs ss T = true) :
      fcTy ss (fcSorts cs ss) (fun _ => true) T = true ∧ foKeys cs ss T = true ∨
      (part = true ∨ on = true) ∧ knR on cs ss T = true := by
  have h := (Bool.and_eq_true_iff.1 h).1
  simpa only [Bool.or_eq_true, Bool.and_eq_true] using h

/-- The types of `toldTy` are first-order, or of `knR`. -/
theorem toldTy_fo {lo : List Ty} {part on : Bool} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : toldTy lo part on cs ss T = true) : 
      foTy ss (foSorts cs ss) T = true ∧ foKeys cs ss T = true ∨ knR on cs ss T = true := by
  rcases toldTy_cases h with ⟨h, hk⟩ | h
  · exact .inl ⟨fc_fo h, hk⟩
  · exact .inr h.2

/-- The types of `toldTy` have no refinements. -/
theorem toldTy_erase {lo : List Ty} {part on : Bool} {P : Program} {T : Ty}
    (h : toldTy lo part on (pCs P) (pSs P) T = true) : erase T = T := by
  rcases toldTy_cases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact fc_erase h
  · exact knR_erase T h

/-! ## Types by their results

A type of functions is compared by the results of its functions, a tuple and a datatype by the values that
they hold. A datatype may hold functions, and itself, but may not come back to itself through the
result of a function: when two such values are equal needn't be determined. -/

mutual
/-- First-order types, tuples, types of functions whose parameters are of `arg`, curried ones included,
and the datatypes of `A`, given the constructors `cs` and the sorts `ss`. -/
def byRes (arg A : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all arg && byRes arg A cs ss U
  | .TupleType Ts => byResAll arg A cs ss Ts
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T || A T
/-- `byRes` of each type. -/
def byResAll (arg A : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => byRes arg A cs ss T && byResAll arg A cs ss Ts
end

theorem byResAll_iff {arg A : Ty → Bool} {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    byResAll arg A cs ss Ts = true ↔ ∀ T ∈ Ts, byRes arg A cs ss T = true
  | [] => by simp [byResAll]
  | T :: Ts => by simp [byResAll, byResAll_iff (Ts := Ts)]

/-- The types of the fields of the datatype `T`, without refinements. -/
def fieldTysOf (cs : List Constructor) (ss : List ADTSort) : Ty → List Ty
  | .ADTType s tps => cs.flatMap fun | .Constructor c _ _ => match ctorTys cs ss s tps c with
    | some Fs => erase_all Fs
    | none => []
  | _ => []

/-- The datatypes `Gs` with those of their fields that aren't first-order, `n` deep. -/
def fieldFamily (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty
  | 0, Gs => Gs
  | n + 1, Gs =>
    let Fs := (Gs.flatMap (fieldTysOf cs ss)).filter fun F =>
      (F matches .ADTType _ _) && !(foTy ss (foSorts cs ss) F && foKeys cs ss F) && !Gs.any (tyBeq F)
    if Fs.isEmpty then Gs else
      fieldFamily cs ss n (Fs.foldl (fun Gs F => if Gs.any (tyBeq F) then Gs else Gs ++ [F]) Gs)

/-- The types `Gs` are datatypes without an equality of their own, each field of which is of one of
them or of `ok`. -/
def familyOk (cs : List Constructor) (ss : List ADTSort) (ok : Ty → Bool) (Gs : List Ty) : Bool :=
  Gs.all fun T => (match T with | .ADTType s _ => !sortEq ss s | _ => false) &&
    (fieldTysOf cs ss T).all fun F => Gs.any (tyBeq F) || ok F

/-- The datatypes of a family of `familyOk` whose other fields are of `byRes`, with the datatypes that
the results of functions hold at a depth below `n`. -/
def byResData (arg : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T =>
    let Gs := fieldFamily cs ss 100 [T]
    Gs.any (tyBeq T) && familyOk cs ss (byRes arg (byResData arg cs ss n) cs ss) Gs

/-- The types whose values are compared by their results, where the parameters of the functions are of
`arg`: `byRes` with the datatypes of `byResData`. -/
def byResults (arg : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  byRes arg (byResData arg cs ss 8) cs ss T

theorem mem_of_any_tyBeq {Gs : List Ty} {T : Ty} (h : Gs.any (tyBeq T) = true) : T ∈ Gs := by
  obtain ⟨G, hG, h⟩ := List.any_eq_true.mp h
  rwa [tyBeq_eq _ _ h]

theorem mem_fieldTysOf {cs : List Constructor} {ss : List ADTSort} {s c : Id} {tps Fs : List Ty} {F : Ty}
    (h : ctorTys cs ss s tps c = some Fs) (hF : F ∈ erase_all Fs) : F ∈ fieldTysOf cs ss (.ADTType s tps) := by
  have hc : ∃ s' fs, .Constructor c s' fs ∈ cs := by
    simp only [ctorTys] at h
    split at h
    · next hl _ =>
      obtain ⟨hm, s', fs, he⟩ := Inox.Simplified.lookup_ctor_mem hl
      exact ⟨s', fs, he ▸ hm⟩
    · cases h
  obtain ⟨s', fs, hc⟩ := hc
  exact List.mem_flatMap.mpr ⟨_, hc, by simpa only [h] using hF⟩

section
variable {arg : Ty → Bool} {cs : List Constructor} {ss : List ADTSort} {M : Ty → Prop}
  (fo : ∀ {T}, foTy ss (foSorts cs ss) T = true → foKeys cs ss T = true → M T)
  (tuple : ∀ {Ts}, (∀ T ∈ Ts, M T) → M (.TupleType Ts))
  (fn : ∀ {Ts U}, (∀ T ∈ Ts, arg T = true) → M U → M (.FunctionType Ts U))
include fo tuple fn

theorem byRes_rec {A : Ty → Bool} (hA : ∀ {T}, A T = true → M T) :
    ∀ {T : Ty}, byRes arg A cs ss T = true → M T
  | .FunctionType Ts U, h => by
    simp only [byRes, Bool.and_eq_true, List.all_eq_true] at h
    exact fn h.1 (byRes_rec hA h.2)
  | .TupleType Ts, h => by
    simp only [byRes, byResAll_iff] at h
    exact tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      byRes_rec hA (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [byRes, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => fo h.1 h.2) hA

variable (adt : ∀ (G : Ty → Prop) {T : Ty}, G T →
    (∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq ss s = false) →
    (∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
      ctorTys cs ss s tps c = some Fs → F ∈ erase_all Fs → ¬G F → M F) → M T)
include adt

theorem byResData_rec : ∀ (n : Nat) {T : Ty}, byResData arg cs ss n T = true → M T
  | 0, _, h => by simp [byResData] at h
  | n + 1, T, h => by
    simp only [byResData, familyOk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hT, h⟩ := h
    generalize fieldFamily cs ss 100 [T] = Gs at hT h
    refine adt (· ∈ Gs) (mem_of_any_tyBeq hT) (fun {U} hU => ?_) fun {s tps c Fs F} hG hc hF hn => ?_
    · have hU := (h U hU).1
      split at hU
      · exact ⟨_, _, rfl, by simpa using hU⟩
      · cases hU
    · have hF := (Bool.or_eq_true _ _).mp ((h _ hG).2 F (mem_fieldTysOf hc hF))
      exact byRes_rec fo tuple fn (byResData_rec n) (hF.resolve_left fun h => hn (mem_of_any_tyBeq h))

/-- What holds of the types by the rules that make them holds of those of `byResults`. -/
theorem byResults_rec {T : Ty} (h : byResults arg cs ss T = true) : M T :=
  byRes_rec fo tuple fn (byResData_rec fo tuple fn adt 8) h

end

/-! ## Types by their results, one direction

Values with the same results are of one class also where a datatype comes back to itself through the result of
a function. So the types are those of a family closed under what their values are made of. -/

/-- First-order types whose values the normal forms compare. -/
def resFo (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  foTy ss (foSorts cs ss) T && foKeys cs ss T

/-- The types that the values of `T` are made of: results of functions, components, and fields. -/
def madeOf (cs : List Constructor) (ss : List ADTSort) : Ty → List Ty
  | .FunctionType _ U => [U]
  | .TupleType Ts => Ts
  | T => fieldTysOf cs ss T

/-- The types `Gs` with those that their values are made of, except first-order ones, `n` deep. -/
def madeFamily (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty
  | 0, Gs => Gs
  | n + 1, Gs =>
    let Fs := (Gs.flatMap (madeOf cs ss)).filter fun F => !resFo cs ss F && !Gs.any (tyBeq F)
    if Fs.isEmpty then Gs else
      madeFamily cs ss n (Fs.foldl (fun Gs F => if Gs.any (tyBeq F) then Gs else Gs ++ [F]) Gs)

/-- The type `T` is first-order, or a tuple, a type of functions whose parameters are of `arg`, or a datatype
without an equality of its own, and is made of types of `Gs`. -/
def madeIn (arg : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (Gs : List Ty) (T : Ty) : Bool :=
  resFo cs ss T || (madeOf cs ss T).all (fun F => resFo cs ss F || Gs.any (tyBeq F)) &&
    match T with
    | .FunctionType Ts _ => Ts.all arg
    | .TupleType _ => true
    | .ADTType s _ => !sortEq ss s
    | _ => false

/-- The types whose values are of one class where they have the same results, where the parameters of the
functions are of `arg`. -/
def byResultsTo (arg : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  let Gs := madeFamily cs ss 16 [T]
  Gs.any (tyBeq T) && Gs.all (madeIn arg cs ss Gs)

/-- First-order types, tuples, types of functions whose parameters are of `toldTy`, curried ones
included, and datatypes that hold such values (`byResults`), given the constructors `cs` and the sorts
`ss`. -/
def extTyOf (lo : List Ty) (part on : Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  byResults (toldTy lo part on cs ss) cs ss T

/-- `extTyOf` of a program. -/
def extTy [ByResults] (P : Program) : Ty → Bool := extTyOf ByResults.looses (partFns P) ByResults.on (pCs P) (pSs P)

/-- As `extTy`, of datatypes that may come back to themselves through the result of a function too:
extensionally equal values of such a type are of one class (`csame_of_ext`). -/
def extTo [ByResults] (P : Program) : Ty → Bool :=
  byResultsTo (toldTy ByResults.looses (partFns P) ByResults.on (pCs P) (pSs P)) (pCs P) (pSs P)

/-- The types of `toldTy` in the program. -/
abbrev Told (P : Program) (T : Ty) : Prop := toldTy [] (partFns P) false (pCs P) (pSs P) T = true

/-- The types of `toldTy` in the program, where the classes go by results too: those that the
semantics gives exactly the values that the classes speak of. -/
abbrev ToldR [ByResults] (P : Program) (T : Ty) : Prop :=
  toldTy ByResults.looses (partFns P) ByResults.on (pCs P) (pSs P) T = true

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
      eqLK E E (.data i) && foTy ss (foSorts cs ss) (.ADTType s' tps) && foKeys cs ss (.ADTType s' tps)
  | .mset A k, .SetType T => xk cs ss E Fn D k T ||
      eqLK E E (.mset A k) && foTy ss (foSorts cs ss) (.SetType T) && foKeys cs ss (.SetType T)
  | k, T => eqLK E E k && foTy ss (foSorts cs ss) T && foKeys cs ss T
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
