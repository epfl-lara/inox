/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Sound
public import Inox.EncodesSubst
public import Inox.KeySubst
public import Inox.KeyKindOf
public import Inox.KeyKindSubst
public import Inox.TypesFitCheck
public import Inox.BagInput.TyParams
public import Inox.Countable
public import Inox.Joined.FreeVars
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

set_option linter.unusedSectionVars false


/-!
# The encoder of a coverage

`Inox.Encoded.enc_encodes` encodes the expressions of a function that type checks, given an
encoder configuration `EncCfg` and the conditions `Fit` on it. A coverage `C` has a finite table
of the elements of bags, but the bodies of functions may build bags of any type, so the elements
are extended by an enumeration of all types (`tyCode`): the elements of `C` keep their numbers,
and the elements of any other type are numbered past them (`elemsAt`, `sigOf`). `K_of C` is the
configuration that numbers bags so.

`fitBase` says that the definitions of the input, but its functions, are those of the signature of the
coverage, and `fit_of_with` gives `Fit` from it and from the calls of functions (`FnsFit`), for the closures
without type bindings (`sub = []`). The invariant of a sort with type parameters is a function that
constructions call at their type arguments (`invGenIn`). It doesn't cover yet:

* closures whose environment binds type parameters, such as those that a generic function
  returns: the types of elements of `Fit` are those of every closure, but `TysAt` reads them in
  the environment of each;
* bag literals whose type of elements has refinements or dependent types inside a type of
  functions, which `Refines` doesn't relate to their erasure.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

set_option linter.unusedSectionVars false

/-! ## The types, numbered -/

/-- An injection of the types into the integers. -/
noncomputable def tyCode : Ty → Nat := Classical.choose (Countable.exists_injective_nat Ty)

theorem tyCode_inj : Function.Injective tyCode :=
  Classical.choose_spec (Countable.exists_injective_nat Ty)

/-- The type of a code. -/
noncomputable def tyOfCode (n : Nat) : Ty :=
  open Classical in if h : ∃ t, tyCode t = n then Classical.choose h else .IntegerType

theorem tyOfCode_tyCode (t : Ty) : tyOfCode (tyCode t) = t := by
  have h : ∃ u, tyCode u = tyCode t := ⟨t, rfl⟩
  simp only [tyOfCode, h, ↓reduceDIte]
  exact tyCode_inj (Classical.choose_spec h)

/-! ## The elements of a coverage, extended to all types -/

/-- The number of the elements of the coverage: the elements of other types are numbered past it. -/
def top (C : Coverage) : Nat := C.sig.elems.length

/-- The type of an element past the coverage: the elements `top C + 2 * tyCode u` are those of bags of
`u`, and the elements `top C + 2 * tyCode u + 1` those of `u` that no quantifier ranges over
(`passCode`). -/
noncomputable def elemCode (C : Coverage) (i : Nat) : Ty := tyOfCode ((i - top C) / 2)

/-- Whether an element past the coverage is one of those that no quantifier ranges over. -/
def isPass (C : Coverage) (i : Nat) : Bool := (i - top C) % 2 == 1

theorem elemCode_bag (C : Coverage) (u : Ty) : elemCode C (top C + 2 * tyCode u) = u := by
  simp only [elemCode, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega : 0 < 2), tyOfCode_tyCode]

theorem elemCode_pass (C : Coverage) (u : Ty) : elemCode C (top C + 2 * tyCode u + 1) = u := by
  simp only [elemCode, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [show (2 * tyCode u + 1) / 2 = tyCode u by omega, tyOfCode_tyCode]

theorem isPass_bag (C : Coverage) (u : Ty) : isPass C (top C + 2 * tyCode u) = false := by
  simp only [isPass, Nat.add_sub_cancel_left, Nat.mul_mod_right]; decide

theorem isPass_pass (C : Coverage) (u : Ty) : isPass C (top C + 2 * tyCode u + 1) = true := by
  simp only [isPass, Nat.add_assoc, Nat.add_sub_cancel_left, beq_iff_eq]; omega

/-- The elements of the coverage of the type `u`. -/
def indexOf (C : Coverage) (u : Ty) : Option Nat :=
  (C.elems.find? fun p => tyEq p.2 u && C.sig.sig.foElem p.1).map Prod.fst

/-- The elements of `indexOf` are first-order: bags of the types of elements that are only passed
around are those of the elements past the coverage. -/
theorem indexOf_fo {C : Coverage} {u : Ty} {i : Nat} (h : indexOf C u = some i) : C.sig.sig.foElem i = true := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (Bool.and_eq_true _ _ ▸ List.find?_some hp).2

/-- The elements of bags of the type `u`: those of the coverage, or the code of `u` past them. -/
noncomputable def bagOf (C : Coverage) (u : Ty) : Nat := (indexOf C u).getD (top C + 2 * tyCode u)

/-- The code of the element of bags of a type that the coverage hasn't. -/
theorem bagOf_code {C : Coverage} {u : Ty} (hi : indexOf C u = none) : elemCode C (bagOf C u) = u := by
  simp only [bagOf, hi, Option.getD_none, elemCode_bag]

theorem isPass_bagOf {C : Coverage} {u : Ty} (hi : indexOf C u = none) : isPass C (bagOf C u) = false := by
  simp only [bagOf, hi, Option.getD_none, isPass_bag]

/-- The elements of the coverage of the type `u` that are only passed around. -/
def indexNF (C : Coverage) (u : Ty) : Option Nat :=
  (C.elems.find? fun p => tyEq p.2 u && !C.sig.sig.foElem p.1).map Prod.fst

/-- The element of the type `u` past the coverage that no quantifier ranges over. -/
noncomputable def passCode (C : Coverage) (u : Ty) : Nat := top C + 2 * tyCode u + 1

/-- The elements of the type `u` that are only passed around: those of the coverage, or the one past
it that no quantifier ranges over. -/
noncomputable def passOf (C : Coverage) (u : Ty) : Nat := (indexNF C u).getD (passCode C u)

/-- Whether an element is only passed around: one of the coverage that isn't first-order, or one past
it that no quantifier ranges over (`passCode`). -/
def passedEl (C : Coverage) (i : Nat) : Bool := if i < top C then !C.sig.sig.foElem i else isPass C i

/-- The elements of bags aren't only passed around. -/
theorem passedEl_bagOf (C : Coverage) (u : Ty) : passedEl C (bagOf C u) = false := by
  cases hi : indexOf C u with
  | some i =>
    have hf := indexOf_fo hi
    have hlt : i < top C := by
      simp only [CSig.sig, Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1
    simp only [passedEl, bagOf, hi, Option.getD_some, hlt, ↓reduceIte, hf, Bool.not_true]
  | none =>
    simp only [passedEl, bagOf, hi, Option.getD_none, show ¬ top C + 2 * tyCode u < top C by omega,
      ↓reduceIte, isPass_bag]

/-- The elements that are only passed around are so. -/
theorem passedEl_passOf (C : Coverage) (hel : ∀ p ∈ C.elems, p.1 < top C) (u : Ty) :
    passedEl C (passOf C u) = true := by
  cases hi : indexNF C u with
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hpu := List.find?_some hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpu
    simp only [passedEl, passOf, hi, Option.getD_some, hel p (List.mem_of_find?_eq_some hp), ↓reduceIte,
      hpu.2, Bool.not_false]
  | none =>
    simp only [passedEl, passOf, hi, Option.getD_none, passCode,
      show ¬ top C + 2 * tyCode u + 1 < top C by omega, ↓reduceIte, isPass_pass]

/-- The elements of the coverage of a type, first-order or only passed around. -/
def indexTP (C : Coverage) (u : Ty) : Option Nat := (indexOf C u).or (indexNF C u)

/-- The sorts whose constructors the signature describes with type parameters. -/
def genOf (C : Coverage) (s : Id) : Bool := C.sig.pctors.any fun e => e.2.1 == s

/-- The type of the elements of a type of bags. -/
def elemOfBag : Ty → Ty
  | .BagType t => t
  | t => t

/-- The types of the elements of the bags in the values of the sort `s` at the type arguments `ts` that
depend on these, erased, with integers in place of all where `ts` aren't those of the sort. -/
def innerElems (C : Coverage) (s : Id) (ts : List Ty) : List Ty :=
  match C.kinds.inner.lookup s with
  | some (tps, bs) =>
    if tps.length == ts.length && bs.all fun b => tpsIn tps (elemOfBag b) then
      bs.map fun b => erase (subst_type (zip_params tps ts) (elemOfBag b))
    else bs.map fun _ => .IntegerType
  | none => []

/-- How many bags in the values of the sort `s` depend on its type arguments. -/
def innerCount (C : Coverage) (s : Id) : Nat := ((C.kinds.inner.lookup s).map (·.2.length)).getD 0

/-- The types of the elements of the bags in the values of the sort `s` that depend on its type parameters. -/
def sortBags (C : Coverage) (s : Id) : List Ty :=
  ((C.kinds.inner.lookup s).map (·.2.map fun b => erase (elemOfBag b))).getD []

/-- Whether `sortBags C s` are types of the type parameters `tparams` of the sort `s`. -/
def innerIn (C : Coverage) (s : Id) (tparams : List Id) : Bool :=
  match C.kinds.inner.lookup s with
  | some (tps, bs) => tps == tparams && bs.all fun b => tpsIn tps (elemOfBag b)
  | none => true

/-- An identifier that isn't one of `l`: longer than each of them. -/
def awayFrom (l : List Id) : Id := String.ofList (List.replicate ((l.map String.length).sum + 1) 'x')

theorem length_le_sum : ∀ {l : List Id} {s : Id}, s ∈ l → s.length ≤ (l.map String.length).sum
  | _ :: l, _, .head _ => by simp
  | _ :: l, _, .tail _ h => by have := length_le_sum h; simp only [List.map_cons, List.sum_cons]; omega

theorem awayFrom_not_mem (l : List Id) : awayFrom l ∉ l := fun h => by
  have := length_le_sum h
  simp [awayFrom] at this

/-- A variable that isn't free in `e`. -/
def freshOf (e : Expr) : Id := awayFrom (Inox.Joined.fvE e)

theorem freshOf_not_free (e : Expr) : occurs_free (freshOf e) e = false := by
  cases h : occurs_free (freshOf e) e
  · rfl
  · exact absurd (Inox.Joined.fvE_sound e h) (awayFrom_not_mem _)

/-- Erasure gives bags at the types of bags, possibly refined, only, of the erasures of the types of their elements. -/
theorem erase_elemBag : ∀ (u A : Ty), erase u = .BagType A → ∃ t, bagElemOf u = some t ∧ A = erase t := by
  intro u A h
  cases u <;> simp only [erase, reduceCtorEq] at h
  · exact ⟨_, rfl, (Ty.BagType.inj h).symm⟩
  · obtain ⟨t, ht, rfl⟩ := erase_elemBag _ _ h
    exact ⟨t, ht, rfl⟩

/-- The configuration of the encoder for the coverage `C`: bags are numbered by `bagOf`, their
trees have the erased types of the elements, type parameters are of the kinds of their own values, and
the sorts with type parameters are those of `C.sig.pctors`. -/
noncomputable def K0 (C : Coverage) : EncCfg where
  bag := bagOf C
  elemTy := erase
  tparam := .other
  gen := genOf C
  fresh := freshOf
  inner s ts := (innerElems C s ts).map fun u => .bag (bagOf C u)
  elemBag := erase_elemBag

theorem K0_inner (C : Coverage) (s : Id) (ts : List Ty) : ((K0 C).inner s ts).all bagKd = true := by
  simp [K0, bagKd]

/-- The types of functions, possibly refined: their values are closures. -/
def fnTy : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ t _ => fnTy t
  | _ => false

mutual
/-- Whether the kind of a type at `K0 C` has neither functions nor propositions in it (`fkTy_eq`). -/
def fkTy (C : Coverage) : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ | .PropType => false
  | .TupleType ts => fkTys C ts
  | .SetType t | .RefinementType _ t _ => fkTy C t
  | .MapType k v => fkTy C k && fkTy C v
  | .ADTType s ts => foOf C.sig s && (!genOf C s || fkTys C ts)
  | .SigmaType ps t => fkTysP C ps && fkTy C t
  | _ => true
def fkTys (C : Coverage) : List Ty → Bool
  | [] => true
  | t :: ts => fkTy C t && fkTys C ts
def fkTysP (C : Coverage) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => fkTy C t && fkTysP C ps
end

mutual
/-- Whether the bags of a type, in its kind at `K0 C`, have elements of kinds without functions
(`fkTy`) whose own bags are so: the elements of the other types past the coverage are only passed
around (`Sig.foElem`). The type arguments of the sorts with bags of their type parameters are such
types; the bags of the sorts themselves are checked once (`innerFo`). -/
def bagsFo (C : Coverage) : Ty → Bool
  | .BagType t => fkTy C (erase t) && bagsFo C t
  | .TupleType ts => bagsFos C ts
  | .SetType t | .RefinementType _ t _ => bagsFo C t
  | .MapType k v => bagsFo C k && bagsFo C v
  | .FunctionType ts t => bagsFos C ts && bagsFo C t
  | .ADTType s ts => !genOf C s || bagsFks C ts
  | .PiType ps t | .SigmaType ps t => bagsFoP C ps && bagsFo C t
  | _ => true
def bagsFos (C : Coverage) : List Ty → Bool
  | [] => true
  | t :: ts => bagsFo C t && bagsFos C ts
def bagsFoP (C : Coverage) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => bagsFo C t && bagsFoP C ps
def bagsFks (C : Coverage) : List Ty → Bool
  | [] => true
  | t :: ts => fkTy C t && bagsFo C t && bagsFks C ts
end

/-- The elements of the bags in the fields of the sorts with type parameters are of kinds without
functions whose own bags are so (`bagsFo`). -/
def innerFo (C : Coverage) : Bool :=
  C.kinds.inner.all fun e => e.2.2.all fun b => fkTy C (elemOfBag b) && bagsFo C (elemOfBag b)

mutual
/-- Whether a type has no sort with bags of its type parameters (`genOf`): the bags of its values are
then those that its kind shows. -/
def noGen (C : Coverage) : Ty → Bool
  | .TupleType ts => noGens C ts
  | .SetType t | .BagType t | .RefinementType _ t _ => noGen C t
  | .MapType k v => noGen C k && noGen C v
  | .FunctionType ts t => noGens C ts && noGen C t
  | .ADTType s ts => !genOf C s && noGens C ts
  | .PiType ps t | .SigmaType ps t => noGensP C ps && noGen C t
  | _ => true
def noGens (C : Coverage) : List Ty → Bool
  | [] => true
  | t :: ts => noGen C t && noGens C ts
def noGensP (C : Coverage) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noGen C t && noGensP C ps
end

/-- The types whose bags the encoder takes past those of the coverage: those that don't mention the
datatype of the encoder (`noBag`) and whose kind has neither functions nor propositions in it
(`foKind`), nor bags of other types (`bagsFo`). The rule of typing on the elements of bags
(`bag_elem_type`) gives the second (`foKind_eq_type`). -/
noncomputable def okTy (C : Coverage) (u : Ty) : Bool :=
  noBag C.names u && foKind (foOf C.sig) (kindOf (K0 C) u) && bagsFo C u && (innerFo C || noGen C u)

/-- The types of the elements past the coverage that are only passed around: those without the
datatype of the encoder that aren't of `okTy`, or whose sorts with bags of their type parameters
have bags of other types (`innerFo`). -/
noncomputable def fnElem (C : Coverage) (u : Ty) : Bool := noBag C.names u && !okTy C u

/-- Whether the encoder takes the bags of the elements of type `t` (`okTy` of its erasure). -/
noncomputable def elemOkOf (C : Coverage) (t : Ty) : Bool := okTy C (erase t)

/-- The types of the elements: those of the coverage, then every other type without the datatype of
the encoder, erased, and integers in place of the others. -/
noncomputable def elemsAt (C : Coverage) (i : Nat) : Ty :=
  if i < top C then elemTy C.elems i
  else if noBag C.names (erase (elemCode C i)) then erase (elemCode C i) else .IntegerType

/-- How many type parameters the signature gives the sort `s`: none to those whose constructors have no
kinds in terms of these, such as the sorts whose fields hold bags, and for the sorts with type parameters
that `sorts` doesn't list, those of `arities`. -/
def sortArity (S : CSig) (s : Id) : Option Nat :=
  match S.sorts.lookup s with
  | some (tps, _) => some tps.length
  | none => if S.ctors.any (·.2.1 == s) && !S.pctors.any (·.2.1 == s) then some 0 else S.arities.lookup s

mutual
/-- Whether the sorts of a type have as many type arguments as the signature gives them type
parameters: a type that a program may declare. -/
def paramTyOk (S : CSig) : Ty → Bool
  | .ADTType s ts => (match sortArity S s with
      | some n => ts.length == n
      | none => true) && paramTysOk S ts
  | .TupleType ts => paramTysOk S ts
  | .SetType t | .BagType t | .RefinementType _ t _ => paramTyOk S t
  | .MapType k v => paramTyOk S k && paramTyOk S v
  | .FunctionType ts t => paramTysOk S ts && paramTyOk S t
  | .PiType ps t | .SigmaType ps t => paramPsOk S ps && paramTyOk S t
  | _ => true
def paramTysOk (S : CSig) : List Ty → Bool
  | [] => true
  | t :: ts => paramTyOk S t && paramTysOk S ts
def paramPsOk (S : CSig) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => paramTyOk S t && paramPsOk S ps
end

/-- The type parameters of a function of the coverage that has some. -/
def polyOf (C : Coverage) (f : Id) : Option (List Id) :=
  match C.defs.lookup f with
  | some (xs, _) => if xs.isEmpty then none else some xs
  | none => none

/-- The elements of the type parameters `xs` of the function `f`, if the coverage has them all: those of the
entry of `f` at elements that are only passed around, where it has one, as where a function that
compares values shares a type parameter with one that only passes them around. -/
def tparamElems (C : Coverage) (f : Id) (xs : List Id) : Option (List Nat) :=
  (C.scopes.findSome? fun e =>
    if e.1 == f && e.2.1.any (!C.sig.sig.foElem ·) && e.2.1.all (· < top C) &&
      tysEq (e.2.1.map (elemTy C.elems)) (xs.map .TypeParameter) then some e.2.1 else none).or
    (xs.mapM fun a => indexTP C (.TypeParameter a))

/-- The type parameters of the uninterpreted function `f` with type parameters: those of the first
entry of the coverage of `f` whose elements are all of type parameters, at the calls in the bodies of
functions with type parameters. -/
def unintTParams (C : Coverage) (f : Id) : Option (List Id) :=
  C.sig.unint.findSome? fun e =>
    if e.1 == f && e.2.1.all (· < top C) then
      match e.2.1.mapM fun j => match elemTy C.elems j with | .TypeParameter a => some a | _ => none with
      | some xs => if xs.isEmpty then none else some xs
      | none => none
    else none

/-- Whether the body of the function `f` of the coverage has a lambda whose parameters mention the type
parameters of `f`. Where the input compares functions, such a function isn't `polyPlain`: its lambdas are then
checked at the elements that its instances pin its type parameters to (`lamTyOk`). -/
def polyLamTP (C : Coverage) (f : Id) : Bool :=
  match C.defs.lookup f with
  | some (xs, _, body, _) =>
    anyE (fun e => match e with | .Lambda qs _ => mentionsInP xs qs | _ => false) (fun _ => false) body
  | none => false

/-- Whether the types of the elements of the body of a function with type parameters don't mention
them: its body then resolves the same types at any type arguments. Where the input compares functions, a
function with a lambda whose parameters mention its type parameters (`polyLamTP`) isn't plain. -/
def polyPlain (C : Coverage) (f : Id) : Bool :=
  (C.sig.cmpArgs.isEmpty || !polyLamTP C f) && match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => match entryAt C.scopes f js with
      | some c => c.types.all fun p => !mentionsIn xs p.2
      | none => false
    | none => false
  | none => false

mutual
/-- Whether a type has a type parameter, outside of the predicates of refinements. -/
def freeTP : Ty → Bool
  | .TypeParameter _ => true
  | .TupleType ts | .ADTType _ ts => freeTPs ts
  | .SetType t | .BagType t | .RefinementType _ t _ => freeTP t
  | .MapType k v => freeTP k || freeTP v
  | .FunctionType ts t => freeTPs ts || freeTP t
  | .PiType ps t | .SigmaType ps t => freeTPP ps || freeTP t
  | _ => false
def freeTPs : List Ty → Bool
  | [] => false
  | t :: ts => freeTP t || freeTPs ts
def freeTPP : List Param → Bool
  | [] => false
  | .Param _ t :: ps => freeTP t || freeTPP ps
end

/-- Whether the elements of the body of a function with type parameters whose types mention them are
only passed around (not `foElem`), where it has a body at the elements of its type parameters. -/
def localPassed (C : Coverage) (f : Id) : Bool :=
  match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => match entryAt C.scopes f js with
      | some c => c.types.all fun p => !mentionsIn xs p.2 || !C.sig.sig.foElem p.1
      | none => true
    | none => true
  | none => true

/-- Whether the body of the function `f` with type parameters, without repeated ones, has a first-order element of
each of its type parameters itself, as the invariant of a sort whose bags hold values of its type parameter does: it
then has no entry at the elements of the coverage that are only passed around (`polyQOk_false_of_compared`). -/
def comparesTPs (C : Coverage) (f : Id) : Bool :=
  match polyOf C f with
  | some xs => decide xs.Nodup && match tparamElems C f xs with
    | some js => match entryAt C.scopes f js with
      | some c => xs.all fun a => c.types.any fun p => tyEq p.2 (.TypeParameter a) && C.sig.sig.foElem p.1
      | none => false
    | none => false
  | none => false

/-- Whether the entries of the function `f` in the coverage are all at first-order elements. -/
def entriesFo (C : Coverage) (f : Id) : Bool :=
  C.sig.funs.all fun e => e.1 != f || e.2.1.all (C.sig.sig.foElem ·)

/-- Whether every function with type parameters only passes around the values of the types that mention them
(`localPassed`). -/
def allLocal (C : Coverage) : Bool := C.defs.all fun d => d.2.1.isEmpty || localPassed C d.1

/-- Whether a function with type parameters only passes around the values of the types that mention them
(`localPassed`), as every function with type parameters does, or compares those of each of its type parameters
and has entries only at first-order elements (`comparesTPs`, `entriesFo`), as the invariant of a sort whose bags
hold values of its type parameter does: its instances then take any type arguments without the datatype of the
encoder, and so do those of the functions that it calls, which can't be the comparing ones at elements that are
only passed around. -/
def polyPassed (C : Coverage) (f : Id) : Bool :=
  localPassed C f && C.defs.all fun d => d.2.1.isEmpty || localPassed C d.1 || comparesTPs C d.1 && entriesFo C d.1

/-- Whether the coverage lists the type parameter `a` of `f` as one that the body of `f` compares
(`Coverage.bagged`, checked by `baggedCheck`): every typed instance of `f` has an argument of `okTy` there. -/
def baggedTP (C : Coverage) (f a : Id) : Bool := ((C.bagged.lookup f).getD []).contains a

/-- Whether the type parameter `a` of the function `f` with type parameters is only passed around: no element
of its body whose type mentions `a` is `foElem`. `localPassed` asks it of every type parameter. -/
def passedTP (C : Coverage) (f a : Id) : Bool :=
  match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => match entryAt C.scopes f js with
      | some c => c.types.all fun p => !mentionsIn [a] p.2 || !C.sig.sig.foElem p.1
      | none => true
    | none => true
  | none => true

/-- **The uses of the type parameters of a function**: each type parameter of a function with type
parameters is compared by its body (`baggedTP`), only passed around (`passedTP`), or neither. A function
whose type parameters are all compared is called only at type arguments of `okTy`, up to refinements,
wherever the call is typed. -/
def polyBagged (C : Coverage) (f : Id) : Bool :=
  match polyOf C f with
  | some xs => xs.all (baggedTP C f)
  | none => false

mutual
/-- Whether the elements in a kind are all of `F`, other than those of its bags. -/
def elemsIn (F : Nat → Bool) : Kind → Bool
  | .elem i => F i
  | .app _ ks | .tuple ks => elemsIns F ks
  | .fn ks k => elemsIns F ks && elemsIn F k
  | .set k => elemsIn F k
  | .map k v => elemsIn F k && elemsIn F v
  | _ => true
def elemsIns (F : Nat → Bool) : List Kind → Bool
  | [] => true
  | k :: ks => elemsIn F k && elemsIns F ks
end

mutual
theorem elemsIn_of_fo {F : Nat → Bool} : ∀ {k : Kind}, elemsFo F k = true → elemsIn F k = true
  | .elem _, h => by simpa only [elemsFo, elemsIn] using h
  | .bag _, _ | .int, _ | .bool, _ | .prim _, _ | .adt _, _ | .param _, _ | .other _, _ | .prop, _ => rfl
  | .app _ ks, h | .tuple ks, h => by simp only [elemsFo] at h; simp only [elemsIn]; exact elemsIns_of_fo h
  | .fn ks k, h => by
    simp only [elemsFo, Bool.and_eq_true] at h
    simp only [elemsIn, elemsIns_of_fo h.1, elemsIn_of_fo h.2, Bool.and_self]
  | .set k, h => by simp only [elemsFo] at h; simp only [elemsIn]; exact elemsIn_of_fo h
  | .map k v, h => by
    simp only [elemsFo, Bool.and_eq_true] at h
    simp only [elemsIn, elemsIn_of_fo h.1, elemsIn_of_fo h.2, Bool.and_self]
theorem elemsIns_of_fo {F : Nat → Bool} : ∀ {ks : List Kind}, elemsFos F ks = true → elemsIns F ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elemsFos, Bool.and_eq_true] at h
    simp only [elemsIns, elemsIn_of_fo h.1, elemsIns_of_fo h.2, Bool.and_self]
end

mutual
/-- The elements of a kind are of `F` where those of it and of the type arguments of its sort are. -/
theorem elemsIn_subst {F : Nat → Bool} {ks : List Kind} (h : elemsIns F ks = true) :
    ∀ k, elemsIn F k = true → elemsIn F (substKind ks k) = true
  | .param i, _ => by
    simp only [substKind]
    induction ks generalizing i with
    | nil => rfl
    | cons k ks ih =>
      simp only [elemsIns, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => simpa using ih h.2 i rfl
  | .tuple ls, hk | .app _ ls, hk => by
    simp only [elemsIn, substKind] at hk ⊢; exact elemsIns_subst h ls hk
  | .set l, hk => by simp only [elemsIn, substKind] at hk ⊢; exact elemsIn_subst h l hk
  | .map k v, hk => by
    simp only [elemsIn, substKind, Bool.and_eq_true] at hk ⊢
    exact ⟨elemsIn_subst h k hk.1, elemsIn_subst h v hk.2⟩
  | .fn ls l, hk => by
    simp only [elemsIn, substKind, Bool.and_eq_true] at hk ⊢
    exact ⟨elemsIns_subst h ls hk.1, elemsIn_subst h l hk.2⟩
  | .elem _, hk => hk
  | .int, _ | .bool, _ | .bag _, _ | .prim _, _ | .other _, _ | .prop, _ | .adt _, _ => rfl
theorem elemsIns_subst {F : Nat → Bool} {ks : List Kind} (h : elemsIns F ks = true) :
    ∀ ls, elemsIns F ls = true → elemsIns F (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, hk => by
    simp only [elemsIns, substKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨elemsIn_subst h l hk.1, elemsIns_subst h ls hk.2⟩
end

mutual
/-- The elements that a substitution makes of a kind without elements other than those of its bags are those
of the kinds of its type parameters. -/
theorem elemsIn_ksub {F : Nat → Bool} {σ : Encoded.KSub} (hσ : ∀ a, elemsIn F (σ.other a) = true) :
    ∀ k : Kind, elemsIn (fun _ => false) k = true → elemsIn F (σ.kind k) = true
  | .elem _, h => by simp [elemsIn] at h
  | .bag _, _ | .int, _ | .bool, _ | .prim _, _ | .param _, _ | .adt _, _ | .prop, _ => by
    simp only [Encoded.KSub.kind, elemsIn]
  | .other a, _ => by simp only [Encoded.KSub.kind]; exact hσ a
  | .tuple ks, h | .app _ ks, h => by
    simp only [elemsIn] at h; simp only [Encoded.KSub.kind, elemsIn]; exact elemsIns_ksub hσ ks h
  | .fn ks k, h => by
    simp only [elemsIn, Bool.and_eq_true] at h
    simp only [Encoded.KSub.kind, elemsIn, elemsIns_ksub hσ ks h.1, elemsIn_ksub hσ k h.2, Bool.and_self]
  | .set k, h => by
    simp only [elemsIn] at h; simp only [Encoded.KSub.kind, elemsIn]; exact elemsIn_ksub hσ k h
  | .map k v, h => by
    simp only [elemsIn, Bool.and_eq_true] at h
    simp only [Encoded.KSub.kind, elemsIn, elemsIn_ksub hσ k h.1, elemsIn_ksub hσ v h.2, Bool.and_self]
theorem elemsIns_ksub {F : Nat → Bool} {σ : Encoded.KSub} (hσ : ∀ a, elemsIn F (σ.other a) = true) :
    ∀ ks : List Kind, elemsIns (fun _ => false) ks = true → elemsIns F (σ.kinds ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [elemsIns, Bool.and_eq_true] at h
    simp only [Encoded.KSub.kinds, elemsIns, elemsIn_ksub hσ k h.1, elemsIns_ksub hσ ks h.2, Bool.and_self]
end

/-- The kinds without functions (`foKind`) whose elements, other than those of bags, are first-order are of
`NoFnKinds`. -/
theorem noFnKinds_in {S : Sig} {A : Id → Bool} (hA : S.fo A) :
    Encoded.NoFnKinds S (fun k => foKind A k = true ∧ elemsIn S.foElem k = true) where
  fn _ _ h := by simp [foKind] at h
  elem _ h := by simpa only [elemsIn] using h.2
  prop h := by simp [foKind] at h
  tuple _ _ h := by
    simp only [foKind, foKinds, elemsIn, elemsIns, Bool.and_eq_true] at h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  adt c s fs hc h := by
    have := hA.1 c s fs hc (by simpa only [foKind] using h.1)
    exact ⟨by simpa only [foKind] using this.1, by simpa only [elemsIn] using elemsIns_of_fo this.2⟩
  app c s fs ks hc h := by
    obtain ⟨h1, h3⟩ := h
    simp only [foKind, Bool.and_eq_true] at h1
    exact ⟨by simp only [foKind, substFields_snd]; exact foKinds_subst h1.2 _ (hA.2 _ _ _ hc h1.1).1,
      by simp only [elemsIn, substFields_snd]
         exact elemsIns_subst (by simpa only [elemsIn] using h3) _ (elemsIns_of_fo (hA.2 _ _ _ hc h1.1).2)⟩
  map _ _ h := by
    simp only [foKind, elemsIn, Bool.and_eq_true] at h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  set _ h := ⟨by simpa only [foKind] using h.1, by simpa only [elemsIn] using h.2⟩

/-- Whether the result of the function `f` with type parameters is of a kind without functions, other than
those that its type parameters stand for: its kind at type arguments of `okTy` then has none
(`noFnKinds_in`). -/
def plainResult (C : Coverage) (f : Id) : Bool :=
  match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => match C.sig.sig.funs f js with
      | some e => foKind (foOf C.sig) e.2 && elemsIn (fun _ => false) e.2 && foCtors C.sig
      | none => false
    | none => false
  | none => false

/-- **The calls at the erasures of refined type arguments**: the function `f` gives equivalent values at
type arguments and at their erasures (`Coverage.erased`, checked by `erasedCheck`), every typed instance of
it has type arguments of `okTy` up to refinements (`polyBagged`), and its results have no functions. The encoder
then takes its calls at any type arguments, at the elements of their erasures (`Encodes.callPoly`). -/
def erasedCall (C : Coverage) (f : Id) : Bool :=
  C.erased.contains f && polyBagged C f && plainResult C f

/-- The calls that the encoder takes: those of functions without type parameters, or whose bodies have
elements of types that don't mention them (`polyPlain`), and of the others at erased type arguments whose
elements the encoder takes (`okTy`), which every typed call of a function of `polyBagged` has, and those of
`polyPassed` at any type arguments: the elements of their bodies whose types mention their type parameters
are then those that no quantifier ranges over (`passOf`). -/
noncomputable def callOkOf (C : Coverage) (g : Id) (tps : List Ty) : Bool :=
  (polyOf C g).isNone || polyPlain C g || tysEq (erase_all tps) tps && (tps.all (okTy C) || polyBagged C g) ||
    polyPassed C g || erasedCall C g

/-- The calls of uninterpreted functions that the encoder takes: those of functions without type parameters
in the coverage, and of the others at type arguments without the datatype of the encoder. The signature has
entries of these at elements of erased types without bags (`polyUnint`), and the encoder takes a call at the
elements of the erased type arguments (`Encodes.uninterp`), so refined type arguments and types of functions
are taken too. -/
noncomputable def ucallOkOf (C : Coverage) (f : Id) (tps : List Ty) : Bool :=
  (unintTParams C f).isNone || tps.all (noBag C.names)

/-- The encoder takes the calls of uninterpreted functions at type arguments without the datatype of the
encoder, such as those of declared types. -/
theorem ucallOkOf_of_noBag {f : Id} {tps : List Ty} (h : ∀ t ∈ tps, noBag C.names t = true) :
    ucallOkOf C f tps = true := by
  simp [ucallOkOf, List.all_eq_true.2 h]

/-- **Values of functions next to functions with type parameters whose bags mention them**: where the
coverage has kinds of functions or uninterpreted functions, so that the input may hold closures, its functions with type parameters
are of `polyPlain`. A closure may call a function at refined type arguments, which `callOkOf` doesn't
take of the others.

The refusal is needed, not only coarse: every closure of a solution must have an encoding, and a closure
may call a function with type parameters at any type, functions included. A body whose elements mention
its type parameters (bags of them, or calls at them, such as a recursive call) then needs an element of
that type, and the elements are of types of `okTy` only (`elemsAt`), since the relation of the elements is
built from first-order kinds without bags (`base_exists_fixed`). A call at the function's own type
parameters can't go through `funsAt` instead: its kinds depend on the instance, and `KSub.Fits.funsAt`
asks the entries at type arguments to keep their kinds under substitution. -/
def valsPlainCheck (C : Coverage) : Bool :=
  C.fnKinds.isEmpty && C.sig.unint.isEmpty ||
    C.defs.all fun d => d.2.1.isEmpty || polyPlain C d.1 || polyPassed C d.1 || erasedCall C d.1

/-- The types that quantifiers of the bodies of uninterpreted functions may range over: those of parameters of
quantifiers of the signature of the coverage (`paramKindCheck`), as encoded by `encTy`, at the kinds of their
erasures, where their refinements are pure: the predicates of the signature are at the types of the elements of the
certificate, and the encoder of bodies takes these at those of `teOf`. -/
noncomputable def qParamOkOf (C : Coverage) (t : Ty) : Bool :=
  match paramKindCheck C.names C.sig.noPreds C.elems t (encTy C.names t) with
  | some k => kindEq k (kindOf (K0 C) (erase t))
  | none => false

/-- `K0` with the elements and the calls that the encoder takes. -/
noncomputable def K_of (C : Coverage) : EncCfg :=
  { K0 C with
    elemOk := elemOkOf C
    paramOk := fun t => paramTyOk C.sig t && keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t
    callOk := callOkOf C
    ucallOk := ucallOkOf C
    drop := C.sig.sig.drop
    dropTys := C.sig.sig.dropTys
    keyOk := keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true)
    quant := true
    qParamOk := qParamOkOf C }

theorem kindOf_K (C : Coverage) (t : Ty) : kindOf (K_of C) t = kindOf (K0 C) t :=
  kindOf_congr (K := K_of C) (K' := K0 C) rfl rfl rfl rfl t

/-- Whether a type is a type parameter that isn't the type of elements of the coverage. -/
def isTParam (C : Coverage) : Ty → Bool
  | .TypeParameter a => (indexOf C (.TypeParameter a)).isNone
  | _ => false


/-! ## Kinds of types, with the type parameters of a sort -/

/-- The kind of the bags of elements of the erased type `u`: one of `bs`, past the type parameters `xs`, or
one of the coverage that doesn't depend on `xs`. -/
def pbag (C : Coverage) (xs : List Id) (bs : List Ty) (u : Ty) : Option Kind :=
  if mentionsIn xs u then (bs.findIdx? (tyEq · u)).map fun i => .param (xs.length + i)
  else (indexOf C u).map .bag

/-- `pbag` at each type. -/
def pbags (C : Coverage) (xs : List Id) (bs : List Ty) : List Ty → Option (List Kind)
  | [] => some []
  | u :: us => match pbag C xs bs u, pbags C xs bs us with
    | some a, some b => some (a :: b)
    | _, _ => none

mutual
/-- The kind of the values of a type, where the type parameters `xs` of a sort have the kinds
`.param i`, and its bags of elements `bs` those past them, if the other bags of the type have elements
of the coverage that don't depend on `xs`. -/
def pkindIn (C : Coverage) (xs : List Id) (bs : List Ty) : Ty → Option Kind
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .UnitType => some (.prim .unit)
  | .CharType => some (.prim .char)
  | .RealType => some (.prim .real)
  | .StringType => some (.prim .string)
  | .BVType s w => some (.prim (.bv s w))
  | .FPType e s => some (.prim (.fp e s))
  | .RoundingModeType => some (.prim .rm)
  | .TypeParameter a => match idx xs a with
    | some i => some (.param i)
    | none => some (.other a)
  | .TupleType ts => (pkindsIn C xs bs ts).map .tuple
  | .SetType t => (pkindIn C xs bs t).map .set
  | .BagType t => pbag C xs bs (erase t)
  | .MapType k v => match pkindIn C xs bs k, pkindIn C xs bs v with
    | some a, some b => some (.map a b)
    | _, _ => none
  | .FunctionType ts t => match pkindsIn C xs bs ts, pkindIn C xs bs t with
    | some a, some b => some (.fn a b)
    | _, _ => none
  | .ADTType s ts => if genOf C s then
      match pkindsIn C xs bs ts, pbags C xs bs (innerElems C s ts) with
      | some a, some b => some (.app s (a ++ b))
      | _, _ => none
    else some (.adt s)
  | .RefinementType _ t _ => pkindIn C xs bs t
  | .PropType => some .prop
  | .PiType ps t => match pkindsPIn C xs bs ps, pkindIn C xs bs t with
    | some a, some b => some (.fn a b)
    | _, _ => none
  | .SigmaType ps t => match pkindsPIn C xs bs ps, pkindIn C xs bs t with
    | some a, some b => some (.tuple (a ++ [b]))
    | _, _ => none
def pkindsIn (C : Coverage) (xs : List Id) (bs : List Ty) : List Ty → Option (List Kind)
  | [] => some []
  | t :: ts => match pkindIn C xs bs t, pkindsIn C xs bs ts with
    | some a, some b => some (a :: b)
    | _, _ => none
def pkindsPIn (C : Coverage) (xs : List Id) (bs : List Ty) : List Param → Option (List Kind)
  | [] => some []
  | .Param _ t :: ps => match pkindIn C xs bs t, pkindsPIn C xs bs ps with
    | some a, some b => some (a :: b)
    | _, _ => none
end

/-- The kind of the values of a type (`pkindIn`) outside of the sorts with bags of their type parameters. -/
abbrev pkind (C : Coverage) (xs : List Id) : Ty → Option Kind := pkindIn C xs []

/-- `pkind` of each type. -/
abbrev pkinds (C : Coverage) (xs : List Id) : List Ty → Option (List Kind) := pkindsIn C xs []

/-! ## Functions with type parameters

The certificate gives the body of a function with type parameters `xs` at the elements of the types
`.TypeParameter a` of `xs` (`tparamElems`). At the types `us` of other elements, or at type arguments
`us`, its entry is the kinds that `instSub C xs us` makes of these: the elements of the types that
mention `xs` move to those of the types where `us` stand for `xs`, and `.other a` becomes the kind of
the type that stands for `a`. -/

/-- The elements that the types `us` in place of the type parameters `xs` make of `i`. -/
noncomputable def instBag (C : Coverage) (xs : List Id) (us : List Ty) (i : Nat) : Nat :=
  if mentionsIn xs (elemsAt C i) then
    (if passedEl C i then passOf C else bagOf C) (erase (subst_type (zip_params xs us) (elemsAt C i)))
  else i

/-- The substitution of kinds that the types `us` in place of the type parameters `xs` make. -/
noncomputable def instSub (C : Coverage) (xs : List Id) (us : List Ty) : Encoded.KSub where
  bag := instBag C xs us
  elem i := .elem (instBag C xs us i)
  other a := match ctx_type (zip_params xs us) a with
    | some u => kindOf (K_of C) u
    | none => .other a

/-- The entry of a function with type parameters of the coverage at the types `us`. -/
noncomputable def polyEntry (C : Coverage) (f : Id) (us : List Ty) : Option (List Kind × Kind) :=
  match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => if us.length = xs.length then
        (C.sig.sig.funs f js).map fun e => (e.1.map (instSub C xs us).kind, (instSub C xs us).kind e.2)
      else none
    | none => none
  | none => none

/-- Whether the body of a function with type parameters of the coverage is total. -/
def polyTotal (C : Coverage) (f : Id) : Bool :=
  match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => C.sig.sig.total f js
    | none => false
  | none => false

/-! ## The check of the functions with type parameters

`polyOk C`: the kinds of the elements are those of their types (`elemsFit`), the kinds that the
signature gives past the entries of functions with type parameters don't change at their instances
(`fixedK`), each function with type parameters has an entry at the elements of its type parameters whose
kinds are made of these (`genK`), whose body has neither quantifiers nor extensional operations, whose
types of elements are of `okTy` and have their bags among the elements, and whose other entries are what
`instSub` makes of it. -/

mutual
/-- Whether the bags of a type whose elements mention `xs` are of elements of the coverage (`BagsAt`). -/
def bagsIn (C : Coverage) (xs : List Id) : Ty → Bool
  | .BagType t => !mentionsIn xs t || (indexOf C (erase t)).isSome
  | .TupleType ts => bagsInL C xs ts
  | .ADTType s ts => bagsInL C xs ts && (innerElems C s ts).all fun u => !mentionsIn xs u || (indexOf C u).isSome
  | .SetType t | .RefinementType _ t _ => bagsIn C xs t
  | .MapType k v => bagsIn C xs k && bagsIn C xs v
  | .FunctionType ts t => bagsInL C xs ts && bagsIn C xs t
  | .PiType ps t | .SigmaType ps t => bagsInP C xs ps && bagsIn C xs t
  | _ => true
def bagsInL (C : Coverage) (xs : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => bagsIn C xs t && bagsInL C xs ts
def bagsInP (C : Coverage) (xs : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => bagsIn C xs t && bagsInP C xs ps
end

/-- `K0` with the bags of the coverage only, which first-order kinds don't depend on. -/
def KC (C : Coverage) : EncCfg where
  bag u := (indexOf C u).getD (top C)
  elemTy := erase
  tparam := .other
  gen := genOf C
  fresh := freshOf
  inner s ts := (innerElems C s ts).map fun u => .bag ((indexOf C u).getD (top C))
  elemBag := erase_elemBag

mutual
/-- The bags of a kind are of elements below `n`. -/
def bagsBelow (n : Nat) : Kind → Bool
  | .bag i => decide (i < n)
  | .tuple ks => bagsBelows n ks
  | .app _ ks => bagsBelows n ks
  | .fn ks k => bagsBelows n ks && bagsBelow n k
  | .set k => bagsBelow n k
  | .map k v => bagsBelow n k && bagsBelow n v
  | _ => true
/-- `bagsBelow` at each kind. -/
def bagsBelows (n : Nat) : List Kind → Bool
  | [] => true
  | k :: ks => bagsBelow n k && bagsBelows n ks
end

theorem bagsBelows_append {n : Nat} : ∀ {ks ls : List Kind}, bagsBelows n (ks ++ ls) = true →
    bagsBelows n ks = true ∧ bagsBelows n ls = true
  | [], _, h => ⟨rfl, h⟩
  | _ :: _, _, h => by
    simp only [List.cons_append, bagsBelows, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, (bagsBelows_append h.2).1⟩, (bagsBelows_append h.2).2⟩

section
variable {K K' : EncCfg} {n : Nat} (ht : K.tparam = K'.tparam) (hg : K.gen = K'.gen)
  (hb : ∀ u, K.bag u < n → K'.bag u = K.bag u)
  (hi : ∀ s ts, bagsBelows n (K.inner s ts) = true → K'.inner s ts = K.inner s ts)
include ht hg hb hi

set_option linter.unusedSectionVars false in
mutual
/-- Configurations that agree on the bags below `n` give the kinds whose bags are below `n` alike. -/
theorem kindOf_bags : ∀ t, bagsBelow n (Encoded.kindOf K t) = true → Encoded.kindOf K' t = Encoded.kindOf K t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TypeParameter a, _ => by simp only [Encoded.kindOf, ht]
  | .TupleType ts, h => by
    simp only [Encoded.kindOf, bagsBelow] at h ⊢; rw [kindsOf_bags ts h]
  | .SetType t, h => by
    simp only [Encoded.kindOf, bagsBelow] at h ⊢; rw [kindOf_bags t h]
  | .RefinementType _ t _, h => by simp only [Encoded.kindOf] at h ⊢; exact kindOf_bags t h
  | .MapType k v, h => by
    simp only [Encoded.kindOf, bagsBelow, Bool.and_eq_true] at h ⊢; rw [kindOf_bags k h.1, kindOf_bags v h.2]
  | .FunctionType ts t, h => by
    simp only [Encoded.kindOf, bagsBelow, Bool.and_eq_true] at h ⊢; rw [kindsOf_bags ts h.1, kindOf_bags t h.2]
  | .PiType ps t, h => by
    simp only [Encoded.kindOf, bagsBelow, Bool.and_eq_true] at h ⊢; rw [kindsOfP_bags ps h.1, kindOf_bags t h.2]
  | .SigmaType ps t, h => by
    simp only [Encoded.kindOf, bagsBelow] at h ⊢
    obtain ⟨h1, h2⟩ := bagsBelows_append h
    simp only [bagsBelows, Bool.and_true] at h2
    rw [kindsOfP_bags ps h1, kindOf_bags t h2]
  | .BagType t, h => by
    simp only [Encoded.kindOf, bagsBelow, decide_eq_true_eq] at h ⊢; rw [hb _ h]
  | .ADTType s ts, h => by
    simp only [Encoded.kindOf] at h ⊢
    rw [← hg]
    by_cases hs : K.gen s
    · simp only [hs, ↓reduceIte, bagsBelow] at h ⊢
      obtain ⟨h1, h2⟩ := bagsBelows_append h
      rw [kindsOf_bags ts h1, hi s _ h2]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
theorem kindsOf_bags : ∀ ts, bagsBelows n (kindsOf K ts) = true → kindsOf K' ts = kindsOf K ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [kindsOf, bagsBelows, Bool.and_eq_true] at h ⊢; rw [kindOf_bags t h.1, kindsOf_bags ts h.2]
theorem kindsOfP_bags : ∀ ps, bagsBelows n (kindsOfP K ps) = true → kindsOfP K' ps = kindsOfP K ps
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [kindsOfP, bagsBelows, Bool.and_eq_true] at h ⊢; rw [kindOf_bags t h.1, kindsOfP_bags ps h.2]
end
end

theorem inner_KC_K0 {C : Coverage} : ∀ (l : List Ty), (bagsBelows (top C) (l.map fun u => .bag ((indexOf C u).getD (top C))) = true →
      (l.map fun u => Kind.bag (bagOf C u)) = l.map fun u => .bag ((indexOf C u).getD (top C))) ∧
    (bagsBelows (top C) (l.map fun u => Kind.bag (bagOf C u)) = true →
      (l.map fun u => Kind.bag ((indexOf C u).getD (top C))) = l.map fun u => .bag (bagOf C u))
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | u :: l => by
    have ih := inner_KC_K0 (C := C) l
    simp only [List.map_cons, bagsBelows, bagsBelow, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq,
      Kind.bag.injEq, bagOf]
    cases hu : indexOf C u with
    | some i => exact ⟨fun h => ⟨rfl, ih.1 h.2⟩, fun h => ⟨rfl, ih.2 h.2⟩⟩
    | none => simp only [Option.getD_none]; exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega)⟩

/-- The computed configuration `KC C` gives the kinds whose bags are of the coverage as `K0 C` does. -/
theorem kindOf_KC_K0 {C : Coverage} (t : Ty) (h : bagsBelow (top C) (Encoded.kindOf (KC C) t) = true) :
    Encoded.kindOf (K0 C) t = Encoded.kindOf (KC C) t :=
  kindOf_bags (K := KC C) (K' := K0 C) rfl rfl
    (fun u hu => by
      simp only [KC, K0, bagOf] at hu ⊢
      cases hi : indexOf C u with
      | some _ => rfl
      | none => rw [hi, Option.getD_none] at hu; omega)
    (fun s ts h => (inner_KC_K0 _).1 h) t h

theorem kindOf_K0_KC {C : Coverage} (t : Ty) (h : bagsBelow (top C) (Encoded.kindOf (K0 C) t) = true) :
    Encoded.kindOf (KC C) t = Encoded.kindOf (K0 C) t :=
  kindOf_bags (K := K0 C) (K' := KC C) rfl rfl
    (fun u hu => by
      simp only [KC, K0, bagOf] at hu ⊢
      cases hi : indexOf C u with
      | some _ => rfl
      | none => rw [hi, Option.getD_none] at hu; omega)
    (fun s ts h => (inner_KC_K0 _).2 h) t h

/-- Whether a written type has the sorts of the type arguments of the signature, where only the sorts with
type parameters (`genOf`) take type arguments, and the others closed types of the kind of type parameters,
computed: `keyOkK` at `K0 C` (`keyOkC_sound`), where the kind of type parameters has bags of the coverage. -/
def keyOkC (C : Coverage) (t : Ty) : Bool :=
  bagsBelow (top C) C.sig.paramKind && keyOkK (KC C) C.sig.arity C.sig.paramKind (fun _ => true) t

/-- `keyOkC` at each type. -/
def keyOksC (C : Coverage) (ts : List Ty) : Bool :=
  bagsBelow (top C) C.sig.paramKind && keyOkKs (KC C) C.sig.arity C.sig.paramKind (fun _ => true) ts

theorem kindEq_KC {C : Coverage} (hp : bagsBelow (top C) C.sig.paramKind = true) (t : Ty)
    (h : kindEq (Encoded.kindOf (KC C) (erase t)) C.sig.paramKind = true) :
    Encoded.kindOf (K0 C) (erase t) = Encoded.kindOf (KC C) (erase t) :=
  kindOf_KC_K0 _ (by rw [kindEq_eq h]; exact hp)

theorem kindEq_K0 {C : Coverage} (hp : bagsBelow (top C) C.sig.paramKind = true) (t : Ty)
    (h : kindEq (Encoded.kindOf (K0 C) (erase t)) C.sig.paramKind = true) :
    Encoded.kindOf (KC C) (erase t) = Encoded.kindOf (K0 C) (erase t) :=
  kindOf_K0_KC _ (by rw [kindEq_eq h]; exact hp)

theorem keyOkC_sound {C : Coverage} {t : Ty} (h : keyOkC C t = true) :
    keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true := by
  simp only [keyOkC, Bool.and_eq_true] at h
  exact keyOkK_congr (K := KC C) (K' := K0 C) rfl (fun t _ he => kindEq_KC h.1 t he) h.2

theorem keyOksC_sound {C : Coverage} {ts : List Ty} (h : keyOksC C ts = true) :
    keyOkKs (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ts = true := by
  simp only [keyOksC, Bool.and_eq_true] at h
  exact keyOkKs_congr (K := KC C) (K' := K0 C) rfl (fun t _ he => kindEq_KC h.1 t he) h.2

theorem keyOkC_of {C : Coverage} (hp : bagsBelow (top C) C.sig.paramKind = true) {t : Ty}
    (h : keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true) : keyOkC C t = true := by
  simp only [keyOkC, hp, Bool.true_and]
  exact keyOkK_congr (K := K0 C) (K' := KC C) rfl (fun t _ he => kindEq_K0 hp t he) h

/-- `okTy`, computed. -/
def okTyC (C : Coverage) (u : Ty) : Bool := noBag C.names u && foKind (foOf C.sig) (kindOf (KC C) u) && bagsFo C u &&
  (innerFo C || noGen C u)

mutual
/-- Whether `instSub C xs us` keeps a kind, whatever `us`: it has no `.other a` of `xs`, and its
elements are of the coverage, of types that don't mention `xs`. -/
def fixedK (C : Coverage) (xs : List Id) : Kind → Bool
  | .elem i | .bag i => decide (i < top C) && !mentionsIn xs (elemTy C.elems i)
  | .other a => !xs.contains a
  | .tuple ks | .app _ ks => fixedKs C xs ks
  | .fn ks k => fixedKs C xs ks && fixedK C xs k
  | .set k => fixedK C xs k
  | .map k v => fixedK C xs k && fixedK C xs v
  | _ => true
def fixedKs (C : Coverage) (xs : List Id) : List Kind → Bool
  | [] => true
  | k :: ks => fixedK C xs k && fixedKs C xs ks
end

/-- Whether the type of the elements `i` of the coverage is made of the type parameters `xs`. -/
def genElem (C : Coverage) (xs : List Id) (i : Nat) : Bool :=
  let T := elemTy C.elems i
  decide (i < top C) && (!freeTP T || (mentionsIn xs T && okTyC C T && bagsIn C xs T && tpsIn xs T))

mutual
/-- Whether a kind of the entry of a function with type parameters `xs` is made of these: its
`.other a` are of `xs`, and its elements of `genElem`. -/
def genK (C : Coverage) (xs : List Id) : Kind → Bool
  | .elem i | .bag i => genElem C xs i
  | .other a => xs.contains a
  | .tuple ks | .app _ ks => genKs C xs ks
  | .fn ks k => genKs C xs ks && genK C xs k
  | .set k => genK C xs k
  | .map k v => genK C xs k && genK C xs v
  | _ => true
def genKs (C : Coverage) (xs : List Id) : List Kind → Bool
  | [] => true
  | k :: ks => genK C xs k && genKs C xs ks
end

/-- `instBag`, computed at elements of the coverage. -/
def instBagC (C : Coverage) (xs : List Id) (vs : List Ty) (i : Nat) : Option Nat :=
  if i < top C then
    if mentionsIn xs (elemTy C.elems i) then
      (if passedEl C i then indexNF C else indexOf C) (erase (subst_type (zip_params xs vs) (elemTy C.elems i)))
    else some i
  else none

mutual
/-- `(instSub C xs vs).kind`, computed where the elements are those of the coverage. -/
def instKindC (C : Coverage) (xs : List Id) (vs : List Ty) : Kind → Option Kind
  | .elem i => (instBagC C xs vs i).map .elem
  | .bag i => (instBagC C xs vs i).map .bag
  | .other a => match ctx_type (zip_params xs vs) a with
    | some u => pkind C [] u
    | none => some (.other a)
  | .tuple ks => (instKindsC C xs vs ks).map .tuple
  | .app s ks => (instKindsC C xs vs ks).map (.app s)
  | .fn ks k => match instKindsC C xs vs ks, instKindC C xs vs k with
    | some a, some b => some (.fn a b)
    | _, _ => none
  | .set k => (instKindC C xs vs k).map .set
  | .map k v => match instKindC C xs vs k, instKindC C xs vs v with
    | some a, some b => some (.map a b)
    | _, _ => none
  | k => some k
def instKindsC (C : Coverage) (xs : List Id) (vs : List Ty) : List Kind → Option (List Kind)
  | [] => some []
  | k :: ks => match instKindC C xs vs k, instKindsC C xs vs ks with
    | some a, some b => some (a :: b)
    | _, _ => none
end

/-- The type parameters of the functions of the coverage that have some. -/
def gens (C : Coverage) : List (List Id) :=
  C.defs.filterMap fun d => if d.2.1.isEmpty then none else some d.2.1

/-- Whether the instances of every function with type parameters keep a kind. -/
def fixedAll (C : Coverage) (k : Kind) : Bool := (gens C).all fun xs => fixedK C xs k

/-- Whether quantifiers range over the elements of type `u` of the coverage, or `u` is a type
parameter without elements of the coverage: `quantOf` at `bagOf C u`. -/
def qArg (C : Coverage) (u : Ty) : Bool :=
  match indexOf C u with
  | some l => C.sig.sig.quant l
  | none => isTParam C u

/-- Whether the element `l` of the coverage is of a type parameter whose bags are of elements that quantifiers
range over (`qArg`): one that has no other element, or whose other one is first-order, as where a function that
compares values shares a type parameter with one that only passes them around. -/
def tparamElem (C : Coverage) (l : Nat) : Bool :=
  match elemTy C.elems l with
  | .TypeParameter a => qArg C (.TypeParameter a)
  | _ => false

/-- The elements of the coverage are of erased types, and of the kinds of these, and no quantifier
ranges over those that are only passed around, which the coverage has only where every function with type
parameters only passes around the values of the types that mention them (`localPassed`), or compares those of
each of its type parameters and has entries only at first-order elements (`comparesTPs`, `entriesFo`), where the
element is of a type parameter (`tparamElem`). -/
def elemsFit (C : Coverage) : Bool :=
  (List.range (top C)).all fun l => tyEq (erase (elemTy C.elems l)) (elemTy C.elems l) &&
    (match pkind C [] (elemTy C.elems l) with
    | some k => kindEq k (C.sig.sig.elemKind l)
    | none => false) && (C.sig.sig.foElem l ||
      !C.sig.sig.quant l && C.defs.all fun d => d.2.1.isEmpty || localPassed C d.1 ||
        comparesTPs C d.1 && entriesFo C d.1 && tparamElem C l)

mutual
/-- The types that `u` has where `T` has type parameters, position by position. -/
def argsAt : Ty → Ty → List (Id × Ty)
  | .TypeParameter a, u => [(a, u)]
  | .TupleType ts, .TupleType us => argsAtL ts us
  | .SetType t, .SetType u => argsAt t u
  | .BagType t, .BagType u => argsAt t u
  | .MapType t t', .MapType u u' => argsAt t u ++ argsAt t' u'
  | .FunctionType ts t, .FunctionType us u => argsAtL ts us ++ argsAt t u
  | .ADTType _ ts, .ADTType _ us => argsAtL ts us
  | .RefinementType _ t _, u => argsAt t u
  | _, _ => []
/-- `argsAt` of each type. -/
def argsAtL : List Ty → List Ty → List (Id × Ty)
  | t :: ts, u :: us => argsAt t u ++ argsAtL ts us
  | _, _ => []
end

/-- An element `p` of the body of a function with type parameters `xs` takes the types of the elements
that quantifiers range over only from type arguments at such elements: where its type mentions `xs`, it
has no types of dependent functions, and where it has the type of an element of the coverage that
quantifiers range over, the types it has at the type parameters of `xs` are of such elements
(`qArg`). Where its type doesn't mention `xs`, quantifiers range over it as over the elements of its
type, if it is first-order. Every instance at elements of such types then has `polyQOk` (`polyQOk_canon`). -/
def polyQElem (C : Coverage) (xs : List Id) (p : Nat × Ty) : Bool :=
  if mentionsIn xs p.2 then
    paramsAll (fun _ => true) p.2 && (List.range (top C)).all fun j => !C.sig.sig.quant j ||
      (argsAt p.2 (elemTy C.elems j)).all fun au => !xs.contains au.1 || qArg C au.2
  else !C.sig.sig.foElem p.1 || C.sig.sig.quant p.1 == qArg C (elemTy C.elems p.1)

/-! ## The arguments of compared functions -/

mutual
/-- The type whose values are of the kind `k`, erased, if there is only one. -/
def tyOfKind (C : Coverage) : Kind → Option Ty
  | .int => some .IntegerType
  | .bool => some .BooleanType
  | .prim .unit => some .UnitType
  | .prim .char => some .CharType
  | .prim .real => some .RealType
  | .prim .string => some .StringType
  | .prim .rm => some .RoundingModeType
  | .prim (.bv s w) => some (.BVType s w)
  | .prim (.fp e s) => some (.FPType e s)
  | .other a => some (.TypeParameter a)
  | .elem i => match elemTy C.elems i with
    | .TypeParameter a => some (.TypeParameter a)
    | _ => none
  | .bag i => if i < top C then some (.BagType (elemTy C.elems i)) else none
  | .set k => (tyOfKind C k).map .SetType
  | .map k v => match tyOfKind C k, tyOfKind C v with
    | some t, some u => some (.MapType t u)
    | _, _ => none
  | .tuple ks => (tysOfKind C ks).map .TupleType
  | .fn ks k => match tysOfKind C ks, tyOfKind C k with
    | some ts, some u => some (.FunctionType ts u)
    | _, _ => none
  | .adt s => match sortArity C.sig s with
    | some 0 => some (.ADTType s [])
    | _ => none
  | .app s ks => (tysOfKind C ks).map fun us => .ADTType s (us.take (us.length - innerCount C s))
  | _ => none
def tysOfKind (C : Coverage) : List Kind → Option (List Ty)
  | [] => some []
  | k :: ks => match tyOfKind C k, tysOfKind C ks with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

/-- Whether the only type of the kind `k` is of `ArgTy`, such as that of a sort whose fields hold bags,
where it is a type of elements that quantifiers may range over. -/
def oneArgOk (C : Coverage) (k : Kind) : Bool := match tyOfKind C k with
  | some u => noBag C.names u && argTyCheck C.names C.sig C.elems u k
  | none => false

mutual
/-- Whether each type of this kind (`kindOf`) is of `ArgTy`: the check of the kinds of the arguments
of the functions that the input compares, since the lambdas of a value may have any parameters of
these kinds. -/
def argKindOk (C : Coverage) : Kind → Bool
  | .prim (.bv _ w) => decide (0 < w)
  | .prim (.fp e s) => fp_format e s
  | .int | .bool | .prim _ => true
  | .elem i => decide (i < top C) && C.sig.sig.quant i
  | .other a => match indexOf C (.TypeParameter a) with
    | some i => decide (i < top C) && C.sig.sig.quant i && kindEq (C.sig.sig.elemKind i) (.other a)
    | none => true
  | .bag i => decide (i < top C) && noBag C.names (elemTy C.elems i) &&
      argTyCheck C.names C.sig C.elems (.BagType (elemTy C.elems i)) (.bag i)
  | .set k => argKindOk C k && foCheck C.sig k
  | .map k v => argKindOk C k && argKindOk C v && foCheck C.sig k
  | .tuple ks => argKindsOk C ks
  | .adt s => (noBag C.names (.ADTType s []) &&
      match C.sig.sorts.lookup s with | some ([], _) => true | _ => false) || oneArgOk C (.adt s)
  | .app s ks => oneArgOk C (.app s ks)
  | _ => false
def argKindsOk (C : Coverage) : List Kind → Bool
  | [] => true
  | k :: ks => argKindOk C k && argKindsOk C ks
end

/-- What the encodings of a lambda whose kinds mention the type parameters `xs` ask of the types `ts` of its
parameters and their kinds `ks`, where the input compares functions: `xs` isn't empty, the types have their type
parameters among `xs`, bags of elements of the coverage where they mention `xs`, the type arguments that the
signature gives their sorts, and the kinds `ks`. At an instance or a closure, the parameters are then of the
types that the substitution makes of `ts`, whose kinds are those that `instSub` makes of `ks`, so that where
these are compared, `fitBase` gives them `ArgTy` from their kinds, at the elements past the coverage that the
type parameters are bound to (the pins of `lamTe` and `instTe`). -/
def lamArgsOk (C : Coverage) (xs : List Id) (ts : List Ty) (ks : List Kind) : Bool :=
  !xs.isEmpty && tpsInL xs ts && bagsInL C xs ts && paramTysOk C.sig ts && keyOksC C ts &&
    match pkindsIn C [] [] ts with
    | some l => kindsEq l ks
    | none => false

/-- What the kinds of the parameters of the lambdas in a function with the type parameters `xs` are to their
types `ts`: they don't mention `xs`, and where the input compares functions of these kinds, they are the
kinds of the types, which are closed and of `ArgTy`. The closures of every instance of the function then have
the kinds and the types of the parameters of the lambda. Where `rel`, the function's instances pin its type
parameters (`instTe`), and the parameters may instead be of `lamArgsOk`. -/
def lamTyOk (C : Coverage) (xs : List Id) (rel : Bool) (ts : List Ty) (ks : List Kind) : Bool :=
  fixedKs C xs ks && (!C.sig.sig.cmpArgs ks || (closedTys ts &&
    (match pkindsIn C [] [] ts with
      | some l => kindsEq l ks
      | none => false) && paramTysOk C.sig ts && keyOksC C ts && argKindsOk C ks)) ||
    rel && lamArgsOk C xs ts ks

/-- The signature of the coverage, where lambdas are checked with `lamTyOk` at the elements `Te`. -/
def lamSig (C : Coverage) (xs : List Id) (rel : Bool) (Te : Types) : CSig :=
  { C.sig with lam := some (Te, lamTyOk C xs rel) }

/-- A function of the coverage with type parameters has no entries, or an entry at the elements of its
type parameters as `polyOk` asks, and its other entries are what `instSub` makes of this one, or, for a
function of `polyPassed`, entries at first-order elements whose kinds no instance changes (`fixedAll`):
its instances send the elements that are only passed around to those of `passOf`, not to these. Its body has
no quantifiers, and where the signature compares functions (`cmpArgs`), its lambdas are of `lamTyOk`: the
kinds of a lambda over its type parameters can become, at an instance, kinds of functions that the input
compares. Those whose kinds mention the type parameters are accepted only where the body has elements of the
type parameters (not `polyPlain`), and the kinds of the compared functions are of `argKindsOk`. Where the input
compares functions, the types of the elements of the body have the type arguments of their sorts, which those
of its instances (`argTysAt`) then have too. -/
def polyFnOk (C : Coverage) (d : Id × List Id × List Id × Expr × Expr) : Bool :=
  d.2.1.isEmpty || (C.sig.funs.all fun e => e.1 != d.1) ||
  match tparamElems C d.1 d.2.1, C.defs.lookup d.1 with
  | some js, some (xs, ps, body, body') => match C.sig.sig.funs d.1 js, entryAt C.scopes d.1 js with
    | some (ks, k), some c =>
      xs == d.2.1 && (!anyE isQ (fun _ => false) body &&
        (C.sig.cmpArgs.isEmpty || !anyE Encoded.isLam (fun _ => false) body ||
          encodesCheck C.names (lamSig C xs (!polyPlain C d.1) c.types) c.types (kindOf C.kinds C.sig c)
            (C.sig.total.contains (d.1, js)) (ps.zip ks) body body' k (C.sig.flat.contains (d.1, js)) &&
            C.sig.cmpArgs.all (argKindsOk C))) &&
      c.types.all (fun p => decide (p.1 < top C) && tyEq p.2 (elemTy C.elems p.1) && tyEq (erase p.2) p.2 &&
        okTyC C p.2 && bagsIn C xs p.2) &&
      c.types.all (polyQElem C xs) && genK C xs k && genKs C xs ks &&
      (C.sig.cmpArgs.isEmpty || c.types.all fun p => paramTyOk C.sig p.2) &&
      c.types.all (fun p => keyOkC C p.2) &&
      C.sig.funs.all fun e => e.1 != d.1 || (e.2.1.length == xs.length && e.2.1.all (· < top C) &&
        ((match instKindsC C xs (e.2.1.map (elemTy C.elems)) (k :: ks) with
          | some l => kindsEq l (e.2.2.2 :: e.2.2.1)
          | none => false) ||
          polyPassed C d.1 && allLocal C && e.2.1.all C.sig.sig.foElem && fixedAll C e.2.2.2 && e.2.2.1.all (fixedAll C)) &&
        C.sig.total.contains (d.1, e.2.1) == C.sig.total.contains (d.1, js))
    | _, _ => false
  | _, _ => false

/-- The entry `e` of the uninterpreted function `f` with the type parameters `xs` is what `instSub`
makes of its entry at the elements of `xs`, as total, and that entry has kinds in terms of `xs` and
isn't flat. The coverage has no function `f`. -/
def unintGenOk (C : Coverage) (f : Id) (xs : List Id) (e : Id × List Nat × List Kind × Kind) : Bool :=
  match tparamElems C f xs with
  | some js => match entryAt C.sig.unint f js with
    | some (ks, k) => genK C xs k && genKs C xs ks && !C.sig.flat.contains (f, js) &&
        C.sig.funs.all (·.1 != f) &&
        e.2.1.length == xs.length && e.2.1.all (· < top C) &&
        (match instKindsC C xs (e.2.1.map (elemTy C.elems)) (k :: ks) with
          | some l => kindsEq l (e.2.2.2 :: e.2.2.1)
          | none => false) &&
        C.sig.total.contains (f, e.2.1) == C.sig.total.contains (f, js)
    | none => false
  | none => false

/-- Whether the signature of the coverage takes the functions with type parameters at other types. -/
def polyOk (C : Coverage) : Bool :=
  elemsFit C && C.sig.totalAt.all (fun e => (polyOf C e.1).isNone || polyTotal C e.1) &&
    C.sig.flat.all (fun e => (entryAt C.sig.funs e.1 e.2).isSome || (entryAt C.sig.unint e.1 e.2).isSome) &&
    C.sig.total.all (fun e => (entryAt C.sig.funs e.1 e.2).isSome || (entryAt C.sig.unint e.1 e.2).isSome) &&
    C.sig.funs.all (fun e => (polyOf C e.1).isSome ||
      (e.2.1.isEmpty && fixedAll C e.2.2.2 && e.2.2.1.all (fixedAll C))) &&
    C.sig.unint.all (fun e => (polyOf C e.1).isNone && match unintTParams C e.1 with
      | none => e.2.1.all (fun i => decide (i < top C) && (gens C).all fun xs => !mentionsIn xs (elemTy C.elems i)) &&
          fixedAll C e.2.2.2 && e.2.2.1.all (fixedAll C)
      | some xs => unintGenOk C e.1 xs e) &&
    C.sig.ctors.all (fun e => e.2.2.all fun p => fixedAll C p.2) &&
    C.sig.pctors.all (fun e => e.2.2.all fun p => fixedAll C p.2) &&
    fixedAll C C.sig.paramKind && C.defs.all (polyFnOk C) && elemsOk C.plain

/-- Whether the instances of `f` at the type arguments `tps` may pin its type parameters to them (`instTe`):
where the input compares functions and the body of `f` has elements of its type parameters, the type
arguments have the type arguments of their sorts. -/
def argTysAt (C : Coverage) (f : Id) (tps : List Ty) : Bool :=
  (C.sig.cmpArgs.isEmpty || polyPlain C f || tps.all (paramTyOk C.sig)) &&
    (polyPlain C f || tps.all (keyOkC C))

/-- Whether the entry `e` of the coverage at type arguments, such as types of functions, is the one of a function
with type parameters that its entry at the elements of these gives there (`polyAt`, `atOk_sound`), of kinds
that no instance of a function changes. The entries of the bodies of functions with type parameters at type
arguments that mention these have other kinds at their instances. -/
def atOk (C : Coverage) (e : Id × List Ty × List Kind × Kind) : Bool :=
  match polyOf C e.1 with
  | some xs => match tparamElems C e.1 xs with
    | some js => match C.sig.sig.funs e.1 js with
      | some (ks, k) => e.2.1.length == xs.length &&
          ((polyPlain C e.1 || !freeTPs e.2.1 && tysEq (erase_all e.2.1) e.2.1 &&
            ((erase_all e.2.1).all (okTyC C) || polyPassed C e.1 && e.2.1.all (noBag C.names))) &&
            argTysAt C e.1 e.2.1) &&
          (match instKindsC C xs (erase_all e.2.1) (k :: ks) with
            | some l => kindsEq l (e.2.2.2 :: e.2.2.1)
            | none => false) && fixedAll C e.2.2.2 && e.2.2.1.all (fixedAll C)
      | none => false
    | none => false
  | none => false

/-- Whether the entries of the coverage at type arguments are those that `polyAt` gives (`atOk`). -/
def atsOk (C : Coverage) : Bool := C.sig.funsAt.isEmpty || polyOk C && C.sig.funsAt.all (atOk C)

/-- The types `us` are of `okTy`. -/
noncomputable def okArgs (C : Coverage) (us : List Ty) : Bool := us.all (okTy C)

/-- The elements that quantifiers may range over in `sigOf C`: those of the coverage below `top C`,
and those of other type parameters. -/
noncomputable def quantOf (C : Coverage) (i : Nat) : Bool :=
  if i < top C then C.sig.sig.quant i
  else !isPass C i && isTParam C (elemsAt C i) && tyEq (erase (elemCode C i)) (elemCode C i)

/-- The instance of a function with type parameters at the elements `is` takes the types of the
elements that quantifiers range over (`quantOf`) only from type arguments at such elements: the type
parameters of the types of such elements of its body are bound, at their first occurrence, to
arguments at elements of `quantOf`. A call then binds these exactly where the arguments are bound
exactly at the elements that quantifiers range over. -/
noncomputable def polyQOk (C : Coverage) (f : Id) (is : List Nat) : Bool :=
  match polyOf C f with
  | some xs => match tparamElems C f xs with
    | some js => match entryAt C.scopes f js with
      | some c => c.types.all fun p => !quantOf C (instBag C xs (is.map (elemsAt C)) p.1) ||
          !mentionsIn xs p.2 || paramsAll (fun a => (xs.zip (is.map (quantOf C))).lookup a != some false) p.2
      | none => true
    | none => true
  | none => true

/-- The entry of a function with type parameters at the elements `is`, where the coverage has none, and where
the types of the elements may pin its type parameters (`argTysAt`). -/
noncomputable def polyFuns (C : Coverage) (f : Id) (is : List Nat) : Option (List Kind × Kind) :=
  if polyOk C && (okArgs C (is.map (elemsAt C)) || polyPassed C f && (is.map (elemsAt C)).all (noBag C.names)) &&
      (C.sig.sig.funs f is).isNone && (C.sig.sig.unint f is).isNone && polyQOk C f is &&
      argTysAt C f (is.map (elemsAt C))
  then polyEntry C f (is.map (elemsAt C))
  else none

/-- The entry of an uninterpreted function with type parameters of the coverage at the types `us`. -/
noncomputable def unintEntry (C : Coverage) (f : Id) (us : List Ty) : Option (List Kind × Kind) :=
  match unintTParams C f with
  | some xs => match tparamElems C f xs with
    | some js => if us.length = xs.length then
        (C.sig.sig.unint f js).map fun e => (e.1.map (instSub C xs us).kind, (instSub C xs us).kind e.2)
      else none
    | none => none
  | none => none

/-- Whether the entry of an uninterpreted function with type parameters at the elements of these is total. -/
def unintTotal (C : Coverage) (f : Id) : Bool :=
  match unintTParams C f with
  | some xs => match tparamElems C f xs with
    | some js => C.sig.sig.total f js
    | none => false
  | none => false

/-- The entry of an uninterpreted function with type parameters at the elements `is`: what `instSub`
makes of its entry at the elements of its type parameters, at the types of `is`. -/
noncomputable def polyUnint (C : Coverage) (f : Id) (is : List Nat) : Option (List Kind × Kind) :=
  if polyOk C && (is.map (elemsAt C)).all (noBag C.names) && (C.sig.sig.unint f is).isNone && (C.sig.sig.funs f is).isNone
  then unintEntry C f (is.map (elemsAt C))
  else none

/-- The entry of a function with type parameters at type arguments: the entry at their erasure, at any
type arguments if the types of the elements of its body don't mention its type parameters
(`polyPlain`), and at erased ones of `okTy` without type parameters otherwise. -/
noncomputable def polyAt (C : Coverage) (f : Id) (tps : List Ty) : Option (List Kind × Kind) :=
  if polyOk C && (polyPlain C f || (!freeTPs tps && okArgs C (erase_all tps) && tysEq (erase_all tps) tps) ||
      polyPassed C f && !freeTPs tps && tysEq (erase_all tps) tps && tps.all (noBag C.names)) &&
      argTysAt C f tps then
    polyEntry C f (erase_all tps)
  else none

/-- The entries of the coverage at type arguments are those that `polyAt` gives there, of kinds that no
instance of a function changes (`atsOk_sound`). -/
def AtsOk (C : Coverage) : Prop :=
  ∀ f tps ks k, (f, tps, ks, k) ∈ C.sig.funsAt → C.sig.sig.funs f [] = none ∧ polyAt C f tps = some (ks, k) ∧
    fixedAll C k = true ∧ ∀ k' ∈ ks, fixedAll C k' = true

/-- The elements that the types of map keys of `sigOf C` may hold: the first-order ones of the coverage,
and those past it of types of `okTy` whose sorts have the type arguments of the signature (`keyOkK`),
which are then of their kinds (`ktyF_kindOf`). -/
noncomputable def keyElem (C : Coverage) (i : Nat) : Bool :=
  if i < top C then C.sig.sig.foElem i
  else !fnElem C (elemsAt C i) && keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) (elemsAt C i)

/-- The signature of the coverage, with the elements of every other type, of the kinds of their
types, where quantifiers may range over those of other type parameters, functions without type
parameters called at any type arguments, functions with type parameters at the instances of
`polyFuns` and `polyAt`, uninterpreted functions with type parameters at those of `polyUnint`, and
map keys of the types of `KTy` at these kinds, whose elements are of `keyElem`. -/
noncomputable def sigOf (C : Coverage) : Sig :=
  let S := C.sig.sig
  { S with
    elemKind := fun i => if i < top C then S.elemKind i
      else if fnElem C (elemsAt C i) then .other "" else kindOf (K_of C) (elemsAt C i)
    quant := quantOf C
    foElem := fun i => if i < top C then S.foElem i else !fnElem C (elemsAt C i)
    funsAt := fun f tps => ((S.funs f []).or (S.funsAt f tps)).or (polyAt C f tps)
    totalAt := fun f tps => S.total f [] || S.totalAt f tps || ((polyAt C f tps).isSome && polyTotal C f)
    funs := fun f is => (S.funs f is).or (polyFuns C f is)
    total := fun f is => S.total f is || ((polyFuns C f is).isSome && polyTotal C f) ||
      ((polyUnint C f is).isSome && unintTotal C f)
    unint := fun f is => (S.unint f is).or (polyUnint C f is)
    lamTys := fun _ _ _ => True
    elemTys := fun T0 => T0 = elemsAt C
    keyTy := fun Te => KTy C.sig.arity S.paramKind
      (fun i => if i < top C then S.elemKind i
        else if fnElem C (elemsAt C i) then .other "" else kindOf (K_of C) (elemsAt C i))
      (fun i T => Te i T ∧ keyElem C i = true)
    erased := fun f => C.erased.contains f }

/-- The types of the elements of `sigOf`. -/
noncomputable def teOf (C : Coverage) (i : Nat) (T : Ty) : Prop :=
  erase T = elemsAt C i ∧ (quantOf C i = true → T = elemsAt C i)

/-- The types of the elements are erased. -/
theorem elemsAt_erase (hel : elemsOk C.plain = true) (i : Nat) : erase (elemsAt C i) = elemsAt C i := by
  by_cases h : i < top C
  · simp only [elemsAt, h, ↓reduceIte]
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true] at hel
    have := hel.1.2 i (List.mem_range.2 (by simpa [top, Coverage.plain, CSig.noPreds] using h))
    simp only [elemOk, Bool.and_eq_true] at this
    exact tyEq_eq this.1.1.1.1.2
  · simp only [elemsAt, h, ↓reduceIte]
    split
    · exact erase_erase _
    · rfl

theorem teOf_eq (hel : elemsOk C.plain = true) {i : Nat} {T : Ty} (h : elemsAt C i = T) : teOf C i T :=
  ⟨by rw [← h, elemsAt_erase hel], fun _ => h.symm⟩


theorem bagOf_index {C : Coverage} {u : Ty} {i : Nat} (h : indexOf C u = some i) : bagOf C u = i := by
  simp [bagOf, h]

theorem kindsOf_getElem? (K : EncCfg) : ∀ (ts : List Ty) (i : Nat),
    (kindsOf K ts)[i]? = ts[i]?.map (kindOf K)
  | [], _ => by simp [kindsOf]
  | t :: ts, 0 => by simp [kindsOf]
  | t :: ts, i + 1 => by simp [kindsOf, kindsOf_getElem? K ts i]

theorem substKinds_append (ks : List Kind) : ∀ a b : List Kind,
    substKinds ks (a ++ b) = substKinds ks a ++ substKinds ks b
  | [], b => by simp [substKinds]
  | k :: a, b => by simp [substKinds, substKinds_append ks a b]

theorem innerElems_erase (C : Coverage) (s : Id) (ts : List Ty) :
    innerElems C s (erase_all ts) = innerElems C s ts := by
  unfold innerElems
  split
  · simp only [length_erase_all, erase_subst_erase]
  · rfl

/-- The elements of the bags in the values of a sort where `us` stand for `xs` in its type arguments. -/
theorem innerElems_subst (C : Coverage) (xs : List Id) (us : List Ty) (s : Id) (ts : List Ty) :
    innerElems C s (subst_types (zip_params xs us) ts) =
      (innerElems C s ts).map fun u => erase (subst_type (zip_params xs us) u) := by
  unfold innerElems
  split
  · simp only [Inox.QEquiv.subst_types_length]
    split
    · next tps bs _ h =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rw [List.map_map]
      refine List.map_congr_left fun b hb => ?_
      simp only [Function.comp, Inox.QEquiv.subst_erase]
      rw [subst_comp xs us h.1 _ (h.2 b hb), ← erase_subst_erase tps (subst_types _ ts), erase_all_subst_types]
    · simp [subst_type]
  · rfl

theorem innerElems_length (C : Coverage) (s : Id) (ts : List Ty) :
    (innerElems C s ts).length = innerCount C s := by
  unfold innerElems innerCount
  split
  · next h => rw [h]; split <;> simp
  · next h => rw [h]; rfl

theorem innerElems_erased (C : Coverage) (s : Id) (ts : List Ty) : ∀ u ∈ innerElems C s ts, erase u = u := by
  intro u hu
  unfold innerElems at hu
  split at hu
  · split at hu
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu; exact erase_erase _
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu; rfl
  · cases hu

theorem fnTy_erase_eq : ∀ t : Ty, fnTy (erase t) = fnTy t
  | .RefinementType _ t _ => by simp only [erase, fnTy]; exact fnTy_erase_eq t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PiType _ _ | .SigmaType _ _ => rfl

theorem fnTy_subst {σ : List Param} (hσ : ∀ x u, ctx_type σ x = some u → fnTy u = false) :
    ∀ t : Ty, fnTy t = false → fnTy (subst_type σ t) = false
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases h : ctx_type σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .RefinementType _ t _, h => by simp only [subst_type]; exact fnTy_subst hσ t h
  | .FunctionType _ _, h | .PiType _ _, h => by simp [fnTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ | .TupleType _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .ADTType _ _, _ | .SigmaType _ _, _ => rfl

theorem lookup_mem {β : Type} : ∀ {l : List (Id × β)} {a : Id} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem ctx_type_zip_mem_of {a : Id} {u : Ty} : ∀ {xs : List Id} {us : List Ty},
    ctx_type (zip_params xs us) a = some u → u ∈ us
  | [], _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], h => by simp [zip_params, ctx_type] at h
  | x :: xs, v :: us, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem_of h)

theorem foKinds_app (A : Id → Bool) : ∀ a b : List Kind, foKinds A (a ++ b) = (foKinds A a && foKinds A b)
  | [], _ => by simp [foKinds]
  | k :: a, b => by simp only [List.cons_append, foKinds, foKinds_app A a b, Bool.and_assoc]

theorem foKinds_bagKinds (A : Id → Bool) {β : Type} (f : β → Nat) :
    ∀ l : List β, foKinds A (l.map fun u => .bag (f u)) = true
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, foKinds, foKind, foKinds_bagKinds A f l, Bool.and_self]

mutual
/-- `fkTy` is `foKind` of the kind at `K0 C`. -/
theorem fkTy_eq : ∀ u : Ty, fkTy C u = foKind (foOf C.sig) (Encoded.kindOf (K0 C) u)
  | .TupleType ts => by simp only [fkTy, Encoded.kindOf, foKind]; exact fkTys_eq ts
  | .SetType t => by simp only [fkTy, Encoded.kindOf, foKind]; exact fkTy_eq t
  | .RefinementType _ t _ => by simp only [fkTy, Encoded.kindOf]; exact fkTy_eq t
  | .MapType k v => by simp only [fkTy, Encoded.kindOf, foKind, fkTy_eq k, fkTy_eq v]
  | .ADTType s ts => by
    simp only [fkTy, Encoded.kindOf]
    cases hg : genOf C s
    · simp only [K0, hg, Bool.false_eq_true, ↓reduceIte, foKind, Bool.not_false, Bool.true_or, Bool.and_true]
    · simp only [K0, hg, ↓reduceIte, foKind, foKinds_app, foKinds_bagKinds, Bool.and_true, Bool.not_true,
        Bool.false_or, fkTys_eq ts]
  | .SigmaType ps t => by
    simp only [fkTy, Encoded.kindOf, foKind, foKinds_app, foKinds, Bool.and_true, fkTysP_eq ps, fkTy_eq t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType | .BagType _ | .FunctionType _ _
  | .PiType _ _ => rfl
theorem fkTys_eq : ∀ ts : List Ty, fkTys C ts = foKinds (foOf C.sig) (Encoded.kindsOf (K0 C) ts)
  | [] => rfl
  | t :: ts => by simp only [fkTys, Encoded.kindsOf, foKinds, fkTy_eq t, fkTys_eq ts]
theorem fkTysP_eq : ∀ ps : List Param, fkTysP C ps = foKinds (foOf C.sig) (Encoded.kindsOfP (K0 C) ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [fkTysP, Encoded.kindsOfP, foKinds, fkTy_eq t, fkTysP_eq ps]
end

theorem fkTy_erase (t : Ty) : fkTy C (erase t) = fkTy C t := by
  rw [fkTy_eq, fkTy_eq, kindOf_erase]

theorem fkTys_append : ∀ {ts us : List Ty}, fkTys C ts = true → fkTys C us = true →
    fkTys C (append_types ts us) = true
  | [], _, _, h => h
  | t :: ts, us, h1, h2 => by
    simp only [fkTys, append_types, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, fkTys_append h1.2 h2⟩

section
variable {σ : List Param} (hσ : ∀ x u, ctx_type σ x = some u → fkTy C u = true)
include hσ

set_option linter.unusedSectionVars false in
mutual
/-- Types of kinds without functions stay so where such types stand for type parameters. -/
theorem fkTy_subst : ∀ t : Ty, fkTy C t = true → fkTy C (subst_type σ t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases h : ctx_type σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType ts, h => by simp only [fkTy, subst_type] at h ⊢; exact fkTys_subst ts h
  | .SetType t, h => by simp only [fkTy, subst_type] at h ⊢; exact fkTy_subst t h
  | .RefinementType _ t _, h => by simp only [fkTy, subst_type] at h ⊢; exact fkTy_subst t h
  | .MapType k v, h => by
    simp only [fkTy, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨fkTy_subst k h.1, fkTy_subst v h.2⟩
  | .ADTType s ts, h => by
    simp only [fkTy, subst_type, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, h.2.imp id (fkTys_subst ts)⟩
  | .SigmaType ps t, h => by
    simp only [fkTy, subst_type, Bool.and_eq_true] at h ⊢
    exact fkTys_append (fkTysP_subst ps h.1) (by simp only [fkTys, fkTy_subst t h.2, Bool.and_self])
  | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by simp [fkTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .BagType _, _ => rfl
theorem fkTys_subst : ∀ ts : List Ty, fkTys C ts = true → fkTys C (subst_types σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [fkTys, subst_types, Bool.and_eq_true] at h ⊢; exact ⟨fkTy_subst t h.1, fkTys_subst ts h.2⟩
theorem fkTysP_subst : ∀ ps : List Param, fkTysP C ps = true → fkTys C (subst_params σ ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [fkTysP, fkTys, subst_params, Bool.and_eq_true] at h ⊢; exact ⟨fkTy_subst t h.1, fkTysP_subst ps h.2⟩
end
end

theorem bagsFos_append : ∀ {ts us : List Ty}, bagsFos C ts = true → bagsFos C us = true →
    bagsFos C (append_types ts us) = true
  | [], _, _, h => h
  | t :: ts, us, h1, h2 => by
    simp only [bagsFos, append_types, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, bagsFos_append h1.2 h2⟩

mutual
/-- Erasure keeps the types whose bags have elements of `fkTy`. -/
theorem bagsFo_erase : ∀ t : Ty, bagsFo C t = true → bagsFo C (erase t) = true
  | .BagType t, h => by
    simp only [bagsFo, erase, Bool.and_eq_true, erase_erase] at h ⊢
    exact ⟨h.1, bagsFo_erase t h.2⟩
  | .TupleType ts, h => by simp only [bagsFo, erase] at h ⊢; exact bagsFos_erase ts h
  | .SetType t, h => by simp only [bagsFo, erase] at h ⊢; exact bagsFo_erase t h
  | .RefinementType _ t _, h => by simp only [bagsFo, erase] at h ⊢; exact bagsFo_erase t h
  | .MapType k v, h => by
    simp only [bagsFo, erase, Bool.and_eq_true] at h ⊢; exact ⟨bagsFo_erase k h.1, bagsFo_erase v h.2⟩
  | .FunctionType ts t, h => by
    simp only [bagsFo, erase, Bool.and_eq_true] at h ⊢; exact ⟨bagsFos_erase ts h.1, bagsFo_erase t h.2⟩
  | .ADTType s ts, h => by
    simp only [bagsFo, erase, Bool.or_eq_true] at h ⊢
    exact h.imp id (bagsFks_erase ts)
  | .PiType ps t, h => by
    simp only [bagsFo, erase, Bool.and_eq_true] at h ⊢; exact ⟨bagsFoP_erase ps h.1, bagsFo_erase t h.2⟩
  | .SigmaType ps t, h => by
    simp only [bagsFo, erase, Bool.and_eq_true] at h ⊢
    exact bagsFos_append (bagsFoP_erase ps h.1) (by simp only [bagsFos, bagsFo_erase t h.2, Bool.and_self])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _ => rfl
theorem bagsFos_erase : ∀ ts : List Ty, bagsFos C ts = true → bagsFos C (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bagsFos, erase_all, Bool.and_eq_true] at h ⊢; exact ⟨bagsFo_erase t h.1, bagsFos_erase ts h.2⟩
theorem bagsFoP_erase : ∀ ps : List Param, bagsFoP C ps = true → bagsFos C (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [bagsFoP, bagsFos, erase_params, Bool.and_eq_true] at h ⊢
    exact ⟨bagsFo_erase t h.1, bagsFoP_erase ps h.2⟩
theorem bagsFks_erase : ∀ ts : List Ty, bagsFks C ts = true → bagsFks C (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bagsFks, erase_all, Bool.and_eq_true, fkTy_erase] at h ⊢
    exact ⟨⟨h.1.1, bagsFo_erase t h.1.2⟩, bagsFks_erase ts h.2⟩
end

section
variable {σ : List Param}
  (hσ : ∀ x u, ctx_type σ x = some u → fkTy C u = true ∧ bagsFo C u = true)
include hσ

set_option linter.unusedSectionVars false in
mutual
/-- Types whose bags have elements of `fkTy` stay so where such types of `fkTy` stand for type
parameters. -/
theorem bagsFo_subst : ∀ t : Ty, bagsFo C t = true → bagsFo C (subst_type σ t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases h : ctx_type σ x with
    | none => rfl
    | some u => exact (hσ x u h).2
  | .BagType t, h => by
    simp only [bagsFo, subst_type, Bool.and_eq_true, fkTy_erase] at h ⊢
    exact ⟨fkTy_subst (fun x u h => (hσ x u h).1) t h.1, bagsFo_subst t h.2⟩
  | .TupleType ts, h => by simp only [bagsFo, subst_type] at h ⊢; exact bagsFos_subst ts h
  | .SetType t, h => by simp only [bagsFo, subst_type] at h ⊢; exact bagsFo_subst t h
  | .RefinementType _ t _, h => by simp only [bagsFo, subst_type] at h ⊢; exact bagsFo_subst t h
  | .MapType k v, h => by
    simp only [bagsFo, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨bagsFo_subst k h.1, bagsFo_subst v h.2⟩
  | .FunctionType ts t, h => by
    simp only [bagsFo, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨bagsFos_subst ts h.1, bagsFo_subst t h.2⟩
  | .ADTType s ts, h => by
    simp only [bagsFo, subst_type, Bool.or_eq_true] at h ⊢
    exact h.imp id (bagsFks_subst ts)
  | .PiType ps t, h => by
    simp only [bagsFo, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨bagsFoP_subst ps h.1, bagsFo_subst t h.2⟩
  | .SigmaType ps t, h => by
    simp only [bagsFo, subst_type, Bool.and_eq_true] at h ⊢
    exact bagsFos_append (bagsFoP_subst ps h.1) (by simp only [bagsFos, bagsFo_subst t h.2, Bool.and_self])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem bagsFos_subst : ∀ ts : List Ty, bagsFos C ts = true → bagsFos C (subst_types σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bagsFos, subst_types, Bool.and_eq_true] at h ⊢; exact ⟨bagsFo_subst t h.1, bagsFos_subst ts h.2⟩
theorem bagsFoP_subst : ∀ ps : List Param, bagsFoP C ps = true → bagsFos C (subst_params σ ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [bagsFoP, bagsFos, subst_params, Bool.and_eq_true] at h ⊢
    exact ⟨bagsFo_subst t h.1, bagsFoP_subst ps h.2⟩
theorem bagsFks_subst : ∀ ts : List Ty, bagsFks C ts = true → bagsFks C (subst_types σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bagsFks, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨⟨fkTy_subst (fun x u h => (hσ x u h).1) t h.1.1, bagsFo_subst t h.1.2⟩, bagsFks_subst ts h.2⟩
end
end

theorem bagsFks_mem : ∀ {ts : List Ty}, bagsFks C ts = true → ∀ t ∈ ts, fkTy C t = true ∧ bagsFo C t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [bagsFks, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact bagsFks_mem h.2 u hu

/-- The elements of the bags in the values of a sort with type parameters at type arguments of
`bagsFks` are of `fkTy` and of `bagsFo`, where those of the sorts are (`innerFo`). -/
theorem innerElems_fo (hin : innerFo C = true) {s : Id} {ts : List Ty} (hts : bagsFks C ts = true) :
    ∀ u ∈ innerElems C s ts, fkTy C u = true ∧ bagsFo C u = true := by
  intro u hu
  unfold innerElems at hu
  split at hu
  · rename_i tps bs hl
    have hm := lookup_mem hl
    split at hu
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
      have := List.all_eq_true.1 (List.all_eq_true.1 hin _ hm) b hb
      simp only [Bool.and_eq_true] at this
      have hσ : ∀ x u, ctx_type (zip_params tps ts) x = some u → fkTy C u = true ∧ bagsFo C u = true :=
        fun x u h => bagsFks_mem hts u (ctx_type_zip_mem_of h)
      exact ⟨by rw [fkTy_erase]; exact fkTy_subst (fun x u h => (hσ x u h).1) _ this.1,
        bagsFo_erase _ (bagsFo_subst hσ _ this.2)⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu; exact ⟨rfl, rfl⟩
  · cases hu

/-- The kinds of the bags of the elements `us`. -/
noncomputable def bagKinds (C : Coverage) (us : List Ty) : List Kind := us.map fun u => .bag (bagOf C u)

theorem argKinds_K (C : Coverage) (s : Id) (ts : List Ty) :
    argKinds (K_of C) s ts = kindsOf (K_of C) ts ++ bagKinds C (innerElems C s ts) := by
  show _ ++ (innerElems C s (erase_all ts)).map _ = _
  rw [innerElems_erase]; rfl

theorem kindOf_adt (C : Coverage) (s : Id) (ts : List Ty) : kindOf (K_of C) (.ADTType s ts) =
    if genOf C s then .app s (kindsOf (K_of C) ts ++ bagKinds C (innerElems C s ts)) else .adt s := by
  rw [← argKinds_K]; rfl

theorem kindsOf_length (K : EncCfg) : ∀ ts : List Ty, (kindsOf K ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [kindsOf, kindsOf_length K ts]

/-- The kinds that stand for the type parameters `xs` and the elements `bs` past them. -/
noncomputable def paramKinds (C : Coverage) (xs : List Id) (us bs : List Ty) : List Kind :=
  kindsOf (K_of C) us ++ bagKinds C (bs.map fun b => erase (subst_type (zip_params xs us) b))

/-- The kinds of a sort at type arguments are those that stand for its type parameters. -/
theorem argKinds_params {C : Coverage} {s : Id} {tparams : List Id} {us : List Ty}
    (hi : innerIn C s tparams = true) (hl : tparams.length = us.length) :
    argKinds (K_of C) s us = paramKinds C tparams us (sortBags C s) := by
  rw [argKinds_K, paramKinds]
  congr 2
  unfold innerIn at hi
  unfold innerElems sortBags
  split at hi
  · next tps bs h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨rfl, hi⟩ := hi
    simp [h, hl, hi, Function.comp_def, Inox.QEquiv.subst_erase]
  · next h => simp [h]

theorem pbag_subst (C : Coverage) {xs : List Id} {us bs : List Ty} (hl : xs.length = us.length) {u : Ty}
    (hu : erase u = u) {k : Kind} (h : pbag C xs bs u = some k) :
    .bag (bagOf C (erase (subst_type (zip_params xs us) u))) = substKind (paramKinds C xs us bs) k := by
  unfold pbag at h
  split at h
  · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hlt, he, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    have he := tyEq_eq he
    simp only [substKind, paramKinds, hl]
    rw [← kindsOf_length (K_of C) us, List.getElem?_append_right (by omega)]
    simp [bagKinds, List.getElem?_eq_getElem hlt, he]
  · next hm =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [subst_unmentioned xs us u (by simpa using hm), erase_erase, hu, bagOf_index hi]
    rfl

theorem pbags_subst (C : Coverage) {xs : List Id} {us bs : List Ty} (hl : xs.length = us.length) :
    ∀ {vs : List Ty}, (∀ v ∈ vs, erase v = v) → ∀ {ks : List Kind}, pbags C xs bs vs = some ks →
    bagKinds C (vs.map fun u => erase (subst_type (zip_params xs us) u)) = substKinds (paramKinds C xs us bs) ks
  | [], _, ks, h => by
    simp only [pbags, Option.some.injEq] at h
    subst h; rfl
  | v :: vs, he, ks, h => by
    simp only [pbags] at h
    split at h
    · next a b ha hb =>
      cases h
      have h1 := pbag_subst C hl (he v (.head _)) ha
      have h2 := pbags_subst C hl (fun v hv => he v (.tail _ hv)) hb
      simp only [bagKinds, List.map_cons, substKinds] at h2 ⊢
      rw [h1, h2]
    · cases h

mutual
/-- `pkind` gives the kind of a type under any type arguments of the sort. -/
theorem pkind_subst (C : Coverage) {xs : List Id} {us bs : List Ty} (hl : xs.length = us.length) :
    ∀ (t : Ty) (k : Kind), pkindIn C xs bs t = some k →
    kindOf (K_of C) (subst_type (zip_params xs us) t) = substKind (paramKinds C xs us bs) k
  | .TypeParameter a, k, h => by
    simp only [pkindIn] at h
    simp only [subst_type, ctx_type_zip]
    cases hi : idx xs a with
    | none =>
      simp only [hi, Option.some.injEq] at h
      subst h
      rfl
    | some i =>
      simp only [hi, Option.some.injEq] at h
      subst h
      have hi := hl ▸ idx_lt hi
      simp only [substKind, paramKinds]
      rw [List.getElem?_append_left (by rw [kindsOf_length]; exact hi)]
      simp [kindsOf_getElem?, List.getElem?_eq_getElem hi]
  | .TupleType ts, k, h => by
    simp only [pkindIn, Option.map_eq_some_iff] at h
    obtain ⟨ks, h, rfl⟩ := h
    simp only [subst_type, Encoded.kindOf, substKind, pkinds_subst C hl ts ks h]
  | .SetType t, k, h => by
    simp only [pkindIn, Option.map_eq_some_iff] at h
    obtain ⟨k', h, rfl⟩ := h
    simp only [subst_type, Encoded.kindOf, substKind, pkind_subst C hl t k' h]
  | .BagType t, k, h => by
    simp only [pkindIn] at h
    rw [← pbag_subst C hl (erase_erase t) h, Inox.QEquiv.subst_erase]
    rfl
  | .MapType a b, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [subst_type, Encoded.kindOf, substKind, pkind_subst C hl a ka ha, pkind_subst C hl b kb hb]
    · cases h
  | .FunctionType ts t, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [subst_type, Encoded.kindOf, substKind, pkinds_subst C hl ts ka ha, pkind_subst C hl t kb hb]
    · cases h
  | .ADTType s ts, k, h => by
    simp only [pkindIn] at h
    simp only [subst_type, kindOf_adt, innerElems_subst]
    split at h
    · rename_i hg
      split at h
      · rename_i a b ha hb
        cases h
        simp only [hg, ↓reduceIte, substKind, substKinds_append, pkinds_subst C hl ts a ha,
          pbags_subst C hl (innerElems_erased C s ts) hb]
      · cases h
    · rename_i hg
      cases h
      simp only [Bool.not_eq_true] at hg
      simp [hg, substKind]
  | .RefinementType _ t _, k, h => by
    simp only [pkindIn] at h
    simp only [subst_type, pkind_subst C hl t k h]
  | .PiType ps t, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [subst_type, Encoded.kindOf, substKind, pkindsP_subst C hl ps ka ha, pkind_subst C hl t kb hb]
    · cases h
  | .SigmaType ps t, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [subst_type, Encoded.kindOf, kindsOf_append, pkindsP_subst C hl ps ka ha, kindsOf,
        pkind_subst C hl t kb hb, substKind, substKinds_append, substKinds]
    · cases h
  | .IntegerType, k, h | .BooleanType, k, h | .UnitType, k, h | .CharType, k, h | .RealType, k, h
  | .StringType, k, h | .BVType _ _, k, h | .FPType _ _, k, h | .RoundingModeType, k, h
  | .PropType, k, h => by
    simp only [pkindIn, Option.some.injEq] at h
    subst h
    simp [subst_type, Encoded.kindOf, substKind]
theorem pkinds_subst (C : Coverage) {xs : List Id} {us bs : List Ty} (hl : xs.length = us.length) : ∀ (ts : List Ty) (ks : List Kind),
    pkindsIn C xs bs ts = some ks →
    kindsOf (K_of C) (subst_types (zip_params xs us) ts) = substKinds (paramKinds C xs us bs) ks
  | [], ks, h => by
    simp only [pkindsIn, Option.some.injEq] at h
    subst h; simp [subst_types, kindsOf, substKinds]
  | t :: ts, ks, h => by
    simp only [pkindsIn] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [subst_types, kindsOf, substKinds, pkind_subst C hl t a ha, pkinds_subst C hl ts b hb]
    · cases h
theorem pkindsP_subst (C : Coverage) {xs : List Id} {us bs : List Ty} (hl : xs.length = us.length) : ∀ (ps : List Param) (ks : List Kind),
    pkindsPIn C xs bs ps = some ks →
    kindsOf (K_of C) (subst_params (zip_params xs us) ps) = substKinds (paramKinds C xs us bs) ks
  | [], ks, h => by
    simp only [pkindsPIn, Option.some.injEq] at h
    subst h; simp [subst_params, kindsOf, substKinds]
  | .Param _ t :: ps, ks, h => by
    simp only [pkindsPIn] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [subst_params, kindsOf, substKinds, pkind_subst C hl t a ha, pkindsP_subst C hl ps b hb]
    · cases h
end

theorem pbag_kind (C : Coverage) {u : Ty} {k : Kind} (h : pbag C [] [] u = some k) : .bag (bagOf C u) = k := by
  unfold pbag at h
  split at h
  · simp at h
  · obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [bagOf_index hi]

theorem pbags_kind (C : Coverage) : ∀ {us : List Ty} {ks : List Kind}, pbags C [] [] us = some ks →
    bagKinds C us = ks
  | [], ks, h => by
    simp only [pbags, Option.some.injEq] at h
    subst h; rfl
  | u :: us, ks, h => by
    simp only [pbags] at h
    split at h
    · next a b ha hb =>
      cases h
      have h1 := pbag_kind C ha
      have h2 := pbags_kind C hb
      simp only [bagKinds, List.map_cons] at h2 ⊢
      rw [h1, h2]
    · cases h

mutual
/-- Without type parameters of a sort, `pkind` is the kind of the type. -/
theorem pkind_kind (C : Coverage) : ∀ (t : Ty) (k : Kind), pkindIn C [] [] t = some k →
    kindOf (K_of C) t = k
  | .TypeParameter a, k, h => by
    simp only [pkindIn, idx, Option.some.injEq] at h
    subst h; rfl
  | .TupleType ts, k, h => by
    simp only [pkindIn, Option.map_eq_some_iff] at h
    obtain ⟨ks, h, rfl⟩ := h
    simp only [Encoded.kindOf, pkinds_kind C ts ks h]
  | .SetType t, k, h => by
    simp only [pkindIn, Option.map_eq_some_iff] at h
    obtain ⟨k', h, rfl⟩ := h
    simp only [Encoded.kindOf, pkind_kind C t k' h]
  | .BagType t, k, h => by
    simp only [pkindIn] at h
    exact pbag_kind C h
  | .MapType a b, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [Encoded.kindOf, pkind_kind C a ka ha, pkind_kind C b kb hb]
    · cases h
  | .FunctionType ts t, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [Encoded.kindOf, pkinds_kind C ts ka ha, pkind_kind C t kb hb]
    · cases h
  | .ADTType s ts, k, h => by
    simp only [pkindIn] at h
    rw [kindOf_adt]
    split at h
    · rename_i hg
      split at h
      · rename_i a b ha hb
        cases h
        simp only [hg, ↓reduceIte, pkinds_kind C ts a ha, pbags_kind C hb]
      · cases h
    · rename_i hg
      cases h
      simp only [Bool.not_eq_true] at hg
      simp [hg]
  | .RefinementType _ t _, k, h => by
    simp only [pkindIn] at h
    simp only [Encoded.kindOf, pkind_kind C t k h]
  | .PiType ps t, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [Encoded.kindOf, pkindsP_kind C ps ka ha, pkind_kind C t kb hb]
    · cases h
  | .SigmaType ps t, k, h => by
    simp only [pkindIn] at h
    split at h
    · rename_i ka kb ha hb
      cases h
      simp only [Encoded.kindOf, pkindsP_kind C ps ka ha, pkind_kind C t kb hb]
    · cases h
  | .IntegerType, k, h | .BooleanType, k, h | .UnitType, k, h | .CharType, k, h | .RealType, k, h
  | .StringType, k, h | .BVType _ _, k, h | .FPType _ _, k, h | .RoundingModeType, k, h
  | .PropType, k, h => by
    simp only [pkindIn, Option.some.injEq] at h
    subst h; rfl
theorem pkinds_kind (C : Coverage) : ∀ (ts : List Ty) (ks : List Kind), pkindsIn C [] [] ts = some ks →
    kindsOf (K_of C) ts = ks
  | [], ks, h => by
    simp only [pkindsIn, Option.some.injEq] at h
    subst h; rfl
  | t :: ts, ks, h => by
    simp only [pkindsIn] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [kindsOf, pkind_kind C t a ha, pkinds_kind C ts b hb]
    · cases h
theorem pkindsP_kind (C : Coverage) : ∀ (ps : List Param) (ks : List Kind), pkindsPIn C [] [] ps = some ks →
    kindsOfP (K_of C) ps = ks
  | [], ks, h => by
    simp only [pkindsPIn, Option.some.injEq] at h
    subst h; rfl
  | .Param _ t :: ps, ks, h => by
    simp only [pkindsPIn] at h
    split at h
    · rename_i a b ha hb
      cases h
      simp only [kindsOfP, pkind_kind C t a ha, pkindsP_kind C ps b hb]
    · cases h
end

mutual
theorem mentionsIn_nil : ∀ t : Ty, mentionsIn [] t = false
  | .TypeParameter _ => rfl
  | .TupleType ts => by simp only [mentionsIn, mentionsInL_nil ts]
  | .SetType t | .BagType t | .RefinementType _ t _ => by simp only [mentionsIn, mentionsIn_nil t]
  | .MapType k v => by simp only [mentionsIn, mentionsIn_nil k, mentionsIn_nil v, Bool.or_false]
  | .FunctionType ts t => by simp only [mentionsIn, mentionsInL_nil ts, mentionsIn_nil t, Bool.or_false]
  | .ADTType _ ts => by simp only [mentionsIn, mentionsInL_nil ts]
  | .PiType ps t | .SigmaType ps t => by
    simp only [mentionsIn, mentionsInP_nil ps, mentionsIn_nil t, Bool.or_false]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem mentionsInL_nil : ∀ ts : List Ty, mentionsInL [] ts = false
  | [] => rfl
  | t :: ts => by simp only [mentionsInL, mentionsIn_nil t, mentionsInL_nil ts, Bool.or_false]
theorem mentionsInP_nil : ∀ ps : List Param, mentionsInP [] ps = false
  | [] => rfl
  | .Param _ t :: ps => by simp only [mentionsInP, mentionsIn_nil t, mentionsInP_nil ps, Bool.or_false]
end

/-- Without a substitution, a type is its erasure. -/
theorem subst_nil (t : Ty) : subst_type [] t = erase t :=
  subst_unmentioned [] [] t (mentionsIn_nil t)

theorem subst_nils (ts : List Ty) : subst_types [] ts = erase_all ts :=
  subst_unmentionedL [] [] ts (mentionsInL_nil ts)

mutual
/-- Erased types have no free variables. -/
theorem fv_erase (x : Id) : ∀ t : Ty, occurs_free_type x (erase t) = false
  | .TupleType ts => by simp only [erase, occurs_free_type, fv_eraseL x ts]
  | .SetType t | .BagType t => by simp only [erase, occurs_free_type, fv_erase x t]
  | .RefinementType _ t _ => by simp only [erase, fv_erase x t]
  | .MapType k v => by simp only [erase, occurs_free_type, fv_erase x k, fv_erase x v, Bool.or_false]
  | .FunctionType ts t => by
    simp only [erase, occurs_free_type, fv_eraseL x ts, fv_erase x t, Bool.or_false]
  | .ADTType _ ts => by simp only [erase, occurs_free_type, fv_eraseL x ts]
  | .PiType ps t => by
    simp only [erase, occurs_free_type, fv_eraseP x ps, fv_erase x t, Bool.or_false]
  | .SigmaType ps t => by
    simp only [erase, occurs_free_type, fv_append x (erase_params ps) [erase t], fv_eraseP x ps,
      occurs_free_types, fv_erase x t, Bool.or_false]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by simp [erase, occurs_free_type]
theorem fv_eraseL (x : Id) : ∀ ts : List Ty, occurs_free_types x (erase_all ts) = false
  | [] => by simp [erase_all, occurs_free_types]
  | t :: ts => by simp only [erase_all, occurs_free_types, fv_erase x t, fv_eraseL x ts, Bool.or_false]
theorem fv_eraseP (x : Id) : ∀ ps : List Param, occurs_free_types x (erase_params ps) = false
  | [] => by simp [erase_params, occurs_free_types]
  | .Param _ t :: ps => by
    simp only [erase_params, occurs_free_types, fv_erase x t, fv_eraseP x ps, Bool.or_false]
theorem fv_append (x : Id) : ∀ ts us : List Ty,
    occurs_free_types x (append_types ts us) = (occurs_free_types x ts || occurs_free_types x us)
  | [], us => by simp [append_types, occurs_free_types]
  | t :: ts, us => by simp only [append_types, occurs_free_types, fv_append x ts us, Bool.or_assoc]
end

mutual
/-- A type refines its erasure. -/
theorem refines_erase_self : ∀ t : Ty, Refines (erase t) t
  | .TupleType ts => refines_erase_all ts
  | .SetType t => .set (refines_erase_self t)
  | .BagType t => .bag (refines_erase_self t)
  | .RefinementType _ t _ => .refine (refines_erase_self t)
  | .MapType k v => .map (refines_erase_self k) (refines_erase_self v)
  | .FunctionType ts t => .fn (refines_erase_all ts) (refines_erase_self t)
  | .ADTType _ ts => .adt (refines_erase_all ts)
  | .PiType ps t => .pi (refines_erase_params ps) (refines_erase_self t)
  | .SigmaType ps t => .sigma (refines_erase_sigma ps (refines_erase_self t))
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => .refl
theorem refines_erase_all : ∀ ts : List Ty, Refines (.TupleType (erase_all ts)) (.TupleType ts)
  | [] => .refl
  | t :: ts => .tupleCons (refines_erase_self t) (refines_erase_all ts)
theorem refines_erase_params : ∀ ps : List Param,
    Refines (.TupleType (erase_params ps)) (.TupleType (param_types ps))
  | [] => .refl
  | .Param _ t :: ps => .tupleCons (refines_erase_self t) (refines_erase_params ps)
theorem refines_erase_sigma {u : Ty} : ∀ (ps : List Param), Refines (erase u) u →
    Refines (.TupleType (append_types (erase_params ps) [erase u]))
      (.TupleType (append_types (param_types ps) [u]))
  | [], hu => .tupleCons hu .refl
  | .Param _ t :: ps, hu => .tupleCons (refines_erase_self t) (refines_erase_sigma ps hu)
end

/-! ## The check -/

/-- The fields of a constructor, with the kinds of their types (`pkind`). -/
def fieldsOf (C : Coverage) (xs : List Id) (bs : List Ty) : List Param → Option (List (Id × Kind))
  | [] => some []
  | .Param x t :: ps => match pkindIn C xs bs t, fieldsOf C xs bs ps with
    | some k, some fs => some ((x, k) :: fs)
    | _, _ => none

/-- Whether two lists of fields are the same. -/
def fieldsEq : List (Id × Kind) → List (Id × Kind) → Bool
  | [], [] => true
  | (x, k) :: fs, (y, l) :: gs => x == y && kindEq k l && fieldsEq fs gs
  | _, _ => false

theorem fieldsEq_eq : ∀ {a b : List (Id × Kind)}, fieldsEq a b = true → a = b
  | [], [], _ => rfl
  | (x, k) :: fs, (y, l) :: gs, h => by
    simp only [fieldsEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, kindEq_eq h.1.2, fieldsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [fieldsEq] at h

/-- An entry of the constructors of the signature, `c` of the sort `s` with the fields `fs`, is
the constructor `c` of the program, with its fields and the kinds of their types: where the type
parameters of the sort are `.param i` (`gen`), or of types without these. -/
def entryOk (C : Coverage) (cs : List Constructor) (ss : List ADTSort) (gen : Bool)
    (e : Id × Id × List (Id × Kind)) : Bool :=
  match lookup_ctor cs e.1, lookup_sort ss e.2.1 with
  | .Ok (.Constructor _ s fields), .Ok (.Sort _ tparams _ _) =>
    s == e.2.1 && (gen || !mentionsInL tparams (param_types fields)) &&
    (!gen || innerIn C s tparams) &&
    match fieldsOf C (if gen then tparams else []) (if gen then sortBags C s else []) fields with
    | some fs => fieldsEq fs e.2.2
    | none => false
  | _, _ => false

/-- A constructor of the program is in the signature: in `pctors` if its sort is of `genOf`, in
`ctors` otherwise. -/
def ctorFits (C : Coverage) : Constructor → Bool
  | .Constructor c s _ =>
    ((if genOf C s then C.sig.pctors.lookup c else C.sig.ctors.lookup c).map (·.1 == s)).getD false

/-- The invariant `e.2` of a sort `e.1` is of a sort without type parameters, and a function of
the signature without type parameters, from the values of the sort to a truth. -/
def invIn (C : Coverage) (e : Id × Id) : Bool :=
  !genOf C e.1 && C.sig.sig.total e.2 [] &&
  match C.sig.sig.funs e.2 [] with
  | some ([k], kb) => kindEq k (.adt e.1) && truthOf kb
  | _ => false

/-- The invariant `e.2` of a sort `e.1` with type parameters is a function of as many type parameters, from
the values of the sort at these to the Booleans, and the invariant of the sort in the input. -/
def invGenIn (R0 : InputRead) (e : Id × Id) : Bool :=
  match lookup_fun R0.funs e.2, lookup_sort R0.sorts e.1 with
  | .Ok (.FunDef g tparams _ [.ADTType s us] .BooleanType _), .Ok (.Sort _ tps inv _) =>
    g == e.2 && s == e.1 && tysEq us (tparams.map .TypeParameter) && decide tparams.Nodup &&
      tps.length == tparams.length && inv == some e.2
  | _, _ => false

/-- A function of the program has no type parameters, and is in the signature with the kinds of
the types of its parameters and of its result. -/
def funFits (C : Coverage) : FunDef → Bool
  | .FunDef g tparams _ pts r _ => tparams.isEmpty && C.sig.sig.total g [] &&
    match C.sig.sig.funs g [], pkinds C [] pts, pkind C [] r with
    | some (ks, k), some ks', some k' => kindsEq ks ks' && kindEq k k'
    | _, _, _ => false

/-- The elements of the coverage are of the kinds of their types, or of their own. -/
def elemKindIn (C : Coverage) (e : Nat × Ty) : Bool :=
  !C.sig.sig.foElem e.1 || match pkind C [] e.2 with
  | some k => (kindEq k (.elem e.1) || kindEq k (C.sig.sig.elemKind e.1)) && C.sig.sig.foElem e.1
  | none => false

/-- The types of functions that quantifiers range over are of their kinds. -/
def fnKindIn (C : Coverage) (e : Ty × Kind) : Bool :=
  match pkind C [] e.1 with
  | some k => kindEq k e.2
  | none => false

/-- What `foKind_eq_type` asks of the sorts: those with a custom equality aren't sorts with type
arguments of the coverage, and neither these nor the ones of `es`, with fields that have an equality,
have functions in them (`foOf`). -/
def EqSorts (C : Coverage) (ss : List ADTSort) (es : List Id) : Prop :=
  (∀ s, sort_has_equality ss s = true → genOf C s = false) ∧
    (∀ s, sort_has_equality ss s = true ∨ mem_id s es = true → foOf C.sig s = true) ∧
    innerFo C = true

/-- `EqSorts` for the sorts of a program. -/
def eqSortsCheck (C : Coverage) (cs : List Constructor) (ss : List ADTSort) : Bool :=
  C.sig.pctors.all (fun e => !sort_has_equality ss e.2.1) &&
    (C.sig.allCtors.all fun e => foOf C.sig e.2.1 ||
      !(sort_has_equality ss e.2.1 || mem_id e.2.1 (eq_sorts cs ss true))) &&
    innerFo C

theorem eqSortsCheck_sound {C : Coverage} {cs : List Constructor} {ss : List ADTSort}
    (h : eqSortsCheck C cs ss = true) : EqSorts C ss (eq_sorts cs ss true) := by
  simp only [eqSortsCheck, Bool.and_eq_true] at h
  obtain ⟨h, hin⟩ := h
  refine ⟨fun s hs => ?_, fun s hs => ?_, hin⟩

  · simp only [genOf, List.any_eq_false, beq_iff_eq]
    intro e he hes
    have := List.all_eq_true.1 h.1 e he
    rw [hes, hs] at this
    cases this
  · by_cases hm : ∃ e ∈ C.sig.allCtors, e.2.1 = s
    · obtain ⟨e, he, rfl⟩ := hm
      have := List.all_eq_true.1 h.2 e he
      rw [Bool.or_eq_true] at this
      refine this.resolve_right fun h' => ?_
      rcases hs with hs | hs <;> simp [hs] at h'
    · simp only [foOf, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact .inl fun e he hes => hm ⟨e, he, hes⟩

/-! ## `Fit` from the check -/

section Lemmas

theorem subst_types_tparams : ∀ {xs : List Id} {ts : List Ty}, xs.Nodup → xs.length = ts.length →
    subst_types (zip_params xs ts) (xs.map .TypeParameter) = ts := by
  have key : ∀ (xs : List Id) (ts : List Ty) (sub : List Param), xs.Nodup → xs.length = ts.length →
      (∀ x ∈ xs, ctx_type sub x = ctx_type (zip_params xs ts) x) →
        subst_types sub (xs.map .TypeParameter) = ts := by
    intro xs
    induction xs with
    | nil => intro ts _ _ hl _; cases ts with | nil => rfl | cons => cases hl
    | cons x xs ih =>
      intro ts sub hn hl h
      cases ts with
      | nil => cases hl
      | cons t ts =>
        have hx := h x List.mem_cons_self
        simp only [zip_params, ctx_type] at hx
        have ih := ih ts sub (List.nodup_cons.1 hn).2 (by simpa using hl) (fun y hy => by
          rw [h y (List.mem_cons_of_mem _ hy)]
          have hne : x ≠ y := fun e => (List.nodup_cons.1 hn).1 (e ▸ hy)
          simp [zip_params, ctx_type, Ne.symm hne])
        simp [subst_types, subst_type, hx, ih]
  exact fun {xs ts} hn hl => key xs ts _ hn hl fun _ _ => rfl


theorem lookup_ctor_some : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs ∧ ∃ s fs, k = .Constructor c s fs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d a b :: cs, c, k, h => by
    rw [lookup_ctor] at h
    split at h
    · next hc => cases h; subst hc; exact ⟨List.mem_cons_self, a, b, rfl⟩
    · obtain ⟨hm, hk⟩ := lookup_ctor_some h
      exact ⟨List.mem_cons_of_mem _ hm, hk⟩

theorem lookup_fun_some : ∀ {fs : List FunDef} {f : Id} {fd : FunDef}, lookup_fun fs f = .Ok fd →
    fd ∈ fs ∧ ∃ a b c d e, fd = .FunDef f a b c d e
  | [], _, _, h => by simp [lookup_fun] at h
  | .FunDef g a b c d e :: fs, f, fd, h => by
    rw [lookup_fun] at h
    split at h
    · next hc => cases h; subst hc; exact ⟨List.mem_cons_self, a, b, c, d, e, rfl⟩
    · obtain ⟨hm, hk⟩ := lookup_fun_some h
      exact ⟨List.mem_cons_of_mem _ hm, hk⟩

theorem fieldsOf_kinds {C : Coverage} {xs : List Id} {bs : List Ty} : ∀ {ps : List Param} {fs : List (Id × Kind)},
    fieldsOf C xs bs ps = some fs → pkindsIn C xs bs (param_types ps) = some (fs.map Prod.snd)
  | [], fs, h => by simp only [fieldsOf, Option.some.injEq] at h; subst h; rfl
  | .Param x t :: ps, fs, h => by
    simp only [fieldsOf] at h
    split at h
    · rename_i k gs hk hg
      cases h
      simp only [param_types, pkindsIn, hk, fieldsOf_kinds hg, List.map_cons]
    · cases h

theorem fieldsOf_field {C : Coverage} {xs ys : List Id} {bs : List Ty} {sel : Id} {k : Kind} :
    ∀ {ps : List Param} {fs : List (Id × Kind)}, fieldsOf C xs bs ps = some fs →
    fieldKind fs sel = some k → mentionsInL ys (param_types ps) = false →
    ∃ t, field_type sel ps = some t ∧ pkindIn C xs bs t = some k ∧ mentionsIn ys t = false
  | [], fs, h, hk, _ => by
    simp only [fieldsOf, Option.some.injEq] at h; subst h; simp [fieldKind] at hk
  | .Param x t :: ps, fs, h, hk, hm => by
    simp only [fieldsOf] at h
    split at h
    · rename_i k' gs hk' hg
      cases h
      simp only [param_types, mentionsInL, Bool.or_eq_false_iff] at hm
      simp only [fieldKind] at hk
      by_cases hx : x = sel
      · simp only [hx, ite_true, Option.some.injEq] at hk
        subst hk
        exact ⟨t, by simp [field_type, hx], hk', hm.1⟩
      · simp only [hx, ite_false] at hk
        obtain ⟨u, hu, hu', hum⟩ := fieldsOf_field hg hk hm.2
        exact ⟨u, by simp [field_type, hx, hu], hu', hum⟩
    · cases h

theorem selector_types_mem {s sel : Id} {sub : List Param} {fields : List Param} {t : Ty} :
    ∀ {cs : List Constructor} {c : Id}, Constructor.Constructor c s fields ∈ cs →
    field_type sel fields = some t → erase (subst_type sub t) ∈ selector_types cs s sub sel
  | [], _, h, _ => by cases h
  | .Constructor d s2 fs :: cs, c, h, ht => by
    rw [selector_types]
    rcases List.mem_cons.mp h with he | h
    · cases he
      simp [ht]
    · have := selector_types_mem (sub := sub) (cs := cs) h ht
      split
      · split <;> simp [this]
      · exact this

theorem all_same_mem {T : Ty} : ∀ {rest : List Ty} {u : Ty}, all_same_type T rest = true →
    u ∈ T :: rest → u = T
  | _, _, _, .head _ => rfl
  | v :: rest, u, h, .tail _ hm => by
    simp only [all_same_type, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact all_same_mem h.2 (List.mem_cons_of_mem _ hm)

theorem substFields_snd (ks : List Kind) : ∀ fs : List (Id × Kind),
    (substFields ks fs).map Prod.snd = substKinds ks (fs.map Prod.snd)
  | [] => rfl
  | f :: fs => by
    simp only [substFields, List.map_cons, substKinds] at *
    rw [← substFields_snd ks fs]; rfl

end Lemmas

section Fit
variable {C : Coverage} {R0 : InputRead}

/-- What `entryOk` gives of an entry of the constructors of the signature. -/
theorem entry_of {gen : Bool} {e : Id × Id × List (Id × Kind)} (h : entryOk C R0.ctors R0.sorts gen e = true) :
    ∃ fields name tparams inv eq, lookup_ctor R0.ctors e.1 = .Ok (.Constructor e.1 e.2.1 fields) ∧
      lookup_sort R0.sorts e.2.1 = .Ok (.Sort name tparams inv eq) ∧
      (gen = false → mentionsInL tparams (param_types fields) = false) ∧
      (gen = true → innerIn C e.2.1 tparams = true) ∧
      fieldsOf C (if gen then tparams else []) (if gen then sortBags C e.2.1 else []) fields = some e.2.2 := by
  unfold entryOk at h
  split at h
  · rename_i c s fields name tparams inv eq hc hs
    obtain ⟨-, s', fs', hk⟩ := lookup_ctor_some hc
    cases hk
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, hm⟩, hi⟩, h⟩ := h
    split at h
    · rename_i fs hf
      cases fieldsEq_eq h
      exact ⟨fields, name, tparams, inv, eq, hc, hs, fun hg => by simpa [hg] using hm,
        fun hg => by simpa [hg] using hi, hf⟩
    · cases h
  · cases h

/-- The elements of bags of each type are of that type. -/
theorem elemsAt_bagOf_nb (hel : elemsOk C.plain = true) (u : Ty) (hu : erase u = u)
    (hok : noBag C.names u = true) : elemsAt C (bagOf C u) = u ∧
    ∀ i, indexOf C u = some i → i < top C ∧ (i, u) ∈ C.elems := by
  have hel : ∀ p ∈ C.elems, p.1 < top C ∧ elemTy C.elems p.1 = p.2 := by
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
    intro p hp
    have := hel.1.1 p hp
    exact ⟨this.1, tyEq_eq this.2⟩
  cases hi : indexOf C u with
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hm := List.mem_of_find?_eq_some hp
    have hpu := List.find?_some hp
    cases tyEq_eq (Bool.and_eq_true _ _ ▸ hpu).1
    obtain ⟨hlt, he⟩ := hel p hm
    refine ⟨?_, fun i h => ?_⟩
    · simp only [bagOf, hi, Option.getD_some, elemsAt, hlt, ↓reduceIte, he]
    · cases h; exact ⟨hlt, hm⟩
  | none =>
    refine ⟨?_, fun i h => by cases h⟩
    simp only [bagOf, hi, Option.getD_none, elemsAt, show ¬ top C + 2 * tyCode u < top C by omega,
      elemCode_bag, hu, hok, ↓reduceIte]

/-- The elements that are only passed around of each type are of that type. -/
theorem elemsAt_passOf (hel : elemsOk C.plain = true) (u : Ty) (hu : erase u = u)
    (hok : noBag C.names u = true) : elemsAt C (passOf C u) = u := by
  have hel : ∀ p ∈ C.elems, p.1 < top C ∧ elemTy C.elems p.1 = p.2 := by
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
    intro p hp
    have := hel.1.1 p hp
    exact ⟨this.1, tyEq_eq this.2⟩
  cases hi : indexNF C u with
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hm := List.mem_of_find?_eq_some hp
    have hpu := List.find?_some hp
    cases tyEq_eq (Bool.and_eq_true _ _ ▸ hpu).1
    obtain ⟨hlt, he⟩ := hel p hm
    simp only [passOf, hi, Option.getD_some, elemsAt, hlt, ↓reduceIte, he]
  | none =>
    simp only [passOf, hi, Option.getD_none, passCode, elemsAt, show ¬ top C + 2 * tyCode u + 1 < top C by omega,
      elemCode_pass, hu, hok, ↓reduceIte]

/-- The elements that are only passed around aren't first-order elements of the coverage. -/
theorem foElem_passOf (u : Ty) : C.sig.sig.foElem (passOf C u) = false := by
  cases hi : indexNF C u with
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hpu := List.find?_some hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpu
    simp only [passOf, hi, Option.getD_some, hpu.2]
  | none =>
    simp only [passOf, hi, Option.getD_none, passCode, CSig.sig, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (by simp only [top] at *; omega)

/-- **No quantifier ranges over the elements that are only passed around**: neither over those of the
coverage, which `elemsFit` asks, nor over those past it (`passCode`), by definition. -/
theorem quantOf_passCode (u : Ty) : quantOf C (passCode C u) = false := by
  simp only [quantOf, passCode, show ¬ top C + 2 * tyCode u + 1 < top C by omega, ↓reduceIte, isPass_pass,
    Bool.not_true, Bool.false_and]

theorem quantOf_passOf (hel : elemsOk C.plain = true) (hfit : elemsFit C = true) (u : Ty) :
    quantOf C (passOf C u) = false := by
  cases hi : indexNF C u with
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hm := List.mem_of_find?_eq_some hp
    have hpu := List.find?_some hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpu
    have hlt : p.1 < top C := by
      simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
      exact (hel.1.1 p hm).1
    simp only [elemsFit, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hfit
    have h := (hfit p.1 hlt).2
    simp only [passOf, hi, Option.getD_some, quantOf, hlt, ↓reduceIte]
    exact (h.resolve_left (by rw [hpu.2]; decide)).1
  | none => simp only [passOf, hi, Option.getD_none, quantOf_passCode]

/-- Where the coverage has elements that are only passed around, every function with type parameters only
passes around the values of the types that mention them, or compares those of each of its type parameters and has
entries only at first-order elements, where the element is of a type parameter. -/
theorem localPassed_of_nonFo (hfit : elemsFit C = true) {l : Nat} (hl : l < top C)
    (hn : C.sig.sig.foElem l = false) : C.sig.sig.quant l = false ∧ ∀ d ∈ C.defs, d.2.1 ≠ [] →
      localPassed C d.1 = true ∨ (comparesTPs C d.1 = true ∧ entriesFo C d.1 = true ∧ tparamElem C l = true) := by
  simp only [elemsFit, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hfit
  have h := (hfit l hl).2.resolve_left (by rw [hn]; decide)
  refine ⟨h.1, fun d hd hne => ?_⟩
  have := h.2 d hd
  simp only [List.isEmpty_iff] at this
  rcases this with (h | h) | h
  · exact absurd h hne
  · exact .inl h
  · exact .inr ⟨h.1.1, h.1.2, h.2⟩

theorem elemsAt_bagOf (hel : elemsOk C.plain = true) (u : Ty) (hu : erase u = u)
    (hok : okTy C u = true) : elemsAt C (bagOf C u) = u ∧
    ∀ i, indexOf C u = some i → i < top C ∧ (i, u) ∈ C.elems :=
  elemsAt_bagOf_nb hel u hu (by simp only [okTy, Bool.and_eq_true] at hok; exact hok.1.1.1)

/-- The elements of bags of a type of elements of the coverage that keep first-order elements are of that type,
whatever `okTy`. -/
theorem elemsAt_bagOf_in (hel : elemsOk C.plain = true) {u : Ty} (h : C.elems.any (fun p => tyEq p.2 u && C.sig.sig.foElem p.1) = true) :
    elemsAt C (bagOf C u) = u := by
  have hel : ∀ p ∈ C.elems, p.1 < top C ∧ elemTy C.elems p.1 = p.2 := by
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
    intro p hp
    have := hel.1.1 p hp
    exact ⟨this.1, tyEq_eq this.2⟩
  cases hi : indexOf C u with
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hm := List.mem_of_find?_eq_some hp
    have hpu := List.find?_some hp
    cases tyEq_eq (Bool.and_eq_true _ _ ▸ hpu).1
    obtain ⟨hlt, he⟩ := hel p hm
    simp only [bagOf, hi, Option.getD_some, elemsAt, hlt, ↓reduceIte, he]
  | none =>
    simp only [indexOf, Option.map_eq_none_iff, List.find?_eq_none] at hi
    obtain ⟨p, hp, he⟩ := List.any_eq_true.1 h
    exact absurd he (hi p hp)

mutual
/-- A type whose encoding doesn't use the datatype of the encoder is its own encoding. -/
theorem encTy_self_of_noBag (N : Names) : ∀ t : Ty, noBag N (encTy N t) = true → encTy N t = t
  | .BagType _, h => by simp [encTy, noBag] at h
  | .TupleType ts, h => by
    simp only [encTy, noBag] at h ⊢; rw [encTys_self_of_noBag N ts h]
  | .SetType t, h => by simp only [encTy, noBag] at h ⊢; rw [encTy_self_of_noBag N t h]
  | .MapType k v, h => by
    simp only [encTy, noBag, Bool.and_eq_true] at h ⊢
    rw [encTy_self_of_noBag N k h.1, encTy_self_of_noBag N v h.2]
  | .FunctionType ts t, h => by
    simp only [encTy, noBag, Bool.and_eq_true] at h ⊢
    rw [encTys_self_of_noBag N ts h.1, encTy_self_of_noBag N t h.2]
  | .ADTType s ts, h => by
    simp only [encTy, noBag, Bool.and_eq_true] at h ⊢; rw [encTys_self_of_noBag N ts h.2]
  | .RefinementType y t p, h => by
    simp only [encTy, noBag] at h ⊢; rw [encTy_self_of_noBag N t h]
  | .PiType ps t, h => by
    simp only [encTy, noBag, Bool.and_eq_true] at h ⊢
    rw [encParams_self_of_noBag N ps h.1, encTy_self_of_noBag N t h.2]
  | .SigmaType ps t, h => by
    simp only [encTy, noBag, Bool.and_eq_true] at h ⊢
    rw [encParams_self_of_noBag N ps h.1, encTy_self_of_noBag N t h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => rfl
theorem encTys_self_of_noBag (N : Names) : ∀ ts : List Ty, noBags N (encTys N ts) = true → encTys N ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [encTys, noBags, Bool.and_eq_true] at h ⊢
    rw [encTy_self_of_noBag N t h.1, encTys_self_of_noBag N ts h.2]
theorem encParams_self_of_noBag (N : Names) : ∀ ps : List Param, noBagPs N (encParams N ps) = true →
    encParams N ps = ps
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [encParams, noBagPs, Bool.and_eq_true] at h ⊢
    rw [encTy_self_of_noBag N t h.1, encParams_self_of_noBag N ps h.2]
end

/-- The types of elements at which the encoder drops the keys of multiplicity 0 are types of elements of the
coverage, encoded, that the encoding keeps (`noBag`): the encoder then gives the elements of their bags that
type (`Fit.dropTy`). -/
def dropElemsCheck (C : Coverage) : Bool :=
  C.sig.dropTys.all fun T =>
    C.elems.any fun p => tyEq (encTy C.names p.2) T && noBag C.names p.2 && C.sig.sig.foElem p.1

theorem dropTy_of (hel : elemsOk C.plain = true) (hd : dropElemsCheck C = true) {t : Ty}
    (h : C.sig.sig.dropTys (encTy C.names (erase t)) = true) (hn : noBag C.names (erase t) = true) :
    elemsAt C (bagOf C (erase t)) = erase t := by
  change C.sig.dropTys.any (tyEq _) = true at h
  obtain ⟨T, hm, he⟩ := List.any_eq_true.1 h
  have he := tyEq_eq he
  have hT := List.all_eq_true.1 hd T hm
  obtain ⟨p, hp, hc⟩ := List.any_eq_true.1 hT
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨he', hn'⟩, hf⟩ := hc
  have e : p.2 = erase t := Inox.Encoded.encTy_inj hn' hn ((tyEq_eq he').trans he.symm)
  exact elemsAt_bagOf_in hel (List.any_eq_true.2 ⟨p, hp, by rw [e]; simp only [Inox.Input.tyEq, Inox.tyBeq_refl, hf, Bool.and_self]⟩)

/-! ## Compared functions -/

/-- An element of `bagOf` below `top C` is one of the coverage. -/
theorem bagOf_lt {u : Ty} (h : bagOf C u < top C) : (bagOf C u, u) ∈ C.elems := by
  cases hi : indexOf C u with
  | none => simp only [bagOf, hi, Option.getD_none] at h; omega
  | some i =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hi
    have hm := List.mem_of_find?_eq_some hp
    have hpu := List.find?_some hp
    cases tyEq_eq (Bool.and_eq_true _ _ ▸ hpu).1
    simpa only [bagOf, hi, Option.getD_some] using hm

theorem elems_plain (hel : elemsOk C.plain = true) :
    ∀ p ∈ C.elems, p.1 < top C ∧ elemTy C.elems p.1 = p.2 := by
  simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
  intro p hp
  have := hel.1.1 p hp
  exact ⟨this.1, tyEq_eq this.2⟩

theorem elemsFos_append_true {F : Nat → Bool} : ∀ {xs ys : List Kind},
    elemsFos F xs = true → elemsFos F ys = true → elemsFos F (xs ++ ys) = true
  | [], _, _, h => h
  | k :: xs, ys, h1, h2 => by
    simp only [List.cons_append, elemsFos, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, elemsFos_append_true h1.2 h2⟩


/-- The first-order elements of the coverage are those of `sigOf C`. -/
theorem foElem_lt {i : Nat} (h : C.sig.sig.foElem i = true) : i < top C := by
  simp only [CSig.sig, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem foElem_sigOf {i : Nat} (h : C.sig.sig.foElem i = true) : (sigOf C).foElem i = true := by
  simp only [sigOf, foElem_lt h, ↓reduceIte]; exact h

/-- The types of keys of the signature of the coverage are types of keys of `sigOf C`. -/
theorem keyTy_sigOf_map {Te Te' : Nat → Ty → Prop} (hTe : ∀ i T, Te i T → C.sig.sig.foElem i = true → Te' i T)
    {k : Kind} {t : Ty} (h : C.sig.sig.keyTy Te k t) : (sigOf C).keyTy Te' k t := by
  show KTy C.sig.arity _ _ _ k t
  refine KTy.congr (fun i T hT => ?_) h
  have hi : i < top C := foElem_lt hT.2
  exact ⟨⟨hTe i T hT.1 hT.2, by simp only [keyElem, hi, ↓reduceIte]; exact hT.2⟩, by simp only [hi, ↓reduceIte]; rfl⟩

theorem keyTy_sigOf_of {Te : Nat → Ty → Prop} {k : Kind} {t : Ty} (h : C.sig.sig.keyTy Te k t) :
    (sigOf C).keyTy Te k t := keyTy_sigOf_map (fun _ _ h _ => h) h

/-- The types of keys of `sigOf C` are those of `KTy`, at the elements of `keyElem`. -/
theorem keysK_sigOf : KeysK (sigOf C) C.sig.arity (keyElem C) := fun _ _ _ => Iff.rfl

/-- The first-order elements of `sigOf C` past the coverage whose types are of `keyOkK` may be in keys. -/
theorem keyElem_of {j : Nat} (hf : (sigOf C).foElem j = true)
    (hk : ¬ j < top C → keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) (elemsAt C j) = true) :
    keyElem C j = true := by
  unfold keyElem
  by_cases hj : j < top C
  · simpa only [sigOf, hj, ↓reduceIte] using hf
  · simp only [sigOf, hj, ↓reduceIte] at hf
    simp only [hj, ↓reduceIte, hf, hk hj, Bool.and_self]

theorem sigOf_foElem_lt {i : Nat} (h : i < top C) : (sigOf C).foElem i = C.sig.sig.foElem i := by
  simp only [sigOf, h, ↓reduceIte]

/-- The elements past the coverage are first-order, but for those of `fnElem`. -/
theorem foElem_ge {i : Nat} (h : ¬ i < top C) (hn : fnElem C (elemsAt C i) = false) : (sigOf C).foElem i = true := by
  simp only [sigOf, h, ↓reduceIte, hn, Bool.not_false]

/-- The elements past the coverage that `sigOf C` passes around are of `fnElem`. -/
theorem fnElem_ge {i : Nat} (h : ¬ i < top C) (hn : (sigOf C).foElem i = false) : fnElem C (elemsAt C i) = true := by
  simp only [sigOf, h, ↓reduceIte, Bool.not_eq_false'] at hn
  exact hn

theorem foElem_ge_fn {i : Nat} (h : ¬ i < top C) (hn : (sigOf C).foElem i = true) : fnElem C (elemsAt C i) = false := by
  simp only [sigOf, h, ↓reduceIte, Bool.not_eq_true'] at hn
  exact hn

/-- The types of the elements past the coverage have no datatype of the encoder. -/
theorem noBag_elemsAt_ge {i : Nat} (h : ¬ i < top C) : noBag C.names (elemsAt C i) = true := by
  simp only [elemsAt, h, ↓reduceIte]
  split
  · assumption
  · rfl

theorem noGens_append : ∀ ts us : List Ty, noGens C (append_types ts us) = (noGens C ts && noGens C us)
  | [], _ => by simp [append_types, noGens]
  | t :: ts, us => by simp only [append_types, noGens, noGens_append ts us, Bool.and_assoc]

mutual
theorem noGen_erase : ∀ t : Ty, noGen C (erase t) = noGen C t
  | .TupleType ts => by simp only [erase, noGen]; exact noGens_erase ts
  | .SetType t => by simp only [erase, noGen]; exact noGen_erase t
  | .BagType t => by simp only [erase, noGen]; exact noGen_erase t
  | .RefinementType _ t _ => by simp only [erase, noGen]; exact noGen_erase t
  | .MapType k v => by simp only [erase, noGen, noGen_erase k, noGen_erase v]
  | .FunctionType ts t => by simp only [erase, noGen, noGens_erase ts, noGen_erase t]
  | .ADTType s ts => by simp only [erase, noGen, noGens_erase ts]
  | .PiType ps t => by simp only [erase, noGen, noGensP_erase ps, noGen_erase t]
  | .SigmaType ps t => by
    simp only [erase, noGen, noGens_append, noGensP_erase ps, noGens, noGen_erase t, Bool.and_true]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => rfl
theorem noGens_erase : ∀ ts : List Ty, noGens C (erase_all ts) = noGens C ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, noGens, noGen_erase t, noGens_erase ts]
theorem noGensP_erase : ∀ ps : List Param, noGens C (erase_params ps) = noGensP C ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [erase_params, noGens, noGensP, noGen_erase t, noGensP_erase ps]
end

section
variable {σ : List Param} (hσ : ∀ x u, ctx_type σ x = some u → noGen C u = true)
include hσ

set_option linter.unusedSectionVars false in
mutual
theorem noGen_subst : ∀ t : Ty, noGen C t = true → noGen C (subst_type σ t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases h : ctx_type σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType ts, h => by simp only [noGen, subst_type] at h ⊢; exact noGens_subst ts h
  | .SetType t, h => by simp only [noGen, subst_type] at h ⊢; exact noGen_subst t h
  | .BagType t, h => by simp only [noGen, subst_type] at h ⊢; exact noGen_subst t h
  | .RefinementType _ t _, h => by simp only [noGen, subst_type] at h ⊢; exact noGen_subst t h
  | .MapType k v, h => by
    simp only [noGen, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨noGen_subst k h.1, noGen_subst v h.2⟩
  | .FunctionType ts t, h => by
    simp only [noGen, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨noGens_subst ts h.1, noGen_subst t h.2⟩
  | .ADTType s ts, h => by
    simp only [noGen, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noGens_subst ts h.2⟩
  | .PiType ps t, h => by
    simp only [noGen, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨noGensP_subst ps h.1, noGen_subst t h.2⟩
  | .SigmaType ps t, h => by
    simp only [noGen, subst_type, Bool.and_eq_true, noGens_append, noGens, Bool.and_true] at h ⊢
    exact ⟨noGensP_subst ps h.1, noGen_subst t h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem noGens_subst : ∀ ts : List Ty, noGens C ts = true → noGens C (subst_types σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noGens, subst_types, Bool.and_eq_true] at h ⊢; exact ⟨noGen_subst t h.1, noGens_subst ts h.2⟩
theorem noGensP_subst : ∀ ps : List Param, noGensP C ps = true → noGens C (subst_params σ ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noGensP, noGens, subst_params, Bool.and_eq_true] at h ⊢
    exact ⟨noGen_subst t h.1, noGensP_subst ps h.2⟩
end
end

/-- The first-order elements past the coverage are of types of `okTy`, whose sorts with bags of their
type parameters are of `innerFo`. -/
theorem okTy_elemsAt {i : Nat} (h : ¬ i < top C) (hf : (sigOf C).foElem i = true) :
    okTy C (elemsAt C i) = true := by
  have hf' : fnElem C (elemsAt C i) = false := by
    simpa only [sigOf, h, ↓reduceIte, Bool.not_eq_true'] using hf
  simpa only [fnElem, noBag_elemsAt_ge h, Bool.true_and, Bool.not_eq_false'] using hf'

/-- The element past the coverage of a type of `okTy` is first-order. -/
theorem foElem_code {u : Ty} (hk : fkTy C (erase u) = true) (hb : bagsFo C (erase u) = true)
    (hin : innerFo C = true ∨ noGen C (erase u) = true) : (sigOf C).foElem (top C + 2 * tyCode u) = true := by
  have hlt : ¬ top C + 2 * tyCode u < top C := by omega
  refine foElem_ge hlt ?_
  simp only [elemsAt, hlt, ↓reduceIte, elemCode_bag]
  split
  · rename_i hn
    have hg : (innerFo C || noGen C (erase u)) = true := by simpa only [Bool.or_eq_true] using hin
    simp only [fnElem, okTy, hn, ← fkTy_eq, hk, hb, hg, Bool.and_self, Bool.not_true, Bool.and_false]
  · simp [fnElem, okTy, noGen, foKind, bagsFo, Encoded.kindOf]

/-- The elements of the bags of every type of `fkTy` whose bags are so are first-order in `sigOf C`. -/
theorem foElem_bagOf {u : Ty} (hk : fkTy C (erase u) = true) (hb : bagsFo C (erase u) = true)
    (hin : innerFo C = true ∨ noGen C (erase u) = true) : (sigOf C).foElem (bagOf C u) = true := by
  cases hi : indexOf C u with
  | some i => rw [bagOf_index hi]; exact foElem_sigOf (indexOf_fo hi)
  | none => simp only [bagOf, hi, Option.getD_none]; exact foElem_code hk hb hin

theorem foElem_okTy {u : Ty} (h : okTy C (erase u) = true) : (sigOf C).foElem (bagOf C u) = true := by
  simp only [okTy, Bool.and_eq_true, Bool.or_eq_true] at h
  exact foElem_bagOf (by rw [fkTy_eq]; exact h.1.1.2) h.1.2 h.2

theorem elemsFos_inner (hin : innerFo C = true) {s : Id} {ts : List Ty} (h : bagsFks C ts = true) :
    elemsFos (sigOf C).foElem ((K_of C).inner s ts) = true := by
  simp only [K_of, K0]
  have hm := innerElems_fo hin (s := s) h
  generalize innerElems C s ts = l at hm
  induction l with
  | nil => rfl
  | cons u l ih =>
    have hu := hm u List.mem_cons_self
    simp only [List.map_cons, elemsFos, elemsFo,
      foElem_bagOf (by rw [fkTy_erase]; exact hu.1) (bagsFo_erase _ hu.2) (.inl hin),
      ih fun v hv => hm v (List.mem_cons_of_mem _ hv), Bool.and_self]

theorem or_and_left' {a b c : Bool} (h : a = true ∨ (b && c) = true) : (a = true ∨ b = true) ∧ (a = true ∨ c = true) := by
  simp only [Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · exact ⟨.inl h, .inl h⟩
  · exact ⟨.inr h1, .inr h2⟩

mutual
/-- The kinds of types at `K_of C` whose bags have elements of `fkTy` (`bagsFo`) have only first-order
elements in `sigOf C`, where their sorts with bags of their type parameters are of `innerFo`. -/
theorem elemsFo_kindOf : ∀ u : Ty, bagsFo C u = true → (innerFo C = true ∨ noGen C u = true) →
    elemsFo (sigOf C).foElem (Encoded.kindOf (K_of C) u) = true
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ | .PropType, _, _ => rfl
  | .TupleType ts, h, hg => elemsFo_kindsOf ts h hg
  | .SetType t, h, hg => elemsFo_kindOf t h hg
  | .BagType t, h, hg => by
    simp only [bagsFo, Bool.and_eq_true] at h
    exact foElem_bagOf (by rw [erase_erase]; exact h.1) (by rw [erase_erase]; exact bagsFo_erase _ h.2)
      (by rw [erase_erase, noGen_erase]; exact hg)
  | .MapType k v, h, hg => by
    simp only [bagsFo, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindOf, elemsFo, elemsFo_kindOf k h.1 hg.1, elemsFo_kindOf v h.2 hg.2, Bool.and_self]
  | .FunctionType ts t, h, hg => by
    simp only [bagsFo, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindOf, elemsFo, elemsFo_kindsOf ts h.1 hg.1, elemsFo_kindOf t h.2 hg.2, Bool.and_self]
  | .ADTType s ts, h, hg => by
    simp only [Encoded.kindOf]
    split
    · rename_i hg'
      have hg' : genOf C s = true := hg'
      simp only [bagsFo, hg', Bool.not_true, Bool.false_or] at h
      have hin : innerFo C = true := hg.resolve_right fun e => by simp [noGen, hg'] at e
      simp only [elemsFo]
      exact elemsFos_append_true (elemsFo_kindsFk ts h (.inl hin)) (elemsFos_inner hin (bagsFks_erase ts h))
    · rfl
  | .RefinementType _ t _, h, hg => elemsFo_kindOf t h hg
  | .PiType ps t, h, hg => by
    simp only [bagsFo, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindOf, elemsFo, elemsFo_kindsOfP ps h.1 hg.1, elemsFo_kindOf t h.2 hg.2, Bool.and_self]
  | .SigmaType ps t, h, hg => by
    simp only [bagsFo, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindOf, elemsFo]
    exact elemsFos_append_true (elemsFo_kindsOfP ps h.1 hg.1)
      (by simp only [elemsFos, elemsFo_kindOf t h.2 hg.2, Bool.and_self])
theorem elemsFo_kindsOf : ∀ ts : List Ty, bagsFos C ts = true → (innerFo C = true ∨ noGens C ts = true) →
    elemsFos (sigOf C).foElem (Encoded.kindsOf (K_of C) ts) = true
  | [], _, _ => rfl
  | t :: ts, h, hg => by
    simp only [bagsFos, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindsOf, elemsFos, elemsFo_kindOf t h.1 hg.1, elemsFo_kindsOf ts h.2 hg.2, Bool.and_self]
theorem elemsFo_kindsFk : ∀ ts : List Ty, bagsFks C ts = true → (innerFo C = true ∨ noGens C ts = true) →
    elemsFos (sigOf C).foElem (Encoded.kindsOf (K_of C) ts) = true
  | [], _, _ => rfl
  | t :: ts, h, hg => by
    simp only [bagsFks, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindsOf, elemsFos, elemsFo_kindOf t h.1.2 hg.1, elemsFo_kindsFk ts h.2 hg.2, Bool.and_self]
theorem elemsFo_kindsOfP : ∀ ps : List Param, bagsFoP C ps = true → (innerFo C = true ∨ noGensP C ps = true) →
    elemsFos (sigOf C).foElem (Encoded.kindsOfP (K_of C) ps) = true
  | [], _, _ => rfl
  | .Param _ t :: ps, h, hg => by
    simp only [bagsFoP, Bool.and_eq_true] at h
    have hg := or_and_left' hg
    simp only [Encoded.kindsOfP, elemsFos, elemsFo_kindOf t h.1 hg.1, elemsFo_kindsOfP ps h.2 hg.2, Bool.and_self]
end

/-- The kinds of the types of functions are kinds of functions. -/
theorem kindOf_fnTy {K : EncCfg} : ∀ {u : Ty}, fnTy u = true → ∃ ks k, Encoded.kindOf K u = .fn ks k
  | .FunctionType _ _, _ => ⟨_, _, rfl⟩
  | .PiType _ _, _ => ⟨_, _, rfl⟩
  | .RefinementType _ t _, h => kindOf_fnTy (u := t) h

/-- The types of `okTy` aren't types of functions. -/
theorem fnTy_okTy {u : Ty} (h : okTy C u = true) : fnTy u = false := by
  cases e : fnTy u
  · rfl
  · obtain ⟨ks, k, hk⟩ := kindOf_fnTy (K := K0 C) e
    simp only [okTy, hk, foKind, Bool.and_false, Bool.false_and, Bool.false_eq_true] at h

/-- `Fo` in the signature of the coverage is `Fo` in `sigOf C`. -/
theorem fo_sigOf {k : Kind} (h : Fo C.sig.sig k) : Fo (sigOf C) k := by
  obtain ⟨A, ⟨h1, h2⟩, hk, he⟩ := h
  exact ⟨A, ⟨fun c s fs hc hA => ⟨(h1 c s fs hc hA).1, elemsFos_mono (fun _ => foElem_sigOf) _ (h1 c s fs hc hA).2⟩,
    fun c s fs hc hA => ⟨(h2 c s fs hc hA).1, elemsFos_mono (fun _ => foElem_sigOf) _ (h2 c s fs hc hA).2⟩⟩,
    hk, elemsFo_mono (fun _ => foElem_sigOf) _ he⟩

/-- `ArgTy` at the elements of the coverage is `ArgTy` at those of `sigOf C`. -/
theorem argTy_sigOf (hel : elemsOk C.plain = true) {N : Names} {t : Ty} {k : Kind}
    (h : ArgTy C.sig.sig N (TeOf C.elems) t k) : ArgTy (sigOf C) N (teOf C) t k := by
  have hTe : ∀ i T, TeOf C.elems i T → teOf C i T := fun i T h => by
    obtain ⟨hlt, he⟩ := elems_plain hel _ h
    exact teOf_eq hel (by simp only [elemsAt, hlt, ↓reduceIte, he])
  have hB : ∀ i T k, TeOf C.elems i T → BagKind C.sig.sig i k → BagKind (sigOf C) i k :=
    fun i T k h hk => ⟨hk.1.imp id fun hk => by
      simp only [sigOf, (elems_plain hel _ h).1, ↓reduceIte, hk],
      by simp only [sigOf, (elems_plain hel _ h).1, ↓reduceIte]; exact hk.2⟩
  induction h with
  | elem h hq hk =>
    exact .elem (hTe _ _ h) (by simp only [sigOf, quantOf, (elems_plain hel _ h).1, ↓reduceIte, hq]) (hB _ _ _ h hk)
  | refine _ ih => exact .refine ih
  | pure h hc he => exact .pure h hc he
  | inst h hc he hPc hw => exact .inst h hc he hPc hw
  | bag _ hk h ih => exact .bag ih (hB _ _ _ h hk) (hTe _ _ h)
  | set _ hk hn ih => exact .set ih (fo_sigOf hk) hn
  | map _ _ hk hn hm hkk ih iv => exact .map ih iv (fo_sigOf hk) hn hm (keyTy_sigOf_map (fun _ _ h _ => hTe _ _ h) hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir

theorem tysOfKind_append : ∀ {ks ks' : List Kind} {us : List Ty}, tysOfKind C (ks ++ ks') = some us →
    ∃ us1 us2, tysOfKind C ks = some us1 ∧ tysOfKind C ks' = some us2 ∧ us = append_types us1 us2
  | [], _, us, h => ⟨[], us, rfl, h, rfl⟩
  | k :: ks, ks', us, h => by
    simp only [List.cons_append, tysOfKind] at h
    split at h
    · next t ts ht hts =>
      obtain ⟨us1, us2, h1, h2, rfl⟩ := tysOfKind_append hts
      cases h
      exact ⟨t :: us1, us2, by simp only [tysOfKind, ht, h1], h2, rfl⟩
    · cases h

theorem tysOfKind_length : ∀ {ks : List Kind} {us : List Ty}, tysOfKind C ks = some us → us.length = ks.length
  | [], us, h => by cases h; rfl
  | k :: ks, us, h => by
    simp only [tysOfKind] at h
    split at h
    · next hts => cases h; simp [tysOfKind_length hts]
    · cases h

theorem append_types_eq : ∀ us vs : List Ty, append_types us vs = us ++ vs
  | [], _ => rfl
  | u :: us, vs => by simp [append_types, append_types_eq us vs]

mutual
/-- A type of a kind that only one type has (`tyOfKind`) is this one, once erased. -/
theorem erase_of_kind (hel : elemsOk C.plain = true) : ∀ (t u : Ty), paramTyOk C.sig t = true →
    tyOfKind C (kindOf (K_of C) t) = some u → erase t = u
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .RoundingModeType, _, _, h
  | .BVType _ _, _, _, h | .FPType _ _, _, _, h => by
    simp only [Encoded.kindOf, tyOfKind, Option.some.injEq] at h; simp only [erase, h]
  | .PropType, _, _, h => by
    simp [Encoded.kindOf, tyOfKind] at h
  | .TypeParameter a, u, _, h => by
    simpa only [Encoded.kindOf, K_of, K0, erase, tyOfKind, Option.some.injEq] using h
  | .RefinementType _ t _, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, erase] at hp h ⊢; exact erase_of_kind hel t u hp h
  | .BagType t, u, _, h => by
    simp only [Encoded.kindOf, K_of, K0, tyOfKind] at h
    split at h
    · next hi => cases h; simp only [erase, (elems_plain hel _ (bagOf_lt hi)).2]
    · cases h
  | .SetType t, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, tyOfKind, Option.map_eq_some_iff] at hp h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [erase, erase_of_kind hel t v hp hv]
  | .MapType a b, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, tyOfKind, Bool.and_eq_true] at hp h
    split at h
    · next v w hv hw =>
      cases h; simp only [erase, erase_of_kind hel a v hp.1 hv, erase_of_kind hel b w hp.2 hw]
    · cases h
  | .TupleType ts, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, tyOfKind, Option.map_eq_some_iff] at hp h
    obtain ⟨vs, hv, rfl⟩ := h
    simp only [erase, erase_of_kinds hel ts vs hp hv]
  | .FunctionType ts t, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, tyOfKind, Bool.and_eq_true] at hp h
    split at h
    · next vs w hv hw =>
      cases h; simp only [erase, erase_of_kinds hel ts vs hp.1 hv, erase_of_kind hel t w hp.2 hw]
    · cases h
  | .PiType ps t, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, tyOfKind, Bool.and_eq_true] at hp h
    split at h
    · next vs w hv hw =>
      cases h; simp only [erase, erase_of_kindsP hel ps vs hp.1 hv, erase_of_kind hel t w hp.2 hw]
    · cases h
  | .SigmaType ps t, u, hp, h => by
    simp only [Encoded.kindOf, paramTyOk, tyOfKind, Bool.and_eq_true, Option.map_eq_some_iff] at hp h
    obtain ⟨vs, hv, rfl⟩ := h
    obtain ⟨us1, us2, h1, h2, rfl⟩ := tysOfKind_append hv
    simp only [tysOfKind] at h2
    split at h2
    · next w _ hw e =>
      cases e; cases h2
      simp only [erase, erase_of_kindsP hel ps us1 hp.1 h1, erase_of_kind hel t w hp.2 hw]
    · cases h2
  | .ADTType s ts, u, hp, h => by
    rw [kindOf_adt] at h
    split at h
    · simp only [paramTyOk, tyOfKind, Bool.and_eq_true, Option.map_eq_some_iff] at hp h
      obtain ⟨vs, hv, rfl⟩ := h
      obtain ⟨us1, us2, h1, h2, rfl⟩ := tysOfKind_append hv
      have hl : us2.length = innerCount C s := by
        rw [tysOfKind_length h2, bagKinds, List.length_map, innerElems_length]
      rw [append_types_eq, List.length_append, hl, Nat.add_sub_cancel, List.take_left']
      · simp only [erase, erase_of_kinds hel ts us1 hp.2 h1]
      · rfl
    · simp only [tyOfKind] at h
      split at h
      · next hs =>
        cases h
        simp only [paramTyOk, hs, Bool.and_eq_true, beq_iff_eq, List.length_eq_zero_iff] at hp
        rw [hp.1]; simp only [erase, erase_all]
      · cases h
theorem erase_of_kinds (hel : elemsOk C.plain = true) : ∀ (ts us : List Ty), paramTysOk C.sig ts = true →
    tysOfKind C (kindsOf (K_of C) ts) = some us → erase_all ts = us
  | [], us, _, h => by simp only [kindsOf, tysOfKind, Option.some.injEq] at h; simp only [erase_all, h]
  | t :: ts, us, hp, h => by
    simp only [paramTysOk, kindsOf, tysOfKind, Bool.and_eq_true] at hp h
    split at h
    · next v vs hv hvs =>
      cases h; simp only [erase_all, erase_of_kind hel t v hp.1 hv, erase_of_kinds hel ts vs hp.2 hvs]
    · cases h
theorem erase_of_kindsP (hel : elemsOk C.plain = true) : ∀ (ps : List Param) (us : List Ty),
    paramPsOk C.sig ps = true → tysOfKind C (kindsOfP (K_of C) ps) = some us → erase_params ps = us
  | [], us, _, h => by simp only [kindsOfP, tysOfKind, Option.some.injEq] at h; simp only [erase_params, h]
  | .Param _ t :: ps, us, hp, h => by
    simp only [paramPsOk, kindsOfP, tysOfKind, Bool.and_eq_true] at hp h
    split at h
    · next v vs hv hvs =>
      cases h; simp only [erase_params, erase_of_kind hel t v hp.1 hv, erase_of_kindsP hel ps vs hp.2 hvs]
    · cases h
end

/-- A type of a kind of `oneArgOk` is of `ArgTy`, once erased. -/
theorem argTy_of_one (hel : elemsOk C.plain = true) {t : Ty} (hp : paramTyOk C.sig t = true)
    (h : oneArgOk C (kindOf (K_of C) t) = true) :
    ArgTy (sigOf C) C.names (teOf C) (erase t) (kindOf (K_of C) t) ∧ noBag C.names (erase t) = true := by
  unfold oneArgOk at h
  split at h
  · next u hu =>
    simp only [Bool.and_eq_true] at h
    rw [erase_of_kind hel t u hp hu]
    exact ⟨argTy_sigOf hel (argTyCheck_sound _ (Nat.lt_succ_self _) h.2), h.1⟩
  · cases h

/-- The written types of keys that the encoder takes are types of keys of `sigOf C` at their kinds: a type
parameter `a` is of the element of code `tyCode a` past the coverage, whose type is `a` and whose kind
is `.other a`, at any types of elements that give those elements their types. -/
theorem keyTy_sigOf_te {Te : Nat → Ty → Prop}
    (hte : ∀ a, Te (top C + 2 * tyCode (.TypeParameter a)) (.TypeParameter a)) {kt : Ty} (h : (K_of C).keyOk kt = true) :
    (sigOf C).keyTy Te (Encoded.kindOf (K_of C) (erase (subst_type [] kt))) kt := by
  rw [kindOf_K]
  show KTy _ _ _ _ _ _
  refine kty_kindOf (K0 C) [] (fun a _ => ?_) (K0_inner C) h
  rw [subst_nil]
  simp only [erase, Encoded.kindOf, K0]
  have hi : ¬ top C + 2 * tyCode (.TypeParameter a) < top C := by omega
  have he : elemsAt C (top C + 2 * tyCode (.TypeParameter a)) = .TypeParameter a := by
    simp only [elemsAt, hi, ↓reduceIte, elemCode_bag]; simp [erase, noBag]
  have hf : fnElem C (.TypeParameter a) = false := by
    simp [fnElem, okTy, noGen, noBag, foKind, bagsFo, Encoded.kindOf, K0]
  have hk : (if top C + 2 * tyCode (.TypeParameter a) < top C then
      C.sig.sig.elemKind (top C + 2 * tyCode (.TypeParameter a))
    else if fnElem C (elemsAt C (top C + 2 * tyCode (.TypeParameter a))) then .other ""
    else Encoded.kindOf (K_of C) (elemsAt C (top C + 2 * tyCode (.TypeParameter a)))) = .other a := by
    simp only [hi, ↓reduceIte, he, hf]; rfl
  rw [← hk]
  exact .elem ⟨hte a, by simp only [keyElem, hi, ↓reduceIte, he, hf]; simp [keyOkK]⟩

theorem keyTy_sigOf {kt : Ty} (h : (K_of C).keyOk kt = true) :
    (sigOf C).keyTy (teOf C) (Encoded.kindOf (K_of C) (erase (subst_type [] kt))) kt :=
  keyTy_sigOf_te (fun a => by
    have hi : ¬ top C + 2 * tyCode (.TypeParameter a) < top C := by omega
    have he : elemsAt C (top C + 2 * tyCode (.TypeParameter a)) = .TypeParameter a := by
      simp only [elemsAt, hi, ↓reduceIte, elemCode_bag]; simp [erase, noBag]
    exact ⟨by rw [he]; rfl, fun _ => he.symm⟩) h

/-- The types of keys of `sigOf C` at the types of the elements, for erased types of `keyOkK`. -/
theorem keyTy_sigOf_at {t : Ty} (h : keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true) :
    (sigOf C).keyTy (fun i T => T = elemsAt C i) (Encoded.kindOf (K_of C) t) (erase t) := by
  have := keyTy_sigOf_te (C := C) (Te := fun i T => T = elemsAt C i) (fun a => by
    have hi : ¬ top C + 2 * tyCode (.TypeParameter a) < top C := by omega
    show _ = _
    simp only [elemsAt, hi, ↓reduceIte, elemCode_bag]; simp [erase, noBag]) (kt := erase t) (keyOkK_erase h)
  simp only [subst_nil, erase_erase] at this
  rwa [← Encoded.kindOf_erase (K_of C) t]

mutual
/-- A type of a kind of `argKindOk` is of `ArgTy`, once erased, and doesn't mention the datatype of the
encoder. -/
theorem argTy_of_kind (hel : elemsOk C.plain = true) : ∀ t : Ty, paramTyOk C.sig t = true →
    keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true → argKindOk C (kindOf (K_of C) t) = true →
    ArgTy (sigOf C) C.names (teOf C) (erase t) (kindOf (K_of C) t) ∧ noBag C.names (erase t) = true
  | .IntegerType, _, _, _ => ⟨.pure (.int []) rfl rfl, rfl⟩
  | .BooleanType, _, _, _ => ⟨.pure (.bool []) rfl rfl, rfl⟩
  | .UnitType, _, _, _ => ⟨.pure (.prim _ .unit) rfl rfl, rfl⟩
  | .CharType, _, _, _ => ⟨.pure (.prim _ .char) rfl rfl, rfl⟩
  | .RealType, _, _, _ => ⟨.pure (.prim _ .real) rfl rfl, rfl⟩
  | .StringType, _, _, _ => ⟨.pure (.prim _ .string) rfl rfl, rfl⟩
  | .BVType _ _, _, _, h => ⟨.pure (.prim _ (.bv (by simpa [Encoded.kindOf, argKindOk] using h))) rfl rfl, rfl⟩
  | .FPType _ _, _, _, h => ⟨.pure (.prim _ (.fp (by simpa [Encoded.kindOf, argKindOk] using h))) rfl rfl, rfl⟩
  | .RoundingModeType, _, _, _ => ⟨.pure (.prim _ .rm) rfl rfl, rfl⟩
  | .TypeParameter a, _, _, h => by
    refine ⟨?_, rfl⟩
    have hok : okTy C (.TypeParameter a) = true := by simp [okTy, noGen, noBag, foKind, bagsFo, Encoded.kindOf, K0]
    have ⟨he, hidx⟩ := elemsAt_bagOf hel (.TypeParameter a) rfl hok
    simp only [Encoded.kindOf, K_of, K0] at h ⊢
    cases hi : indexOf C (.TypeParameter a) with
    | some i =>
      simp only [hi, argKindOk, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [bagOf_index hi] at he
      exact .elem (teOf_eq hel he) (by simp only [sigOf, quantOf, h.1.1, ↓reduceIte, h.1.2])
        ⟨.inr (by simp only [sigOf, h.1.1, ↓reduceIte, kindEq_eq h.2]),
          foElem_sigOf (quant_fo hel i h.1.2).1⟩
    | none =>
      have hge : ¬ bagOf C (.TypeParameter a) < top C := by
        simp only [bagOf, hi, Option.getD_none]; omega
      refine .elem (teOf_eq hel he) (by
        simp only [sigOf, quantOf, hge, ↓reduceIte, he, isTParam, hi, Option.isNone_none]
        simp only [bagOf, hi, Option.getD_none, elemCode_bag, isPass_bag, erase, tyEq,
          tyBeq_refl, Bool.not_false, Bool.true_and]) ⟨.inr ?_, foElem_okTy (u := .TypeParameter a) hok⟩
      simp only [sigOf, hge, ↓reduceIte, he, Encoded.kindOf, K_of, K0, fnElem, hok, Bool.not_true, Bool.and_false,
        Bool.false_eq_true]
  | .RefinementType _ t _, hp, hk, h => by
    simp only [Encoded.kindOf, paramTyOk, erase, keyOkK] at hp hk h ⊢
    exact argTy_of_kind hel t hp hk h
  | .BagType t, _, _, h => by
    simp only [Encoded.kindOf, K_of, K0, argKindOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have he := (elems_plain hel _ (bagOf_lt h.1.1)).2
    simp only at he
    rw [he] at h
    exact ⟨argTy_sigOf hel (argTyCheck_sound _ (Nat.lt_succ_self _) h.2), by simpa only [erase, noBag] using h.1.2⟩
  | .SetType t, hp, hk, h => by
    simp only [Encoded.kindOf, paramTyOk, argKindOk, keyOkK, Bool.and_eq_true] at hp hk h
    obtain ⟨ha, hn⟩ := argTy_of_kind hel t hp hk h.1
    simp only [Encoded.kindOf, erase, noBag]
    exact ⟨.set ha (fo_sigOf (foCheck_sound h.2)) hn, hn⟩
  | .MapType a b, hp, hk, h => by
    simp only [Encoded.kindOf, paramTyOk, argKindOk, keyOkK, Bool.and_eq_true] at hp hk h
    obtain ⟨ha, hn⟩ := argTy_of_kind hel a hp.1 hk.1 h.1.1
    obtain ⟨hb, hm⟩ := argTy_of_kind hel b hp.2 hk.2 h.1.2
    have hkk : (sigOf C).keyTy (teOf C) (kindOf (K_of C) a) (erase a) := by
      have := keyTy_sigOf (C := C) (kt := erase a) (keyOkK_erase hk.1)
      simp only [subst_nil, erase_erase] at this
      rwa [← Encoded.kindOf_erase (K_of C) a]
    simp only [Encoded.kindOf, erase, noBag, hn, hm, Bool.and_self, and_true]
    exact .map ha hb (fo_sigOf (foCheck_sound h.2)) hn hm hkk
  | .TupleType ts, hp, hk, h => by
    simp only [Encoded.kindOf, paramTyOk, argKindOk] at hp h
    simp only [Encoded.kindOf, erase, noBag]
    exact argTys_of_kind hel ts hp (by simpa only [keyOkK] using hk) h
  | .ADTType s ts, hp, _, h => by
    have h1 := argTy_of_one hel hp
    simp only [Encoded.kindOf] at h h1 ⊢
    split at h
    · next hg => simp only [hg, ↓reduceIte, argKindOk] at h h1 ⊢; exact h1 h
    · next hg =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [argKindOk, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hn, h⟩ | h
      rotate_left
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]; exact h1 h
      split at h
      · next ctors hs =>
        simp only [paramTyOk, sortArity, hs, Bool.and_eq_true, beq_iff_eq, List.length_nil,
          List.length_eq_zero_iff] at hp
        obtain ⟨rfl, -⟩ := hp
        simp only [hg, Bool.false_eq_true, ↓reduceIte, erase, erase_all]
        have hP : Inox.Typing.PureTy C.sig.sig.sorts C.sig.sig.ok (Inox.CallPred.Pred C.sig.sig.calls) []
            (.ADTType s []) := .adt (tps := []) (ctors := ctors) hs rfl (by simp) (by simp)
        exact ⟨.pure hP rfl (encTy_pure _ hP), hn⟩
      · cases h
  | .FunctionType _ _, _, _, h | .PropType, _, _, h | .PiType _ _, _, _, h => by
    simp [Encoded.kindOf, argKindOk] at h
  | .SigmaType ps t, hp, hk, h => by
    simp only [Encoded.kindOf, paramTyOk, argKindOk, keyOkK, Bool.and_eq_true] at hp hk h
    simp only [Encoded.kindOf, erase, noBag]
    exact argSigma_of_kind hel ps t hp.1 hp.2 hk.1 hk.2 h
termination_by t => sizeOf t
theorem argTys_of_kind (hel : elemsOk C.plain = true) : ∀ ts : List Ty, paramTysOk C.sig ts = true →
    keyOkKs (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ts = true → argKindsOk C (kindsOf (K_of C) ts) = true →
    ArgTy (sigOf C) C.names (teOf C) (.TupleType (erase_all ts)) (.tuple (kindsOf (K_of C) ts)) ∧
      noBags C.names (erase_all ts) = true
  | [], _, _, _ => ⟨.tupleNil, rfl⟩
  | t :: ts, hp, hk, h => by
    simp only [paramTysOk, kindsOf, argKindsOk, keyOkKs, Bool.and_eq_true] at hp hk h
    obtain ⟨h1, h2⟩ := argTy_of_kind hel t hp.1 hk.1 h.1
    obtain ⟨h3, h4⟩ := argTys_of_kind hel ts hp.2 hk.2 h.2
    simp only [erase_all, kindsOf, noBags, h2, h4, Bool.and_self, and_true]
    exact .tupleCons h1 h3
termination_by ts => sizeOf ts
theorem argSigma_of_kind (hel : elemsOk C.plain = true) : ∀ (ps : List Param) (t : Ty),
    paramPsOk C.sig ps = true → paramTyOk C.sig t = true →
    keyOkKP (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ps = true →
    keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t = true → argKindsOk C (kindsOfP (K_of C) ps ++ [kindOf (K_of C) t]) = true →
    ArgTy (sigOf C) C.names (teOf C) (.TupleType (append_types (erase_params ps) [erase t]))
        (.tuple (kindsOfP (K_of C) ps ++ [kindOf (K_of C) t])) ∧
      noBags C.names (append_types (erase_params ps) [erase t]) = true
  | [], t, _, hp, _, hk, h => by
    simp only [kindsOfP, List.nil_append, argKindsOk, Bool.and_true] at h
    obtain ⟨h1, h2⟩ := argTy_of_kind hel t hp hk h
    simp only [erase_params, append_types, kindsOfP, List.nil_append, noBags, h2, Bool.and_self, and_true]
    exact .tupleCons h1 .tupleNil
  | .Param _ u :: ps, t, hps, hp, hkp, hk, h => by
    simp only [paramPsOk, kindsOfP, List.cons_append, argKindsOk, keyOkKP, Bool.and_eq_true] at hps hkp h
    obtain ⟨h1, h2⟩ := argTy_of_kind hel u hps.1 hkp.1 h.1
    obtain ⟨h3, h4⟩ := argSigma_of_kind hel ps t hps.2 hp hkp.2 hk h.2
    simp only [erase_params, append_types, kindsOfP, List.cons_append, noBags, h2, h4, Bool.and_self,
      and_true]
    exact .tupleCons h1 h3
termination_by ps t => sizeOf ps + sizeOf t
end

/-- What `Fit` asks of the types of the parameters of compared functions, from the check of their
kinds. -/
theorem argTyAt_of_kinds (hel : elemsOk C.plain = true)
    (hcmp : ∀ ks ∈ C.sig.cmpArgs, argKindsOk C ks = true) {ts : List Ty}
    (hp : paramTysOk C.sig ts = true)
    (hk : keyOkKs (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) ts = true)
    (h : (sigOf C).cmpArgs (kindsOf (K_of C) ts) = true) :
    ArgTyAt (sigOf C) C.names (teOf C) (.TupleType ts) (.tuple (kindsOf (K_of C) ts)) := by
  have hks : argKindsOk C (kindsOf (K_of C) ts) = true := by
    have h : C.sig.cmpArgs.any (kindsEq (kindsOf (K_of C) ts)) = true := h
    obtain ⟨ks, hm, he⟩ := List.any_eq_true.1 h
    rw [kindsEq_eq he]
    exact hcmp ks hm
  intro O hO T0 he _ hK tys tys' hT
  have := argTy_resolved hO he hK hT (argTys_of_kind hel ts hp hk hks).1
  rwa [← refines_erase hO tys (refines_erase_all ts)] at this

theorem paramTysOk_all {S : CSig} : ∀ {ts : List Ty}, ts.all (paramTyOk S) = true → paramTysOk S ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [paramTysOk, h.1, paramTysOk_all h.2, Bool.and_self]

/-- The calls of `Fit` at the instances `gt` in `sigOf C`, with no type parameters in scope. -/
def CallFit (C : Coverage) (gt : List Inst) : Prop :=
  ∀ g tps nm itps ts u, callOkOf C g tps = true → find_instance gt g (erase_all (subst_types [] tps)) =
      some (.Instance nm itps ts u) →
    (∃ is, (sigOf C).funs g is = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧ ElemTys (teOf C) is tps ∧
      (sigOf C).total g is = true) ∨
    ((sigOf C).funsAt g tps = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧ (sigOf C).totalAt g tps = true) ∨
    (∃ is, (sigOf C).funs g is = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧ (sigOf C).erased g = true ∧
      ElemTys (teOf C) is (erase_all tps) ∧ NoFn (sigOf C) (kindOf (K_of C) u) ∧ (sigOf C).total g is = true)

/-- The calls of uninterpreted functions of `Fit` at the instances `gt` in `sigOf C`, with no type
parameters in scope. -/
def UCallFit (C : Coverage) (gt : List Inst) : Prop :=
  ∀ f tps nm itps ts u, ucallOkOf C f tps = true → find_interp gt f (erase_all (subst_types [] tps)) =
      some (.Interp nm itps ts u) →
    ∃ is, (sigOf C).unint f is = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧
      ElemTys (teOf C) is (erase_all tps) ∧ (sigOf C).total f is = true

/-- The type of the uninterpreted function `f` of the input, where it has no type parameters. -/
def unintTyOf (R0 : InputRead) (f : Id) : Option Ty :=
  (R0.unintTys.find? fun u => u.1 == f && u.2.1.isEmpty).map (·.2.2)

/-- **The instances of the uninterpreted functions of the input are of the types that it declares**: the
functions have no type parameters, are of a type of functions, dependent or not, whose refinements are erased, and are
in the coverage at the kinds of their types, where they are total. The interpretations of an input give this
where they are of the declared types (`unintDecl_of`). -/
def UnintDecl (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f us ts u, InstDecl R0.program (.Interp f us ts u) → us = [] ∧ ∃ T ts' u',
    unintTyOf R0 f = some T ∧ erase T = .FunctionType ts' u' ∧ erase_all ts = ts' ∧ erase u = u' ∧
      declared_type R0.sorts (.FunctionType ts' u') = true ∧
      C.sig.sig.unint f [] = some (kindsOf (K_of C) ts', kindOf (K_of C) u') ∧ C.sig.sig.total f [] = true

/-- **The instances of the uninterpreted functions of the input are of the types that it declares**, for
functions with type parameters too: a function without type parameters is as in `UnintDecl`. A function with
the type parameters `xs` of the coverage (`unintTParams`) is of the types `Ts` and `U` of its parameters and of
its result at the type arguments of the instance, whose bags are of elements of the coverage where they mention
`xs`, and is in the coverage at the elements of `xs` at the kinds of `Ts` and `U`, where it is total. The
interpretations of an input give this where they are of the declared types (`unintDecl_ofP`). -/
def UnintDeclGen (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f us ts u, InstDecl R0.program (.Interp f us ts u) →
    (us = [] ∧ ∃ T ts' u',
      unintTyOf R0 f = some T ∧ erase T = .FunctionType ts' u' ∧ erase_all ts = ts' ∧ erase u = u' ∧
        declared_type R0.sorts (.FunctionType ts' u') = true ∧
        C.sig.sig.unint f [] = some (kindsOf (K_of C) ts', kindOf (K_of C) u') ∧ C.sig.sig.total f [] = true) ∨
    ∃ xs Ts U js, unintTParams C f = some xs ∧ us.length = xs.length ∧ polyOk C = true ∧
      erase_all ts = erase_all (subst_types (zip_params xs us) Ts) ∧
      erase u = erase (subst_type (zip_params xs us) U) ∧
      bagsInL C xs Ts = true ∧ bagsIn C xs U = true ∧ declared_type R0.sorts U = true ∧
      tparamElems C f xs = some js ∧ C.sig.sig.unint f js = some (kindsOf (K_of C) Ts, kindOf (K_of C) U) ∧
      C.sig.sig.total f js = true

theorem UnintDecl.gen (h : UnintDecl C R0) : UnintDeclGen C R0 := fun f us ts u hd => .inl (h f us ts u hd)

/-- The definitions of the input `R0`, but its functions, are those of the signature of the coverage, with the
kinds that `K_of C` gives their types, and so are the types of functions that quantifiers range over. -/
def fitBase (C : Coverage) (R0 : InputRead) : Bool :=
  (C.sig.totalFns && dropElemsCheck C) && C.sig.cmpArgs.all (argKindsOk C) && R0.ctors.all (ctorFits C) &&
    C.sig.ctors.all (fun e => genOf C e.2.1 || entryOk C R0.ctors R0.sorts false e) &&
    C.sig.pctors.all (entryOk C R0.ctors R0.sorts true) &&
    C.sig.invs.all (fun e => if genOf C e.1 then invGenIn R0 e else invIn C e) &&
    C.elems.all (elemKindIn C) && C.fnKinds.all (fnKindIn C) &&
    eqSortsCheck C R0.ctors R0.sorts

/-- **The calls of a function `g` of the input are in `sigOf C`**, at any type arguments `tps` of the
types `itps` as many as its type parameters. -/
def FnFit (C : Coverage) (R0 : InputRead) (g : Id) : Prop :=
  ∀ tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef g tparams ids pts r body) →
    ∀ tps itps : List Ty, itps.length = tparams.length → erase_all itps = erase_all tps →
      (sigOf C).funsAt g tps = some (kindsOf (K_of C) (subst_types (zip_params tparams itps) pts),
          kindOf (K_of C) (subst_type (zip_params tparams itps) r)) ∧
        (sigOf C).totalAt g tps = true

/-- **The calls of the functions of the input are in `sigOf C`** at any type arguments (`FnFit`). -/
def FnsFit (C : Coverage) (R0 : InputRead) : Prop := ∀ g, FnFit C R0 g

/-- **The calls of a function `g` of the input at its instances in `gt` are in `sigOf C`**: `FnFit` at the
type arguments of the instances of `gt` where the encoder doesn't take the call (`callOkOf`), which `CallFit`
covers. -/
def FnFitIn (C : Coverage) (R0 : InputRead) (gt : List Inst) (g : Id) : Prop :=
  ∀ tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef g tparams ids pts r body) →
    ∀ tps itps : List Ty, itps.length = tparams.length → erase_all itps = erase_all tps →
      (find_instance gt g (erase_all tps)).isSome = true → callOkOf C g tps = false →
      (sigOf C).funsAt g tps = some (kindsOf (K_of C) (subst_types (zip_params tparams itps) pts),
          kindOf (K_of C) (subst_type (zip_params tparams itps) r)) ∧
        (sigOf C).totalAt g tps = true

theorem FnFit.fitIn {g : Id} (h : FnFit C R0 g) (gt : List Inst) : FnFitIn C R0 gt g :=
  fun tparams ids pts r body hl tps itps hlen he _ _ => h tparams ids pts r body hl tps itps hlen he

/-- The invariants of the sorts with type parameters are functions of `FnFitIn`: the input calls them
at the type arguments of the typed constructions of the sort, which have an instance of the invariant
in `gt` (`invariant_ok`). -/
def InvFit (C : Coverage) (R0 : InputRead) (gt : List Inst) : Prop :=
  ∀ s g, C.sig.invs.lookup s = some g → genOf C s = true → FnFitIn C R0 gt g

theorem FnsFit.inv (h : FnsFit C R0) (gt : List Inst) : InvFit C R0 gt := fun _ g _ _ => (h g).fitIn gt

/-- Where the coverage has kinds of functions or uninterpreted functions, `valsPlainCheck` makes every
call one of `callOkOf`. -/
theorem callOk_of_vals (h : valsPlainCheck C = true) (hne : C.fnKinds ≠ [] ∨ C.sig.unint ≠ []) (g : Id)
    (tps : List Ty) : callOkOf C g tps = true := by
  have hne' : ¬(C.fnKinds = [] ∧ C.sig.unint = []) := fun ⟨a, b⟩ => hne.elim (· a) (· b)
  simp only [valsPlainCheck, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, hne', false_or,
    List.all_eq_true] at h
  cases hp : polyOf C g with
  | none => simp [callOkOf, hp]
  | some xs =>
    unfold polyOf at hp
    split at hp
    · next xs' rest hl =>
      split at hp
      · cases hp
      · next hne' =>
        have := h _ (lookup_mem hl)
        simp only [List.isEmpty_iff] at this hne'
        unfold callOkOf
        rcases this with ((h0 | h1) | h1) | h1
        · exact absurd h0 hne'
        all_goals simp [h1]
    · cases hp

/-- A call of an instance of the input of a function of `FnFit`. -/
theorem callFit_at {gt : List Inst} (hgt : instances_ok R0.program gt gt = true) {g : Id} (hf : FnFit C R0 g)
    {tps : List Ty} {nm : Id} {itps ts : List Ty} {u : Ty}
    (hfi : find_instance gt g (erase_all (subst_types [] tps)) = some (.Instance nm itps ts u)) :
    (sigOf C).funsAt g tps = some (kindsOf (K_of C) ts, kindOf (K_of C) u) ∧ (sigOf C).totalAt g tps = true := by
  obtain ⟨hm, us, ts', u', he, hkey⟩ := find_instance_mem hfi
  cases he
  rw [subst_nils, erase_all_erase_all] at hkey
  obtain ⟨name, tparams, ids, pts, r, body, hl, ht1, ht2⟩ := instDecl_of_all hgt _ hm
  obtain ⟨_, _, _, _, _, _, hl2, hlen⟩ := instances_ok_arity (instances_ok_mem hgt _ hm)
  cases hl.symm.trans hl2
  obtain ⟨-, _, _, _, _, _, hfd⟩ := lookup_fun_some hl
  cases hfd
  have h := hf _ _ _ _ _ hl tps itps (ids_fit_exactly_length hlen).symm hkey
  rw [← kindsOf_erase, ← ht1, kindsOf_erase, ← kindOf_erase, ← ht2, kindOf_erase] at h
  exact h

theorem callFit_of (hf : FnsFit C R0) {gt : List Inst} (hgt : instances_ok R0.program gt gt = true) :
    CallFit C gt := fun g _ _ _ _ _ _ hfi => .inr (.inl (callFit_at hgt (hf g) hfi))


/-- **A type of parameters of quantifiers of a signature is one of another** that has its sorts, constructors
of sorts with type parameters, kind of type parameters and functions of predicates, more types of elements, more
elements that quantifiers range over, more kinds of bags, first-order kinds, types of keys and predicates of
refinements. -/
theorem _root_.Inox.Encoded.ParamKind.mono {S S' : Sig} {N : Names} {Te Te' : Nat → Ty → Prop}
    (hs : S'.sorts = S.sorts) (hpc : S'.pctors = S.pctors) (hpk : S'.paramKind = S.paramKind)
    (hc : S'.calls = S.calls) (hte : ∀ i T, Te i T → Te' i T)
    (hq : ∀ i, S.quant i = true → S'.quant i = true) (hb : ∀ i k, BagKind S i k → BagKind S' i k)
    (hfo : ∀ k, Fo S k → Fo S' k) (hky : ∀ k t, S.keyTy Te k t → S'.keyTy Te' k t)
    (hr : ∀ k x p p', S.refine Te [] k x p p' → S'.refine Te' [] k x p p')
    {T T' : Ty} {k : Kind} (h : ParamKind S N Te T T' k) : ParamKind S' N Te' T T' k := by
  have hok : S'.ok = S.ok := funext fun t => by simp only [Sig.ok, hpk]
  have hin : S'.inst = S.inst := by simp only [Sig.inst, hs, hpc, hpk, hok, hc]
  induction h with
  | elem h hq' hk hT hn => exact .elem (hte _ _ h) (hq _ hq') (hb _ _ hk) hT hn
  | @pure t h =>
    have := ParamKind.pure (S := S') (N := N) (Te := Te') (t := t) (by rw [hs, hok, hc]; exact h)
    rwa [hpk] at this
  | inst h hPc hw =>
    refine .inst (by rw [hin]; exact h) ?_ (by rw [hs]; exact hw)
    unfold Sig.PCtorsOk; rw [hs, hpc, hin]; exact hPc
  | bag _ hk hT hA hA' hq' ih => exact .bag ih (hb _ _ hk) (hte _ _ hT) hA hA' (hq _ hq')
  | set _ hk hA hA' hn ih => exact .set ih (hfo _ hk) hA hA' hn
  | map _ _ hf hA hA' hn hB hB' hm hkk ih iv => exact .map ih iv (hfo _ hf) hA hA' hn hB hB' hm (hky _ _ hkk)
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir
  | refine _ hp ih => exact .refine ih (hr _ _ _ _ hp)

/-- The types of elements of the coverage are those that `elemsAt` gives. -/
theorem teOf_of_TeOf (hel : elemsOk C.plain = true) {i : Nat} {T : Ty} (h : TeOf C.elems i T) : teOf C i T := by
  have hel' := hel
  simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel'
  have hlt : i < top C := (hel'.1.1 _ h).1
  have e : elemsAt C i = T := by
    simp only [elemsAt, hlt, ↓reduceIte]
    exact tyEq_eq (hel'.1.1 _ h).2
  exact ⟨by rw [← e, elemsAt_erase hel], fun _ => e.symm⟩

/-- The types that `qParamOkOf` takes are types of parameters of quantifiers of `sigOf C`, at the kinds of
their erasures. -/
theorem qParamOkOf_sound (hel : elemsOk C.plain = true) {t : Ty} (h : qParamOkOf C t = true) :
    ParamKind (sigOf C) C.names (teOf C) t (encTy C.names t) (kindOf (K_of C) (erase (subst_type [] t))) := by
  unfold qParamOkOf at h
  split at h
  · next k hk =>
    rw [subst_nil, erase_erase, kindOf_K, ← kindEq_eq h]
    refine ParamKind.mono (S := C.sig.noPreds.sig) (S' := sigOf C) (Te := TeOf C.elems) (Te' := teOf C) rfl rfl rfl rfl (fun i T h => teOf_of_TeOf hel h) ?_ ?_ ?_ ?_ ?_
      (paramKindCheck_sound hk)
    · intro i hi
      have hlt : i < top C := by
        by_contra hn
        simp [CSig.sig, CSig.noPreds, top] at hi hn
        simp [List.getElem?_eq_none hn] at hi
      simp only [sigOf, quantOf, hlt, ↓reduceIte]
      exact hi
    · intro i k ⟨hk, hf⟩
      have hf' : C.sig.sig.foElem i = true := hf
      refine ⟨?_, foElem_sigOf hf'⟩
      rcases hk with hk | hk
      · exact .inl hk
      · exact .inr (by rw [hk]; simp only [sigOf, foElem_lt hf', ↓reduceIte]; rfl)
    · intro k ⟨A, hA, hk, he⟩
      refine ⟨A, ⟨fun c s fs hc hs => ?_, fun c s fs hc hs => ?_⟩, hk, elemsFo_mono (fun i h => foElem_sigOf h) _ he⟩
      · exact ⟨(hA.1 c s fs hc hs).1, elemsFos_mono (fun i h => foElem_sigOf h) _ (hA.1 c s fs hc hs).2⟩
      · exact ⟨(hA.2 c s fs hc hs).1, elemsFos_mono (fun i h => foElem_sigOf h) _ (hA.2 c s fs hc hs).2⟩
    · intro k t hk
      exact keyTy_sigOf_map (fun i T h _ => teOf_of_TeOf hel h) hk
    · intro k x p p' ⟨L, hm, _⟩
      simp [CSig.noPreds] at hm
  · cases h

/-- `Fit` holds of `K_of C` and `sigOf C` for the closures without type bindings, where the
checks hold. -/
theorem fit_of_with (hel : elemsOk C.plain = true) (hf : fitBase C R0 = true)
    {gt : List Inst} (hif : InvFit C R0 gt) (hcall : CallFit C gt) (hucall : UCallFit C gt) :
    Fit C.names (sigOf C) (teOf C) (K_of C) R0.ctors R0.sorts gt [] := by
  simp only [fitBase, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htot, hdr⟩, hcmp⟩, hcin⟩, hce⟩, hpe⟩, hinv⟩, hek⟩, -⟩, -⟩ := hf
  have hgen : ∀ s, (K_of C).gen s = genOf C s := fun _ => rfl
  refine
    { totalFns := by simpa [sigOf, CSig.sig] using htot
      flatFns := rfl
      ctor := ?_
      inv := ?_
      sel := ?_
      call := hcall
      ucall := hucall
      bagOp := fun t hok => teOf_eq hel (elemsAt_bagOf hel (erase t) (erase_erase t) hok).1
      bagLit := fun base hok => ?_
      bagKind := fun t hok => ?_
      cmp := fun ps hp h => ?_
      closed := fun x t => fv_erase x t
      fresh := fun x e h => h ▸ freshOf_not_free e
      merge := fun f h => by simp [K_of, K0] at h
      mergeTys := fun h => by simp [K_of, K0] at h
      drop := fun _ h => h
      dropTys := fun _ h => h
      lam := fun _ _ => trivial
      keyTy := fun _ h => keyTy_sigOf h
      dropTy := fun t _ _ h hn => teOf_eq hel (dropTy_of hel hdr h hn)
      quant := fun _ h => qParamOkOf_sound hel h }
  · -- constructors
    intro c s tps fts hcs hfs
    unfold ctor_sort at hcs
    split at hcs
    · rename_i c' s' fields hc
      cases hcs
      obtain ⟨hm, s0, fs0, hk⟩ := lookup_ctor_some hc
      cases hk
      have hin := hcin _ hm
      unfold field_types at hfs
      rw [hc] at hfs
      dsimp only at hfs
      split at hfs
      · rename_i name tparams inv eq hs
        simp only [true_and, dite_eq_ite] at hfs
        split at hfs
        swap
        · cases hfs
        next hl =>
        have hlen := (same_arity_iff _ _).1 hl
        cases hfs
        simp only [ctorFits] at hin
        refine ⟨fun hg => ?_, fun hg => ?_⟩
        · rw [hgen] at hg
          simp only [hg, Bool.false_eq_true, ↓reduceIte] at hin
          cases hl : C.sig.ctors.lookup c with
          | none => simp [hl] at hin
          | some p =>
            obtain ⟨s'', fs⟩ := p
            simp only [hl, Option.map_some, Option.getD_some, beq_iff_eq] at hin
            subst hin
            obtain ⟨fields', name', tparams', inv', eq', hc', hs', hm', -, hfo⟩ := entry_of ((Bool.or_eq_true _ _ ▸ hce _ (lookup_mem hl)).resolve_left (by simp [hg]))
            rw [hc] at hc'; cases hc'
            rw [hs] at hs'; cases hs'
            refine ⟨fs, hl, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hfo
            rw [subst_unmentionedL _ _ _ (hm' rfl), kindsOf_erase,
              pkinds_kind C _ _ (fieldsOf_kinds hfo)]
        · rw [hgen] at hg
          simp only [hg, ↓reduceIte] at hin
          cases hl : C.sig.pctors.lookup c with
          | none => simp [hl] at hin
          | some p =>
            obtain ⟨s'', fs⟩ := p
            simp only [hl, Option.map_some, Option.getD_some, beq_iff_eq] at hin
            subst hin
            obtain ⟨fields', name', tparams', inv', eq', hc', hs', -, hin', hfo⟩ := entry_of (hpe _ (lookup_mem hl))
            rw [hc] at hc'; cases hc'
            rw [hs] at hs'; cases hs'
            refine ⟨fs, hl, ?_⟩
            simp only [ite_true] at hfo
            rw [substFields_snd, argKinds_params (hin' rfl) hlen, pkinds_subst C hlen _ _ (fieldsOf_kinds hfo)]
      · cases hfs
    · cases hcs
  · -- invariants
    intro s g tps c fts hg hfs hio
    refine ⟨fun hgn => ?_, fun hgn => ?_⟩
    swap
    · rw [subst_nils, erase_all_erase_all] at hfs ⊢
      rw [subst_nils] at hio
      have hi := hinv _ (lookup_mem (show C.sig.invs.lookup s = some g from hg))
      simp only [show genOf C s = true from hgn, ite_true] at hi
      unfold invGenIn at hi
      split at hi
      on_goal 2 => cases hi
      next g' tparams ids s' us body name tps' inv eq hl hs =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hus⟩, hnd⟩, hlen⟩, hiv⟩ := hi
      cases tysEq_eq hus
      have har : tps.length = tparams.length := by
        rw [← hlen]
        unfold field_types at hfs
        split at hfs
        on_goal 2 => cases hfs
        rw [hs] at hfs
        dsimp only at hfs
        split at hfs
        on_goal 2 => cases hfs
        next h =>
        rw [← length_erase_all]
        exact ((same_arity_iff _ _).1 h.2).symm
      have hfi : (find_instance gt g' (erase_all tps)).isSome = true := by
        unfold invariant_ok at hio
        rw [hs] at hio
        dsimp only at hio
        simp only [hiv, erase_all_erase_all] at hio
        revert hio; cases find_instance gt g' (erase_all tps) <;> simp
      by_cases hco : callOkOf C g' tps = true
      · -- a call of the invariant that the encoder takes, at its instance
        obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.1 hfi
        have hio' := hio
        unfold invariant_ok at hio'
        rw [hs] at hio'
        dsimp only at hio'
        simp only [hiv, erase_all_erase_all, hi'] at hio'
        obtain ⟨nm, itps, ts, u⟩ | ⟨_, _, _, _⟩ := i
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hio'
          obtain ⟨hu, hts⟩ := hio'
          have hk : kindsOf (K_of C) ts = [.app s' (argKinds (K_of C) s' (erase_all tps))] := by
            rw [← kindsOf_erase, hts]
            simp only [kindsOf, Encoded.kindOf, show (K_of C).gen s' = true from hgn, ite_true, argKinds,
              erase_all_erase_all]
          have hk2 : kindOf (K_of C) u = .bool := by rw [← kindOf_erase, hu]; rfl
          rcases hcall g' tps nm itps ts u hco (by rw [subst_nils, erase_all_erase_all]; exact hi') with
            ⟨is, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨is, h1, he, h2, -, h3⟩
          · exact ⟨.bool, rfl, .inl ⟨is, by rw [h1, hk, hk2], .inl h2, ⟨(fun h => by cases h), fun _ => h3⟩⟩⟩
          · exact ⟨.bool, rfl, .inr ⟨by rw [h1, hk, hk2], rfl, fun _ => h2⟩⟩
          · exact ⟨.bool, rfl, .inl ⟨is, by rw [h1, hk, hk2], .inr ⟨he, h2⟩, ⟨(fun h => by cases h), fun _ => h3⟩⟩⟩
        all_goals simp at hio'
      obtain ⟨h1, h2⟩ := hif _ _ hg hgn _ _ _ _ _ hl tps tps har rfl hfi (by simpa using hco)
      refine ⟨.bool, rfl, .inr ⟨?_, rfl, fun _ => h2⟩⟩
      rw [h1]
      simp only [subst_types, subst_type, subst_types_tparams hnd har.symm, kindsOf, Encoded.kindOf, hgn, ite_true]
      rw [← argKinds, argKinds_K, argKinds_K, innerElems_erase, kindsOf_erase]
    have hm := lookup_mem (show C.sig.invs.lookup s = some g from hg)
    have hi := hinv _ hm
    simp only [show genOf C s = false from hgn, Bool.false_eq_true, ite_false] at hi
    simp only [invIn, Bool.and_eq_true, Bool.not_eq_true'] at hi
    obtain ⟨⟨hgs, hta⟩, hi⟩ := hi
    split at hi
    · rename_i k kb hfa
      simp only [Bool.and_eq_true] at hi
      cases kindEq_eq hi.1
      refine ⟨kb, truthOf_sound hi.2, .inr ⟨?_, rfl, fun _ => ?_⟩⟩
      · simp only [sigOf, hfa, Option.some_or]
      · simp only [sigOf, hta, Bool.true_or]
    · cases hi
  · -- selectors
    intro s tps sel T hT
    unfold selector_type at hT
    split at hT
    · rename_i name tparams inv eq hs
      split at hT
      · rename_i har
        split at hT
        · rename_i T' rest hst
          split at hT
          · rename_i hsame
            cases hT
            refine ⟨fun hg c fs hc k' hk => ?_, fun _ c fs hc k' hk => ?_⟩
            · obtain ⟨fields, name', tparams', inv', eq', hc', hs', hm', -, hfo⟩ :=
                entry_of ((Bool.or_eq_true _ _ ▸ hce _ (lookup_mem (show C.sig.ctors.lookup c = some (s, fs) from hc))).resolve_left
                  (by simp [← hgen, hg]))
              rw [hs] at hs'; cases hs'
              simp only [Bool.false_eq_true, ↓reduceIte] at hfo
              obtain ⟨t, ht, hkt, hmt⟩ := fieldsOf_field hfo hk (hm' rfl)
              have hmem := selector_types_mem (sub := zip_params tparams tps) (lookup_ctor_some hc').1 ht
              rw [hst] at hmem
              rw [← all_same_mem hsame hmem, subst_unmentioned _ _ _ hmt, erase_erase, kindOf_erase,
                pkind_kind C _ _ hkt]
            · obtain ⟨fields, name', tparams', inv', eq', hc', hs', -, hin', hfo⟩ :=
                entry_of (hpe _ (lookup_mem (show C.sig.pctors.lookup c = some (s, fs) from hc)))
              rw [hs] at hs'; cases hs'
              simp only [ite_true] at hfo
              obtain ⟨t, ht, hkt, -⟩ := fieldsOf_field (ys := []) hfo hk (mentionsInL_nil _)
              have hmem := selector_types_mem (sub := zip_params tparams tps) (lookup_ctor_some hc').1 ht
              rw [hst] at hmem
              rw [← all_same_mem hsame hmem, kindOf_erase,
                argKinds_params (hin' rfl) ((same_arity_iff _ _).1 har), pkind_subst C ((same_arity_iff _ _).1 har) _ _ hkt]
          · cases hT
        · cases hT
      · cases hT
    · cases hT
  · -- bag literals
    rw [subst_nil, erase_erase]
    have hok : okTy C (erase base) = true := by
      simpa only [K_of, elemOkOf, subst_nil, erase_erase] using hok
    exact ⟨teOf_eq hel (elemsAt_bagOf hel (erase base) (erase_erase base) hok).1, refines_erase_self base⟩
  · -- kinds of bags
    have hok : okTy C (erase t) = true := by simpa only [K_of, elemOkOf, erase_erase] using hok
    have ⟨_, hidx⟩ := elemsAt_bagOf hel (erase t) (erase_erase t) hok
    cases hi : indexOf C (erase t) with
    | some i =>
      obtain ⟨hlt, hm⟩ := hidx i hi
      have h := hek _ hm
      simp only [elemKindIn, indexOf_fo hi, Bool.not_true, Bool.false_or] at h
      split at h
      · rename_i k hk
        have hk' : Encoded.kindOf (K_of C) t = k := by rw [← kindOf_erase]; exact pkind_kind C _ _ hk
        show BagKind (sigOf C) (bagOf C (erase t)) (Encoded.kindOf (K_of C) t)
        rw [bagOf_index hi, hk']
        simp only [BagKind, sigOf, hlt, ↓reduceIte]
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        exact ⟨h.1.imp kindEq_eq kindEq_eq, indexOf_fo hi⟩
      · cases h
    | none =>
      have hlt : ¬ top C + 2 * tyCode (erase t) < top C := by omega
      refine ⟨Or.inr ?_, foElem_okTy (u := erase t) (by rw [erase_erase]; exact hok)⟩
      have hn : noBag C.names (erase t) = true := by simp only [okTy, Bool.and_eq_true] at hok; exact hok.1.1.1
      simp only [K_of, K0, bagOf, hi, Option.getD_none, sigOf, ↓reduceIte, elemsAt, hlt, ↓reduceIte,
        elemCode_bag, erase_erase, kindOf_erase, hn, fnElem, hok, Bool.not_true,
        Bool.and_false, Bool.false_eq_true]
  · -- comparisons
    rw [subst_nils, erase_all_erase_all, kindsOf_erase] at h ⊢
    have hp' := fun t ht => Bool.and_eq_true_iff.1 (List.all_eq_true.1 hp t ht)
    exact argTyAt_of_kinds hel hcmp (paramTysOk_all (List.all_eq_true.2 fun t ht => (hp' t ht).1))
      ((keyOkKs_iff _).2 fun t ht => (hp' t ht).2) h


/-- The types of elements of `sigOf` are those of the environments without type bindings. -/
theorem tysAt_nil {O : Oracle} (hO : O.Sound) (N : Names) {Q : Nat → Bool}
    (hQ : ∀ i, Q i = true → (sigOf C).quant i = true) :
    TysAt O N Q (teOf C) (elemsAt C) [] [] :=
  .of hO (fun i T h => by rw [Inox.Bridge.resolve_empty hO]; exact h.1)
    (fun i T h hq => by rw [Inox.Bridge.resolve_empty hO]; exact h.2 (hQ i hq)) (TysRel.nil N)

end Fit

end Inox.BagInput
