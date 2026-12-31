/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Input
public import Inox.BagNames
public import Inox.PredInput
public import Inox.BagInput.Typed
public import Inox.BagInput.Programs
public import Inox.EncTypes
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
# The input with bags and its encoding: the check

The input of a certificate may have bags, which the encoder of bags replaces by values of its
datatype before the solver sees them. `Inox.Joined.readInput` reads the input `R0` with its bags
and, of `Inox.Joined.encodedInput`, the encoded input `Re`, which is the one that the link lowers
to the query of Logos. `check` decides that a solution of `R0` gives one of `Re`
(`Inox.BagInput.solution_encoded`, in `Sound.lean`), so that where `Re` has no solution, neither
has `R0`:

* `Re` defines the encoder's datatypes and its functions as the encoder does (`bagsCheck`), with
  the names that its function `treeGet` gives, among the definitions that the witness of the
  certificate gives for the encoder of bags (`encoderSymbols`, `linkOf`);
* the constraints of `R0` and of `Re` are those that `covers_encoded` covers, with these names;
* both define the constructors, the sorts and the functions of its signature as the coverage reads
  them, `R0` with their bodies in the input and `Re` with their encoded bodies (`programsCheck`, in
  `Programs.lean`), and it has no uninterpreted functions, of which the theorems take any
  interpretation;
* the types of the elements of bags are types of elements (`elemsOk`), such as sets, tuples and
  bags;
* the sorts that quantifiers range over and whose fields hold bags are defined in both, in `Re` as the
  encoding of those of `R0` (`rangesCheck`);
* the variables of `R0` and `Re` are the same, of types that quantifiers of the encoding theorem
  may range over (`paramKindCheck`), which are of `closedOk` in `Re` (`varsOk`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.Lowered

deriving instance DecidableEq for Inox.Bags.Names

/-- The names of the encoder of bags in a program, with those of its invariant `inv` and of its
parameter `bi`, and those of its equality `eq` and of its parameters `b1` and `b2`. -/
structure BagLink where
  N : Inox.Bags.Names
  inv : Id
  bi : Id
  eq : Id
  b1 : Id
  b2 : Id

/-- The identifiers of the definitions that the encoder `name` adds, of the symbols that the
witness of the certificate gives for them in its block `encoders`, as the symbols of the sources
name them. -/
def encoderSymbols (certificate : Logos.Sexp) (name : String) : List Id :=
  let t := Table.of (sectionOf certificate "source-symbols")
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (.atom n :: syms) =>
        if n == name then syms.filterMap fun | .atom a => some (t.id a) | _ => none else []
      | _ => []
    | _ => []

/-- The names of the encoder of bags in the encoded input: those that `namesOfGet` reads of the
first of the definitions `syms` of the encoder that is its function `get`, and those of the
invariant and the equality of its datatype. -/
def linkOf (syms : List Id) (Re : InputRead) : Option BagLink :=
  match syms.findSome? (namesOfGet Re.funs Re.ctors) with
  | some N => match lookup_sort Re.sorts N.bag, lookup_sort Re.sorts N.wbag with
    | .Ok (.Sort _ _ (some inv) _), .Ok (.Sort _ _ _ (some eq)) =>
      match lookup_fun Re.funs inv, lookup_fun Re.funs eq with
      | .Ok (.FunDef _ _ [bi] _ _ _), .Ok (.FunDef _ _ [b1, b2] _ _ _) => some ⟨N, inv, bi, eq, b1, b2⟩
      | _, _ => none
    | _, _ => none
  | none => none

/-- The coverage without the predicates of refined types. -/
def _root_.Inox.Input.Coverage.plain (C : Coverage) : Coverage := { C with sig := C.sig.noPreds }

/-- What the encoding theorem assumes of the elements `i` of bags (`Inox.Encoded.base_exists`):
their type has no refinements and doesn't mention the datatype of the encoder, their values have no
functions, nor bags where the signature says so, and they are of the kind of their type where
quantifiers range over them. -/
def elemOk (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (i : Nat) : Bool :=
  let k := elemKindAt S i
  (match S.sig.elemKind i with | .elem j => j == i | _ => true) &&
    tyEq (erase (T0 i)) (T0 i) && noBag N (T0 i) && foKind (foOf S) k &&
    (!S.sig.flatElem i || nbKind S.sig.flatElem (nbOf S) k) &&
    (!S.sig.quant i || (elemOfCheck N S T0 F 1000 (T0 i) k &&
      ((match S.sig.elemKind i with | .elem _ => false | _ => true) || inhKind k)))

/-- The elements that are only passed around (`CSig.nonFo`) are of kinds of `passedKind` and no quantifier
ranges over them, and the kinds of the others and of type parameters have only first-order elements. -/
def foElemsOk (S : CSig) : Bool :=
  S.nonFo.all (fun i => Inox.Encoded.passedKind (elemKindAt S i) && !S.sig.quant i) &&
    (List.range S.elems.length).all (fun i => !S.sig.foElem i || Inox.Encoded.elemsFo S.sig.foElem (elemKindAt S i)) &&
    Inox.Encoded.elemsFo S.sig.foElem S.paramKind

/-- Each element of the bags of the coverage is of one type, of `elemOk`. -/
def elemsOk (C : Coverage) : Bool :=
  C.elems.all (fun (i, T) => decide (i < C.sig.elems.length) && tyEq (elemTy C.elems i) T) &&
    ((List.range C.sig.elems.length).all fun i => elemOk C.names C.sig (elemTy C.elems) C.ranges i) &&
    foElemsOk C.sig

/-- Whether the type `T`, encoded as `U`, of the kind `k`, is one of `l`, at types of elements of the
coverage. -/
def varIn (C : Coverage) (l : List (Types × Kind × Ty × Ty)) (T U : Ty) (k : Kind) : Bool :=
  l.any fun (Te, k', t, t') => tyEq t T && tyEq t' U && kindEq k' k && Te.all fun p => C.elems.any fun q =>
    q.1 == p.1 && tyEq q.2 p.2

/-- Whether the type `T`, encoded as `U`, of the kind `k`, is one of `l`, at types of elements of the
coverage, where it may mention the variables of `Γ`, of the same kinds, as those of `l` do. -/
def varInAt (C : Coverage) (l : List (Types × List (Id × Kind) × Kind × Ty × Ty)) (Γ : List (Id × Kind)) (T U : Ty)
    (k : Kind) : Bool :=
  l.any fun (Te, Γ', k', t, t') => tyEq t T && tyEq t' U && kindEq k' k &&
    (Γ'.all fun p => match Γ.lookup p.1 with
      | some k => kindEq k p.2
      | none => false) && Te.all fun p => C.elems.any fun q => q.1 == p.1 && tyEq q.2 p.2

/-- A variable of the type `T` in the input with bags and `U` in the encoded input is of the
kind `k`, and the types of its values in the encoded input are those of `OfTy`, or it is of a type
of functions, or of a type of `fnClosedOk` that may hold functions, whose values correspond, where it is
without refinements (`fnsCheck`), or have encodings (`Coverage.varFns`). -/
def varOk (C : Coverage) (ss : List ADTSort) (Γ : List (Id × Kind)) (T U : Ty) (k : Kind) : Bool :=
  (closedOk ss true U && match paramKindCheck C.names C.sig C.elems T U with
    | some k' => kindEq k' k
    | none => false) ||
  ((isFnTy U || fnClosedOk ss U) &&
    (tyEq (erase U) U && varIn C C.sig.fns T U k || varInAt C C.varFns Γ T U k))

/-- The variables `ord` of the two inputs and of the coverage, in this order, are of `varOk`, where the types of each
may mention the variables `Γ` before it, and those before it in `ord`. -/
def varsOrdOk (C : Coverage) (ss : List ADTSort) (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) :
    List (Id × Kind) → List Id → Bool
  | _, [] => true
  | Γ, x :: ord => match r0.lookup x, re.lookup x, rc.lookup x with
    | some T, some U, some k => varOk C ss Γ T U k && varsOrdOk C ss r0 re rc (Γ ++ [(x, k)]) ord
    | _, _, _ => false

/-- An order of the variables `rest` in which the types of each may mention those before it, and the variables `Γ`:
the first of those whose types are of `varOk`, then the others. -/
def varsOrder (C : Coverage) (ss : List ADTSort) (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) :
    Nat → List (Id × Kind) → List Id → List Id
  | 0, _, _ => []
  | n + 1, Γ, rest =>
    let ok (x : Id) : Option Kind := match r0.lookup x, re.lookup x, rc.lookup x with
      | some T, some U, some k => if varOk C ss Γ T U k then some k else none
      | _, _, _ => none
    match rest.findSome? fun x => (ok x).map (x, ·) with
    | some (x, k) => x :: varsOrder C ss r0 re rc n (Γ ++ [(x, k)]) (rest.erase x)
    | none => []

/-- The variables of the two inputs and of the coverage are the same, of distinct names, and are of `varOk` in an
order in which the types of each mention only those before it (`varsOrdOk`). -/
def varsOk (C : Coverage) (ss : List ADTSort) (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) : Bool :=
  let xs := r0.map Prod.fst
  let ord := varsOrder C ss r0 re rc xs.length [] xs
  re.map Prod.fst == xs && rc.map Prod.fst == xs && decide xs.Nodup && decide ord.Nodup && xs.all ord.contains &&
    varsOrdOk C ss r0 re rc [] ord

/-- The variables of an input with their types, which have the refinements of those of functions
(`InputRead.tyOf`). -/
def _root_.Inox.Joined.InputRead.typedVars (R : InputRead) : List (Id × Ty) :=
  R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

theorem typedVars_fst (R : InputRead) : R.typedVars.map Prod.fst = R.vars.map Prod.fst := by
  simp [InputRead.typedVars]

theorem typedVars_snd (R : InputRead) :
    R.typedVars.map Prod.snd = R.vars.map fun p => R.tyOf p.1 p.2 := by
  simp [InputRead.typedVars]

@[simp] theorem typedVars_interps (R : InputRead) (is : List Interpretation) :
    ({ R with interps := is } : InputRead).typedVars = R.typedVars := rfl

/-- The constraints of the two inputs are those of the coverage, one by one. -/
def queriesOk : List Expr → List Expr → List (Expr × Expr) → Bool
  | [], [], [] => true
  | q :: r0, q' :: re, p :: rc =>
    Inox.Lowered.exprEq 1000 p.1 q && Inox.Lowered.exprEq 1000 p.2 q' && queriesOk r0 re rc
  | _, _, _ => false

/-- The uninterpreted functions of the encoded input: that of the encoder of merges of maps, if any, and
those of the coverage. -/
def unintsOk (S : CSig) (Re : InputRead) : Bool :=
  Re.unintTys.all fun u => S.unint.any (·.1 == u.1) || match S.merge with
    | some (_, g) => u.1 == g
    | none => false

/-- The checks of `check` for the names `L` of the encoder and the coverage `C`. -/
def coverCheck (L : BagLink) (C : Coverage) (R0 Re : InputRead) : Bool :=
  decide (C.names = L.N) && bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program &&
    programsCheck C.plain (elemTy C.elems) R0 Re && elemsOk C.plain &&
    rangesCheck L.N C.sig.noPreds C.refs (elemTy C.elems) C.ranges R0.program Re.program &&
    ctorsTyOk Re.ctors Re.sorts &&
    (C.sig.cmpArgs.isEmpty || R0.extEq == Re.extEq) &&
    ((R0.total == Re.total && (R0.total || C.sig.skips)) &&
      (C.sig.fns.isEmpty || R0.ctors.length != Re.ctors.length)) &&
    unintsOk C.plain.sig Re && varsOk C Re.sorts R0.typedVars Re.typedVars C.vars &&
    queriesOk R0.query Re.query C.covered

/-- The checks of `check` for the names `L` of the encoder and the coverage `C`: those of `coverCheck`,
where the coverage has no types of functions and no uninterpreted functions, and checks the bodies of its functions
at their type arguments. -/
def checkAt (L : BagLink) (C : Coverage) (R0 Re : InputRead) : Bool :=
  C.sig.fns.isEmpty && C.varFns.isEmpty && C.sig.unint.isEmpty && C.scoped && coverCheck L C R0 Re

/-- The functions of `erasedOfAt false` in both programs: those that `Coverage.erased` may hold
(`erasedCheck`). -/
def erasedBoth (R0 Re : InputRead) : List Id :=
  (Inox.TypeFree.erasedOfAt false R0.sorted).filter fun f =>
    (Inox.TypeFree.erasedOfAt false Re.sorted).contains f

/-- The coverage `C` with the functions of both programs that give equivalent values at type arguments and
at their erasures (`erasedBoth`). -/
def _root_.Inox.Input.Coverage.withErased (C : Coverage) (R0 Re : InputRead) : Coverage :=
  { C with erased := erasedBoth R0 Re }

theorem _root_.Inox.Input.Coverage.withErased_ok {C : Coverage} (h : C.Ok) (R0 Re : InputRead) :
    (C.withErased R0 Re).Ok := h

/-- The names of the encoder of bags in the encoded input `Re` of the certificate, and a coverage of its
input that `checkAt` accepts: that of `coversRead`, or that where the bodies of functions have values
(`coversTotal`). -/
def coverageOf (certificate : Logos.Sexp) (R0 Re : InputRead) : Option (BagLink × Coverage) :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L =>
    let r := Inox.Input.readInput (Inox.Joined.guardConstants certificate) (some L.N)
    let C := (coversRead r).withErased R0 Re
    if checkAt L C R0 Re then some (L, C) else
      let C := (coversTotal r).withErased R0 Re
      if checkAt L C R0 Re then some (L, C) else none
  | none => none

theorem coverageOf_sound {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : coverageOf certificate R0 Re = some (L, C)) : C.Ok ∧ checkAt L C R0 Re = true := by
  unfold coverageOf at h
  split at h
  · simp only at h
    split at h
    · next h1 =>
      cases h
      exact ⟨Coverage.withErased_ok (coversRead_ok _) R0 Re, h1⟩
    · split at h
      · next h1 =>
        cases h
        exact ⟨Coverage.withErased_ok (coversTotal_ok _) R0 Re, h1⟩
      · cases h
  · cases h

/-- A solution of the input `R0` of the certificate, with its bags, gives one of the encoded
input `Re` (`Inox.BagInput.solution_encoded`). -/
def check (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  (coverageOf certificate R0 Re).isSome

/-- The interpretations of the encoded input that the solution of `check` is of (`addedInterps`). -/
def encodedInterps (certificate : Logos.Sexp) (R0 Re : InputRead) : List Interpretation :=
  match coverageOf certificate R0 Re with
  | some (_, C) => addedInterps C.names C.plain.sig Re
  | none => []

/-- `checkAt` doesn't read the interpretations of the encoded input. -/
theorem checkAt_interps' (L : BagLink) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) :
    checkAt L C R0 { Re with interps := is } = checkAt L C R0 Re := by
  have h : ∀ {N S refs T0 F P}, rangesCheck N S refs T0 F P ({ Re with interps := is } : InputRead).program =
      rangesCheck N S refs T0 F P Re.program := rangesCheck_same'
  have hb : ∀ {N inv bi eq b1 b2}, bagsCheck N inv bi eq b1 b2 ({ Re with interps := is } : InputRead).program =
      bagsCheck N inv bi eq b1 b2 Re.program := rfl
  have h' : ∀ C T0, programsCheck C T0 R0 { Re with interps := is } = programsCheck C T0 R0 Re :=
    fun _ _ => rfl
  simp only [checkAt, coverCheck, typedVars_interps, h, hb, h']
  rfl

/-- `checkAt` doesn't read the interpretations of the input. -/
theorem checkAt_interps (L : BagLink) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) :
    checkAt L C { R0 with interps := is } Re = checkAt L C R0 Re := by
  have h : ∀ {N S refs T0 F P}, rangesCheck N S refs T0 F ({ R0 with interps := is } : InputRead).program P =
      rangesCheck N S refs T0 F R0.program P := rangesCheck_same
  have h' : ∀ C T0, programsCheck C T0 { R0 with interps := is } Re = programsCheck C T0 R0 Re :=
    fun _ _ => rfl
  simp only [checkAt, coverCheck, typedVars_interps, h, h']

/-- The coverage doesn't read the interpretations of the inputs. -/
theorem coverageOf_interps (certificate : Logos.Sexp) (R0 Re : InputRead) (is js : List Interpretation) :
    coverageOf certificate { R0 with interps := is } { Re with interps := js } =
      coverageOf certificate R0 Re := by
  simp only [coverageOf, checkAt_interps, checkAt_interps']
  rfl

/-- `check` doesn't read the interpretations of the encoded input. -/
theorem check_interps' (certificate : Logos.Sexp) (R0 Re : InputRead) (is : List Interpretation) :
    check certificate R0 { Re with interps := is } = check certificate R0 Re := by
  unfold check
  rw [show R0 = { R0 with interps := R0.interps } from rfl, coverageOf_interps]

theorem encodedInterps_interps (certificate : Logos.Sexp) (R0 Re : InputRead) (is : List Interpretation) :
    encodedInterps certificate R0 { Re with interps := is } = encodedInterps certificate R0 Re := by
  unfold encodedInterps
  rw [show R0 = { R0 with interps := R0.interps } from rfl, coverageOf_interps]
  rfl

/-- `encodedInterps` doesn't read the interpretations of the input. -/
theorem encodedInterps_interps_input (certificate : Logos.Sexp) (R0 Re : InputRead)
    (is : List Interpretation) :
    encodedInterps certificate { R0 with interps := is } Re = encodedInterps certificate R0 Re := by
  unfold encodedInterps
  rw [show Re = { Re with interps := Re.interps } from rfl, coverageOf_interps]

/-- `check` doesn't read the interpretations of the input. -/
theorem check_interps (certificate : Logos.Sexp) (R0 Re : InputRead) (is : List Interpretation) :
    check certificate { R0 with interps := is } Re = check certificate R0 Re := by
  unfold check
  rw [show Re = { Re with interps := Re.interps } from rfl, coverageOf_interps]

end Inox.BagInput
