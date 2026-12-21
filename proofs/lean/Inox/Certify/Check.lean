/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Hints
import Inox.Joined
import Inox.LamInput
import Inox.LamExt
import Inox.LamSetMem
import Inox.LamClo
import Inox.JustifiedOnce
import Inox.SetRefs
import Inox.BagInput.Check
import Inox.Certify.Rules
import Inox.Certify.NestedSets
import Inox.Certify.Cycle

/-!
# The verdict on a certificate

`certify certificate` says whether a theorem that trusts nothing applies to the certificate, so
that the input that it reads has no solution (`Inox.Certify.certify_sound`). It makes every
choice that the verdict needs:

- how the script is read (`termSteps`): with or without the hints of the certificate's tables for
  tuples and function values (`hintsOf`), with the conclusions of negated instances as source
  expressions or without (`FnHints.negs`), and with the typings of the counterexamples closed
  through their unrolling or without (`FnHints.fold`);
- how the input is read: with the kinds of each of its readings (`readInputKinds`, `SigsAt`),
  and through the encoding of its bags (`encodedInput`);
- the link of the input with the query: the certificate's lowering witness (`Link.choose`);
- which theorem: one arm for each theorem, whose checks are the hypotheses of the theorem that
  are computed.

Each choice is a hint. The theorems hold of any reading of the script and of any link, and the
readings of the input differ in their kinds only (`readInput_sigs`), so that the conclusion is of
one input, as `readInput` reads it. The arms that cover the facts of the script share the facts
that the check covers (`flags`), computed once for each reading and link.

`certifyWhy` is `certify` with what to say of the theorem that applies: `inox-solution` prints it.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox Inox.Bridge Inox.Semantics Inox.Joined

/-! ## The readings -/

/-- The hints of the readings of the script: none, and, where the certificate's tables name
datatypes of tuples or function values, these, with the names that Logos reads the symbols of
the function values with. -/
def hintsOf (certificate : Logos.Sexp) (checked : Checked) :
    List (List SmtEval.native_String × FnHints) :=
  let tups := tupleNames certificate
  let fns := fnHints certificate
  if tups.isEmpty && fns.vars.isEmpty && fns.apps.isEmpty && fns.ords.isEmpty &&
      fns.fields.isEmpty then [([], {})] else
  let names := logosNames checked
    ((fns.vars ++ fns.apps ++ fns.fails ++ fns.ords).map fun p => String.ofList (p.1.map Char.ofNat))
  let named (l : List (SmtEval.native_String × FnTy)) := l.filterMap fun p =>
    (names.lookup (String.ofList (p.1.map Char.ofNat))).map fun y => (y.toList.map Char.toNat, p.2)
  [([], {}), (tups.map fun s => s.toList.map Char.toNat,
    { vars := named fns.vars, apps := named fns.apps, fails := named fns.fails,
      ords := named fns.ords, fields := fns.fields })]

/-- The kinds of the readings of the input other than the default one (`readInput`): those of
sets and maps for the parameters and the results of its functions, of sets related member by
member, and of the datatypes of the instances of datatypes with type parameters. -/
def kindReadings : List (Bool × Bool × Bool) := [(true, false, false), (true, true, false), (true, false, true)]

/-- The readings of the input: the default one, `R0`, it with the steps of its simplifications
as they are written, `plain`, and it with the kinds of the others where they are read. -/
def inputReadings (R0 : InputRead) (sigsAt : SigsAt) (plain : List (Expr × List Simplified.Step)) :
    List InputRead :=
  R0 :: { R0 with simps := plain } :: kindReadings.filterMap fun (sk, ms, gd) => match sigsAt sk ms gd with
    | .ok sigs => some { R0 with sigs, reading := (sk, ms, gd) }
    | .error _ => none

/-! ## The arms -/

/-- `some why` where `b`. -/
def arm (b : Bool) (why : String) : Option String := if b then some why else none

/-- Whether the fact `t` of `r` follows where the counterexamples of the quantifiers of the query
are ones, as `Inox.Justified.justCovered` reads it, where `b` says whether the check covers it. -/
def cxAt (r : TermSteps) (b : Bool) (t : Term) : Bool :=
  b || Inox.Justified.cxCoversI r
    (Inox.Justified.accOf r (r.facts.takeWhile fun x => !decide (x = t))) t

/-- `cxAt r b t` of each fact `t` of `r` with its flag `b` of `flags`, growing the cache of the
clauses once for all the facts (`Inox.Justified.justFlagsOnce`, `cxAll_eq`). -/
def cxAll (r : TermSteps) (flags : List (Term × Bool)) : List Bool :=
  Inox.Justified.justFlagsOnce r (flags.map (·.2))

theorem cxAll_eq (r : TermSteps) (f : Term → Bool) :
    cxAll r (r.facts.zip (r.facts.map f)) =
      (r.facts.zip (r.facts.map f)).map fun p => cxAt r p.2 p.1 := by
  unfold cxAll
  rw [show (r.facts.zip (r.facts.map f)).map (·.2) = r.facts.map f from
    List.map_snd_zip (by simp), Inox.Justified.justFlagsOnce_eq]
  rfl

/-- Whether the fact `t` of `r` follows from the clauses of the sets `zs`, as
`Inox.SetRefs.setJustCovered` reads it, where `b` says whether it is covered otherwise. -/
def setAt (r : TermSteps) (zs : List (SmtTerm × Inox.Semantics.Id × Inox.Semantics.Expr)) (b : Bool) (t : Term) : Bool :=
  b || Inox.SetRefs.setCoveredBy zs (extend r.base r.fresh ++ r.facts.takeWhile fun x => !decide (x = t)) t

/-- Whether the fact `t` of `r` follows from the clauses of nested sets `nzs`, as
`Inox.SetTypings.setJustCoveredN` reads it, where `b` says whether it is covered otherwise. -/
def setNAt (r : TermSteps) (nzs : List Inox.SetTypings.NRef) (b : Bool) (t : Term) : Bool :=
  b || Inox.SetTypings.setCoveredByN nzs (extend r.base r.fresh ++ r.facts.takeWhile fun x => !decide (x = t)) t

theorem cxAll_all (r : TermSteps) (f : Term → Bool) :
    (cxAll r (r.facts.zip (r.facts.map f))).all id =
      (r.facts.zip (r.facts.map f)).all fun p => cxAt r p.2 p.1 := by
  rw [cxAll_eq, List.all_map]
  rfl

/-- `setAt r zs j t` of each fact `t` of `flags` and the flag `j` of `js`. -/
def setAllJ (r : TermSteps) (zs : List (SmtTerm × Inox.Semantics.Id × Inox.Semantics.Expr))
    (flags : List (Term × Bool)) (js : List Bool) : Bool :=
  (flags.zip js).all fun x => setAt r zs x.2 x.1.1

/-- `setNAt r nzs j t` of each fact `t` of `flags` and the flag `j` of `js`. -/
def setNAllJ (r : TermSteps) (nzs : List Inox.SetTypings.NRef) (flags : List (Term × Bool))
    (js : List Bool) : Bool :=
  (flags.zip js).all fun x => setNAt r nzs x.2 x.1.1

theorem cxAll_set (r : TermSteps) (zs : List (SmtTerm × Inox.Semantics.Id × Inox.Semantics.Expr))
    (f : Term → Bool) :
    setAllJ r zs (r.facts.zip (r.facts.map f)) (cxAll r (r.facts.zip (r.facts.map f))) =
      (r.facts.zip (r.facts.map f)).all fun p => setAt r zs (cxAt r p.2 p.1) p.1 := by
  rw [setAllJ, cxAll_eq]
  generalize r.facts.zip (r.facts.map f) = l
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

theorem cxAll_setN (r : TermSteps) (nzs : List Inox.SetTypings.NRef) (f : Term → Bool) :
    setNAllJ r nzs (r.facts.zip (r.facts.map f)) (cxAll r (r.facts.zip (r.facts.map f))) =
      (r.facts.zip (r.facts.map f)).all fun p => setNAt r nzs (cxAt r p.2 p.1) p.1 := by
  rw [setNAllJ, cxAll_eq]
  generalize r.facts.zip (r.facts.map f) = l
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

/-- The arms of the input `R` linked with the query of `r`: `no_input_solution` where the check
covers every fact, `Inox.Justified.no_input_solution_cx` where the others follow where the
counterexamples are ones, `Inox.SetRefs.no_input_solution_sets` and
`Inox.SetRefs.no_input_solution_setsNoCx` where they also follow from the clauses of the sets of
refined integers of the input, `no_input_solution_setsN_linked` and
`no_input_solution_setsNNoCx_linked` where they follow from arbitrary-depth nested sets of refined
integers, `no_input_solution_rulesI` where the rules theorem holds in the intended model, and
`no_input_solution_rulesIT` / `no_input_solution_rulesIT_sets` where the generalized rules theorem
holds in the intended model with refinements, typed query variables, arbitrary-arity function-body
instantiation (`BodyInstN.bodyInstNI`), completeness (`Complete.openJunctionB`), equality-aware
enabling (`CycleBlock.enablesEqB`), computable structural equality (`EqLawsCheck` /
`EqualityCheck.equalityI`), extra intended-model rules (`Inox.Rules.extraRulesB`), and
arbitrary-depth nested refined integer sets (`setNestQs` / `SetOkN`). -/
def linkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  let L := Link.choose certificate checked R r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  if !(apart (dataOf r) (sigsR r) Γ r && plainCheck r && linkCheck R r L && typedCheck R r L &&
      R.funTysOk && fnTCheck R r L) then none else
  -- the covering arms may instantiate quantifiers guarded by the typing symbols of the link
  let rg : TermSteps := { r with guards := L.tys.map (·.1) }
  let Γg := varsOf rg.tuples (fnVars rg.tuples rg.fns) (sigsR rg) rg.query
  let cover := coverT rg (L.refinements R) (resultRefsOf R rg L) L.fnT.isEmpty (appRefsOf R rg L) [] []
    (witFlag R rg L) (typedVarsX R rg L)
  let ec := Inox.Rules.enablesCheck rg
  let cands := callCands rg
  let cyc := cycTargets rg
  let p := Inox.Rules.pathsSemP (pathsOf rg) cyc rg.fresh
  let J := Inox.Rules.candsOf cands cyc rg.fresh
  let flags := rg.facts.zip (rg.facts.map fun t => cover.covers t || (ec && Inox.Rules.cyclicFactQ rg p J cands cyc t))
  let cx := Inox.Justified.cxCheck R rg L
  let zs := Inox.SetRefs.setZs R Γg L
  let nzs := Inox.SetTypings.nestZsOf (setNestQs R Γg L)
  arm (flags.all fun p => p.2) "the input has no solution" <|>
  -- `cxAt` of each fact, growing the cache of the clauses once
  let js := Thunk.mk fun _ => cxAll rg flags
  arm (cx && js.get.all id)
    "the input has no solution, where its counterexamples are ones" <|>
  arm (cx && setAllJ rg zs flags js.get)
    "the input has no solution, where the members of its sets satisfy their refinements" <|>
  arm (flags.all fun p => setAt rg zs p.2 p.1)
    "the input has no solution, where the members of its sets satisfy their refinements" <|>
  arm (cx && !nzs.isEmpty && setNAllJ rg nzs flags js.get)
    "the input has no solution, where the members of its nested sets satisfy their refinements" <|>
  arm (!nzs.isEmpty && flags.all fun p => setNAt rg nzs p.2 p.1)
    "the input has no solution, where the members of its nested sets satisfy their refinements" <|>
  arm (rulesICheck R rg L)
    "the input has no solution, where the rules hold in the intended model" <|>
  arm (rulesITCheck R rg L)
    "the input has no solution, where the typed rules hold in the intended model" <|>
  arm (rulesITSetCheck R rg L)
    "the input has no solution, where the typed rules hold in the intended model and the members of its sets satisfy their refinements"

/-- The arm of the input with bags: `Inox.BagInput.no_input_solution_bags`, where the encoded input
`Re` is linked with the query of `r`, the check covers every fact, and a solution of the input
`R0` gives one of `Re` (`Inox.BagInput.check`). -/
def bagsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  match readInput encoded false false true with
  | .ok Re =>
    let L := Link.choose encoded checked Re r
    arm (Inox.BagInput.check certificate R0 Re &&
      reachedCheckU r (L.refinements Re) (resultRefsOf Re r L) L.fnT.isEmpty (appRefsOf Re r L) [] []
        (witFlag Re r L) && plainCheck r && linkCheck Re r L && typedCheck Re r L && Re.funTysOk &&
        fnTCheck Re r L)
      "the input has no solution, through the encoding of its bags"
  | .error _ => none

/-- The arms of the terms `r` that Logos reads from the certificate: those of each reading of the
input linked with the query, and that of its bags. -/
def termsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : Option String :=
  if !(r.trusted.isEmpty && r.check && sourceCheck r) then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    (inputReadings R0 sigsAt plain).findSome? (linkedWhy certificate checked r) <|>
      bagsWhy certificate checked r R0
  | .error _ => none

/-- `termsWhy` of the reading of the script with the hints `tups` and `h`, and, where its
counterexamples have typings that their unrolling closes, of the reading that closes them. -/
def foldsWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  match termSteps checked tups h with
  | .ok r =>
    termsWhy certificate checked r <|>
      if !r.foldable then none else
      match termSteps checked tups { h with fold := true } with
      | .ok r' => termsWhy certificate checked r'
      | .error _ => none
  | .error _ => none

/-- `foldsWhy` of the reading with the conclusions of negated instances as source expressions,
and, where it has some, of the reading without them. -/
def hintedWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  foldsWhy certificate checked tups h <|>
    match termSteps checked tups h with
    | .ok r => if r.negs == 0 then none else foldsWhy certificate checked tups { h with negs := false }
    | .error _ => none

/-- The arm of `Inox.LamInput.no_input_solution_lamNe`: the only constraint of the input is that
two lambdas differ, and the query says they don't. -/
def lamNeWhy (certificate : Logos.Sexp) (checked : Checked) : Option String :=
  match termSteps checked [], readInput certificate with
  | .ok r, .ok R =>
    arm (r.trusted.isEmpty && r.check && sourceCheck r && Inox.LamInput.lamNeCheck R r)
      "the input has no solution: its two lambdas don't differ"
  | _, _ => none

/-- The cyclic fallback arms of the input `R` linked with the query of `r` (used when `r.check`
is false): `no_input_solution_cycleSyntax` (`CycleTerms.no_good_model_of_partitionCycleBlocks`)
and `no_input_solution_cycleSem` (`CycleBlock.extend_sat_startMeansBlock`). -/
def cycleLinkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  let L := Link.choose certificate checked R r
  if !(plainCheck r && linkCheck R r L && typedCheck R r L && R.funTysOk && fnTCheck R r L) then
    none
  else
    let rg : TermSteps := { r with guards := L.tys.map (·.1) }
    arm (cycleSyntaxCheck R rg L)
      "the input has no solution, through syntactic cycle-block certification" <|>
    arm (cycleSemCheck R rg L)
      "the input has no solution, through semantic cycle-block certification"

/-- The cyclic fallback arms for a reading `r` of the script whose linear `r.check` is false. -/
def cycleTermsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : Option String :=
  if !(r.trusted.isEmpty && !r.check && sourceCheck r) then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    (inputReadings R0 sigsAt plain).findSome? (cycleLinkedWhy certificate checked r)
  | .error _ => none

/-- The cyclic fallback arms for a reading of the script with hints `(tups, h)`. -/
def cycleWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  match termSteps checked tups h with
  | .ok r => cycleTermsWhy certificate checked r
  | .error _ => none

/-- The arms of the input alone, which need no certificate: a constraint simplifies to `false`
(`no_input_solution_of_false`), or the bodies of its lambdas or the outcomes of its functions
decide its constraint against it (`Inox.LamInput.no_input_solution_lamApp`,
`Inox.LamInput.no_input_solution_lamExt`, `Inox.LamInput.no_input_solution_lamSetMem`,
`Inox.LamInput.no_input_solution_lamClo`). -/
def inputWhy (certificate : Logos.Sexp) : Option String :=
  match readInput certificate with
  | .ok R =>
    arm R.isFalse "the input has no solution: a constraint simplifies to false" <|>
    arm (Inox.LamInput.lamAppCheck R)
      "the input has no solution: its lambda doesn't give the value of its application" <|>
    arm (Inox.LamInput.lamExtCheck R)
      "the input has no solution: the bodies of its lambdas decide their extensional equality against it" <|>
    arm (Inox.LamInput.lamSetMemCheck R)
      "the input has no solution: the bodies of its lambdas decide the membership of one in a set of the others against it" <|>
    arm (Inox.LamInput.lamCloCheck R)
      "the input has no solution: the outcomes of its functions decide their comparison against it"
  | .error _ => none

/-- Why the input of the certificate has no solution of the proofs (`InputSolution`), where a
theorem that trusts nothing says so: the first arm that applies, over the readings of the script
and of the input. -/
def inputSolutionWhy (certificate : Logos.Sexp) : Option String :=
  match accept certificate with
  | .ok checked =>
    (hintsOf certificate checked).findSome? (fun (tups, h) => hintedWhy certificate checked tups h) <|>
      lamNeWhy certificate checked <|>
      (hintsOf certificate checked).findSome? (fun (tups, h) => cycleWhy certificate checked tups h) <|>
      inputWhy certificate
  | .error _ => inputWhy certificate

/-- Why the input of the certificate has no solution, where a theorem that trusts nothing says
so (`inputSolutionWhy`), including on inputs that assume a proposition (`PropAssume`). -/
def certifyWhy (certificate : Logos.Sexp) : Option String :=
  inputSolutionWhy certificate

/-- Whether a theorem that trusts nothing says that the input of the certificate has no solution
(`certify_sound`, `certify_sound_sem`). -/
def certify (certificate : Logos.Sexp) : Bool := (certifyWhy certificate).isSome

end Inox.Certify
