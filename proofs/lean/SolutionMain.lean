/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached
import Inox.Input
import Inox.Joined
import Inox.LamInput
import Inox.LamExt
import Inox.LamSetMemSound
import Inox.LamCloSound
import Inox.Trusted
import Inox.Justified
import Inox.JustifiedOnce
import Inox.Reached.CxFalse
import Inox.SetRefs
import Inox.SetRefsOnce
import Inox.Census
import Inox.AdtTypings
import Inox.TypedSolutions.Sound
import Inox.BagInput
import Inox.Rules.EnablesCheck
import Inox.Rules.ModelCheck
import Inox.Sources.Check
import Inox.Sources.Axiom
import Inox.Rules.Kinds
import Inox.Rules.Theorem
import Inox.SetTypings.Nested
import Inox.SetTypings.Dependent
import Inox.SetTypings.Calls
import Inox.Certify.Sound
import Inox.Certify.Once

/-!
`inox-solution <file>...` says, for each certificate of each file, whether
`no_solution_of_reached` (`Inox/Reached.lean`) applies to it: the checker accepts it
(`accept`), the rules hold on the terms that Logos reads (`TermSteps.check`), the equations and
the base clauses are the translations of the program and of the query read from them
(`sourceCheck`), and every fact is covered where the calls that evaluation goes through have
values (`reachedCheck`). These are the hypotheses of the theorem that are computed, so for such
a certificate the query that it reads has no solution in the program that it reads, whatever the
bodies of the functions that no equation defines, given the soundness of Logos. Otherwise it says which check fails, and with `--remaining` it prints the
facts that are not covered. It refuses a proof with trusted steps unless run with `--trusted`, and
the theorems then take what they conclude as a hypothesis (`TermSteps.TrustedHold`). It exits with
1 unless the theorem applies to every certificate. Where the other facts follow where the
counterexamples of the quantifiers of the query are ones (`Inox.Justified.justCovered`), and the
query makes their instances false or a skolem step makes them fresh (`cxFalseCheck`),
`no_solution_of_reachedLCx` applies instead, which trusts nothing either.

Where only the coverage fails, it says whether `no_solution_of_reachedTr` applies instead, which
trusts the facts that the check doesn't cover (`TrustedFacts`): how many, by the kinds of their
rules and the tags of their clauses, so that each certificate in the fragment goes through one
theorem or the other.
These theorems read the typings of the query's variables as `true`, so it also says whether
`Inox.TypedSolutions.no_typed_solution_tr` applies, of the solutions whose values have the types of
the certificate's input, and how many facts it trusts.

With `--input` it also says, for each certificate, whether its input has no solution: where
`Inox.Certify.certify` holds of it, which makes every choice of readings, link and theorem, the input
that `Inox.Joined.readInput` reads has no solution, given the soundness of Logos and an oracle of the
semantics only (`Inox.Certify.certify_sound`), and it says which theorem applies. Elsewhere what
follows, of the theorems that trust something, is a diagnostic.

It also says how many constraints of its input the theorem on
the encoders covers (`Inox.Input.covers_encoded`: where they all evaluate to `true`, so do their
encoded terms), and what the first of the others has that isn't read, and whether the theorem on the
input itself applies (`Inox.Joined.no_input_solution`: the input has no solution, or
`Inox.Joined.no_input_solution_of_false`, where a constraint simplifies to one that is never `true`,
or `Inox.LamInput.no_input_solution_lamNe`, where its only constraint is that two lambdas differ, or
`Inox.LamInput.no_input_solution_lamApp`, where it is that its variable is a lambda whose
application has a value that the lambda doesn't give, or `Inox.LamInput.no_input_solution_lamAppX`,
the same where functions are compared by their values, or `Inox.LamInput.no_input_solution_lamExt`,
where it is that two lambdas over an integer are, or aren't, extensionally equal while their bodies
say otherwise, or `Inox.LamInput.no_input_solution_lamSetMem`, where it is that a lambda over an
integer is, or isn't, a member of a set of such lambdas while their bodies say otherwise, or
`Inox.LamInput.no_input_solution_lamClo`, where it is such a comparison of functions that are
lambdas or fields of constructions that functions of the input build at integers), or why not. The link of the input with the
query is the certificate's lowering witness where it has one (`Inox.Joined.Link.choose`);
`--compare` also says where the link that matching finds (`Inox.Joined.Link.of`) gives another
answer. Where the input is lowered to the query but the check doesn't cover every fact,
`Inox.Joined.no_input_solution_tr` applies, which trusts the facts that it doesn't cover: it says
how many, by the kinds of their rules. Where the input is read and the certificate is in the
fragment but the check doesn't match them, `Inox.Trusted.no_input_solution_lowered` applies, which
also trusts the lowering.

It is an executable of the verification package, since the last two checks are defined over the
semantics of Inox: `lake build inox-solution` in `proofs/lean/verification`.
-/

open Inox Inox.Bridge Inox.Certify

/-- The shape of the type `T`: its constructors, without the names of datatypes. -/
partial def tyShape : Inox.Semantics.Ty → String
  | .IntegerType => "Int" | .BooleanType => "Bool" | .UnitType => "Unit" | .CharType => "Char"
  | .RealType => "Real" | .StringType => "String" | .BVType _ _ => "BV" | .FPType _ _ => "FP"
  | .RoundingModeType => "RoundingMode" | .TypeParameter _ => "TypeParameter"
  | .TupleType Ts => s!"Tuple({",".intercalate (Ts.map tyShape)})"
  | .SetType A => s!"Set({tyShape A})" | .BagType A => s!"Bag({tyShape A})"
  | .MapType A B => s!"Map({tyShape A},{tyShape B})"
  | .FunctionType As B => s!"Function({",".intercalate (As.map tyShape)};{tyShape B})"
  | .ADTType _ [] => "ADT" | .ADTType _ As => s!"ADT({",".intercalate (As.map tyShape)})"
  | .RefinementType _ B _ => s!"Refinement({tyShape B})" | .PropType => "Prop"
  | .PiType _ B => s!"Pi({tyShape B})" | .SigmaType _ B => s!"Sigma({tyShape B})"

/-- Why `sourceCheck r` fails: its first part that does. -/
def whySource (r : TermSteps) : String :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  if !dataCheck D then "the datatypes it declares are not of the fragment"
  else if !sigCheck D S then
    let bad := (S.flatMap fun s => s.ret :: s.params.map (·.2)).filter (kind D · |>.isNone)
    let names := S.map Sig.name
    let dups := (names.filter fun n => names.countP (· == n) > 1).eraseDups
    let clash := (S.flatMap fun s => s.params.map (·.1)).filter (names.contains ·)
    let pdup := S.filter fun s => !decide (s.params.map Prod.fst).Nodup
    "the signatures of its functions are not of the fragment [" ++
      ", ".intercalate ((bad.map tyShape).eraseDups) ++ "]" ++
      -- a dispatcher of function values has one defining equation for each closure
      (if dups.isEmpty then "" else s!" defined by several equations: {dups.map fun n =>
        (n, (sigsOf r.equations).countP (·.name == n))}") ++
      (if clash.isEmpty then "" else s!" parameters named as functions: {clash.eraseDups}") ++
      (if pdup.isEmpty then "" else s!" repeated parameters: {pdup.map Sig.name}")
  else if !r.equations.all (eqCheckP D S) then
    s!"{(r.equations.filter fun e => !eqCheckP D S e).length} of {r.equations.length} defining " ++
      "equations are not the translations of bodies of the fragment"
  else if !varsCheck D S Γ then "the free variables of its query are not of the fragment"
  else
    let al := appIds r
    let qs := r.query.map fun s => back r.tuples al (__eo_to_smt s)
    match qs.find? fun q => (inferQ D S Γ q).isNone with
    | some q => s!"an expression of its query is not typed: {ppE 12 q}"
    | none => "its base clauses are not the translations of expressions of the fragment"

/-- The facts of `r`, with their kinds, whose flags are `false`: `flags` says, for each fact, whether
a check covers it. -/
def unflagged (r : TermSteps) (flags : List Bool) :=
  ((r.facts.zip r.kinds).zip flags).filterMap fun (p, b) => if b then none else some p

/-- The flags `flags` of the facts of `r`, where the cyclic facts of Enables that
`Inox.Rules.cyclicFactB` shows count as covered when `Inox.Rules.enablesCheck r` holds
(`Inox.Rules.coveredMix`): it reads `covered` at each fact only. -/
def cyclicFlags (r : TermSteps) : Bool × List Bool :=
  if Inox.Rules.enablesCheck r then (true,
    -- `cyclicFactB`, reading the paths, the calls and the targets of `r` once
    let cands := callCands r
    let cyc := cycTargets r
    let p := Inox.Rules.pathsSemP (pathsOf r) cyc r.fresh
    let J := Inox.Rules.candsOf cands cyc r.fresh
    r.facts.map (Inox.Rules.cyclicFactQ r p J cands cyc))
  else (false, r.facts.map fun _ => false)

/-- `flags`, or the flags `cyclicFlags` of the cyclic facts, which a reading computes once
(`Read.cyclic`). -/
def mixFlags (cyclic : List Bool) (flags : List Bool) : List Bool :=
  (flags.zip cyclic).map fun (b, c) => b || c

/-- For each fact of `r`, whether `Inox.Justified.justCovered r covered` holds of it, where `flags`
says of which facts `covered` holds: `justCovered` reads `covered` at that fact only. -/
def justFlags (r : TermSteps) (flags : List Bool) : List Bool :=
  (r.facts.zip flags).map fun (t, b) => Inox.Justified.justCovered r (fun _ => b) t

/-- `justFlags` grows the cache of the clauses once (`Inox.Justified.justFlagsOnce`). -/
@[csimp] theorem justFlags_eq_once : @justFlags = @Inox.Justified.justFlagsOnce := by
  funext r flags
  rw [Inox.Justified.justFlagsOnce_eq]
  rfl

/-- For each fact of `r`, whether `Inox.SetRefs.setJustCovered r zs covered` holds of it, where
`flags` says of which facts `covered` holds: `setJustCovered` reads `covered` at that fact only. -/
def setFlags (r : TermSteps) (zs : List (Smtm.SmtTerm × Inox.Semantics.Id × Inox.Semantics.Expr)) (flags : List Bool) : List Bool :=
  (r.facts.zip flags).map fun (t, b) => Inox.SetRefs.setJustCovered r zs (fun _ => b) t

/-- `setFlags` builds the table of the clauses once (`Inox.SetRefs.setFlagsOnce`). -/
@[csimp] theorem setFlags_eq_once : @setFlags = @Inox.SetRefs.setFlagsOnce := by
  funext r zs flags
  rw [Inox.SetRefs.setFlagsOnce_eq]
  rfl

/-- The result types `res` of the source definitions (`srcResults`), of the functions as Logos
names them (`logosNames`), which are the names of the calls in the facts. -/
def logosResults (checked : Checked) (res : List (String × Nat × String × Logos.Sexp)) :
    List (String × Nat × String × Logos.Sexp) :=
  if res.isEmpty then [] else
  let names := Inox.Joined.logosNames checked (res.map (·.1)).eraseDups
  res.filterMap fun (f, k, y, p) => (names.lookup f).map fun g => (g, k, y, p)

/-- The sets of refined integers, and the sets of sets of them at any depth, of the query of `r`
that the source types (`srcNestQs`), and, for each fact, whether the check or the predicates of
their members cover it (`Inox.SetTypings.no_solution_of_reachedNTr`), with the sets of refined
integers of the dependent tuples that the source types (`srcDepQs`) when there are some
(`Inox.SetTypings.no_solution_of_reachedDTr`), and those of the results of the calls of the
functions whose result types are sets of refined integers (`srcCallQs`, of the result types `res`
of `srcResults`), which their contracts type (`Inox.SetTypings.no_solution_of_reachedCTr`), where
`flags` says which facts the check covers. -/
def srcSetFlags (checked : Checked) (r : TermSteps) (flags : List Bool)
    (res : List (String × Nat × String × Logos.Sexp) := []) : Nat × List Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let qs := Inox.SetTypings.srcNestQs checked Γ
  let ds := Inox.SetTypings.srcDepQs checked Γ
  let cs := Inox.SetTypings.srcCallQs (logosResults checked res) r Γ
  let nzs := Inox.SetTypings.nestZsOf qs ++ Inox.SetTypings.depRefsOf (dataOf r) (sigsR r) Γ ds ++
    Inox.SetTypings.callRefsOf (dataOf r) (sigsR r) Γ cs
  (nzs.length, if nzs.isEmpty then flags else
    (r.facts.zip flags).map fun (t, b) =>
      Inox.SetTypings.setJustCoveredN r nzs (fun _ => b) t)

/-- The number of the sets of `srcSetFlags` that are results of calls (`srcCallQs`). -/
def srcCallCount (checked : Checked) (r : TermSteps)
    (res : List (String × Nat × String × Logos.Sexp)) : Nat :=
  (Inox.SetTypings.srcCallQs (logosResults checked res) r
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).length

/-- What to say of the sets of `srcSetFlags`, `c` of which are results of calls, whose typings
are the contracts of their functions (`Inox.SetTypings.CallOk`). -/
def setNote (n : Nat) (c : Nat := 0) : String :=
  s!"where the members of {n} {if n == 1 then "set satisfy" else "sets satisfy"} the typings of " ++
    "their elements" ++ (if c == 0 then "" else
      s!" ({c} of them {if c == 1 then "result" else "results"} of calls, assuming the " ++
        "contracts of their functions)")

/-- Why `reachedCheck r` fails: a fresh symbol that is not apart, or the facts that are not
covered, by the kinds of their rules, with their clauses if `remaining`. -/
def whyReached (r : TermSteps) (remaining : Bool) (flags : List Bool) : String :=
  let S := sigsR r
  if !apart (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r then
    "a fresh symbol is a function of the program or a variable of the query"
  else
    let left := unflagged r flags
    let kinds := (left.map (·.2.1)).eraseDups
    let counts := kinds.map fun k => s!"{k} {left.countP (·.2.1 == k)}"
    let clauses := if remaining then
        "".intercalate (left.map fun p => s!"\n  {p.2.1}: {text p.2.2}")
      else ""
    s!"{left.length} of {r.facts.length} facts are not covered [{", ".intercalate counts}]" ++
      clauses

/-- What the checks of a certificate share, each computed once: whether the checker accepts it,
with and without the refusal of trusted steps, the terms that Logos reads from it, its input, and,
where the terms are checked and in the fragment, what `reachedCheck` reads from them
(`reachedCheck_eq_with`) and which of their facts it covers. -/
structure Read where
  /-- `accept certificate` -/
  logos : Except String Checked
  /-- `acceptTrusting trusted certificate` -/
  accepted : Except String Checked
  steps : Except String TermSteps
  cover : Option CoverT
  /-- for each fact, whether `cover` covers it: the entailment is tried once per fact -/
  flags : Thunk (List Bool)
  /-- `justFlags` of `flags`, computed once for the checks that ask it -/
  just : Thunk (List Bool) := Thunk.mk fun _ => []
  /-- for each fact, whether it is a cyclic fact of Enables that `cyclicFactB` shows where
  `enablesCheck` holds (`cyclicFlags`) -/
  cyclic : Thunk (Bool × List Bool) := Thunk.mk fun _ => (false, [])
  input : Except String Inox.Joined.InputRead
  /-- the input read with the kinds of sets and maps for the parameters and the results of its
  functions, which `no_input_solution` is also tried with -/
  inputSets : Thunk (Except String Inox.Joined.InputRead)
  inputMsets : Thunk (Except String Inox.Joined.InputRead)
  inputGen : Thunk (Except String Inox.Joined.InputRead)
  /-- the input read with the steps of its simplifications as they are written, which rewrite
  only the constraints that don't compare functions, so that those are linked as they are -/
  inputPlain : Thunk (Except String Inox.Joined.InputRead)
  /-- where `steps` closes the typings of the counterexamples through their unrolling, the terms
  as they are without, which `no_input_solution` is also tried with -/
  plainSteps : Option Inox.Certify.Reading := none
  /-- whether `steps` are checked and in the fragment (`TermSteps.check`, `sourceCheck`),
  computed once -/
  ok : Thunk Bool := Thunk.mk fun _ => false
  /-- the result types of the source definitions of sets of refined integers
  (`Inox.SetTypings.srcResults`) -/
  results : List (String × Nat × String × Logos.Sexp) := []

/-- The reading `d` with the terms `steps`, of which `ok` says whether they are checked and in
the fragment, and what is checked of them. -/
def Read.withStepsOk (d : Read) (steps : Except String TermSteps) (ok : Thunk Bool) : Read :=
  let cover := match steps with
    | .ok r => if ok.get then some (coverT r [] [] false [] [] (lamsOf r) true) else none
    | .error _ => none
  let cyclic := Thunk.mk fun _ => match steps with
    | .ok r => cyclicFlags r
    | .error _ => (false, [])
  let flags := Thunk.mk fun _ => match steps with
    | .ok r => mixFlags cyclic.get.2 (r.facts.map (cover.getD (coverT r [] [] false [] [] (lamsOf r) true)).covers)
    | .error _ => []
  let just := Thunk.mk fun _ => match steps with
    | .ok r => justFlags r flags.get
    | .error _ => []
  { d with steps, cover, flags, just, cyclic, plainSteps := none, ok }

/-- The reading `d` with the terms `steps`, and what is checked of them. -/
def Read.withSteps (d : Read) (steps : Except String TermSteps) : Read :=
  d.withStepsOk steps (Thunk.mk fun _ => match steps with
    | .ok r => r.check && sourceCheck r
    | .error _ => false)

/-- The reading `d` with the terms as they are without the typings of the counterexamples closed
through their unrolling, where it has them. -/
def Read.plain (d : Read) : Read :=
  match d.plainSteps with
  | some s => d.withStepsOk s.steps.get s.ok
  | none => d

/-- The reading of the terms of a certificate that the checker accepts, from its readings `s`
with some hints (`Inox.Certify.Steps`). -/
def readWith (certificate : Logos.Sexp) (logos : Except String Checked)
    (acceptedS : Except String (Checked × Inox.Certify.Steps)) (negs : Bool := true) : Read :=
  let accepted := acceptedS.map (·.1)
  let steps : Inox.Certify.Reading × Option Inox.Certify.Reading := match acceptedS with
    | .error why => (Inox.Certify.readingOf fun _ => .error why, none)
    | .ok (_, s) =>
      -- the typings of the counterexamples closed through their unrolling where that changes a
      -- source expression and the terms are then checked and in the fragment, and as they are
      -- otherwise
      let plain := if negs then s.base else s.nbase
      let folded := if negs then s.fold else s.nfold
      match plain.steps.get with
      | .ok r0 =>
        if !r0.foldable then (plain, none) else
        match folded.steps.get with
        | .ok r =>
          if r.base != r0.base && folded.ok.get then (folded, some plain)
          else (plain, none)
        | .error _ => (plain, none)
      | .error _ => (plain, none)
  let (reading, plainSteps) := steps
  let cover : Option CoverT := none
  let flags : Thunk (List Bool) := Thunk.mk fun _ => []
  let d : Read :=
    { logos, accepted, steps := reading.steps.get, cover, flags, input := Inox.Joined.readInput certificate,
      inputSets := Thunk.mk fun _ => Inox.Joined.readInput certificate true,
      inputMsets := Thunk.mk fun _ => Inox.Joined.readInput certificate true true,
      inputGen := Thunk.mk fun _ => Inox.Joined.readInput certificate true false true,
      inputPlain := Thunk.mk fun _ => Inox.Joined.readInput certificate false false false false,
      results := Inox.SetTypings.srcResults certificate }
  { d.withStepsOk reading.steps.get reading.ok with plainSteps }

/-- The readings of a certificate: without tuples, and, where its table names datatypes of
tuples or function values, with these hints (`Inox.Certify.hintsOf`). `logosT` is
`Inox.Certify.acceptTable certificate`: what Logos accepts of the certificate, with the readings of
its script with each hint (`Inox.termSteps`, `Inox.termSteps_eq_P`), which `certify` reads too. -/
def read (certificate : Logos.Sexp) (logosT : Except String (Checked × List Inox.Certify.Steps))
    (trusted : Bool) (negs : Bool := true) : Read × Option Read :=
  let logos := logosT.map (·.1)
  let accepted := match logosT with
    | .ok (checked, ss) =>
      -- Logos runs again only to say why the proof is refused
      if !trusted && checked.trustedSteps != 0 then
        (acceptTrusting trusted certificate).map fun c => (c, Inox.Certify.tableOf certificate c (parsed c))
      else .ok (checked, ss)
    | .error why => .error why
  match accepted with
  | .ok (checked, ss) =>
    -- `tableOf` reads the script without hints first
    let withS (s : Inox.Certify.Steps) := readWith certificate logos (.ok (checked, s)) negs
    let plain := Inox.Certify.stepsOf (parsed checked) [] {}
    (withS (ss.headD plain), (ss[1]?).map withS)
  | .error why =>
    let d := readWith certificate logos (.error why) negs
    let names := tupleNames certificate
    let fns := fnHints certificate
    (d, if names.isEmpty && fns.vars.isEmpty && fns.apps.isEmpty && fns.ords.isEmpty &&
        fns.fields.isEmpty then none else some d)

/-- What to say where the check takes the equations of lambdas (`lamsOf`): the theorem is then
`no_solution_of_reachedL`, of the solutions where the variables of these lambdas are the closures
of their bodies, and where the variables of the arguments of the witnesses that two function
values differ are such arguments (`WitsV`), and, where the check compares lambdas by their bodies
(`lamEqClauses`), where closures with the same results are the same function value
(`AppExts`). -/
def lamNote (r : TermSteps) : String :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let wits := ((witsOf r (dataOf r) (sigsR r) Γ).filter fun w => w.1.fail).length +
    (wits0Of r (dataOf r) Γ).length
  (if (lamsOf r).isEmpty then ""
    else s!"; where {(lamsOf r).length} lambdas are the closures of their bodies") ++
  (if wits == 0 then ""
    else s!"; where the arguments of {wits} witnesses are ones where the function values differ") ++
  (if (lamEqClauses (dataOf r) Γ (lamsOf r) true (r.facts.map __eo_to_smt)).isEmpty then ""
    else "; where closures with the same results are the same function value")

/-- Whether the theorem applies to the certificate, and what to say of it, with the terms that
Logos reads where it applies. -/
def applies (d : Read) (remaining : Bool) : Option TermSteps × String :=
  match d.accepted with
  | .error why => (none, s!"the checker doesn't accept it: {(why.splitOn "\n").headD why}")
  | .ok _ =>
    match d.steps with
    | .error why => (none, s!"on terms: {why}")
    | .ok r =>
      if !d.ok.get then
        if !r.check then (none, s!"on terms: {r.why}")
        else (none, s!"outside the fragment: {whySource r}")
      else
        -- `reachedCheckWith r cover`, with the facts that `cover` covers computed once
        let ap := apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
        if ap && !d.flags.get.all id && d.just.get.all id && cxFalseCheck r then
          -- `no_solution_of_reachedLCx`: the other facts follow where the counterexamples are
          -- ones, as they are where the query makes their instances false
          (some r, s!"{r.equations.length} functions, {r.query.length} expressions of the " ++
            s!"query, {r.facts.length} facts; {(d.flags.get.filter (!·)).length} follow from the " ++
            s!"counterexamples of the quantifiers of the query{lamNote r}")
        else if ap && !d.flags.get.all id && (match d.accepted with
            | .ok checked => let (n, fl) := srcSetFlags checked r d.flags.get d.results; n > 0 && fl.all id
            | .error _ => false) then
          -- `Inox.SetTypings.no_solution_of_reachedN` (`no_solution_of_reachedD` with dependent
          -- tuples, `no_solution_of_reachedC` with calls): the other facts follow where the members of
          -- the sets of refined integers satisfy the typings of their elements
          let (n, c) := match d.accepted with
            | .ok checked =>
              ((srcSetFlags checked r d.flags.get d.results).1, srcCallCount checked r d.results)
            | .error _ => (0, 0)
          (some r, s!"{r.equations.length} functions, {r.query.length} expressions of the " ++
            s!"query, {r.facts.length} facts; {(d.flags.get.filter (!·)).length} follow " ++
            s!"{setNote n c}{lamNote r}")
        else if !(ap && d.flags.get.all id) then
          (none, whyReached r remaining d.flags.get)
        else (some r, s!"{r.equations.length} functions, {r.query.length} expressions of the " ++
          s!"query, {r.facts.length} facts{lamNote r}")

/-- The terms that Logos reads from the certificate, where they are checked and in the
fragment. -/
def terms (d : Read) : Option (Checked × TermSteps) :=
  match d.accepted, d.steps with
  | .ok checked, .ok r => if d.ok.get then some (checked, r) else none
  | _, _ => none

/-- The facts whose flags are `false`, by the kinds of their rules. -/
def uncovered (r : TermSteps) (flags : List Bool) : Nat × String :=
  let left := unflagged r flags
  let kinds := (left.map (·.2.1)).eraseDups
  (left.length, ", ".intercalate (kinds.map fun k => s!"{k} {left.countP (·.2.1 == k)}"))

/-- The facts whose flags are `false`, by the kinds of their rules and the tags of their
clauses. -/
def uncoveredTagged (r : TermSteps) (flags : List Bool) : Nat × String :=
  let tags := r.tags ++ List.replicate (r.facts.length - r.tags.length) none
  let left := (((r.facts.zip r.kinds).zip tags).zip flags).filterMap fun (p, b) =>
    if b then none else some p
  let keys := left.map fun ((_, (k, _)), tag) => match tag with
    | some (c, role) => s!"{k} ({c} {role})"
    | none => k
  let distinct := keys.eraseDups
  (left.length, ", ".intercalate (distinct.map fun k => s!"{k} {keys.count k}"))

/-- Whether `no_solution_of_reachedTr` applies to `certificate` where `no_solution_of_reached`
doesn't: the checker accepts it, its terms are checked and in the fragment, and its fresh
symbols are apart from the program and the query; it then trusts the facts that the check
doesn't cover (`TrustedFacts`), which it says, with how many. -/
def appliesTr (d : Read) : Option (Nat × String) :=
  match terms d with
  | none => none
  | some (checked, r) =>
    let S := sigsR r
    if !apart (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r then none
    else
      let flags := d.flags.get
      let (m, kinds) := uncoveredTagged r flags
      -- those that follow where the counterexamples are ones (`trustedFacts_of_justified`)
      let (m', kinds') := uncoveredTagged r d.just.get
      let cx := if m' < m then s!"; {m - m'} follow where the counterexamples are ones, " ++
        s!"leaving {m'} [{kinds'}]" else ""
      -- those that follow where the members of the sets satisfy the typings of their elements
      -- (`Inox.SetTypings.no_solution_of_reachedNTr`, `no_solution_of_reachedDTr`,
      -- `no_solution_of_reachedCTr`)
      let (n, sflags) := srcSetFlags checked r flags d.results
      let (ms, kindsS) := uncoveredTagged r sflags
      let st := if ms < m then s!"; {m - ms} follow {setNote n (srcCallCount checked r d.results)}, leaving {ms} [{kindsS}]" else ""
      some (m, s!"trusting {m} of {r.facts.length} facts [{kinds}]{cx}{st}{lamNote r}")

/-- Whether `Inox.TypedSolutions.no_typed_solution_tr` applies to `certificate`, read without
the hints for function values (`d`): the query has no solution whose values have the types of the
certificate's input, through the link of the input with the query, trusting the facts that
`Inox.TypedSolutions.typedCovered` doesn't cover. It says how many it trusts, by the kinds of
their rules and the tags of their clauses. -/
def appliesTyped (certificate : Logos.Sexp) (d : Read) : Option (Nat × String) :=
  match terms d, d.input with
  | some (checked, r), .ok R =>
    if !apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
    then none
    else
      let L := Inox.Joined.Link.choose certificate checked R r
      if !propsOk r (L.refinements R) then none else
      -- `typedCovered`, reading the certificate once (`reachedCoveredT_eq_cover`)
      let cover := coverT r (L.refinements R) (Inox.Joined.resultRefsOf R r L) true
        (Inox.Joined.appRefsOf R r L) [] (lamsOf r) true
      let (m, kinds) := uncoveredTagged r
        (setFlags r (Inox.SetRefs.setZs R (Inox.TypedSolutions.varsR r) L)
          (mixFlags d.cyclic.get.2 (r.facts.map cover.covers)))
      some (m, if m == 0 then "the query has no solution of the types of the input"
        else s!"trusting {m} of {r.facts.length} facts [{kinds}]")
  | _, _ => none

/-- Whether `no_input_solution` applies to `certificate`, of which Logos reads the terms `r`, how
many facts it trusts (`no_input_solution_tr`), and what to say of it. -/
def joinedAt (certificate : Logos.Sexp) (d : Read) (input : Except String Inox.Joined.InputRead)
    (heuristic : Bool := false) : Bool × Nat × String :=
  let cr := terms d
  match input, cr with
  | .ok R, some (checked, r) =>
    let L := if heuristic then Inox.Joined.Link.of R r
      else Inox.Joined.Link.choose certificate checked R r
    -- the facts that the check covers, which only the theorems of the linked input read: they
    -- are computed only where it is linked
    let flags := Thunk.mk fun _ =>
      let cover := coverT r (L.refinements R) (Inox.Joined.resultRefsOf R r L) L.fnT.isEmpty
        (Inox.Joined.appRefsOf R r L) [] [] (Inox.Joined.witFlag R r L) (Inox.Joined.typedVarsX R r L)
      mixFlags d.cyclic.get.2 (r.facts.map cover.covers)
    let apart := apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
    -- `no_input_solution` is of either reading: with the hints for function values, the
    -- functions that apply them are dispatchers (`Inox.Joined.appSigOk`, `Inox.Joined.fnTCheck`)
    let linked := Inox.Joined.linkCheck R r L && Inox.Joined.typedCheck R r L && R.funTysOk &&
      Inox.Joined.fnTCheck R r L && plainCheck r
    let unc := Thunk.mk fun _ => uncovered r flags.get
    -- the facts that also follow from the clauses of the sets of refined integers of the input
    -- (`Inox.SetRefs.no_input_solution_sets`, `Inox.SetRefs.inputTrusted_of_setsCx`), and where
    -- the counterexamples are ones if they are
    let cx := Thunk.mk fun _ => Inox.Justified.cxCheck R r L
    let zs := Inox.SetRefs.setZs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L
    if apart && linked && unc.get.1 == 0 then (true, 0, "the input has no solution")
    else
    -- `justFlags r flags`, computed once for the two checks that ask it
    let jf := Thunk.mk fun _ => justFlags r flags.get
    if apart && linked && (uncovered r jf.get).1 == 0 && cx.get then
      (true, 0, "the input has no solution, where its counterexamples are ones")
    else
    let uncS := Thunk.mk fun _ => if !(apart && linked) || zs.isEmpty then unc.get
      else uncovered r (setFlags r zs (if cx.get then jf.get else flags.get))
    if apart && linked && uncS.get.1 == 0 then
      (true, 0, "the input has no solution, where the members of its sets satisfy their refinements")
    else if R.isFalse then
      (true, 0, "the input has no solution: a constraint simplifies to false")
    else if Inox.LamInput.lamNeCheck R r then
      (true, 0, "the input has no solution: its two lambdas don't differ")
    else if Inox.LamInput.lamAppCheck R then
      (true, 0, "the input has no solution: its lambda doesn't give the value of its application")
    else if Inox.LamInput.lamAppXCheck R then
      (true, 0, "the input has no solution: the lambda its variable equals doesn't give the value of its application")
    else if Inox.LamInput.lamExtCheck R then
      (true, 0, "the input has no solution: the bodies of its lambdas decide their extensional equality against it")
    else if Inox.LamInput.lamSetMemCheck R then
      (true, 0, "the input has no solution: the bodies of its lambdas decide the membership of one in a set of the others against it")
    else if Inox.LamInput.lamCloCheck R then
      (true, 0, "the input has no solution: the outcomes of its functions decide their comparison against it")
    else if apart && linked && uncS.get.1 < unc.get.1 then
      let (n, _) := unc.get
      let (ns, kindsS) := uncS.get
      (true, ns, s!"the input has no solution, trusting {ns} of {r.facts.length} facts [{kindsS}]" ++
        s!" ({n - ns} more follow where the members of its sets satisfy their refinements)")
    else if apart && linked then
      let (n, kinds) := unc.get
      (true, n, s!"the input has no solution, trusting {n} of {r.facts.length} facts [{kinds}]")
    else if !apart then
      (false, 0, "a fresh symbol is a function of the program or a variable of the query")
    else
      let (m, kinds') := uncovered r d.flags.get
      let why := if !plainCheck r then "it has predicates"
        else if !Inox.Joined.typedCheck R r L then
          "the refinements of the fields of Logos aren't those of the input"
        else "the input isn't lowered to the query without simplifications"
      (true, m + 1, s!"the input has no solution, trusting its lowering ({why}) and {m} of " ++
        s!"{r.facts.length} facts [{kinds'}]{lamNote r}")
  | .ok R, none =>
    if R.isFalse then (true, 0, "the input has no solution: a constraint simplifies to false")
    else (false, 0, "the theorem on the terms doesn't apply")
  | .error _, none => (false, 0, "the theorem on the terms doesn't apply")
  | .error why, some _ => (false, 0, s!"the input isn't read: {why}")

/-- Whether every expression of the query is the conjunct that the constraints of the input
are lowered to (`Inox.Joined.lowerOk`), with the link of the certificate, on one of the readings
of the input: the query is then the lowering of the input, with nothing searched. -/
def loweredRead (certificate : Logos.Sexp) (d : Read) : Bool × String :=
  match terms d with
  | some (checked, r) =>
    let Qt := queryOf r.tuples (appIds r) r.query
    let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
    let atR (R : Inox.Joined.InputRead) : Nat × Nat × Nat :=
      let L := { Inox.Joined.Link.choose certificate checked R r with ur := [] }
      Qt.foldl (fun (a, b, c) q' => if Inox.Joined.lowerOk R L (Inox.Joined.lowM R r L) q' then (a + 1, b, c)
        else if Inox.Joined.litOk L (L.wkeys R) Γt Qt q' then (a, b + 1, c) else (a, b, c + 1))
        (0, 0, 0)
    let counts := [d.input, d.inputPlain.get, d.inputSets.get].filterMap fun
      | .ok R => some (atR R)
      | .error _ => none
    let checked' := [d.input, d.inputPlain.get, d.inputSets.get].any fun
      | .ok R => Inox.Joined.lowerCheck R r (Inox.Joined.Link.choose certificate checked R r)
      | .error _ => false
    if checked' && !Qt.isEmpty then (true, "the query is the lowering of the input (lowerCheck)") else
    match counts.find? (fun (a, b, _) => a + b == Qt.length) with
    | some _ => (false, "every expression of the query is a lowered constraint or a literal of " ++
        "the solver, but the rest of lowerCheck fails")
    | none => match counts.head? with
      | some (a, b, c) => (false, s!"{a} of {Qt.length} expressions of the query are lowered " ++
          s!"constraints, {b} are literals of the solver, {c} are other")
      | none => (false, "the input isn't read")
  | none => (false, "the terms aren't read")

/-- `joinedAt` of the input as it is read, or, where that trusts something, of the input read
with the steps of its simplifications as they are written, where that trusts less or doesn't
trust the lowering, or of the
input read with the kinds of sets and maps for the parameters and the results of its functions, where it
has such kinds and that trusts less, or, where that still trusts something, of the input read
with the kinds of sets related member by member, where it has sets and that trusts less, or,
where that still trusts something, of the input read with the kinds of datatypes for the instances
of datatypes with type parameters, where that changes kinds and trusts less. -/
def joinedRead (certificate : Logos.Sexp) (d : Read)
    (heuristic : Bool := false) : Bool × Nat × String :=
  let better (c best : Bool × Nat × String) := if c.1 && (!best.1 || c.2.1 < best.2.1) then c else best
  let done (best : Bool × Nat × String) := best.1 && best.2.1 == 0
  let a0 := joinedAt certificate d d.input heuristic
  let a := if a0.1 && a0.2.1 == 0 then a0 else
    let p := joinedAt certificate d d.inputPlain.get heuristic
    -- trusting the lowering is worse than trusting facts of a query that the input is linked to
    let lowers (x : Bool × Nat × String) := x.2.2.startsWith "the input has no solution, trusting its lowering"
    if p.1 && (!a0.1 || p.2.1 < a0.2.1 || (lowers a0 && !lowers p)) then p else a0
  let differs := match d.inputSets.get with
    | .ok R => R.sigs.any fun (_, ks, k) =>
      (k :: ks).any fun | .set _ | .map _ _ => true | _ => false
    | .error _ => false
  let best := if done a || !differs then a
    else better (joinedAt certificate d d.inputSets.get heuristic) a
  let msets := differs && match d.inputMsets.get with
    | .ok R => R.sigs.any fun (_, ks, k) => (k :: ks).any fun | .mset _ => true | _ => false
    | .error _ => false
  let best := if done best || !msets then best
    else better (joinedAt certificate d d.inputMsets.get heuristic) best
  -- the parameters and the results of the instances of datatypes with type parameters, of the
  -- kinds of their datatypes
  let gen := match d.inputSets.get, d.inputGen.get with
    | .ok R, .ok R' =>
      let datas (R : Inox.Joined.InputRead) := R.sigs.foldl (fun n (_, ks, k) =>
        n + ((k :: ks).filter fun | .data _ => true | _ => false).length) 0
      datas R != datas R'
    | _, _ => false
  if done best || !gen then best
  else better (joinedAt certificate d d.inputGen.get heuristic) best

/-- `joinedRead`, or, where that trusts something, `joinedAt` of the encoded input, where a solution
of the input with bags gives one of it (`Inox.BagInput.check`) and the theorem on it is
`no_input_solution_at` or `no_input_solution_atTr` (`Inox.BagInput.no_input_solution_bags`,
`Inox.BagInput.no_input_solution_bagsTr`), if that trusts less. -/
def joinedEnc (certificate : Logos.Sexp) (d : Read)
    (heuristic : Bool := false) : Bool × Nat × String :=
  let a := joinedRead certificate d heuristic
  if a.1 && a.2.1 == 0 then a else
  let encoded := Inox.Joined.encodedInput certificate
  match Inox.Joined.readInput certificate, Inox.Joined.readInput encoded false false true with
  | .ok R0, .ok Re =>
    if !Inox.BagInput.check certificate R0 Re then a else
    let e := joinedAt encoded d (.ok Re) heuristic
    let composes := e.2.2 == "the input has no solution" ||
      ("the input has no solution, trusting ".isPrefixOf e.2.2 &&
        (e.2.2.splitOn "trusting its lowering").length == 1 &&
        (e.2.2.splitOn "more follow").length == 1)
    if e.1 && composes && (!a.1 || e.2.1 < a.2.1) then
      (true, e.2.1, e.2.2 ++ ", through the encoding of its bags")
    else a
  | _, _ => a

/-- `joinedEnc` of the reading, or, where that trusts something and the terms close the typings
of the counterexamples through their unrolling, of the terms as they are without, if that trusts
no more, or doesn't trust the lowering where the other does. -/
def joined (certificate : Logos.Sexp) (d : Read)
    (heuristic : Bool := false) : Bool × Nat × String :=
  let a := joinedEnc certificate d heuristic
  if a.1 && a.2.1 == 0 then a else
  match d.plainSteps with
  | some s =>
    let b := joinedEnc certificate (d.withStepsOk s.steps.get s.ok) heuristic
    -- a reading that trusts the lowering isn't taken over one that doesn't
    let lowers (e : Bool × Nat × String) := (e.2.2.splitOn "trusting its lowering").length > 1
    if b.1 && (!a.1 || b.2.1 ≤ a.2.1 || (lowers a && !lowers b)) then b else a
  | none => a


/-- How many facts `no_solution_of_reachedTr` trusts with the reading `d`, where it applies: what
`appliesTr` counts, without what it says. -/
def trusts (d : Read) : Option Nat :=
  match terms d with
  | none => none
  | some (_, r) =>
    let S := sigsR r
    if !apart (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r then none
    else some (d.flags.get.filter (!·)).length

/-- The reading of a certificate that the reports are of: the one with tuples where it shows
more than the one without and nothing less, and the one without otherwise. `no_solution_of_reached`
applies with it where it does without, `no_solution_of_reachedTr` trusts no more facts, and, with
`input`, `no_input_solution` applies where it didn't, or trusts less. -/
def pickRead (certificate : Logos.Sexp) (remaining input : Bool) :
    Read × Option Read → Read × Option (Bool × Nat × String)
  | (d, none) => (d, none)
  | (d0, some t0) =>
    -- the choice of `no_solution_of_reached` is of the terms as they are without the typings of the
    -- counterexamples closed through their unrolling; that of the input is of the readings as
    -- `joined` checks them
    let d := d0.plain
    let t := t0.plain
    let a := (applies d remaining).1.isSome
    let a' := (applies t remaining).1.isSome
    let noWorse := (a' || !a) && match trusts d, trusts t with
      | none, _ => true
      | some m, some m' => m' ≤ m
      | some _, none => a'
    if !noWorse then (d0, none)
    else if input then
      let j := joined certificate d0
      let j' := joined certificate t0
      -- a verdict that trusts the lowering is worse than one that doesn't, whatever facts they trust
      let lowers (e : Bool × Nat × String) := (e.2.2.splitOn "trusting its lowering").length > 1
      let better (x y : Bool × Nat × String) : Bool :=
        x.1 && (!y.1 || (lowers y && !lowers x) || (lowers x == lowers y && x.2.1 < y.2.1))
      if better j' j then (t0, some j')
      else if a' && !a && !better j j' then (t0, some j') else (d0, some j)
    else if a' && !a then (t0, none) else (d0, none)

/-- `pickRead`, or, where its reading has conclusions of negated instances as source expressions
(`FnHints.negs`) and `joined` trusts less without them, or as much but not the lowering, the
reading without them. -/
def pickNegs (certificate : Logos.Sexp) (logosT : Except String (Checked × List Inox.Certify.Steps))
    (trusted remaining input : Bool)
    (p : Read × Option (Bool × Nat × String)) : Read × Option (Bool × Nat × String) :=
  let d := p.1
  match d.steps with
  | .ok r =>
    if !input || r.negs == 0 then p else
    -- the conclusions of negated instances that are source expressions may be ones that the
    -- census doesn't link with the input: the reading without them, where that trusts less
    let p' := pickRead certificate remaining input (read certificate logosT trusted false)
    let (h, k, w) := p.2.getD (joined certificate d)
    let (h', k', w') := p'.2.getD (joined certificate p'.1)
    let low (w : String) := (w.splitOn "trusting its lowering").length > 1
    if h' && (!h || k' < k || k' == k && low w && !low w') then (p'.1, some (h', k', w')) else
      (d, some (h, k, w))
  | .error _ => p

/-- The reading of a certificate that the reports on its terms are of: the one with the hints
where `no_solution_of_reached` applies with it and not without, or where neither applies and
`no_solution_of_reachedTr` trusts fewer facts with it, and the one without otherwise. -/
def pickTerms (remaining : Bool) : Read × Option Read → Read
  | (d, none) => d
  | (d, some t) =>
    let a := (applies d remaining).1.isSome
    let a' := (applies t remaining).1.isSome
    if a then d
    else if a' then t
    else
      match trusts d, trusts t with
      | some m, some m' => if m' < m then t else d
      | none, some _ => t
      | _, _ => d

def main (args : List String) : IO UInt32 := do
  let remaining := args.contains "--remaining"
  let trusted := args.contains "--trusted"
  let input := args.contains "--input"
  let compare := args.contains "--compare"
  let links := args.contains "--links"
  -- reads the datatypes of tuples as tuples whatever it shows: a diagnostic
  let tuples := args.contains "--tuples"
  -- the coverage of the facts by the rules of `Inox/Rules` (`enables`, `intended`, `sources`, …,
  -- `rulesIT`): a diagnostic, which takes about as long as the verdicts
  let rules := args.contains "--rules"
  let files := args.filter fun a => a != "--remaining" && a != "--input" && a != "--compare" && a != "--links" && a != "--tuples" &&
    a != "--trusted" && a != "--rules"
  if files.isEmpty then
    IO.eprintln "usage: inox-solution [--trusted] [--remaining] [--rules] [--input [--compare]] <file>..."
    return 2
  let mut total := 0
  let mut proved := 0
  let mut provedTr := 0
  let mut constraints := 0
  let mut encoded := 0
  let mut inputs := 0
  let mut trusting := 0
  let mut foundInputs := 0
  let mut lowered := 0
  let mut certifiedInputs := 0
  for file in files do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      total := total + 1
      let reads? := match parsed with
        | .error _ => none
        | .ok certificate =>
          let logosT := Inox.Certify.acceptTable certificate
          some (certificate, logosT, read certificate logosT trusted)
      -- the verdict on the input is `certify`'s (`Inox.Certify.certify_sound`): the choices of the
      -- readings by what the input theorems say are only made where it doesn't hold
      -- `certifyWhy certificate` (`Inox.Certify.certifyWhy_eq_P`), with the readings of the script
      -- that the reports are on
      let certified := match reads? with
        | some (certificate, logosT, _) =>
          if input then Inox.Certify.inputSolutionWhyW certificate logosT else none
        | none => none
      let choose := input && certified.isNone
      let picked? := reads?.map fun (certificate, logosT, p) => match p with
        | (_, some t) => if tuples then (t, none)
          else pickNegs certificate logosT trusted remaining choose (pickRead certificate remaining choose p)
        | p => pickNegs certificate logosT trusted remaining choose (pickRead certificate remaining choose p)
      let read? := picked?.map (·.1)
      -- the reports on the terms are of the reading that shows the most of them
      let terms? := reads?.map fun (_, _, p) => match p with
        | (_, some t) => if tuples then t else pickTerms remaining p
        | p => pickTerms remaining p
      let (r, what) := match parsed, terms? with
        | .error e, _ => (none, s!"the certificate doesn't parse: {e}")
        | .ok _, some d => applies d remaining
        | .ok _, none => (none, "")
      let ok := r.isSome
      if ok then proved := proved + 1
      IO.println s!"{if ok then "no solution" else "not shown "} {file} {n}: {what}"
      -- the Enables steps, which the rules of `Inox/Rules` mean as their calls where a cyclic fact
      -- has their target (with `--rules`)
      if let some d := if rules then terms? else none then
        if let some (_, r) := terms d then
          let cyc := cycTargets r
          let cyclic := r.facts.filter fun t => match t with
            | .Apply (.Apply (.UOp .imp) _) c => Inox.Rules.isCyc cyc c
            | _ => false
          -- shown: those that `cyclicFactB` shows where the check holds (`Read.cyclic`)
          let (check, shown) := d.cyclic.get
          IO.println (s!"  enables: check {check}, cyclic facts " ++
            s!"{cyclic.length}, shown {shown.count true}")
          -- the intended model of `Inox/Rules/Model.lean`, where every target means the calls of
          -- the instances that it starts
          let (late, unreached) := Inox.Rules.intendedFails r
          IO.println (s!"  intended: check {Inox.Rules.intendedCheck r}, " ++
            s!"{(Inox.Rules.targetsOf r.fresh).length} targets, {Inox.Rules.startedTargets r} " ++
            s!"with starts ({r.starts.length} starts), {late} with later constants, " ++
            s!"{unreached} not reached")
          -- the clauses of the instances that hold in the intended model, by their sources
          let (src, gained, lost) := Inox.Sources.sourceStats r
          IO.println (s!"  sources: {src} facts, {gained} not without the equations, " ++
            s!"{lost} only with the equations at any arguments")
          -- the instances of the axioms whose enablers imply their counterexamples' instances
          let (ax, axNew) := Inox.Sources.axiomStats r
          IO.println s!"  axioms: {ax} facts, {axNew} not by cxCovers"
          -- the clauses that the lemmas of the paths decide in the intended model
          -- (`reachedIStats`, `coveredI`, with the sources, the axioms and the paths read once)
          let src := Std.HashSet.ofList (Inox.Sources.sourceFacts r)
          -- `reachedI` and `queryI` (`reachedI_eq_P`, `queryI_eq_P`), with what they read of `r`
          -- read once
          let pI := Inox.Rules.pathsI r
          let D := dataOf r
          let S := sigsR r
          let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
          let qs := queryEv r
          let Qs := r.query.flatMap Inox.Instantiate.foralls
          let riL := r.facts.filter (Inox.Rules.reachedIP pI (Inox.Rules.callsI r) D S)
          IO.println s!"  reachedI: {riL.length} facts, {(riL.filter fun t => !src.contains t).length} not by sources"
          -- the facts that the rules theorem in the intended model leaves to trust
          let ax := Std.HashSet.ofList (Inox.Sources.axiomFacts r)
          let ri := Std.HashSet.ofList riL
          -- `enablesI`, reading the paths and the calls of all the steps once
          let p := Inox.Rules.pathsSemP (pathsOf r) (Inox.Rules.allTargets r) r.fresh
          let J := Inox.Rules.candsOf (Inox.Rules.startCands r) (Inox.Rules.allTargets r) r.fresh
          let enI := fun t => Inox.Rules.cyclicFactQ r p J (Inox.Rules.startCands r)
            (Inox.Rules.allTargets r) t
          -- `clausesI`, with the table of the clauses of the steps built once
          let qiL := r.facts.filter (Inox.Rules.queryIP pI D S Γ qs Qs)
          let qi := Std.HashSet.ofList qiL
          let cov := fun t => src.contains t || ri.contains t || enI t || qi.contains t
          let C := (Inox.Extend.extend r.base r.fresh ++ r.facts.filter cov).map __eo_to_smt ++
            Inox.Rules.guardedTrueD r ++
            exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
            substClauses r cov ++
            witClausesV r (dataOf r) (sigsR r)
              (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) true
          let ce := Inox.entailCache [] C r.baseLits
          let left := (r.facts.zip r.kinds).filter fun (t, _) =>
            !(src.contains t || ax.contains t || ri.contains t || enI t || qi.contains t ||
              ce.entailedBy (__eo_to_smt t) || guardedSubstC r.fresh ce t ||
              plainSubstC r.fresh ce t)
          let kinds := (left.map (·.2.1)).eraseDups
          let counts := kinds.map fun k => s!"{k} {left.countP (·.2.1 == k)}"
          IO.println (s!"  rulesI: {r.facts.length - left.length} of {r.facts.length} facts covered, " ++
            s!"leaving [{", ".intercalate counts}]")
          -- with the clauses of the closures of the lambdas of the query (`coveredIL`)
          let LX := Inox.Rules.lamClausesI r
          let leftL := if LX.isEmpty then left else
            let CL := C ++ LX
            let ceL := Inox.entailCache [] CL r.baseLits
            left.filter fun (t, _) =>
              !(ceL.entailedBy (__eo_to_smt t) || guardedSubstC r.fresh ceL t ||
                plainSubstC r.fresh ceL t)
          if !LX.isEmpty then
            let kindsL := (leftL.map (·.2.1)).eraseDups
            let countsL := kindsL.map fun k => s!"{k} {leftL.countP (·.2.1 == k)}"
            IO.println (s!"  rulesL: {r.facts.length - leftL.length} of {r.facts.length} facts covered, " ++
              s!"leaving [{", ".intercalate countsL}]")
          -- with typed query, N-ary/equality/completeness rules, and extra intended-model rules (`coveredITExt r [] [] true []`)
          let J := Inox.Rules.callsI r
          let r0 := fun φ => pI.unreach D S J φ || guardedEq pI.eqs J φ || pI.assumed D S J φ ||
            pI.bodyInst D S J φ || pI.bodyInst2 D S J φ
          let subR := (substituted r).filter fun q => r0 q.2
          let riIT := Std.HashSet.ofList (r.facts.filter fun t =>
            r0 (__eo_to_smt t) || subR.any (fun q => decide (q.1 = t)))
          let subQ := (substitutedE r ++ foldedE r).filter fun q =>
            decide (__eo_to_smt q.2.2 = q.2.1) && pI.instQuery D S Γ qs Qs [] true q.2.2
          let qiIT := Std.HashSet.ofList (r.facts.filter fun t =>
            pI.instQuery D S Γ qs Qs [] true t || subQ.any (fun q => decide (q.1 = t)) ||
              pI.assumedQuery D S Γ qs true (__eo_to_smt t))
          let covIT := fun t => src.contains t || riIT.contains t || enI t || qiIT.contains t
          let CIT := (Inox.Extend.extend r.base r.fresh ++ r.facts.filter covIT).map __eo_to_smt ++
            Inox.Rules.guardedTrueD r ++
            exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
            substClauses r covIT ++ witClausesV r D S Γ true ++ fieldClauses r [] true
          let ceIT := Inox.entailCache [] CIT r.baseLits
          let firstOrder := Inox.Certify.noFunSigsCheck D S
          let eqIds := Inox.Certify.eqIdsOf r
          -- what the rule recognizers read of the certificate (`Inox.Rules.ruleCtx`)
          let rk := Inox.Rules.ruleCtx r
          -- `openJunctionB` (`openJunctionWithBC`), sharing the answers of the search among the
          -- facts
          let ojI := Inox.Rules.CompleteMemo.Ix.mk' r ([] ++ Inox.Rules.baseCtx r)
          let (leftITr, _) := (r.facts.zip r.kinds).foldl (fun (acc, c) (t, k) =>
            if src.contains t || ax.contains t || riIT.contains t || enI t || qiIT.contains t ||
                ceIT.entailedBy (__eo_to_smt t) || guardedSubstC r.fresh ceIT t ||
                typedFn r.fresh pI.defs r.baseLits [] t || plainSubstC r.fresh ceIT t ||
                Inox.Rules.extraRulesBP rk r t ||
                (firstOrder && (Inox.Rules.bodyInstNIP rk [] true t || Inox.Rules.enablesEqBC rk r t))
            then (acc, c)
            else
              let (oj, c) := Inox.Rules.CompleteMemo.openJunctionWithBC r [] ojI c t
              if oj.1 || Inox.Rules.equalityIP rk eqIds t || Inox.Certify.tagI r t then (acc, c)
              else ((t, k) :: acc, c))
            ([], Inox.Rules.CompleteMemo.Cache.empty r ([] ++ Inox.Rules.baseCtx r))
          let leftIT := leftITr.reverse
          let kindsIT := (leftIT.map (·.2.1)).eraseDups
          let countsIT := kindsIT.map fun k => s!"{k} {leftIT.countP (·.2.1 == k)}"
          IO.println (s!"  rulesIT: {r.facts.length - leftIT.length} of {r.facts.length} facts covered, " ++
            s!"leaving [{", ".intercalate countsIT}]")
          -- the facts left, by their kind and the tag of their clause
          let tagName : Inox.ClauseTag → String
            | some (c, role) => s!"{c}/{role}"
            | none => "untagged"
          let tagged := (r.facts.zip (r.kinds.zip
              (r.tags ++ List.replicate (r.facts.length - r.tags.length) none))).filterMap
            fun (t, (k, tag)) =>
              if leftIT.any (·.1 == t) then some s!"{k.1} {tagName tag}" else none
          let keysTag := tagged.eraseDups
          IO.println (s!"  rulesTag: {tagged.length} left, " ++
            s!"[{", ".intercalate (keysTag.map fun k => s!"{k} {tagged.count k}")}]")
          -- with the lambda rules at the sites of the lambdas of the query (`coveredILam`), where
          -- they leave a different number of facts than `rulesL`
          let sitesL := Inox.Rules.sitesOfLams0 Γ r
          if !sitesL.isEmpty then
            let leftLam := left.filter fun (t, _) => !Inox.Rules.lamI r D S sitesL t
            if leftLam.length != leftL.length then
              let kindsLam := (leftLam.map (·.2.1)).eraseDups
              let countsLam := kindsLam.map fun k => s!"{k} {leftLam.countP (·.2.1 == k)}"
              IO.println (s!"  rulesLam: {r.facts.length - leftLam.length} of {r.facts.length} facts " ++
                s!"covered, leaving [{", ".intercalate countsLam}]")
      if !ok then
        if let some d := terms? then
          if let some (_, why) := appliesTr d then
            provedTr := provedTr + 1
            IO.println s!"  no_solution_of_reachedTr: {why}"
            -- where it trusts facts of typings, which the typed theorem may cover
            if (why.splitOn "(typing ").length > 1 || (why.splitOn "(type-").length > 1 then
              if let some (certificate, _, (d0, _)) := reads? then
                if let some (m, why') := appliesTyped certificate d0 then
                  IO.println (s!"  {if m == 0 then "no_typed_solution" else "no_typed_solution_tr"}: " ++
                    why')
      if input then
        if let (.ok certificate, some d) := (parsed, read?) then
          let c := Inox.Input.covers certificate
          -- the refinements of the fields of Logos that the typings of the query read
          -- (`Inox.AdtTypings.AdtOk`)
          if links then
            if let some (checked, r) := terms d then
              let Rf := Inox.AdtTypings.srcAdtRefs certificate checked r
              IO.println s!"  field refinements: {Rf.map fun (c, f, y, _) => (c, f, y)}"
          constraints := constraints + c.constraints
          encoded := encoded + c.covered.length
          let first := match c.first with
            | some why => s!"; of the first other, {why}"
            | none => ""
          IO.println s!"  input: {c.covered.length} of {c.constraints} constraints{first}"
          -- the verdict is `certify`'s (`Inox.Certify.certify_sound`); where it doesn't hold, what
          -- the theorems that trust something say is a diagnostic
          let (holds, k, why) := match certified with
            | some why => (true, 0, why)
            | none =>
              let (h, k, w) := match picked?.bind (·.2) with
                | some j => j
                | none => joined certificate d
              if h && k == 0 then
                (false, 0, s!"no theorem that trusts nothing applies, though the diagnostics say: {w}")
              else (h, k, w)
          if certified.isSome then certifiedInputs := certifiedInputs + 1
          if holds then inputs := inputs + 1
          if holds && k > 0 then trusting := trusting + 1
          let hasWitness := match d.logos with
            | .ok c => (Inox.Joined.readLowering certificate c).isSome
            | .error _ => false
          let witness := if hasWitness then "" else
            " (no lowering witness: the link is found by matching)"
          IO.println s!"  no_input_solution: {why}{witness}"
          let (low, lwhy) := loweredRead certificate d
          if low then lowered := lowered + 1
          IO.println s!"  lowered: {lwhy}"
          if !holds || (links && k > 0) then
            if let (.ok R, some (checked, r)) := (d.inputSets.get, terms d) then
              for line in census certificate checked R r do IO.println s!"  census: {line}"
              if links then
                let L := Inox.Joined.Link.of R r
                let M := Inox.Joined.Link.choose certificate checked R r
                IO.println s!"  found: {L.φ} {L.κ} {L.σ} {L.ρ} {L.ψ} {L.υ} {L.ω}"
                IO.println s!"  witness: {M.φ} {M.κ} {M.σ} {M.ρ} {M.ψ} {M.υ} {M.ω}"
                IO.println s!"  lambdas: {M.lm.map (·.1)} {M.lc.map fun (c, _, _, h) => (c, h)} {M.la}"
          if compare then
            let (found, _, _) := joined certificate d (heuristic := true)
            if found then foundInputs := foundInputs + 1
            if found != holds then
              IO.println s!"  no_input_solution with the link found by matching: {found}"
      (← IO.getStdout).flush
  IO.println s!"no_solution_of_reached applies to {proved} of {total} certificates"
  IO.println (s!"no_solution_of_reachedTr applies to {provedTr} of the others, trusting the " ++
    "facts that the check doesn't cover")
  if input then
    IO.println s!"covers_encoded covers {encoded} of {constraints} constraints of their inputs"
    IO.println (s!"no_input_solution applies to {inputs} of {total} certificates, " ++
      s!"of which {trusting} trust facts or the lowering")
    IO.println s!"the query is the lowering of the input for {lowered} of {total} certificates"
    IO.println s!"certify holds of {certifiedInputs} of {total} certificates (Inox.Certify.certify_sound, certify_sound_sem, certify_sound_intended, certify_sound_intended_sem)"
    if compare then
      IO.println s!"with the links found by matching, it applies to {foundInputs} of {total}"
  return if proved == total && total > 0 then 0 else 1
