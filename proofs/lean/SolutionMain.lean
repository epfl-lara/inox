/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Census
public import Inox.Certify.Sound
public import Inox.Certify.Once
public import Inox.Certify.Quick
public import Inox.Rules.BlockerConsts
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
`inox-solution <file>...` says, for each certificate of each file, whether its input has no
solution: where `Inox.Certify.certify` holds of it, the input that `Inox.Joined.readInput` reads has
no solution, given the soundness of Logos and an oracle of the semantics only
(`Inox.Certify.certify_sound`). It exits with 1 unless this holds of every certificate.

Elsewhere it says what fails, which is a diagnostic that nothing relies on: the checker refuses the
certificate, its terms or its input aren't read, its input isn't linked with its query, the intended
model of its steps isn't shown to exist, or some of its facts aren't covered. It makes the choices of
the readings of the script and of the input that `certify` makes, and reports the one that goes the
furthest, or that leaves the fewest facts. With `--remaining` it prints the clauses of these facts,
and with `--links` where the lowering of the input to the query stops (`census`).

Where functions of the input assume something about function values, it names them: the theorems take
a premise on these assumptions (`Inox.Certify.FoundedInputs`).

With `--total` it goes by `Inox.Certify.certifyTotal` (`Inox.Certify.certifyTotal_sound`), whose
classes of function values are of those with the same results, in inputs where functions are total.

It is an executable of the verification package, since these checks are defined over the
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
    let bad := r.equations.filter fun e => !eqCheckP D S e
    let why (e : Equation) :=
      let s := sigOf e
      let loose := (S.filter fun s => !s.safe).map (·.name)
      if !s.prop then (if eqCheck D S e then "may get stuck" else "is not the translation of its body")
      else if !e.refs.isEmpty then "is a predicate that checks its result"
      else if !pinfer D S false s.params (bodyOf e) then
        s!"is a predicate of another body, or of quantifiers whose bodies may get stuck (as {loose} may)"
      else "is not the translation of its proposition"
    s!"{bad.length} of {r.equations.length} defining equations are not the translations of bodies " ++
      s!"of the fragment: {bad.map fun e => s!"{(sigOf e).name} {why e}"}"
  else if !varsCheck D S Γ then "the free variables of its query are not of the fragment"
  else
    let al := appIds r
    let qs := r.query.map fun s => back r.tuples al (__eo_to_smt s)
    match qs.find? fun q => (inferQ D S Γ q).isNone && !pinfer D S true Γ q with
    | some q => s!"an expression of its query is not typed: {ppE 12 q}"
    | none => "its base clauses are not the translations of expressions of the fragment"

/-- How far a reading of a certificate goes: `stage` is the first check that fails, in the order of
`diagnose`, `left` the facts that nothing covers, where the checks before the coverage hold, and
`why` says what fails. -/
structure Report where
  stage : Nat
  left : Nat := 0
  why : String
  /-- where the input isn't linked: what the census says of its reading and of the steps that it is of -/
  census : List String := []

/-- Whether `a` goes further than `b`, or as far leaving fewer facts. -/
def Report.better (a b : Report) : Bool :=
  a.stage > b.stage || (a.stage == b.stage && a.left < b.left)

def Report.best : List Report → Option Report
  | [] => none
  | a :: as => some (as.foldl (fun best b => if b.better best then b else best) a)

/-- The first of the named checks that fails. -/
def firstFailing (checks : List (String × (Unit → Bool))) : Option String :=
  (checks.find? fun (_, b) => !b ()).map (·.1)

/-- The facts of `r` that `cov`, `mid` and `last` don't cover and that don't follow from the clauses `X` and the facts
before them (`follows`), with their kinds, the tags of their clauses and these clauses. The facts
after them may follow from them, so that these are the ones to cover. -/
def factsLeft (r : TermSteps) (X : List Smtm.SmtTerm) (cov mid last : Eo.Term → Bool) :
    List (String × Logos.Sexp) :=
  let tags := r.tags ++ List.replicate (r.facts.length - r.tags.length) none
  let (_, left) := (r.facts.zip (r.kinds.zip tags)).foldl (fun (c, left) (t, (k, clause), tag) =>
      let ok := cov t || entailedQuick (Thunk.mk fun _ => c) t || mid t ||
        follows r true (Thunk.mk fun _ => c) t || last t
      let kind := match tag with
        | some (x, role) => s!"{k} ({x} {role})"
        | none => k
      (Inox.Justified.addFact c t, if ok then left else (kind, clause) :: left))
    (clauseCache r X, [])
  left.reverse

/-- What fails of `rulesCheck R r L`, where the input `R` is linked with the query of `r`. -/
def diagnoseRules [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link)
    (remaining : Bool) : Report :=
  let clash := r.fresh.filter fun st =>
    !apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      { r with fresh := [st] }
  match firstFailing [
      ("the input is not linked with the query once the steps are arranged", fun _ => linkedCheck R r L),
      ("the assumptions of the proof are not those of its steps", fun _ => Inox.Rules.closedCheck r),
      ("a fresh symbol is a function of the program or a variable of the query: " ++
        ", ".intercalate (clash.filterMap fun st => (asConst (__eo_to_smt st.const)).map fun c => String.ofList (c.1.map Char.ofNat)), fun _ => clash.isEmpty),
      ("the intended model of the steps is not shown to exist", fun _ => Inox.Rules.intendedCheckAny r)] with
  | some why => { stage := 4, why }
  | none =>
    let left := withCovered R r L (factsLeft r)
    let kinds := left.map (·.1)
    let counts := kinds.eraseDups.map fun k => s!"{k} {kinds.count k}"
    { stage := 5, left := left.length
      why := s!"{left.length} of {r.facts.length} facts are not covered " ++
        s!"[{", ".intercalate counts}]" ++
        (if remaining then "".intercalate (left.map fun (k, clause) => s!"\n  {k}: {text clause}") else "") }

/-- The functions of the query that no equation defines whose calls may get stuck, and what fails of
`safeFree` for each. -/
def whyLoose [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) : List String :=
  let D := dataOf r
  let S := sigsR r
  ((freeSigs r).zip (Inox.Joined.freeBodies R r L)).filterMap fun (s, b) =>
    if s.safe || s.app || s.fail then none else
    let (refs, b) := splitRefs b
    some (s!"{s.name}: " ++ ", ".intercalate ([("has several meanings", !L.answers s.name),
      ("checks its result", refs.isEmpty), ("has a result of no kind", (kind D s.ret).isSome),
      (s!"is no expression of its kind: {ppE 8 b}", infer D S s.params b == kind D s.ret),
      (s!"may get stuck: {ppE 8 b}", safeB D S s.params b)].filterMap fun (w, ok) => if ok then none else some w))

/-- What fails of the arm of the input `R` with the steps `r` (`linkedWhy`), with constants of the query for the
variables that only lambdas mention where `owned` says so. -/
def diagnoseLinkedAt [Inox.Joined.ByResults] (owned : Bool) (n : Nat) (certificate : Logos.Sexp) (checked : Checked)
    (r : TermSteps) (remaining : Bool) (R : Inox.Joined.InputRead)
    (own0 : List (Inox.Semantics.Id × Inox.Semantics.Id) := [])
    (lets : List (Inox.Semantics.Id × Inox.Semantics.Expr) := [])
    (made : List (Eo.Term × Inox.Semantics.Expr) := []) : Option Report :=
  let tys := Inox.Joined.solverVarTys certificate checked R
  let named := ((Inox.Joined.readLowering certificate checked).map (·.vars)).getD []
  let lams := (Inox.Joined.madeLams certificate checked { r with query := r.query.filter (!(letLamClauses made).contains ·) }).map
    (renLams (own0.map Prod.swap))
  let late := (Inox.Joined.splitMade tys lams).2
  let R := R.addMade (letLamConstraints made ++ Inox.Joined.lateMade certificate checked r R own0 [] (Inox.Joined.splitMade tys lams).1)
  let us := Inox.Joined.solverVars tys late
  let late := Inox.Joined.lateMade certificate checked r R own0 us late
  let r := withNamed r (us.map (·.1))
  let choose (r : TermSteps) (own : List (Inox.Semantics.Id × Inox.Semantics.Id)) : Inox.Joined.Link :=
    Inox.Joined.Link.choose certificate checked
      ((R.addVars (us.map (·.1)) (us.map (·.2))).addMade late) r (own0 ++ own ++ us.map fun (w, _) => (w, w))
  let L0 := choose r []
  let own := if owned then ownConsts R r L0 named else []
  if owned && own.isEmpty then none else
  let r := if owned then withOwn r own else r
  let L0 := if owned then choose r (ownNames own) else L0
  let out := capturedOut r L0
  let r := if out.isEmpty then r else withNamed r out
  let L0 := if out.isEmpty then L0 else choose r (ownNames own)
  let ps := Inox.Joined.chooseParts R r L0
  let R := R.addParts ps
  let L0 := { L0.addParts ps with outer := n, lets := lets }
  let ws := Inox.Joined.witDiffs R r L0 tys (comparedLams R r tys late)
  let R := (R.addVarsL ws).addMade late
  let L := L0.addWits ws
  let r := oneEach r
  let r0 := r
  let r := markSafe R r L
  if !sourceCheck r then some { stage := 1, left := (whyLoose R r L).length, why := s!"outside the fragment: {whySource r}{
    match whyLoose R r L with | [] => "" | ws => "\n  " ++ "\n  ".intercalate ws}" } else
  (match firstFailing [
      ("the bodies of functions with lambdas don't type check generically", fun _ =>
        Inox.Joined.genericB R),
      ("the types of its function variables are not read", fun _ => R.funTysOk),
      ("a predicate quantifies over refined values, or a proposition of the query is not read",
        fun _ => predsCheckP (Inox.Joined.linkQuants R r L) r),
      ("the input is not linked with the query", fun _ => Inox.Joined.linkCheck R r L),
      ("the refinements of the fields of Logos are not those of the input", fun _ =>
        Inox.Joined.typedCheck R r L),
      ("lambdas that the query names, or lifts to functions, are not read as those of the input", fun _ =>
        Inox.Joined.fnTCheck R r L),
      ("the relation of results doesn't speak of the types of its function values", fun _ =>
        Inox.Joined.perLinkOk R L)] with
    | some why =>
      -- of the readings that aren't linked, the report is on the one that types the most variables of the query
      some { stage := 3, left := varsLeft R r L, why
             census := s!"result checks: {checked.resultChecks.map fun (f, _, cs) => (f, cs.length)}, read for {
               (r.equations.filter (!·.refs.isEmpty)).length} equations" ::
               ((linkParts R r L).filter (!·.2)).map (s!"fails: {·.1}") ++
               census certificate checked R r (own0 ++ ownNames own) lets }
    | none => Report.best ((choicesOf R r0 L).map fun r' => diagnoseRules R r' L remaining))

/-- What fails of the arm of the input `R` with the steps `r` (`linkedWhy`), of the link that goes further. -/
def diagnoseLinked [Inox.Joined.ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) (own : List (Inox.Semantics.Id × Inox.Semantics.Id) := [])
    (lets : List (Inox.Semantics.Id × Inox.Semantics.Expr) := [])
    (made : List (Eo.Term × Inox.Semantics.Expr) := []) : Option Report :=
  Report.best ([false, true].filterMap fun owned =>
    diagnoseLinkedAt owned n certificate checked r remaining R own lets made)

/-- What fails of the arm of the input `R` where variables name some of its lambdas (`namedWhy`). -/
def diagnoseNamed [Inox.Joined.ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) : Option Report :=
  match Inox.Joined.chooseNamed R (Inox.Joined.Link.choose certificate checked R r) with
  | [] => none
  | ds => if Inox.Joined.namedsCheck R ds then
      diagnoseLinked R.vars.length certificate checked r remaining (R.nameLams ds)
    else none

/-- What fails of the arm of the input `R` where variables stand for the lets that its lambdas capture (`letsWhy`). -/
def diagnoseLets [Inox.Joined.ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) : Option Report :=
  match letsOf R with
  | [] => none
  | lets =>
    let r := withVars r (varConsts certificate checked)
    let ds := chooseLets (fun R r own => Inox.Joined.Link.choose certificate checked R r own) R r lets
    let ls := ds.lets.map (·.d)
    if !ls.isEmpty && Inox.Joined.nameLetsCheck R ls then
      diagnoseLinked R.vars.length certificate checked (withLets r ds) remaining (R.nameLets ls) ds.own
        (Inox.Joined.fnLets ls) ds.lams
    else none

/-- What fails of the arms of the terms `t` that Logos reads from the certificate (`termsWhy`). -/
def diagnoseTerms [Inox.Joined.ByResults] (certificate : Logos.Sexp) (checked : Checked) (remaining : Bool)
    (t : Except String TermSteps) : Report :=
  match t with
  | .error why => { stage := 0, why := s!"on terms: {why}" }
  | .ok r =>
    let r' := withoutRefl r
    let r := if r'.query.length == r.query.length then r else withVars r' (varConsts certificate checked)
    match Inox.Joined.readInputKinds certificate with
    | .error why => { stage := 2, why := s!"the input isn't read: {why}" }
    | .ok (R0, sigsAt, plain) =>
      let encoded := Inox.Joined.encodedInput certificate
      let bags := (encodedReadings certificate).flatMap fun Re => if Inox.BagInput.check certificate R0 Re then
          (diagnoseLinked 0 encoded checked r remaining Re).toList
        else
          let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
          match Inox.BagInput.varsOf certificate R0 Re with
          | some (L, C) =>
            match ((Inox.BagInput.admChecks L C R0 Re).filter (!·.2)).map (·.1) with
            | [] => (diagnoseLinked 0 encoded checked r remaining Re).toList
            | why => [{ stage := 2, why := s!"the input isn't encoded as the checker covers: {"; ".intercalate why}" }]
          | none => []
      let trusts := if r.trusted.isEmpty then "" else
        s!", trusting {r.trusted.length} steps of the proof"
      let Rs := withTermLets (opReadings certificate (inputReadings R0 sigsAt plain))
      match Report.best ((Rs.filterMap fun R => diagnoseLinked R.vars.length certificate checked r remaining R) ++
          Rs.filterMap (diagnoseLets certificate checked r remaining) ++
          Rs.filterMap (diagnoseNamed certificate checked r remaining) ++ bags) with
      | some d => { d with why := d.why ++ trusts }
      | none => { stage := 2, why := "the input isn't read" }

/-- What fails of `certify certificate`, of the reading that goes the furthest. -/
def diagnose [Inox.Joined.ByResults] (certificate : Logos.Sexp) (acc : Except String (Checked × List Steps))
    (remaining : Bool) : Report :=
  let refused := match acc with
    | .ok _ => ""
    | .error why => s!"the checker doesn't accept it: {(why.splitOn "\n").headD why}"
  let acc := match acc with
    | .ok a => some a
    | .error _ => match acceptTrusting true certificate with
      | .ok checked => some (checked, tableOf certificate checked (parsed checked))
      | .error _ => none
  match acc with
  | none => { stage := 0, why := refused }
  | some (checked, ss) =>
    let terms := ss.flatMap fun s =>
      let of (b f : Reading) := match b.steps.get with
        | .ok r => if r.foldable then [b, f] else [b]
        | .error _ => [b]
      of s.base s.fold ++ match s.base.steps.get with
        | .ok r => if r.negs == 0 then [] else of s.nbase s.nfold
        | .error _ => []
    match Report.best (terms.map fun t => diagnoseTerms certificate checked remaining t.steps.get) with
    | some d => { d with why := if refused.isEmpty then d.why else s!"{refused}; {d.why}" }
    | none => { stage := 0, why := refused }

/-- The functions of the input of `certificate` that assume something about function values, for which the theorems of
the certificates take a premise on these assumptions (`Inox.Certify.FoundedInputs`). -/
def assuming (certificate : Logos.Sexp) : List String :=
  match Inox.Joined.readInput certificate with
  | .error _ => []
  | .ok R => R.funs.filterMap fun
    | .FunDef f _ _ _ _ b =>
      if Inox.Joined.allAsmE (fun p =>
          let F := Inox.Joined.fixedP R.ctors R.sorts R.funs p
          (Inox.Joined.fvE p).all fun z => F.contains z) b then none
      else some s!"{f}"

def main (args : List String) : IO UInt32 := do
  let remaining := args.contains "--remaining"
  let links := args.contains "--links"
  let byResults := args.contains "--total"
  let blockers := args.contains "--blockers"
  let files := args.filter fun a => a != "--remaining" && a != "--links" && a != "--total" && a != "--blockers"
  if files.isEmpty then
    IO.eprintln "usage: inox-solution [--remaining] [--links] [--total] [--blockers] <file>..."
    return 2
  let mut total := 0
  let mut proved := 0
  for file in files do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      total := total + 1
      match parsed with
      | .error e => IO.println s!"not shown {file} {n}: the certificate doesn't parse: {e}"
      | .ok certificate =>
        -- whether `certify certificate` (`Inox.Certify.isSome_certifyFirst`), or `certifyWhyTotal certificate`
        -- (`Inox.Certify.certifyWhyTotal_eq_P`), whose readings of the script the report is on
        let certificates := acceptedOf certificate
        -- the constants of the blockers of the steps that come before none of them
        -- (`Inox.Rules.blockerConstsB`), of each reading of the steps
        if blockers then
          for (_, acc) in certificates do
            if let .ok (_, ss) := acc.get then
              for s in ss do
                if let .ok r := s.base.steps.get then
                  let ms := Inox.Rules.blockerMisses r
                  let ens := r.fresh.countP fun st => st matches .enables ..
                  IO.println s!"blockers {file} {n}: {ens} targets, {if ms.isEmpty then "all before" else s!"before none: {", ".intercalate ms}"}"
        match if byResults then certificates.findSome? fun (certificate, acc) => solutionWhyWithW true certificate acc
            else certifyFirst certificate certificates with
        | some why =>
          proved := proved + 1
          IO.println s!"no solution {file} {n}: {why}"
          match assuming certificate with
          | [] => pure ()
          | fs => IO.println s!"  where what these functions assume about function values is well-founded: {", ".intercalate fs}"
        | none =>
          -- the last one has the script as it is, which may be the only one that the checker accepts
          for (certificate, acc) in ((certificates.filter fun (_, acc) => acc.get matches .ok _) ++ certificates).take 1 do
            let _ : Inox.Joined.ByResults := ⟨byResults, fullsOf byResults certificate, loosesOf byResults certificate⟩
            let d := diagnose certificate acc.get remaining
            IO.println s!"not shown {file} {n}: {d.why}"
            if links then
              for line in d.census do IO.println s!"  census: {line}"
      (← IO.getStdout).flush
  IO.println (s!"certify holds of {proved} of {total} certificates " ++
    (if byResults then "(Inox.Certify.certifyTotal_sound)" else
      "(Inox.Certify.certify_sound, certify_sound_sem, certify_sound_intended, certify_sound_intended_sem)"))
  return if proved == total && total > 0 then 0 else 1
