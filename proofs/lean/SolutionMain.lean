/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Census
import Inox.Certify.Sound
import Inox.Certify.Once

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
    s!"{(r.equations.filter fun e => !eqCheckP D S e).length} of {r.equations.length} defining " ++
      "equations are not the translations of bodies of the fragment"
  else if !varsCheck D S Γ then "the free variables of its query are not of the fragment"
  else
    let al := appIds r
    let qs := r.query.map fun s => back r.tuples al (__eo_to_smt s)
    match qs.find? fun q => (inferQ D S Γ q).isNone with
    | some q => s!"an expression of its query is not typed: {ppE 12 q}"
    | none => "its base clauses are not the translations of expressions of the fragment"

/-- How far a reading of a certificate goes: `stage` is the first check that fails, in the order of
`diagnose`, `left` the facts that nothing covers, where the checks before the coverage hold, and
`why` says what fails. -/
structure Report where
  stage : Nat
  left : Nat := 0
  why : String
  /-- the reading of the input and the steps that it is of, for the census -/
  at? : Option (Logos.Sexp × Checked × Inox.Joined.InputRead × TermSteps) := none

/-- Whether `a` goes further than `b`, or as far leaving fewer facts. -/
def Report.better (a b : Report) : Bool :=
  a.stage > b.stage || (a.stage == b.stage && a.left < b.left)

def Report.best : List Report → Option Report
  | [] => none
  | a :: as => some (as.foldl (fun best b => if b.better best then b else best) a)

/-- The first of the named checks that fails. -/
def firstFailing (checks : List (String × (Unit → Bool))) : Option String :=
  (checks.find? fun (_, b) => !b ()).map (·.1)

/-- The facts of `r` that `cov` doesn't cover and that don't follow from the facts before them
(`follows`), with their kinds, the tags of their clauses and these clauses. The facts after them may follow from them,
so that these are the ones to cover. -/
def factsLeft (r : TermSteps) (zs : List Inox.SetTypings.NRef) (cov : Eo.Term → Bool) :
    List (String × Logos.Sexp) :=
  let tags := r.tags ++ List.replicate (r.facts.length - r.tags.length) none
  let (_, _, left) := (r.facts.zip (r.kinds.zip tags)).foldl (fun (c, P, left) (t, (k, clause), tag) =>
      let ok := cov t || follows r true zs (Thunk.mk fun _ => c) P t
      let kind := match tag with
        | some (x, role) => s!"{k} ({x} {role})"
        | none => k
      (Inox.Justified.addFact c t, P ++ [t], if ok then left else (kind, clause) :: left))
    (Inox.Justified.baseCache r, [], [])
  left.reverse

/-- What fails of `rulesCheck R r L`, where the input `R` is linked with the query of `r`. -/
def diagnoseRules (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link)
    (remaining : Bool) : Report :=
  match firstFailing [
      ("the input is not linked with the query once the steps are arranged", fun _ => linkedCheck R r L),
      ("the assumptions of the proof are not those of its steps", fun _ => Inox.Rules.closedCheck r),
      ("a fresh symbol is a function of the program or a variable of the query", fun _ =>
        apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r),
      ("the intended model of the steps is not shown to exist", fun _ => Inox.Rules.intendedCheck r)] with
  | some why => { stage := 4, why }
  | none =>
    let left := withCovered R r L (factsLeft r (setRefsOf R r L))
    let kinds := left.map (·.1)
    let counts := kinds.eraseDups.map fun k => s!"{k} {kinds.count k}"
    { stage := 5, left := left.length
      why := s!"{left.length} of {r.facts.length} facts are not covered " ++
        s!"[{", ".intercalate counts}]" ++
        (if remaining then "".intercalate (left.map fun (k, clause) => s!"\n  {k}: {text clause}") else "") }

/-- What fails of the arm of the input `R` with the steps `r` (`linkedWhy`). -/
def diagnoseLinked (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) : Option Report :=
  let L := Inox.Joined.Link.choose certificate checked R r
  (match firstFailing [
      ("the types of its function variables are not read", fun _ => R.funTysOk),
      ("the query has predicates", fun _ => plainCheck r),
      ("the input is not linked with the query", fun _ => Inox.Joined.linkCheck R r L),
      ("the refinements of the fields of Logos are not those of the input", fun _ =>
        Inox.Joined.typedCheck R r L),
      ("results of functions applied to function values have refinements", fun _ =>
        Inox.Joined.fnTCheck R r L)] with
    | some why => some { stage := 3, why, at? := some (certificate, checked, R, r) }
    | none => Report.best ((choicesOf R r L).map fun r' => diagnoseRules R r' L remaining))

/-- What fails of the arms of the terms `t` that Logos reads from the certificate (`termsWhy`). -/
def diagnoseTerms (certificate : Logos.Sexp) (checked : Checked) (remaining : Bool)
    (t : Except String TermSteps) : Report :=
  match t with
  | .error why => { stage := 0, why := s!"on terms: {why}" }
  | .ok r =>
    if !sourceCheck r then { stage := 1, why := s!"outside the fragment: {whySource r}" } else
    match Inox.Joined.readInputKinds certificate with
    | .error why => { stage := 2, why := s!"the input isn't read: {why}" }
    | .ok (R0, sigsAt, plain) =>
      let encoded := Inox.Joined.encodedInput certificate
      let bags := match Inox.Joined.readInput encoded false false true with
        | .ok Re => if Inox.BagInput.check certificate R0 Re then
            (diagnoseLinked encoded checked r remaining Re).toList
          else []
        | .error _ => []
      let trusts := if r.trusted.isEmpty then "" else
        s!", trusting {r.trusted.length} steps of the proof"
      match Report.best ((inputReadings R0 sigsAt plain).filterMap
          (diagnoseLinked certificate checked r remaining) ++ bags) with
      | some d => { d with why := d.why ++ trusts }
      | none => { stage := 2, why := "the input isn't read" }

/-- What fails of `certify certificate`, of the reading that goes the furthest. -/
def diagnose (certificate : Logos.Sexp) (acc : Except String (Checked × List Steps))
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

def main (args : List String) : IO UInt32 := do
  let remaining := args.contains "--remaining"
  let links := args.contains "--links"
  let files := args.filter fun a => a != "--remaining" && a != "--links"
  if files.isEmpty then
    IO.eprintln "usage: inox-solution [--remaining] [--links] <file>..."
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
        -- `certifyWhy certificate` (`Inox.Certify.certifyWhy_eq_P`), whose readings of the script
        -- the report is on
        let acc := acceptTable certificate
        match inputSolutionWhyW certificate acc with
        | some why =>
          proved := proved + 1
          IO.println s!"no solution {file} {n}: {why}"
        | none =>
          let d := diagnose certificate acc remaining
          IO.println s!"not shown {file} {n}: {d.why}"
          if links then
            if let some (c, checked, R, r) := d.at? then
              for line in census c checked R r do IO.println s!"  census: {line}"
      (← IO.getStdout).flush
  IO.println (s!"certify holds of {proved} of {total} certificates " ++
    "(Inox.Certify.certify_sound, certify_sound_sem, certify_sound_intended, certify_sound_intended_sem)")
  return if proved == total && total > 0 then 0 else 1
