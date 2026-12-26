/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox

@[expose] public section


/-!
`inox-check <file>...` checks the certificates of each file, such as what Inox prints for an
input with `get-proof` commands, and has Logos check their proofs. With `--rules`, it checks the
rules only. With `--terms`, it also checks the rules on the terms that Logos reads
(`Inox/RuleSteps.lean`): each rule that introduces a fresh symbol does, and every assumption of the
proof is a clause of a rule. With `--remaining`, it checks them on terms too and prints the facts
that neither an unfolding nor an instance covers, and the definitions of local symbols left out.
It refuses a proof with trusted steps unless run with `--trusted`: the theorems then take what they
conclude as a hypothesis (`TermSteps.TrustedHold`). It exits with 1 unless it accepts every
certificate.
-/

open Inox
open Logos (Sexp)

/-- `inox-check --meanings <file>...`: compares the meaning that each typing marker of the
templates has with the unfolding of its type (`Inox.TypingMeaning.meaningCheck`), and prints the
counts by kind of type and mode, and the markers whose meanings differ. -/
def meanings (files : List String) : IO UInt32 := do
  let mut counts : Std.HashMap (String × Bool) Nat := {}
  let mut differ : Array String := #[]
  for file in files do
    for parsed in certificates (← IO.FS.readFile file) do
      if let .ok certificate := parsed then
        for o in TypingMeaning.meaningCheck certificate do
          counts := counts.insert (o.key, o.ok) (counts.getD (o.key, o.ok) 0 + 1)
          if !o.ok then
            differ := differ.push (s!"{file}: {text o.marker}\n  meaning  {text (TypingMeaning.normMeaning o.meaning)}" ++
              s!"\n  expected {(o.expected.map text).getD "none"}")
  let keys := counts.toList.map (·.1) |>.map (·.1) |>.eraseDups |>.mergeSort (· ≤ ·)
  let mut same := 0
  let mut total := 0
  for k in keys do
    let ok := counts.getD (k, true) 0
    let bad := counts.getD (k, false) 0
    same := same + ok
    total := total + ok + bad
    IO.println s!"{k}: {ok} of {ok + bad}"
  for d in differ do IO.println d
  IO.println s!"{same} of {total} typing meanings are the unfoldings of their types"
  return 0

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--meanings" then return ← meanings args.tail
  let trusted := args.contains "--trusted"
  let args := args.filter (· != "--trusted")
  let (rulesOnly, terms, files) := match args with
    | "--rules" :: files => (true, false, files)
    | "--terms" :: files => (false, true, files)
    | "--remaining" :: files => (false, true, files)
    | files => (false, false, files)
  if files.isEmpty then
    IO.eprintln "usage: inox-check [--trusted] [--rules | --terms | --remaining] <file>...\n       inox-check --meanings <file>..."
    return 2
  let mut failed := false
  let mut total := 0
  for file in files do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      total := total + 1
      let result : Check Checked := match parsed with
        | .error e => .error s!"the certificate doesn't parse: {e}"
        | .ok certificate =>
          match (if rulesOnly then check certificate else accept certificate) with
          | .ok c =>
            if !trusted && c.trustedSteps != 0 then
              .error s!"the proof has {c.trustedSteps} trusted steps, which the checker trusts only with --trusted"
            else .ok c
          | .error e => .error e
      let result : Check (Checked × String) := match result with
        | .error e => .error e
        | .ok c =>
          if !terms then .ok (c, "") else
          match termSteps c with
          | .error e => .error s!"on terms: {e}"
          | .ok r =>
            if r.check then
              .ok (c, s!", on terms {r.fresh.length} fresh-symbol steps, {r.facts.length} facts, " ++
                s!"{r.derived.length} derived clauses, {r.base.length} base clauses, " ++
                s!"{r.equations.length} defining equations, {r.coverage c}" ++
                (if r.keeps then "" else " (but a fresh symbol is in an equation)"))
            else .error s!"on terms: {r.why}"
      match result with
      | .ok (c, onTerms) =>
        if args.head? == some "--remaining" then
          if let .ok r := termSteps c then
            for (k, s) in r.remaining do IO.println s!"  {k}: {text s}"
            let ctx := Std.HashSet.ofList (Extend.extend r.base r.fresh)
            for d in r.instances.flatMap (·.1) do
              if !ctx.contains d then IO.println s!"  dropped definition: {repr d}"
        IO.println (s!"ok   {file} {n}: {c.asserts} asserts, {c.rules} rules, " ++
          s!"{c.instances} instances, {c.templates} templates{onTerms}" ++
          (if c.trustedSteps == 0 then "" else s!", trusting {c.trustedSteps} steps of the proof") ++
          (if c.opaqueTrusted == 0 then "" else
            s!", {c.opaqueTrusted} trusted steps about what Logos doesn't read as facts"))
      | .error why =>
        failed := true
        IO.println s!"FAIL {file} {n}: {why}"
    (← IO.getStdout).flush
  IO.println s!"{total} certificates, {if failed then "not all of which hold" else "which all hold"}"
  return if failed || total == 0 then 1 else 0
