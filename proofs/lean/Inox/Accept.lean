/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Checker
public import Cpc.Api
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
What the checker accepts: a certificate whose rules account for its script (`Inox.check`), and
whose proof Logos finds correct. `Inox/Correct.lean` states what that gives.
-/

namespace Inox

open Logos (Sexp)

/-- The certificates of `content`: the s-expressions that start a line with `(inox-certificate`,
since Inox prints other lines there too. -/
def certificates (content : String) : List (Except String Sexp) :=
  let rec go : List String → List (Except String Sexp)
    | [] => []
    | line :: rest =>
      if line.startsWith "(inox-certificate" then
        (Sexp.Parser.sexp.run ("\n".intercalate (line :: rest))) :: go rest
      else go rest
  go (content.splitOn "\n")

/-- Why Logos doesn't find a proof correct. -/
def refusal : Except String Eo.Verdict → String
  | .ok .correct => "correct"
  | .ok .incorrect => "Logos doesn't accept the proof"
  | .ok .incomplete => "Logos accepts the proof, which is outside of what its correctness theorem covers"
  | .error e => s!"Logos can't read the proof: {e}"

/-- Checks `certificate` and has Logos check its proof. -/
def accept (certificate : Sexp) : Check Checked :=
  match check certificate with
  | .error why => .error why
  | .ok checked =>
    match Eo.logos_check_proof checked.proof with
    | .ok .correct => .ok checked
    | other => .error (refusal other)

/-- `accept`, where a proof with trusted steps is refused unless `trusted`: the theorems about it
then take as a hypothesis that what they conclude holds (`TermSteps.TrustedHold`). Those about the
symbols that stand for what Logos doesn't read are facts, which the theorems take as hypotheses
anyway, and are not refused. -/
def acceptTrusting (trusted : Bool) (certificate : Sexp) : Check Checked :=
  match accept certificate with
  | .ok checked =>
    if !trusted && checked.trustedSteps != 0 then
      .error s!"the proof has {checked.trustedSteps} trusted steps, which the checker trusts only with --trusted"
    else .ok checked
  | .error why => .error why

end Inox
