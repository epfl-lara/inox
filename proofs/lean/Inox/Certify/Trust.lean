/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.MapLaws
public import Inox.Entailed
public import Inox.RuleSteps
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
# Trusted steps that hold

A step of the proof of the rule `trust` concludes what cvc5 has no rule for. Logos takes it as an
assumption, and the theorems as a hypothesis (`TermSteps.TrustedHold`). `trustOk` decides this
hypothesis where what each of these steps concludes holds in every model by the entailment that the
rules use (`entailedBy`), from the laws of the sets and maps that it mentions (`allLaws`). A step
with premises trusts that they imply its conclusion (`trustPremises`).
-/

namespace Inox.Certify

open Inox.Extend Inox.Fresh

/-- Whether what each of the trusted steps concludes holds in every model. -/
def trustOk (r : TermSteps) : Bool :=
  r.trusted.all fun t => 
    let φ := __eo_to_smt t
    Inox.entailedBy [] (allLaws (subterms φ)) [] φ

/-- What the trusted steps that `trustOk` accepts conclude holds in every model. -/
theorem trustOk_sound (hty : LogosTyping) {r : TermSteps} (h : trustOk r = true) :
    r.TrustedHold := fun t ht _ hwf =>
  Inox.entailedBy_sound hty (eqs := []) (fun _ he => by cases he) hwf
    (allLaws_hold hty hwf _) (fun _ hp => by cases hp) (List.all_eq_true.mp h t ht)

end Inox.Certify
