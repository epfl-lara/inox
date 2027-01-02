/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.InterpLamsEnc
public import Inox.BagInput.InterpLamListedOf
public import Inox.BagInput.QuantInterpsOf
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

/-!
# What the arms of inputs with bags ask of the interpretations

`QuantInterpsOk` gathers what the theorem for inputs whose bags the encoders made datatypes asks of the
interpretations `is` of the uninterpreted functions, in place of pure bodies (`InterpsPure`). The bodies may have
quantifiers, where:

- their lambdas declare their types, and the bodies that aren't pure read only their parameters (`InterpsWf`);
- those that aren't pure have no lambdas, the encoder of the coverage takes them (`InterpsQuantOk`), they are built
  of quantifiers and propositions over pure leaves (`InterpsQSkel`), their parameters are of declared types
  (`InterpsClosedQ`), and they are the interpretations that the input looks up for the uninterpreted functions of
  the coverage (`InterpsCovered`);
- no interpretation mentions type parameters (`InterpsNoTPs`), and the program with them has none free
  (`closedCheck`);
- the interpretations of the functions whose results the guarded program guards are pure (`guarded`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- What the arms of inputs with bags ask of the interpretations `is` of the input `R0`, with the encoded input
`Re` of the coverage `C`. -/
structure QuantInterpsOk (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop where
  wf : InterpsWf ({ R0 with interps := is } : InputRead).program
  quant : InterpsQuantOk C { R0 with interps := is }
  qskel : InterpsQSkel { R0 with interps := is }
  closedQ : InterpsClosedQ { R0 with interps := is }
  covered : InterpsCovered C { R0 with interps := is }
  ground : InterpsNoTPs is
  closed : TypeOfSubst.closedCheck ({ R0 with interps := is } : InputRead).program = true
  guarded : ∀ f, guardCheck C { R0 with interps := is } (withInterps C { R0 with interps := is } Re) f = true →
    pure_expr R0.sorts (inBody { R0 with interps := is } f) = true

/-- **The input of a certificate that `varsOf` and `admCheck` accept has no solution, whatever its interpretations
are where they are typed, of the declared types, and as `QuantInterpsOk` asks, where the encoded input has none**
for typed interpretations of its uninterpreted functions, under the oracles that admit every function that
evaluation makes. -/
theorem no_solution_of_admCheckQI {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is }) (hq : QuantInterpsOk C R0 Re is)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hGd : GuardsOk C { R0 with interps := is } Re)
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Respects → O1.ExtCoherent → (∀ Q, O1.TypingWF Q) →
      KeepsAdmitted O1 (withInterps C { R0 with interps := is } Re).program →
      InputRead.InterpsTyped O1 (refinedIn C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)) →
      InputRead.SigsFit (withInterps C { R0 with interps := is } Re) → (exactFns C = [] → ∀ Q, O1.NoOpaque Q) →
      (exactFns C ≠ [] → O1.AdmitsLams (withInterps C { R0 with interps := is } Re).program
        (admEntries C R0 (withMerges C Re) ++ (withMerges C Re).constEntries) ∧
        O1.TypesLams (withInterps C { R0 with interps := is } Re).program (typedEnc C R0 Re)) →
        ∀ vs, ¬ InputSolution O1 (withInterps C { R0 with interps := is } Re) vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs :=
  have hX := quantInterps_of_varsOf hO h is hid hq.wf hq.quant hq.qskel hq.closedQ hq.covered hq.guarded hit hq.closed
    hq.ground
  no_solution_of_admCheckQ hO hR hE hTA hTW hLL h hK is hid hq.wf hq.quant hq.qskel hX.2 hq.guarded hX.1 hfit hit hGd
    hno

end Inox.BagInput
