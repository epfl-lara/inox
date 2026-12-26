/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Check
public import Inox.QuotPremises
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
# What the input gives of the sorts with an equality of a coverage

`Coverage.QuotOk` is `Inox.Encoded.QuotPremises` at the stages of the elements of bags of the
coverage that `base_of` takes: those of the coverage without the predicates of refined types
(`Coverage.plain`), with the elements of the types of the coverage. Where the coverage names no sort
with an equality (`CSig.eqs`), there is nothing to supply (`Coverage.QuotOk.ofEmpty`). Where the check
holds, its sorts with an equality are quotients by decided formulas (`Inox.Encoded.quotsCheck`), which give
it (`Coverage.QuotOk.ofCheck`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- What the input gives of the sorts with an equality of the coverage `C` (`QuotPremises`), at the
stages of `base_of`, with `V s` the values of the sort `s` in the input. -/
def _root_.Inox.Input.Coverage.QuotOk (O : Oracle) (C : Coverage) (R0 Re : InputRead)
    (V : Id → Value → Prop) : Prop :=
  QuotPremises O R0.program Re.program C.names (elemTy C.elems) C.plain.sig.sig
    (elemKindAt C.plain.sig) V

/-- A coverage without sorts with an equality needs nothing of the input. -/
theorem _root_.Inox.Input.Coverage.QuotOk.ofEmpty {O : Oracle} {C : Coverage} {R0 Re : InputRead}
    {V : Id → Value → Prop} (h : C.sig.eqs = []) : C.QuotOk O R0 Re V :=
  QuotPremises.ofNone fun s => by
    show C.sig.eqs.lookup s = none
    rw [h]
    rfl

/-- A checked coverage has what its sorts with an equality need of the input: they are quotients by
decided formulas. -/
theorem _root_.Inox.Input.Coverage.QuotOk.ofCheck {O : Oracle} (hO : O.Sound) {L : BagLink} {C : Coverage}
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) :
    C.QuotOk O R0 Re (QuotV O Re.program C.names (elemTy C.elems) C.plain.sig.sig) := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [programsCheck, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq, -⟩, -⟩, -⟩, hc0⟩, hce⟩, -⟩, -⟩, -⟩ := hsig
  exact quotPremises_of_shapes hO.toSoundRest (quotsCheck_sound hq) (ctors_of hc0) (ctors_of hce)

end Inox.BagInput
