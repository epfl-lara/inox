/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Functions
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
# What the oracle of the encoded input admits outside of the types of its tables

`varOracle` admits the encodings of functions at the types of `exactFns`, and no closure at the types whose values may
hold such functions (`ExactAt`). Elsewhere it admits what `O` does, such as at the instances of the types of
uninterpreted functions with type parameters past `top C`, where these hold no such functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}

/-- Outside of `ExactAt`, at the types that values have, `varOracle` admits in the encoded input what `O` does. -/
theorem varOracle_admits_out {t : Ty} (hx : ¬ ExactAt Re.program C.names (exactSet C R0) t)
    (ht : ∀ ps U, t ≠ .PiType ps U) (f' : Value) :
    (varOracle O C R0 Re Ls).admits Re.program t f' = O.admits Re.program t f' := by
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) (exactSet C R0) Re.program t f' = _
  unfold encAdmits
  split
  · next h => exact absurd (.inl h.2) hx
  · split
    · next h => exact absurd (.inr h.2) hx
    · exact tagAdmits_eq ht

/-- **`varOracle` admits in the encoded input what is admissible outside of `ExactAt`**, where `O` admits every
closure there. -/
theorem varOracle_admitted_out (hTWF : O.AdmitsAll Re.program) {t : Ty}
    (hx : ¬ ExactAt Re.program C.names (exactSet C R0) (erase t)) (ht : ∀ ps U, erase t ≠ .PiType ps U) {f' : Value}
    (hf : ∃ ps b e, f' = .ClosureV ps b e)
    (hc : admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program) t f' = true) :
    admitted (varOracle O C R0 Re Ls) Re.program t f' = true := by
  obtain ⟨ps, b, e, rfl⟩ := hf
  unfold admitted
  simp only [hc, Bool.true_and, Bool.or_eq_true]
  refine .inr ?_
  rw [varOracle_admits_out hx ht]
  exact hTWF _ _

/-- **The `adm` of `FnPairEnc` at any type of functions**, where `exactFns C` is empty: `varOracle` admits what `O`
does, every closure. -/
theorem varOracle_adm_nil (hO1 : (varOracle O C R0 Re Ls).Sound) (hTWF : O.AdmitsAll Re.program)
    (hng : hasGenUnints R0 = false) (hx : exactFns C = []) {t : Ty} {ks : List Kind} {k : Kind} {f f' : Value}
    (hr : RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.fn ks k) f f')
    (hc : admissible (varOracle O C R0 Re Ls) Re.program ((varOracle O C R0 Re Ls).lambdas Re.program) t f' = true) :
    admitted (varOracle O C R0 Re Ls) Re.program t f' = true := by
  obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
  unfold admitted
  simp only [hc, Bool.true_and, Bool.or_eq_true]
  refine .inr ?_
  rw [varOracle_admits hng hx]
  exact hTWF _ _

end

end Inox.BagInput
