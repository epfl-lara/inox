/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.IntendedClass

/-!
# The theorem of the input with the oracle of the semantics

`no_input_solution` holds of any oracle that answers as the semantics defines (`O.Sound`), alike
on equivalent values (`O.Respects`) and `true` only to determined questions (`O.TypingWF`).
The oracle of the semantics (`Oracle.intended`) has the three, so the theorem holds of it with no
hypothesis on the oracle; and a sound oracle gives each well-founded question the answer that it
gives (`Oracle.Sound.answer_intended`).
-/

namespace Inox.Joined

variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

/-- `no_input_solution` with the oracle of the semantics: where the checks of the certificate
hold, no values of the variables of the input, of their types, make all its constraints evaluate
to `true`, whatever the interpretations of its uninterpreted functions. -/
theorem no_input_solution_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd : Bool} (hR : readInput certificate sk ms gd = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ InputSolution Oracle.intended.extVariant { R with interps := is } vs := fun is hit =>
  no_input_solution sound
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects) hty hAccept hr hcheck
    htrust hsrc L hreached hplain hR hlink htyped hft hfnT hinst
    (Oracle.extVariant_typingWF (Oracle.intended_typingWF _)) is hit
    (Oracle.extVariant_typingWF (Oracle.intended_typingWF _))

end Inox.Joined
