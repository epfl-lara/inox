/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Correct
import Inox.RuleSteps
import Inox.Unfold
import Inox.Instances
import Inox.Relative
import Inox.Certify.Sound
import Cpc.ApiCorrect
import Cpc.Proofs.TypePreservation.Full
import Cpc.Proofs.Canonical.Eval

/-!
The theorems of `Inox/Correct.lean`, `Inox/Extend.lean`, `Inox/RuleSteps.lean`, `Inox/Unfold.lean`,
`Inox/Instances.lean` and `Inox/Relative.lean` without their hypotheses: Logos is sound, and its
evaluation preserves types, by its own theorems.
This module needs the proofs of Logos, which take hours to build.
-/

namespace Inox

open Logos (Sexp)
open Eo

theorem logos_sound : LogosSound := correct___logos_check_proof

/-- If the checker accepts a certificate, then the conjunction of the assumptions of its proof,
as Logos reads them, has no model. -/
theorem unsat_of_accept_closed
    (certificate : Sexp) (checked : Checked) (assums : List Term) (cmds : CCmdList)
    (hAccept : accept certificate = .ok checked)
    (hParse : parseProof checked.proof = .ok (assums, cmds)) :
    eo_satisfiability (logos_assumption_term assums) false :=
  unsat_of_accept logos_sound certificate checked assums cmds hAccept hParse

/-- Evaluation preserves types and gives canonical values, by the theorems of Logos. -/
theorem logos_typing : Extend.LogosTyping :=
  ⟨fun M t hM ht => ⟨Smtm.type_preservation M hM t ht, Smtm.model_eval_canonical M hM t ht⟩,
    fun _ h => Smtm.bool_value_canonical h⟩

/-- Any model of the base assumptions extends to a model of them and of the clauses of steps that
can follow them, each introducing a fresh symbol. -/
theorem extend_sat_closed (sts : List Extend.Step) (assums : List Term)
    (hsts : Extend.StepsFresh assums sts) (M : Smtm.SmtModel) (hsat : Satisfies M assums) :
    ∃ M', Satisfies M' (Extend.extend assums sts) :=
  Extend.extend_sat logos_typing sts assums hsts M hsat

/-- If the checker accepts a certificate and the check on terms holds, then no model that `Good`
selects satisfies the assumptions of the query, given that reinterpreting a fresh symbol keeps the
models that `Good` selects and that the facts hold in them. -/
theorem no_good_model_of_accept_closed (Good : Smtm.SmtModel → Prop) {certificate : Sexp}
    {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hkeep : ∀ st ∈ r.fresh, Extend.KeepsConst Good st.const)
    (hfacts : FactsHold Good (Extend.extend r.base r.fresh) r.facts) :
    ∀ M, Good M → ¬ Satisfies M r.base :=
  no_good_model_of_accept logos_sound logos_typing Good hAccept hr hcheck htrust hkeep hfacts

/-- If the checker accepts a certificate, the check on terms holds, and no fresh symbol is in a
defining equation, then no well-formed model of the defining equations of the program's functions
satisfies the assumptions of the query, given that each fact that is not an unfolding of an
equation holds in those models. -/
theorem no_good_model_of_unfold_closed {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldExcept (Good r.equations) (unfoldB r.equations)
      (Extend.extend r.base r.fresh) r.facts) :
    ∀ M, Good r.equations M → ¬ Satisfies M r.base :=
  no_good_model_of_unfold logos_sound logos_typing hAccept hr hcheck htrust hkeeps hfacts

/-- If the checker accepts a certificate, the check on terms holds, and no fresh symbol is in a
defining equation, then no well-formed model of the defining equations satisfies the assumptions of
the query, given that each fact that is neither an unfolding of an equation nor a clause of an
instance of a template that the check accepts holds in those models. The assumptions of the
query are those of `no_good_model_of_instances`: its source expressions without their assumptions
and with the meanings of their markers, which only the Scala checker checks. -/
theorem no_good_model_of_instances_closed {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldExcept (Good r.equations) r.covered
      (Extend.extend r.base r.fresh) r.facts) :
    ∀ M, Good r.equations M → ¬ Satisfies M r.base :=
  no_good_model_of_instances logos_sound logos_typing hAccept hr hcheck htrust hkeeps hfacts

/-- If the checker accepts a certificate, the check on terms holds, and no fresh symbol is in a
defining equation, then no well-formed model in which the defining equations evaluate to Booleans,
and hold at the arguments that `ok` selects, satisfies the assumptions of the query, given that
each unfolding's guard selects only such arguments and each other fact holds in those models. -/
theorem no_good_model_of_unfold_on_closed (ok : Equation → List Smtm.SmtValue → Prop)
    {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldBy (GoodOn ok r.equations) (GuardedUnfold ok r.equations)
      (Extend.extend r.base r.fresh) r.facts) :
    ∀ M, GoodOn ok r.equations M → ¬ Satisfies M r.base :=
  no_good_model_of_unfold_on logos_sound logos_typing ok hAccept hr hcheck htrust hkeeps hfacts

/-- Where `Inox.Certify.certify` holds of a certificate, the input that it reads has no solution,
whatever the interpretations of its uninterpreted functions, without any hypothesis on Logos or
the oracle. -/
theorem certify_sound_closed {certificate : Sexp}
    (h : Certify.certify certificate = true) {R : Joined.InputRead}
    (hR : Joined.readInput certificate = .ok R) :
    ∀ (is : List Semantics.Interpretation),
      Joined.InputRead.InterpsTyped Semantics.Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ Joined.InputSolution Semantics.Oracle.intended.extVariant { R with interps := is } vs :=
  Certify.certify_sound_intended logos_sound logos_typing h hR

/-- Semantic version of `certify_sound_closed`: where `Inox.Certify.certify` holds of a
certificate, no values of the input's variables satisfy its decided constraints (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), without any hypothesis on Logos or the oracle. -/
theorem certify_sound_closed_sem {certificate : Sexp}
    (h : Certify.certify certificate = true) {R : Joined.InputRead}
    (hR : Joined.readInput certificate = .ok R) :
    ∀ (is : List Semantics.Interpretation),
      Joined.InputRead.InterpsTyped Semantics.Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ Joined.DecidedSolution Semantics.Oracle.intended.extVariant { R with interps := is } vs :=
  Certify.certify_sound_intended_sem logos_sound logos_typing h hR

end Inox
