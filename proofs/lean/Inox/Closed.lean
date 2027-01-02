/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Correct
public import Inox.RuleSteps
public import Inox.Unfold
public import Inox.Instances
public import Inox.Relative
public import Inox.Certify.Sound
public import Cpc.ApiCorrect
public import Cpc.Proofs.TypePreservation.Full
public import Cpc.Proofs.Canonical.Eval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.Proofs.Canonical.Maps
import all Cpc.Proofs.CheckerCore
import all Cpc.Proofs.CheckerState
import all Cpc.Proofs.Closed.ContainsAtomicTermListFree
import all Cpc.Proofs.Closed.Support
import all Cpc.Proofs.Common
import all Cpc.Proofs.Invariants.Stability
import all Cpc.Proofs.RuleSupport.ArithFactorSupport
import all Cpc.Proofs.RuleSupport.ArithMultSupport
import all Cpc.Proofs.RuleSupport.ArithPolyNormRelSupport
import all Cpc.Proofs.RuleSupport.ArithValueSupport
import all Cpc.Proofs.RuleSupport.BvAllOnesCmpSupport
import all Cpc.Proofs.RuleSupport.BvAndSimplifySupport
import all Cpc.Proofs.RuleSupport.BvCommutativeXorSupport
import all Cpc.Proofs.RuleSupport.BvConcatPullupSupport
import all Cpc.Proofs.RuleSupport.BvExtractConcatSupport
import all Cpc.Proofs.RuleSupport.BvExtractRewriteSupport
import all Cpc.Proofs.RuleSupport.BvMultPow2NarySupport
import all Cpc.Proofs.RuleSupport.BvMultPow2PosSupport
import all Cpc.Proofs.RuleSupport.BvMultPow2Support
import all Cpc.Proofs.RuleSupport.BvNaryAddSupport
import all Cpc.Proofs.RuleSupport.BvNaryAndSupport
import all Cpc.Proofs.RuleSupport.BvNaryOrSupport
import all Cpc.Proofs.RuleSupport.BvNaryXorSupport
import all Cpc.Proofs.RuleSupport.BvOrSimplifySupport
import all Cpc.Proofs.RuleSupport.BvOverflowSupport
import all Cpc.Proofs.RuleSupport.BvUltAddOneSupport
import all Cpc.Proofs.RuleSupport.BvXorOnesSupport
import all Cpc.Proofs.RuleSupport.BvXorSimplifySupport
import all Cpc.Proofs.RuleSupport.Cong.Core
import all Cpc.Proofs.RuleSupport.Cong.TupleBvSeq
import all Cpc.Proofs.RuleSupport.DatatypeSupport
import all Cpc.Proofs.RuleSupport.DtConsEqSupport
import all Cpc.Proofs.RuleSupport.QdsCtor
import all Cpc.Proofs.RuleSupport.QuantDtSplitSupport
import all Cpc.Proofs.RuleSupport.ReInclusionSupport
import all Cpc.Proofs.RuleSupport.ReLoopElimSupport
import all Cpc.Proofs.RuleSupport.RegexSupport
import all Cpc.Proofs.RuleSupport.SequenceSupport
import all Cpc.Proofs.RuleSupport.SetsBasicRewritesSupport
import all Cpc.Proofs.RuleSupport.StrInReEvalSupport
import all Cpc.Proofs.RuleSupport.StrReplaceReEvalSupport
import all Cpc.Proofs.RuleSupport.StringEagerReductionSupport
import all Cpc.Proofs.RuleSupport.StringRewriteSupport
import all Cpc.Proofs.RuleSupport.SubstituteSimulEvalSupport
import all Cpc.Proofs.Rules.Aci_norm
import all Cpc.Proofs.Rules.Arith_mod_over_mod
import all Cpc.Proofs.Rules.Arith_mod_over_mod_mult
import all Cpc.Proofs.Rules.Bv_bitwise_slicing
import all Cpc.Proofs.Rules.Eq_cond_deq
import all Cpc.Proofs.Rules.Sets_insert_elim
import all Cpc.Proofs.Rules.Str_in_re_concat_star_char
import all Cpc.Proofs.Rules.Str_replace_re_all_eval
import all Cpc.Proofs.Translation.EoTypeofCore
import all Cpc.Proofs.Translation.Inversions
import all Cpc.Proofs.TypePreservation.Common
import all Cpc.Proofs.TypePreservation.Datatypes
import all Cpc.Proofs.TypePreservation.Helpers
import all Cpc.Proofs.TypePreservation.Predicates
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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
the oracle, where the solver's assumption of the quotients of the input holds, if it has some
(`InputRead.QuotientsAssumed`), and for values whose functions are congruent then
(`InputRead.CongruentValues`), and where the assumptions about function values that the functions of the
input make hold alike of equal ones (`Certify.AssumptionsAlike`). -/
theorem certify_sound_closed {certificate : Sexp}
    (h : Certify.certify certificate = true) {R : Joined.InputRead}
    (hR : Joined.readInput certificate = .ok R) :
    ∀ (is : List Semantics.Interpretation), Certify.AssumptionsAlike Semantics.Oracle.listing certificate is →
      Joined.InputRead.InterpsOfTypes Semantics.Oracle.listing { R with interps := is } →
      Joined.InputRead.QuotientsAssumed Semantics.Oracle.listing { R with interps := is } →
      Certify.InterpsFit { R with interps := is } →
      (∀ c ∈ Certify.certificatesOf certificate, Certify.BagInterpsOk c R is) →
      ∀ vs, Joined.InputRead.CongruentValues Semantics.Oracle.listing { R with interps := is } vs →
        Joined.InputRead.CallsChecked Semantics.Oracle.listing { R with interps := is } vs →
        ¬ Joined.InputSolution Semantics.Oracle.listing { R with interps := is } vs :=
  Certify.certify_sound_intended logos_sound logos_typing h hR

/-- Semantic version of `certify_sound_closed`: where `Inox.Certify.certify` holds of a
certificate, no values of the input's variables satisfy its decided constraints (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), without any hypothesis on Logos or the oracle. -/
theorem certify_sound_closed_sem {certificate : Sexp}
    (h : Certify.certify certificate = true) {R : Joined.InputRead}
    (hR : Joined.readInput certificate = .ok R) :
    ∀ (is : List Semantics.Interpretation), Certify.AssumptionsAlike Semantics.Oracle.listing certificate is →
      Joined.InputRead.InterpsOfTypes Semantics.Oracle.listing { R with interps := is } →
      Joined.InputRead.QuotientsAssumed Semantics.Oracle.listing { R with interps := is } →
      Certify.InterpsFit { R with interps := is } →
      (∀ c ∈ Certify.certificatesOf certificate, Certify.BagInterpsOk c R is) →
      ∀ vs, Joined.InputRead.CongruentValues Semantics.Oracle.listing { R with interps := is } vs →
        Joined.InputRead.CallsChecked Semantics.Oracle.listing { R with interps := is } vs →
        ¬ Joined.DecidedSolution Semantics.Oracle.listing { R with interps := is } vs :=
  Certify.certify_sound_intended_sem logos_sound logos_typing h hR

end Inox
