/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Sound
public import Inox.Bridge.Complete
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
# The certificate theorem, for the solutions of the semantics

A solution of the semantics (`SemanticSolution`) gives the variables of the input values of their
types that make each constraint hold, as the oracle answers `holds` on its well-founded
questions. Nothing in it reads the evaluator of the proofs.

Where the evaluator of the proofs is complete for the input's program (`Complete.HoldsComplete`:
what determination by class says holds, holds in `ftruth` with some fuel), a solution of the
semantics is a solution of the input (`inputSolution_of_semantic`), so where `certify` holds of
a certificate, the input has no solution of the semantics (`certify_sound_semantic`).

The evaluator is complete for every program (`Complete.holdsComplete`), of total functions and of
partial functions, where a quantifier's instance that gets stuck counts against it neither in the
semantics nor in the truth of quantifiers of the proofs. So where `certify` holds of a certificate,
its input has no solution of the semantics, without any hypothesis of completeness
(`certify_sound_semantic_all`).
-/

namespace Inox.Certify

open Inox Inox.Bridge Inox.Joined Inox.Semantics Inox.Complete Logos

/-- Values of the variables of the input, of their types as in `InputSolution`, that make each
constraint of the input hold in the semantics: the question whether it holds is well-founded, and
the oracle answers `true`. -/
def SemanticSolution (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, O.WFC (.holds R.program (Env.Env [] bs) q) ∧
        O.holds R.program (Env.Env [] bs) q = true

/-- Where the evaluator of the proofs is complete for the input's program, a solution of the
semantics is a solution of the input. -/
theorem inputSolution_of_semantic {O : Oracle} (hT : O.Answered)
    {R : InputRead} (hC : HoldsComplete O R.program) {vs : List Value}
    (h : SemanticSolution O R vs) : InputSolution O R vs := by
  obtain ⟨h1, bs, hbs, hq⟩ := h
  refine ⟨h1, bs, hbs, fun q hmem => ?_⟩
  obtain ⟨⟨β, hd⟩, ht⟩ := hq q hmem
  have hβ : O.answer (.holds R.program (Env.Env [] bs) q) = β := hT.detC _ _ hd
  have : β = true := hβ.symm.trans ht
  subst this
  exact hC _ _ hd

/-- Where `certify` holds of a certificate, and the evaluator of the proofs is complete for the
program of its input, no values of its variables, of their types, make its constraints hold in
the semantics, whatever the interpretations of its uninterpreted functions, of their types. -/
theorem certify_sound_semantic {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike O certificate is →
      InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      HoldsComplete O { R with interps := is }.program →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ SemanticSolution O { R with interps := is } vs :=
  fun is hAs hit hA hfit hB hC vs hv hc hs =>
    certify_sound sound hty hO hEC hRsp hTA hAA hLL h hR is hAs hit hA hfit hB vs hv hc
      (inputSolution_of_semantic hTA hC hs)

/-- Where `certify` holds of a certificate, no values of the variables of its input, of their
types, make its constraints hold in the semantics, whatever the interpretations of its
uninterpreted functions, of their types: the evaluator of the proofs is complete for every
program (`Complete.holdsComplete`). -/
theorem certify_sound_semantic_all {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike O certificate is →
      InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ SemanticSolution O { R with interps := is } vs :=
  fun is hAs hit hA hfit hB => certify_sound_semantic sound hty hO hEC hRsp hTA hAA hLL h hR is hAs hit hA hfit hB
    (holdsComplete hO hRsp ((hAA R.program).typingFull hTA |>.toTypingWF) _)

end Inox.Certify
