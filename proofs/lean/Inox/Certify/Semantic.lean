/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Sound
import Inox.Bridge.Complete

/-!
# The certificate theorem, for the solutions of the semantics

A solution of the semantics (`SemanticSolution`) gives the variables of the input values of their
types that make each constraint hold, as the oracle answers `holds` on its well-founded
questions. Nothing in it reads the evaluator of the proofs.

Where the evaluator of the proofs is complete for the input's program (`Complete.HoldsComplete`:
what determination by class says holds, holds in `ftruth` with some fuel), a solution of the
semantics is a solution of the input (`inputSolution_of_semantic`), so where `certify` holds of
a certificate, the input has no solution of the semantics (`certify_sound_semantic`).

The evaluator is complete for programs of total functions (`Complete.holdsComplete_total`). The
programs of inputs have partial functions, where a quantifier's instance that gets stuck doesn't
count against it in the semantics; completeness there needs the truth of quantifiers of the
proofs to skip such instances too.
-/

namespace Inox.Certify

open Inox Inox.Bridge Inox.Joined Inox.Semantics Inox.Complete Logos

/-- Values of the variables of the input, of their types as in `InputSolution`, that make each
constraint of the input hold in the semantics: the question whether it holds is well-founded, and
the oracle answers `true`. -/
def SemanticSolution (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, O.WFC (.holds R.program (Env.Env [] bs) q) ∧
        O.holds R.program (Env.Env [] bs) q = true

/-- Where the evaluator of the proofs is complete for the input's program, a solution of the
semantics is a solution of the input. -/
theorem inputSolution_of_semantic {O : Oracle} {PW : Program} (hT : O.TypingWF PW)
    {R : InputRead} (hC : HoldsComplete O R.program) {vs : List Value}
    (h : SemanticSolution O R vs) : InputSolution O R vs := by
  obtain ⟨h1, h2, bs, hbs, hq⟩ := h
  refine ⟨h1, h2, bs, hbs, fun q hmem => ?_⟩
  obtain ⟨⟨β, hd⟩, ht⟩ := hq q hmem
  have hβ : O.answer (.holds R.program (Env.Env [] bs) q) = β := hT.detC _ _ hd
  have : β = true := hβ.symm.trans ht
  subst this
  exact hC _ _ hd

/-- Where `certify` holds of a certificate, and the evaluator of the proofs is complete for the
program of its input, no values of its variables, of their types, make its constraints hold in
the semantics, whatever the interpretations of its uninterpreted functions, of their types. -/
theorem certify_sound_semantic {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      HoldsComplete O { R with interps := is }.program →
      ∀ vs, ¬ SemanticSolution O { R with interps := is } vs :=
  fun is hit hC vs hs =>
    certify_sound sound hty hO hEC hRsp hTW h hR is hit vs
      (inputSolution_of_semantic (hTW R.program) hC hs)

end Inox.Certify
