/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Truth

/-!
# The solutions of the input, in the semantics

A solution of the input (`InputSolution`) makes each of its constraints hold as the evaluator of
the proofs reads it (`ftruth`). Where `ftruth` decides a constraint, with some fuel, that is
where the constraint holds in the semantics, as the oracle answers `holds` on its well-founded
questions (`Inox.Truth.holds_iff_ftruth`). So a solution of the input is a solution of the
semantics, of values of the same types, whose constraints `ftruth` decides (`DecidedSolution`,
`inputSolution_iff`), and the theorems that the input has no solution (`no_input_solution` and
the others) say that it has none of these (`no_decided_solution`): where the evaluator of the
proofs decides every constraint, one of them doesn't hold in the semantics
(`no_input_solution_sem`).

`ftruth` decides a constraint where its evaluation goes only through assumptions of propositions
that hold, and through equalities of functions (`ExtEquals`) only where the oracle's answer to
`ext_equal` of the values of their operands is determined.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

variable [Inox.Bridge.FunTyping]
open Inox.Simplified (OfTy)

/-- Values of the variables of the input, of their types as in `InputSolution`, that make each
constraint of the input hold in the semantics, as the oracle answers `holds` (where the question
is well-founded), and whose constraints the evaluator of the proofs decides. -/
def DecidedSolution (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, O.WFC (.holds R.program (Env.Env [] bs) q) ∧
        O.holds R.program (Env.Env [] bs) q = true ∧
        ∃ n r, ftruth noGraph O R.program n (Env.Env [] bs) q = .Ok r

omit [FunTyping] in
/-- The solutions of the input are the solutions of the semantics whose constraints the
evaluator of the proofs decides. -/
theorem inputSolution_iff {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {R : InputRead} {vs : List Value} :
    InputSolution O R vs ↔ DecidedSolution O R vs := by
  constructor
  · rintro ⟨h1, h2, bs, hbs, hq⟩
    refine ⟨h1, h2, bs, hbs, fun q hmem => ?_⟩
    obtain ⟨n, hn⟩ := hq q hmem
    have := Inox.Truth.ftruth_holds hO hTW hn
    exact ⟨this.1, this.2, n, true, hn⟩
  · rintro ⟨h1, h2, bs, hbs, hq⟩
    refine ⟨h1, h2, bs, hbs, fun q hmem => ?_⟩
    obtain ⟨_, ht, hdec⟩ := hq q hmem
    exact (Inox.Truth.holds_iff_ftruth hO hTW hdec).1 ht

omit [FunTyping] in
/-- An input without solutions has no solution of the semantics whose constraints the evaluator
of the proofs decides. -/
theorem no_decided_solution {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {R : InputRead}
    (h : ∀ vs, ¬ InputSolution O R vs) : ∀ vs, ¬ DecidedSolution O R vs :=
  fun vs hs => h vs ((inputSolution_iff hO hTW).2 hs)

/-- `no_input_solution`, in the semantics: where the checker accepts a certificate of the input,
then, whatever the interpretations of its uninterpreted functions, for values of the variables
of the input of their types whose constraints the evaluator of the proofs decides, one of the
constraints doesn't hold in the semantics: the question whether it holds is well-founded, and
the oracle answers `false`. -/
theorem no_input_solution_sem {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk ms gd ps : Bool} (hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ DecidedSolution O { R with interps := is } vs := by
  intro is hit hTW
  exact no_decided_solution hO hTW
    (no_input_solution sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L hreached hplain hR hlink htyped hft
      hfnT hinst hTQ is hit hTW)

end Inox.Joined
