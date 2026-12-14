/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined

/-!
# Inputs whose lowering is trusted

Where the input is read and the certificate is in the fragment, but the check doesn't match the
input with the query that Logos reads (`linkCheck`), the lowering of the input can be trusted:
`LowerTrusted` assumes that a solution of the input gives a solution of the query, in a graph of
the functions that no equation defines, of their types, in which the facts that the check doesn't
cover hold (`TrustedFacts`). The input then has no solution (`no_input_solution_lowered`): the
refutation of Logos and the coverage of the other facts are still proven.
-/

namespace Inox.Trusted
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The program of the certificate, without refinements of its fields, with the equality of
functions `fe`. -/
abbrev progOf (r : TermSteps) (fe : FunctionEquality) : Program :=
  programWithR (dataOf r) [] r.equations [] fe

/-- The trusted lowering of the input `R` to the query of `r`: each of its solutions gives values
of the variables of the query that make it true, in a graph `G` of the functions that no equation
defines, of their types, in which the facts that the check doesn't cover hold. -/
def LowerTrusted (O : Oracle) (R : InputRead) (r : TermSteps) (fe : FunctionEquality) : Prop :=
  ∀ vs, InputSolution O R vs → ∃ (G : Graph) (vs' : List Value),
    (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
    FreeOk G O (progOf r fe) (dataOf r) (sigsR r) (freeSigs r) ∧
    TrustedFacts G O (progOf r fe) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
      (Inox.Rules.coveredMix r (reachedCoveredT r [] [] false [])) ∧
    Solution G O (progOf r fe) (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs'

/-- The input has no solution where its lowering to the query of an accepted certificate in the
fragment is trusted (`LowerTrusted`). -/
theorem no_input_solution_lowered {O : Oracle} (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true) {R : InputRead}
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R) {fe : FunctionEquality}
    (hlow : LowerTrusted O R r fe) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, htrustF, hs⟩ := hlow vs hsol
  exact no_solution_of_reachedTr (Rf := []) (Rr := []) (typed := false) (Ra := []) (Ls := [])
    (extra := []) (fe := fe) sound hO hTW hty hAccept hr hcheck htrust hsrc hapart (by simp [propsOk]) hG hU (fun _ he => by cases he)
    (fun _ => sigsR_app (by rw [Inox.termSteps_fns hr])) htrustF vs' (fun h => by cases h) (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h) hs

end Inox.Trusted
