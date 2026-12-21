/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Check
import Inox.Joined.Semantic
import Inox.LamExt
import Inox.LamSetMemSound
import Inox.LamCloSound
import Inox.BagInput.Sound
import Inox.Intended
import Inox.IntendedClass

/-!
# The verdict is sound

`certify_sound`: where `certify` holds of a certificate, the input that it reads has no solution,
whatever the interpretations of its uninterpreted functions, given the soundness of Logos and an
oracle that gives the semantics. It has no other hypothesis: each arm of `certify` is a theorem
whose computed hypotheses are the arm's checks (`linkedWhy_sound`, `bagsWhy_sound`,
`lamNeWhy_sound`, `inputWhy_sound`), the readings of the script are any (`termsWhy_sound`, of any
hints), and the readings of the input other than the default one differ from it in their kinds
only, which a solution doesn't read (`inputSolution_sigs`, `interpsTyped_sigs`).

The theorems below take the typing of the oracle (`Oracle.TypingWF`), which doesn't depend on the
program, once, for all programs. `certify_sound_intended` discharges the three hypotheses on the
oracle with the oracle of the semantics, `Oracle.intended`, so that only Logos is assumed.
-/

namespace Inox.Certify

open Inox Inox.Bridge Inox.Joined Inox.Semantics Logos

/-! ## Options and lists -/

theorem isSome_orElse {α : Type} {a b : Option α} (h : (a <|> b).isSome = true) :
    a.isSome = true ∨ b.isSome = true := by
  cases a <;> simp_all

theorem isSome_findSome? {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.findSome? f).isSome = true → ∃ x ∈ l, (f x).isSome = true
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.findSome?_cons] at h
    cases hx : f x with
    | some _ => exact ⟨x, .head _, by simp [hx]⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := isSome_findSome? h
      exact ⟨y, .tail _ hy, hfy⟩

theorem arm_isSome {b : Bool} {why : String} (h : (arm b why).isSome = true) : b = true := by
  cases b <;> simp_all [arm]

theorem all_zip_map {α : Type} {f : α → Bool} {F : α × Bool → Bool} :
    ∀ {l : List α}, (l.zip (l.map f)).all F = l.all fun t => F (t, f t)
  | [] => rfl
  | t :: l => by simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_map]

/-! ## The readings of the input -/

/-- The default reading of the input is its reading with the default kinds. -/
theorem readInput_eq {certificate : Logos.Sexp} {R0 : InputRead} {sigsAt : SigsAt}
    {plain : List (Expr × List Simplified.Step)}
    (h : readInputKinds certificate = .ok (R0, sigsAt, plain)) : readInput certificate = .ok R0 := by
  unfold readInput
  rw [h]
  rfl

/-- The readings of the input other than the default one are those of `readInput`. -/
theorem inputReadings_read {certificate : Logos.Sexp} {R0 : InputRead} {sigsAt : SigsAt}
    {plain : List (Expr × List Simplified.Step)}
    (h : readInputKinds certificate = .ok (R0, sigsAt, plain)) {R : InputRead}
    (hR : R ∈ inputReadings R0 sigsAt plain) :
    ∃ sk ms gd ps, readInput certificate sk ms gd ps = .ok R ∧
      R = { R0 with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  rcases List.mem_cons.mp hR with rfl | hR
  · exact ⟨false, false, false, true, readInput_eq h, rfl⟩
  rcases List.mem_cons.mp hR with rfl | hR
  · refine ⟨false, false, false, false, ?_, rfl⟩
    unfold readInput
    rw [h]
    rfl
  · obtain ⟨⟨sk, ms, gd⟩, hk, hR⟩ := List.mem_filterMap.mp hR
    simp only at hR
    cases hs : sigsAt sk ms gd with
    | error e => simp [hs] at hR
    | ok sigs =>
      simp only [hs, Option.some.injEq] at hR
      subst hR
      have hflag : (sk || ms || gd) = true := by
        simp only [kindReadings, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hk
        rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
      refine ⟨sk, ms, gd, true, ?_, rfl⟩
      unfold readInput
      rw [h]
      simp only [bind, Except.bind, hflag, ite_true, hs]
      rfl

/-- A solution doesn't read the kinds of the input, nor the steps of its simplifications. -/
theorem inputSolution_sigs {O : Oracle} {R : InputRead} {sigs : List (Id × List Inox.Lowered.LK × Inox.Lowered.LK)}
    {simps : List (Expr × List Simplified.Step)} {vs : List Value} :
    InputSolution O { R with sigs, simps } vs ↔ InputSolution O R vs := Iff.rfl

/-- Nor does the typing of the interpretations of its uninterpreted functions. -/
theorem interpsTyped_sigs {O : Oracle} {R : InputRead} {sigs : List (Id × List Inox.Lowered.LK × Inox.Lowered.LK)}
    {simps : List (Expr × List Simplified.Step)} :
    InputRead.InterpsTyped O { R with sigs, simps } ↔ R.InterpsTyped O := Iff.rfl

/-! ## The guard symbols of the steps

The covering arms of `linkedWhy` run the check on the steps with the typing symbols of the link as
their guard symbols. Nothing but the paths of the check reads them. -/

section
variable (r : TermSteps) (gs : List String) (R : InputRead) (L : Link)

theorem check_guards : ({ r with guards := gs } : TermSteps).check = r.check := by cases r; rfl
theorem trustedHold_guards : ({ r with guards := gs } : TermSteps).TrustedHold ↔ r.TrustedHold := by
  cases r; exact Iff.rfl
theorem sourceCheck_guards : sourceCheck { r with guards := gs } = sourceCheck r := by cases r; rfl
theorem plainCheck_guards : plainCheck { r with guards := gs } = plainCheck r := by cases r; rfl
theorem apart_guards :
    apart (dataOf { r with guards := gs }) (sigsR { r with guards := gs })
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR { r with guards := gs }) r.query)
      { r with guards := gs } =
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r := by
  cases r; rfl
theorem typedCheck_guards : typedCheck R { r with guards := gs } L = typedCheck R r L := by
  cases r; rfl
theorem fnTCheck_guards : fnTCheck R { r with guards := gs } L = fnTCheck R r L := by cases r; rfl
theorem linkHs_guards : linkHs R { r with guards := gs } L = linkHs R r L := by cases r; rfl
theorem linkCheckAt_guards : linkCheckAt R { r with guards := gs } L = linkCheckAt R r L := by
  cases r; rfl
theorem freeBodies_guards : freeBodies R { r with guards := gs } L = freeBodies R r L := by
  cases r; rfl
theorem rfreeOf_guards : ∀ n L, Link.rfreeOf R { r with guards := gs } n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, freeBodies_guards, rfreeOf_guards n]
    rfl
theorem linkCheck_guards : linkCheck R { r with guards := gs } L = linkCheck R r L := by
  unfold linkCheck Link.withRefs; simp only [linkCheckAt_guards, rfreeOf_guards]
end

/-! ## The arms -/

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
include sound hty hO hEC hRsp hTW

/-- The arms of an input linked with the query. -/
theorem linkedWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hsrc : sourceCheck r = true) {R : InputRead} {sk ms gd ps : Bool}
    (hR : readInput certificate sk ms gd ps = .ok R)
    (h : (linkedWhy certificate checked r R).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit
  unfold linkedWhy at h
  simp only at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hapart, hplain⟩, hlink⟩, htyped⟩, hft⟩, hfnT⟩ := hc
    let L := Link.choose certificate checked R r
    let rg : TermSteps := { r with guards := L.tys.map (·.1) }
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
    -- the covering arms are about `rg`, which has the same checks as `r`
    have hrg := Inox.termSteps_withGuards hr (L.tys.map (·.1))
    have hgL : ∀ g ∈ rg.guards, g ∈ L.tys.map (·.1) := fun _ h => h
    have hcheckg : rg.check = true := by rw [check_guards]; exact hcheck
    have htrustg : rg.TrustedHold := (trustedHold_guards _ _).mpr htrust
    have hsrcg : sourceCheck rg = true := by rw [sourceCheck_guards]; exact hsrc
    have hapartg : apart (dataOf rg) (sigsR rg)
        (varsOf rg.tuples (fnVars rg.tuples rg.fns) (sigsR rg) rg.query) rg = true := by
      rw [apart_guards]; exact hapart
    have hplaing : plainCheck rg = true := by rw [plainCheck_guards]; exact hplain
    have hlinkg : linkCheck R rg L = true := by rw [linkCheck_guards]; exact hlink
    have htypedg : typedCheck R rg L = true := by rw [typedCheck_guards]; exact htyped
    have hfnTg : fnTCheck R rg L = true := by rw [fnTCheck_guards]; exact hfnT
    have hinstg : ‹Inox.Bridge.FunTyping› = mkTyping (linkHs R rg L) := by rw [linkHs_guards]
    have hTQg : ∀ R', O.TypingWF (linkProgram R' rg L) := fun _ => hTW _
    have e1 : L.refinements { R with interps := is } = L.refinements R := refs_interps R is L
    have hcov : Inox.Rules.coveredMix rg (reachedCoveredT rg (L.refinements R) (resultRefsOf R rg L) L.fnT.isEmpty
        (appRefsOf R rg L) [] [] (witFlag R rg L) (typedVarsX R rg L)) =
        Inox.Rules.coveredMix rg (coverT rg (L.refinements R) (resultRefsOf R rg L) L.fnT.isEmpty
        (appRefsOf R rg L) [] [] (witFlag R rg L) (typedVarsX R rg L)).covers :=
      congrArg (Inox.Rules.coveredMix rg) (reachedCoveredT_eq_cover rg (L.refinements R) (resultRefsOf R rg L)
        L.fnT.isEmpty (appRefsOf R rg L) [] [] (witFlag R rg L) (typedVarsX R rg L))
    rcases isSome_orElse h with h | h
    · -- every fact is covered
      have hall := arm_isSome h
      rw [all_zip_map] at hall
      refine no_input_solution_tr sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L hapartg hplaing hR
        hlinkg htypedg hft hfnTg hinstg (hTQg _) hgL is hit (hTW _)
        (fun _ _ _ _ _ => factsHoldExcept_of_all ?_)
      rw [e1, witFlag_interps]
      show rg.facts.all (Inox.Rules.coveredMix rg (reachedCoveredT rg (L.refinements R) (resultRefsOf R rg L) L.fnT.isEmpty
        (appRefsOf R rg L) [] [] (witFlag R rg L) (typedVarsX R rg L))) = true
      rw [hcov]
      exact hall
    rcases isSome_orElse h with h | h
    · -- the others follow where the counterexamples are ones
      have hall := arm_isSome h
      simp only [Bool.and_eq_true, Thunk.get] at hall
      rw [cxAll_all, all_zip_map] at hall
      refine Inox.Justified.no_input_solution_cx sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing ?_ hall.1 hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
      rw [hcov]
      exact hall.2
    rcases isSome_orElse h with h | h
    · -- or from the clauses of the sets of the input, with the counterexamples
      have hall := arm_isSome h
      simp only [Bool.and_eq_true, Thunk.get] at hall
      rw [cxAll_set, all_zip_map] at hall
      refine Inox.SetRefs.no_input_solution_sets sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing ?_ hall.1 hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
      rw [hcov]
      exact hall.2
    rcases isSome_orElse h with h | h
    · -- or from the clauses of the sets of the input, without them
      have hall := arm_isSome h
      rw [all_zip_map] at hall
      refine Inox.SetRefs.no_input_solution_setsNoCx sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing ?_ hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
      rw [hcov]
      exact hall
    rcases isSome_orElse h with h | h
    · -- or from the clauses of nested sets of the input, with the counterexamples
      have hall := arm_isSome h
      simp only [Bool.and_eq_true, Thunk.get] at hall
      obtain ⟨⟨hcx, _⟩, hall⟩ := hall
      rw [cxAll_setN, all_zip_map] at hall
      refine no_input_solution_setsN_linked sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing ?_ hcx hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
      rw [hcov]
      exact hall
    rcases isSome_orElse h with h | h
    · -- or from the clauses of nested sets of the input, without them
      have hall := arm_isSome h
      simp only [Bool.and_eq_true] at hall
      obtain ⟨_, hall⟩ := hall
      rw [all_zip_map] at hall
      refine no_input_solution_setsNNoCx_linked sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing ?_ hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
      rw [hcov]
      exact hall
    rcases isSome_orElse h with h | h
    · -- or from the rules theorem in the intended model
      exact no_input_solution_rulesI sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing (arm_isSome h) hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
    rcases isSome_orElse h with h | h
    · -- or from the generalized typed/extended rules theorem in the intended model
      exact no_input_solution_rulesIT sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing (arm_isSome h) hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)
    · -- or from the generalized rules theorem with arbitrary-depth nested refined sets of integers
      exact no_input_solution_rulesIT_sets sound hO hEC hRsp hty hAccept hrg hcheckg htrustg hsrcg L
        hapartg hplaing (arm_isSome h) hR hlinkg htypedg hft hfnTg (hTQg _) hgL is hit (hTW _)

/-- The arm of the input with bags. -/
theorem bagsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hsrc : sourceCheck r = true) {R0 : InputRead} (hR0 : readInput certificate = .ok R0)
    (h : (bagsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is
  unfold bagsWhy at h
  simp only at h
  split at h
  · next Re hRe =>
    have hc := arm_isSome h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨hbags, hreached⟩, hplain⟩, hlink⟩, htyped⟩, hft⟩, hfnT⟩ := hc
    let _ : Inox.Bridge.FunTyping := mkTyping (linkHs Re r (Link.choose (encodedInput certificate) checked Re r))
    exact Inox.BagInput.no_input_solution_bags sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc
      hreached hplain hR0 hRe hlink htyped hft hfnT (by rfl) hbags (hTW _) (hTW _) is (hTW _)
  · simp at h

/-- The arms of the terms that Logos reads from the certificate. -/
theorem termsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (h : (termsWhy certificate checked r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit
  unfold termsWhy at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨hnil, hcheck⟩, hsrc⟩ := hc
    have htrust : r.TrustedHold := fun t ht => by rw [hnil] at ht; cases ht
    split at h
    · next R1 sigsAt plain hk =>
      have e0 : R1 = R0 := by
        have := readInput_eq hk
        rw [hR0] at this
        cases this
        rfl
      subst e0
      rcases isSome_orElse h with h | h
      · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
        obtain ⟨sk, ms, gd, ps, hread, hsigs⟩ := inputReadings_read hk hmem
        have e : ({ R with interps := is } : InputRead) =
            { { R1 with interps := is } with
                sigs := R.sigs, simps := R.simps, reading := R.reading } := by
          rw [hsigs]
        intro vs hs
        refine linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr hcheck htrust hsrc hread hR is ?_ vs ?_
        · rw [e]; exact hit
        · rw [e]; exact hs
      · exact bagsWhy_sound sound hty hO hEC hRsp hTW hAccept hr hcheck htrust hsrc hR0 h is
    · simp at h

/-- The arms of a reading of the script, closing the typings of the counterexamples or not. -/
theorem foldsWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (foldsWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold foldsWhy at h
  split at h
  · next r hr =>
    rcases isSome_orElse h with h | h
    · exact termsWhy_sound sound hty hO hEC hRsp hTW hAccept hr h hR0
    · split at h
      · simp at h
      · split at h
        · next r' hr' => exact termsWhy_sound sound hty hO hEC hRsp hTW hAccept hr' h hR0
        · simp at h
  · simp at h

/-- The arms of a reading of the script with hints. -/
theorem hintedWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (hintedWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold hintedWhy at h
  rcases isSome_orElse h with h | h
  · exact foldsWhy_sound sound hty hO hEC hRsp hTW hAccept h hR0
  · split at h
    · split at h
      · simp at h
      · exact foldsWhy_sound sound hty hO hEC hRsp hTW hAccept h hR0
    · simp at h

omit hEC hRsp in
/-- The arm of two lambdas that the query says don't differ. -/
theorem lamNeWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked)
    (h : (lamNeWhy certificate checked).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation) vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold lamNeWhy at h
  split at h
  · next r R hr hR =>
    rw [hR0] at hR
    cases hR
    have hc := arm_isSome h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hnil, hcheck⟩, hsrc⟩, hne⟩ := hc
    have htrust : r.TrustedHold := fun t ht => by rw [hnil] at ht; cases ht
    exact Inox.LamInput.no_input_solution_lamNe sound hO (hTW R0.program) hty hAccept hr hcheck htrust hsrc hR0 hne
  · simp at h

/-- The cyclic fallback arms of an input linked with the query. -/
theorem cycleLinkedWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    (hsrc : sourceCheck r = true) {R : InputRead} {sk ms gd ps : Bool}
    (hR : readInput certificate sk ms gd ps = .ok R)
    (h : (cycleLinkedWhy certificate checked r R).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit
  unfold cycleLinkedWhy at h
  simp only at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hplain, hlink⟩, htyped⟩, hft⟩, hfnT⟩ := hc
    let L := Link.choose certificate checked R r
    let rg : TermSteps := { r with guards := L.tys.map (·.1) }
    have hrg := Inox.termSteps_withGuards hr (L.tys.map (·.1))
    have hgL : ∀ g ∈ rg.guards, g ∈ L.tys.map (·.1) := fun _ h => h
    have htrustg : rg.TrustedHold := (trustedHold_guards _ _).mpr htrust
    have hsrcg : sourceCheck rg = true := by rw [sourceCheck_guards]; exact hsrc
    have hplaing : plainCheck rg = true := by rw [plainCheck_guards]; exact hplain
    have hlinkg : linkCheck R rg L = true := by rw [linkCheck_guards]; exact hlink
    have htypedg : typedCheck R rg L = true := by rw [typedCheck_guards]; exact htyped
    have hfnTg : fnTCheck R rg L = true := by rw [fnTCheck_guards]; exact hfnT
    rcases isSome_orElse h with h | h
    · exact no_input_solution_cycleSyntax sound hO hEC hRsp hty hAccept hrg htrustg hsrcg L
        hplaing (arm_isSome h) hR hlinkg htypedg hft hfnTg (hTW _) hgL is hit (hTW _)
    · exact no_input_solution_cycleSem sound hO hEC hRsp hty hAccept hrg htrustg hsrcg L
        hplaing (arm_isSome h) hR hlinkg htypedg hft hfnTg (hTW _) hgL is hit (hTW _)

/-- The cyclic fallback arms for a reading of the script whose linear `r.check` is false. -/
theorem cycleTermsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (h : (cycleTermsWhy certificate checked r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit
  unfold cycleTermsWhy at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨hnil, _⟩, hsrc⟩ := hc
    have htrust : r.TrustedHold := fun t ht => by rw [hnil] at ht; cases ht
    split at h
    · next R1 sigsAt plain hk =>
      have e0 : R1 = R0 := by
        have := readInput_eq hk
        rw [hR0] at this
        cases this
        rfl
      subst e0
      obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
      obtain ⟨sk, ms, gd, ps, hread, hsigs⟩ := inputReadings_read hk hmem
      have e : ({ R with interps := is } : InputRead) =
          { { R1 with interps := is } with
              sigs := R.sigs, simps := R.simps, reading := R.reading } := by
        rw [hsigs]
      intro vs hs
      refine cycleLinkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hsrc hread hR is ?_ vs ?_
      · rw [e]; exact hit
      · rw [e]; exact hs
    · simp at h

/-- The cyclic fallback arms for a reading of the script with hints. -/
theorem cycleWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (h : (cycleWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  unfold cycleWhy at h
  split at h
  · next r hr => exact cycleTermsWhy_sound sound hty hO hEC hRsp hTW hAccept hr h hR0
  · simp at h

end

/-- The arm of the outcomes of the functions of the input doesn't read its interpretations. -/
theorem cloOf_interps (R : InputRead) (is : List Interpretation) :
    Inox.LamInput.cloOf { R with interps := is } = Inox.LamInput.cloOf R := rfl

theorem cloSet_interps (R : InputRead) (is : List Interpretation) (s : Expr) :
    Inox.LamInput.cloSet { R with interps := is } s = Inox.LamInput.cloSet R s := by
  induction s using Inox.LamInput.cloSet.induct (R := R) <;>
    simp_all [Inox.LamInput.cloSet, cloOf_interps]

theorem lamCloCheck_interps (R : InputRead) (is : List Interpretation) :
    Inox.LamInput.lamCloCheck { R with interps := is } = Inox.LamInput.lamCloCheck R := by
  unfold Inox.LamInput.lamCloCheck Inox.LamInput.cloCmp
  simp only [cloOf_interps, cloSet_interps]

/-- The arms of the input alone. -/
theorem inputWhy_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : (inputWhy certificate).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation) vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is
  unfold inputWhy at h
  rw [hR0] at h
  simp only at h
  rcases isSome_orElse h with h | h
  · exact no_input_solution_of_false hO (hTW _) (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamApp hO (hTW _) (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamExt hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  rcases isSome_orElse h with h | h
  · exact Inox.LamInput.no_input_solution_lamSetMem hO hEC (R := { R0 with interps := is }) (arm_isSome h)
  · exact Inox.LamInput.no_input_solution_lamClo hO hEC (R := { R0 with interps := is }) (by rw [lamCloCheck_interps]; exact arm_isSome h)

/-! ## The theorem -/

/-- The input that a certificate reads has no solution where `certify` holds of it: no values of
its variables, of their types, make its constraints hold in its program, whatever the
interpretations of its uninterpreted functions, of their types. Its hypotheses are the soundness
of Logos and that its evaluation preserves types, and that the oracle gives the semantics: it is
sound, answers extensional equalities as their definitions do, it respects the equality of values,
and it answers `true` only to the questions whose definitions determine their answers. -/
theorem certify_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit
  unfold certify certifyWhy inputSolutionWhy at h
  split at h
  · next checked hAccept =>
    rcases isSome_orElse h with h | h
    · obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
      exact hintedWhy_sound sound hty hO hEC hRsp hTW hAccept h hR is hit
    · rcases isSome_orElse h with h | h
      · exact lamNeWhy_sound sound hty hO hTW hAccept h hR is
      · rcases isSome_orElse h with h | h
        · obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
          exact cycleWhy_sound sound hty hO hEC hRsp hTW hAccept h hR is hit
        · exact inputWhy_sound hO hEC hTW h hR is
  · exact inputWhy_sound hO hEC hTW h hR is

/-- Semantic version of `certify_sound`: where `certify` holds of a certificate, no values of
its variables, of their types, make its decided constraints hold in its program (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), whatever the interpretations of its uninterpreted
functions, of their types. -/
theorem certify_sound_sem {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      ∀ vs, ¬ DecidedSolution O { R with interps := is } vs :=
  fun is hit =>
    no_decided_solution hO (hTW R.program) (certify_sound sound hty hO hEC hRsp hTW h hR is hit)

/-- `certify_sound` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ InputSolution Oracle.intended.extVariant { R with interps := is } vs :=
  certify_sound sound hty
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    (fun P => Oracle.extVariant_typingWF (Oracle.intended_typingWF P)) h hR

/-- `certify_sound_sem` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended_sem (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped Oracle.intended.extVariant { R with interps := is } →
      ∀ vs, ¬ DecidedSolution Oracle.intended.extVariant { R with interps := is } vs :=
  certify_sound_sem sound hty
    (Oracle.extVariant_sound Oracle.intended_sound (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_extCoherent (Oracle.intended_typingWF R.program))
    (Oracle.extVariant_respects Oracle.intended_respects)
    (fun P => Oracle.extVariant_typingWF (Oracle.intended_typingWF P)) h hR

end Inox.Certify
