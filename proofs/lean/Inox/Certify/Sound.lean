/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Check
public import Inox.Joined.Semantic
public import Inox.Intended
public import Inox.IntendedClass
public import Inox.Joined.NoAsmOracle
public import Inox.Joined.NoAsmListed
public import Inox.Joined.CollDistinct
public import Inox.Joined.KeptAdmitted
public import Inox.Joined.ApplyLams
public import Inox.BagInput.CheckInput
public import Inox.BagInput.GuardQuery
public import Inox.BagInput.GuardedChecks
public import Inox.Certify.SelfsLaws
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
# The verdict is sound

`certify_sound`: where `certify` holds of a certificate, the input that it reads has no solution,
whatever the interpretations of its uninterpreted functions, given the soundness of Logos and an
oracle that gives the semantics. Its only other hypothesis is what the solver assumes of the
quotients of the input, where it has some (`InputRead.QuotientsAssumed`): each arm of `certify` is a
theorem whose computed hypotheses are the arm's checks (`linkedWhy_sound`, `bagsWhy_sound`,
`inputWhy_sound`, `quotientWhy_sound`), the readings of the script are any (`termsWhy_sound`, of any
hints), and the readings of the input other than the default one differ from it in their kinds
only, which a solution doesn't read.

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

/-- An arm that holds with the functions that the certificate doesn't have (`withCalls`) holds of steps
with the same assumptions. -/
theorem withDispatchers_isSome {R : InputRead} {r : TermSteps} {L : Link}
    {f : TermSteps → Link → Option String} (h : (withDispatchers R r L f).isSome = true) :
    ∃ r', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧ (f r' L).isSome = true := by
  rcases isSome_orElse h with h | h
  · exact ⟨r, ⟨rfl, rfl⟩, h⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨r', hp, hs⟩ := Option.bind_eq_some_iff.mp hs
    exact ⟨r', Link.withDispatchers_same hp, by rw [hs]; rfl⟩

theorem withCalls_isSome {R : InputRead} {r : TermSteps} {L : Link}
    {f : TermSteps → Link → Option String} (h : (withCalls R r L f).isSome = true) :
    ∃ r' L', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧
      (L'.dw = L.dw ∧ L'.parts = L.parts ∧ L'.outer = L.outer) ∧ (f r' L').isSome = true := by
  rcases isSome_orElse h with h | h
  · obtain ⟨r', h1, h⟩ := withDispatchers_isSome h
    exact ⟨r', L, h1, ⟨rfl, rfl, rfl⟩, h⟩
  · obtain ⟨_, _, h⟩ := isSome_findSome? h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨r', L'⟩, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := Link.withCalls_same hp
    obtain ⟨r'', h3, h⟩ := withDispatchers_isSome (f := f) (by rw [hs]; rfl)
    exact ⟨r'', L', ⟨h3.1.trans h1.1, h3.2.trans h1.2⟩, h2, h⟩

theorem arm_isSome {b : Bool} {why : String} (h : (arm b why).isSome = true) : b = true := by
  cases b <;> simp_all [arm]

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
    ∃ sk gd ps, readInput certificate sk gd ps = .ok R ∧
      R = { R0 with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  rcases List.mem_cons.mp hR with rfl | hR
  · exact ⟨false, false, true, readInput_eq h, rfl⟩
  rcases List.mem_cons.mp hR with rfl | hR
  · refine ⟨false, false, false, ?_, rfl⟩
    unfold readInput
    rw [h]
    rfl
  · obtain ⟨⟨sk, gd⟩, hk, hR⟩ := List.mem_filterMap.mp hR
    simp only at hR
    cases hs : sigsAt sk gd with
    | error e => simp [hs] at hR
    | ok sigs =>
      simp only [hs, Option.some.injEq] at hR
      subst hR
      have hflag : (sk || gd) = true := by
        simp only [kindReadings, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hk
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      refine ⟨sk, gd, true, ?_, rfl⟩
      unfold readInput
      rw [h]
      simp only [bind, Except.bind, hflag, ite_true, hs]
      rfl

/-- The readings of the encoded input are the default one, with other kinds. -/
theorem encodedReadings_read {certificate : Logos.Sexp} {R : InputRead}
    (hR : R ∈ encodedReadings certificate) :
    ∃ Re, readInput (encodedInput certificate) = .ok Re ∧
      R = { Re with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  unfold encodedReadings at hR
  split at hR
  · next Re sigsAt plain hk =>
    have hm : R ∈ inputReadings Re sigsAt plain := by
      rcases List.mem_cons.mp hR with rfl | h
      · exact .head _
      · exact .tail _ (.tail _ h)
    obtain ⟨_, _, _, -, h⟩ := inputReadings_read hk hm
    exact ⟨Re, readInput_eq hk, h⟩
  · cases hR

/-! ## The interpretations of uninterpreted functions -/

/-- What the theorems take of the interpretations of an input besides that they are typed: one declaration of each
uninterpreted function gives their types at all type arguments (`SigsFit`), these are the types that the input
declares (`InterpsDeclared`), and their bodies are pure, without quantifiers (`InterpsPure`). -/
structure InterpsFit (R : InputRead) : Prop where
  sigs : R.SigsFit
  declared : Inox.BagInput.InterpsDeclared R
  pure : InterpsPure R.program

theorem _root_.Inox.Semantics.Oracle.AdmitsAll.typingWF {O : Oracle} {P : Program} (h : O.AdmitsAll P)
    (hT : O.Answered) : O.TypingWF P := { hT with admits_iff := Oracle.admits_iff_of_all h }

/-- Evaluation keeps closures admissible in the programs whose bodies type check generically, for an oracle that lists
their lambdas. -/
theorem keepsAdmitted_of_lists {O : Oracle} (hO : O.Sound) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {P : Program} (hAL : O.AdmitsListed P) (hG : GenericBodies P) (hcl : closedTC P = true)
    (hIP : InterpsPure P) : KeepsAdmitted O P :=
  keepsAdmitted_lamsListed hO (hTW P) (hAL.checked hO.toSoundRest (hLL P) fun _ _ h => h).joined.orOpaque
    (hAL.checked hO.toSoundRest (hLL P) fun _ _ h => h).joined.ev (noOpaque_of_typingWF (hTW P)).ev (hLL P)
    (genSig_spec hG) hcl hIP

/-- A program that the input of the certificate gives, with any interpretations of its uninterpreted
functions: that of the input, or that of the input with its bags encoded. -/
def InputProgram (certificate : Logos.Sexp) (P : Program) : Prop :=
  ∃ (R : InputRead) (is : List Interpretation), (readInput certificate = .ok R ∨
    readInput (encodedInput certificate) false false true = .ok R) ∧ P = { R with interps := is }.program

/-! ## The arms -/

/-- The interpretations of the encoded input of `varsWhy`, where they are typed, meet `CallsTyped`: under
total functions, `foResultsCheck` gives them results of first-order types. -/
theorem callsTyped_foResults {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {C : Inox.Input.Coverage}
    {R0 Re : InputRead} (h : foResultsCheck C Re = true)
    (hit : InputRead.InterpsTyped O { Re with interps := Inox.BagInput.allInterps C R0 Re })
    (bs : List Binding) : InputRead.CallsTyped O { Re with interps := Inox.BagInput.allInterps C R0 Re } 0 bs := by
  refine callsTyped_of_foResults hO hTA hit (fun htot T v hv => ?_) bs
  obtain ⟨f, tparams, T0, tps, ps, pts, r, b, hm, hb, hl, rfl, -⟩ := hv
  have htot : Re.total = true := htot
  simp only [foResultsCheck, htot, Bool.not_true, Bool.false_or, List.all_eq_true] at h
  have h := h _ hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h3⟩, h2⟩ := h
  rcases List.mem_append.1 hb with hb | hb
  · have := h2 _ hb
    simpa [hl] using this
  rcases List.mem_append.1 hb with hb | hb
  swap
  · obtain ⟨g, us, qs, pts', r', c, he, hk, -⟩ := Inox.BagInput.mem_genInterps hb
    cases he
    simp only [Inox.BagInput.genKeep, Bool.and_eq_true] at hk
    exact foResTy_tyAt (h3.resolve_left (by simp [hk.1])) _
  · obtain ⟨u, -, he⟩ := List.mem_filterMap.1 hb
    obtain ⟨_, _, _, _, _, _, he', hi⟩ := Inox.BagInput.guardedInterp_spec he
    cases hi
    obtain ⟨-, rfl, -⟩ := Inox.BagInput.encInterp_spec he'
    have ht : tparams = [] := List.eq_nil_of_length_eq_zero hl
    subst ht
    simp only [List.zip_nil_left, tyAt_nil]
    simpa using h1

/-- The variables in the place of the lambdas change none of the types that the input declares. -/
theorem nameLams_sigsFit {is : List Interpretation} : ∀ (ds : List NamedLam) {R : InputRead},
    InputRead.SigsFit { R with interps := is } →
      InputRead.SigsFit { R.nameLams ds with interps := is }
  | [], _, h => h
  | d :: ds, R, h => nameLams_sigsFit ds (R := R.nameLam d) h

/-- The arm of an input linked with the query takes that its bodies type check generically. -/
theorem linkedWhy_generic [ByResults] {n : Nat} {input : Logos.Sexp} {checked : Checked} {r : TermSteps} {R : InputRead}
    (h : (linkedWhy n input checked r R).isSome = true) : genericB R = true := by
  unfold linkedWhy at h
  split at h
  · simp at h
  · next hg => simpa using hg

/-- The check of the arm of the rules, after any other check `b`, refuses inputs of partial functions
where the classes go by results. -/
theorem rulesArm_total [ByResults] {r : TermSteps} {R : InputRead} {L : Link} {b : Bool} {why : String}
    (on : ByResults.on)
    (h : (if !(R.funTysOk && b) then none else
      arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
        r'.guards.all (L.guardSyms R r').contains) why).isSome = true) : R.total = true := by
  split at h
  · simp at h
  · obtain ⟨r', -, h⟩ := List.any_eq_true.mp (arm_isSome h)
    simp only [linkedCheck, Bool.and_eq_true] at h
    have hPL := h.1.2.2
    simp only [perLinkOk, on, ite_true, perLinkCheck, Bool.and_eq_true] at hPL
    exact hPL.1.1.1.1.1.1.1

/-- `InputRead.CallsTyped` doesn't depend on the constraints of the input. -/
theorem callsTyped_addMade {O : Oracle} {R : InputRead} {n : Nat} {vs : List Value} {bs : List Binding}
    (es : List Expr) (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (h : R.CallsTyped O n bs) :
    (R.addMade es).CallsTyped O n bs := by
  simpa only [List.append_nil] using
    callsTyped_vars (R := R) (R' := R.addMade es) (cs := []) rfl rfl rfl rfl rfl rfl hbs h

/-- Neither does what a link says of the variables of the input (`WitFIn`). -/
theorem witFIn_addMade [ByResults] {O : Oracle} {R : InputRead} {L : Link} {vs : List Value} (es : List Expr)
    (h : WitFIn O R L vs) : WitFIn O (R.addMade es) L vs := fun bs hbs =>
  have ⟨h1, h2, h3⟩ := h bs hbs
  ⟨h1, fun d hd => partAt_vars rfl rfl rfl (h2 d hd), callsTyped_addMade es hbs h3⟩

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) [ByResults]
include sound hty hO hEC hRsp hTW

/-- The arm of the rules, of any input `R` and any link `L` of it with the steps, after any other
check `b`. -/
theorem rulesArm_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead} {L : Link}
    {b : Bool} {why : String}
    (h : (if !(R.funTysOk && b) then none else
      arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
        r'.guards.all (L.guardSyms R r').contains) why).isSome = true)
    (hRes : ByResults.on → ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program) :
    ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      KeepsAdmitted O { R with interps := is }.program → SelfsLaws O R is →
      ∀ vs, WitFIn O { R with interps := is } L vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit _ hKA hsl
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨r', hr', h⟩ := List.any_eq_true.mp (arm_isSome h)
    obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
    simp only [linkedCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hrules, ⟨⟨⟨⟨hsrc, hplain⟩, hlink⟩, htyped⟩, hfnT⟩, hPL⟩, hguards⟩ := h
    have hassums := termSteps_parse hr
    exact no_input_solution_rules sound hO hEC hRsp hty hAccept
      (by
        rw [hs1]
        simpa only [markSafe, markRound_fields] using hassums)
      (fun t ht => htrust t (by
        rw [hs2] at ht
        simpa only [markSafe, markRound_fields] using ht)) hsrc _
      hplain hrules hlink htyped hc.1 hfnT (hTW _)
      (fun g hg => List.contains_iff_mem.mp (List.all_eq_true.mp hguards g hg)) hRes
      hPL is hit (hTW _) hKA (hsl.refl hO (hTW _) (typedCheck_selfs htyped))

/-- The arm of an input linked with the query, which the link of any certificate `input` may give:
the one that Logos accepts, or the one of its input with the bags encoded. -/
theorem linkedAt_sound {certificate : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {n : Nat}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead} {L0 : Link}
    (hRes : ByResults.on → R.total = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {tys : InputRead → List (Id × Ty)} {late : List Expr}
    (h : (linkedAt n r R L0 tys late).isSome = true) :
    n ≤ R.vars.length → ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n
          (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro hn is hit hKA hsl vs hcalls
  unfold linkedAt at h
  simp only at h
  obtain ⟨hws, hEw⟩ := witDiffs_ok (R.addParts (chooseParts R r L0)) r
    { L0.addParts (chooseParts R r L0) with outer := n } (tys _) late
  -- which types of variables these are doesn't matter
  generalize tys (R.addParts (chooseParts R r L0)) = tys at h hws hEw
  have htot : ByResults.on → R.total = true := fun on => by
    obtain ⟨r1, L1, -, -, h⟩ := withCalls_isSome h
    have ht : InputRead.total (InputRead.addVarsL _ _) = true := rulesArm_total (R := InputRead.addMade _ late) on h
    rwa [addVarsL_total, (addParts_same _ _).2.1] at ht
  replace hRes := fun on => hRes on (htot on)
  have hRes1 : ∀ ps, ByResults.on → ∀ is : List Interpretation,
      ResultsIf O { R.addParts ps with interps := is }.program := fun ps on is => by
    rw [← addParts_interps, (addParts_same ps _).1]; exact hRes on is
  have hRes2 : ∀ ps ds, ByResults.on → ∀ is : List Interpretation,
      ResultsIf O { (R.addParts ps).addVarsL ds with interps := is }.program := fun ps ds on is => by
    rw [← addVarsL_interps, addVarsL_program]; exact hRes1 ps on is
  refine no_solution_withParts hO hRsp hEC (L := { L0.addParts (chooseParts R r L0) with
      outer := n }) (Qv := fun is => SelfsLaws O R is)
    (chooseParts_ok R r _) hws hEw rfl hn ?_ (fun on is _ _ => hRes1 _ on is) is hit (hTW _) hKA hsl vs hcalls
  intro is hit _ hK hq
  obtain ⟨r1, L1, ⟨ha1, ht1⟩, ⟨hd1, hp1, ho1⟩, h⟩ := withCalls_isSome h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    obtain ⟨r', hr', h⟩ := List.any_eq_true.mp (arm_isSome h)
    obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
    simp only [markSafe, markRound_fields] at hs1 hs2
    simp only [linkedCheck, Bool.and_eq_true] at h
    obtain ⟨⟨hrules, ⟨⟨⟨⟨hsrc, hplain⟩, hlink⟩, htyped⟩, hfnT⟩, hPL⟩, hguards⟩ := h
    have hassums := termSteps_parse hr
    exact fun vs hw hsol => no_input_solution_rules sound hO hEC hRsp hty hAccept
      (by rw [hs1, ha1, hsame.1]; exact hassums)
      (fun t ht => htrust t (by rw [hs2, ht1, hsame.2] at ht; exact ht)) hsrc _
      hplain hrules hlink htyped hc.1 hfnT (hTW _)
      (fun g hg => List.contains_iff_mem.mp (List.all_eq_true.mp hguards g hg)) (hRes2 _ _)
      hPL is ⟨hit.1, hit.2⟩ (hTW _) hK
      ((SelfsLaws.of (R := R)
        (by rw [← addVarsL_interps, addVarsL_program, ← addParts_interps, (addParts_same _ _).1])
        ((addVarsL_ctors _ _).2.trans (addParts_same _ _).2.2.2.1)
        ((addVarsL_props _ _).trans (addParts_props _ _)) hq).refl hO (hTW _) (typedCheck_selfs htyped)) vs
      (fun bs hbs => by rw [hd1, hp1, ho1]; exact witFIn_addMade late hw bs hbs)
      -- the lambdas of the solver that mention the arguments of witnesses
      (inputSolution_addMade late hsol)

/-- The arm of an input linked with the query (`linkedWhy`), whichever link it is. -/
theorem linkedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {n : Nat}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead}
    (hRes : ByResults.on → R.total = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    (h : (linkedWhy n input checked r R).isSome = true) :
    n ≤ R.vars.length → ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n
          (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro hn is hit hKA hsl vs hcalls
  unfold linkedWhy at h
  split at h
  · simp at h
  simp only at h
  -- the input extended by the lambdas that the solver makes, of the same variables and functions
  generalize (madeLams input checked r).filter (fun e =>
    (solverVars (solverVarTys input checked R) [e]).isEmpty) = made at h
  intro hvs
  obtain ⟨-, bs, hbs, -⟩ := id hvs
  replace hvs : InputSolution O { R.addMade made with interps := is } vs :=
    inputSolution_addMade made hvs
  replace hit : InterpsOk O { R.addMade made with interps := is } := ⟨hit.1, hit.2⟩
  replace hKA : KeepsAdmitted O
    ({ R.addMade made with interps := is } : InputRead).program := hKA
  replace hcalls : InputRead.CallsTyped O { R.addMade made with interps := is } n
      (InputRead.bindsOf { R.addMade made with interps := is } vs) := by
    rw [bindsOf_eq (R := { R with interps := is }) hbs] at hcalls
    rw [bindsOf_eq (R := { R.addMade made with interps := is }) hbs]
    exact callsTyped_addMade (R := { R with interps := is }) made hbs hcalls
  replace hsl : SelfsLaws O (R.addMade made) is := hsl
  replace hn : n ≤ (R.addMade made).vars.length := hn
  replace hRes : ByResults.on → (R.addMade made).total = true →
    ∀ is : List Interpretation,
      ResultsIf O { R.addMade made with interps := is }.program := hRes
  refine (?_ : ¬ InputSolution O { R.addMade made with interps := is } vs) hvs
  rcases isSome_orElse h with h | h
  · exact linkedAt_sound sound hty hO hEC hRsp hTW hAccept hr ⟨rfl, rfl⟩ htrust hRes h hn is hit hKA hsl vs hcalls
  · split at h
    · simp at h
    · exact linkedAt_sound sound hty hO hEC hRsp hTW hAccept hr (withOwn_same _ _) htrust hRes h hn is hit hKA hsl vs hcalls

variable (hLL : ∀ P, LamsListed O P (genSig P))
include hLL

/-- The arm of an input whose lambdas are named by variables. -/
theorem namedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead}
    (hRes : ByResults.on → R.total = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    (hAL : ∀ is : List Interpretation, O.AdmitsListed { R with interps := is }.program)
    (h : (namedWhy input checked r R).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      InputRead.SigsFit { R with interps := is } →
      InterpsPure ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold namedWhy at h
  generalize chooseNamed R (Link.choose input checked R r) = ds at h
  cases ds with
  | nil => simp at h
  | cons d ds =>
  dsimp only at h
  generalize d :: ds = ds at h
  split at h
  swap
  · simp at h
  next hd =>
  have hL := linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust (fun on ht is => by
    rw [← nameLams_interps, (nameLams_program ds _).1]
    rw [(nameLams_program ds R).2] at ht
    exact hRes on ht is) h (nameLams_len ds R)
  intro is hit hS hIP hsl
  refine no_solution_nameLams (Qv := fun is => SelfsLaws O (R.nameLams ds) is) hO hEC hRsp hTW ds hd le_rfl hL
    is ⟨hit, hS⟩ ?_ (SelfsLaws.of (by rw [← nameLams_interps, (nameLams_program ds _).1])
      (nameLams_props ds R).2 (nameLams_props ds R).1 hsl)
  obtain ⟨hG, hcl⟩ := genericB_ok (R := { R.nameLams ds with interps := is })
    ((genericB_interps _ _).trans (linkedWhy_generic h)) (by
      exact nameLams_sigsFit ds hS)
  rw [← nameLams_interps, (nameLams_program ds _).1] at hG hcl
  exact keepsAdmitted_of_lists hO hTW hLL (hAL is) hG hcl hIP

/-- The arms of the input with bags. -/
theorem bagsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    (hAA : ∀ Q, O.AdmitsAll Q)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsIf O P) {R0 : InputRead}
    (h : (bagsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit _ vs hs
  unfold bagsWhy at h
  obtain ⟨Re, hmem, h⟩ := List.findSome?_isSome_iff.mp h
  obtain ⟨Rd, hRd, hsigs⟩ := encodedReadings_read hmem
  · simp only at h
    have hRes' : ByResults.on →
        ({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead).total = true →
        ∀ is : List Interpretation,
          ResultsIf O { { Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } with
            interps := is }.program :=
      fun on ht is => hRes on _ ⟨Rd, is, .inr hRd, by rw [hsigs]; rfl⟩ ((totalFns_program _).trans ht)
    generalize ({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead) = Re at h hRes'
    split at h
    · next hbags =>
      simp only [Bool.and_eq_true] at hbags
      obtain ⟨⟨⟨⟨hbags, hcc⟩, hty'⟩, hsig⟩, hnone⟩ := hbags
      exact Inox.BagInput.no_solution_of_encoded hO hRsp (hTW R0.program) (hAA _) hbags hcc hty' is hit.1
        (fun hit' _ =>
          have h : (linkedWhy 0 _ checked r Re).isSome = true := by simpa using h
          have ⟨hG, hcl⟩ := genericB_ok
            (R := { Re with interps := Inox.BagInput.encodedInterps certificate R0 Re })
            ((genericB_interps _ _).trans (linkedWhy_generic h))
            (sigsFitB_ok hsig)
          linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hRes' h (Nat.zero_le _) _ ⟨hit', sigsFitB_ok hsig⟩
            (keepsAdmitted_of_lists hO hTW hLL (hAA _).listed hG hcl (Inox.BagInput.interpsPure_of_merges hty'))
            (encodedSelfsB_sound hnone _) _ (Inox.BagInput.MergeTyped.callsTyped_merges hO (hTW Re.program).toAnswered
              (by simp only [Inox.BagInput.MergeTyped.mergesOnlyCheck, Bool.and_eq_true] at hty'; exact hty'.2) _))
        vs hs
    · simp at h

omit [ByResults] in
/-- The arms of the input with bags whose variables or uninterpreted functions may hold functions. -/
theorem varsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold)
    (hAA : ∀ Q, O.AdmitsAll Q)
    {R0 : InputRead}
    (h : (varsWhy certificate checked r R0).isSome = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit hfit
  unfold varsWhy at h
  obtain ⟨Re, -, h⟩ := List.findSome?_isSome_iff.mp h
  · simp only at h
    generalize ({ Re with contracts := Inox.BagInput.varsContracts certificate R0 Re } : InputRead) = Re at h
    split at h
    · next L C hv =>
      split at h
      · next hK =>
        obtain ⟨⟨⟨hK, hun⟩, hnone⟩, hgu⟩ := by simpa only [Bool.and_eq_true] using hK
        have hchk : Inox.BagInput.guardsUnused C R0 Re = false → Inox.BagInput.queryGuardOk R0 = true ∧
            Inox.Joined.fieldsClassCheck R0.ctors R0.sorts = true ∧
            Inox.BagInput.unintClassOk R0 (Inox.BagInput.queryGT R0) = true ∧
            Inox.BagInput.varsClassOk R0 (Inox.BagInput.queryGT R0) = true ∧
            Inox.BagInput.contractsClassOk R0 (Inox.BagInput.queryGT R0) = true := fun hf => by
          simp only [hf, Bool.false_or, Bool.and_eq_true] at hgu
          exact ⟨hgu.1.1.1.1, hgu.1.1.1.2, hgu.1.1.2, hgu.1.2, hgu.2⟩
        obtain ⟨-, -, -, hGB, hcl⟩ := Inox.BagInput.guardFacts_of_checks hLL hv hK is hfit.declared hfit.sigs hit
        have : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program :=
          keepsAdmitted_of_lists hO hTW hLL (hAA _).listed hGB hcl hfit.pure
        refine Inox.BagInput.no_solution_of_admCheck_any hO hRsp hEC (hTW R0.program).toAnswered hAA hLL hv hK is
          hfit.declared hfit.pure hfit.sigs hit (fun _ => Inox.BagInput.guardTransfer_of_checks hO hRsp hEC
            (hTW R0.program).toAnswered hAA hLL hv hK is hfit.declared hfit.pure hfit.sigs hit hchk)
          fun js O1 h1 h2 h3 h4 hKA hit1 hfit1 => ?_
        let _ : ByResults := ⟨false, [], []⟩
        exact fun vs => linkedWhy_sound sound hty h1 h3 h2 h4 hAccept hr htrust
          (fun on => by cases on) (by simpa using h) (Nat.zero_le _) _ ⟨hit1, hfit1⟩ hKA (selfsB_sound hnone _) vs
          (callsTyped_foResults h1 (h4 Re.program).toAnswered hun hit1 _)
      · simp at h
    · simp at h

/-- The arms of the terms that Logos reads from the certificate. -/
theorem termsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hAL : ∀ P, InputProgram certificate P → O.AdmitsListed P)
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsIf O P)
    (h : (termsWhy certificate checked r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } → SelfsLaws O R0 is →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit hfit hsl
  unfold termsWhy at h
  split at h
  · simp at h
  · next hc =>
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    have htrust : r.TrustedHold := trustOk_sound hty hc
    split at h
    · next R1 sigsAt plain hk =>
      have e0 : R1 = R0 := by
        have := readInput_eq hk
        rw [hR0] at this
        cases this
        rfl
      subst e0
      -- a reading with no solution is one of the input with other simplifications and kinds
      have key : ∀ R ∈ opReadings certificate (inputReadings R1 sigsAt plain),
          ((∀ is : List Interpretation, O.AdmitsListed { R with interps := is }.program) →
            (ByResults.on → R.total = true →
              ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program) →
            ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
              InputRead.SigsFit { R with interps := is } →
              InterpsPure ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
              ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
                ¬ InputSolution O { R with interps := is } vs) →
          ∀ vs, InputRead.CallsChecked O { R1 with interps := is } vs →
            ¬ InputSolution O { R1 with interps := is } vs := by
        intro R hmem hR vs hcalls hs
        obtain ⟨R2, hmem, hsimps⟩ := opReadings_read hmem
        obtain ⟨-, -, -, -, hsigs⟩ := inputReadings_read hk hmem
        have e : ({ R with interps := is } : InputRead) =
            { { R1 with interps := is } with
                sigs := R.sigs, simps := R.simps, reading := R.reading } := by
          rw [hsimps, hsigs]
        have hP : ({ R with interps := is } : InputRead).program = ({ R1 with interps := is } : InputRead).program := by
          rw [e]; rfl
        refine hR (fun is => hAL _ ⟨R1, is, .inl hR0, by rw [hsimps, hsigs]; rfl⟩) (fun on ht is => hRes on _ ⟨R1, is, .inl hR0, by rw [hsimps, hsigs]; rfl⟩
          ((totalFns_program _).trans ht)) is ?_ ?_ (hP ▸ hfit.pure)
          (SelfsLaws.of hP (by have := congrArg (·.sorts) e; simpa using this)
            (by have := congrArg (·.props) e; simpa using this) hsl) vs ?_ ?_
        · rw [e]; exact hit
        · rw [e]; exact hfit.sigs
        · rw [e]
          exact callsTyped_congr (R := { R1 with interps := is }) rfl rfl rfl rfl rfl rfl hcalls
        · rw [e]; exact hs
      rcases isSome_orElse h with h | h
      · rcases isSome_orElse h with h | h
        · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
          exact key R hmem fun hAL hRes is hit hS hIP hsl => by
            obtain ⟨hG, hcl⟩ := genericB_ok (R := { R with interps := is })
              ((genericB_interps _ _).trans (linkedWhy_generic hR)) hS
            exact linkedWhy_sound sound hty hO hEC hRsp hTW hAccept hr htrust hRes hR le_rfl is ⟨hit, hS⟩
              (keepsAdmitted_of_lists hO hTW hLL (hAL is) hG hcl hIP) hsl
        · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
          exact key R hmem fun hAL hRes =>
            namedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr htrust hRes hAL hR
      split at h
      · simp at h
      · next hon =>
        have hAA := hAA (by simpa using hon)
        rcases isSome_orElse h with h | h
        · exact fun vs _ => bagsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr htrust hAA hRes h is hit hfit vs
        · exact fun vs _ => varsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr htrust hAA h is hit hfit vs
    · simp at h

/-- The arms of a reading of the script, closing the typings of the counterexamples or not. -/
theorem foldsWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hAL : ∀ P, InputProgram certificate P → O.AdmitsListed P)
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsIf O P)
    (h : (foldsWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } → SelfsLaws O R0 is →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  unfold foldsWhy at h
  split at h
  · next r hr =>
    rcases isSome_orElse h with h | h
    · exact termsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hAL hAA hRes h hR0
    · split at h
      · simp at h
      · split at h
        · next r' hr' => exact termsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr' hAL hAA hRes h hR0
        · simp at h
  · simp at h

/-- The arms of a reading of the script with hints. -/
theorem hintedWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hAL : ∀ P, InputProgram certificate P → O.AdmitsListed P)
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsIf O P)
    (h : (hintedWhy certificate checked tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } → SelfsLaws O R0 is →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  unfold hintedWhy at h
  rcases isSome_orElse h with h | h
  · exact foldsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hAL hAA hRes h hR0
  · split at h
    · split at h
      · simp at h
      · exact foldsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hAL hAA hRes h hR0
    · simp at h

end

/-- The arms of the input alone. -/
theorem inputWhy_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hTW : ∀ P, O.TypingWF P)
    {certificate : Logos.Sexp} (h : (inputWhy certificate).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InputRead.SigsFit { R0 with interps := is } → ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit hfit
  unfold inputWhy at h
  rw [hR0] at h
  simp only at h
  have hT := hTW (InputRead.program { R0 with interps := is })
  have : InterpsOk O { R0 with interps := is } := ⟨hit, hfit⟩
  rcases isSome_orElse h with h | h
  · exact no_input_solution_of_false hO hEC hRsp hT
      (R := { R0 with interps := is }) (stepGt_sub hO hT) hT.admitsConsts (arm_isSome h)
  · exact no_input_solution_of_ext hO hEC hRsp hT
      (R := { R0 with interps := is }) (stepGt_sub hO hT) hT.admitsConsts (arm_isSome h)

/-- The arm of a reading of an input with quotients, under what the solver assumes of these. -/
theorem quotLinkedWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} (h : (quotLinkedWhy certificate checked' r R).isSome = true)
    (is : List Interpretation) (hAL : O.AdmitsListed ({ R with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R with interps := is })
    (hDecl : Inox.BagInput.InterpsDeclared { R with interps := is })
    (hIP : InterpsPure ({ R with interps := is } : InputRead).program)
    (hA : Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ({ R with interps := is } : InputRead).QuotientsOk O)
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, (Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ∀ v ∈ vs, ({ R with interps := is } : InputRead).Congruent O v) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro vs hC hS
  let _ : ByResults := ⟨false, [], []⟩
  unfold quotLinkedWhy at h
  split at h
  · simp at h
  next hgen =>
  obtain ⟨hG, hcl⟩ := genericB_ok (R := { R with interps := is })
    ((genericB_interps _ _).trans (by simpa using hgen)) hfit
  have : InterpsOk O { R with interps := is } := ⟨hit, hfit⟩
  have := keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP
  dsimp only at h
  obtain ⟨r0, hr0, h⟩ : ∃ r0 ∈ withFactEqvs certificate checked' r, (withCalls _ r0 _ _).isSome = true := by
    simpa only [List.findSome?_isSome_iff] using h
  rw [← (withFactEqvs_same hr0).1] at hassums
  rw [← (withFactEqvs_same hr0).2] at htr
  obtain ⟨r1, L1, ⟨ha1, ht1⟩, -, h⟩ := withCalls_isSome h
  split at h
  · next L es _ =>
    split at h
    · next Q hQ =>
      obtain ⟨r2, hr2, h⟩ := List.any_eq_true.mp (arm_isSome h)
      obtain ⟨r', hr', h⟩ := List.any_eq_true.mp h
      have hr1 : r'.assums = r0.assums ∧ r'.trusted = r0.trusted := by
        obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
        simp only [markSafe, markRound_fields] at hs1 hs2
        rw [← ha1, ← ht1]
        exact ⟨hs1.trans (defChoices_same hr2).1, hs2.trans (defChoices_same hr2).2⟩
      rw [← hr1.1] at hassums
      have hnil : r'.trusted = [] := by rw [hr1.2, htr]
      rw [← quotCheck_interps R is, ← quotClasses_interps R is, ← nestClasses_interps R is,
        ← quotBuilts_interps R is, ← partVars_interps R is, ← linkX_interps R is, ← linkVs_interps R is] at h
      exact no_input_solution_quotients (fun h => by cases h) rfl sound hO hEC hty hTW hAccept hassums
        (fun t ht => by rw [hnil] at ht; cases ht) hQ (linkX_clausesHold hty quotBuilts_reads) h hA
        hDecl hRsp vs hC hS
    · simp at h
  · simp at h

/-- The arm of a reading of an input with quotients, or of the input that has the variables of the
quantifiers that its constraints negate, under what the solver assumes of the quotients. -/
theorem quotNegWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} (h : (quotNegWhy certificate checked' r R).isSome = true)
    (is : List Interpretation) (hAL : O.AdmitsListed ({ R with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R with interps := is })
    (hDecl : Inox.BagInput.InterpsDeclared { R with interps := is })
    (hIP : InterpsPure ({ R with interps := is } : InputRead).program) (hA : InputRead.QuotientsAssumed O { R with interps := is })
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro vs hC hS
  let _ : ByResults := ⟨false, [], []⟩
  unfold InputRead.QuotientsAssumed at hA
  unfold InputRead.CongruentValues at hC
  unfold quotNegWhy at h
  dsimp only at h
  split at h
  swap
  · exact quotLinkedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hassums htr h is hAL hfit hDecl hIP
      (fun hq => (hA hq).1) hit vs hC hS
  next hn =>
  have hn' : negCheck { R with interps := is } = true := (negCheck_interps R is).trans hn
  -- `R.negated` differs from `R` in its variables, its constraints and its simplifications only
  obtain ⟨qs, vars, hshape⟩ := openAll_shape 100 { ({ R with interps := is } : InputRead) with
    query := ({ R with interps := is } : InputRead).final, simps := [] }
  replace hshape := (negated_interps R is).symm.trans hshape
  have hP : ({ R.negated with interps := is } : InputRead).program = ({ R with interps := is } : InputRead).program := by
    rw [hshape]; rfl
  have hgen : genericB R.negated = true := by
    cases hg : genericB R.negated with
    | true => rfl
    | false => simp [quotLinkedWhy, hg] at h
  have hfit' : InputRead.SigsFit { R.negated with interps := is } := by rw [hshape]; exact hfit
  have hit' : InputRead.InterpsTyped O { R.negated with interps := is } := by rw [hshape]; exact hit
  obtain ⟨hG, hcl⟩ := genericB_ok (R := { R.negated with interps := is })
    ((genericB_interps _ _).trans hgen) hfit'
  have := keepsAdmitted_of_lists hO hTW hLL hAL (hP ▸ hG) (hP ▸ hcl) hIP
  have : InterpsOk O { R with interps := is } := ⟨hit, hfit⟩
  obtain ⟨-, vs', hS', hC'⟩ := inputSolution_negated hO hEC hRsp (hTW _) (fun on => by cases on) hn' (fun hq => (hA hq).1) hC hS
  rw [negated_interps] at hS' hC'
  refine quotLinkedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hassums htr h is (hP ▸ hAL) hfit'
    (by rw [hshape]; exact hDecl) (hP ▸ hIP)
    (fun hq => ?_) hit' vs' (fun _ => hC') hS'
  rw [← negated_interps]
  exact (hA (hP ▸ hq)).2 hn'

set_option maxHeartbeats 2000000 in
/-- The arms of the inputs with quotients, under what the solver assumes of these. -/
theorem quotientWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked)
    (h : (quotientWhy certificate checked).isSome = true) {R : InputRead}
    (hR : readInput certificate = .ok R) (is : List Interpretation)
    (hAL : O.AdmitsListed ({ R with interps := is } : InputRead).program)
    (hfit : InterpsFit { R with interps := is })
    (hA : InputRead.QuotientsAssumed O { R with interps := is })
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold quotientWhy at h
  split at h
  · simp at h
  split at h
  · next R0 sigsAt plain hk =>
    cases (readInput_eq hk).symm.trans hR
    dsimp only at h
    split at h
    · next r hr =>
      split at h
      · simp at h
      next htr =>
      obtain ⟨R', hmem, h⟩ := isSome_findSome? h
      have hassums := termSteps_parse hr
      have hp : (quotientRead certificate checked).proof = checked.proof := by
        simp only [quotientRead, quotientReadWith]
        split <;> rfl
      rw [hp] at hassums
      have hs : ∃ sigs rd, R' = { R with sigs := sigs, reading := rd } := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact ⟨_, _, rfl⟩
        obtain ⟨⟨sk, gd⟩, -, hR'⟩ := List.mem_filterMap.mp hm
        dsimp only at hR'
        split at hR'
        · cases hR'
          exact ⟨_, _, rfl⟩
        · cases hR'
      obtain ⟨sigs, rd, rfl⟩ := hs
      -- a solution and the assumption don't read the kinds
      have hA' : InputRead.QuotientsAssumed O
          { ({ R with sigs := sigs, reading := rd } : InputRead) with interps := is } :=
        quotientsAssumed_kinds (R := { R with interps := is }) (sigs := sigs) (reading := rd) hA
      have htr : r.trusted = [] := by simpa using htr
      have := quotNegWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hassums htr h is hAL hfit.sigs hfit.declared hfit.pure hA' hit
      exact fun vs hC => this vs (congruentValues_kinds hC)
    · simp at h
  · simp at h

/-! ## The theorem -/

/-- What the verdict says, with either classes of function values: where these go by results, the
semantics gives the types of functions to the values of the classes (`ResultsIf`). -/
theorem inputSolutionWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P)) [ByResults]
    {certificate : Logos.Sexp}
    (hAL : ∀ P, InputProgram certificate P → O.AdmitsListed P)
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      Inox.Joined.totalFns P = true → ResultsIf O P)
    (h : (inputSolutionWhy certificate).isSome = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hi hA hfit vs hC hc
  have hit := interpsTyped_of hO hi hc
  unfold inputSolutionWhy at h
  rcases isSome_orElse h with h | h
  · exact inputWhy_sound hO hEC hRsp hTW h hR is hit hfit.sigs vs
  split at h
  · next checked hAccept =>
    rcases isSome_orElse h with h | h
    · exact quotientWhy_sound sound hty hO hEC hRsp hTW hLL hAccept h hR is (hAL _ ⟨R, is, .inl hR, rfl⟩) hfit hA hit vs hC
    obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
    exact hintedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hAL hAA hRes h hR is hit hfit
      (.inl (quotLawsOf_assumed hA)) vs hc
  · cases h

/-- `solutionWhyWith` is `inputSolutionWhy` with some types whose codes are all the integers. -/
theorem solutionWhyWith_some {on : Bool} {certificate : Logos.Sexp}
    (h : (solutionWhyWith on certificate).isSome = true) :
    ∃ Ts Ls, (inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate).isSome = true := by
  simp only [solutionWhyWith] at h
  generalize hT : fullsOf on certificate = Ts at h
  generalize hL : loosesOf on certificate = Ls at h
  cases h1 : inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate with
  | some s => exact ⟨Ts, Ls, by rw [h1]; rfl⟩
  | none =>
    rw [h1] at h
    cases hE : Ts.isEmpty with
    | true => simp [hE] at h
    | false => exact ⟨[], Ls, by simpa [hE] using h⟩

/-- The input that a certificate reads has no solution where `certify` holds of it: no values of
its variables, of their types, make its constraints hold in its program, whatever the
interpretations of its uninterpreted functions, of their types, which are those that the input
declares, and with pure bodies (`InterpsFit`), where the solver's assumption of its quotients holds, if
it has some (`InputRead.QuotientsAssumed`). The function values of these values are congruent, if the
input has quotients (`InputRead.CongruentValues`). Its other hypotheses are the soundness
of Logos and that its evaluation preserves types, and that the oracle gives the semantics: it is
sound, answers extensional equalities as their definitions do, it respects the equality of values,
it answers `true` only to the questions whose definitions determine their answers, it admits every
closure, and it lists the lambdas of the functions of programs. Where functions
are total, as under `--assume-checked`, it also assumes of the solution that the front-end has checked
the calls of the input (`InputRead.CallsTyped`). -/
theorem certify_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  obtain ⟨Ts, Ls, h⟩ := solutionWhyWith_some (on := false) (certificate := shareTuples certificate) h
  let _ : ByResults := ⟨false, Ts, Ls⟩
  exact inputSolutionWhy_sound sound hty hO hEC hRsp (fun P => (hAA P).typingWF hTA) hLL
    (fun P _ => (hAA P).listed) (fun _ => hAA) (fun on => by cases on) h
    ((readInput_shareTuples certificate _ _ _).trans hR)

/-- Values of the variables of the input, of their types as in `InputSolution`, that make each
constraint hold with its comparisons in positive positions read by `σ` (`Inox.Polarity.strengthen`),
where the constraint as it is read has a truth. -/
def StrengthenedSolution (O : Oracle) (R : InputRead) (σ : Expr → Expr) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true ∧ isFnTy T = true)) vs
    (R.vars.map fun p => R.tyOf p.1 p.2) ∧
    ∃ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ R.query, (∃ n, ftruth noGraph O R.program n (Env.Env [] bs) (Inox.Polarity.strengthen σ q) = .Ok true) ∧
        ∃ m b, ftruth noGraph O R.program m (Env.Env [] bs) q = .Ok b

/-- A strengthened solution is a solution: each constraint that holds with its comparisons in
positive positions read by `σ`, whose truth implies theirs, holds where it has a truth
(`Inox.Polarity.posR_truth`). -/
theorem inputSolution_of_strengthened {O : Oracle} (hO : O.Sound) {R : InputRead} {σ : Expr → Expr}
    (hσ : Inox.Polarity.LeafUp (Inox.Polarity.ByS σ) O R.program) {vs : List Value}
    (h : StrengthenedSolution O R σ vs) : InputSolution O R vs := by
  obtain ⟨h1, bs, hbs, hq⟩ := h
  refine ⟨h1, bs, hbs, fun q hmem => ?_⟩
  obtain ⟨⟨n, hn⟩, m, b, hm⟩ := hq q hmem
  have hb := Inox.Polarity.posR_truth hO hσ (Inox.Polarity.posR_strengthen σ q) hn hm
  exact ⟨m, hb ▸ hm⟩

/-- **`certify_sound` under intensional equality.** Where the solver compares functions as they
are written (`function-equality intensional`), by a relation that implies their extensional
equality, the input reads its comparisons extensionally only where its constraints have them in
positive positions and the bodies of its functions have none (`Inox.Polarity.positiveOnly`), so
that `strengthen σ` reads each of them by `σ` (`Inox.Polarity.positiveOnly_strengthen`). Under the
hypotheses of `certify_sound`, for every reading `σ` of the comparisons whose truth implies theirs
(`Inox.Polarity.LeafUp`), no values of the variables make the constraints, with their comparisons
read by `σ`, hold, where the constraints as they are read have a truth. -/
theorem certify_sound_strengthened {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ∀ σ, Inox.Polarity.LeafUp (Inox.Polarity.ByS σ) O { R with interps := is }.program →
          ¬ StrengthenedSolution O { R with interps := is } σ vs :=
  fun is hi hA hfit vs hC hc _ hσ hs =>
    certify_sound sound hty hO hEC hRsp hTA hAA hLL h hR is hi hA hfit vs hC hc
      (inputSolution_of_strengthened hO hσ hs)

/-- `certify_sound` for `certifyTotal`, where the questions about the types of the closures that the
programs of the input may use are determined (`TypesDetR`), where functions are total and evaluation
gives values that the semantics admits (`KeepsAdmitted`), as they are where the program is
admissible: no oracle determines them for every program (a lambda whose termination depends on the
negation of itself has none). -/
theorem certifyTotal_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P)
    (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp}
    (hAL : ∀ P, InputProgram (shareTuples certificate) P → O.AdmitsListed P)
    (hD : ∀ P, InputProgram (shareTuples certificate) P →
      Inox.Joined.totalFns P = true → KeepsAdmitted O P → TypesDetR O P)
    (h : certifyTotal certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  obtain ⟨Ts, Ls, h⟩ := solutionWhyWith_some (on := true) (certificate := shareTuples certificate) h
  let _ : ByResults := ⟨true, Ts, Ls⟩
  exact inputSolutionWhy_sound sound hty hO hEC hRsp hTW hLL hAL (fun off => by cases off)
    (fun on P hP ht _ => resultsOk_of_det hO (hTW P) on (hD P hP ht ‹_›)) h
    ((readInput_shareTuples certificate _ _ _).trans hR)

/-- What the quantifiers of `certifyTotal_sound` range over: its hypotheses hold of the oracle
`noAsmOracle`, which admits exactly the closures that assume nothing, those whose evaluation comes
to no `PropAssume` and so reads no answers of the oracle, given the safe functions of the program
(`noAsmV (safeAll P)`, in a program whose functions are total). Every oracle that the typings
need admits these closures (`Oracle.TypingWF.admits`), and no oracle that admits all closures has
determined types (`not_all_admits_typesDet`). It takes that this oracle admits the closures of the
lambdas of the programs of the input (`hAL`), as it does where these assume nothing
(`admitsListed_noAsm`). So, where `certifyTotal` holds of a certificate, there are no
interpretations of its uninterpreted functions and values of its variables, typed with the closures
that assume nothing, that make its constraints hold. -/
theorem certifyTotal_sound_noAsm (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp}
    (hAL : ∀ P, InputProgram (shareTuples certificate) P → noAsmOracle.AdmitsListed P)
    (h : certifyTotal certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes noAsmOracle { R with interps := is } →
      InputRead.QuotientsAssumed noAsmOracle { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues noAsmOracle { R with interps := is } vs →
        InputRead.CallsChecked noAsmOracle { R with interps := is } vs →
        ¬ InputSolution noAsmOracle { R with interps := is } vs :=
  certifyTotal_sound sound hty noAsmOracle_sound noAsmOracle_extCoherent noAsmOracle_respects
    noAsmOracle_typingWF lamsListed_noAsm hAL (fun P _ ht _ => noAsmOracle_typesDetR (by
      obtain ⟨_, _, _, _, _, ft⟩ := P
      cases ft <;> simp_all [Joined.totalFns, progPartial])) h hR

/-- Semantic version of `certify_sound`: where `certify` holds of a certificate, no values of
its variables, of their types, make its decided constraints hold in its program (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), whatever the interpretations of its uninterpreted
functions, of their types. -/
theorem certify_sound_sem {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ DecidedSolution O { R with interps := is } vs :=
  fun is hi hA hfit vs hC hc hs => certify_sound sound hty hO hEC hRsp hTA hAA hLL h hR is hi hA hfit vs hC hc
    ((inputSolution_iff hO ((hAA R.program).typingWF hTA)).2 hs)

/-- `certify_sound` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes Oracle.listing { R with interps := is } →
      InputRead.QuotientsAssumed Oracle.listing { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues Oracle.listing { R with interps := is } vs →
        InputRead.CallsChecked Oracle.listing { R with interps := is } vs →
        ¬ InputSolution Oracle.listing { R with interps := is } vs :=
  certify_sound sound hty Oracle.listing_sound Oracle.listing_extCoherent Oracle.listing_respects
    (admitting_typingDet equivClosed_all) (fun _ _ _ => rfl) lamsListed_listing h hR

/-- `certify_sound_sem` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended_sem (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp} (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), InputRead.InterpsOfTypes Oracle.listing { R with interps := is } →
      InputRead.QuotientsAssumed Oracle.listing { R with interps := is } →
      InterpsFit { R with interps := is } →
      ∀ vs, InputRead.CongruentValues Oracle.listing { R with interps := is } vs →
        InputRead.CallsChecked Oracle.listing { R with interps := is } vs →
        ¬ DecidedSolution Oracle.listing { R with interps := is } vs :=
  certify_sound_sem sound hty Oracle.listing_sound Oracle.listing_extCoherent Oracle.listing_respects
    (admitting_typingDet equivClosed_all) (fun _ _ _ => rfl) lamsListed_listing h hR

end Inox.Certify
