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
public import Inox.BagInput.GuardedLinked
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

theorem linkedOpen_isSome [TypedLams] [ByResults] {n : Nat} {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {R : InputRead} (h : (linkedOpen n certificate checked r R).isSome = true) :
    ∃ r', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧
      (linkedWhy n certificate checked r' R).isSome = true := by
  unfold linkedOpen at h
  obtain ⟨r', hm, h'⟩ := List.findSome?_isSome_iff.mp h
  split at hm
  · obtain rfl := List.mem_singleton.mp hm
    exact ⟨r', ⟨rfl, rfl⟩, h'⟩
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, withVars_same _ _, h'⟩
    · obtain rfl := List.mem_singleton.mp hm
      exact ⟨r', ⟨rfl, rfl⟩, h'⟩

/-- `linkedOpen_isSome`, or else the arm with the lambdas that the solver makes renamed by `ren` (`renLams`), of the steps
whose lambdas read constants defined as others as these (`withConstDefs`). -/
theorem linkedOpenRen_isSome [TypedLams] [ByResults] {n : Nat} {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {R : InputRead} {ren : List (Id × Id)}
    (h : (linkedOpen n certificate checked r R <|>
      linkedWhy n certificate checked (withConstDefs r) R [] [] [] none none ren).isSome = true) :
    ∃ r' ren', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧
      (linkedWhy n certificate checked r' R [] [] [] none none ren').isSome = true := by
  rcases isSome_orElse h with h | h
  · obtain ⟨r', hs, h⟩ := linkedOpen_isSome h
    exact ⟨r', [], hs, h⟩
  · exact ⟨_, ren, withConstDefs_same r, h⟩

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

theorem answering_same (r : TermSteps) (ans : List Semantics.Id) :
    (r.answering ans).assums = r.assums ∧ (r.answering ans).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The steps with the functions of `Link.withDispatchers`, where there are some, have the same assumptions. -/
theorem Link.withDispatchers_getD (R : InputRead) (r : TermSteps) (L : Link) :
    ((L.withDispatchers R r).getD r).assums = r.assums ∧ ((L.withDispatchers R r).getD r).trusted = r.trusted := by
  cases h : L.withDispatchers R r with
  | none => exact ⟨rfl, rfl⟩
  | some r' => exact Link.withDispatchers_same h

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
    {f : TermSteps → Link → Option String} {eqvs : Bool} (h : (withCalls R r L f eqvs).isSome = true) :
    ∃ r' L', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧
      (L'.dw = L.dw ∧ L'.parts = L.parts ∧ L'.outer = L.outer ∧ L'.lets = L.lets) ∧ (f r' L').isSome = true := by
  have calls : ∀ {l : List (Bool × Bool)}, (l.findSome? fun (all, eqvs) =>
      (L.withCalls R r all eqvs).bind fun p => withDispatchers R p.1 p.2 f).isSome = true →
      ∃ r' L', (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧
        (L'.dw = L.dw ∧ L'.parts = L.parts ∧ L'.outer = L.outer ∧ L'.lets = L.lets) ∧ (f r' L').isSome = true := fun h => by
    obtain ⟨_, _, h⟩ := isSome_findSome? h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨⟨r', L'⟩, hp, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := Link.withCalls_same hp
    obtain ⟨r'', h3, h⟩ := withDispatchers_isSome (f := f) (by rw [hs]; rfl)
    exact ⟨r'', L', ⟨h3.1.trans h1.1, h3.2.trans h1.2⟩, h2, h⟩
  rcases isSome_orElse h with h | h
  · exact calls h
  · rcases isSome_orElse h with h | h
    · obtain ⟨r', h1, h⟩ := withDispatchers_isSome h
      exact ⟨r', L, h1, ⟨rfl, rfl, rfl, rfl⟩, h⟩
    · exact calls h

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
theorem inputReadingsAll_read {certificate : Logos.Sexp} {R0 : InputRead} {sigsAt : SigsAt}
    {plain : List (Expr × List Simplified.Step)}
    (h : readInputKinds certificate = .ok (R0, sigsAt, plain)) {R : InputRead}
    (hR : R ∈ inputReadingsAll R0 sigsAt plain) :
    ∃ sk gd ps, readInput certificate sk gd ps = .ok R ∧
      R = { R0 with sigs := R.sigs, simps := R.simps, reading := R.reading } := by
  rcases List.mem_cons.mp hR with rfl | hR
  · exact ⟨false, false, true, readInput_eq h, rfl⟩
  rcases List.mem_cons.mp hR with rfl | hR
  · refine ⟨false, false, false, ?_, rfl⟩
    unfold readInput
    rw [h]
    rfl
  · obtain ⟨⟨sk, gd⟩, hk, hR⟩ := List.mem_filterMap.mp (kindInputs_all hR)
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
    have hm : R ∈ inputReadingsAll Re sigsAt plain := by
      rcases List.mem_cons.mp hR with rfl | h
      · exact .head _
      · exact .tail _ (.tail _ h)
    obtain ⟨_, _, _, -, h⟩ := inputReadingsAll_read hk hm
    exact ⟨Re, readInput_eq hk, h⟩
  · cases hR

/-! ## The interpretations of uninterpreted functions -/

/-- What the theorems take of the interpretations of an input besides that they are typed: one declaration of each
uninterpreted function gives their types at all type arguments (`SigsFit`), these are the types that the input
declares (`InterpsDeclared`), and their lambdas declare the types that they capture (`InterpsWf`). Their bodies may
have quantifiers, and assume propositions. -/
structure InterpsFit (R : InputRead) : Prop where
  sigs : R.SigsFit
  declared : Inox.BagInput.InterpsDeclared R
  wf : InterpsWf R.program

/-- What the arms of inputs whose bags the encoders of the certificate made datatypes ask of the interpretations `is`
of the input `R0`: pure bodies, or bodies as `QuantInterpsOk` asks at the coverage of the certificate, which may have
quantifiers. These arms evaluate the bodies in the program of the encoded input too, and in that of the guarded
interpretations, where a quantifier may range over other values. It asks nothing where the input has no bags. -/
def BagInterpsOk (certificate : Logos.Sexp) (R0 : InputRead) (is : List Interpretation) : Prop :=
  Inox.BagInput.encoderSymbols certificate "bags" ≠ [] →
    InterpsPure ({ R0 with interps := is } : InputRead).program ∨
      ∀ Re L C, Inox.BagInput.varsOf certificate R0 Re = some (L, C) → Inox.BagInput.QuantInterpsOk C R0 Re is

/-- The encoders made datatypes of the bags of an input that `varsOf` covers. -/
theorem encoderSymbols_of_varsOf {certificate : Logos.Sexp} {R0 Re : InputRead}
    {p : Inox.BagInput.BagLink × Inox.Input.Coverage}
    (h : Inox.BagInput.varsOf certificate R0 Re = some p) : Inox.BagInput.encoderSymbols certificate "bags" ≠ [] := by
  intro h0
  simp [Inox.BagInput.varsOf, h0, Inox.BagInput.linkOf] at h

/-- An oracle without opaque closures admits what any input says of it. -/
theorem _root_.Inox.Joined.InterpsOk.of_full {O : Oracle} {R : InputRead} (hTW : O.TypingFull R.program)
    (h : R.InterpsTyped O) (hf : R.SigsFit) : InterpsOk O R :=
  ⟨h, hf, fun _ => hTW.noOpaque, fun h => absurd hTW.noOpaque h, fun h => absurd hTW.noOpaque h⟩

/-- Evaluation keeps closures admissible in the programs whose bodies type check generically, for an oracle that lists
their lambdas. -/
theorem keepsAdmitted_of_lists {O : Oracle} (hO : O.Sound) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {P : Program} (hAL : O.AdmitsListed P) (hG : GenericBodies P) (hcl : closedTC P = true)
    (hIP : InterpsWf P) (hAs : AsmsAlike O P) : KeepsAdmitted O P :=
  keepsAdmitted_lamsListed hO (hTW P) (hAL.checked hO.toSoundRest (hLL P) fun _ _ h => h).joined.orOpaque
    (hAL.checked hO.toSoundRest (hLL P) fun _ _ h => h).joined.ev (hTW P).noOpaque.ev (hLL P)
    (genSig_spec hG) hcl hIP hAs

/-- A program that the input of the certificate gives, with any interpretations of its uninterpreted
functions: that of the input, or that of the input with its bags encoded. -/
def InputProgram (certificate : Logos.Sexp) (P : Program) : Prop :=
  ∃ (R : InputRead) (is : List Interpretation), (readInput certificate = .ok R ∨
    readInput (encodedInput certificate) false false true = .ok R) ∧ P = { R with interps := is }.program

/-- The inputs whose programs the theorems of the certificate evaluate what its functions assume in: its own, with the
interpretations `is` of its uninterpreted functions, and those with its bags encoded, with the interpretations that the check
gives them (`Inox.BagInput.encodedInterps`). -/
inductive AssumedInput (certificate : Logos.Sexp) (is : List Interpretation) : InputRead → Prop
  | given {R : InputRead} (h : readInput certificate = .ok R) : AssumedInput certificate is { R with interps := is }
  | encoded {R0 Re : InputRead} (h0 : readInput certificate = .ok R0) (h : Re ∈ encodedReadings certificate) :
    AssumedInput certificate is { ({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead) with
      interps := Inox.BagInput.encodedInterps certificate R0
        { Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } }

/-- **The assumptions about function values that the functions of the input make hold alike of equal
function values**, with the interpretations `is` of its uninterpreted functions: the condition of the theorems of the
certificates. It holds of the inputs whose functions assume nothing about function values (`asmsAlike_of_fixed`). -/
def AssumptionsAlike (O : Oracle) (certificate : Logos.Sexp) (is : List Interpretation) : Prop :=
  ∀ c ∈ certificatesOf certificate, ∀ R, AssumedInput c is R → AsmsAlike O R.program

/-! ## The arms -/

/-- Type arguments keep the results of a type of function values of `plainResTy`. -/
theorem plainResTy_tyAt {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : plainResTy T = true)
    (σ : List (Id × Ty)) :
    Inox.Joined.fnResTy (tyAt σ T) = Inox.Joined.fnResTy T ∧ foResTy cs ss (tyAt σ T) = foResTy cs ss T := by
  cases T <;> simp only [plainResTy, Bool.false_eq_true] at h <;>
    simp only [tyAt, Inox.TypeSubst.dsubst, Inox.Joined.fnResTy, foResTy,
      Inox.TypeSubst.dsubst_plain _ h, and_self]

/-- The interpretations of the encoded input of `varsWhy`, where they are typed, meet `CallsTyped`: under
total functions, `fnResultsCheck` gives them results without functions, or of types whose function values have
results of their types (`Inox.Joined.callsTyped_of_closed`). -/
theorem callsTyped_fnResults {O : Oracle} (hO : O.Sound) {C : Inox.Input.Coverage} {R0 R1 Re : InputRead}
    [hKA : KeepsAdmitted O
      ({ Inox.BagInput.refinedIn C R1 Re with interps := Inox.BagInput.allInterps C R0 Re } : InputRead).program]
    (hTW : O.TypingWF
      ({ Inox.BagInput.refinedIn C R1 Re with interps := Inox.BagInput.allInterps C R0 Re } : InputRead).program)
    (h : fnResultsCheck C Re = true)
    (hit : InputRead.InterpsTyped O
      { Inox.BagInput.refinedIn C R1 Re with interps := Inox.BagInput.allInterps C R0 Re })
    (bs : List Binding) :
    InputRead.CallsTyped O { Inox.BagInput.refinedIn C R1 Re with interps := Inox.BagInput.allInterps C R0 Re } 0 bs := by
  unfold fnResultsCheck at h
  generalize fnResultTys C Re = L at h
  cases htot0 : Re.total with
  | false => intro htot; exact absurd ((show Re.total = true from htot).symm.trans htot0) (by simp)
  | true =>
  simp only [fnResultsCheckWith, htot0, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hcl, h⟩ := h
  refine Inox.Joined.callsTyped_of_closed hO hTW (Inox.Joined.closedTysB_sound hcl) (fun htot T v hv => ?_) bs
  have hres : resInB Re.ctors Re.sorts L T = true := by
    obtain ⟨f, tparams, T0, tps, ps, pts, r, b, hm, hb, hl, rfl, -⟩ := hv
    have h := h _ hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    rcases List.mem_append.1 hb with hb | hb
    · have := h2 _ hb
      simpa [hl] using this
    rcases List.mem_append.1 hb with hb | hb
    swap
    · obtain ⟨g, us, qs, pts', r', c, he, hk, -⟩ := Inox.BagInput.mem_genInterps hb
      cases he
      simp only [Inox.BagInput.genKeep, Bool.and_eq_true] at hk
      rcases h3 with (h3 | h3) | ⟨hp, h3⟩
      · simp [hk.1] at h3
      · simp only [resInB, foResTy_tyAt h3, Bool.true_or]
      · obtain ⟨e1, e2⟩ := plainResTy_tyAt (cs := Re.ctors) (ss := Re.sorts) hp (tparams.zip (Inox.Encoded.encTys C.names us))
        unfold resInB; rw [e1, e2]; exact h3
    · obtain ⟨u, -, he⟩ := List.mem_filterMap.1 hb
      obtain ⟨_, _, _, _, _, _, he', hi⟩ := Inox.BagInput.guardedInterp_spec he
      cases hi
      obtain ⟨-, rfl, -⟩ := Inox.BagInput.encInterp_spec he'
      have ht : tparams = [] := List.eq_nil_of_length_eq_zero hl
      subst ht
      simp only [List.zip_nil_left, tyAt_nil]
      simpa using h1
  obtain ⟨f, tparams, T0, tps, ps, pts, r, b, hm, hb, hl, rfl, rfl⟩ := hv
  obtain ⟨hFT, -, hRR⟩ := hit.2.2 f tparams T0 hm tps ps pts r b hb hl
  refine ⟨?_, fun xs n r hx ha => ?_⟩
  · revert hres
    cases tyAt (tparams.zip tps) T0 <;> simp [resInB, foResTy, Inox.Joined.fnResTy]
  have hargs := argsOf_of_clo hO hFT hx
  refine ⟨hRR (by simp [InputRead.refinedAt, Inox.BagInput.refinedIn, htot0]) xs hargs n r ha, ?_⟩
  simp only [resInB, Bool.or_eq_true] at hres
  rcases hres with hf | hU
  · left
    have hFT := hFT.2
    generalize tyAt (tparams.zip tps) T0 = T at *
    cases T <;> simp only [foResTy, Bool.false_eq_true] at hf
    · exact ofTy_nf (ofTy_of_base _ ((hFT.2 xs hargs).answer hTW.toAnswered n r ha).1) hf
    · exact ofTy_nf (ofTy_of_base _ ((hFT.2 xs hargs).answer hTW.toAnswered n r ha).1) hf
  · right
    obtain ⟨U, hU, hm⟩ := (Option.any_eq_true _ _).1 hU
    exact ⟨U, hU, Inox.Joined.memTy_mem hm⟩

/-- The variables in the place of the lambdas change none of the types that the input declares. -/
theorem nameLams_sigsFit {is : List Interpretation} : ∀ (ds : List NamedLam) {R : InputRead},
    InputRead.SigsFit { R with interps := is } →
      InputRead.SigsFit { R.nameLams ds with interps := is }
  | [], _, h => h
  | d :: ds, R, h => nameLams_sigsFit ds (R := R.nameLam d) h

/-- The variables in the place of the lets change none of the types that the input declares. -/
theorem nameLets_sigsFit {is : List Interpretation} : ∀ (ds : List NamedLet) {R : InputRead},
    InputRead.SigsFit { R with interps := is } →
      InputRead.SigsFit { R.nameLets ds with interps := is }
  | [], _, h => h
  | d :: ds, R, h => nameLets_sigsFit ds (R := R.nameLet d) h

/-- The arm of an input linked with the query takes that its bodies type check generically. -/
theorem linkedWhy_generic [TypedLams] [ByResults] {n : Nat} {input : Logos.Sexp} {checked : Checked} {r : TermSteps} {R : InputRead} {own0 : List (Id × Id)} {lets : List (Id × Expr)} {inner : List (Eo.Term × Expr)} {first : Option (Thunk Link)} {caps : Option Bool}
    {ren : List (Id × Id)}
    (h : (linkedWhy n input checked r R own0 lets inner first caps ren).isSome = true) : genericB R = true := by
  unfold linkedWhy at h
  split at h
  · simp at h
  · next hg => simpa using hg

/-- The check of the arm of the rules, after any other check `b`, refuses inputs of partial functions
where the classes go by results. -/
theorem rulesArm_total [TypedLams] [ByResults] {r : TermSteps} {R : InputRead} {L : Link} {b : Bool} {why : String}
    (on : ByResults.on)
    (h : (if !(R.funTysOk && b) then none else
      arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
        r'.guards.all (L.guardSyms R r').contains) why).isSome = true) : (R.total != ByResults.anyLoose) = true := by
  split at h
  · simp at h
  · obtain ⟨r', -, h⟩ := List.any_eq_true.mp (arm_isSome h)
    simp only [linkedCheck, Bool.and_eq_true] at h
    have hPL := h.1.2.2
    simp only [perLinkOk, on, ite_true, perLinkCheck, Bool.and_eq_true] at hPL
    have h := hPL.1.1.1.1.1.1.1
    split at h
    · next hl => rw [hl, show R.total = false by simpa using (Bool.and_eq_true_iff.mp h).1]; rfl
    · next hl => rw [Bool.eq_false_iff.mpr hl, h]; rfl

/-- `InputRead.CallsTyped` doesn't depend on the constraints of the input. -/
theorem callsTyped_addMade {O : Oracle} {R : InputRead} {n : Nat} {vs : List Value} {bs : List Binding}
    (es : List Expr) (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (h : R.CallsTyped O n bs) :
    (R.addMade es).CallsTyped O n bs := by
  simpa only [List.append_nil] using
    callsTyped_vars (R := R) (R' := R.addMade es) (cs := []) rfl rfl rfl rfl rfl rfl hbs h

/-- Neither does what a link says of the variables of the input (`WitFIn`). -/
theorem witFIn_addMade [ByResults] {O : Oracle} {R : InputRead} {L : Link} {vs : List Value} (es : List Expr)
    (h : WitFIn O R L vs) : WitFIn O (R.addMade es) L vs := fun bs hbs =>
  have ⟨h1, h2, h3, h4⟩ := h bs hbs
  ⟨h1, fun d hd => partAt_vars rfl rfl rfl (h2 d hd), callsTyped_addMade es hbs h3, h4⟩

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) [ByResults]
include sound hty hO hEC hRsp hTW

/-- The arm of the rules, of any input `R` and any link `L` of it with the steps, after any other
check `b`. -/
theorem rulesArm_sound [TypedLams] {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (htrust : r.TrustedHold) {R : InputRead} {L : Link}
    {b : Bool} {why : String}
    (h : (if !(R.funTysOk && b) then none else
      arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L &&
        r'.guards.all (L.guardSyms R r').contains) why).isSome = true)
    (hRes : ByResults.on → ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program) :
    ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      KeepsAdmitted O { R with interps := is }.program →
      O.TypesLams ({ R with interps := is } : InputRead).program TypedLams.lams → SelfsLaws O R is →
      ∀ vs, WitFIn O { R with interps := is } L vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit _ hKA hTl hsl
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
      hPL is hit (hTW _) hKA hTl (hsl.refl hO (hTW _) (typedCheck_selfs htyped))

/-- The arm of an input linked with the query, which the link of any certificate `input` may give:
the one that Logos accepts, or the one of its input with the bags encoded. -/
theorem linkedAt_sound [TypedLams] {certificate : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {n : Nat}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead} {L0 : Link}
    (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {tys : InputRead → List (Id × Ty)} {late : List Expr} {lets : List (Id × Expr)}
    (h : (linkedAt n r R L0 tys late lets).isSome = true) :
    n ≤ R.vars.length → ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program →
      O.TypesLams ({ R with interps := is } : InputRead).program TypedLams.lams → SelfsLaws O R is →
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n
          (InputRead.bindsOf { R with interps := is } vs) →
        (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ lets,
            LetAt O ({ R with interps := is } : InputRead).program (bs ++ cs) p) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro hn is hit hKA hTl hsl vs hcalls hlets
  unfold linkedAt at h
  simp only at h
  have hws := witDiffs_ok (R.addParts (chooseParts R r L0)) r
    { L0.addParts (chooseParts R r L0) with outer := n, lets := lets } (tys (R.addParts (chooseParts R r L0)))
    (comparedLams (R.addParts (chooseParts R r L0)) r (tys (R.addParts (chooseParts R r L0))) late)
  -- which types of variables these are doesn't matter, nor which lambdas the witnesses compare
  generalize tys (R.addParts (chooseParts R r L0)) = tys at h hws
  generalize comparedLams (R.addParts (chooseParts R r L0)) r tys late = compared at h hws
  have htot : ByResults.on → (R.total != ByResults.anyLoose) = true := fun on => by
    obtain ⟨r1, L1, -, -, h⟩ := withCalls_isSome h
    have ht : (InputRead.total (InputRead.addVarsL _ _) != ByResults.anyLoose) = true := rulesArm_total (R := InputRead.addMade _ late) on h
    rwa [addVarsL_total, (addParts_same _ _).2.1] at ht
  replace hRes := fun on => hRes on (htot on)
  have hRes1 : ∀ ps, ByResults.on → ∀ is : List Interpretation,
      ResultsIf O { R.addParts ps with interps := is }.program := fun ps on is => by
    rw [← addParts_interps, (addParts_same ps _).1]; exact hRes on is
  have hRes2 : ∀ ps ds, ByResults.on → ∀ is : List Interpretation,
      ResultsIf O { (R.addParts ps).addVarsL ds with interps := is }.program := fun ps ds on is => by
    rw [← addVarsL_interps, addVarsL_program]; exact hRes1 ps on is
  have hTl2 : ∀ ps ds (is : List Interpretation),
      O.TypesLams ({ R with interps := is } : InputRead).program TypedLams.lams →
        O.TypesLams ({ (R.addParts ps).addVarsL ds with interps := is } : InputRead).program TypedLams.lams :=
    fun ps ds is h => by
      rw [← addVarsL_interps, addVarsL_program, ← addParts_interps, (addParts_same ps _).1]; exact h
  refine no_solution_withParts hO hRsp hEC (L := { L0.addParts (chooseParts R r L0) with
      outer := n, lets := lets }) (Qv := fun is => SelfsLaws O R is ∧
      O.TypesLams ({ R with interps := is } : InputRead).program TypedLams.lams)
    (chooseParts_ok R r _) hws rfl hn ?_ (fun on is _ _ => hRes1 _ on is) is hit (hTW _) hKA ⟨hsl, hTl⟩ vs hcalls hlets
  intro is hit _ hK ⟨hq, hTl⟩
  obtain ⟨r1, L1, ⟨ha1, ht1⟩, ⟨hd1, hp1, ho1, hlt1⟩, h⟩ := withCalls_isSome h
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
      hPL is ⟨hit.1, hit.2, hit.3, hit.4, hit.5⟩ (hTW _) hK
      (hTl2 _ _ _ hTl)
      ((SelfsLaws.of (R := R)
        (by rw [← addVarsL_interps, addVarsL_program, ← addParts_interps, (addParts_same _ _).1])
        ((addVarsL_ctors _ _).2.trans (addParts_same _ _).2.2.2.1)
        ((addVarsL_props _ _).trans (addParts_props _ _)) hq).refl hO (hTW _) (typedCheck_selfs htyped)) vs
      (fun bs hbs => by rw [hd1, hp1, ho1, hlt1]; exact witFIn_addMade late hw bs hbs)
      -- the lambdas of the solver that mention the arguments of witnesses
      (inputSolution_addMade late hsol)

/-- The arm of an input linked with the query (`linkedWhy`), whichever link it is, and for any steps with the
assumptions of those of the certificate. -/
theorem linkedWhy_sound [TypedLams] {certificate input : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {n : Nat}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead} {own0 : List (Id × Id)} {lets : List (Id × Expr)} {inner : List (Eo.Term × Expr)}
    {first : Option (Thunk Link)} {caps : Option Bool} {ren : List (Id × Id)} (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    (h : (linkedWhy n input checked r R own0 lets inner first caps ren).isSome = true) :
    n ≤ R.vars.length → ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program →
      O.TypesLams ({ R with interps := is } : InputRead).program TypedLams.lams → SelfsLaws O R is →
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n
          (InputRead.bindsOf { R with interps := is } vs) →
        (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ lets,
            LetAt O ({ R with interps := is } : InputRead).program (bs ++ cs) p) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro hn is hit hKA hTl hsl vs hcalls hlets
  unfold linkedWhy at h
  split at h
  · simp at h
  simp only at h
  -- the steps with one equation of each function have the same assumptions
  have hs1 : (oneEach r).assums = r.assums ∧ (oneEach r).trusted = r.trusted := ⟨rfl, rfl⟩
  generalize oneEach r = r1 at h hs1
  -- the input extended by the lambdas that the solver makes, of the same variables and functions
  generalize letLamConstraints inner ++ lateMade input checked _ R _ _ (splitMade (solverVarTys input checked R) ((madeLams input checked _).map _)).1 = made at h
  -- and the steps whose query has the variables of these lambdas
  generalize hr2 : withNamed r1 _ = r2 at h
  replace hs1 : r2.assums = r.assums ∧ r2.trusted = r.trusted :=
    ⟨hr2 ▸ (withNamed_same _ _).1.trans hs1.1, hr2 ▸ (withNamed_same _ _).2.trans hs1.2⟩
  intro hvs
  obtain ⟨-, bs, hbs, -⟩ := id hvs
  replace hvs : InputSolution O { R.addMade made with interps := is } vs :=
    inputSolution_addMade made hvs
  replace hit : InterpsOk O { R.addMade made with interps := is } := ⟨hit.1, hit.2, hit.3, hit.4, hit.5⟩
  replace hKA : KeepsAdmitted O
    ({ R.addMade made with interps := is } : InputRead).program := hKA
  replace hcalls : InputRead.CallsTyped O { R.addMade made with interps := is } n
      (InputRead.bindsOf { R.addMade made with interps := is } vs) := by
    rw [bindsOf_eq (R := { R with interps := is }) hbs] at hcalls
    rw [bindsOf_eq (R := { R.addMade made with interps := is }) hbs]
    exact callsTyped_addMade (R := { R with interps := is }) made hbs hcalls
  replace hsl : SelfsLaws O (R.addMade made) is := hsl
  replace hn : n ≤ (R.addMade made).vars.length := hn
  replace hRes : ByResults.on → ((R.addMade made).total != ByResults.anyLoose) = true →
    ∀ is : List Interpretation,
      ResultsIf O { R.addMade made with interps := is }.program := hRes
  refine (?_ : ¬ InputSolution O { R.addMade made with interps := is } vs) hvs
  rcases isSome_orElse h with h | h
  · split at h
    · simp at h
    rcases isSome_orElse h with h | h
    · exact linkedAt_sound sound hty hO hEC hRsp hTW hAccept hr ⟨hs1.1.trans hsame.1, hs1.2.trans hsame.2⟩ htrust hRes h hn is hit hKA hTl hsl vs
        hcalls hlets
    split at h
    · simp at h
    · exact linkedAt_sound sound hty hO hEC hRsp hTW hAccept hr
        ⟨((withOwn_same _ _).1.trans hs1.1).trans hsame.1, ((withOwn_same _ _).2.trans hs1.2).trans hsame.2⟩ htrust hRes h hn is hit hKA hTl hsl vs hcalls
        hlets
  · split at h
    · simp at h
    · exact linkedAt_sound sound hty hO hEC hRsp hTW hAccept hr
        ⟨(((withOwn_same _ _).1.trans (withNamed_same _ _).1).trans hs1.1).trans hsame.1,
          (((withOwn_same _ _).2.trans (withNamed_same _ _).2).trans hs1.2).trans hsame.2⟩ htrust hRes h hn is hit hKA hTl hsl vs hcalls
        hlets

end

section
variable {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping) (hO : O.Sound)
  (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P) [ByResults]
  (hLL : ∀ P, LamsListed O P (genSig P))
include sound hty hO hEC hRsp hTW hLL

/-- The arm of an input whose lambdas are named by variables. -/
theorem namedWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {L : Link} {caps : Option Bool} (h : (namedWhy input checked r R L caps).isSome = true) :
    InputRead.InterpsTyped O { R with interps := is } →
      InputRead.SigsFit { R with interps := is } →
      InterpsWf ({ R with interps := is } : InputRead).program →
      O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold namedWhy at h
  generalize chooseNamed R L = ds at h
  cases ds with
  | nil => simp at h
  | cons d ds =>
  dsimp only at h
  generalize d :: ds = ds at h
  split at h
  swap
  · simp at h
  next hd =>
  have hL := linkedWhy_sound sound hty hO hEC hRsp (fun P => (hTW P).toTypingWF) hAccept hr hsame htrust (fun on ht is => by
    rw [← nameLams_interps, (nameLams_program ds _).1]
    rw [(nameLams_program ds R).2] at ht
    exact hRes on ht is) h (nameLams_len ds R)
  intro hit hS hIP hAL hsl
  refine no_solution_nameLams (Qv := fun is => SelfsLaws O (R.nameLams ds) is) hO hEC hRsp hTW ds hd le_rfl
    (fun is hit hKA hsl vs hc => hL is hit hKA .nil hsl vs hc fun _ _ _ _ hp => by cases hp)
    is (.of_full (hTW _) hit hS) ?_ (SelfsLaws.of (by rw [← nameLams_interps, (nameLams_program ds _).1])
      (nameLams_props ds R).2 (nameLams_props ds R).1 hsl)
  obtain ⟨hG, hcl⟩ := genericB_ok (R := { R.nameLams ds with interps := is })
    ((genericB_interps _ _).trans (linkedWhy_generic h)) (by
      exact nameLams_sigsFit ds hS)
    (by rw [← nameLams_interps, (nameLams_program ds _).1]; exact hIP)
  rw [← nameLams_interps, (nameLams_program ds _).1] at hG hcl
  exact keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hAs

/-- An input with variables for lets, linked with a query of the assumptions of the certificate. -/
theorem nameLets_sound {certificate input : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {n : Nat} (hn : n ≤ R.vars.length)
    {ds : List NamedLet} {own : List (Id × Id)} {inner : List (Eo.Term × Expr)} {caps : Option Bool} (hd : nameLetsCheck R ds = true)
    (h : (linkedWhy n input checked r (R.nameLets ds) own (fnLets ds) inner none caps).isSome = true) :
    InputRead.InterpsTyped O { R with interps := is } →
      InputRead.SigsFit { R with interps := is } →
      InterpsWf ({ R with interps := is } : InputRead).program →
      O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program ∧
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  have hL := linkedWhy_sound sound hty hO hEC hRsp (fun P => (hTW P).toTypingWF) hAccept hr hsame htrust (fun on ht is => by
    rw [← nameLets_interps, (nameLets_program ds _).1]
    rw [(nameLets_program ds R).2] at ht
    exact hRes on ht is) h (hn.trans (nameLets_len ds R))
  intro hit hS hIP hAL hsl
  have hKA : KeepsAdmitted O ({ R with interps := is } : InputRead).program := by
    obtain ⟨hG, hcl⟩ := genericB_ok (R := { R.nameLets ds with interps := is })
      ((genericB_interps _ _).trans (linkedWhy_generic h)) (by
        exact nameLets_sigsFit ds hS)
      (by rw [← nameLets_interps, (nameLets_program ds _).1]; exact hIP)
    rw [← nameLets_interps, (nameLets_program ds _).1] at hG hcl
    exact keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hAs
  refine ⟨hKA, fun vs hcalls => no_solution_nameLets (Qv := fun is => SelfsLaws O (R.nameLets ds) is) hO hEC hRsp hTW ds (ls := []) hd hn
    (fun is hit hKA hsl => hL is hit hKA .nil hsl) is (.of_full (hTW _) hit hS) hKA
    (SelfsLaws.of (by rw [← nameLets_interps, (nameLets_program ds _).1]) (nameLets_props ds R).2 (nameLets_props ds R).1 hsl) vs hcalls
    fun _ _ _ p hp => by cases hp⟩

/-- The arm of an input with variables for its lets. -/
theorem letsWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {n : Nat} (hn : n ≤ R.vars.length) {caps : Option Bool} (h : (letsWhy n input checked r R caps).isSome = true) :
    InputRead.InterpsTyped O { R with interps := is } →
      InputRead.SigsFit { R with interps := is } →
      InterpsWf ({ R with interps := is } : InputRead).program →
      O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program ∧
      ∀ vs, InputRead.CallsTyped O { R with interps := is } n (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold letsWhy at h
  split at h
  · simp at h
  extract_lets r' ds ls at h
  split at h
  · simp at h
  split at h
  swap
  · simp at h
  next hd =>
  exact nameLets_sound sound hty hO hEC hRsp hTW hLL hAccept hr
    ⟨((withLets_same _ _).1.trans (withVars_same _ _).1).trans hsame.1,
      ((withLets_same _ _).2.trans (withVars_same _ _).2).trans hsame.2⟩ htrust hAs hRes hn hd h

/-- The arm of an input `R'` with variables for those of quantifiers of `R`. -/
theorem existsAt_sound {certificate input : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {L : Link} {R' : InputRead} (hsh : ∃ qs ws, R' = { R with query := qs, vars := R.vars ++ ws })
    (hx : InterpsOk O { R with interps := is } →
      KeepsAdmitted O ({ R with interps := is } : InputRead).program →
      (ByResults.on → ResTold O ({ R with interps := is } : InputRead).program) → ∀ vs, InputSolution O { R with interps := is } vs →
        ∃ xs, InputSolution O { R' with interps := is } (vs ++ xs))
    {caps : Option Bool} {insts : Bool} (h : (existsAt input checked r R L R' caps insts).isSome = true) :
    InputRead.InterpsTyped O { R with interps := is } →
      InputRead.SigsFit { R with interps := is } →
      InterpsWf ({ R with interps := is } : InputRead).program →
      O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold existsAt at h
  extract_lets new cs L1 ω la lb own0 own r1 r' at h
  split at h
  swap
  · simp at h
  next hc =>
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  have htot := hc.1.1
  have hsh' := hsh
  obtain ⟨qs, ws, hsh⟩ := hsh
  have hP : ∀ is : List Interpretation, ({ R' with interps := is } : InputRead).program =
      ({ R with interps := is } : InputRead).program := fun is => by rw [hsh]; rfl
  have hlen : R.vars.length ≤ R'.vars.length := by
    rw [show R'.vars = R.vars ++ ws by rw [hsh]]; simp
  have hRes' : ByResults.on → (R'.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R' with interps := is }.program := fun on ht is => by
    rw [hP]
    exact hRes on (by rw [show R'.total = R.total by rw [hsh]] at ht; exact ht) is
  have hr' : r'.assums = r0.assums ∧ r'.trusted = r0.trusted :=
    have h1 : r'.assums = r1.assums ∧ r'.trusted = r1.trusted := by unfold r'; split <;> exact ⟨rfl, rfl⟩
    ⟨h1.1.trans ((withVars_same _ _).1.trans hsame.1), h1.2.trans ((withVars_same _ _).2.trans hsame.2)⟩
  intro hit hS hIP hAL hsl vs hcalls
  have hS' : InputRead.SigsFit { R' with interps := is } := by rw [hsh]; exact hS
  have hit' : InputRead.InterpsTyped O { R' with interps := is } := by rw [hsh]; exact hit
  have hsl' : SelfsLaws O R' is := SelfsLaws.of (hP is) (show R'.sorts = R.sorts by rw [hsh])
    (show R'.props = R.props by rw [hsh]) hsl
  have : InterpsOk O { R with interps := is } := .of_full (hTW _) hit hS
  have main : KeepsAdmitted O ({ R with interps := is } : InputRead).program ∧
      ∀ vs, InputRead.CallsTyped O { R' with interps := is } R.vars.length
          (InputRead.bindsOf { R' with interps := is } vs) →
        ¬ InputSolution O { R' with interps := is } vs := by
    rcases isSome_orElse h with h | h
    · have hL := linkedWhy_sound sound hty hO hEC hRsp (fun P => (hTW P).toTypingWF) hAccept hr hr' htrust hRes' h hlen
      obtain ⟨hG, hcl⟩ := genericB_ok (R := { R' with interps := is })
        ((genericB_interps _ _).trans (linkedWhy_generic h)) hS' (by rw [hP]; exact hIP)
      rw [hP] at hG hcl
      have hKA := keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hAs
      exact ⟨hKA, fun vs hc => hL is (.of_full (hTW _) hit' hS') (hP is ▸ hKA) .nil hsl' vs hc fun _ _ _ _ hp => by cases hp⟩
    · have hL := letsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hr' htrust (R := R')
        (is := is) (by rw [hP]; exact hAs) hRes' hlen h hit' hS' (by rw [hP]; exact hIP) (by rw [hP]; exact hAL) hsl'
      exact ⟨hP is ▸ hL.1, hL.2⟩
  have := main.1
  refine no_solution_vars (R := { R with interps := is }) (R' := { R' with interps := is }) ⟨qs, ws, by rw [hsh]⟩ le_rfl hcalls
    (hx ‹_› main.1 (fun on => ?_) vs) main.2
  have on' : ByResults.on = true := on
  exact (hRes on (by simpa [on'] using htot) is main.1).told

/-- The arms of an input with the variables of the quantifiers that its constraints negate, and for where its others fail. -/
theorem existsWhy_sound {certificate input : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hsame : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold) {R : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hRes : ByResults.on → (R.total != ByResults.anyLoose) = true →
      ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    {L : Link} {caps : Option Bool} (h : (existsWhy input checked r R L caps).isSome = true) :
    InputRead.InterpsTyped O { R with interps := is } →
      InputRead.SigsFit { R with interps := is } →
      InterpsWf ({ R with interps := is } : InputRead).program →
      O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
      ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  unfold existsWhy at h
  rcases isSome_orElse h with h | h
  · exact existsAt_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAs hRes (opened_shape R)
      (fun hI hK hR vs hs => by rw [← opened_interps]; exact inputSolution_opened hO hEC hRsp (hTW _).toTypingWF hR hs) h
  · split at h
    · cases h
    have at_ (op : Bool) := existsAt_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAs hRes (input := input) (L := L) (caps := caps) (insts := false)
      (failed_shape R op) fun hI hK hR vs hs => by rw [← failed_interps]; exact inputSolution_failed hO hEC hRsp (hTW _).toTypingWF hR op hs
    rcases isSome_orElse h with h | h
    · exact at_ false h
    rcases isSome_orElse h with h | h
    · exact at_ true h
    split at h
    · cases h
    rcases isSome_orElse h with h | h
    · exact existsAt_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAs hRes (failedAll_shape 10 R)
        (fun hI hK hR vs hs => by
          rw [← failedAll_interps]; exact inputSolution_failedAll hO hEC hRsp 10 (hTW _).toTypingWF hR hs) h
    rcases isSome_orElse h with h | h
    · exact existsAt_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAs hRes (failedToo_shape 10 R)
        (fun hI hK hR vs hs => by
          rw [← failedToo_interps]; exact inputSolution_failedToo hO hEC hRsp 10 (hTW _).toTypingWF hR hs) h
    split at h
    · cases h
    · exact existsAt_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAs hRes (failedTwice_shape 10 R)
        (fun hI hK hR vs hs => by
          rw [← failedTwice_interps]; exact inputSolution_failedTwice hO hEC hRsp 10 (hTW _).toTypingWF hR hs) h

/-- The arms of the input with bags. -/
theorem bagsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hr0 : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold)
    (hAA : ∀ Q, O.AdmitsAll Q)
    {is : List Interpretation} (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      (Inox.Joined.totalFns P != ByResults.anyLoose) = true → ResultsIf O P) {R0 : InputRead} (hR0 : readInput certificate = .ok R0)
    (h : (bagsWhy certificate checked r R0).isSome = true) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro hit _ vs hs
  unfold bagsWhy at h
  obtain ⟨Re, hmem, h⟩ := List.findSome?_isSome_iff.mp h
  obtain ⟨Rd, hRd, hsigs⟩ := encodedReadings_read hmem
  · simp only at h
    have hRes' : ByResults.on →
        (({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead).total != ByResults.anyLoose) = true →
        ∀ is : List Interpretation,
          ResultsIf O { { Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } with
            interps := is }.program :=
      fun on ht is => hRes on _ ⟨Rd, is, .inr hRd, by rw [hsigs]; rfl⟩ (by rw [totalFns_program]; exact ht)
    have hAs' := hAs _ (.encoded hR0 hmem)
    generalize ({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead) = Re at h hRes' hAs'
    split at h
    · next hbags =>
      simp only [Bool.and_eq_true] at hbags
      obtain ⟨⟨⟨⟨hbags, hcc⟩, hty'⟩, hsig⟩, hnone⟩ := hbags
      exact Inox.BagInput.no_solution_of_encoded hO hRsp (hTW R0.program) (hAA _) hbags hcc hty' is hit.1
        (fun hit' _ =>
          have ⟨r', ren', hsame, h⟩ := linkedOpenRen_isSome
            (show (linkedOpen 0 (encodedInput certificate) checked r Re <|>
              linkedWhy 0 (encodedInput certificate) checked (withConstDefs r) Re [] [] [] none none
                (repRen (encodedInput certificate) checked r Re)).isSome = true by simpa only [Option.isSome_map] using h)
          have ⟨hG, hcl⟩ := genericB_ok
            (R := { Re with interps := Inox.BagInput.encodedInterps certificate R0 Re })
            ((genericB_interps _ _).trans (linkedWhy_generic h))
            (sigsFitB_ok hsig) (Inox.BagInput.interpsPure_of_merges hty').wf
          linkedWhy_sound sound hty hO hEC hRsp (fun P => (hTW P).toTypingWF) hAccept hr (hsame.imp (·.trans hr0.1) (·.trans hr0.2)) htrust hRes' h (Nat.zero_le _) _ (.of_full (hTW _) hit' (sigsFitB_ok hsig))
            (keepsAdmitted_of_lists hO hTW hLL (hAA _).listed hG hcl (Inox.BagInput.interpsPure_of_merges hty').wf
              hAs') .nil
            (encodedSelfsB_sound hnone _) _ (Inox.BagInput.MergeTyped.callsTyped_merges hO (hTW Re.program).toAnswered
              (by simp only [Inox.BagInput.MergeTyped.mergesOnlyCheck, Bool.and_eq_true] at hty'; exact hty'.2) _)
            (fun _ _ _ _ hp => by cases hp))
        vs hs
    · simp at h

omit [ByResults] in
/-- The arms of the input with bags whose variables or uninterpreted functions may hold functions. -/
theorem varsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r r0 : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r0) (hr0 : r.assums = r0.assums ∧ r.trusted = r0.trusted)
    (htrust : r0.TrustedHold)
    (hAA : ∀ Q, O.AdmitsAll Q)
    {R0 : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R0 with interps := is } : InputRead).program)
    (h : (varsWhy certificate checked r R0).isSome = true) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } → BagInterpsOk certificate R0 is →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro hit hfit hB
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
        have hP := (hB (encoderSymbols_of_varsOf hv)).imp_right fun h => h Re L C hv
        have hok : Inox.BagInput.GuardedInterpsOk C R0 Re is :=
          hP.elim Inox.BagInput.InterpsPure.guardedOk Inox.BagInput.QuantInterpsOk.guardedOk
        obtain ⟨-, -, -, hGB, hcl⟩ := Inox.BagInput.guardFacts_of_checks hLL hv hK is hfit.declared hok hfit.sigs hit
        have : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program :=
          keepsAdmitted_of_lists hO hTW hLL (hAA _).listed hGB hcl hfit.wf hAs
        refine Inox.BagInput.no_solution_of_admCheck_any hO hv hK is hit (Inox.BagInput.guardTransfer_of_checks hO hRsp hEC
            (hTW R0.program).toAnswered hAA hLL hv hK is hfit.declared hP hok hfit.sigs hit hchk)
          fun js O1 h1 h2 h3 h4 hKA hit1 hfit1 hNO hLs => ?_
        let _ : ByResults := ⟨false, [], []⟩
        let _ : TypedLams := ⟨Inox.BagInput.typedEnc C R0 Re⟩
        rw [Inox.BagInput.refinedIn_withInterps] at hit1
        obtain ⟨r', ren', hsame, h⟩ := linkedOpenRen_isSome (by simpa only [Option.isSome_map] using h)
        exact fun vs => linkedWhy_sound (R := Inox.BagInput.refinedIn C R0 Re) sound hty h1 h3 h2 h4 hAccept hr
          (hsame.imp (·.trans hr0.1) (·.trans hr0.2)) htrust
          (fun on => by cases on) h (Nat.zero_le _) _
          ⟨hit1, hfit1, fun h => hNO (by
            simp only [Inox.BagInput.refinedIn, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
            exact h.1) _,
            fun h => (hLs fun hx => h (hNO hx _)).1.mono fun _ hl => List.mem_append_left _ hl,
            fun h => (hLs fun hx => h (hNO hx _)).1.mono fun _ hl => List.mem_append_right _ hl⟩ hKA (by
              by_cases hx : Inox.BagInput.exactFns C = []
              · change O1.TypesLams _ (Inox.BagInput.typedEnc C R0 Re)
                unfold Inox.BagInput.typedEnc
                rw [hx]
                exact .nil
              · exact (hLs hx).2) (selfsB_sound hnone _) vs
          (callsTyped_fnResults h1 (hKA := hKA) (h4 _) hun hit1 _)
          fun _ _ _ _ hp => by cases hp
      · simp at h
    · simp at h

/-- The arms of the terms that Logos reads from the certificate. -/
theorem termsWhy_sound {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    {is : List Interpretation} (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      (Inox.Joined.totalFns P != ByResults.anyLoose) = true → ResultsIf O P)
    {caps : Option Bool} (h : (termsWhy certificate checked caps r).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      (ByResults.on = false → BagInterpsOk certificate R0 is) →
      O.AdmitsListed ({ R0 with interps := is } : InputRead).program → SelfsLaws O R0 is →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  intro hit hfit hB hAL hsl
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
          (AsmsAlike O ({ R with interps := is } : InputRead).program →
            (ByResults.on → (R.total != ByResults.anyLoose) = true →
              ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program) →
            InputRead.InterpsTyped O { R with interps := is } →
              InputRead.SigsFit { R with interps := is } →
              InterpsWf ({ R with interps := is } : InputRead).program →
              O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
              ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
                ¬ InputSolution O { R with interps := is } vs) →
          ∀ vs, InputRead.CallsChecked O { R1 with interps := is } vs →
            ¬ InputSolution O { R1 with interps := is } vs := by
        intro R hmem hR vs hcalls hs
        obtain ⟨R2, hmem, hsimps⟩ := opReadings_read hmem
        obtain ⟨-, -, -, -, hsigs⟩ := inputReadingsAll_read hk (inputReadings_all hmem)
        have e : ({ R with interps := is } : InputRead) =
            { { R1 with interps := is } with
                sigs := R.sigs, simps := R.simps, reading := R.reading } := by
          rw [hsimps, hsigs]
        have hP : ({ R with interps := is } : InputRead).program = ({ R1 with interps := is } : InputRead).program := by
          rw [e]; rfl
        refine hR (hP ▸ hAs _ (.given hR0))
          (fun on ht is => hRes on _ ⟨R1, is, .inl hR0, by rw [hsimps, hsigs]; rfl⟩
          (by rw [totalFns_program]; exact ht)) ?_ ?_ (hP ▸ hfit.wf) (hP ▸ hAL)
          (SelfsLaws.of hP (by have := congrArg (·.sorts) e; simpa using this)
            (by have := congrArg (·.props) e; simpa using this) hsl) vs ?_ ?_
        · rw [e]; exact hit
        · rw [e]; exact hfit.sigs
        · rw [e]
          exact callsTyped_congr (R := { R1 with interps := is }) rfl rfl rfl rfl rfl rfl hcalls
        · rw [e]; exact hs
      -- and one with lets for the terms that lambdas capture is one of it
      have keyL : ∀ R ∈ withTermLets (opReadings certificate (inputReadings R1 sigsAt plain)),
          (AsmsAlike O ({ R with interps := is } : InputRead).program →
            (ByResults.on → (R.total != ByResults.anyLoose) = true →
              ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program) →
            InputRead.InterpsTyped O { R with interps := is } →
              InputRead.SigsFit { R with interps := is } →
              InterpsWf ({ R with interps := is } : InputRead).program →
              O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
              ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
                ¬ InputSolution O { R with interps := is } vs) →
          ∀ vs, InputRead.CallsChecked O { R1 with interps := is } vs →
            ¬ InputSolution O { R1 with interps := is } vs := by
        intro R hmem hR
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact key R hmem hR
        obtain ⟨R2, hmem, hl⟩ := List.mem_filterMap.mp hmem
        obtain ⟨he, hgen⟩ := termLets_eq hl
        have hPg : ∀ is, ({ R with interps := is } : InputRead).program = ({ R2 with interps := is } : InputRead).program :=
          fun is => by rw [he]; rfl
        refine key R2 hmem fun hPs hRes hit hS hIP hAL hsl vs hc hs => ?_
        obtain ⟨hG, hcl⟩ := genericB_ok (R := { R2 with interps := is }) ((genericB_interps _ _).trans hgen) hS hIP
        have : KeepsAdmitted O ({ R2 with interps := is } : InputRead).program :=
          keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hPs
        have : InterpsOk O { R2 with interps := is } := (.of_full (hTW _) hit hS)
        have hs' := termLets_solution hO hEC hRsp (hTW _) (R := { R2 with interps := is })
          (R' := { R with interps := is }) (by rw [termLets_interps, hl]; rfl) hs
        refine hR (hPg is ▸ hPs) (fun on ht is => hPg is ▸ hRes on (by rw [he] at ht; exact ht) is) ?_ ?_
          (hPg is ▸ hIP) (hPg is ▸ hAL) (SelfsLaws.of (hPg is) (by rw [he]) (by rw [he]) hsl) vs ?_ hs'
        · rw [he]; exact hit
        · rw [he]; exact hS
        · rw [he]; exact callsTyped_congr (R := { R2 with interps := is }) rfl rfl rfl rfl rfl rfl hc
      -- and so is one with other types of functions whose function values needn't terminate
      replace keyL : ∀ R ∈ (withTermLets (opReadings certificate (inputReadings R1 sigsAt plain))).map atLooses,
          (AsmsAlike O ({ R with interps := is } : InputRead).program →
            (ByResults.on → (R.total != ByResults.anyLoose) = true →
              ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program) →
            InputRead.InterpsTyped O { R with interps := is } →
              InputRead.SigsFit { R with interps := is } →
              InterpsWf ({ R with interps := is } : InputRead).program →
              O.AdmitsListed ({ R with interps := is } : InputRead).program → SelfsLaws O R is →
              ∀ vs, InputRead.CallsChecked O { R with interps := is } vs →
                ¬ InputSolution O { R with interps := is } vs) →
          ∀ vs, InputRead.CallsChecked O { R1 with interps := is } vs →
            ¬ InputSolution O { R1 with interps := is } vs := by
        intro R hmem hR
        obtain ⟨R2, hm, rfl⟩ := List.mem_map.mp hmem
        refine keyL R2 hm ?_
        unfold atLooses at hR
        split at hR
        · intro h0 h1 h3 h4 h5 h2 h6 vs h7 h8
          exact hR h0 h1 h3 h4 h5 h2 h6 vs
            (callsTyped_congr (R := { R2 with interps := is }) rfl rfl rfl rfl rfl rfl h7) h8
        · exact hR
      -- the arms, for any steps with the assumptions of these
      have arms : ∀ r', r'.assums = r.assums ∧ r'.trusted = r.trusted →
          (armsWhy certificate checked caps r'
            ((withTermLets (opReadings certificate (inputReadings R1 sigsAt plain))).map atLooses)).isSome = true →
          ∀ vs, InputRead.CallsChecked O { R1 with interps := is } vs →
            ¬ InputSolution O { R1 with interps := is } vs := by
        intro r' hsame h
        rcases isSome_orElse h with h | h
        · obtain ⟨_, hl, hR⟩ := isSome_findSome? h
          obtain ⟨R, hmem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
          exact keyL R hmem fun hAsR hRes =>
            existsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAsR hRes hR
        rcases isSome_orElse h with h | h
        · obtain ⟨_, hl, hR⟩ := isSome_findSome? h
          obtain ⟨R, hmem, rfl⟩ := List.mem_map.mp hl
          exact keyL R hmem fun hAsR hRes hit hS hIP hAL hsl => by
            obtain ⟨hG, hcl⟩ := genericB_ok (R := { R with interps := is })
              ((genericB_interps _ _).trans (linkedWhy_generic hR)) hS hIP
            exact fun vs hc => linkedWhy_sound sound hty hO hEC hRsp (fun P => (hTW P).toTypingWF) hAccept hr hsame htrust hRes hR le_rfl is (.of_full (hTW _) hit hS)
              (keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hAsR) .nil hsl vs hc fun _ _ _ _ hp => by cases hp
        rcases isSome_orElse h with h | h
        · obtain ⟨R, hmem, hR⟩ := isSome_findSome? h
          exact keyL R hmem fun hAsR hRes hit hS hIP hAL hsl =>
            (letsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAsR hRes le_rfl hR hit hS hIP hAL hsl).2
        rcases isSome_orElse h with h | h
        · obtain ⟨_, hl, hR⟩ := isSome_findSome? h
          obtain ⟨R, hmem, rfl⟩ := List.mem_map.mp hl
          exact keyL R hmem fun hAsR hRes =>
            namedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAsR hRes hR
        · obtain ⟨_, hl, hR⟩ := isSome_findSome? h
          obtain ⟨R, hmem, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
          exact keyL R hmem fun hAsR hRes =>
            existsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAsR hRes hR
      rcases isSome_orElse h with h | h
      · rcases isSome_orElse h with h | h
        · exact arms (usedSteps checked r) (usedSteps_same checked r) h
        · extract_lets r' at h
          split at h
          · simp at h
          · exact arms _ ⟨(withVars_same _ _).1.trans ((withoutRefl_same (usedSteps checked r)).1.trans (usedSteps_same checked r).1),
              (withVars_same _ _).2.trans ((withoutRefl_same (usedSteps checked r)).2.trans (usedSteps_same checked r).2)⟩ h
      split at h
      · simp at h
      · next hon =>
        have hon : ByResults.on = false := by
          cases ho : ByResults.on <;> simp [ho] at hon ⊢
        have hAA := hAA hon
        have hB := hB hon
        obtain ⟨r', hm, h⟩ := isSome_findSome? h
        have hsame := reflForms_same hm
        rcases isSome_orElse h with h | h
        · exact fun vs _ => bagsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAA hAs hRes hR0 h hit hfit vs
        · exact fun vs _ => varsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hsame htrust hAA
              (hAs _ (.given hR0)) h hit hfit hB vs
    · simp at h

/-- The arms of a reading of the script, closing the typings of the counterexamples or not. -/
theorem foldsWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    {is : List Interpretation} (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      (Inox.Joined.totalFns P != ByResults.anyLoose) = true → ResultsIf O P)
    {caps : Option Bool} (h : (foldsWhy certificate checked caps tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      (ByResults.on = false → BagInterpsOk certificate R0 is) →
      O.AdmitsListed ({ R0 with interps := is } : InputRead).program → SelfsLaws O R0 is →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  unfold foldsWhy at h
  split at h
  · next r hr =>
    rcases isSome_orElse h with h | h
    · exact termsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr hAA hAs hRes h hR0
    · split at h
      · simp at h
      · split at h
        · next r' hr' => exact termsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hr' hAA hAs hRes h hR0
        · simp at h
  · simp at h

/-- The arms of a reading of the script with hints. -/
theorem hintedWhy_sound {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    {is : List Interpretation} (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      (Inox.Joined.totalFns P != ByResults.anyLoose) = true → ResultsIf O P)
    {caps : Option Bool} (h : (hintedWhy certificate checked caps tups fns).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      (ByResults.on = false → BagInterpsOk certificate R0 is) →
      O.AdmitsListed ({ R0 with interps := is } : InputRead).program → SelfsLaws O R0 is →
      ∀ vs, InputRead.CallsChecked O { R0 with interps := is } vs →
        ¬ InputSolution O { R0 with interps := is } vs := by
  unfold hintedWhy at h
  rcases isSome_orElse h with h | h
  · exact foldsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hAA hAs hRes h hR0
  · split at h
    · split at h
      · simp at h
      · exact foldsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hAA hAs hRes h hR0
    · simp at h

end

/-- The arms of the input alone. -/
theorem inputWhy_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hTW : ∀ P, O.TypingFull P)
    {certificate : Logos.Sexp} (h : (inputWhy certificate).isSome = true) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R0 with interps := is } →
      InputRead.SigsFit { R0 with interps := is } → ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro is hit hfit
  unfold inputWhy at h
  rw [hR0] at h
  simp only at h
  have hT := hTW (InputRead.program { R0 with interps := is })
  have : InterpsOk O { R0 with interps := is } := .of_full (hTW _) hit hfit
  rcases isSome_orElse h with h | h
  · exact no_input_solution_of_false hO hEC hRsp hT
      (R := { R0 with interps := is }) (stepGt_sub hO hT) (hT.admitsConsts hT.noOpaque) (arm_isSome h)
  · exact no_input_solution_of_ext hO hEC hRsp hT
      (R := { R0 with interps := is }) (stepGt_sub hO hT) (hT.admitsConsts hT.noOpaque) (arm_isSome h)

/-- The arm of a reading of an input with quotients, under what the solver assumes of these, where
evaluation keeps closures admissible. -/
theorem quotLinkedWhy_sound_of {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    {certificate input : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} {K : Option LamCheck} (hK : LamCheck.Interps K) (h : (quotLinkedWhy input checked' r R K).isSome = true)
    (is : List Interpretation) (hKA : KeepsAdmitted O ({ R with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R with interps := is })
    (hDecl : ({ R with interps := is } : InputRead).unintsFoB = true →
      ({ R with interps := is } : InputRead).InterpsNoClo)
    (hA : Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ({ R with interps := is } : InputRead).QuotientsOk O (LamCheck.Holds K { R with interps := is }) K.isSome)
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, (Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ∀ v ∈ vs, ({ R with interps := is } : InputRead).Congruent O v) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro vs hC hS
  let _ : ByResults := ⟨false, [], []⟩
  unfold quotLinkedWhy at h
  split at h
  · simp at h
  have : InterpsOk O { R with interps := is } := .of_full (hTW _) hit hfit
  have := hKA
  dsimp only at h
  -- the steps with one equation of each function have the same assumptions
  have hs1 : (oneEach r).assums = r.assums ∧ (oneEach r).trusted = r.trusted := ⟨rfl, rfl⟩
  rw [← hs1.1] at hassums
  rw [← hs1.2] at htr
  generalize oneEach r = r at h hassums htr
  rw [← (sharedDefs_same r).1] at hassums
  rw [← (sharedDefs_same r).2] at htr
  generalize (sharedDefs r).getD r = r at h hassums htr
  obtain ⟨r0, hr0, h⟩ : ∃ r0 ∈ withFactEqvs input checked' r, (withCalls _ r0 _ _ _).isSome = true := by
    simpa only [List.findSome?_isSome_iff] using h
  rw [← (withFactEqvs_same hr0).1] at hassums
  rw [← (withFactEqvs_same hr0).2] at htr
  obtain ⟨r1, L1, ⟨ha1, ht1⟩, -, h⟩ := withCalls_isSome h
  split at h
  · next L0 es _ =>
    obtain ⟨L, -, h⟩ := List.findSome?_isSome_iff.mp h
    split at h
    · next Q hQ =>
      split at h
      · simp at h
      obtain ⟨r2, hr2, h⟩ := List.any_eq_true.mp (arm_isSome h)
      obtain ⟨r', hr', h⟩ := List.any_eq_true.mp h
      have hr1 : r'.assums = r0.assums ∧ r'.trusted = r0.trusted := by
        obtain ⟨hs1, hs2⟩ := choicesOf_same hr'
        simp only [markSafe, markRound_fields] at hs1 hs2
        rw [← ha1, ← ht1]
        have hd := Link.withDispatchers_getD R r1 L
        have ha := answering_same ((L.withDispatchers R r1).getD r1) Q.ans
        exact ⟨hs1.trans ((defChoices_same hr2).1.trans (ha.1.trans hd.1)),
          hs2.trans ((defChoices_same hr2).2.trans (ha.2.trans hd.2))⟩
      rw [← hr1.1] at hassums
      have hnil : r'.trusted = [] := by rw [hr1.2, htr]
      rw [quotArm, ← quotCheck_interps (hK := hK), ← quotClasses_interps R is, ← nestClasses_interps R is,
        ← quotBuilts_interps R is, ← repFns_interps (R := R) (is := is) (pc := K.isSome), ← bagSigs_interps R is, ← partVars_interps R is,
          ← linkX_interps R is, ← linkVs_interps R is] at h
      exact no_input_solution_quotients (fun h => by cases h) rfl sound hO hEC hty hTW hAccept hassums
        (fun t ht => by rw [hnil] at ht; cases ht) hQ (linkX_clausesHold hty quotBuilts_reads) h hA
        hDecl hRsp vs hC hS
    · simp at h
  · simp at h

/-- The arm of a reading of an input with quotients, under what the solver assumes of these. -/
theorem quotLinkedWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate input : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} {K : Option LamCheck} (hK : LamCheck.Interps K) (h : (quotLinkedWhy input checked' r R K).isSome = true)
    (is : List Interpretation) (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hAL : O.AdmitsListed ({ R with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R with interps := is })
    (hDecl : ({ R with interps := is } : InputRead).unintsFoB = true →
      ({ R with interps := is } : InputRead).InterpsNoClo)
    (hIP : InterpsWf ({ R with interps := is } : InputRead).program)
    (hA : Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ({ R with interps := is } : InputRead).QuotientsOk O (LamCheck.Holds K { R with interps := is }) K.isSome)
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, (Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program →
      ∀ v ∈ vs, ({ R with interps := is } : InputRead).Congruent O v) →
        ¬ InputSolution O { R with interps := is } vs := by
  have hgen : genericB R = true := by
    cases hg : genericB R with
    | true => rfl
    | false => simp [quotLinkedWhy, hg] at h
  obtain ⟨hG, hcl⟩ := genericB_ok (R := { R with interps := is }) ((genericB_interps _ _).trans hgen) hfit hIP
  exact quotLinkedWhy_sound_of sound hty hO hEC hRsp hTW hAccept hassums htr hK h is
    (keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hAs) hfit hDecl hA hit

/-- The arm of a reading of an input with quotients, or of the input that has the variables of the
quantifiers that its constraints negate, under what the solver assumes of the quotients, where evaluation
keeps closures admissible. -/
theorem quotNegWhy_sound_of {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    {certificate input : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} {K : Option LamCheck} (hK : LamCheck.Interps K) (h : (quotNegWhy input checked' r K R).isSome = true)
    (is : List Interpretation) (hKA : KeepsAdmitted O ({ R with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R with interps := is })
    (hDecl : ({ R with interps := is } : InputRead).unintsFoB = true →
      ({ R with interps := is } : InputRead).InterpsNoClo)
    (hA : InputRead.QuotientsAssumed O { R with interps := is } K)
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
  · exact quotLinkedWhy_sound_of sound hty hO hEC hRsp hTW hAccept hassums htr hK h is hKA hfit hDecl
      (fun hq => (hA hq).1) hit vs hC hS
  next hn =>
  have hn' : negCheck { R with interps := is } = true := (negCheck_interps R is).trans hn
  -- `R.negated` differs from `R` in its variables, its constraints and its simplifications only
  obtain ⟨qs, vars, hshape⟩ := openAll_shape 100 { ({ R with interps := is } : InputRead) with
    query := ({ R with interps := is } : InputRead).final, simps := [] }
  replace hshape := (negated_interps R is).symm.trans hshape
  have hP : ({ R.negated with interps := is } : InputRead).program = ({ R with interps := is } : InputRead).program := by
    rw [hshape]; rfl
  have hfit' : InputRead.SigsFit { R.negated with interps := is } := by rw [hshape]; exact hfit
  have hit' : InputRead.InterpsTyped O { R.negated with interps := is } := by rw [hshape]; exact hit
  have := hKA
  have : InterpsOk O { R with interps := is } := .of_full (hTW _) hit hfit
  obtain ⟨-, vs', hS', hC'⟩ := inputSolution_negated hO hEC hRsp (hTW _).toTypingWF (fun on => by cases on) hn' (fun hq => (hA hq).1) hC hS
  rw [negated_interps] at hS' hC'
  refine quotLinkedWhy_sound_of sound hty hO hEC hRsp hTW hAccept hassums htr hK h is (hP ▸ hKA) hfit'
    (by rw [hshape]; exact hDecl)
    (fun hq => ?_) hit' vs' (fun _ => hC') hS'
  rw [← negated_interps]
  exact (hA (hP ▸ hq)).2 hn'

/-- The arm of a reading of an input with quotients, or of the input that has the variables of the
quantifiers that its constraints negate, under what the solver assumes of the quotients. -/
theorem quotNegWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate input : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) {r : TermSteps} {checked' : Checked}
    (hassums : ∃ cmds, Eo.parseProof checked.proof = .ok (r.assums, cmds)) (htr : r.trusted = [])
    {R : InputRead} {K : Option LamCheck} (hK : LamCheck.Interps K) (h : (quotNegWhy input checked' r K R).isSome = true)
    (is : List Interpretation) (hAs : AsmsAlike O ({ R with interps := is } : InputRead).program)
    (hAL : O.AdmitsListed ({ R with interps := is } : InputRead).program)
    (hfit : InputRead.SigsFit { R with interps := is })
    (hDecl : ({ R with interps := is } : InputRead).unintsFoB = true →
      ({ R with interps := is } : InputRead).InterpsNoClo)
    (hIP : InterpsWf ({ R with interps := is } : InputRead).program) (hA : InputRead.QuotientsAssumed O { R with interps := is } K)
    (hit : InputRead.InterpsTyped O { R with interps := is }) :
    ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  let _ : ByResults := ⟨false, [], []⟩
  -- the lambdas of the bodies of the functions of the input that the arm reads are those that the
  -- semantics admits, in the input or in the one with the variables of the negated quantifiers
  have hKA : KeepsAdmitted O ({ R with interps := is } : InputRead).program := by
    unfold quotNegWhy at h
    dsimp only at h
    split at h
    · next hn =>
      obtain ⟨qs, vars, hshape⟩ := openAll_shape 100 { ({ R with interps := is } : InputRead) with
        query := ({ R with interps := is } : InputRead).final, simps := [] }
      replace hshape := (negated_interps R is).symm.trans hshape
      have hP : ({ R.negated with interps := is } : InputRead).program =
          ({ R with interps := is } : InputRead).program := by rw [hshape]; rfl
      have hgen : genericB R.negated = true := by
        cases hg : genericB R.negated with
        | true => rfl
        | false => simp [quotLinkedWhy, hg] at h
      have hfit' : InputRead.SigsFit { R.negated with interps := is } := by rw [hshape]; exact hfit
      obtain ⟨hG, hcl⟩ := genericB_ok (R := { R.negated with interps := is })
        ((genericB_interps _ _).trans hgen) hfit' (hP ▸ hIP)
      exact keepsAdmitted_of_lists hO hTW hLL hAL (hP ▸ hG) (hP ▸ hcl) hIP hAs
    · have hgen : genericB R = true := by
        cases hg : genericB R with
        | true => rfl
        | false => simp [quotLinkedWhy, hg] at h
      obtain ⟨hG, hcl⟩ := genericB_ok (R := { R with interps := is }) ((genericB_interps _ _).trans hgen) hfit hIP
      exact keepsAdmitted_of_lists hO hTW hLL hAL hG hcl hIP hAs
  exact quotNegWhy_sound_of sound hty hO hEC hRsp hTW hAccept hassums htr hK h is hKA hfit hDecl hA hit

/-- The input with the variables of the quantifiers that its constraints negate has the program of the input. -/
theorem hasQuotients_negated [ByResults] (R : InputRead) (is : List Interpretation)
    (hQ : Inox.Quotient.HasQuotients ({ R with interps := is } : InputRead).program) :
    Inox.Quotient.HasQuotients ({ R.negated with interps := is } : InputRead).program := by
  obtain ⟨qs, vars, hshape⟩ := openAll_shape 100 { ({ R with interps := is } : InputRead) with
    query := ({ R with interps := is } : InputRead).final, simps := [] }
  replace hshape := (negated_interps R is).symm.trans hshape
  have hP : ({ R.negated with interps := is } : InputRead).program = ({ R with interps := is } : InputRead).program := by
    rw [hshape]; rfl
  rw [hP]; exact hQ

/-- The uninterpreted functions of an encoded input that `encodedQuotsB` and `Inox.BagInput.uintsCongruentB`
accept are congruent, at typed interpretations. -/
theorem uints_of_encoded {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hT : ∀ Q, O.TypingWF Q)
    {L : Inox.BagInput.BagLink} {R : InputRead} (h : encodedQuotsB L R = true)
    (hu : Inox.BagInput.uintsCongruentB R = true) (is : List Interpretation)
    (hU : Inox.BagInput.eqCtorsB R.program = true) {ok : Id → Prop}
    (hit : InputRead.InterpsTypedAt O { R with interps := is } ok) :
    ∀ f θ ts u i, ({ R with interps := is } : InputRead).uintSig f θ = some (ts, u) →
      lookup_interpretation is f θ = .Ok i →
        Inox.Quotient.CongruentFn O ({ R with interps := is } : InputRead).program
          (LinkRep (Inox.Quotient.cmpSorts ({ R with interps := is } : InputRead).program) O
            ({ R with interps := is } : InputRead).program)
          (Inox.Quotient.shapeA ts) (Inox.Quotient.shapeT u) (interpClo i) := fun _ _ _ _ _ hs hi =>
  Inox.BagInput.uints_congruent (R := { R with interps := is }) hO hRsp (hT _)
    ((Inox.BagInput.uintsCongruentB_interps R is).trans hu) (repsOk_of_encoded hO hT h is hU) hit hs hi

set_option maxHeartbeats 2000000 in
/-- What the solver assumes of the quotients of an encoded input that `encodedQuotsOk` accepts holds of them, at
any typed interpretations. -/
theorem quotientsAssumed_of_ok {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hT : ∀ Q, O.TypingWF Q)
    {L : Inox.BagInput.BagLink} {Re : InputRead} (h : encodedQuotsOk L Re = true) (is : List Interpretation) :
    (∀ ok, InputRead.InterpsTypedAt O { Re with interps := is } ok →
      InputRead.QuotientsAssumed O { Re with interps := is } (some (encodedLams L))) ∧ Inox.BagInput.eqCtorsB Re.program = true ∧
      encodedQuotsB L Re = true := by
  let _ : ByResults := ⟨false, [], []⟩
  unfold encodedQuotsOk at h
  obtain ⟨⟨⟨⟨hq, hb⟩, hu⟩, hqn⟩, hU⟩ := by simpa only [Bool.and_eq_true] using h
  refine ⟨fun ok hit => ?_, hU, hq⟩
  unfold InputRead.QuotientsAssumed
  dsimp only
  intro hQ
  refine ⟨quotients_of_encoded hO hT hq _ hRsp hQ (uints_of_encoded hO hRsp hT hq hu _ hU hit)
    (builts_of_encB hO hT hq _ (uints_of_encoded hO hRsp hT hq hu _ hU hit) hb hQ), fun hn => ?_⟩
  have hn' : negCheck Re = true := (negCheck_interps Re _).symm.trans hn
  rw [hn'] at hqn
  obtain ⟨⟨hqn, hbn⟩, hun⟩ := by simpa only [Bool.not_true, Bool.false_or, Bool.and_eq_true] using hqn
  -- `Re.negated` differs from `Re` in its variables, its constraints and its simplifications only
  obtain ⟨qs, vars, hshape⟩ := openAll_shape 100 { Re with query := Re.final, simps := [] }
  have hshape : Re.negated = _ := hshape
  have hUn : Inox.BagInput.eqCtorsB Re.negated.program = true := by
    rw [show Re.negated.program = Re.program by rw [hshape]; rfl]; exact hU
  have hitn : InputRead.InterpsTypedAt O { Re.negated with interps := is } ok := by rw [hshape]; exact hit
  rw [negated_interps]
  exact quotients_of_encoded hO hT hqn _ hRsp (hasQuotients_negated Re is hQ) (uints_of_encoded hO hRsp hT hqn hun _ hUn hitn)
    (builts_of_encB hO hT hqn _ (uints_of_encoded hO hRsp hT hqn hun _ hUn hitn) hbn (hasQuotients_negated Re is hQ))

set_option maxHeartbeats 1000000 in
/-- **The arm of the input with bags that its constraints compare, without variables of functions**: the encoded
input of `bagsWhy` has no solution by the arm of quotients, whose laws are those of the bags. -/
theorem encodedBagsWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) (hAA : ∀ Q, O.AdmitsAll Q) {R0 : InputRead}
    (hR0 : readInput certificate = .ok R0)
    {is : List Interpretation} (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    {kl : Bool} (h : (encodedBagsWhy certificate checked R0 kl).isSome = true) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro hit _
  let _ : ByResults := ⟨false, [], []⟩
  unfold encodedBagsWhy at h
  dsimp (config := { proj := false }) only at h
  split at h
  · next r hr =>
    split at h
    · simp at h
    next htr =>
    have htr : r.trusted = [] := by simpa using htr
    have hassums := termSteps_parse hr
    have hp : (keepLetsIf kl (quotientRead (encodedInput certificate) checked)).proof = checked.proof := by
      simp only [keepLetsIf, quotientRead, quotientReadWith]
      split <;> split <;> rfl
    rw [hp, ← (quotSteps_same (keepLetsIf kl (quotientRead (encodedInput certificate) checked)) r).1] at hassums
    replace htr := (quotSteps_same (keepLetsIf kl (quotientRead (encodedInput certificate) checked)) r).2.trans htr
    obtain ⟨Re, hmem, h⟩ := List.findSome?_isSome_iff.mp h
    obtain ⟨Rd, hRd, hsigs⟩ := encodedReadings_read hmem
    have hAs' := hAs _ (.encoded hR0 hmem)
    generalize ({ Re with contracts := Inox.BagInput.keptContracts certificate R0 Re } : InputRead) = Re at h hAs'
    split at h
    · next L C hv =>
      split at h
      · next hK =>
        obtain ⟨⟨⟨⟨⟨⟨hbags, hcc⟩, hty'⟩, hsig⟩, hD⟩, hq⟩, hck⟩ := by simpa only [Bool.and_eq_true] using hK
        have hs : (quotNegWhy (encodedInput certificate) (keepLetsIf kl (quotientRead (encodedInput certificate) checked))
            (quotSteps (keepLetsIf kl (quotientRead (encodedInput certificate) checked)) r) (some (encodedLams L)) Re).isSome = true := by simpa using h
        obtain ⟨hA, hU, hqb⟩ := quotientsAssumed_of_ok hO hRsp (fun P => (hTW P).toTypingWF) hq (Inox.BagInput.encodedInterps certificate R0 Re)
        exact Inox.BagInput.no_solution_of_encoded hO hRsp (hTW R0.program) (hAA _) hbags hcc hty' is hit.1
          (fun hit' vs hS => quotNegWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hassums htr (encodedLams_interps L) hs _ hAs' (hAA _).listed
            (sigsFitB_ok hsig) (Inox.Joined.interpsNoClo_of_declared (Inox.BagInput.interpsDeclared_of_all hD)) (Inox.BagInput.interpsPure_of_merges hty').wf
            (hA _ hit') hit' vs
            (Inox.BagInput.congruentValues_of_solution
              (R := { Re with interps := Inox.BagInput.encodedInterps certificate R0 Re }) hO hRsp (hTW _).toTypingWF
              ((Inox.BagInput.congruentTysB_congr
                (P := ({ Re with interps := Inox.BagInput.encodedInterps certificate R0 Re } : InputRead).program)
                (P' := Re.program) rfl rfl rfl _).trans hck)
              (repsOk_of_encoded hO (fun P => (hTW P).toTypingWF) hqb _ hU) hS) hS)
      · simp at h
    · simp at h
  · simp at h

set_option maxHeartbeats 1000000 in
/-- **The arm of the input with bags that its constraints compare**: the encoded input has no solution by the
arm of quotients, whose laws are those of the bags. -/
theorem encodedQuotWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked) (hAA : ∀ Q, O.AdmitsAll Q) {R0 : InputRead}
    {is : List Interpretation} (hAs : AsmsAlike O ({ R0 with interps := is } : InputRead).program)
    {kl : Bool} (h : (encodedQuotWhy certificate checked R0 kl).isSome = true) :
    InputRead.InterpsTyped O { R0 with interps := is } →
      InterpsFit { R0 with interps := is } → BagInterpsOk certificate R0 is →
      ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro hit hfit hB
  let _ : ByResults := ⟨false, [], []⟩
  unfold encodedQuotWhy at h
  dsimp (config := { proj := false }) only at h
  split at h
  · next r hr =>
    split at h
    · simp at h
    next htr =>
    have htr : r.trusted = [] := by simpa using htr
    have hassums := termSteps_parse hr
    have hp : (keepLetsIf kl (quotientRead (encodedInput certificate) checked)).proof = checked.proof := by
      simp only [keepLetsIf, quotientRead, quotientReadWith]
      split <;> split <;> rfl
    rw [hp, ← (quotSteps_same (keepLetsIf kl (quotientRead (encodedInput certificate) checked)) r).1] at hassums
    replace htr := (quotSteps_same (keepLetsIf kl (quotientRead (encodedInput certificate) checked)) r).2.trans htr
    obtain ⟨Re, -, h⟩ := List.findSome?_isSome_iff.mp h
    generalize ({ Re with contracts := Inox.BagInput.varsContracts certificate R0 Re } : InputRead) = Re at h
    split at h
    · next L C hv =>
      split at h
      · next hK =>
        obtain ⟨⟨⟨⟨⟨hK, hx⟩, hq⟩, hD⟩, hck⟩, hgu⟩ := by simpa only [Bool.and_eq_true, List.isEmpty_iff] using hK
        have hchk : Inox.BagInput.guardsUnused C R0 Re = false → Inox.BagInput.queryGuardOk R0 = true ∧
            Inox.Joined.fieldsClassCheck R0.ctors R0.sorts = true ∧
            Inox.BagInput.unintClassOk R0 (Inox.BagInput.queryGT R0) = true ∧
            Inox.BagInput.varsClassOk R0 (Inox.BagInput.queryGT R0) = true ∧
            Inox.BagInput.contractsClassOk R0 (Inox.BagInput.queryGT R0) = true := fun hf => by
          simp only [hf, Bool.false_or, Bool.and_eq_true] at hgu
          exact ⟨hgu.1.1.1.1, hgu.1.1.1.2, hgu.1.1.2, hgu.1.2, hgu.2⟩
        have hP := (hB (encoderSymbols_of_varsOf hv)).imp_right fun h => h Re L C hv
        have hok : Inox.BagInput.GuardedInterpsOk C R0 Re is :=
          hP.elim Inox.BagInput.InterpsPure.guardedOk Inox.BagInput.QuantInterpsOk.guardedOk
        obtain ⟨-, -, -, hGB, hcl⟩ := Inox.BagInput.guardFacts_of_checks hLL hv hK is hfit.declared hok hfit.sigs hit
        have : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program :=
          keepsAdmitted_of_lists hO hTW hLL (hAA _).listed hGB hcl hfit.wf hAs
        refine Inox.BagInput.no_solution_of_admCheck_congruent hO hv hK hx is hit (Inox.BagInput.guardTransfer_of_checks hO hRsp hEC
            (hTW R0.program).toAnswered hAA hLL hv hK is hfit.declared hP hok hfit.sigs hit hchk) hck
          fun js O1 h1 h2 h3 h4 hKA hit1 hfit1 vs hC hS => ?_
        have hs : (quotNegWhy (encodedInput certificate) (keepLetsIf kl (quotientRead (encodedInput certificate) checked))
            (quotSteps (keepLetsIf kl (quotientRead (encodedInput certificate) checked)) r) (some (encodedLams L)) (Inox.BagInput.refinedIn C R0 Re)).isSome = true := by simpa using h
        have hDecl := Inox.BagInput.interpsNoClo_withInterps hv hD js
        obtain ⟨hA, hU, hqb⟩ := quotientsAssumed_of_ok h1 h2 (fun Q => (h4 Q).toTypingWF) hq
          (Inox.BagInput.withInterps C { R0 with interps := js } Re).interps
        have hA : InputRead.QuotientsAssumed O1 (Inox.BagInput.withInterps C { R0 with interps := js } Re)
            (some (encodedLams L)) :=
          hA _ hit1
        rw [Inox.BagInput.refinedIn_withInterps] at hit1
        have hA := quotientsAssumed_refined (l := (Inox.BagInput.refinedIn C R0 Re).refined)
          (a := (Inox.BagInput.refinedIn C R0 Re).admLams) (encodedLams_refined L) hA
        have hCv := congruentValues_refined (l := (Inox.BagInput.refinedIn C R0 Re).refined)
          (a := (Inox.BagInput.refinedIn C R0 Re).admLams)
          (hC (repsOk_of_encoded h1 (fun Q => (h4 Q).toTypingWF) hqb _ hU))
        have hRf := Inox.BagInput.refinedIn_of_nil hx R0 Re
        exact quotNegWhy_sound_of (R := Inox.BagInput.refinedIn C R0 Re) sound hty h1 h3 h2 h4 hAccept hassums htr (encodedLams_interps L) hs _
          hKA hfit1 (fun _ => hDecl) (by rw [hRf]; exact hA) hit1 vs
          (by rw [hRf]; exact hCv) (by rw [hRf]; exact hS)
      · simp at h
    · simp at h
  · simp at h

/-- The arms of the inputs with quotients, under what the solver assumes of these. -/
theorem quotientWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {checked : Checked}
    (hAccept : accept certificate = .ok checked)
    (is : List Interpretation) (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    (h : (quotientWhy certificate checked).isSome = true) {R : InputRead}
    (hR : readInput certificate = .ok R)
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
        obtain ⟨⟨sk, gd⟩, -, hR'⟩ := List.mem_filterMap.mp (kindInputs_all hm)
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
      have := quotNegWhy_sound (r := quotSteps _ r) sound hty hO hEC hRsp hTW hLL hAccept
        (by rw [(quotSteps_same _ r).1]; exact hassums) ((quotSteps_same _ r).2.trans htr) LamCheck.interps_none h is
        (show AsmsAlike O ({ R with interps := is } : InputRead).program from hAs _ (.given hR)) hAL hfit.sigs (Inox.Joined.interpsNoClo_of_declared hfit.declared) hfit.wf hA' hit
      exact fun vs hC => this vs (congruentValues_kinds hC)
    · simp at h
  · simp at h

/-! ## The theorem -/

/-- What the verdict says, with either classes of function values: where these go by results, the
semantics gives the types of functions to the values of the classes (`ResultsIf`). -/
theorem inputSolutionWhy_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P)) [ByResults]
    {certificate : Logos.Sexp}
    (hAA : ByResults.on = false → ∀ Q, O.AdmitsAll Q)
    {is : List Interpretation} (hAs : ∀ R, AssumedInput certificate is R → AsmsAlike O R.program)
    (hRes : ByResults.on → ∀ P, InputProgram certificate P →
      (Inox.Joined.totalFns P != ByResults.anyLoose) = true → ResultsIf O P)
    (h : (inputSolutionWhy certificate).isSome = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } → (ByResults.on = false → BagInterpsOk certificate R is) →
      O.AdmitsListed ({ R with interps := is } : InputRead).program →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro hi hA hfit hB hAL vs hC hc
  have hit := interpsTyped_of hO hi hc (show R.refined = [] from readInput_refined hR)
  unfold inputSolutionWhy at h
  rcases isSome_orElse h with h | h
  · exact inputWhy_sound hO hEC hRsp hTW h hR is hit hfit.sigs vs
  split at h
  · next checked hAccept =>
    rcases isSome_orElse h with h | h
    · exact quotientWhy_sound sound hty hO hEC hRsp hTW hLL hAccept is hAs h hR hAL hfit hA hit vs hC
    rcases isSome_inOrder h with h | h
    · obtain ⟨caps, -, h⟩ := isSome_findSome? h
      obtain ⟨⟨tups, fns⟩, _, h⟩ := isSome_findSome? h
      exact hintedWhy_sound sound hty hO hEC hRsp hTW hLL hAccept hAA hAs hRes h hR hit hfit hB hAL
        (.inl (quotLawsOf_assumed hA)) vs hc
    split at h
    · simp at h
    next hon =>
    unfold encodedWhy at h
    split at h
    · next R0 sigsAt plain hk =>
      cases (readInput_eq hk).symm.trans hR
      rcases isSome_orElse h with h | h
      · exact encodedQuotWhy_sound sound hty hO hEC hRsp hTW hLL hAccept (hAA (by simpa using hon))
          (hAs _ (.given hR)) h hit hfit
          (hB (by simpa using hon)) vs
      rcases isSome_orElse h with h | h
      · exact encodedBagsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept (hAA (by simpa using hon)) hR hAs h hit hfit vs
      split at h
      swap
      · cases h
      rcases isSome_orElse h with h | h
      · exact encodedQuotWhy_sound sound hty hO hEC hRsp hTW hLL hAccept (hAA (by simpa using hon))
          (hAs _ (.given hR)) h hit hfit
          (hB (by simpa using hon)) vs
      · exact encodedBagsWhy_sound sound hty hO hEC hRsp hTW hLL hAccept (hAA (by simpa using hon)) hR hAs h hit hfit vs
    · simp at h
  · cases h

/-- `solutionWhyWith` is `inputSolutionWhy` with some types whose codes are all the integers. -/
theorem solutionWhyWith_some {on : Bool} {certificate : Logos.Sexp}
    (h : (solutionWhyWith on certificate).isSome = true) :
    ∃ Ts Ls, (inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate).isSome = true := by
  simp only [solutionWhyWith_eq_1] at h
  generalize hT : fullsOf on certificate = Ts at h
  generalize hL : loosesOf on certificate = Ls at h
  have key : ∀ Ls, (inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate <|>
      if Ts.isEmpty then none else inputSolutionWhy (_inst := ⟨on, [], Ls⟩) certificate).isSome = true →
      ∃ Ts Ls, (inputSolutionWhy (_inst := ⟨on, Ts, Ls⟩) certificate).isSome = true := by
    intro Ls h
    rcases isSome_orElse h with h | h
    · exact ⟨Ts, Ls, h⟩
    · split at h
      · cases h
      · exact ⟨[], Ls, h⟩
  rcases isSome_orElse h with h | h
  · exact key Ls h
  · obtain ⟨Fs, -, h⟩ := isSome_findSome? h
    exact key _ h

theorem totalFns_of_part {P : Program} (h : partFns P = false) : Inox.Joined.totalFns P = true := by
  obtain ⟨_, _, _, _, _, ft⟩ := P
  cases ft <;> simp_all [Inox.Joined.totalFns, partFns]

/-- `partialWhy` is `inputSolutionWhy` with the classes that go by results, where no function value need terminate. -/
theorem partialWhy_some {certificate : Logos.Sexp} (h : (partialWhy certificate).isSome = true) :
    ∃ Ts, (inputSolutionWhy (_inst := ⟨true, Ts, allLoose⟩) certificate).isSome = true := by
  unfold partialWhy at h
  split at h
  · next Ts _ =>
    rcases isSome_orElse h with h | h
    · exact ⟨Ts, h⟩
    · split at h
      · cases h
      · exact ⟨[], h⟩
  · cases h

/-- The input that a certificate reads has no solution where `certify` holds of it: no values of
its variables, of their types, make its constraints hold in its program, whatever the
interpretations of its uninterpreted functions, of their types, which are those that the input
declares (`InterpsFit`), and with pure bodies where the encoders of the certificate made datatypes of the bags of
the input (`BagInterpsOk`), where the solver's assumption of its quotients holds, if
it has some (`InputRead.QuotientsAssumed`). The function values of these values are congruent, if the
input has quotients (`InputRead.CongruentValues`). Its other hypotheses are the soundness
of Logos and that its evaluation preserves types, and that the oracle gives the semantics: it is
sound, answers extensional equalities as their definitions do, it respects the equality of values,
it answers `true` only to the questions whose definitions determine their answers, it admits every
closure, and it lists the lambdas of the functions of programs, and those of the interpretations with quantifiers. Where functions
are total, as under `--assume-checked`, it also assumes of the solution that the front-end has checked
the calls of the input (`InputRead.CallsTyped`). -/
theorem certify_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike O certificate is →
      InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } → (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  obtain ⟨c, hc, h⟩ := isSome_findSome? h
  have h : (solutionWhyWith false c).isSome = true ∨ (partialWhy c).isSome = true := by
    split at h
    · exact (isSome_orElse h).symm
    · exact isSome_orElse h
  rcases h with h | h
  swap
  · obtain ⟨Ts, h⟩ := partialWhy_some h
    let _ : ByResults := ⟨true, Ts, allLoose⟩
    exact fun is hAs hi hA hfit _ => inputSolutionWhy_sound sound hty hO hEC hRsp (fun P => (hAA P).typingFull hTA) hLL
      (fun off => by cases off) (hAs c hc)
      (fun on P _ ht _ => resultsOk_of_det hO ((hAA P).typingFull hTA) on fun h => by
        have hl : ByResults.anyLoose = true := rfl
        rw [hl] at ht h
        rcases h with h | h
        · rw [totalFns_of_part h] at ht; cases ht
        · cases h) h
      ((readInput_certificatesOf hc _ _ _).trans hR) hi hA hfit (fun off => by cases off) (hAA _).listed
  obtain ⟨Ts, Ls, h⟩ := solutionWhyWith_some (on := false) (certificate := c) h
  let _ : ByResults := ⟨false, Ts, Ls⟩
  exact fun is hAs hi hA hfit hB => inputSolutionWhy_sound sound hty hO hEC hRsp (fun P => (hAA P).typingFull hTA) hLL
    (fun _ => hAA) (hAs c hc) (fun on => by cases on) h
    ((readInput_certificatesOf hc _ _ _).trans hR) hi hA hfit (fun _ => hB c hc) (hAA _).listed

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
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike O certificate is →
      InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } → (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ∀ σ, Inox.Polarity.LeafUp (Inox.Polarity.ByS σ) O { R with interps := is }.program →
          ¬ StrengthenedSolution O { R with interps := is } σ vs :=
  fun is hAs hi hA hfit hB vs hC hc _ hσ hs =>
    certify_sound sound hty hO hEC hRsp hTA hAA hLL h hR is hAs hi hA hfit hB vs hC hc
      (inputSolution_of_strengthened hO hσ hs)

/-- `certify_sound` for `certifyTotal`, where the questions about the types of the closures that the
programs of the input may use are determined (`TypesDetR`), where functions are total and evaluation
gives values that the semantics admits (`KeepsAdmitted`), as they are where the program is
admissible: no oracle determines them for every program (a lambda whose termination depends on the
negation of itself has none). -/
theorem certifyTotal_sound {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingFull P)
    (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp}
    (hD : ∀ c ∈ certificatesOf certificate, ∀ P, InputProgram c P →
      Inox.Joined.totalFns P = true → KeepsAdmitted O P → TypesDetR O P)
    (h : certifyTotal certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike O certificate is →
      InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } →
      O.AdmitsListed ({ R with interps := is } : InputRead).program →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ InputSolution O { R with interps := is } vs := by
  obtain ⟨c, hc, h⟩ := isSome_findSome? h
  obtain ⟨Ts, Ls, h⟩ := solutionWhyWith_some (on := true) (certificate := c) h
  let _ : ByResults := ⟨true, Ts, Ls⟩
  exact fun is hAs hi hA hfit hAL => inputSolutionWhy_sound sound hty hO hEC hRsp hTW hLL (fun off => by cases off) (hAs c hc)
    (fun on P hP ht _ => resultsOk_of_det hO (hTW P) on fun h => hD c hc P hP (h.elim totalFns_of_part fun h => by
      rw [h] at ht; simpa using ht) ‹_›) h
    ((readInput_certificatesOf hc _ _ _).trans hR) hi hA hfit (fun off => by cases off) hAL

/-- What the quantifiers of `certifyTotal_sound` range over: its hypotheses hold of the oracle
`noAsmOracle`, which admits exactly the closures that assume nothing, those whose evaluation comes
to no `PropAssume` and so reads no answers of the oracle, given the safe functions of the program
(`noAsmV (safeAll P)`, in a program whose functions are total). Every oracle that the typings
need admits these closures (`Oracle.TypingWF.admits`), and no oracle that admits all closures has
determined types (`not_all_admits_typesDet`). It takes that this oracle admits the closures of the
lambdas of the program of the input, with the interpretations of its uninterpreted functions, as it does where
these assume nothing (`admitsListed_noAsm`). So, where `certifyTotal` holds of a certificate, there are no
interpretations of its uninterpreted functions and values of its variables, typed with the closures
that assume nothing, that make its constraints hold. -/
theorem certifyTotal_sound_noAsm (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp}
    (h : certifyTotal certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike noAsmOracle certificate is →
      InputRead.InterpsOfTypes noAsmOracle { R with interps := is } →
      InputRead.QuotientsAssumed noAsmOracle { R with interps := is } →
      InterpsFit { R with interps := is } →
      noAsmOracle.AdmitsListed ({ R with interps := is } : InputRead).program →
      ∀ vs, InputRead.CongruentValues noAsmOracle { R with interps := is } vs →
        InputRead.CallsChecked noAsmOracle { R with interps := is } vs →
        ¬ InputSolution noAsmOracle { R with interps := is } vs :=
  certifyTotal_sound sound hty noAsmOracle_sound noAsmOracle_extCoherent noAsmOracle_respects
    noAsmOracle_typingWF lamsListed_noAsm (fun _ _ P _ ht _ => noAsmOracle_typesDetR (by
      obtain ⟨_, _, _, _, _, ft⟩ := P
      cases ft <;> simp_all [Joined.totalFns, progPartial])) h hR

/-- Semantic version of `certify_sound`: where `certify` holds of a certificate, no values of
its variables, of their types, make its decided constraints hold in its program (`DecidedSolution`,
with `PropAssume` guarded as in the semantics), whatever the interpretations of its uninterpreted
functions, of their types. -/
theorem certify_sound_sem {O : Oracle} (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTA : O.Answered)
    (hAA : ∀ P, O.AdmitsAll P) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike O certificate is →
      InputRead.InterpsOfTypes O { R with interps := is } →
      InputRead.QuotientsAssumed O { R with interps := is } →
      InterpsFit { R with interps := is } → (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      ∀ vs, InputRead.CongruentValues O { R with interps := is } vs →
        InputRead.CallsChecked O { R with interps := is } vs →
        ¬ DecidedSolution O { R with interps := is } vs :=
  fun is hAs hi hA hfit hB vs hC hc hs => certify_sound sound hty hO hEC hRsp hTA hAA hLL h hR is hAs hi hA hfit hB vs hC hc
    ((inputSolution_iff hO ((hAA R.program).typingFull hTA)).2 hs)

/-- `certify_sound` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike Oracle.listing certificate is →
      InputRead.InterpsOfTypes Oracle.listing { R with interps := is } →
      InputRead.QuotientsAssumed Oracle.listing { R with interps := is } →
      InterpsFit { R with interps := is } → (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      ∀ vs, InputRead.CongruentValues Oracle.listing { R with interps := is } vs →
        InputRead.CallsChecked Oracle.listing { R with interps := is } vs →
        ¬ InputSolution Oracle.listing { R with interps := is } vs :=
  certify_sound sound hty Oracle.listing_sound Oracle.listing_extCoherent Oracle.listing_respects
    (admitting_typingDet equivClosed_all) (fun _ _ _ => rfl) lamsListed_listing h hR

/-- `certify_sound_sem` for the oracle of the semantics: its only hypotheses are on Logos. -/
theorem certify_sound_intended_sem (sound : LogosSound) (hty : Inox.Extend.LogosTyping)
    {certificate : Logos.Sexp}
    (h : certify certificate = true) {R : InputRead}
    (hR : readInput certificate = .ok R) :
    ∀ (is : List Interpretation), AssumptionsAlike Oracle.listing certificate is →
      InputRead.InterpsOfTypes Oracle.listing { R with interps := is } →
      InputRead.QuotientsAssumed Oracle.listing { R with interps := is } →
      InterpsFit { R with interps := is } → (∀ c ∈ certificatesOf certificate, BagInterpsOk c R is) →
      ∀ vs, InputRead.CongruentValues Oracle.listing { R with interps := is } vs →
        InputRead.CallsChecked Oracle.listing { R with interps := is } vs →
        ¬ DecidedSolution Oracle.listing { R with interps := is } vs :=
  certify_sound_sem sound hty Oracle.listing_sound Oracle.listing_extCoherent Oracle.listing_respects
    (admitting_typingDet equivClosed_all) (fun _ _ _ => rfl) lamsListed_listing h hR

end Inox.Certify
