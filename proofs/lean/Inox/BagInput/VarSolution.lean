/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.AdmHooksOf
public import Inox.BagInput.QuantFns
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The solutions of an input whose variables are functions

The values of the variables of the input have encodings under `varOracle` (`varsFwd_of`), also of types of functions
with refinements, whose parameters may be such functions, so that a solution of the input gives one of the encoded
input (`solution_vars`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The arguments of the functions of the coverage and their encodings correspond in both directions under `varOracle`,
and are the same where their encodings are: tuples of types without refinements, of functions of the coverage. -/
theorem argFn_alike (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {Te : Types} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) [] []) {b : Bool} {t : Ty} {k : Kind}
    (hc1 : fnTyCheck C.names C.sig (elemTy C.elems) Te C.own C.pairs (exactFns C) (argSorts C) b t k = true)
    (hc2 : argFo (foOf C.sig) k = true) (he : erase t = t) :
    (b = true → EncAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k) ∧
      ArgAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have r0 := Inox.Bridge.resolve_empty hO1
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hT ok X Y hY ts u ks k
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := fun {G} => varAsms (G := G) hna
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel
  generalize varOracle O C R0 Re Ls = O1 at *
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  exact posTy_base (X := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C) (G := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds)
    (Y := fun b s args k => (b, s, args, k) ∈ argSorts C)
    hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs)
    (hna fun _ _ h => by exact h.elim (fun h => ⟨_, exactFns_sub _ h⟩) fun h => ⟨_, h⟩)
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk) hFn.2.2.2 hs hT hap
    hY.alike
    (fun t k h he => by
      have := hk.plainA Te [] [] hT t k h he
      rwa [r0] at this) (fun ts u ks k h1 h2 h3 h4 => by
        have := hex (fun b s args k hs => (hY b s args k hs).1) h1 h2 h3 h4; rwa [r0] at this)
    ((fnTyCheck_sound ownd elems _ (Nat.lt_succ_self _) hc1).move (sigOf_extends hfa)) he hc2

/-- **The values of the types of `refTyCheck` have encodings** under `varOracle`, where those of the sorts that hold
functions do; those below the size `m0` where those of the sorts of `D` do. -/
theorem refTy_at (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {F : List (Id × List Ty × Kind)}
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    {Te : Types} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) [] [])
    {I : Insts} (hI0 : I.all = (refInsts C R0.program Re.program Te).all)
    (hIs0 : I.same = (refInsts C R0.program Re.program Te).same)
    (hIf : ∀ a s args args' k, (a, (s, args, args', k)) ∈ I.fns → ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none a Γ (.ADTType s args) (.ADTType s args') k)
    {D : List (Bool × SortInst)} {m0 : Option Nat} (hDs : ∀ a s args args' k, (a, (s, args, args', k)) ∈ D → ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re m0 a Γ (.ADTType s args) (.ADTType s args') k)
    {a d : Bool} {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}
    (hrt : refTyCheck C F I (detInsts C R0.program Re.program) Te D a d Γ t t' k = true)
    (m : Option Nat) (hm : d = true → m = none) (hm0 : d = false → m = m0) :
    CovEnc (varOracle O C R0 Re Ls) C R0 Re m a Γ t t' k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types without refinements
  have pos : ∀ t k, foPosTyCheck C F Te t k = true → erase t = t →
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := fun t k h1 he => by
    have := (foPos_enc hO hTW hR (hTWF _) hok hng h hi hc hU hne htot hsc hbl how hel hf hEx hk hTe hT hY hD r0 h1 he).2
    rwa [r0] at this
  have hal0 := fun {b t k} => argFn_alike hO hTW hR hok h hi hc hU hne htot hsc hbl how hel hEx hk hY hTe hT
    (b := b) (t := t) (k := k)
  have hadm := fun {S ok K X Y D} => @admitsFwd_of O C R0 Re hO hTW hR (hTWF _) hok hng hne _ hf _ _ _ hTe hT S ok K X Y D
  have hadmS := fun {S ok K X Y D} => @admitsFwdS_of O C R0 Re hO hTW hR hne _ hf _ _ _ hTe hT S ok K X Y D
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hT ok X Y hY ts u ks k
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc'
  have hna := fun {G} => varAsms (G := G) hna
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hR1 hok h hi hc hbl hel
  have hall : exactFns C = [] → ∀ t v, (varOracle O C R0 Re Ls).admits Re.program t v = true := fun hx t v => by
    rw [varOracle_admits hng hx]; exact hTWF _ t v
  have hRD := fun hG {a Γ t t' k} => refDetCheck_sound hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hpl hf
    hk hkS hG hY (fuel := refFuel) (a := a) (Γ := Γ) (t := t) (t' := t') (k := k)
  generalize varOracle O C R0 Re Ls = O1 at *
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the sorts at type arguments with refinements
  have hI := refInsts_sound hO1 hok h hc hbl hF hB Te
  have hIs := refInsts_same (R0 := R0) (Re := Re) hc Te
  rw [← hI0] at hI hIs
  rw [← hIs0] at hIs
  generalize detInsts C R0.program Re.program = J at *
  -- the predicates, which may mention the variables in scope
  have hpred : ∀ Γ k x p p', termsCheck C Te ((x, k) :: Γ) p p' = true → ∀ vars vars' v v',
      VarsRel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) Γ
        vars vars' →
      Rel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) k v v' →
      O1.holds R0.program (.Env [] (.Binding x v :: vars)) p = true →
        O1.holds Re.program (.Env [] (.Binding x v' :: vars')) p' = true := by
    intro Γ k x p p' hc vars vars' v v' ⟨V, hE, hL⟩ hv hp
    rw [← holds_envEV hT1 (envEV_cons hE x (Inox.Equivalent.eqv_refl v'))]
    refine termsCheck_fwd hB hok hfa hFn hW hpe hsk hR1 hT1 hc (env := .Env [] (.Binding x v :: vars))
      (env' := .Env [] (.Binding x v' :: V)) hT (fun y ky hy => ?_) hp
    simp only [List.lookup_cons] at hy
    by_cases e : y = x
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hy
      subst hy
      exact ⟨v, v', by simp [env_vars, lookup_var], by simp [env_vars, lookup_var], hv⟩
    · have e' : (y == x) = false := by simpa using e
      simp only [e'] at hy
      obtain ⟨a, a', h3, h4, h5⟩ := hL y ky hy
      exact ⟨a, a', by simpa [env_vars, lookup_var, e] using h3, by simpa [env_vars, lookup_var, e] using h4, h5⟩
  -- the functions of types whose results have refinements
  have hfnE : ∀ Γ T t t' As As' u ks k qS qP, fnEncCheck C F I J Te Γ As t t' u ks k = true →
      erase T = .FunctionType As (erase u) → erase t = .TupleType As → erase t' = .TupleType As' →
      TeleQ O1 R0.program t qS → TeleQ O1 Re.program t' qP →
      ((sigOf C).asms = true → erase t = t → ∀ vars f f',
        O1.has_type R0.program (.Env [] vars) f T = true →
          (∃ ps b e, f' = .ClosureV ps b e) →
            admissible O1 Re.program (O1.lambdas Re.program) (encTy C.names (.FunctionType As (erase u))) f' = true →
              O1.has_type R0.program (.Env [] []) f (.FunctionType As (erase u)) = true ∨
                admitted O1 Re.program (encTy C.names (.FunctionType As (erase u))) f' = true) →
      IsFn T →
      (tidyFree (keptAt C.names (sigOf C)) u = true → tidyFree (keptAt C.names (sigOf C)) T = true) →
      FnEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
        (sigOf C) Γ T As As' qS qP u ks k := by
    intro Γ T t t' As As' u ks k qS qP hf ee eA eA' tS tP hty hfn htd
    simp only [fnEncCheck, argsCheck, Bool.and_eq_true, List.any_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨⟨g, gk⟩, hg, hg1, hg2⟩, h1⟩, h3⟩, h4⟩, h5⟩, htf⟩ := hf
    cases tyEq_eq hg1
    cases kindEq_eq hg2
    have ha0 := fnTyCheck_sound ownd elems _ (Nat.lt_succ_self _) h1
    have hut : erase (.TupleType As) = .TupleType As := by rw [← eA, erase_erase]
    have hal := hal0 h1 h3 hut
    have htd' : tidyFree (keptAt C.names (sigOf C)) (erase u) = true ∨
        dropsAt C.names (sigOf C) (.FunctionType As (erase u)) = true := by
      simp only [Bool.or_eq_true] at htf
      exact htf.imp (tidyFree_erase _) id
    -- the results: of a type of `PosTy`, or bags from which the encoder drops the keys of multiplicity 0
    obtain ⟨hpt, hpr, p2⟩ : PosTy C.sig.sig C.names (TeOf Te) _ _ _ _ _ _ (.FunctionType As (erase u)) (.fn ks k) ∧
        (∀ vars vars' v v', RelA O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
          (sigOf C) (erase u) k v v' → Tidy O1 Re.program C.names (keptAt C.names (sigOf C)) (erase u) v' →
          O1.has_type R0.program (.Env [] vars) v (erase u) = true →
            O1.has_type Re.program (.Env [] vars') v' (encTy C.names (erase u)) = true) ∧
        SameTy O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
          (erase u) k := by
      simp only [Bool.or_eq_true] at h4
      rcases h4 with h4 | h4
      · obtain ⟨p1, p2⟩ := pos _ _ h4 (erase_erase u)
        exact ⟨PosTy.fn hg ha0 h3 (posTyCheck_sound ownd elems _ (Nat.lt_succ_self _) h4) htd', p1.pair, p2⟩
      · obtain ⟨B, i, k', eu, rfl, g1, g2, hi, hd, ha, hbk⟩ := dropResCheck_sound h4
        have eB : erase (.BagType B) = .BagType B := by rw [← eu, erase_erase]
        have hE := sigOf_extends hfa
        have hd' := hd
        simp only [dropsAt, Bool.and_eq_true] at hd'
        rw [eu] at hg ⊢
        exact ⟨.drop hg ha0 h3 (fnTyCheck_sound ownd elems _ (Nat.lt_succ_self _) g1) g2 hi ha hbk hd,
          dropTyped_of hB hSo hFn.2.2.2 (dropKeysCheck_of_cover h) hT hd'.1.1 hd'.1.2 hi (ha.move hE) (hE.bag _ _ hbk)
            (by simpa only [erase, Ty.BagType.injEq] using eB), (hal0 g1 g2 eB).2.2⟩
    have ad := hadm (fun b s args k hs => (hY b s args k hs).1 []) (fun s args k hs => (hD s args k hs).2.1 [])
      hpt hg (by rw [r0, ← ee, erase_erase]) (by rw [r0]; exact hpt.fn_tidy)
    have adS := hadmS (fun b s args k hs => (hY b s args k hs).1 []) (fun s args k hs => (hD s args k hs).2.1 [])
      hpt hg (by rw [r0, ← ee, erase_erase])
    rw [r0] at ad adS
    have hAA : (erase t = t ∧ t' = encTy C.names t) ∨
        (sigOf C).asms = false ∧ (RefArg (sigOf C) C.names (TeOf Te) (InstOf I.all) [] t t' (.tuple ks) ∨
          refParamsCheck C J Γ t t' (.tuple ks) = true) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h5
      exact h5.imp (fun h => ⟨tyEq_eq h.1, (tyEq_eq h.2).symm⟩) fun h => ⟨h.1, h.2.imp
        (fun h => (refArgCheck_sound _ (Nat.lt_succ_self _) h).move (sigOf_extends hfa)) id⟩
    have args : ArgsEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
        (sigOf C) Γ As As' qS qP ks := by
      rcases hAA with ⟨h3, h4⟩ | ⟨h0, h3 | h3⟩
      · exact argsEnc_plain hO1 hT1 tS tP eA eA' h3 h4 (by rw [h3.symm.trans eA]; exact hal.2.1)
          (hna (G := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) (fun _ _ h => ⟨_, h⟩) ⟨_, _, _, hg⟩) Γ
      · exact argsEnc_refArg hT1 tS tP eA eA' hB hSo (Coverage.funs_parts hok hF).2.2 hT hI h3 hal.2.1 h0 Γ
      · simp only [refParamsCheck, Bool.and_eq_true] at h3
        obtain ⟨hE, hD⟩ := hRD h3.1 h3.2
        exact argsEnc_refDet tS tP eA eA' hE hD h0
    refine { args with
      shape := ee, args0 := hal.2.1, sameA := hal.2.2, res0 := hpr, sameR := p2
      adm := fun vars f f' hf1 hr hc => ?_, fwd := fun f hf => ?_ }
    · have ha1 := typed_admitted_fn hO1 hT1 hfn hf1
      rw [admitted_erase (u := erase T) (erase_erase _).symm] at ha1
      rw [ee] at hc ha1 ⊢
      by_cases has : (sigOf C).asms = true
      · obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
        exact (hty has (hAA.elim (·.1) fun h => absurd (has.symm.trans h.1) (by simp)) vars f _ hf1
          ⟨ps, b, e, rfl⟩ hc).elim (fun h => ad.adm f _ ha1 ⟨fun _ => h, vars, T, hfn, ee, hf1⟩ hr hc) id
      · exact ad.adm f f' ha1 ⟨fun h => absurd h has, vars, T, hfn, ee, hf1⟩ hr hc
    · rw [ee] at hf ⊢
      simp only [Bool.or_eq_true] at htf
      rcases htf with htf | hd
      · obtain ⟨w, f', q, hr, hc, -⟩ := ad.fwd f hf
        exact ⟨w, f', q, hr, hc, .free (htd htf)⟩
      · obtain ⟨w, f', q, hr, hc, hs⟩ := adS f hf
        exact ⟨w, f', q, hr, hc, (hs hd).tidy T ee⟩
  exact refTy_encAt hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hs hap (fun _ _ h => keyC_sound h)
    (fun _ t k ht => ⟨ht.1, fun _ => (pos t k ht.2 ht.1).1.toPair, (pos t k ht.2 ht.1).1.below hT1⟩) hpred
    (fun Γ ts ts' u ks k hc => hfnE Γ _ _ (.TupleType ts') _ _ u ks k _ _ hc (by simp only [erase])
      (by simp only [erase]) (by simp only [erase]) (teleQ_tuple hO1 hT1 ts) (teleQ_tuple hO1 hT1 ts')
      (fun _ he vars f f' hf _ _ => by
        simp only [erase, Ty.TupleType.injEq] at he
        have := typed_erase_result hO1 hT1 he hf
        rw [he]
        rw [has_type_vars hO1 hT1 (by simp only [erase, he, erase_erase]) _ vars []] at this
        exact .inl this)
      trivial fun h => by simpa only [tidyFree] using h)
    (fun Γ ps ps' u ks k hp => by
      simp only [piEncCheck, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hp
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      refine ⟨h1, hfnE Γ _ _ (argTuple ps') _ _ u ks k _ _ h2 (by simp only [erase]) (erase_argTuple ps)
        (erase_argTuple ps') (teleQ_argTuple hO1 hT1 ps) (teleQ_argTuple hO1 hT1 ps')
        (fun has he vars f f' hf hcl hc => ?_) trivial
        fun h => by simpa only [tidyFree] using h⟩
      rcases h3 with (h3 | h3) | h3
      · exact absurd ((show C.sig.asms = true from has).symm.trans h3) (by simp)
      · obtain ⟨_, _, _, rfl⟩ := hcl
        refine .inr ?_
        unfold admitted
        simp only [hc, Bool.true_and, Bool.or_eq_true]
        exact .inr (hall (by simpa using h3) _ _)
      · have hut : erase (.TupleType (erase_params ps)) = .TupleType (erase_params ps) := by
          simp only [erase, erase_all_erase_params]
        have := argTy_det hB hSo hFn.2.2.2 hT ((argTyCheck_sound _ (Nat.lt_succ_self _) h3).move (sigOf_extends hfa)) hut
        rw [r0] at this
        exact .inl (pi_typed_erase hO1 hT1 (argTuple_plain he) this hf))
    (fun A A' i hc => by
      obtain ⟨k, h1, h2, h3⟩ := refBagCheck_sound hc
      exact refArg_bag hB hSo hFn.2.2.2 hT1 hT hI (h1.move (sigOf_extends hfa)) ((sigOf_extends hfa).bag _ _ h2) h3)
    (fun a d s args args' k h Γ m _ hm0 => by
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      swap
      · obtain ⟨b, hb, h | ⟨hd, h⟩⟩ := hasFnInst_sound h
        · exact (RefEnc.below (hIf _ _ _ _ _ h Γ) m).arg hb
        · exact hm0 hd ▸ (hDs _ _ _ _ _ h Γ).arg hb
      simp only [refInstCheck, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine RefEnc.below (inst_refEnc hB hSo hFn.2.2.2 hT1 hT hI
        ((refArgCheck_sound _ (Nat.lt_succ_self _) h1).move (sigOf_extends hfa)) (fun ha => ?_) Γ) m
      subst ha
      exact ⟨(pos _ _ (by simpa using h3) (erase_erase _)).1.toPair, fun n vars vars' =>
        sameInsts_below hB hT1 hT hI hIs n _ _ _ _ (hasInst_mem (by simpa using h2)) vars vars'⟩)
    (fun t k h => (closedField_sound h.1).1) fieldSort_sound
    (fun _ t k h => ⟨(closedField_sound h.1).2 hO1, (closedField_sound h.1).1.1, h.2⟩)
    (refTyOf_sound _ (Nat.lt_succ_self _) hrt) m hm hm0

/-- **The values of the sorts of `encInsts` that hold functions have encodings** under `varOracle`. -/
theorem encInsts_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {F : List (Id × List Ty × Kind)}
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    {Te : Types} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) [] []) :
    ∀ e ∈ (encInsts C F (detInsts C R0.program Re.program) R0.program Re.program Te).fns, ∀ Γ,
      CovEnc (varOracle O C R0 Re Ls) C R0 Re none e.1 Γ (.ADTType e.2.1 e.2.2.1) (.ADTType e.2.1 e.2.2.2.1) e.2.2.2.2 := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  refine instLayers_all (fun I D hI hDc => ?_) _ _ _ fun _ h => by cases h
  have hs := fun a s args args' k (hm : (a, (s, args, args', k)) ∈ D) => fnInstCheck_sound hO1 (hDc _ hm)
  rintro ⟨a, s, args, args', k⟩ he Γ
  refine fnInsts_enc hB.toBaseCore (D := fun a s args args' k => (a, (s, args, args', k)) ∈ D)
    (rel := fun a G G' k => refTyCheck C F { refInsts C R0.program Re.program Te with fns := I }
      (detInsts C R0.program Re.program) Te D a false [] G G' k = true)
    (fun n ih a G G' k hr => refTy_at hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS hY hD hW
      hTe hT (I := { refInsts C R0.program Re.program Te with fns := I }) rfl rfl (fun _ _ _ _ _ hm Γ => hI _ hm Γ) ih hr
      _ (fun h => by cases h) fun _ => rfl)
    (fun a s args args' k hm => ?_) he Γ
  obtain ⟨h1, h2, tps, h3⟩ := hs _ _ _ _ _ hm
  refine ⟨h1.fwd hO1 hT1 h2 fun k x p p' hp v v' hv hh => ?_, tps, h3.mono fun h => ?_⟩
  · exact termCheck_fwd hB hok hfa hFn hW hpe hsk hR1 hT1 hp hT [] [] hv hh
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    exact ⟨h.1, fun ha => h.2.resolve_left (by simp [ha])⟩

/-- The values of the types `C.varFns` have encodings under `varOracle`. -/
theorem varsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {F : List (Id × List Ty × Kind)}
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    (hvc : varFnsCheck C F (encInsts C F (detInsts C R0.program Re.program) R0.program Re.program)
      (detInsts C R0.program Re.program) = true) :
    VarsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) C.varFns := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hfr := Inox.Rules.fRespects_noGraph_answered (P := R0.program) hO1 hR1 hT1
  intro Te Γ k t t' hm hT vars vars0 hΓ v hv
  have hv1 := List.all_eq_true.1 hvc _ hm
  simp only [Bool.and_eq_true] at hv1
  obtain ⟨hTe, hrt⟩ := hv1
  have enc := refTy_at hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS hY hD hW hTe hT
    (I := encInsts C F (detInsts C R0.program Re.program) R0.program Re.program Te) rfl rfl
    (fun a s args args' k hm => encInsts_sound hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS hY hD hW
      hTe hT (a, s, args, args', k) hm) (D := []) (m0 := none) (fun _ _ _ _ _ h => by cases h) hrt none (fun h => by cases h) fun _ => rfl
  obtain ⟨w, v', q, hr, ht⟩ := RefEnc.fwd enc vars vars0 v ⟨vars0, envEV_refl _, hΓ⟩ hv
  exact ⟨w, v', q, .inr hfr, hr, fun vars' hr' => ht vars' ⟨vars', envEV_refl _, hr'⟩⟩

/-- A solution of the input gives one of the encoded input under `varOracle`, where the checks hold. -/
theorem solution_vars (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (hng : hasGenUnints R0 = false) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    (hvc : varsEncCheck C R0.program Re.program = true)
    (hvs : varSortsCheck C R0.program Re.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true)
    (hel : elemsCheck C R0 Re n = true) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)) {vs : List Value} (hs : Solves O R0 vs) :
    ∃ vs', InputSolution (varOracle O C R0 Re Ls) Re vs' :=
  solution_at (encOracle_sound hO hTW hR hne) (encOracle_answered hO hTW hR hne) (encOracle_respects hO hTW hR hne) hok h hi hc hU
    hW
    (varsFwd_of hO hTW hR hTWF hok hng h hi hc hU hne htot hsc hbl how hel hf hEx hpl hk hkS hY
      (dataSorts_sound hO hTW hR (hTWF _) hok hng h hi hc hU hne htot hsc hvs hbl how hel hf hEx hk hY hW) hW hvc)
    (hs.sameAt (encOracle_sameAt hO hTW hR hne))

end

end Inox.BagInput
