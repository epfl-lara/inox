/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Dispatchers
public import Inox.Joined.Applications.Refined
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}

/-!
# Uninterpreted functions without parameters

The bodies of the functions of the input may call uninterpreted functions without parameters, such as
a constant that only a definition mentions. The query has these as functions of no parameters
(`Link.uk`), which the graph answers with the value of the interpretation (`ukGraph`). An
interpretation may have no value under partial functions, and then the graph has none: no theorem
asks that it has one.
-/

/-- What `ukCheck` checks of the constant `c` of the query that an uninterpreted function without
parameters is lowered to. -/
theorem ukCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {h g c : Id}
    (hc : ukCheck R r L (h, g, c) = true) :
    (∃ f' tps T, R.unintTys.find? (·.1 == L.fn h) = some (f', tps, T) ∧
      (L.θs.lookup h = none → tps = [] ∧ L.fn h = h) ∧
      (∀ θ, L.θs.lookup h = some θ → θ.length = tps.length ∧ R.fvTy h = none ∧
        L.fieldFnTy R h = none) ∧
      R.fnOk (tyAt (tps.zip ((L.θs.lookup h).getD [])) T) = true) ∧
    R.vars.lookup h = none ∧ L.ψ.lookup h = some g ∧
    (∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧ ∀ s ∈ freeSigs r, s.name = c →
      s.app = false ∧ s.fail = false ∧ s.params = [] ∧ L.resTo R r g U s.ret = true) ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧ (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧
    (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧ L.lm.lookup c = none ∧
    L.lc.lookup c = none ∧ L.lf.lookup c = none ∧ (∀ t ∈ L.tysAll, t.1 ≠ c) ∧
    (∀ p ∈ L.gf, p.2 ≠ c) ∧ (∀ p ∈ L.nf, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) := by
  unfold ukCheck at hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfd, hv⟩, hψ⟩, hs⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, htys⟩, hgf⟩,
    hnf⟩, hφ⟩, he⟩ := hc
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at hυ hmg hcs hfps htys hgf hnf hφ he
  refine ⟨?_, hv, hψ, ?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, htys, hgf, hnf, hφ, he⟩
  · simp only [Option.any_eq_true, Bool.and_eq_true] at hfd
    obtain ⟨⟨f', tps, T⟩, hfd, htps, htot⟩ := hfd
    exact ⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
      fun θ h0 => by simpa [h0, and_assoc] using htps, htot⟩
  · split at hs
    · next Ts U hg =>
      refine ⟨Ts, U, hg, fun s hs0 hn => ?_⟩
      have := List.all_eq_true.mp hs s hs0
      simpa [hn, and_assoc] using this
    · cases hs

/-- The graph answers a constant of `uk` that no other table answers with what the graph of the
applications answers the code of the interpretation. -/
theorem uk_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} {D : List Data}
    {h g c : Id} (hnd : (L.uk.map (·.2.2)).Nodup) (hm : (h, g, c) ∈ L.uk)
    (hc : ukCheck R r L (h, g, c) = true) :
    ∃ gg, appGraph cd O R L C D g = some gg ∧ appGraph cd O R L C D c = some fun _ =>
      gg [.IntV (cd (interpTy R (L.fn h) ((L.θs.lookup h).getD []))
        (interpAt R (L.fn h) ((L.θs.lookup h).getD [])))] := by
  obtain ⟨-, -, -, ⟨Ts, U, hTg, -⟩, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, hty, hgf, hnf, -, -⟩ := ukCheck_spec hc
  have h1 : ¬ ∃ m ∈ L.mg, m.h = c := fun ⟨m, hm', he⟩ => (hmg m hm').1 he
  have h2 : ¬ ∃ m ∈ L.mg, m.c = c := fun ⟨m, hm', he⟩ => (hmg m hm').2 he
  have h3 : L.υ.find? (·.2 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)
  have h4 : L.cs.find? (·.1 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he)
  have h5 : L.fps.find? (·.1 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he)
  have ht : L.tys.find? (·.1 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q (List.mem_append_left _ hq) (by simpa using he)
  have htD : L.tysD.find? (·.1 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hty _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) (by simpa using he)
  have hg0 : L.gf.find? (·.2 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hgf q hq (by simpa using he)
  have hn0 : L.nf.find? (·.1 == c) = none :=
    List.find?_eq_none.mpr fun q hq he => hnf q hq (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.uk.find? (·.2.2 == c) = some q := by
    rcases h' : L.uk.find? (·.2.2 == c) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (h, g, c) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  obtain ⟨gg, hgg⟩ : ∃ gg, appGraph cd O R L C D g = some gg :=
    Option.isSome_iff_exists.mp (by simp [appGraph, hTg])
  refine ⟨gg, hgg, ?_⟩
  simp only [appGraph, hTg, Option.some.injEq] at hgg
  subst hgg
  simp [appGraph, hT, h3, mergeGraph, h1, h2, h4, hl, h5, hlc, hlf, typingGraph, ht, htD, gfGraph, hg0,
    nfGraph, hn0, ukGraph, hq, hTg]

/-- The values that the graph gives a constant of `uk` are of the type of the constant. -/
theorem uk_ty {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} (hF : FoData (dataOf r))
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hnd : (L.uk.map (·.2.2)).Nodup) {h g : Id} {s : Sig} (hs : s ∈ freeSigs r)
    (hm : (h, g, s.name) ∈ L.uk) (hc : ukCheck R r L (h, g, s.name) = true) :
    GraphTy (appGraph cd O R L C (dataOf r)) (dataOf r) s := by
  obtain ⟨gg, hgg, hgc⟩ := uk_graph (cd := cd) (O := O) (C := C) (D := dataOf r) hnd hm hc
  obtain ⟨-, -, -, ⟨Ts, U, hTg, hsig⟩, -⟩ := ukCheck_spec hc
  obtain ⟨-, -, -, hr⟩ := hsig s hs rfl
  have hr := resTo_ty hr
  rw [appGraph_app hTg (hr.elim fnRes_resOk (·.2.2))] at hgg
  cases hgg
  refine ⟨_, hgc, fun vs v _ hv => ⟨?_, fun vs' v' _ _ hv' => ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr, -⟩
    · exact appFun_ty hM hF (dataHasV_link hM hF hrm) (lowHasV_link hF hrf) hr _ v hv
    · obtain ⟨i, rfl⟩ := appFun_fn _ v hv
      rw [hsr]; simp [HasV]
  · rw [hv] at hv'
    cases hv'
    rfl

/-- **The graph of the link answers the constants that uninterpreted functions without parameters are
lowered to** with the lowering of the values of their interpretations, gets stuck where these do, and
has a value only where they halt. Nothing is asked of an interpretation but that its values are of the
type of the function. -/
theorem uconstsOk_link {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) (hD : Decides O R.program) {r : TermSteps}
    {L : Link} [PerLink O R L] (hit : R.InterpsTyped O)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hnq : L.quots = none)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds)
    (huk : (L.uk.map (·.2.2)).Nodup ∧ ∀ p ∈ L.uk, ukCheck R r L p = true)
    (hur : L.ur = [] ∨ L.ur = L.refsOf R) :
    UconstsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
      (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
  intro f θ c' g' k hu hk
  simp only [Link.sig, hnq, Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.mk.injEq] at hu
  obtain ⟨h, hkey, ⟨g, c⟩, hl, hu⟩ := hu
  obtain ⟨rfl, rfl⟩ : c = c' ∧ g = g' := by simpa using hu
  obtain ⟨rfl, hθ⟩ := ukey_spec hkey
  have hθ : (L.θs.lookup h).getD [] = θ := hθ
  have hm := Inox.Lowered.mem_of_lookup hl
  have hc := huk.2 _ hm
  obtain ⟨gg, hgg, hgc⟩ := uk_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r)
    huk.1 hm hc
  rw [hθ] at hgc
  obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, hg, -⟩ := ukCheck_spec hc
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = L.fn h := by simpa using List.find?_some hfd
  subst hff
  -- the type of the function at `θ`, which applications of its function values have
  have hlen : tps.length = θ.length ∧ L.xTy R h = some (plainTy (tyAt (tps.zip θ) T)) := by
    rcases hθs : L.θs.lookup h with _ | θ'
    · rw [hθs, Option.getD_none] at hθ
      subst hθ
      obtain ⟨rfl, hfn⟩ := htp0 hθs
      rw [hfn] at hfd
      exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
    · rw [hθs, Option.getD_some] at hθ
      subst hθ
      obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
      exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
  have hty : R.unintTy (L.fn h) = T := by simp [InputRead.unintTy, hfd]
  have htps : R.unintTparams (L.fn h) = tps := by simp [InputRead.unintTparams, hfd]
  obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  rw [hlen.2] at hxT
  have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := hgT.trans hxT.symm
  have hdT : erase (interpTy R (L.fn h) θ) = erase (L.dTy R g) := by
    rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
  have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn h) θ ≠ .Ok i) : L.θs.lookup h ≠ none := by
    intro hθs
    rw [hθs, Option.getD_none] at hθ
    subst hθ
    obtain ⟨rfl, -⟩ := htp0 hθs
    obtain ⟨ps0, b0, _, _, hmi0⟩ := hit.2.1 (L.fn h) _ hfm
    obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
    exact hw _ hl
  have hoff (hw : ∀ i, lookup_interpretation R.interps (L.fn h) θ ≠ .Ok i) (on : ByResults.on) :
      L.qfTy (erase (interpTy R (L.fn h) θ)) = false := by
    obtain ⟨θ', hθs⟩ := Option.ne_none_iff_exists'.mp (hne hw)
    rw [hθs, Option.getD_some] at hθ
    subst hθ
    exact PerLink.mono (O := O) (R := R) on _ _ hθs
  -- a refinement of the type holds of the values
  have href : ∀ xs y pred, (L.sig R).uref (L.fn h) θ = some (xs, y, pred) → ∀ fuel v,
      unintEvalAt noGraph O R.program fuel (L.fn h) θ [] = .Ok v →
      Inox.Lowered.RefHolds noGraph O R.program (.Env [] [.Binding y v]) pred := by
    intro xs y pred hr fuel v hv
    obtain ⟨n, hn, hfn, hθn⟩ := uref_ur hr
    rcases hur with hur | hur <;> rw [hur] at hn
    · cases hn
    obtain ⟨ps, B, hfd0, -, -, hbe⟩ := refsOf_spec hn
    have hfd1 : L.unintTyOf R h = some (.PiType ps (.RefinementType y B pred)) := by
      rw [← hfd0, Link.unintTyOf, Link.unintTyOf, hfn, hθn, show L.unintTargs h = θ from hθ]
    obtain ⟨tps', T', -, hfd2, -, hTy⟩ := unintTyOf_spec hfd1
    rw [hfd] at hfd2
    cases hfd2
    rw [show L.unintTargs h = θ from hθ] at hTy
    have hps : ps = [] := by
      obtain ⟨-, hk'⟩ := sig_apps_inv hk
      simp only [happ, ← hTy, plainTy, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, List.map_eq_nil_iff] at hk'
      have := hk'.1
      cases ps with
      | nil => rfl
      | cons p ps => cases p; simp [erase_params] at this
    subst hps
    obtain ⟨bs, hbs, ht⟩ := unint_typed hO hTW hit hfd1 (vs := []) .nil
      (.inr (hTW.params_up hO (by simp only [Oracle.rhsWith]))) (by rw [show L.unintTargs h = θ from hθ]; exact hv)
    simp only [param_ids, bind_all, Result.Ok.injEq] at hbs
    subst hbs
    exact ref_held hO hR hTW hbe ht
  refine ⟨_, hgc, ?_⟩
  have h0 : Has (L.sig R).kinds (CodeTy O R L) (.tuple []) (.TupleV []) := .tupleNil
  -- an interpretation that there isn't gets stuck, as its code does
  have hnone (hw : ∀ i, lookup_interpretation R.interps (L.fn h) θ ≠ .Ok i)
      (hw2 : interpAt R (L.fn h) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn h) θ))) :
      gg [.IntV (cd (interpTy R (L.fn h) θ) (interpAt R (L.fn h) θ))] = .Stuck := by
    obtain ⟨gg', hgg', hs⟩ := appGraph_stuckV (cd := cd) (C := codesT O R.program cd) (D := dataOf r) hO hTW
      hCC.1 hgT hdT (hoff hw) []
    rw [hgg] at hgg'
    cases hgg'
    rw [hw2]
    exact hs
  cases hl : lookup_interpretation R.interps (L.fn h) θ with
  | Ok i =>
    obtain ⟨hmi, ps, _, _, b, rfl⟩ := lookup_interpretation_mem hl
    have hw : interpAt R (L.fn h) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
      simp only [interpAt, hl, hty, htps]
    have hft := (hit.2.2 (L.fn h) tps T hfm θ ps _ _ b hmi hlen.1).1
    have hht := (hit.2.2 (L.fn h) tps T hfm θ ps _ _ b hmi hlen.1).2.1
    have hcd : CodeTy O R L g (interpAt R (L.fn h) θ) := by
      rw [hw]
      refine codeTy_of_typed happ (funTyped_plain hO hft) fun hlo E => ?_
      have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
        rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
      rw [erase_plainTy]
      exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
        ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
    obtain ⟨B, hj, hb⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn h) θ)
    -- the calls of the interpretation are the applications of its function value
    have hcall : ∀ fuel, unintEvalAt noGraph O R.program fuel (L.fn h) θ [] =
        fapply noGraph O R.program fuel (interpAt R (L.fn h) θ) [] := by
      intro fuel
      rw [hw]
      rw [unintEvalAt_unfolds]
      by_cases hpos : fuel ≤ 0
      · obtain ⟨p', hp'⟩ : ∃ p', interpClosure (tyAt (tps.zip θ) T) ps b = .ClosureV p' b (.Env [] []) :=
          ⟨_, rfl⟩
        rw [hp', fapplyA_closure]
        simp [hpos]
      simp only [hpos, ite_false, InputRead.program, hl]
      split
      · next bs hbs => exact (fapply_interp hpos hbs).symm
      · next hbs => exact (fapply_interp_stuck hpos hbs).symm
      · next hbs => cases ps <;> simp [bind_all] at hbs
    refine ⟨fun fuel v hv => ?_, fun fuel hst => ?_, fun v' hv' => ?_, href⟩
    · rw [hcall] at hv
      obtain ⟨hkr, v', hvk, gg', hgg', hv'⟩ := app_link hO hTW hCC rfl hdm hψ hψr hgt hwa hnq hK hDE
        g [] k hk _ hcd _ B hj hb [] [] h0 trivial fuel v hv
      rw [hgg] at hgg'
      cases hgg'
      exact ⟨hkr, v', hvk, hv'⟩
    · rw [hcall] at hst
      obtain ⟨gg', hgg', hs⟩ := app_link_stuck hO hTW hCC hψ hψr hgt hwa hnq hK
        g [] k hk _ hcd _ B hj hb [] [] h0 trivial fuel hst
      rw [hgg] at hgg'
      cases hgg'
      exact hs
    · obtain ⟨gg', hgg', -, hex, -⟩ := app_link_ex (xs' := []) hO hCC hTW hψ hψr hgt hwa hnq hK hk hcd hj hb h0
        trivial
      rw [hgg] at hgg'
      cases hgg'
      obtain ⟨n, v, hv⟩ := hex v' hv'
      exact ⟨n, by rw [hcall, fapply_of_apply hO hD hv]; simp⟩
  | Stuck =>
    have hs := hnone (by simp [hl]) (by simp only [interpAt, hl, interpTy])
    refine ⟨fun fuel v hv => ?_, fun _ _ => hs, fun v' hv' => (by rw [hs] at hv'; cases hv'), href⟩
    rw [unintEvalAt_unfolds] at hv
    split at hv
    · cases hv
    · simp [InputRead.program, hl] at hv
  | OutOfFuel =>
    have hs := hnone (by simp [hl]) (by simp only [interpAt, hl, interpTy])
    refine ⟨fun fuel v hv => ?_, fun _ _ => hs, fun v' hv' => (by rw [hs] at hv'; cases hv'), href⟩
    rw [unintEvalAt_unfolds] at hv
    split at hv
    · cases hv
    · simp [InputRead.program, hl] at hv

end Inox.Joined
