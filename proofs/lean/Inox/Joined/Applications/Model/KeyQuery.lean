/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Model.Context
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
variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

set_option linter.unusedVariables false

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the lowerings of the bodies of quantifiers in `hPlowT`. -/
theorem linkModel_keyE1 {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} {q'0 : Expr} {Nt0 : ℤ} {Np0 : ℤ} :
    let cd : Ty → Value → ℤ :=
      linkCd O R.program
    let AW0 : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs)) (Link.exs R)
    let AW : List (Semantics.Id × Value) :=
      Link.allWits O R L AW0
    let AWg : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs)) (Link.exs R)
    let WD : Semantics.Id → Option Bool :=
      truthVal O R r L (Env.Env [] bs)
    let gS : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop :=
      fun rfm =>
        ∀ (Γ : Semantics.Id → Option (Expr × LK)) (B : ℤ) (env env' : Env),
          env_types env = [] →
            EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env'
                (linkCT O cd R L) →
              RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    let ConsOk : List Expr → List Expr → Prop :=
      fun gs cs =>
        (∀ c ∈ cs.head?,
            ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e) ∧
          (∀ c ∈ cs.head?,
              ∃ fuel,
                ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) c =
                  Result.Ok true) ∧
            ∀ p ∈ gs ++ cs.tail,
              ∃ fuel,
                fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) p =
                  Result.Ok (Value.BoolV true)
    LinkModelCtx4 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk →
    ∀ (f0 : Int) (q q' : Expr), plowTo R r L q q' = true →
    ftruth noGraph O R.program f0 (Env.Env [] bs) q = .Ok true →
    LinkModelCtxPa O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk f0 q q' := by
  intro cd AW0 AW AWg WD gS g RfOk ConsOk hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hK.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1
  obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := hK.toLinkModelCtx3.toLinkModelCtxR
  obtain ⟨-, hq', hNt0, hNp0, hNt, hLS, hLow, hCS, hBxR, hbl, hFS, hX, hDS, hRfR, hIn, hInC, hLowC, hLowF, hLowQ, hLowW, hLowE, hWit, hWA⟩ := hK.toLinkModelCtx3
  obtain ⟨-, hAsm, hTV, hSWX, hTk, hOpX, hDecl, hNsQ, hFins, hHoldF, hTv, hFree, hTvOf, hCallLow, hHB, hGuard⟩ := id hK
  intro f0 q q' hplow hf0
  unfold plowTo plowR at hplow
  rw [← hLp0] at hplow
  obtain ⟨hshape, hlow⟩ := Bool.and_eq_true_iff.mp hplow
  have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
  -- the Boolean expressions are lowered soundly
  have hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) vars e e' k fuel v,
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
        (CodeTy O R L) B Γ (.Env [] vars) E' (linkCT O cd R L) →
      Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' k = true →
      feval noGraph O R.program fuel (.Env [] vars) e = .Ok v →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
    intro E' B Γ vars e e' k fuel v hEo hlc hev
    obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
      hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
      _ _ _ hEo rfl fuel (Int.self_le_toNat fuel) _ hev
    exact ⟨hh, v', rv, max fuel B', hm⟩
  have hLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) vars e e' fuel r', 0 ≤ fuel →
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
        (CodeTy O R L) B Γ (.Env [] vars) E' (linkCT O cd R L) →
      Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' .prim = true →
      ftruth noGraph O R.program fuel (.Env [] vars) e = .Ok r' →
      ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok (.BoolV r') := by
    intro E' B Γ vars e e' fuel r' _ hEo hlc he
    obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
    obtain ⟨hh, v', rv, B', hm⟩ := hVal E' B Γ vars e e' _ fuel v hEo hlc hev
    obtain rfl := vt_prim_bool hh hvt
    rw [Inox.Lowered.vk_primLike_eq rfl rv] at hm
    exact ⟨B', hm⟩
  -- a call whose arguments are under assumptions, lowered to their conditions and the call
  -- without them (`condsLow`)
  have hCondsLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) vars q q' fuel, 0 ≤ fuel →
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
        (CodeTy O R L) B Γ (.Env [] vars) E' (linkCT O cd R L) →
      condsLow (L.sig R) Γ q q' = true →
      ftruth noGraph O R.program fuel (.Env [] vars) q = .Ok true →
      ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' q' = .Ok (.BoolV true) := by
    intro E' B Γ vars q q' fuel h0 hEo hc hq
    unfold condsLow at hc
    split at hc
    · next gs =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hst, hcd⟩ := ftruthA_stripCall hq
      have hall : ∀ cs, (∀ c ∈ cs, feval_boolA (asmC noGraph O R.program) noGraph O R.program fuel
            (.Env [] vars) c = .Ok true) → ∀ gs, condsArgs (L.sig R) Γ q cs gs = true →
          ∀ g ∈ gs, ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m E' g = .Ok (.BoolV true) := by
        intro cs
        induction cs with
        | nil =>
          intro _ gs hg g hgm
          cases gs with
          | nil => simp [condsArgs] at hg
          | cons g0 gs0 =>
            cases gs0 with
            | nil =>
              obtain rfl := List.mem_singleton.mp hgm
              -- the call holds, so its assumption has the value `true`
              have hA : ftruth noGraph O R.program fuel (.Env [] vars)
                  (.PropAssume (stripCall q) (.BooleanLiteral true)) = .Ok true := by
                apply Inox.FMono.ftruth_of_bool
                rw [fevalA, (Inox.FMono.asmC_as_iff hO).2 ⟨_, hst⟩]
                dsimp only
                rw [fevalA]
              obtain ⟨B', hB'⟩ := hLow E' B Γ vars _ _ fuel true h0 hEo hg hA
              refine ⟨B', fun m hm => ?_⟩
              have h := hB' m hm
              rw [fevalA] at h
              split at h
              · next d hd =>
                split at h
                · next hdt => subst hdt; exact fevalA_of_boolA hd
                · cases h
              · cases h
              · cases h
            | cons => simp [condsArgs] at hg
        | cons c cs ih =>
          intro hcs gs hg g hgm
          cases gs with
          | nil => simp [condsArgs] at hg
          | cons g0 gs0 =>
            simp only [condsArgs, Bool.and_eq_true] at hg
            rcases List.mem_cons.mp hgm with rfl | hgm
            · exact hLow E' B Γ vars c g fuel true h0 hEo hg.1
                (Inox.FMono.ftruth_of_bool (fevalA_of_boolA (hcs c List.mem_cons_self)))
            · exact ih (fun c' h => hcs c' (List.mem_cons_of_mem _ h)) gs0 hg.2 g hgm
      obtain ⟨N, hN⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
        (dataOf r)) O (linkProgram R r L0) m E' e = .Ok (.BoolV true)) gs (hall _ hcd gs hc.2)
      exact ⟨N, fun m hm => by rw [fevalA]; exact feval_and_true (hN m hm)⟩
    · cases hc
  -- the bodies of quantifiers that are lowered as propositions
  have hQB : ∀ (ps' : List Param) (vs' : List Value) (bw : List Binding),
      bind_all (param_ids ps') vs' = .Ok bw → ∀ (B0 : Int) (Γ : Id → Option (Expr × LK)) env2 e2 b2
      (fuel2 : Int), env_types env2 = [] →
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ env2
        (.Env [] (append_env bw bs')) (linkCT O cd R L) →
      quantBody R r L (ps'.map pparam) Γ e2 b2 = true →
      ftruth noGraph O R.program fuel2 env2 e2 = .Ok true →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (.Env [] (append_env bw bs')) b2 = .Ok (.BoolV true) := by
    intro ps' vs' bw hbw B0 Γ env2 e2 b2 fuel2 hty hE2 hq2 hh2
    obtain ⟨tys2, vars2⟩ := env2
    obtain rfl : tys2 = [] := hty
    simp only [quantBody, Bool.and_eq_true, Bool.not_eq_true'] at hq2
    obtain ⟨⟨⟨hfr, hne⟩, hes⟩, hpl⟩ := hq2
    have hlB : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
        lookup_var (append_env bw bs') y = .Ok (g y) := by
      intro y hy
      rw [lookup_append_other hbw fun hm => ?_]
      · exact hl' y hy
      · obtain ⟨p, hp, rfl⟩ := mem_param_ids_pparam hm
        have := List.all_eq_true.mp hfr _ (List.mem_map_of_mem hp)
        simp only [freshP, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hy
        have := List.lookup_eq_none_iff.mp this.1.1.1.1.1 _ hq
        simp [hqe] at this
    have hh2 := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel2 0) e2 _).ok hh2
    obtain ⟨N, hN⟩ := (plow_sound (RelE := fun neg => RelO O R.program (kindTy R L)
        (relQ (L.qVal R) neg) (XRel O R L neg))
      (env' := .Env [] (append_env bw bs'))
      (X := letCtx (L.sig R) (dataOf r) (sigsR r)
        (ps'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      (Inv := fun c E => ∃ vs, E = .Env [] vs ∧
        (∃ B', EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B' c.Γ (.Env [] vs)
          (Env.Env [] (append_env bw bs')) (linkCT O cd R L)) ∧ DeclV O R.program c.Δ vs)
      (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD⟩ neg e e' k hk' v hv => by
        subst hE1
        cases neg <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk'
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
          refine fkR_relK hO hTW hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE2 hD h hv)
            (fun a v h hv => fkE_rel (env' := .Env [] (append_env bw bs')) hO hTW (PerLink.res (L := L))
              (fun y v hy hv => hCanX _ hlB y v (fnVarOk_freshP hfr hy) hv)
              (fun h hv => hSide.codeLeaf hO hTW (fun y hy => (hlB y hy).trans (hl' y hy).symm)
                (codeLeaf_freshP hfr h) hv)
              (hσX false _ (fun h => by cases h) hlB)
              (fun v hv hlc => by
                obtain ⟨h1, v', h2, B', h3⟩ := hVal _ _ _ _ _ _ _ _ _ hE2 hlc hv
                exact ⟨h1, v', h2, B', h3⟩) hE2 hD h hv) hk'.2 hv)
      (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ a a' ha hh => by
        subst hE1
        obtain ⟨B', hm⟩ := hLow _ _ _ _ a (lamSub L a') _ true (le_max_right _ _) hE2 ha hh
        exact ⟨max B' 1, fun m hm' => hσX false _ (fun h => by cases h) hlB _ _ _
          (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩)
      (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ a a' ha hh => by
        subst hE1
        obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
        obtain ⟨B', hm⟩ := hLow _ _ _ _ a (lamSub L a') _ true (le_max_right m 0) hE2 ha
          ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm)
        exact ⟨max B' 1, fun m hm' => hσX false _ (fun h => by cases h) hlB _ _ _
          (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩)
      (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
        simp only [Bool.and_eq_true] at hf
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
        exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
          (fkR_kind hf.2) (fun hk => extTo_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
      (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
        simp only [Bool.and_eq_true] at hf hf'
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
        exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
          (fkR_kind hf.2) (fkR_kind hf'.2) hc
          (fun hk => extIn_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
      (fun _ _ _ h => (relK_code_closure (relO_fn h rfl)).2)
      (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
      (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ a a' ha hh => by
        subst hE1
        obtain ⟨B', hm⟩ := hLow _ _ _ _ a (lamSub L a') _ false (le_max_right _ _) hE2 ha hh
        exact ⟨max B' 1, fun m hm' => nf_of_false (hσX false _ (fun h => by cases h) hlB _ _ _
          (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm')))⟩)
      hO
      (fun neg _ k a a' v v' A xs s' m hfk hv hs => by
        have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
        exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).mem
          _ _ _ _ _ _ _ hv hs)
      (fun neg _ k a a' A xs s' B ys t' m hfk h1 h2 => by
        have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
        exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).sub
          _ _ _ _ _ _ _ _ h1 h2)
      Inox.FLocal.asmC_local
      (fun _ h => by cases h)
      (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD⟩ hc hw => by
        subst hE1
        obtain ⟨h1, h2, h3⟩ := envOk_bind
          (fun e' k hl => hVal _ B1 c.Γ vs v e' k _ w hE2 hl hw) hE2 hD hc
        exact ⟨_, rfl, h2, h3⟩)
      (fun _ h => Inox.Bridge.boolTyE_iff.mp h) (fun _ h => h) 1000 _ _
      ⟨vars2, rfl, ⟨_, hE2⟩, declV_none⟩).1 e2 b2 hpl hh2
    exact ⟨N, fun m hm => (hN m hm).2 hne hes⟩
  -- the quantifiers whose bodies are
  have hQP : ∀ (f0 : Int) e e', quantP R r L e e' = true →
      ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
        .Ok true →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
    intro f0 e e' hq hh
    obtain ⟨ps', b', rfl, hsp⟩ := quantP_spec hq
    have hfa : ∀ f, ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (.Env [] bs') (.Forall ps' b') = .Ok true := by
      intro f
      have hqd := qdOf_wf hO (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs
      rcases hsp with ⟨hk, sk, hsl, ht⟩ | ⟨ps, b, ks, gs, b2, γ, rfl, hp, hD, hnd, rfl, hb⟩
      · rw [← hLp0] at ht
        apply forall_of_live hO (fun vs => hTW.wfc (wf_params_qd hO hqd ps' _ vs hk))
        intro ws hws hns
        obtain ⟨bw, hbw⟩ := bind_all_ok (pht_len hO hws)
        have hE' := envOk_shadow hEnv hbw
        have htps := tps_spec (nm := (L.sig R).instOf) hO hTQ bs' hws hbw
        obtain ⟨N, hN⟩ := true_sound hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge
          hBase hPS (L.sig_tyOk0 R hO) hTr hTI hUp (hQB ps' ws bw hbw 0)
          (fun y T h1 h2 => by simpa only [env_vars] using htps y T h1 h2) 1000 _ _ _ b' _ _
          hNsQ rfl hE' ht hh fun hs hpf => ⟨hsl hs, fun ⟨m, hm⟩ =>
            hns (hC.partialP hpf) ⟨bw, hbw⟩ ⟨m, by simpa only [finstanceA, hbw] using hm⟩⟩
        refine ⟨N, ?_⟩
        simp only [ftinstanceA, hbw]
        exact Inox.FMono.ftruth_of_bool (hN N (Int.le_refl _))
      · have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
        exact guardProp_sound hO hTW
          (guardUp_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
            (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
            (fun s Ts s' hm => hqd s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
          hEnv hD hnd hp
          (fun us us' bw bw' _ hbw' hE' fuel hh =>
            hQB ps' us' bw' hbw' 0 _ _ _ _ fuel rfl hE' hb hh) hh f
    refine ⟨0, fun f _ => ?_⟩
    simp only [fevalA, Inox.FMono.asmC_as_forall hO,
      (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).1 (hfa f)]
  -- the quantifiers that hold are lowered to their instances at the variables that witness them
  have hIQ : ∀ (f0 : Int) e e', instHeld R r L e e' = true →
      ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
        .Ok true →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := fun f0 e e' hq hh =>
    instHeld_sound hO hTW hCgW
      (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩)
      (hTk _ hEnv fun _ _ h => h) hEnv
      hInst
      (keysIn_link hwkN) hNsQ (fun Γ vars a a' f hf hE' => hLow _ 0 Γ vars a a' f true hf hE') hLS hq hh
  -- the negated quantifiers are lowered to expressions that don't hold
  exact ⟨hK, hplow, hf0, hshape, hlow, hf, hVal, hLow, hCondsLow, hQB, hQP, hIQ⟩

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the negated quantifiers in `hPlowT`. -/
theorem linkModel_keyE2 {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} {q'0 : Expr} {Nt0 : ℤ} {Np0 : ℤ} {f0 : ℤ} {q : Expr} {q' : Expr} :
    let cd : Ty → Value → ℤ :=
      linkCd O R.program
    let AW0 : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs)) (Link.exs R)
    let AW : List (Semantics.Id × Value) :=
      Link.allWits O R L AW0
    let AWg : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs)) (Link.exs R)
    let WD : Semantics.Id → Option Bool :=
      truthVal O R r L (Env.Env [] bs)
    let gS : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop :=
      fun rfm =>
        ∀ (Γ : Semantics.Id → Option (Expr × LK)) (B : ℤ) (env env' : Env),
          env_types env = [] →
            EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env'
                (linkCT O cd R L) →
              RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    let ConsOk : List Expr → List Expr → Prop :=
      fun gs cs =>
        (∀ c ∈ cs.head?,
            ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e) ∧
          (∀ c ∈ cs.head?,
              ∃ fuel,
                ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) c =
                  Result.Ok true) ∧
            ∀ p ∈ gs ++ cs.tail,
              ∃ fuel,
                fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) p =
                  Result.Ok (Value.BoolV true)
    LinkModelCtxPa O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk f0 q q' →
    LinkModelCtxP1 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk f0 q q' (fun bsX =>   ∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),     lookup_var bsX y = Result.Ok (g y)) := by
  intro cd AW0 AW AWg WD gS g RfOk ConsOk hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hK.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1
  obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := hK.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR
  obtain ⟨-, hq', hNt0, hNp0, hNt, hLS, hLow, hCS, hBxR, hbl, hFS, hX, hDS, hRfR, hIn, hInC, hLowC, hLowF, hLowQ, hLowW, hLowE, hWit, hWA⟩ := hK.toLinkModelCtx4.toLinkModelCtx3
  obtain ⟨-, hAsm, hTV, hSWX, hTk, hOpX, hDecl, hNsQ, hFins, hHoldF, hTv, hFree, hTvOf, hCallLow, hHB, hGuard⟩ := hK.toLinkModelCtx4
  obtain ⟨-, hplow, hf0, hshape, hlow, hf, hVal, hLow, hCondsLow, hQB, hQP, hIQ⟩ := id hK
  have hHF : ∀ e e', (((Link.exs R).any (Inox.Lowered.exprEq 1000 e) || noWits e) &&
        falseQ (L.sig R) R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (typGuards R r L) (L.wits R) (L.ω ++ L.ωg) 1000 (L.ctx R) R.declTys e e' &&
        (L.gkeys R).all fun (y, _) => !occurs_free y e') = true →
      ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
        .Ok false →
      ∃ N, ∀ m, N ≤ m → NF O (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (dataOf r)
        (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m e' := by
    intro e e' hq hh
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hq
    obtain ⟨⟨hex, hq⟩, hfr⟩ := hq
    -- the witnesses that the query leaves out, bound after the variables of the query, which
    -- the expressions of the query don't read
    obtain ⟨gb, hgb, hlg⟩ := bind_map (awVal cd R L (AW ++ AWg)) ((L.gkeys R).map Prod.fst)
    have hgkΓ : ∀ y ∈ (L.gkeys R).map Prod.fst, y ∉ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst := by
      intro y hy hyq
      obtain ⟨⟨y', T⟩, hyT, rfl⟩ := List.mem_map.mp hy
      have h1 := hgk _ hyT
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
      obtain ⟨⟨y'', T'⟩, hm, he⟩ := List.mem_map.mp hyq
      exact h1.2 _ hm he
    have hlgo : ∀ y ∈ (L.gkeys R).map Prod.fst,
        lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := by
      intro y hy
      rw [lookup_app_stuck (lookup_stuck_of_bind hbs' (hgkΓ y hy))]
      exact hlg y hy
    have hag : ∀ e, (∀ z, occurs_free z e = true → z ∉ (L.gkeys R).map Prod.fst) →
        Inox.Local.Agree e (bs' ++ gb) bs' := by
      intro e he z hz
      cases h : lookup_var bs' z with
      | Ok v => exact lookup_app_ok h
      | Stuck => rw [lookup_app_stuck h, lookup_stuck_of_bind hgb (he z hz)]
      | OutOfFuel => exact absurd h (Inox.Equivalent.lookup_not_oof _ _)
    have hagB : ∀ e, (∀ z, occurs_free z e = true → ∃ w, lookup_var bs' z = .Ok w) →
        Inox.Local.Agree e bs' (bs' ++ gb) := by
      intro e he z hz
      obtain ⟨w, hw⟩ := he z hz
      rw [hw, lookup_app_ok hw]
    have hEnvG : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
        (Env.Env [] (bs' ++ gb)) (linkCT O cd R L) := by
      intro x y k hx
      obtain ⟨v, h1, h2, v', h3, h4⟩ := hEnv x y k hx
      obtain ⟨z, hz⟩ := ctx_target hx
      refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
      rw [← Inox.FLocal.feval_local (hagB y fun z' hz' => ?_)]
      · exact h4 f hf
      · rw [ctxVar_free hz hz']
        exact ctxVar_bound hz (h4 f hf)
    have hlG : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
        lookup_var (bs' ++ gb) y = .Ok (g y) := fun y hy => lookup_app_ok (hl' y hy)
    have hWG : ∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) (L.ω ++ L.ωg) (Env.Env [] bs) e,
        WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] (bs' ++ gb)) p (L.wits R) (L.ω ++ L.ωg)
          (linkCT O cd R L) (witInst (L.sig R) (exDK (L.wits R).dk e)) := by
      intro e he p hp
      rcases witsC_app O R.program (L.wits R) L.ω L.ωg _ e p hp with hp | hp
      · obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
        exact ⟨v', lookup_app_ok h1, h2, h3⟩
      · have hpA : p ∈ AWg := List.mem_flatMap.mpr ⟨e, he, hp⟩
        obtain ⟨T, hT, hwv⟩ := hAWgty p hpA
        have hTI := hgk _ hT
        have hTI' : T = .IntegerType := by
          have := hTI.1; revert this; cases T <;> simp
        subst hTI'
        have hk : p.1 ∈ (L.gkeys R).map Prod.fst := List.mem_map.mpr ⟨_, hT, rfl⟩
        have hgn : (L.gkeys R).lookup p.1 ≠ none := by
          obtain ⟨b, hb, -⟩ := lookup_of_mem hT
          simp [hb]
        have hwn : (L.wkeys R).lookup p.1 = none := by
          cases hw : (L.wkeys R).lookup p.1 with
          | none => rfl
          | some U => exact absurd (hwg _ _ hw) hgn
        have hv : awVal cd R L (AW ++ AWg) p.1 = p.2 := by
          rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv | ⟨_, hcv⟩ | ⟨h, -⟩
          · obtain ⟨y, w⟩ := p
            cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
            simp only [awVal, List.lookup_append, hAWnone _ hwn, Option.none_or,
              lookup_nodup hAWgnd hpA, Link.witCodeTy, hwn, Option.getD_none, witLow_unit]
          · cases hs
          · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
          · revert hcv; cases p.2 <;> simp [CollV]
          · rw [((L.wits R).ek_wit _ rfl (by simp)).1] at h; cases h
        refine witL_of_eq ?_ ?_ fun T hT => ?_
        · simp only [env_vars]; rw [hlgo _ hk, hv]
        · rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv | ⟨_, hcv⟩ | ⟨h, -⟩
          · obtain ⟨y, w⟩ := p
            cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
            rfl
          · cases hs
          · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
          · revert hcv; cases p.2 <;> simp [CollV]
          · rw [((L.wits R).ek_wit _ rfl (by simp)).1] at h; cases h
        · have hT' : (L.wkeys R).lookup p.1 = some T := hT
          rw [hwn] at hT'; cases hT'
    have hga : true = true → ∀ y T, (L.gkeys R).lookup y = some T →
        lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := fun _ y T hT =>
      hlgo y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hT, rfl⟩)
    have hex : e ∈ Link.exs R ∨ noWits e = true := hex.imp_left fun ⟨e0, he0, hee⟩ =>
      Inox.Lowered.exprEq_eq _ _ _ hee ▸ he0
    obtain ⟨N, hN⟩ := falseQ_sound hO hEC hTW (fun on => (PerLink.res (L := L) on).told)
      (fun h => by simp [IsExt, InputRead.program, h]) hCgW
      (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩)
      (hTk _ hEnvG fun _ _ h => lookup_app_ok h) (hLow _) (hVal _) (hσX true (bs' ++ gb) hga hlG) (fun neg B Γ Δ vars a a' k f v h0 hE hΔ h hv =>
        hOpX true (bs' ++ gb) hga hlG neg B Γ Δ vars a a' k f v h0 hE hΔ h hv)
      (fun B Γ Δ vars a U f v hE hΔ h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE hΔ h hv)
      (fun h _ => extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, h]) hC hKp)
      (fun h _ => extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, h]) hC hKp) rfl hInl (fun _ _ _ _ => rfl) hGFs.2.2.1
      1000 _ _ bs _ e' (max f0 0)
      (le_max_right _ _) hEnvG hDecl hq hh (fun p hp => by
        rcases hex with he0 | hnw
        swap
        · rw [wits_noWits hnw] at hp; cases hp
        cases e <;> first | exact hWG _ he0 p (by simpa [witsC] using hp) | simp [wits] at hp) (by
        rcases hex with he0 | hnw
        swap
        · rw [witKeys_noWits hnw]; exact fun k hk => by cases hk
        have := keysIn_linkG (O := O) (cd := cd) hwkN hgkF hgwN _ he0
        cases e <;> first
          | simpa [witKeysP, InputRead.program, witKeysC] using this
          | exact fun k hk => by simp [witKeys] at hk)
    refine ⟨N, fun m hm => nf_local (hN m hm) (hag e' fun z hz hzg => ?_)⟩
    obtain ⟨⟨y, T⟩, hyT, rfl⟩ := List.mem_map.mp hzg
    have := List.all_eq_true.mp hfr _ hyT
    simp [hz] at this
  -- the quantifiers whose bodies are propositions
  let Good : List Binding → Prop := fun bsX => ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
    lookup_var bsX y = .Ok (g y)
  exact ⟨hK, hHF⟩

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the quantifiers whose bodies are propositions, and the conclusion of `hPlowT`. -/
theorem linkModel_keyF {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} {q'0 : Expr} {Nt0 : ℤ} {Np0 : ℤ} {f0 : ℤ} {q : Expr} {q' : Expr} :
    let cd : Ty → Value → ℤ :=
      linkCd O R.program
    let AW0 : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs)) (Link.exs R)
    let AW : List (Semantics.Id × Value) :=
      Link.allWits O R L AW0
    let AWg : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs)) (Link.exs R)
    let WD : Semantics.Id → Option Bool :=
      truthVal O R r L (Env.Env [] bs)
    let gS : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop :=
      fun rfm =>
        ∀ (Γ : Semantics.Id → Option (Expr × LK)) (B : ℤ) (env env' : Env),
          env_types env = [] →
            EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env'
                (linkCT O cd R L) →
              RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    let ConsOk : List Expr → List Expr → Prop :=
      fun gs cs =>
        (∀ c ∈ cs.head?,
            ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e) ∧
          (∀ c ∈ cs.head?,
              ∃ fuel,
                ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) c =
                  Result.Ok true) ∧
            ∀ p ∈ gs ++ cs.tail,
              ∃ fuel,
                fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) p =
                  Result.Ok (Value.BoolV true)
    let Good : List Binding → Prop :=
      fun bsX =>
        ∀ y ∈ List.map Prod.fst (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query),
          lookup_var bsX y = Result.Ok (g y)
    LinkModelCtxP1 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q'0 Nt0 Np0 RfOk ConsOk f0 q q' Good →
    ∃ N : Int, ∀ m, N ≤ m →
      PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
  intro cd AW0 AW AWg WD gS g RfOk ConsOk Good hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtxPa.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hK.toLinkModelCtxPa.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1
  obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := hK.toLinkModelCtxPa.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR
  obtain ⟨-, hq', hNt0, hNp0, hNt, hLS, hLow, hCS, hBxR, hbl, hFS, hX, hDS, hRfR, hIn, hInC, hLowC, hLowF, hLowQ, hLowW, hLowE, hWit, hWA⟩ := hK.toLinkModelCtxPa.toLinkModelCtx4.toLinkModelCtx3
  obtain ⟨-, hAsm, hTV, hSWX, hTk, hOpX, hDecl, hNsQ, hFins, hHoldF, hTv, hFree, hTvOf, hCallLow, hHB, hGuard⟩ := hK.toLinkModelCtxPa.toLinkModelCtx4
  obtain ⟨-, hplow, hf0, hshape, hlow, hf, hVal, hLow, hCondsLow, hQB, hQP, hIQ⟩ := hK.toLinkModelCtxPa
  obtain ⟨-, hHF⟩ := id hK
  have hQPr : QuantsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
      (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) Good (· = bs) (quantProp R r L) := by
    have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
    -- the parameters of the quantifiers of the query extend its environments
    have hGoodX : ∀ bsX xs ws b2, Good bsX → bind_all xs ws = .Ok b2 →
        (∀ x ∈ xs, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = none) →
        Good (append_env b2 bsX) := by
      intro bsX xs ws b2 hgX hb hxs y hy
      rw [Inox.TypedTerms.lookup_append_env_none hb fun hm => ?_]
      · exact hgX y hy
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        simpa using List.lookup_eq_none_iff.mp (hxs _ hm) p hp
    refine lowerForallP_sound hO hTW
      (by simp [linkProgram, programWithR, partialFns])
      (fun _ => guardUp_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
        (upOk_sub hUp (M' := lowM R r L) fun m hm => by
          unfold lowM at hm
          rw [← hLp0] at hm
          exact (List.mem_filter.mp hm).1)
        (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
          (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
        (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
      (fun bad γ => guardUpD_link (γ := γ) hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
        (upOk_sub hUp (M' := lowM R r L) fun m hm => by
          unfold lowM at hm
          rw [← hLp0] at hm
          exact (List.mem_filter.mp hm).1)
        (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
          (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
        (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl
        (E0 := bs) (W := L.witBs O R bs)
        (fun g g0 k T δ h0 hf => by rw [← hinBs]; exact typingD_graph htysA h0 hf)
        (fun z hz => by
          obtain ⟨⟨z', T0⟩, hm, rfl⟩ := List.mem_map.mp hz
          obtain ⟨T1, hT1, -⟩ := lookup_of_mem hm
          obtain ⟨v, hv, -⟩ := hVO _ _ hT1
          rw [lookup_app_ok hv, hv]) bad)
      hGoodX
      (fun ns qs' ts' σ bsX bsQ vs' ws m hgX hwpf hqw hnd _ hbsQ hvst hwto hws penv' => ?hWit)
      ?_ ?hPlowQ ?hPlowS (fun _ => rfl) 5
    case hPlowS =>
      -- the Boolean bodies get stuck in the query where they do in the input
      rintro c vars bsX hgX ⟨⟨B1, hE⟩, -⟩ - q q' hl hpI m hs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
      obtain ⟨⟨hSP, hSL⟩, hl⟩ := hl
      obtain ⟨m', hm'⟩ := Inox.Lowered.lowers_stuck0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS hpI hSP hSL (L.sig_tyOk0 R hO) ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl)
        hE rfl hs
      refine ⟨max m' 1, ?_⟩
      have hm1 := (Inox.FMono.feval_mono_all hO (le_max_left m' 1) _ _).stuck hm'
      unfold lamSub lamSubW at hm1
      split at hm1
      · next hsc =>
        exact (Inox.Subst.feval_substC_eq hO (by omega) hsc
          (hCs false bsX (fun h => by cases h) hgX)).trans hm1
      · exact hm1
    case hPlowQ =>
      -- the bodies that the query states as propositions, lowered at their truth
      intro A hA c vars bsX hgX hcx htf q q' hpl ⟨f0, hf0⟩
      have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
      -- the Boolean expressions that hold or fail, in any environment of `Good`
      have hLY : ∀ (bsY : List Binding), Good bsY → ∀ (B : Int) (Γ : Id → Option (Expr × LK)) (vs : List Binding),
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vs) (Env.Env [] bsY)
            (linkCT O cd R L) → ∀ e e' f r',
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e (lamSub L e') .prim = true →
          ftruth noGraph O R.program f (.Env [] vs) e = .Ok r' → ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsY) e' =
              .Ok (.BoolV r') := by
        intro bsY hgY B Γ vs hE e e' f r' hl hh
        have hh' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f 0) e _).ok hh
        obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ r' (le_max_right _ _) hE hl hh'
        exact ⟨max B' 1, fun m hm' => hσX false bsY (fun h => by cases h) hgY _ _ _
          (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩
      -- the quantifiers whose bodies are lowered as the other expressions
      have hLP : ∀ (bsY : List Binding), Good bsY → ∀ (B : Int) (Γ : Id → Option (Expr × LK)) (vs : List Binding),
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vs) (Env.Env [] bsY)
            (linkCT O cd R L) → ∀ e e' f r',
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e (lamSubP L e') (Inox.Lowered.propK e) = true →
          ftruth noGraph O R.program f (.Env [] vs) e = .Ok r' →
            EvAt (fun m => ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
              (linkProgram R r L0) m (Env.Env [] bsY) e') r' := by
        intro bsY hgY B Γ vs hE e e' f r' hl hh
        have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
        obtain ⟨N, hN⟩ := Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS (Θ := (L.sig R).tenv) hLw hE (L.sig_tyOk0 R hO _ rfl) hh
        refine ⟨N, fun m hm => ?_⟩
        have h1 := hN m hm
        unfold lamSubP at h1
        split at h1
        · next hsc =>
          exact ((Inox.Subst.feval_substC_s hO _ e' (Nat.lt_succ_self _)).2 hsc m _ _
            (hCs false bsY (fun h => by cases h) hgY)).trans h1
        · exact h1
      -- the leaves, at any depth of quantifiers that fail
      have hLeaf : ∀ (n : Nat) (c : LetCtx) (vars bsX : List Binding), Good bsX →
          LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
            (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vars bsX → c.top = false →
          ∀ f pos e e', qLeaf R r L A n c pos e e' = true →
            ftruth noGraph O R.program f (.Env [] vars) e = .Ok pos →
            EvAt (fun m => ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
              (linkProgram R r L0) m (Env.Env [] bsX) e') pos := by
        intro n
        induction n with
        | zero =>
          intro c vars bsX hgX hcx htf f pos e e' hq he
          unfold qLeaf at hq
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
            obtain ⟨N, hN⟩ := hLY bsX hgX B1 c.Γ vars hE e e' _ pos hq he
            exact ⟨N, fun m hm => Inox.FMono.ftruth_of_bool (hN m hm)⟩
          · split at hq
            · rcases Bool.or_eq_true_iff.mp hq with hq | hq
              · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
                exact hLP bsX hgX B1 c.Γ vars hE e _ _ pos hq he
              cases pos
              · simp at hq
              · simp only [ite_true] at hq
                obtain ⟨N, hN⟩ := hA c vars bsX hgX hcx (fun h => by rw [htf] at h; cases h) e _ hq ⟨_, he⟩
                exact passume_truth hO hN
            · cases hq
        | succ n ihn =>
          intro c vars bsX hgX hcx htf f pos e e' hq he
          unfold qLeaf at hq
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
            obtain ⟨N, hN⟩ := hLY bsX hgX B1 c.Γ vars hE e e' _ pos hq he
            exact ⟨N, fun m hm => Inox.FMono.ftruth_of_bool (hN m hm)⟩
          · split at hq
            · rcases Bool.or_eq_true_iff.mp hq with hq | hq
              · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
                exact hLP bsX hgX B1 c.Γ vars hE e _ _ pos hq he
              cases pos
              · -- a quantifier that fails
                simp only [Bool.false_eq_true, ite_false] at hq
                rw [← hLp0] at hq
                exact lowerForallN_sound hO hTW (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) hQty hGoodX
                  (fun Γ vs bsY B hgY hEY e e' hl ⟨f1, hh⟩ => hLY bsY hgY B Γ vs hEY e e' f1 false hl hh)
                  (fun c vs bsY hgY hcY hcf e e' hl ⟨f1, hh⟩ =>
                    plowT_sound hO Inox.FLocal.asmC_local (L := qLeaf R r L A n) (γ := c) (ihn c vs bsY hgY hcY hcf f1)
                      1000 false e e' hl hh)
                  hgX hcx hq ⟨_, he⟩
              · -- a quantifier that holds
                simp only [ite_true] at hq
                obtain ⟨N, hN⟩ := hA c vars bsX hgX hcx (fun h => by rw [htf] at h; cases h) e _ hq ⟨_, he⟩
                exact passume_truth hO hN
            · cases hq
      exact plowT_sound hO Inox.FLocal.asmC_local (L := qLeaf R r L A 5) (γ := c) (hLeaf 5 c vars bsX hgX hcx htf _) 1000 true q q' hpl hf
    case hWit =>
      -- Witness parameters evaluate to well-typed values under `witPlainFields`
      have href0 : L.refinements R = L0.refinements R := by rcases hLL with rfl | rfl <;> rfl
      rw [href0] at hwpf
      have hsrc0 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc0
      have hD0 := dataOk_of_check hsrc0.1.1.1.1
      have hF0 := foData_of_check hsrc0.1.1.1.1
      have hS0 := sigOk_of_check hD0 hF0 hsrc0.1.1.1.2
      have hFreeOk : FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) :=
        freeOk_of_bodiesApp _ hD0 hF0 hsrc0.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.2.1) hSafe
      have hProgTy0 := progTy_of_checkR (O := O) (L0.refinements R) hD0 hF0 hsrc0.1.1.1.2
        hsrc0.1.1.2 (fun e he => .inl (hGe e he)) hFreeOk (freeSigs_prop r)
      have hPD0 : ProgData (dataOf r) (linkProgram R r L0) :=
        progData_programWithR _ _ _ _ _
      have hqsV : List.Forall₂ (HasV (dataOf r)) vs' ((qs'.map pparam).map Prod.snd) :=
        (params_witPlain_iff hO hPD0 hTQ hwpf hqw).mpr hvst
      have hEnvQ : Inox.Bridge.EnvTy (dataOf r)
          (qs'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          (.Env [] (append_env bsQ bsX)) := by
        intro x T hx w hw
        simp only [env_vars] at hw
        rw [List.lookup_append] at hx
        cases hxq : (qs'.map pparam).lookup x with
        | some Tq =>
          rw [hxq] at hx; cases hx
          have hmem : ∀ (qs0 : List Param) (vs0 : List Value),
              (param_ids qs0).Nodup →
              List.Forall₂ (fun x0 w0 => lookup_var (append_env bsQ bsX) x0 = .Ok w0) (param_ids qs0) vs0 →
              List.Forall₂ (HasV (dataOf r)) vs0 ((qs0.map pparam).map Prod.snd) →
              (qs0.map pparam).lookup x = some T →
              ∃ u, lookup_var (append_env bsQ bsX) x = .Ok u ∧ HasV (dataOf r) u T := by
            intro qs0
            induction qs0 with
            | nil => intro _ _ _ _ h; cases h
            | cons q0 qs0' ih =>
              intro vs0 hnd0 hl0 hv0 hlk0
              cases q0 with
              | Param y0 U0 =>
                simp only [param_ids] at hnd0 hl0
                cases vs0 with
                | nil => cases hl0
                | cons v0 vs0' =>
                  simp only [List.map_cons, List.nodup_cons, List.forall₂_cons, pparam] at hnd0 hl0 hv0 hlk0
                  rw [List.lookup_cons] at hlk0
                  by_cases hxy : x = y0
                  · subst hxy
                    simp only [beq_self_eq_true] at hlk0; cases hlk0
                    exact ⟨v0, hl0.1, hv0.1⟩
                  · simp only [beq_false_of_ne hxy] at hlk0
                    exact ih vs0' hnd0.2 hl0.2 hv0.2 hlk0
          obtain ⟨u, hu, huV⟩ := hmem qs' vs' hnd
            (lookup_bind_all bsX hnd hbsQ) hqsV hxq
          have := Result.Ok.inj (hw.symm.trans hu)
          subst this; exact huV
        | none =>
          rw [hxq] at hx
          have hxn : x ∉ param_ids qs' := fun hm => by
            have hmem_p : ∀ qs0 : List Param, x ∈ param_ids qs0 → ∃ U0, Param.Param x U0 ∈ qs0 := by
              intro qs0
              induction qs0 with
              | nil => intro h; cases h
              | cons q0 qs0' ih =>
                cases q0 with
                | Param y0 U0 =>
                  simp only [param_ids, List.mem_cons]
                  rintro (rfl | h)
                  · exact ⟨U0, Or.inl rfl⟩
                  · obtain ⟨U1, hU1⟩ := ih h; exact ⟨U1, Or.inr hU1⟩
            obtain ⟨U0, hq0⟩ := hmem_p qs' hm
            have : (qs'.map pparam).lookup x ≠ none :=
              lookup_ne_none_of_mem (List.mem_map.mpr ⟨.Param x U0, hq0, rfl⟩)
            exact this hxq
          rw [Inox.TypedTerms.lookup_append_env_none hbsQ hxn] at hw
          have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
            List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
          have hg_ok := hgX x hxm
          have := Result.Ok.inj (hw.symm.trans hg_ok)
          subst this
          obtain ⟨u, hu, huV⟩ := Inox.Bridge.bind_lookup
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) _ bs' hbs' hvs' x T hx
          have := Result.Ok.inj (hu.symm.trans (hl' x hxm))
          subst this; exact huV
      have hct0 : Inox.Bridge.CallTy (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) (dataOf r) (sigsR r) m :=
        Inox.Bridge.call_ty hO hty hS0 hProgTy0 m.toNat m rfl
      have hws_ok : ∀ (ts0 : List Param) (σ0 : List (Id × Expr)) (ws0 : List Value),
          witParamTyOk (dataOf r) (sigsR r) ns
            (qs'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ts0 σ0 = true →
          List.Forall₂ (fun p w => feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) m (.Env [] (append_env bsQ bsX)) p.2 = .Ok w) σ0 ws0 →
          (ts0.map pparam).all (fun p => witPlainB (dataOf r) ns p.2) = true ∧
          List.Forall₂ (HasV (dataOf r)) ws0 ((ts0.map pparam).map Prod.snd) := by
        intro ts0
        induction ts0 with
        | nil =>
          intro σ0 ws0 hw0 hws0
          cases σ0 with
          | nil => cases hws0; exact ⟨rfl, .nil⟩
          | cons => simp [witParamTyOk] at hw0
        | cons t0 ts0' ih =>
          intro σ0 ws0 hw0 hws0
          cases σ0 with
          | nil => simp [witParamTyOk] at hw0
          | cons p0 σ0' =>
            cases t0 with
            | Param x0 T0 =>
              cases ws0 with
              | nil => cases hws0
              | cons w0 ws0' =>
                simp only [witParamTyOk, Bool.and_eq_true, beq_iff_eq] at hw0
                cases hws0 with
                | cons he0 hws0' =>
                  cases hi : Inox.Bridge.infer (dataOf r) (sigsR r)
                      (qs'.map pparam ++ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p0.2 with
                  | none => simp [hi] at hw0
                  | some k0 =>
                    simp only [hi] at hw0
                    have hty0 := Inox.Bridge.infer_sound hD0 hF0 (sigsR r) _ _ k0 hi
                    rw [Inox.Lowered.tyEq_eq 1000 _ _ hw0.1.2] at hty0
                    have hw0V := (Inox.Bridge.ev hO hty hS0 hPD0 hct0 hty0 _ _ hEnvQ he0).1
                    obtain ⟨hp', hv'⟩ := ih σ0' ws0' hw0.2 hws0'
                    exact ⟨by simp [pparam, hw0.1.1.2, hp'], .cons hw0V hv'⟩
      obtain ⟨htsp, hwsV⟩ := hws_ok ts' σ ws hwto hws
      exact ⟨hTQ.wfc (pht_witPlain_wf hPD0 hwpf ws ts' penv' htsp),
        (params_witPlain_iff hO hPD0 hTQ hwpf htsp).mp hwsV⟩
    intro A hA c vars bsX hgX hcx htf q q' hpl ⟨f0, hf0⟩
    have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
    have hLX : ∀ (B : Int) (c : LetCtx) (vs : List Binding), EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B c.Γ (.Env [] vs) (Env.Env [] bsX)
        (linkCT O cd R L) → ∀ e e' f r', 0 ≤ f →
        Inox.Lowered.lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim = true →
        ftruth noGraph O R.program f (.Env [] vs) e = .Ok r' → ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok (.BoolV r') := by
      intro B c vs hE e e' f r' h0 hl hh
      obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ r' h0 hE hl hh
      exact ⟨max B' 1, fun m hm' => hσX false bsX (fun h => by cases h) hgX _ _ _
        (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩
    have hBX : ∀ (c : LetCtx) E, (∃ vs, E = .Env [] vs ∧ LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vs bsX ∧
          c.top = false) →
        ∀ f0 : Int, ∀ e e', (Inox.Lowered.lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || A c e e') = true →
        ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX) e' =
          .Ok (.BoolV true) := by
      rintro c _ ⟨vs, rfl, hcx, hct⟩ f0 e e' hq hh
      rcases Bool.or_eq_true_iff.mp hq with hq | hq
      · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
        exact hLX B1 c vs hE e e' _ true (le_max_right _ _) hq hh
      · exact hA c vs bsX hgX hcx (fun h => by rw [hct] at h; cases h) e e' hq ⟨_, hh⟩
    exact (plow_sound (RelE := fun neg => RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg))
      (X := letCtx (L.sig R) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      (Inv := fun c E => ∃ vs, E = .Env [] vs ∧ LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vs bsX ∧ c.top = false)
      (fun c E ⟨vs, hE1, ⟨⟨B1, hE2⟩, hD⟩, _⟩ neg e e' k hk' v hv => by
        subst hE1
        cases neg <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk'
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
          exact fkR_relK hO hTW hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE2 hD h hv)
            (fun a v h hv => hOpX false bsX (fun h => by cases h) hgX _ B1 c.Γ c.Δ
            vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
      (fun c E hI => hBX c E hI f0)
      (fun c E hI a a' ha hh => by
        obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
        exact hBX c E hI m a a' ha
          ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
      (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
        simp only [Bool.and_eq_true] at hf
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
        exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
          (fkR_kind hf.2) (fun hk => extTo_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
      (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
        simp only [Bool.and_eq_true] at hf hf'
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
        exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
          (fkR_kind hf.2) (fkR_kind hf'.2) hc
          (fun hk => extIn_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
      (fun _ _ _ h => (relK_code_closure (relO_fn h rfl)).2)
      (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
      (fun c E ⟨vs, hE1, ⟨⟨B1, hE2⟩, _⟩, _⟩ e e' hq hh => by
        subst hE1
        obtain ⟨N, hm⟩ := hLX B1 c vs hE2 e e' _ false (le_max_right _ _) hq hh
        exact ⟨N, fun m hm' => nf_of_false (hm m hm')⟩)
      hO
      (fun neg _ k a a' v v' A xs s' m hfk hv hs => by
        have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
        exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).mem _ _ _ _ _ _ _ hv hs)
      (fun neg _ k a a' A xs s' B ys t' m hfk h1 h2 => by
        have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
        exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).sub _ _ _ _ _ _ _ _ h1 h2)
      Inox.FLocal.asmC_local (fun _ h => by cases h)
      (fun c E x v c' w ⟨vs, hE1, ⟨⟨B1, hE2⟩, hD⟩, _⟩ hc hw => by
        subst hE1
        obtain ⟨h1, h2, h3⟩ := envOk_bind
          (fun e' k hl => hVal _ B1 c.Γ vs v e' k _ w hE2 hl hw) hE2 hD hc
        exact ⟨_, rfl, ⟨h2, h3⟩, h1⟩)
      (fun _ h => Inox.Bridge.boolTyE_iff.mp h) (fun _ h => h) 1000 _ _ ⟨vars, rfl, hcx, htf⟩).1 q q' hpl hf
  -- a context and its environment, outside bindings those of the input
  let Inv : LetCtx → Env → Prop := fun c E => ∃ vs, E = .Env [] vs ∧
    (∃ B', EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
      (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B' c.Γ (.Env [] vs) (Env.Env [] bs') (linkCT O cd R L)) ∧
    DeclV O R.program c.Δ vs ∧ (c.top = true → vs = bs)
  have hBI' : ∀ c E, Inv c E → ∀ f0 : Int, ∀ e e',
      ((trueLit e' || if c.top = true then
        holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
          (keptPairs R L (linkProgram R r L0) L.sortPairs)
          (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') ||
            lowerQuant R r L (lowM R r L) e e' || truthVarOf R r L e e' || quantP R r L e e' || quantProp R r L c e e' ||
            instHeld R r L e e' ||
            (match e with
              | .PropNot e0 => (R.failsOf e0).any fun p =>
                holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
                  (keptPairs R L (linkProgram R r L0) L.sortPairs)
                  (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 p (lamSub L e')
              | _ => false)
        else lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || quantProp R r L c e e') ||
        callLow R r L c.Γ true e e' || condsLow (L.sig R) c.Γ e e') = true →
      ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
      ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
          .Ok (.BoolV true) := by
    rintro c _ ⟨vs, rfl, ⟨B1, hE1⟩, hΔ, ht⟩ f0 e e' hq hh
    rcases Bool.or_eq_true_iff.mp hq with hq | hq
    swap
    · -- the conditions of the assumptions of the arguments of a call, hoisted
      exact hCondsLow _ B1 c.Γ _ e e' _ (le_max_right _ _) hE1 hq hh
    rcases Bool.or_eq_true_iff.mp hq with hq | hq
    swap
    · -- a call that the lowering of propositions unfolds
      exact hCallLow _ B1 c.Γ _ true e e' _ hE1 hq hh
    have hQ' : quantProp R r L c e e' = true → _ := fun h =>
      hQPr c vs bs' hl' ⟨⟨B1, hE1⟩, hΔ⟩ ht e e' h ⟨_, hh⟩
    rw [Bool.or_eq_true] at hq
    rcases hq with hq | hq
    · refine ⟨0, fun m _ => ?_⟩
      unfold trueLit at hq
      split at hq
      · simp only [fevalA]
      · cases hq
    split at hq
    · next hct =>
      obtain rfl := ht hct
      simp only [Bool.or_eq_true] at hq
      rcases hq with (((((hq | hq) | hq) | hq) | hq) | hq) | hq
      · exact hHB f0 e e' hq hh
      · exact hLowE e e' hq ⟨_, hh⟩
      · exact ⟨0, fun m _ => hTvOf e e' true hq ⟨_, hh⟩ m⟩
      · exact hQP f0 e e' hq hh
      · exact hQ' hq
      · exact hIQ f0 e e' hq hh
      · -- what the constraints say fails where the quantifier does
        cases e with
        | PropNot e0 =>
          obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp hq
          obtain ⟨f2, h2⟩ := failsOf_true hO (queryProps_holds hO hsol hFin) (of_propNot hh) hp
          exact hHB f2 p e' hq ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f2 0) p _).ok h2)
        | _ => cases hq
    · rcases Bool.or_eq_true_iff.mp hq with hq | hq
      · exact hLS e' (hLow _ _ _ _ e (lamSub L e') _ true (le_max_right _ _) hE1 hq hh)
      · exact hQ' hq
  have hBI'' : ∀ c E, Inv c E → ∀ f0 : Int, ∀ (n : Nat) e e',
      andLow (fun e e' => (trueLit e' || if c.top = true then
        holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
          (keptPairs R L (linkProgram R r L0) L.sortPairs)
          (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') ||
            lowerQuant R r L (lowM R r L) e e' || truthVarOf R r L e e' || quantP R r L e e' || quantProp R r L c e e' ||
            instHeld R r L e e' ||
            (match e with
              | .PropNot e0 => (R.failsOf e0).any fun p =>
                holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
                  (keptPairs R L (linkProgram R r L0) L.sortPairs)
                  (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 p (lamSub L e')
              | _ => false)
        else lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || quantProp R r L c e e') ||
        callLow R r L c.Γ true e e' || condsLow (L.sig R) c.Γ e e') n e e' = true →
      ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
      ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
          .Ok (.BoolV true) := by
    intro c E hI f0 n
    induction n with
    | zero => intro e e' h hh; exact hBI' c E hI f0 e e' (by simpa only [andLow] using h) hh
    | succ n ih =>
      intro e e' h hh
      unfold andLow at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact hBI' c E hI f0 e e' h hh
      · split at h
        · next ps ps' _ =>
          obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
          rw [ftruthA] at hh
          have hps := Inox.PropContext.all_true hh
          have hev : ∀ q ∈ ps.zip ps', ∃ N : Int, ∀ m, N ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') q.2 = .Ok (.BoolV true) :=
            fun q hq => ih q.1 q.2 (List.all_eq_true.mp hall q hq) (hps q.1 (List.of_mem_zip hq).1)
          obtain ⟨N, hN⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) ps' (fun g hg => by
              have hl : ps'.length ≤ ps.length := by simp only [beq_iff_eq] at hlen; omega
              rw [← List.map_snd_zip hl] at hg
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
              exact hev q hq)
          exact ⟨N, fun m hm => by rw [fevalA]; exact feval_and_true (hN m hm)⟩
        · cases h
  obtain ⟨N, hN⟩ := (plow_sound (RelE := fun neg => RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg))
    (X := letCtx (L.sig R) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) (Inv := Inv)
    (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ neg e e' k hk' v hv => by
      subst hE1
      cases neg <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hk'
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
        exact fkR_relK hO hTW hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L0)) hE2 hD h hv)
          (fun a v h hv => hOpX false bs' (fun h => by cases h) hl' _ B1 c.Γ c.Δ
          vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
    (fun c E hI => hBI'' c E hI f0 4)
    (fun c E hI a a' ha hh => by
      obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
      exact hBI'' c E hI m 4 a a' ha
        ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
    (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
      simp only [Bool.and_eq_true] at hf
      have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
      exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
        (fkR_kind hf.2) (fun hk => extTo_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
    (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
      simp only [Bool.and_eq_true] at hf hf'
      have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
      exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
        (fkR_kind hf.2) (fkR_kind hf'.2) hc
          (fun hk => extIn_of hO hTW (fun on => (PerLink.res (L := L) on).told) (fkR_extDir hf.2 hk)) hv hw h.1 ha hb)
    (fun _ _ _ h => (relK_code_closure (relO_fn h rfl)).2)
    (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
    (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _, ht⟩ e e' hq hh => by
      subst hE1
      rcases Bool.or_eq_true_iff.mp hq with hq | hq
      swap
      · -- a call that the lowering of propositions unfolds
        obtain ⟨N, hN⟩ := hCallLow _ B1 c.Γ _ false e e' _ hE2 hq hh
        exact ⟨N, fun m hm => nf_of_false (hN m hm)⟩
      simp only [Bool.or_eq_true] at hq
      rcases hq with ((hq | hq) | hq) | hq
      · -- a quantifier or its body, which fail
        rw [Bool.and_eq_true] at hq
        obtain rfl := ht hq.1
        obtain ⟨b, h1, h2⟩ := openedFails_ok hq.2 hh
        obtain ⟨N, hN⟩ := hHB f0 (.PropNot b) (.Not e') h1 h2
        exact ⟨N, fun m hm => nf_of_false (feval_of_not (hN m hm))⟩
      · -- a Boolean expression that doesn't hold, lowered as the other constraints
        obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ false (le_max_right _ _) hE2 hq hh
        exact ⟨max B' 1, fun m hm' => nf_of_false (hσ _ _ _ (le_trans (le_max_right _ _) hm')
          (hm m (le_trans (le_max_left _ _) hm')))⟩
      · -- the variable for the truth of a quantifier that fails
        simp only [Bool.and_eq_true] at hq
        obtain rfl := ht hq.1
        exact ⟨0, fun m _ => nf_of_false (hTvOf e e' false hq.2 ⟨_, hh⟩ m)⟩
      · simp only [Bool.and_eq_true, and_assoc] at hq
        obtain rfl := ht hq.1
        exact hHF e e' (by simpa only [Bool.and_eq_true, and_assoc] using hq.2) hh)
    hO
    (fun neg _ k a a' v v' A xs s' m hfk hv hs => by
      have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
      exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).mem _ _ _ _ _ _ _ hv hs)
    (fun neg _ k a a' A xs s' B ys t' m hfk h1 h2 => by
      have hfx : R.extEq = true := by cases neg <;> exact (Bool.and_eq_true_iff.mp hfk).1
      exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx]) hC hKp).sub _ _ _ _ _ _ _ _ h1 h2)
    Inox.FLocal.asmC_local
    (guardOkN_sound hGuard 4)
    (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ hc hw => by
      subst hE1
      obtain ⟨h1, h2, h3⟩ := envOk_bind
        (fun e' k hl => hVal _ B1 c.Γ vs v e' k _ w hE2 hl hw) hE2 hD hc
      exact ⟨_, rfl, h2, h3, fun h => by rw [h1] at h; cases h⟩)
    (fun _ h => Inox.Bridge.boolTyE_iff.mp h) (fun _ h => h) 1000 ⟨L.ctx R, R.declTys, true⟩ (.Env [] bs)
      ⟨bs, rfl, ⟨0, hEnv⟩, hDecl, fun _ => rfl⟩).1 q q' hlow hf
  exact ⟨N, fun m hm => ⟨(hN m hm).1, fun hfe => (hN m hm).2 hfe (by
    simpa only [hfe, Bool.false_or] using hshape)⟩⟩

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the conclusion of `key` for a proposition of the query. -/
theorem linkModel_keyG {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} {q' : Expr} {Nt0 : ℤ} {Np0 : ℤ} :
    let cd : Ty → Value → ℤ :=
      linkCd O R.program
    let AW0 : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs)) (Link.exs R)
    let AW : List (Semantics.Id × Value) :=
      Link.allWits O R L AW0
    let AWg : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs)) (Link.exs R)
    let WD : Semantics.Id → Option Bool :=
      truthVal O R r L (Env.Env [] bs)
    let gS : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop :=
      fun rfm =>
        ∀ (Γ : Semantics.Id → Option (Expr × LK)) (B : ℤ) (env env' : Env),
          env_types env = [] →
            EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env'
                (linkCT O cd R L) →
              RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    let ConsOk : List Expr → List Expr → Prop :=
      fun gs cs =>
        (∀ c ∈ cs.head?,
            ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e) ∧
          (∀ c ∈ cs.head?,
              ∃ fuel,
                ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) c =
                  Result.Ok true) ∧
            ∀ p ∈ gs ++ cs.tail,
              ∃ fuel,
                fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) p =
                  Result.Ok (Value.BoolV true)
    LinkModelCtx5 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q' Nt0 Np0 RfOk ConsOk →
    (∃ n,
        fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) n
              (Env.Env [] bs') q' =
            Result.Ok (Value.BoolV true) ∨
          qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' =
              true ∧
            QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r)
              (sigsR r) n (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
              q') ∨
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
              q').isNone =
          true ∧
        boolAppsT q' = [] ∧
          ∃ n,
            ftruthA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) n
                (Env.Env [] bs') q' =
              Result.Ok true := by
  intro cd AW0 AW AWg WD gS g RfOk ConsOk hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hK.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR.toLinkModelCtx1
  obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := hK.toLinkModelCtx4.toLinkModelCtx3.toLinkModelCtxR
  obtain ⟨-, hq', hNt0, hNp0, hNt, hLS, hLow, hCS, hBxR, hbl, hFS, hX, hDS, hRfR, hIn, hInC, hLowC, hLowF, hLowQ, hLowW, hLowE, hWit, hWA⟩ := hK.toLinkModelCtx4.toLinkModelCtx3
  obtain ⟨-, hAsm, hTV, hSWX, hTk, hOpX, hDecl, hNsQ, hFins, hHoldF, hTv, hFree, hTvOf, hCallLow, hHB, hGuard⟩ := hK.toLinkModelCtx4
  obtain ⟨-, hPlowT⟩ := id hK
  have hPlowF : ∀ q', plowOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
      PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
    intro q' h
    obtain ⟨q, hqR, h⟩ := List.any_eq_true.mp h
    obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hqR
    exact hPlowT f0 q q' (Bool.and_eq_true_iff.mp h).2 hf0
  have hTdef : ∀ q', truthDefOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
      PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
    intro q' h
    unfold truthDefOk at h
    split at h
    swap
    · cases h
    split at h
    swap
    · cases h
    next y _ _ e he =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hdet, h⟩ := h
    -- the value of the variable: the truth of the quantifier, or one of which `q'` says nothing
    obtain ⟨c, hWc, hor⟩ : ∃ c, truthVal O R r L (Env.Env [] bs) y = some c ∧
        ((∃ n, ftruth noGraph O R.program n (Env.Env [] bs) e = .Ok c) ∨ c = !condPos q') := by
      rcases Bool.or_eq_true_iff.mp hdet with hdet | hdec
      swap
      · -- the quantifier holds or fails anyway
        obtain ⟨c, f0, hc⟩ := decided_ok hO hRsp hTW hSolIn hbs hdec
        refine ⟨c, ?_, .inl ⟨f0, hc⟩⟩
        cases c
        · exact truthVal_false hO he ⟨f0, hc⟩
        · exact truthVal_true hO he ⟨f0, hc⟩
      rcases Bool.or_eq_true_iff.mp hdet with hdet | hdet
      · obtain ⟨e0, he0, hee⟩ := List.any_eq_true.mp hdet
        obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp he0
        obtain ⟨f1, hf0⟩ := queryProps_holds hO hsol hFin q hq
        obtain ⟨c, hc0⟩ := dets_spec hO Inox.FLocal.asmC_local 1000 (some true) q true
          (fun c hc => by cases hc; rfl) hf0 e0 hd
        -- the quantifier is the one of the constraint, up to the names of its parameters
        obtain ⟨f0, hc⟩ := matchCheck_truth (t := e0) (t' := e) (n := f1) hO hRsp hTW
          (by
            have h0 : alphaLets [] e0 e = true := by unfold alphaLets; exact Bool.or_eq_true_iff.mpr (.inl hee)
            simp only [matchCheck, h0, Bool.true_or])
          hc0
        refine ⟨c, ?_, .inl ⟨f0, hc⟩⟩
        cases c
        · exact truthVal_false hO he ⟨f0, hc⟩
        · exact truthVal_true hO he ⟨f0, hc⟩
      · rw [← beq_iff_eq.mp hdet]
        exact truthVal_cases O _ he
    have hy : ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') (.Variable y) = .Ok (.BoolV c) := hTv y e _ he hWc
    unfold truthDef at h
    split at h
    · next z q1 _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      cases c
      · exact ⟨0, fun m _ => phe_of_eval (feval_implies_false (hy m))⟩
      · obtain ⟨f0, hc⟩ := hor.resolve_right (by simp [condPos])
        rcases Bool.or_eq_true_iff.mp h with h | h
        · obtain ⟨N, hN⟩ := hLowE e q1 h ⟨f0, hc⟩
          exact ⟨N, fun m hm => phe_of_eval (feval_implies_ok (hy m) (hN m hm))⟩
        · obtain ⟨N, hN⟩ := hPlowT f0 e q1 h hc
          exact ⟨N, fun m hm => phe_implies (hy m) (hN m hm)⟩
    · next z q1 _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      rw [← hLp0] at h
      cases c
      · obtain ⟨f0, hc⟩ := hor.resolve_right (by simp [condPos])
        obtain ⟨e1, he1, h⟩ := List.any_eq_true.mp h
        -- what the constraints say of the failure of the quantifier holds
        obtain ⟨f1, h1⟩ : ∃ f1, ftruth noGraph O R.program f1 (Env.Env [] bs) e1 = .Ok true := by
          rcases List.mem_cons.mp he1 with rfl | he1
          · exact ⟨f0, by rw [ftruthA, hc]; rfl⟩
          · exact failsOf_true hO (queryProps_holds hO hsol hFin) hc he1
        rcases Bool.or_eq_true_iff.mp h with h | h
        · obtain ⟨N, hN⟩ := hHB f1 e1 q1 h
            ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f1 0) e1 _).ok h1)
          exact ⟨N, fun m hm => phe_of_eval (feval_implies_ok (feval_not_ok (hy m)) (hN m hm))⟩
        · obtain ⟨N, hN⟩ := hPlowT f1 e1 q1 h h1
          exact ⟨N, fun m hm => phe_implies (feval_not_ok (hy m)) (hN m hm)⟩
      · exact ⟨0, fun m _ => phe_of_eval (feval_implies_false (feval_not_ok (hy m)))⟩
    · cases h
  have hPHq : ∀ q', (∃ N : Int, ∀ m, N ≤ m →
      PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q') →
      ∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) n
          (Env.Env [] bs') q' = .Ok (.BoolV true) ∨
        Inox.Bridge.qhOnly (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' = true ∧
        QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q' := by
    intro q' ⟨N, hN⟩
    cases hfe : Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q'
    · exact ⟨N, .inl ((hN N (le_refl _)).2 hfe)⟩
    · exact ⟨N, .inr ⟨Inox.Bridge.qhOnly_of_fnEq hfe, (hN N (le_refl _)).1⟩⟩
  -- the assumptions of the typings hold, whatever is under them
  have hOk : ∀ b, (trueLit b || lowerOkW R r L (lowM R r L) b || (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
        (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
        R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L b)) || plowOk R r L b) = true →
      ∃ N : Int, ∀ m, N ≤ m → PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (Env.Env [] bs') m b := by
    intro b h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · refine ⟨0, fun m _ => phe_of_eval ?_⟩
      unfold trueLit at h
      split at h
      · simp only [fevalA]
      · cases h
    · exact (hLowW b h).imp fun _ h m hm => phe_of_eval (h m hm)
    · exact (hHoldF b h).imp fun _ h m hm => phe_of_eval (h m hm)
    · exact hPlowF b h
  have hq1 := hq q' hq'
  simp only [Bool.or_eq_true, List.any_eq_true] at hq1
  rcases hq1 with ((hq1 | hpq) | hlet) | htaut
  pick_goal 4
  · -- what holds whatever the values of the variables
    have hsrc0 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc0
    have hD0 := dataOk_of_check hsrc0.1.1.1.1
    have hF0 := foData_of_check hsrc0.1.1.1.1
    have hS0 := sigOk_of_check hD0 hF0 hsrc0.1.1.1.2
    have hFreeOk : FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) :=
      freeOk_of_bodiesApp _ hD0 hF0 hsrc0.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.2.1) hSafe
    have hProgTy0 := progTy_of_checkR (O := O) (L0.refinements R) hD0 hF0 hsrc0.1.1.1.2
      hsrc0.1.1.2 (fun e he => .inl (hGe e he)) hFreeOk (freeSigs_prop r)
    have hbd := Inox.Bridge.bind_lookup
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) _ bs' hbs' hvs'
    refine .inl (hPHq q' ⟨0, fun m _ => phe_of_eval (Inox.Bridge.tautOk_eval hO hty hF0 hS0
      (Inox.Bridge.call_ty' hO hty hS0 hProgTy0 m) (fun x T hx w hw => ?_) (fun x T hx => ?_) htaut)⟩)
    · obtain ⟨u, hu, huT⟩ := hbd x T hx
      simp only [env_vars] at hw
      rw [hu] at hw; cases hw
      exact huT
    · obtain ⟨u, hu, -⟩ := hbd x T hx
      exact ⟨u, hu⟩
  pick_goal 3
  · -- the code of a variable of a let, which is that of what the let binds
    obtain ⟨N, hN⟩ := letDefOk_sound hO hTW hCC hC hSide
      (by rw [show L.lets = L0.lets by rcases hLL with rfl | rfl <;> rfl]; exact (hWI bs hbs).2.2.2) hlet
    exact .inl (hPHq q' ⟨N, fun m hm => phe_of_eval (hN m hm)⟩)
  pick_goal 2
  · -- a proposition of the query that a proposition of the input is lowered to
    refine .inr ?_
    simp only [pqOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hpq
    obtain ⟨⟨⟨hch, hqi⟩, hprs⟩, q, hqR, hlq⟩ := hpq
    refine ⟨hqi, boolAppsT_of_qchain hch, ?_⟩
    rw [← hFb0] at hprs
    obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hqR
    -- the Boolean expressions are lowered soundly
    have hValP : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
          (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
        Inox.Lowered.lowersCheck ((L.sig R).at []) 1000 Γ e e' k = true →
        feval noGraph O R.program fuel env e = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
      intro E' B Γ env e e' k fuel v hEo hlc hev
      obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS fuel.toNat (Θ := []) ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
        _ env _ hEo (Inox.Lowered.tyOk_nil _ _) fuel (Int.self_le_toNat fuel) _ hev
      exact ⟨hh, v', rv, max fuel B', hm⟩
    -- the lowering where no condition of an assumption of the query holds of its own
    have hok0 := qLow_okU (U := L.pqU R) (Ps := R.funs)
      (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
      (Itop := fun _ _ => True) (leaf := pqLeaf ((L.sig R).at [])) (Gq := fun _ _ => false) hO
      (fun p hp => by
        have h := (hprs p hp).1
        rw [predPairOk_pqLow] at h
        exact h) hSb (fun _ _ => rfl)
      (fun p hp => by
        obtain ⟨e, he, hen⟩ := (hprs p hp).2
        rw [← beq_iff_eq.mp hen]
        exact hGe e he)
      (fun γ env env' hI b e e' hl f hf => by
        obtain ⟨B, hEo⟩ := hI.2
        have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
        exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS (Θ := []) hLw hEo (Inox.Lowered.tyOk_nil _ _) hf)
      (fun _ _ _ _ _ h => by simp at h) hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
    -- the invariants that `Link.sigP` lowers to the predicates of the query that the link pairs
    -- them with are decided as these, by the soundness of the lowering of the predicates
    have hIP : Inox.Lowered.InvPOk _ _ _ _ _ _ _ _ _ := fun {_ _ _ _ _ _ _ _ _ _} =>
      invPOk_of_pairs (S := L.sig R) (ip := L.invPreds R) hO hok0
      (fun p hp => by
        have h := (hprs p hp).1
        rw [predPairOk_pqLow] at h
        exact h) hSb (fun _ => rfl)
      (fun p hp => by
        obtain ⟨e, he, hen⟩ := (hprs p hp).2
        rw [← beq_iff_eq.mp hen]
        exact hGe e he)
      (fun _ _ _ h => Link.invPreds_spec R L h)
    have hipm : ∀ c x, (L.sig R).invPred c = some x → L.invPreds R c = some x :=
      fun c x h => absurd h (by rw [show (L.sig R).invPred c = none from rfl]; simp)
    -- the Boolean expressions lowered with these invariants are lowered soundly
    have hValPP : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
          (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
        Inox.Lowered.lowersCheck ((L.sigP R).at []) 1000 Γ e e' k = true →
        feval noGraph O R.program fuel env e = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
      intro E' B Γ env e e' k fuel v hEo hlc hev
      obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval (S := L.sigP R) hO hTW
        (hF.withInvPred hipm) hC.withInvPred hGn (hSrc.withInvPred hIP) hApp hUn hUnT hGF
        hLamC.withInvPred hInl hRef hMerge hBase hPS fuel.toNat (Θ := [])
        ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
        _ env _ hEo (Inox.Lowered.tyOk_nil _ _) fuel (Int.self_le_toNat fuel) _ hev
      exact ⟨hh, v', rv, max fuel B', hm⟩
    -- the typings of the values of the variables of the input
    have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
    have hTy : ∀ x T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
        (closedIn 100 [] (R.tyOf x T) = true →
          O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true) := by
      intro x T hxT
      obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
          O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
          isFnTy T = false) ∨
            (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
              isFnTy T = true))
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsC) x (R.tyOf x T)
        (by rw [lookup_map_snd, hxT]; rfl)
      refine ⟨w, hw1, fun hcl => ?_⟩
      rcases hw2 with ⟨-, h, -⟩ | ⟨h, -⟩ <;>
        (unfold tyEnv at h; rw [ite_eq_left hcl] at h; exact h)
    -- the conditions of the assumptions of the query at its top that `Link.guardQ` accepts
    -- hold: the typings of the variables of the input, whose invariants are lowered by
    -- `Link.pqLow0`
    have hok := qLow_okU (U := L.pqU R) (Ps := R.funs)
      (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
      (Itop := fun env env' => env = Env.Env [] bs ∧ env' = Env.Env [] bs')
      (leaf := L.topLeaf R r) (Gq := L.guardQ R) hO
      (fun p hp => (hprs p hp).1) hSb (fun _ _ => rfl)
      (fun p hp => by
        obtain ⟨e, he, hen⟩ := (hprs p hp).2
        rw [← beq_iff_eq.mp hen]
        exact hGe e he)
      (fun γ env env' hI b e e' hl f hf => by
        rcases Bool.or_eq_true_iff.mp hl with hl | hl
        swap
        · -- a call of a predicate at the top whose arguments are lowered with the invariants of
          -- `Link.invPreds` (`Link.sigP`)
          obtain ⟨B, hEo⟩ := hI.2
          exact invPredCall_truth hO hok0
            (fun p hp => by
              have h := (hprs p hp).1
              rw [predPairOk_pqLow] at h
              exact h) hSb (fun _ _ => rfl)
            (fun p hp => by
              obtain ⟨e, he, hen⟩ := (hprs p hp).2
              rw [← beq_iff_eq.mp hen]
              exact hGe e he)
            hValPP hEo (Bool.and_eq_true_iff.mp hl).2 hf
        rcases Bool.or_eq_true_iff.mp hl with hl | hl
        swap
        · -- a quantifier of the constraint, or the negation of one, at its top
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
          obtain ⟨⟨⟨⟨hγ, rfl⟩, -⟩, hfe⟩, hp⟩ := hl
          obtain ⟨rfl, rfl⟩ := hI.1 hγ
          obtain ⟨N, hN⟩ := hPlowT f e e' hp hf
          exact ⟨N, fun m hm => Inox.FMono.ftruth_of_bool ((hN m hm).2 hfe)⟩
        obtain ⟨B, hEo⟩ := hI.2
        have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
        exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS (Θ := []) hLw hEo (Inox.Lowered.tyOk_nil _ _) hf)
      (fun γ env env' hI p' hg => by
        simp only [Link.guardQ, Bool.and_eq_true, List.any_eq_true] at hg
        obtain ⟨hγ, ⟨x, T0⟩, -, hxg⟩ := hg
        obtain ⟨rfl, rfl⟩ := hI.1 hγ
        obtain ⟨B, hEo⟩ := hI.2
        split at hxg
        · next T hxT =>
          simp only [Bool.and_eq_true] at hxg
          obtain ⟨hcl, ht⟩ := hxg
          obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
          refine typingP_holds hO hTW (codesAtTy_link hO hTW) (fun _ => rfl) hTG hRH hBI hIH0 hEo
            (fun hl B bs env' hE fuel v hv => ?_) codesT_plain hC.noEq (fun hS => hTFt hS _)
            (fun es T a hl v bsE hu hty => ?_) 40 _ _ none p'
            ht v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) (hty hcl)
            (fun _ _ h => by cases h)
          · obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
              hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat hl _ _ _ hE rfl
              fuel (Int.self_le_toNat fuel) _ hv
            exact ⟨h1, v', h2, B', h3⟩
          · -- the invariant of the datatype holds of the value, and its call is lowered
            unfold invLeafP at hl
            split at hl
            · next s tps =>
              split at hl
              · next s0 tp f eqf hsl =>
                obtain ⟨N0, hN0⟩ := inv_call_truth hO hRsp hTW hIH0 (bs := bs) (fun m => hu _ m) hty hsl
                have hl0 := (low_inv_eq (L.pqLow0 R) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
      (linkCT O cd R L) fun _ _ => True) 1000
                  (false, γ.2) true _ a).trans hl
                exact PolLow.sound hO hok0 (γ := (false, γ.2)) ⟨fun _ => trivial, B, hEo⟩ hl0
                  (hN0 N0 (le_refl _))
              · cases hl
            · cases hl
        · cases hxg)
      hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
    have hl' := (low_inv_eq (L.pqLow R r) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
      (linkCT O cd R L) fun env env' => env = Env.Env [] bs ∧ env' = Env.Env [] bs') 1000 (true, L.ctx R) true q q').trans hlq
    obtain ⟨N, hN⟩ := PolLow.sound hO hok (γ := (true, L.ctx R)) ⟨fun _ => ⟨rfl, rfl⟩, 0, hEnv⟩ hl' hf0
    exact ⟨N, hN N (le_refl _)⟩
  refine .inl ?_
  rcases hq1 with ((((htd | hlowC) | hlit) | ⟨q, hqf, hqq⟩) | hplow) | hasm
  · -- what the query says of the variable for the truth of a quantifier
    exact hPHq q' (hTdef q' htd)
  pick_goal 5
  · -- the conjunct that the constraints are lowered to, under assumptions of typings
    rcases hasm with (hasm | hasm) | hasm
    · exact hPHq q' (typedAsmsOk_holds (fun a ha => (guardOkN_sound hGuard 3 a ha).imp
        fun _ h m hm => by rw [feval_boolA, h m hm]) hOk 4 q' hasm)
    · obtain ⟨k, -, hok⟩ := List.any_eq_true.mp hasm
      obtain ⟨N, hN⟩ := hOk _ hok
      obtain ⟨N', hN'⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
          (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
        fun e he => guardOkN_sound hGuard 3 e (stripGuards_hd (hd := guardOkN R r L 3) _ _ _ he)
      exact hPHq q' ⟨max N N', fun m hm => guardStrip_phe (hd := guardOkN R r L 3) (k + 1) q'
        (hN' _ (le_trans (le_max_right N N') hm)) (hN _ (le_trans (le_max_left N N') hm))⟩
    · -- without the typings that are assumed anywhere in it
      have hdrop : ∃ q0, (∃ N0 : Int, ∀ m, N0 ≤ m → feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q0 =
          feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q') ∧
          Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
            (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
              100 q0) = false ∧
          (trueLit (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
            100 q0) || lowerOkW R r L (lowM R r L) (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
            100 q0) || (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
            (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
            R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
            100 q0))) || plowOk R r L (dropG (heldConds R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardOkN R r L 3) q')
            100 q0)) = true := by
        simp only [droppedOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hasm
        rcases hasm with ⟨-, hfe, hok⟩ | ⟨-, hfe, hok⟩
        · exact ⟨q', ⟨0, fun _ _ => rfl⟩, hfe, by simpa only [Bool.or_eq_true] using hok⟩
        · obtain ⟨N, hN⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
              (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
            fun e he => (hAsm e (Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2).1).imp
              fun _ h m hm => fevalA_of_boolA (h m hm)
          refine ⟨_, ⟨0, fun m _ => dropQ_eval hO (N := N) (fun g hg => ?_) 100 q' m⟩, hfe,
            by simpa only [Bool.or_eq_true] using hok⟩
          have hs := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2).2
          split at hs
          · exact callHolds_of_eval fun m hm => hN m hm _ hg
          · cases hs
      obtain ⟨q0, ⟨N0, hq0⟩, hfe, hok⟩ := hdrop
      obtain ⟨N, hN⟩ := hOk _ hok
      obtain ⟨N', hN'⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
          (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
        fun e he => (List.mem_append.mp he).elim
          (fun he => guardOkN_sound hGuard 3 e (List.mem_filter.mp he).2)
          fun he => ⟨0, fun m _ => hFree e (List.mem_filter.mp he).2 m⟩
      exact hPHq q' ⟨max N0 (max N N'), fun m hm => phe_of_eval
        ((hq0 m (le_trans (le_max_left _ _) hm)).symm.trans ((dropG_eval
        (hN' _ (le_trans (le_trans (le_max_right N N') (le_max_right _ _)) hm)) 100 q0).symm.trans
        ((hN _ (le_trans (le_trans (le_max_left N N') (le_max_right _ _)) hm)).2 hfe)))⟩
  · obtain ⟨N, hN⟩ := hLowF q' hlowC
    exact ⟨N, .inl (hN N (le_refl _))⟩
  pick_goal 3
  · -- an expression of the query that a proposition of the input is lowered to
    exact hPHq q' (hPlowF q' hplow)
  by_cases hnr : ∃ y y', q' = .Equals (.Variable y) (.Variable y')
  · -- a variable of the query equal to itself
    obtain ⟨y, y', rfl⟩ := hnr
    simp only [litOk, Bool.and_eq_true, beq_iff_eq] at hlit
    obtain ⟨rfl, hyT⟩ := hlit
    split at hyT
    · cases hyT
    · cases hyT
    next T hns hm =>
    have hmm := Inox.Lowered.mem_of_lookup hm
    refine hPHq _ ⟨0, fun m _ => varEq_holds hO (dataOk_of_check hsrc'.1.1.1.1)
      (foData_of_check hsrc'.1.1.1.1) (progData_programWithR _ _ _ _ _) ?_ hm
      (fun As B h => hns As B (h ▸ rfl)) (hl' y (List.mem_map.mpr ⟨_, hmm, rfl⟩))
      (forall₂_mapP_mem g hvs' _ hmm)⟩
    exact queryQ_of_chain hplain hq' rfl
  replace hnr : ∀ y y', q' ≠ .Equals (.Variable y) (.Variable y') :=
    fun y y' h => hnr ⟨y, y', h⟩
  by_cases hrq : Inox.Bridge.reflQ q' = true
  · -- an expression equal to itself, which holds in the reading of the bridge
    exact ⟨0, .inr ⟨Inox.Bridge.reflQ_fnEq hrq, Inox.Bridge.reflQ_qh hrq⟩⟩
  all_goals refine Exists.imp (fun _ h => Or.inl h) ?_
  · -- an expression that the solver assumed of its own
    have hlv : ∀ y, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == y) = true →
        L.pre y = none → (L.wkeys R).lookup y = none → L.swPart y = false →
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) = true →
        (.Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
          .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) →
        lookup_var (env_vars (Env.Env [] bs')) y =
          .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
      intro y hy hpre hnw hsw hyb hyq
      cases htr : L.truth R r y with
      | some e =>
        have := hTv y e _ htr (truthVal_lit hO htr (queryProps_holds hO hsol hFin) hyq) 0
        rwa [fevalA] at this
      | none =>
      have hWy : WD y = none := by simp only [WD, truthVal, htr, Option.map_none]
      have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
        revert hyb
        cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | none => simp
        | some T => cases T <;> simp
      obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
      have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
      simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hyb, hWy, Option.getD_none, swVal_none hsw] at hl
      simp only [env_vars, hl]
    unfold litOk at hlit
    split at hlit
    · exact ⟨0, by simp only [fevalA]⟩
    · next y =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        Option.isNone_iff_eq_none] at hlit
      obtain ⟨⟨⟨⟨⟨hpre, hnw⟩, hsw⟩, hy⟩, hn⟩, hyb⟩ := hlit
      exact ⟨0, by simp only [fevalA, hlv y hy hpre hnw hsw hyb (.inl hq'), hn, Bool.not_false]⟩
    · next y =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hlit
      obtain ⟨⟨⟨⟨hpre, hnw⟩, hsw⟩, hy⟩, hyb⟩ := hlit
      have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
        List.any_eq_true.mpr ⟨_, hq', by simp⟩
      exact ⟨0, by
        simp only [fevalA, feval_boolA, hlv y hy hpre hnw hsw hyb (.inr hq'), hn, Bool.not_true,
          Bool.not_false]⟩
    · exact absurd rfl (hnr _ _)
    · exact ⟨1, by simp [fevalA, feval_orA, feval_boolA]⟩
    · exact absurd hlit hrq
  obtain ⟨n', hn⟩ := hFins q hqf
  have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
  suffices hsub : ∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) f (Env.Env [] bs') (lamSub L q') = .Ok (.BoolV true) by
    obtain ⟨N, hN⟩ := hLS q' hsub
    exact ⟨N, hN N (le_refl _)⟩
  rcases hqq with hqq | hqq
  · obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
      hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩
      (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
        (qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
          1000 q (lamSub L q')
      (max n' 0)
      (le_max_right _ _) hNt
      hqq hqN
    exact ⟨_, hB'⟩
  · -- the skolems of the quantifiers of the input that hold are integers
    have hSk : ∀ y T, (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).lookup y = some T →
        (dataLike T || (uwitKind (L.sig R).instOf T).isSome) = true → ∃ v, lookup_var (env_vars (Env.Env [] bs')) y = .Ok v ∧
          UWitV O (linkProgram R r L0) v T := by
      intro y T hy _
      obtain ⟨hm, hpT⟩ := List.mem_filter.mp (Inox.Lowered.mem_of_lookup hy)
      simp only [Bool.and_eq_true] at hpT
      have hT : T = .IntegerType := by revert hpT; cases T <;> simp
      subst hT
      have ht := forall₂_mapP_mem g hvsT' _ hm (.inr fun _ _ h => by cases h)
      simp only at ht
      refine ⟨g y, by simpa only [env_vars] using hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩), .inl ?_⟩
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      revert ht
      cases g y <;> simp [WitV, WitV.WitV0, keptTy]
    obtain ⟨B', hB'⟩ := lets_sound hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) hTr hTI hUp
      hSk 1000 _ [] [] _ q (lamSub L q') (max n' 0) (le_max_right _ _) rfl hEnv
      (by simp) (by simp) hqq hqN
    exact ⟨_, hB'⟩

end Inox.Joined
