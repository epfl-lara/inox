/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.FunctionTypes
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassClo
public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.InstTyping
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.Admissible
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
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

/-- The function that the applications of the function values of a code call answers the code and
the lowerings of arguments with the lowering of the value of the application, where it has one. -/
theorem app_link_sem {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    {CT : DCodes} (hCT : CT = linkCT O cd R L)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, codesAt CT g' (codesT O R.program cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' CT → ∀ fuel v,
          apply O R.program true fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
              appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' := by
  intro g' ks k hk w ⟨T, hT, hw, hwT, hwS⟩ j B hjC hbj xs xs' hxs hvr fuel v hv
  subst hCT
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hC : ClassCodes O R.program cd := hCC.1
  -- with the link codes, the code stands for the function value at the function's type
  have hjw : TypedCodeAt O R.program cd (linkCT O cd R L).df T w j := by
    have hs := standsFor_codesAt hjC hbj
    simp only [Link.dTy, hT, Option.getD_some] at hs
    exact ⟨hs, hw.2, hwS⟩
  obtain ⟨hna, hk'⟩ := sig_apps_inv hk
  rw [hT] at hk'
  -- the applications of the codes of function values, answered by classes
  have cls : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s = true) →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs ⟨s, hU⟩
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hxa := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
    have hnf : fnRes L.fg U = none := fnRes_resOk hU
    rw [resKindF_none hnf]
    have h0 := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv |>.1
    have hr : OfTy R.ctors R.sorts U v := by rw [← baseTy_of_resOk hU]; exact h0
    obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).cmap) (D := dataOf r) hdm
      (codesT_code _) (resTyped_link hO hTW hψ) codesT_plain (lowRes_link hO hTW hK) (dataHas_link hK hdm) hDE hK hU hr
      (resTy_res hO hTW hT hwT (isFnTy_resOk hU) (appTy_resGs hT) hxa.2 hv
        ⟨((funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv).2,
          apply_per_self hO hwS hxa.2 hv⟩)
    exact ⟨hk1, _, hk2, appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts U,
      appGraph_app hT hnf, appFun_app_classN hO hTW hCC hjw
        (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 hxs0
          (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_vals hxa.2) hvr hvr0)
        hvr hxa.2 (args_self hxa.2)
        ⟨hxs, _, rfl, hvr⟩ hv hr
        fun _ hc => resOk_csame (K := (L.sig R).cmap) (D := dataOf r) (M := L.μ) hCC hdm (fun _ h => h)
          (fun hk _ hc => fnK_csame hCC hK (cgFn_vk (O := O)) (lowK_spec hk) hc) hU hr hc⟩
  -- the applications whose results are function values that a graph applies
  have clsF : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      (fnRes L.fg U).isSome = true →
      ((∃ p ∈ L.ψ, p.2 = g') ∨ ∃ p ∈ L.gt, p.1 = g') →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs hU hmem
    subst hTU
    obtain ⟨⟨h, n⟩, hU⟩ := Option.isSome_iff_exists.mp hU
    obtain ⟨As, B', rfl, rfl, hfg⟩ := fnRes_spec hU
    obtain ⟨Th, hTh, heTh, hgc⟩ := fnTyGraph_gt hgt hfg
    obtain ⟨Tsh, Uh, hpTh, -⟩ := gtCheck_spec hgc
    simp only at hpTh
    subst hpTh
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    simp only [resKindF, hU]
    have hxa := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
    obtain ⟨hr1, hrT⟩ := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv
    have hr1' : OfTy R.ctors R.sorts (.FunctionType As B') v := hr1
    cases hr1' with
    | @fn _ _ ps b e =>
    have hm : g' ∈ L.resGs := by
      rcases hmem with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact mem_resGs.mpr (.inl (List.mem_map_of_mem hp))
      · exact mem_resGs.mpr (.inr (.inl (List.mem_map_of_mem hp)))
    have hcd : CodeTy O R L h (.ClosureV ps b e) :=
      codeTy_res hO hTW hT hwT (by simp [Link.resSrc, hT, hU]) hm hxa.2 hv hTh heTh
        ⟨rfl, heTh ▸ hrT⟩ (heTh ▸ apply_per_self hO hwS hxa.2 hv)
    obtain ⟨Bh, hBh, hbh⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := h)
      (T := .FunctionType As B') (by rw [Link.dTy, hTh, Option.getD_some, heTh])
      (.ClosureV ps b e)
    refine ⟨.fn hcd, Inox.Lowered.mkClo h (Inox.Lowered.fnParams As.length)
        (cd (.FunctionType As B') (.ClosureV ps b e)),
      ⟨_, Inox.Lowered.fnParams As.length,
        .mk hBh hbh, rfl, Inox.Lowered.fnParams_nodup _,
        Inox.Lowered.fnParams_length _⟩,
      _, by simp only [appGraph, hT, hU]; rfl, ?_⟩
    simp only [wrapF]
    rw [appFun_app_classN hO hTW hCC hjw
      (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 hxs0
        (fun T0 hT0 => argCase hgt (hTs T0 hT0))
        (args_vals hxa.2) hvr hvr0) hvr
      hxa.2
      (args_self hxa.2) ⟨hxs, _, rfl, hvr⟩ hv .fn fun _ hc => lowerR_clo hCC rfl hc]
    simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
  have clsR : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      ((fnRes L.fg U).isSome = true ∨
        ∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s = true) →
      ((∃ p ∈ L.ψ, p.2 = g') ∨ ∃ p ∈ L.gt, p.1 = g') →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' :=
    fun Ts U hTU hrc hS hTs hU hm => hU.elim (fun hU => clsF Ts U hTU hrc hS hTs hU hm)
      fun hU => cls Ts U hTU hrc hS hTs hU
  have hib : ∀ Ts : List Ty, (∀ T ∈ Ts, intOrBool T = true) → ∀ T ∈ Ts,
      argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo T = true := by
    intro Ts h T hT
    have := h T hT
    cases T <;> simp [intOrBool, argL] at this ⊢
  -- the applications whose results are function values that a function applies by their codes
  have clsC : ∀ Ts Ts1 U1 g0, T = .FunctionType Ts (.FunctionType Ts1 U1) →
      L.resCode g' = some g0 → L.appTy R g0 = some (.FunctionType Ts1 U1) →
      fnRes L.fg (.FunctionType Ts1 U1) = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      g' ∈ L.resGs →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts Ts1 U1 g0 hTU hrc hgT0 hnf hS hTs hm
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_some, Option.getD_some,
      Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    obtain ⟨hxs1, hxa⟩ := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
    obtain ⟨hr1, hrT⟩ := (funPlain_res hO hw (args_of_argT hxa)).answer hTW fuel v hv
    have hr1' : OfTy R.ctors R.sorts (.FunctionType Ts1 U1) v := hr1
    cases hr1' with
    | @fn _ _ ps b e =>
    have hcd : CodeTy O R L g0 (.ClosureV ps b e) :=
      codeTy_res hO hTW hT hwT (by simp [Link.resSrc, hrc])
        hm
        hxa hv hgT0 rfl ⟨rfl, hrT⟩ (apply_per_self hO hwS hxa hv)
    refine ⟨.code hcd, .IntV (cd (.FunctionType Ts1 U1) (.ClosureV ps b e)), ?_,
      appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts (.FunctionType Ts1 U1),
      appGraph_app hT hnf, ?_⟩
    · let ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g0)
        (T := .FunctionType Ts1 U1) (by simp [Link.dTy, hgT0]) (.ClosureV ps b e)
      exact vk_code_of hB0 hb0
    rw [appFun_app_classN hO hTW hCC hjw
      (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxs1 hxs0
        (fun T0 hT0 => argCase hgt (hTs T0 hT0))
        (args_vals hxa) hvr hvr0) hvr
      hxa
      (args_self hxa) ⟨hxs, _, rfl, hvr⟩ hv .fn fun _ hc => lowerR_clo hCC rfl hc]
    simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
  have clsTo : ∀ Ts U s, T = .FunctionType Ts U → L.resTo R r g' U s = true →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      L.ψ.find? (·.2 == g') = none → L.gt.lookup g' = none →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U s hTU hU hS hTs hf0 hgt0
    rcases resTo_spec hU with ⟨hrc, hU⟩ | ⟨g0, Ts1, U1, hrc, rfl, -, hnf, hgT0⟩
    · exact cls Ts U hTU hrc hS hTs ⟨_, hU⟩
    · have hl : L.wr.lookup g' = some g0 := by simpa [Link.resCode, hf0, hgt0] using hrc
      exact clsC Ts Ts1 U1 g0 hTU hrc hgT0 hnf hS hTs (mem_resGs.mpr (.inr (.inr (.inl
        (List.mem_map_of_mem (f := Prod.fst) (Inox.Lowered.mem_of_lookup hl))))))
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩ | ⟨hf0, hfr0, hgl⟩ |
    ⟨hf0, hfr0, hgt0, hwl⟩
  rotate_right
  · obtain ⟨Ts, U, hpT, hL, -⟩ := waCheck_spec (hwa _ (Inox.Lowered.mem_of_lookup hwl))
    obtain ⟨hS, hTs, hU⟩ := hL hna
    simp only at hpT
    subst hpT
    obtain ⟨s, hU⟩ := hU
    exact clsTo Ts U s rfl hU hS hTs hf0 hgt0
  rotate_right
  · obtain ⟨Ts, U, hpT, hL, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hgl))
    obtain ⟨hS, hTs, hU⟩ := hL hna
    simp only at hpT
    subst hpT
    exact clsR Ts U rfl (by simp [Link.resCode, hf0, hgl]) hS (fun T h => (hTs T h).imp id .inl) hU
      (.inr ⟨_, Inox.Lowered.mem_of_lookup hgl, rfl⟩)
  · obtain ⟨Ts, U, hxT, hgT, -, -, -, hL⟩ :=
      appCheckL_spec (hψ _ (List.mem_of_find?_eq_some hf))
    obtain ⟨hS, hTs, -, hU⟩ := hL hna
    rw [hx] at hxT
    cases hxT
    cases hrc : L.resCode g' with
    | none =>
      exact clsR Ts U rfl hrc hS hTs (hU hrc)
        (.inl ⟨_, List.mem_of_find?_eq_some hf, by simp⟩)
    | some g0 =>
      obtain ⟨Tsc, Uc, hxc, -, -, -, -, -, -, hsig⟩ :=
        appCheck_spec (appCheckL_res (hψ _ (List.mem_of_find?_eq_some hf)) hrc)
      rw [hx] at hxc
      cases hxc
      have hsig' := hsig.resolve_right fun h => by
        rw [hrc] at h; exact absurd h.2.1 (by simp)
      obtain ⟨s, -, -, -, hUc, -⟩ := hsig'
      obtain ⟨-, ⟨Ts1, U1, rfl⟩, hnf, hgT0⟩ := hUc g0 hrc
      exact clsC Ts Ts1 U1 g0 rfl hrc hgT0 hnf hS hTs
        (mem_resGs.mpr (.inl (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩)))
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc1, hS, -, -, -, -, s0, -, -, hU, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    have hgt0 : L.gt.lookup g' = none := by
      cases hg0 : L.gt.lookup g' with
      | none => rfl
      | some T1 =>
        obtain ⟨-, -, -, -, -, -, hgψr, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hg0))
        exact absurd (by simp) (hgψr _ (List.mem_of_find?_eq_some hf))
    exact clsTo Ts1 U1 _ rfl hU hS (fun T h => (hc1 T h).imp id .inr) hf0 hgt0

/-- `app_link_sem` for the applications of the evaluator of the proofs. -/
theorem app_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    {CT : DCodes} (hCT : CT = linkCT O cd R L)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, codesAt CT g' (codesT O R.program cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' CT → ∀ fuel v,
          fapply noGraph O R.program fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
              appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' :=
  fun g' ks k hk w hw j B hjC hbj xs xs' hxs hvr fuel v hv =>
    app_link_sem hO hTW hCC hCT hdm hψ hψr hgt hwa hK hDE g' ks k hk w hw j B hjC hbj xs xs' hxs hvr
      fuel v (Inox.Truth.fapply_sound_guarded hO hTW hv)

/-- The types of the function values whose applications call a function of the link are those of
functions of parameters whose values the link lowers. -/
theorem appTy_args {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    {g : Id} {T : Ty} (hna : L.na.contains g = false) (hT : L.appTy R g = some T) :
    ∃ Ts U, T = .FunctionType Ts U ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      ∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true := by
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩ | ⟨hf0, hfr0, hgl⟩ |
    ⟨hf0, hfr0, -, hwl⟩
  · obtain ⟨Ts, U, hxT, hgT, -, -, -, hL⟩ :=
      appCheckL_spec (hψ _ (List.mem_of_find?_eq_some hf))
    obtain ⟨hS, hTs, -⟩ := hL hna
    rw [hx] at hxT
    cases hxT
    exact ⟨Ts, U, rfl, hS, hTs⟩
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc1, hS, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    exact ⟨Ts1, U1, rfl, hS, fun T h => (hc1 T h).imp id .inr⟩
  · obtain ⟨Ts, U, hpT, hL, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hgl))
    obtain ⟨hS, hTs, -⟩ := hL hna
    exact ⟨Ts, U, hpT, hS, fun T h => (hTs T h).imp id .inl⟩
  · obtain ⟨Ts, U, hpT, hL, -⟩ := waCheck_spec (hwa _ (Inox.Lowered.mem_of_lookup hwl))
    obtain ⟨hS, hTs, -⟩ := hL hna
    exact ⟨Ts, U, hpT, hS, hTs⟩

/-- An application of the closure of an interpretation to arguments that its parameters don't
bind gets stuck. -/
theorem fapply_interp_stuck {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} (hpos : ¬ fuel ≤ 0) (hbs : bind_all ps vs = .Stuck) :
    fapply noGraph O P fuel (interpClosure T ps b) vs = .Stuck := by
  simp only [interpClosure]
  rw [fapplyA]
  simp only [hpos, dite_false, param_ids_interpParams, hbs]

omit [FunTyping] in
/-- A value of a kind that tells its type (`kindVTy`) is of that type. -/
theorem tcv_of_has {O : Oracle} {R : InputRead} {L : Link}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {v : Value} (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ T, kindVTy R L k = some T → TCV O R.program (erase T) v) ∧
    ∀ ks, k = .tuple ks → ∃ vs, v = .TupleV vs ∧ ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
      if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none) ks =
        some Ts → TCVL O R.program (erase_all Ts) vs := by
  have hfn : ∀ g v T, CodeTy O R L g v → L.appTy R g = some T → TCV O R.program (erase T) v := by
    intro g v T ⟨T', hT', hf, _⟩ hT
    rw [hT] at hT'
    cases hT'
    exact hf.2
  have h0 := h
  induction h with
  | tupleNil =>
    have hn : TCVL O R.program (erase_all []) [] := .nil
    refine ⟨fun T hT => ?_, fun ks hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, kindVTysOf, Option.map_some, Option.some.injEq] at hT
      subst hT
      exact .tuple hn
    · cases hk
      exact ⟨[], rfl, fun Ts hTs => by
        simp only [kindVTysOf, Option.some.injEq] at hTs; subst hTs; exact hn⟩
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have hc : ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
        if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none)
          (k :: ks) = some Ts → TCVL O R.program (erase_all Ts) (v :: vs) := by
      intro Ts hTs
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      obtain ⟨vs', he, h2⟩ := (ihr hr).2 ks rfl
      cases he
      rw [erase_all_cons]
      exact .cons ((ih1 hv).1 T hT) (h2 Us hUs)
    refine ⟨fun T hT => ?_, fun ks' hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨Ts, hTs, rfl⟩ := hT
      exact .tuple (hc Ts hTs)
    · cases hk
      exact ⟨_, rfl, hc⟩
  | @data s c tps ks vs hc h ih =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    split at hT
    · next hs =>
      cases hT
      obtain ⟨_, _, hnm, htps, -⟩ := link_kinds_inv hc
      have hs' : s ∈ L.plainSorts R := by
        simp only [plainField, Bool.and_eq_true, List.contains_iff_mem, Link.ins, ← htps, hnm] at hs
        exact hs.1.1
      exact (argL_tcv (P := R.program) (τ := []) (ds := {}) (fo := fun _ => false) richIn_none hS (by simp) _
        (by simpa only [plainField, argL, Bool.false_and, Bool.or_false] using hs)
        ((ofTy_of_has hS h0).1 s rfl hs')).1
    · cases hT
  | code hcd =>
    exact ⟨fun T hT => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | fn hcd =>
    exact ⟨fun T hT => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | bv hx | sbv hx =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    cases hT
    refine .base ?_
    simp [erase, baseV, value_in_range, hx, pow2_eq (Int.le_of_lt hx.1)]
  | str hx =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    cases hT
    exact .base (by simp [erase, baseV, value_in_range, valid_chars_of_bound hx])
  | @fp e s x hx hc =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    split at hT
    · next hes =>
      cases hT
      have : (0 : Int) ≤ e + s := by omega
      exact .base (by simp [erase, baseV, value_in_range, fp_bits_ok, fp_format, hx, hc, hes, pow2_eq this])
    · cases hT
  | _ =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    first
    | (simp [kindVTy, kindVTyOf] at hT; done)
    | cases hT; exact .base (by simp_all [erase, baseV, value_in_range])

omit [FunTyping] in
/-- A value of a kind that tells its type is one that the classes speak of, where the relation of the
classes speaks of the type. -/
theorem val_of_has {O : Oracle} {R : InputRead} {L : Link}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {v : Value} (h : Has (L.sig R).kinds (CodeTy O R L) k v) (on : ByResults.on) :
    (∀ T, kindVTy R L k = some T → perTy R.program (erase T) = true → PerS O R.program (erase T) v v) ∧
    ∀ ks, k = .tuple ks → ∃ vs, v = .TupleV vs ∧ ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
      if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none) ks =
        some Ts → perTys R.program (erase_all Ts) = true →
          PerL (fnSpec O R.program) (erase_all Ts) vs vs := by
  have hfn : ∀ g v T, CodeTy O R L g v → L.appTy R g = some T → PerS O R.program (erase T) v v := by
    intro g v T ⟨T', hT', _, _, hs⟩ hT
    rw [hT] at hT'
    cases hT'
    exact hs on
  have h0 := h
  induction h with
  | tupleNil =>
    have hn : PerL (fnSpec O R.program) (erase_all []) [] [] := by simp only [erase_all, PerL]
    refine ⟨fun T hT _ => ?_, fun ks hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, kindVTysOf, Option.map_some, Option.some.injEq] at hT
      subst hT
      simp only [erase]
      exact perT_tuple.2 ⟨_, _, rfl, rfl, hn⟩
    · cases hk
      exact ⟨[], rfl, fun Ts hTs _ => by
        simp only [kindVTysOf, Option.some.injEq] at hTs; subst hTs; exact hn⟩
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have hc : ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
        if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none)
          (k :: ks) = some Ts → perTys R.program (erase_all Ts) = true →
            PerL (fnSpec O R.program) (erase_all Ts) (v :: vs) (v :: vs) := by
      intro Ts hTs hp
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      obtain ⟨vs', he, h2⟩ := (ihr hr).2 ks rfl
      cases he
      rw [erase_all_cons] at hp ⊢
      simp only [perTys, Bool.and_eq_true] at hp
      simp only [PerL]
      exact ⟨(ih1 hv).1 T hT hp.1, h2 Us hUs hp.2⟩
    refine ⟨fun T hT hp => ?_, fun ks' hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨Ts, hTs, rfl⟩ := hT
      simp only [erase, perTy] at hp
      simp only [erase]
      exact perT_tuple.2 ⟨_, _, rfl, rfl, hc Ts hTs hp⟩
    · cases hk
      exact ⟨_, rfl, hc⟩
  | code hcd =>
    exact ⟨fun T hT _ => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | fn hcd =>
    exact ⟨fun T hT _ => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | @data s c tps ks vs hc _ _ =>
    refine ⟨fun T hT hp => ?_, fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    split at hT
    · next hs =>
      cases hT
      obtain ⟨_, _, hnm, htps, -⟩ := link_kinds_inv hc
      have hs' : s ∈ L.plainSorts R := by
        simp only [plainField, Bool.and_eq_true, List.contains_iff_mem, Link.ins, ← htps, hnm] at hs
        exact hs.1.1
      have ht := argL_tcv (O := O) (P := R.program) (τ := []) (ds := {}) (fo := fun _ => false) richIn_none
        hS (by simp) _ (by simpa only [plainField, argL, Bool.false_and, Bool.or_false] using hs)
        ((ofTy_of_has hS h0).1 s rfl hs')
      exact perS_foV _ _ _ (Nat.lt_succ_self _) ht.2 hp ht.1
    · cases hT
  | _ =>
    refine ⟨fun T hT hp => perT_self_fo ?_ ((tcv_of_has hS h0).1 T hT), fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    first
    | (simp at hT; done)
    | (cases hT; simpa only [erase, perTy, FoTy] using hp)
    | (split at hT <;> first | (cases hT; done) | (cases hT; simpa only [erase, perTy, FoTy] using hp))

/-- The variables of `opCtx` have values. -/
theorem opCtx_lookup {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr} {x : Id} {T : Ty}
    (hT : ibVarTy (opCtx R L Γ Δ e) x = some T) : ∃ a, lookup_var vars x = .Ok a := by
  obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
  simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff] at hp
  obtain ⟨y, -, U, hU, rfl⟩ := hp
  cases hk : (Γ y).bind fun p => kindVTy R L p.2 with
  | none =>
    rw [hk] at hU
    obtain ⟨T, hT, -⟩ := Option.map_eq_some_iff.mp (show (Δ y).map erase = some U from hU)
    exact (hΔ y T hT).imp fun _ h => h.1
  | some V =>
    obtain ⟨⟨z, k⟩, hΓ, -⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨u, hu, -⟩ := hE _ _ _ hΓ
    exact ⟨u, by simpa only [env_vars] using hu⟩

/-- The variables of an operand are bound to values. -/
theorem opCtx_bound {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr}
    (h : ∀ x ∈ fvE e, (ibVarTy (opCtx R L Γ Δ e) x).isSome = true) :
    CtxBound (opCtx R L Γ Δ e) vars e := by
  refine fun x hx => ⟨fun hs => ?_, fun _ => h x (fvE_sound _ hx)⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
  exact opCtx_lookup hE hΔ hT

/-- The variables of an operand have values of `TCV` at the types of `opCtx`. -/
theorem opCtx_val {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) (e : Expr) :
    CtxV O R.program (opCtx R L Γ Δ e) vars := by
  intro x T a hx ha
  have hm : (x, T) ∈ opCtx R L Γ Δ e := by
    revert hx
    generalize opCtx R L Γ Δ e = l
    intro hx
    induction l with
    | nil => simp [ibVarTy] at hx
    | cons p l ih =>
      obtain ⟨y, U⟩ := p
      simp only [ibVarTy] at hx
      split at hx
      · next hxy => cases hx; subst hxy; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨y, -, U, hU, rfl, rfl⟩ := hm
  cases hk : (Γ y).bind fun p => kindVTy R L p.2 with
  | none =>
    rw [hk] at hU
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp (show (Δ y).map erase = some U from hU)
    rw [erase_erase]
    obtain ⟨u, hu, ht⟩ := hΔ y T hT
    rw [ha] at hu
    cases hu
    exact ht
  | some V =>
    rw [hk] at hU
    obtain rfl : V = U := Option.some.inj hU
    obtain ⟨⟨z, k⟩, hΓ, hU⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨u, hu, hH, -⟩ := hE _ _ _ hΓ
    simp only [env_vars] at hu
    rw [ha] at hu
    cases hu
    exact (tcv_of_has (plainSorts_ok L R) hH).1 _ hU

/-- The type of `opCtx` for a variable is that of its kind, where this tells one. -/
theorem opCtx_kind {R : InputRead} {L : Link} {Γ : Id → Option (Expr × LK)} {Δ : Id → Option Ty}
    {e : Expr} {x : Id} {T V : Ty} (hx : ibVarTy (opCtx R L Γ Δ e) x = some T)
    (hV : ((Γ x).bind fun p => kindVTy R L p.2) = some V) : T = V := by
  have hp := ibVarTy_pair hx
  simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hp
  obtain ⟨y, -, U, hU, rfl, rfl⟩ := hp
  rw [hV] at hU
  exact (Option.some.inj hU).symm

/-- The variables of an operand of `opSame` have values of one class each. -/
theorem opCtx_same {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr} (h : opSame R L Γ Δ e = true) :
    EnvSame O R.program (opCtx R L Γ Δ e) vars vars := by
  intro x T hx
  have hm : x ∈ fvE e := by
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hx
    simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨y, hy, U, -, rfl⟩ := hp
    exact List.mem_eraseDups.mp hy
  simp only [opSame, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1.1 x hm
  simp only [hx, Option.any_some, Bool.or_eq_true, Bool.and_eq_true] at h1
  obtain ⟨a, ha⟩ := opCtx_lookup hE hΔ hx
  refine .inl ⟨a, a, ha, ha, .step (cstep_self (CVal.selfT ?_))⟩
  have ht := opCtx_val hE hΔ e x T a hx ha
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact val_fo (P := R.program) (T := erase T) h1 ht
  · refine ⟨ht, fun on => ?_⟩
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨⟨z, k⟩, hΓ, hU⟩ := Option.bind_eq_some_iff.mp hV
    obtain ⟨u, hu, hH, -⟩ := hE _ _ _ hΓ
    simp only [env_vars] at hu
    rw [ha] at hu
    cases hu
    obtain rfl : T = V := opCtx_kind hx hV
    exact (val_of_has (plainSorts_ok L R) hH on).1 _ hU ((perTy_defs _).trans h2)

omit [FunTyping] in
/-- The closures that are values of an expression of `closShape` are those of its variables. -/
theorem closShape_clo {G : Graph} {O : Oracle} {P : Program} {A : Asm} {env' : Env} {ok : Id → Bool}
    {Q : Value → Prop} (hok : ∀ y v, ok y = true → lookup_var (env_vars env') y = .Ok v → Q v) :
    ∀ {e : Expr} {m : Int} {v : Value}, closShape ok e = true → fevalA A G O P m env' e = .Ok v →
      Q v := by
  intro e
  induction e using closShape.induct with
  | case1 y => intro m v h hv; rw [fevalA] at hv; exact hok y v h hv
  | case2 c a b iha ihb =>
    intro m v h hv
    simp only [closShape, Bool.and_eq_true] at h
    rw [fevalA] at hv
    split at hv
    · split at hv
      · exact iha h.1 hv
      · exact ihb h.2 hv
    · cases hv
    · cases hv
  | case3 p a iha =>
    intro m v h hv
    simp only [closShape] at h
    rw [fevalA] at hv
    split at hv
    · split at hv
      · exact iha h hv
      · cases hv
    · cases hv
    · cases hv
  | case4 e h1 h2 h3 => intro m v h; simp [closShape] at h

/-- The code of the closure of the type of the dispatcher `g`, at the kind of its codes, is the code
of its class at that type, where the query quantifies over no function values of the type. -/
theorem code_chain {O : Oracle} {R : InputRead} {L : Link} {g : Id} {k : LK}
    (hg : kindTy R L k = L.dTy R g) (hq : L.jfTy (erase (kindTy R L k)) = false) {ps : List Param} {b : Expr} {e : Env} {j : Int}
    (hr : Own.CodeR (codesAt (linkCT O (linkCd O R.program) R L) g (codesT O R.program (linkCd O R.program)))
      (.ClosureV ps b e) (.IntV j)) :
    j = chainCodeT O R.program (erase (kindTy R L k)) (.ClosureV ps b e) := by
  cases hr with
  | mk hj hb =>
    obtain ⟨T, hT, rfl⟩ := linkCT_ct_cd (codesAt_inv hj hb).2 (hg ▸ hq)
    rw [hg, ← hT]
    rfl

/-- A function value of the type of the dispatcher `g`, a type of `extTy`, is related by `RelK` to
what it is lowered to at the kind of the codes of `g`. -/
theorem relK_of_vk {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g : Id} {v v' : Value}
    (hext : extTy R.program (erase (kindTy R L (.code g))) = true)
    (hq : L.jfTy (erase (kindTy R L (.code g))) = false)
    (hR : ByResults.on → ResTold O R.program)
    (harr : isArrow (kindTy R L (.code g)) = true) (hfp : CVal O R.program (erase (kindTy R L (.code g))) v)
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L)) :
    RelK O R.program (kindTy R L) (.code g) v v' := by
  refine ⟨?_, (relK_of_funPlain (L := L) (k := .code g) hO hTW hR rfl hext ⟨harr, hfp.1⟩ hfp).2⟩
  obtain ⟨ps, b, e, rfl⟩ := funPlain_closure (O := O) (R := R) ⟨harr, hfp.1⟩
  obtain ⟨_, _, _, j, _, -, rfl, -⟩ := vk_code_clo hvk
  rw [← code_chain (k := .code g) (by simp [kindTy, Link.dTy]) hq hvk]
  rfl

/-- How the link relates the operands of extensional equalities that aren't function values to
their values in the query: as the ordinary lowering, at a kind and a type of `xOk`. -/
def XRel (O : Oracle) (R : InputRead) (L : Link) (k : LK) (v v' : Value) : Prop :=
  ∃ U, xTy R L k = some U ∧ xOk R L k (erase U) = true ∧ CVal O R.program (erase U) v ∧
    Has (L.sig R).kinds (CodeTy O R L) k v ∧
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L)

/-- Function values of a type of `xFn` are extensionally equal exactly when their codes are equal. -/
theorem xFn_ext {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {g : Id} {U : Ty} {v w v' w' : Value}
    (hR : ByResults.on → ResTold O R.program) (hg : xFn R L g U = true)
    (tv : CVal O R.program U v) (tw : CVal O R.program U w)
    (rv : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L))
    (rw' : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) w w'
      (linkCT O (linkCd O R.program) R L)) :
    ∃ i j : Int, v' = .IntV i ∧ w' = .IntV j ∧ (O.ext_equal R.program v w = true ↔ i = j) := by
  simp only [xFn, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨harr, hext⟩, hq⟩, hT⟩ := hg
  replace hq : L.jfTy (erase (kindTy R L (.code g))) = false := by simpa using hq
  obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hT
  have h1 := relK_of_vk hO hTW hext hq hR harr tv rv
  have h2 := relK_of_vk hO hTW hext hq hR harr tw rw'
  obtain ⟨-, i, rfl⟩ := relK_code_closure h1
  obtain ⟨-, j, rfl⟩ := relK_code_closure h2
  exact ⟨i, j, rfl, rfl, relK_code_eq hO hTW hEC hE h1 h2⟩

/-- Values related by `XRel` are extensionally equal exactly when their values in the query are
equal. -/
theorem extX_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) (L.sig R).eqSorts (L.sig R).clSorts) :
    ExtX O R.program Pq (XRel O R L) := by
  rintro k v w v' w' m ⟨U, hU, hx, tv, hv, rv⟩ ⟨U', hU', -, tw, hw, rw'⟩
  rw [hU] at hU'
  cases hU'
  exact xk_ext hO hEC (E := (L.sig R).eqSorts) hC.eqKinds.1 (fun _ _ _ h => xDt_ok h)
      (fun _ _ _ _ => by rw [codesT_plain]) (fun c d tps tps' c' => hC.ctorInj c tps d tps' c') hC.noEq
    (fun k hk => eq_kept hO hKp (eqLK_mono hC.eqCl hk))
    (fun _ _ _ _ _ _ => xFn_ext hO hTW hEC hE hR) _ k _ v w v' w' m (Nat.lt_succ_self _) hx tv tw hv hw rv rw'

/-- The query finds what values are lowered to in what sets of them are lowered to where they are
extensionally equal to an element, and the inclusions of these sets alike. -/
theorem extS_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) (L.sig R).eqSorts (L.sig R).clSorts) :
    ExtS O R.program Pq (RelO O R.program (kindTy R L) (XRel O R L)) := by
  have hEq : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).eqSorts k = true → ∀ {m : Int}
      {a a' b b' : Value} {r : Bool}, VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) k a a' (linkCT O (linkCd O R.program) R L) →
      VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k b b'
        (linkCT O (linkCd O R.program) R L) → O.value_eq R.program m a b = .Ok r →
      O.value_eq Pq m a' b' = .Ok r := fun k hk =>
    eq_kept hO hKp (eqLK_mono hC.eqCl hk)
  -- a set of an operand, its elements, and what they are lowered to
  have hset : ∀ {k : LK} {A : Ty} {xs : List Value} {s' : Value},
      RelO O R.program (kindTy R L) (XRel O R L) (.mset none k) (.SetV A xs) s' →
      ∃ U A' xs', xTy R L k = some U ∧ s' = .SetV A' xs' ∧
        xOk R L (.mset none k) (.SetType (erase U)) = true ∧
        (∀ x ∈ xs, CVal O R.program (erase U) x ∧ Has (L.sig R).kinds (CodeTy O R L) k x) ∧
        Pm (fun x x' => VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k x x'
          (linkCT O (linkCd O R.program) R L)) xs xs' := by
    intro k A xs s' h
    obtain ⟨U0, hU, hx, tv, hv, rv⟩ := relO_x h rfl
    simp only [xTy, xTyOf, Option.map_eq_some_iff] at hU
    obtain ⟨U, hU, rfl⟩ := hU
    simp only [erase] at hx tv
    obtain ⟨_, _, he, tx, -⟩ := val_set tv
    cases he
    cases s' <;> simp only [VK] at rv
    cases hv with
    | mset hv _ _ => exact ⟨U, _, _, hU, rfl, hx, fun x hm => ⟨tx x hm, hv x hm⟩, rv⟩
  have hel : ∀ {k : LK} {U : Ty} {v w v' w' : Value} {m : Int},
      xOk R L (.mset none k) (.SetType (erase U)) = true →
      CVal O R.program (erase U) v → CVal O R.program (erase U) w →
      Has (L.sig R).kinds (CodeTy O R L) k v → Has (L.sig R).kinds (CodeTy O R L) k w →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w w' (linkCT O (linkCd O R.program) R L) →
      O.value_eq Pq m w' v' = .Ok (O.ext_equal R.program v w) := fun hx tv tw hv hw rv rw' =>
    (xk_ext_elem hO hEC hC.eqKinds.1 (fun _ _ _ h => xDt_ok h)
      (fun _ _ _ _ => by rw [codesT_plain]) (fun c d tps tps' c' => hC.ctorInj c tps d tps' c') hC.noEq hEq
      (fun g U v w v' w' => xFn_ext hO hTW hEC hE hR) hx tv tw hv hw rv rw').2.1
  constructor
  · intro k v v' A ys s' m hv hs
    obtain ⟨U, A', ys', hU, rfl, hx, hys, hy⟩ := hset hs
    refine ⟨A', ys', rfl, contains_ext hO hy fun y hym y' ry => ?_⟩
    obtain ⟨ty, hy'⟩ := hys y hym
    rcases hv with ⟨hk, hv⟩ | ⟨hk, U', hU', -, tv, hv, rv⟩
    · -- a function value, by the codes of its type
      cases k <;> simp only [fnKind, Bool.false_eq_true] at hk
      case fn => simp [xOk, xk, eqLK, clK] at hx
      case code g =>
        have hcl : contains_function y = true := by
          obtain ⟨_, _, _, _, _, rfl, -⟩ := vk_code_clo ry; rfl
        have hg : xFn R L g (erase U) = true := by
          simp only [xOk, xk, Bool.or_eq_true, Bool.and_eq_true] at hx
          refine hx.resolve_right fun h => ?_
          have := fo_no_closure (cs := R.ctors) (ss := R.sorts) (T := erase U)
            (by simpa only [foTy] using h.2) (tcv_valTy ty.1)
          rw [this] at hcl; cases hcl
        simp only [xFn, Bool.and_eq_true] at hg
        obtain ⟨⟨⟨harr, hext⟩, hqf⟩, hT⟩ := hg
        have hT := Inox.Lowered.tyEq_eq _ _ _ hT
        have h2 := relK_of_vk hO hTW hext (by simpa using hqf) hR harr (hT ▸ ty) ry
        obtain ⟨-, i, rfl⟩ := relK_code_closure hv
        obtain ⟨-, j, rfl⟩ := relK_code_closure h2
        have := relK_code_eq hO hTW hEC hE hv h2
        rw [hO.value_eq]
        simp only [Result.Ok.injEq, Value.IntV.injEq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact eq_comm.trans this.symm
    · rw [hU] at hU'; cases hU'
      exact hel hx tv ty hv hy' rv ry
  · intro k A xs s' B ys t' m h1 h2
    obtain ⟨U, A', xs', hU, rfl, hx, hxs, hx'⟩ := hset h1
    obtain ⟨U', B', ys', hU', rfl, -, hys, hy'⟩ := hset h2
    rw [hU] at hU'; cases hU'
    exact ⟨A', xs', B', ys', rfl, rfl, subset_ext hO hx' hy' fun x hxm y hym x' y' rx ry =>
      hel hx (hxs x hxm).1 (hys y hym).1 (hxs x hxm).2 (hys y hym).2 rx ry⟩

/-- The value of an expression of `opTyped` is of the type, and its closures are type checked. -/
theorem opTyped_tcv {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {L : Link} {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars)
    {a : Expr} {U : Ty} (h : opTyped R L Γ Δ a U = true) {f : Int} {v : Value}
    (hv : feval noGraph O R.program f (.Env [] vars) a = .Ok v) : CVal O R.program (erase U) v := by
  simp only [opTyped, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hfv, hs⟩, h⟩ := h
  split at h
  rotate_left
  · cases h
  next T hT =>
  have he : T = erase U := (ebeq_iff_r (erase_erase _)).mp h
  have hGT := gtOk_of_instances_ok (lamGt_ok R a)
  have h0 := Inox.Truth.feval_sound_guarded hO hTW hv
  have hv' := h0
  rw [← Inox.Semantics.eval_with_answer] at hv'
  have ht := eval_with_tcv hO O.answer hGT hT
    (opCtx_val hE hΔ a) (opCtx_bound hE hΔ hfv) (tys := []) tyAgree_nil hv'
  rw [he, erase_erase] at ht
  refine ⟨ht, fun on => ?_⟩
  have hs : opSame R L Γ Δ a = true := by simpa [on] using hs
  have hB : CtxBound (opCtx R L Γ Δ a) vars (.Lambda [] a) := fun x hx =>
    opCtx_bound hE hΔ hfv x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hE' := opCtx_same hE hΔ hs
  simp only [opSame, Bool.and_eq_true] at hs
  replace hs := (⟨hs.1, (sameB_defs _ _).trans hs.2⟩ : _ ∧ sameB R.program _ _ _ = true)
  obtain ⟨_, _, _, hc⟩ := (evalSame_of_check on hO hTW ((hR on).adm _) hGT hT hs.2).nil hGT hT
    hB hB hE' h0
  rw [he, erase_erase] at hc
  exact (csame_val hc).1.2 on

/-- The operands of `fkE` have, in the query, the values that `RelO` relates to their values: the
codes of function values at the type of their kind, and at the other kinds the values that they are
lowered to (`XRel`). The closures of the query that `fnVarOk` names have the parameters `fnParams`
(`hCan`), and the ordinary lowering is sound (`hLow`). -/
theorem fkE_rel {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {L : Link} {all : Bool} {D : List Data} {Sq : List Sig}
    {Γt : List (Id × Ty)} {G : Graph} {Pq : Program} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env}
    (hCan : ∀ y v, fnVarOk R L Γt y = true → lookup_var (env_vars env') y = .Ok v →
      ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length)
    (hσ : ∀ e' m v, 1 ≤ m → feval G O Pq m env' (lamSubW L all e') = .Ok v →
      feval G O Pq m env' e' = .Ok v)
    {a a' : Expr} {k : LK} {f : Int}
    (hLow : ∀ v, feval noGraph O R.program f (.Env [] vars) a = .Ok v →
      lowersCheck (L.sig R) 1000 Γ a (lamSubW L all a') k = true →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧ ∃ v',
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) ∧
        ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' (lamSubW L all a') = .Ok v')
    (hE : EnvOk G O Pq (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (L.sig R).kinds (CodeTy O R L) B Γ
      (.Env [] vars) env' (linkCT O (linkCd O R.program) R L))
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars)
    (hk : fkE (L.sig R) R L all D Sq Γt Γ Δ a a' k = true) {v : Value}
    (hv : feval noGraph O R.program f (.Env [] vars) a = .Ok v) :
    ∃ v', RelO O R.program (kindTy R L) (XRel O R L) k v v' ∧
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' a' = .Ok v' := by
  simp only [fkE, Bool.and_eq_true] at hk
  obtain ⟨hk, hlc⟩ := hk
  obtain ⟨hh, v', hvk, B', hB'⟩ := hLow v hv hlc
  have hev : ∀ m, max B' 1 ≤ m → feval G O Pq m env' a' = .Ok v' := fun m hm =>
    hσ _ _ _ (le_trans (le_max_right _ _) hm) (hB' m (le_trans (le_max_left _ _) hm))
  refine ⟨v', ?_, _, hev⟩
  split at hk
  · next g n =>
    simp only [Bool.and_eq_true, fkE.fnTyOk] at hk
    obtain ⟨⟨-, hsh⟩, ⟨⟨harr, hext⟩, hqf⟩, hty⟩ := hk
    have hfp := opTyped_tcv hO hTW hR hE hΔ hty hv
    refine .inl ⟨rfl, ?_, (relK_of_funPlain (L := L) (k := .fn g n) hO hTW (fun on => (hR on).told)
      rfl hext ⟨harr, hfp.1⟩ hfp).2⟩
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure (O := O) (R := R) ⟨harr, hfp.1⟩
    obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hvk
    have hq : qs = fnParams qs.length :=
      closShape_clo (G := G) (Q := fun v => ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length)
        hCan hsh (hev _ (le_refl _)) g qs j rfl
    rw [← code_chain (k := .fn g n) (by simp [kindTy, Link.dTy]) (by simpa using hqf) hr]
    have : qs.length = n := by rw [← hlen, Inox.Simplified.param_ids_length]
    rw [hq, this]
    rfl
  · next g =>
    simp only [Bool.and_eq_true, fkE.fnTyOk] at hk
    exact .inl ⟨rfl, relK_of_vk hO hTW hk.1.1.2 (by simpa using hk.1.2) (fun on => (hR on).told) hk.1.1.1
      (opTyped_tcv hO hTW hR hE hΔ hk.2 hv) hvk⟩
  · next h1 h2 =>
    simp only [Bool.and_eq_true, Option.any_eq_true] at hk
    obtain ⟨-, U, hU, hx, hty⟩ := hk
    refine .inr ⟨?_, U, hU, hx, opTyped_tcv hO hTW hR hE hΔ hty hv, hh, hvk⟩
    cases k <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-- Where the function that the applications of the function values of a code call has a value of
the code and of the lowerings of arguments, the application has one: it is of one class with that
of the value that the function reads. -/
theorem app_link_ex {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hCC : ClassCd O R.program cd) (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    {g : Id} {ks : List LK} {k : LK} (hk : (L.sig R).apps g = some (ks, k)) {w : Value}
    (hw : CodeTy O R L g w) {j : Int} {B : Value → Prop}
    (hjC : codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B) (hbj : B w) {xs xs' : List Value}
    (hxs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs))
    (hvr : VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L)) :
    ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
      (∀ ys ys', canonDs ys = canonDs ys' → gg ys = gg ys') ∧
      (∀ q, gg (.IntV j :: xs') = .Ok q → ∃ n v, apply O R.program true n w xs = .Ok v) ∧
      ((∀ n v, apply O R.program true n w xs ≠ .Ok v) → gg (.IntV j :: xs') = .Stuck) := by
  obtain ⟨T, hT, hwP, -, hwS⟩ := hw
  obtain ⟨hna, hk'⟩ := sig_apps_inv hk
  obtain ⟨Ts, U, rfl, hS, hTs⟩ := appTy_args hψ hψr hgt hwa hna hT
  have hks : ks = Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) := by
    simp only [hT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hk'
    exact hk'.1.symm
  subst hks
  suffices h : ∀ q, appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs
      L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts U
      (.IntV j :: xs') = .Ok q → ∃ n v, apply O R.program true n w xs = .Ok v from
    ⟨_, by simp only [appGraph, hT]; rfl, fun _ _ h => wrapF_congr (appFun_congr_canonD argsRel_argsW h),
      fun q hq => (wrapF_ok hq).elim h,
      fun hn => wrapF_stuck (appFun_stuck fun q hq => (h q hq).elim fun n h => h.elim (hn n))⟩
  intro q hq
  obtain ⟨hC, -⟩ := hCC
  obtain ⟨w0, r0, xs0, hb0, hvr0, hxs0, ⟨n0, ha0⟩, -⟩ := appFun_okA hq
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hxa := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
  have hargs := csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 hxs0
    (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_vals hxa.2) hvr hvr0
  -- the two function values are of one class
  have hf := hb0.typed.csame hC
    ⟨by simpa only [Link.dTy, hT, Option.getD_some] using codeOf_codesAt hjC hbj, hwP.2, hwS⟩
  simp only [erase] at hf
  obtain ⟨m, b, hb, -⟩ := csame_apply hO hTW hf hargs ha0
  exact ⟨m, b, hb⟩

/-- Under partial functions, the applications of the graph of the link get stuck where the
function values that they answer do (`app_link_ex`). -/
theorem app_link_stuck {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w → ∀ j B,
      codesAt (linkCT O cd R L) g' (codesT O R.program cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs) →
        VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L) → ∀ fuel,
          fapply noGraph O R.program fuel w xs = .Stuck →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧
              gg (.IntV j :: xs') = .Stuck := by
  intro g' ks k hk w hcw j B hjC hbj xs xs' hxs hvr fuel hst
  obtain ⟨gg, hgg, -, -, hs⟩ := app_link_ex hO hCC hTW hψ hψr hgt hwa hK hk hcw hjC hbj hxs hvr
  exact ⟨gg, hgg, hs (Inox.Truth.fapply_stuck_no_apply hO hTW hst)⟩

/-- The applications of the code of an interpretation that there isn't (`stuckV`) get stuck. -/
theorem appGraph_stuckV {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hC : ClassCodes O R.program cd) {L : Link} [PerLink O R L] {C : Codes}
    {D : List Data} {g : Id} {Ts : List Ty}
    {U T : Ty} (hT : L.appTy R g = some (.FunctionType Ts U)) (he : erase T = erase (L.dTy R g))
    (off : ByResults.on → L.qfTy (erase T) = false) (xs : List Value) : ∃ gg, appGraph cd O R L C D g = some gg ∧
      gg (.IntV (cd T (stuckV R.ctors R.sorts (erase T))) :: xs) = .Stuck := by
  refine ⟨_, by simp only [appGraph, hT]; rfl, wrapF_stuck (appFun_stuck fun q hq => ?_)⟩
  obtain ⟨w, r, xs0, hw, -, -, ⟨n, ha⟩, -, -, hS, -⟩ := appFun_okA hq
  have hE : erase T = erase (.FunctionType Ts U) := by rw [he, Link.dTy, hT, Option.getD_some]
  have hf := PerLink.full (O := O) (R := R) (L := L) (erase T) (erase_erase T)
  refine typedCodeAt_stuckV hO hTW hC hE (fun on => hE ▸ ⟨fun h => ?_, ?_⟩)
    (fun h => hE ▸ (hf (hE ▸ h)).2.1) (by simp only [erase]; rfl) hw (trl_of_forall hS) n r ha
  · simp only [linkCT] at h
    have := PerLink.jq (O := O) (R := R) _ h
    rw [off on] at this
    cases this
  · refine Bool.eq_false_iff.mpr fun h => ?_
    have := (hf h).2.2 on
    rw [off on] at this
    cases this

/-- What the graph `G` answers of the applications of function values that the functions of `S.apps`
are called for: where it has a value of the code of a function value and of the lowerings of
arguments, the application has one in the program of the input, and the graph's is its lowering. -/
def AppsTruth (G : Graph) (O : Oracle) (Ps : Program) (C : Codes) (Cd : Vals)
    (S : LSig) (CT : DCodes) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
    ∀ j B, codesAt CT g C j = some B → B w → ∀ xs xs', Has S.kinds Cd (.tuple ks) (.TupleV xs) →
      VKs S.cmap C ks xs xs' CT → ∃ gg, G g = some gg ∧
        (∀ ys ys', canonDs ys = canonDs ys' → gg ys = gg ys') ∧
        ∀ q, gg (.IntV j :: xs') = .Ok q →
          ∃ n v, apply O Ps true n w xs = .Ok v ∧ VK S.cmap C k v q CT

/-- The graph of the link answers the applications of function values so. -/
theorem appsTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds) :
    AppsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (codesT O R.program cd) (CodeTy O R L)
      (L.sig R) (linkCT O cd R L) := by
  intro g ks k hk w hw j B hj hb xs xs' hxs hvr
  obtain ⟨gg, hgg, hcong, hex, -⟩ :=
    app_link_ex hO hCC hTW hψ hψr hgt hwa hK hk hw hj hb hxs hvr
  refine ⟨gg, hgg, hcong, fun q hq => ?_⟩
  obtain ⟨n, v, hv⟩ := hex q hq
  obtain ⟨-, v', hv', gg', hgg', hq'⟩ :=
    app_link_sem hO hTW hCC rfl hdm hψ hψr hgt hwa hK hDE g ks k hk w hw j B hj hb xs xs' hxs hvr n v hv
  rw [hgg] at hgg'
  cases hgg'
  rw [hq] at hq'
  cases hq'
  exact ⟨n, v, hv, hv'⟩

/-- What the graph `G` answers of the constants of the uninterpreted functions of the link, which are
of the input: the code
of the interpretation, a function value of the type of the function at its type arguments,
and whose applications are the calls of the function; or, where the function has type arguments that it isn't interpreted
at, a code whose applications have no value. -/
def CodesTruth (G : Graph) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes) :
    Prop :=
  ∀ f c g, (f, c) ∈ L.υ → L.ψ.lookup f = some g →
    (∃ x, R.unintTys.find? (·.1 == L.fn f) = some x) ∧
    ∀ f' tps T, R.unintTys.find? (·.1 == L.fn f) = some (f', tps, T) →
      ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ((∃ w B, CodeTy O R L g w ∧ codesAt CT g C j = some B ∧ B w ∧
            O.has_type R.program (.Env [] []) w
              (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true ∧
            R.InterpOf (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) w ∧
            -- the code is that of the interpretation, whose applications are the calls of `f`
            ∀ n vs r, fapply noGraph O R.program n w vs = .Ok r →
              unintEvalAt noGraph O R.program n (L.fn f) ((L.θs.lookup f).getD []) vs = .Ok r) ∨
          L.θs.lookup f ≠ none ∧ ∀ xs, ∃ gg, G g = some gg ∧ gg (.IntV j :: xs) = .Stuck)

/-- Arguments of the types of the parameters of the plain type of `T` are arguments of the types of
those of `T`. -/
theorem argOfs_plainTy {O : Oracle} {R : InputRead} {T U : Ty} {Ts : List Ty} {xs : List Value}
    (hT : isFnTy T = true) (h : plainTy T = .FunctionType Ts U)
    (hx : List.Forall₂ (ArgOf O R) xs Ts) : List.Forall₂ (ArgOf O R) xs (paramTys T) := by
  cases T <;> simp only [plainTy, reduceCtorEq, Ty.FunctionType.injEq] at h
  · obtain ⟨rfl, -⟩ := h
    exact argOfs_of_erase hx
  · obtain ⟨rfl, -⟩ := h
    rw [erase_params_types] at hx
    exact argOfs_of_erase hx

/-- Values of the kinds of the parameters of a function that applies function values are arguments of
those of its type. -/
theorem appArgs_link {O : Oracle} (hO : O.SoundRest) {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (g : Id) (ks : List LK) (k : LK) (v : Value) (vs : List Value)
    (hk : (L.sig R).apps g = some (ks, k)) (hv : CodeTy O R L g v)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) :
    ArgsOfClo O R.program v vs := by
  obtain ⟨T, hT, hp, -⟩ := hv
  obtain ⟨hna, hk'⟩ := sig_apps_inv hk
  obtain ⟨Ts, U, rfl, hS, hTs⟩ := appTy_args hψ hψr hgt hwa hna hT
  have hks : ks = Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) := by
    simp only [hT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hk'
    exact hk'.1.symm
  subst hks
  exact argsOfClo_of hO hp
    (args_of_argT (args_of_has_fn hS (cloSorts_spec hψ (cloSorts_ok L R)) hgt hTs (argTys_per (O := O) hT) hvs).2)

/-- The graph of the link answers the constants of the uninterpreted functions so. -/
theorem codesTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) :
    CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L (codesT O R.program cd) (linkCT O cd R L) := by
  intro f c g hm hg
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨f1, tps1, T1, hfd1, -⟩, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
    exact ⟨_, hfd1⟩
  intro f' tps T hfd
  obtain ⟨⟨f1, tps1, T1, hfd1, htp0, htpθ, htot⟩, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
  rw [hfd] at hfd1
  cases hfd1
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = L.fn f := by simpa using List.find?_some hfd
  subst hff
  have hgc := unint_graphAt (cd := cd) (O := O) hυ hwa hm
  obtain ⟨Ts, U, hxT, hgT, -, -, -, hL⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  generalize hθ : (L.θs.lookup f).getD [] = θ at hgc htot ⊢
  have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
    rcases hθs : L.θs.lookup f with _ | θ'
    · rw [hθs, Option.getD_none] at hθ
      subst hθ
      obtain ⟨rfl, hfn⟩ := htp0 hθs
      rw [hfn] at hfd
      exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
    · rw [hθs, Option.getD_some] at hθ
      subst hθ
      obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
      exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
  have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
  have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
  rw [hlen.2] at hxT
  have hpT := Option.some.inj hxT
  have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := hgT.trans hxT.symm
  have hiT : interpTy R (L.fn f) θ = tyAt (tps.zip θ) T := by rw [interpTy, htps, hty]
  have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
    rw [Link.dTy, happ, Option.getD_some, erase_plainTy, hiT]
  have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by rw [← isFnTy_plainTy, hpT]; rfl
  refine ⟨_, _, hgc, rfl, ?_⟩
  have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) : L.θs.lookup f ≠ none := by
    intro hθs
    rw [hθs, Option.getD_none] at hθ
    subst hθ
    obtain ⟨rfl, -⟩ := htp0 hθs
    obtain ⟨ps0, b0, hmi0⟩ := hit.2.1 (L.fn f) _ hfm
    obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
    exact hw _ hl
  have hun (hn : L.θs.lookup f ≠ none) (hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ))) (xs : List Value) :
      ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
        gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: xs) = .Stuck := by
    rw [hw]
    obtain ⟨θ', hθs⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hθs, Option.getD_some] at hθ
    subst hθ
    exact appGraph_stuckV hO hTW hCC.1 hgT hdT
      (fun on => PerLink.mono (O := O) (R := R) on _ _ hθs) xs
  cases hl : lookup_interpretation R.interps (L.fn f) θ with
  | Stuck => exact .inr ⟨hne (by simp [hl]), hun (hne (by simp [hl])) (by simp only [interpAt, hl, interpTy])⟩
  | OutOfFuel => exact .inr ⟨hne (by simp [hl]), hun (hne (by simp [hl])) (by simp only [interpAt, hl, interpTy])⟩
  | Ok i =>
    obtain ⟨hmi, ps, b, rfl⟩ := lookup_interpretation_mem hl
    have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
      simp only [interpAt, hl, hty, htps]
    obtain ⟨hft, hht, -⟩ := hit.2.2 (L.fn f) tps T hfm θ ps b hmi hlen.1
    rw [← hw] at hft hht
    obtain ⟨_, hBj, hBw⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
    refine .inl ⟨interpAt R (L.fn f) θ, _, ?_, hBj, hBw, hht,
      ⟨L.fn f, tps, T, θ, ps, b, hfm, hmi, hlen.1, rfl, hw⟩, fun n vs r hv => ?_⟩
    · refine codeTy_of_typed happ (funTyped_plain hO hft) fun hlo E => ?_
      rw [erase_plainTy]
      exact has_type_erase_isFn hO hTW hfn (fnOk_spec htot
        ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
    · rw [hw] at hv
      by_cases hpos : n ≤ 0
      · simp [interpClosure, fapplyA, hpos] at hv
      cases hb : bind_all ps vs with
      | Ok bs =>
        rw [fapply_interp hpos hb] at hv
        unfold unintEvalAt
        simp only [hpos, ite_false, InputRead.program, hl, hb]
        exact hv
      | Stuck => rw [fapply_interp_stuck hpos hb] at hv; cases hv
      | OutOfFuel => simp [interpClosure, fapplyA, hpos, param_ids_interpParams, hb] at hv

/-- The value that `bind_all` gives a variable of `ps`, of what holds of the values and the types
that `f` gives the variables. -/
theorem bind_lookup_typedF {Q : Value → Ty → Prop} (f : Id → Ty → Ty) (ps : List (Id × Ty))
    (vs : List Value) (bs : List Binding) (hbs : bind_all (ps.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ Q vs (ps.map fun p => f p.1 p.2)) (x : Id) (T : Ty)
    (hx : ps.lookup x = some T) : ∃ v, lookup_var bs x = .Ok v ∧ Q v (f x T) :=
  bind_lookup_typed (ps.map fun p => (p.1, f p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
    (by rw [List.map_map]; exact hvs) x (f x T) (by rw [lookup_map_snd, hx]; rfl)

/-- The refinements of the fields of Logos, which the input gives the fields that they are
lowered from, are of the predicates of those fields at the type arguments of the instance that is
lowered (`RefCtors`, and `RefCtorsA` for the datatypes of `kd` and of `kf`), and the wrappers of type
parameters have no refinements. -/
def typedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  refCtorsCheck R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L) L.μ &&
    (refCtorsACheck R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L) L.kd &&
      refCtorsACheck R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L) L.kf) &&
    L.τ.all fun (_, c) => (L.refinements R).all (·.1 != c)

theorem forall₂_mapP {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, P (g p.1) p.2) → List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_mapP g fun q hq => h q (by simp [hq]))

theorem forall₂_mapP_mem {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd) → ∀ p ∈ Γ, P (g p.1) p.2
  | [], _, p, hp => by simp at hp
  | q :: Γ, h, p, hp => by
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact forall₂_mapP_mem g h2 p hp

end Inox.Joined
