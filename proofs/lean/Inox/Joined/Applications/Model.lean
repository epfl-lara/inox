/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Model.KeyLowered
public import Inox.Joined.Applications.Model.KeyQuery
public import Inox.Joined.Applications.Model.KeyValues
public import Inox.Joined.InvPredLink
public import Inox.Joined.Applications.Failures
public import Inox.Joined.KeySets
public import Inox.Joined.Applications.QuantTypes
public import Inox.Joined.Applications.Interpretations
public import Inox.Joined.NoStuckQ
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.LinkPreds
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
public import Inox.Joined.InstSound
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
public import Inox.Joined.WitsAt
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
public import Inox.Joined.PropQueryLink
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

set_option maxHeartbeats 8000000 in
/-- The core of `input_link_model_base`, retaining
the full `(L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B)` typing conclusion from `noInput_typed`. -/
theorem input_link_model_base_core {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link} [PerLink O R L0]
    (hplain : predsCheckP (linkQuants R r L0) r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs',
      (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
      FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
      (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.DetC QEquiv.SQ (.has_type (linkProgram R r L0) (Env.Env [] []) v T) true) vs'
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        WitsW G O R r L0 (Env.Env [] bs)) ∧
      (∃ L, linkCheckAt R r L = true ∧
        G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph (L0.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L0.outer)
        (Inox.TypedTerms.witGroups R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L0 G)) ∧
    LamsLinked O R r L0 L G vs') ∧
      SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hSolIn
  have hq0 := linkCheck_noQuots hlink
  have hgiOk0 := linkCheck_giOk hlink
  obtain ⟨hvsT, bs, hbs, hsol⟩ := id hSolIn
  have hvsO := hvsT
  have hff := fieldFns_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  let cd : Ty → Value → Int := linkCd O R.program
  have hCC : ClassCd O R.program cd := classCd_link hO.toSoundRest
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := closed_vars hO hTW _ vs hvsT
  have hvsC := hvsT
  replace hvsT := funTyped_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI0 := typed_vars hO hTW hft (fun T hc => by simp [tyEnv, hc]) R.vars vs (fun _ h => h)
    hvsT
  have hvsI := typed_vars_erased hvsI0 hvsE
  have hvs := hvsI0.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  have hvsN := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  -- the link that the check holds of: `L0`, or it with refinements of
  -- results of calls assumed, which differ in nothing else
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm,
      hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      L0.ρ = L.ρ ∧ L0.fnT = L.fnT ∧ L0.appTy R = L.appTy R ∧ L0.lm = L.lm ∧ L0.la = L.la ∧
      L0.lc = L.lc ∧ L0.tys = L.tys ∧
      (L = Link.withInBs { L0 with ur := [] } (bs ++ L0.witBs O R bs) ∨
        L = (L0.withRefs R r).withInBs (bs ++ L0.witBs O R bs)) ∧
      (L0.accepted R r).sig R = L.sig R ∧
      L0.τs = L.τs ∧ L0.ds R = L.ds R ∧ L0.fg = L.fg ∧ L0.na = L.na ∧ lemsCheck R r L = true := by
    have h := linkCheckAt_accepted hlink
    have hl := lemsCheck_accepted hlink
    rcases accepted_cases L0 R r with hA | hA <;> rw [hA] at h hl
    · exact ⟨Link.withInBs { L0 with ur := [] } (bs ++ L0.witBs O R bs), (linkCheckAt_inBs R r _ _).trans h, rfl, rfl,
        rfl, rfl, .inl rfl, ((linkProgram_inBs R r _ _).trans (linkProgram_withUr (L := L0) (u := []) (f := L0.rf))).symm,
        ((freeBodies_inBs R r _ _).trans (freeBodies_withUr (L := L0) (u := []) (f := L0.rf))).symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl,
        (congrArg (fun l => Link.sig l R) hA).trans (sig_inBs R _ _).symm, rfl,
        ((ds_inBs R _ _).trans (ds_refs ..)).symm, rfl, rfl, (lemsCheck_inBs R r _ _).trans hl⟩
    · exact ⟨(L0.withRefs R r).withInBs (bs ++ L0.witBs O R bs), (linkCheckAt_inBs R r _ _).trans h,
        (withRefs_refinements (R := R) (r := r) L0).symm,
        (withRefs_ctors (R := R) (r := r) L0).symm, rfl, rfl,
        .inr ((withRefs_ur (R := R) (r := r) L0).trans (refsOf_inBs R _ _).symm),
        ((linkProgram_inBs R r _ _).trans (linkProgram_withUr (L := L0) (u := L0.refsOf R) (f := _))).symm,
        ((freeBodies_inBs R r _ _).trans (freeBodies_withUr (L := L0) (u := L0.refsOf R) (f := _))).symm,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inr rfl, (congrArg (fun l => Link.sig l R) hA).trans (sig_inBs R _ _).symm, rfl,
        ((ds_inBs R _ _).trans (ds_withRefs ..)).symm, rfl, rfl, (lemsCheck_inBs R r _ _).trans hl⟩
  -- the solution that the graph reads the types of the typing symbols at (`Link.tysD`)
  have hinBs : L.inBs = bs ++ L.witBs O R bs := by rcases hLL with rfl | rfl <;> rfl
  have hnq : L.quots = none := by rcases hLL with rfl | rfl <;> exact hq0
  have : PerLink O R L := by
    have hla : L.laTy R = L0.laTy R := by
      rcases hLL with rfl | rfl <;> rw [laTy_inBs] <;> exact laTy_refs R L0 _ _
    have hcap := PerLink.cap (O := O) (R := R) (L := L0)
    rw [← hla] at hcap
    rcases hLL with rfl | rfl <;>
      exact ⟨PerLink.res (R := R) (L := L0), PerLink.app (O := O) (R := R) (L := L0),
        PerLink.looses (O := O) (R := R) (L := L0), hcap,
        PerLink.var (O := O) (R := R) (L := L0), PerLink.tot (O := O) (R := R) (L := L0),
        PerLink.quant (O := O) (R := R) (L := L0),
        PerLink.mono (O := O) (R := R) (L := L0), PerLink.qtOn (O := O) (R := R) (L := L0),
        PerLink.full (O := O) (R := R) (L := L0), PerLink.junk (O := O) (R := R) (L := L0),
        PerLink.jq (O := O) (R := R) (L := L0)⟩
  have hLdw : L.dw = L0.dw := by rcases hLL with rfl | rfl <;> rfl
  have hLkd : L0.kd = L.kd := by rcases hLL with rfl | rfl <;> rfl
  have hLkf : L0.kf = L.kf := by rcases hLL with rfl | rfl <;> rfl
  have hVO : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true := by
    intro x T0 hx
    obtain ⟨v, hv, hvT⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsO x T0 hx
    rw [bindsOf_eq hbs] at hvT
    refine ⟨v, hv, ?_⟩
    rcases hvT with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h
  have hlinkL := hlink
  unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, hcsc⟩, hfpc⟩,
    hlmc⟩,
    hgtc⟩, hwac⟩, ⟨-, htyp⟩⟩, ⟨hgnd, hgk⟩, htdc⟩ := hlink
  -- a variable of the query that names a lambda, stands for the truth of a quantifier or is a
  -- part of a set of integers is no part of a set of `L.sw`
  have hSwF : ∀ z T, (z, T) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query →
      L.pre z = none → (L.wkeys R).lookup z = none →
      ((L.lc.lookup z).isSome ∨ (L.lm.lookup z).isSome ∨ (L.tv.lookup z).isSome ∨
        L.sd.any (fun u => u.2.1 == z || u.2.2 == z)) → L.swPart z = false := by
    intro z T hm hp hw hx
    refine swPart_false (D := dataOf r) (W := L.wkeys R)
      (Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (T := T) (fun hs => ?_) hx
    have hc := hvars _ hm
    simp only [hp, hw] at hc
    simp only [hs, ↓reduceIte] at hc
    exact hc
  have hBI : InvsBool O R.program := invsBool_sound hO
  have hD : Decides O R.program := decides hO hRsp hTW _
  have hIH0 : InvsHeld O R.program := invsHeld hO hD
  have hIH : InvsOn noGraph O R.program := invsOn_noGraph hIH0
  have hRH : ∀ {ok}, RefsOn noGraph O R.program ok (!(L.sig R).hasQuots) :=
    refsOn_noGraph hO hTW (refsHeld hO hD)
  have hTr : TruthOn noGraph O R.program (truthOk (L.sig R)) := truthOn_noGraph
  have hF : Funs noGraph O R.program (linkProgram R r L0) (L.sig R) := by
    intro f o g ks k hf
    obtain ⟨h, hn, hm⟩ := funs_name hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hfuns (h, g) hm
    simp only [hfn, hθ, hf] at hc
    exact fun _ => funCheck_sound hO hRsp hTW.toAnswered hc (fun _ => rfl) fun _ _ => rfl
  have hFb : Funs noGraph O R.program (linkProgram R r L0) (L.sig R).base := by
    intro f o g ks k hf
    obtain ⟨-, h, g0, hn, hm⟩ := rfuns_funs (L := L) (R := R) hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hrfuns (h, g0) hm
    simp only [hfn, hθ, show (L.sig R).rfuns f o = some (g, ks, k) from hf] at hc
    exact fun _ => funCheck_sound hO hRsp hTW.toAnswered hc (fun _ => rfl) fun _ _ => rfl
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) :=
    ctors_link (fun _ _ _ h => by simp [Link.sig, hnq] at h) hLrefs hctors (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
      hσ hfk (fun t ht => (htdc t ht).1) (wrapLinkCheck.keys hwl)
  have hAB := fun h ks k (hk : (L.sig R).apps h = some (ks, k)) =>
    appsBoth_link hO hTW (classCd_link hO.toSoundRest) hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R) hk
  have hEqS := link_noOwnEq L R hnq
  have hKp : KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts :=
    keepsEq_plain (K := (L.sig R).cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hEqS hC.noEq
      (LSig.keysInfIn_cmap hC.wrapInf) codesT_plain codeTy_clo
      (.inr fun _ => Iff.rfl)
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  -- the closed lambdas that the link names by constants
  have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1 p (hLlm ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 _ _)) p).trans h'
  -- the lambdas whose closures' codes the link names by constants
  have hlcc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.2 p (hLlc ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lcCheck_inBs R r _ _).trans (lcCheck_refs R r L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lcCheck_inBs R r _ _).trans (lcCheck_refs R r L0 _ _)) p).trans h'
  -- the lambdas that the certificate lifts to functions of the query
  have hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    rcases hLL with rfl | rfl
    · exact (congrFun ((lfCheck_inBs R r _ _).trans (lfCheck_refs R r L0 [] L0.rf)) p).trans
        (h.2.2.1 p hp)
    · exact (congrFun ((lfCheck_inBs R r _ _).trans (lfCheck_refs R r L0 _ _)) p).trans
        (h.2.2.1 p hp)
  have hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      L.own g' = false →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
        (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g') ∨ ∃ t ∈ L.tysAll, t.1 = g' := by
    intro g' h hgfn
    simp only [appGraph] at h
    split at h
    · next Ts U hT =>
      rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
      · exact .inl ⟨x, List.mem_of_find?_eq_some hf⟩
      · exact .inr (.inl ⟨x, List.mem_of_find?_eq_some hf⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_left _
          (Inox.Lowered.mem_of_lookup hgl), rfl⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_right _
          (Inox.Lowered.mem_of_lookup hwl), rfl⟩))))))
    · split at h
      · next f c hf =>
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        exact .inr (.inr (.inl ⟨f, hm⟩))
      · simp only [mergeGraph] at h
        split at h
        · next hm =>
          obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
          exact .inr (.inr (.inr (.inl ⟨m, hm, .inl (by simpa using he)⟩)))
        · split at h
          · next hm =>
            obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
            exact .inr (.inr (.inr (.inl ⟨m, hm, .inr (by simpa using he)⟩)))
          · split at h
            · next c K V hc =>
              exact .inr (.inr (.inr (.inr (.inl ⟨_, List.mem_of_find?_eq_some hc,
                by simpa using List.find?_some hc⟩))))
            · cases hl : L.lm.lookup g' with
              | none =>
                cases hq : L.fps.find? (·.1 == g') with
                | none =>
                  cases hc : L.lc.lookup g' with
                  | none =>
                    cases hcf : L.lf.lookup g' with
                    | none =>
                      cases ht : L.tys.find? (·.1 == g') with
                      | none =>
                        cases htD : L.tysD.find? (·.1 == g') with
                        | none =>
                          have hgn : L.gf.find? (·.2 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).1 q' hq' (by simpa using he)
                          have hnn : L.nf.find? (·.1 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).2.1 q' hq' (by simpa using he)
                          have hun : L.uk.find? (·.2.2 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).2.2 q' hq' (by simpa using he)
                          simp [hl, hq, hc, hcf, ht, htD, typingGraph, gfGraph, hgn, nfGraph, hnn, ukGraph, hun, giGraph] at h
                        | some t =>
                          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,
                            List.mem_append_right _ (List.mem_map.mpr
                              ⟨t, List.mem_of_find?_eq_some htD, rfl⟩),
                            by simpa using List.find?_some htD⟩)))))))
                      | some t =>
                        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t,
                          List.mem_append_left _ (List.mem_of_find?_eq_some ht),
                          by simpa using List.find?_some ht⟩)))))))
                    | some p =>
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                        List.mem_append_right _ (Inox.Lowered.mem_of_lookup hcf), rfl⟩)))))))
                  | some p =>
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                      List.mem_append_left _ (List.mem_append_right _
                        (Inox.Lowered.mem_of_lookup hc)), rfl⟩)))))))
                | some q =>
                  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨q, List.mem_of_find?_eq_some hq,
                    by simpa using List.find?_some hq⟩)))))
              | some p =>
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                  List.mem_append_left _ (List.mem_append_left _
                    (Inox.Lowered.mem_of_lookup hl)), rfl⟩)))))))
  -- the graph answers only the functions that the tables of the link name
  have hAnsL : ∀ g, L.answers g = false →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro g hg
    rcases hgn : appGraph cd O R L (codesT O R.program cd) (dataOf r) g with _ | _
    · rfl
    exfalso
    have hT : L.answers g = true := by
      cases hgf : L.own g
      · exact Link.answers_of (hGsome g (by rw [hgn]; simp) hgf)
      · exact Link.answers_of_own hgf
    rw [hg] at hT
    cases hT
  have hAnsN : ∀ g, L0.answers g = false →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    rcases hLL with rfl | rfl <;> exact hAnsL
  -- the typing symbols of the link
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  -- the free functions answered by uninterpreted functions of the link
  have hown : ((L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true) ∧
      ((L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true) ∧
        (L.uk.map (·.2.2)).Nodup ∧ ∀ p ∈ L.uk, ukCheck R r L p = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  obtain ⟨hgfnd, hnfnd, huknd⟩ := hown
  have hownF : ∀ g', (∀ p ∈ L.gf, p.2 ≠ g') → (∀ p ∈ L.nf, p.1 ≠ g') → (∀ p ∈ L.uk, p.2.2 ≠ g') →
      L.own g' = false :=
    fun g' h1 h2 h3 => by
      simp only [Link.own, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq]
      exact ⟨⟨h1, h2⟩, h3⟩
  have hgfφ : ∀ f g', (f, g') ∈ L.φ → L.own g' = false := fun f g' hm => hownF _
    (fun p hp he => (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm)
    (fun p hp he => (nfCheck_spec (hnfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm)
    fun p hp he => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := ukCheck_spec (huknd.2 p hp)
      exact h _ hm he.symm
  have hgfe : ∀ e ∈ r.equations, L.own (sigOf e).name = false := fun e he => hownF _
    (fun p hp hpe => (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm)
    (fun p hp hpe => (nfCheck_spec (hnfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm)
    fun p hp hpe => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := ukCheck_spec (huknd.2 p hp)
      exact h e he hpe.symm
  have hgfs : ∀ s ∈ freeSigs r, (s.app = true ∨ s.fail = true) → L.own s.name = false :=
    fun s hs hsa => hownF _ (fun p hp hpe => by
      obtain ⟨h1, h2⟩ : s.app = false ∧ s.fail = false := by
        rcases (gfCheck_spec (hgfnd.2 p hp)).1 with ⟨_, _, _, -, hsig⟩ | ⟨-, _, _, _, -, -, hsig, -⟩
        · exact ⟨(hsig s hs hpe.symm).1, (hsig s hs hpe.symm).2.1⟩
        · exact ⟨(hsig s hs hpe.symm).1, (hsig s hs hpe.symm).2.1⟩
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2) (fun p hp hpe => by
      obtain ⟨h1, h2, -⟩ := (nfCheck_spec (hnfnd.2 p hp)).2.2.1 s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2) fun p hp hpe => by
      obtain ⟨-, -, -, ⟨_, _, -, hsig⟩, -⟩ := ukCheck_spec (huknd.2 p hp)
      obtain ⟨h1, h2, -⟩ := hsig s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2
  have hGf : ∀ f o g' ks k, (L.sig R).funs f o = some (g', ks, k) →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = none := by
    intro f o g' ks k hf
    by_contra hne
    obtain ⟨n, -, h1⟩ := funs_name hf
    rcases hGsome _ hne (hgfφ _ _ h1) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | hcs' | hfp' |
      ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).1 _ h1 hte.symm
    · subst hpe
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.1 _ h1 rfl
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.1 _ h1 rfl
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lfCheck_spec (hlfc _ hp)).2.2.2.2.2.1 _ h1 rfl
    · exact (tysCheck_spec (htysA _ hty)).2.2.2.2.2.2.2.2.2.1 _ h1
        htye.symm
    · obtain ⟨-, -, -, -, -, hφ, -⟩ := appCheckL_spec (hψ _ hx)
      exact hφ _ h1 rfl
    · obtain ⟨-, -, -, -, -, -, -, -, hφ, -⟩ := rappCheck_spec (hψr _ hx)
      exact hφ _ h1 rfl
    · exact (hU.2 _ _ hf').2.2.2.2.1 _ h1 rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.1 _ h1
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · obtain ⟨⟨c, K, V⟩, hm, hc⟩ := hcs'
      simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.1 _ h1 rfl
    · obtain ⟨⟨q1, o⟩, hq, hqe⟩ := hfp'
      simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.1 _ h1 rfl
  have hGn : ∀ f o g' ks k, (L.sig R).funs f o = some (g', ks, k) → noGraph f = none →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = none ∨
        AnsCall (L.sig R).isPartial noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
          f o g' ks k :=
    fun f o g' ks k h _ => .inl (hGf f o g' ks k h)
  have hGe : ∀ e ∈ r.equations,
      appGraph cd O R L (codesT O R.program cd) (dataOf r) (sigOf e).name = none := by
    intro e he
    by_contra hne
    rcases hGsome _ hne (hgfe e he) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨⟨c, K, V⟩, hm, hc⟩ |
      ⟨⟨q1, o⟩, hq, hqe⟩ | ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).2.1 e he hte.symm
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lfCheck_spec (hlfc _ hp)).2.2.2.2.2.2.1 e he hpe.symm
    · exact (tysCheck_spec (htysA _ hty)).2.2.2.2.2.2.2.2.2.2 e he htye.symm
    · obtain ⟨-, -, -, -, heq, -⟩ := appCheckL_spec (hψ _ hx)
      exact heq e he rfl
    · obtain ⟨-, -, -, -, -, -, -, heq, -⟩ := rappCheck_spec (hψr _ hx)
      exact heq e he rfl
    · exact (hU.2 _ _ hf').2.2.2.1 e he rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.2 e he
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.2 e he rfl
    · simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.2 e he rfl
  -- the applications of the function values of the codes have the values that the graph
  -- gives them
  have hApp := app_link (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac hnq
    hC.ctorInj (dataFo_link L R)
  have hAppS := app_link_stuck (cd := cd) hO hTW hCC hψ hψr hgtc hwac hnq hC.ctorInj
  have hAppsT : AppsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (codesT O R.program cd)
      (CodeTy O R L0) (L0.sig R) (linkCT O cd R L0) := by
    have h := appsTruth_link (cd := cd) hO hTW hCC hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R)
    rcases hLL with rfl | rfl <;> exact h
  have hAnsT : AnswersTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0
      (codesT O R.program cd) (linkCT O cd R L0) := by
    have h := answersTruth_link (cd := cd) hO hTW hψ hψr hgtc hwac hnq
    rcases hLL with rfl | rfl <;> exact h
  have hgiOk : giOk R r L = true := by
    rcases hLL with rfl | rfl
    · exact (giOk_accepted _ hgiOk0).1
    · exact (giOk_accepted _ hgiOk0).2
  have hGfsT : GfsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0
      (codesT O R.program cd) (CodeTy O R L0) (linkCT O cd R L0) := by
    have h := gfsTruth_link' (cd := cd) hO hTW hCC hψ hgtc hC.ctorInj hgfnd hgiOk
    rcases hLL with rfl | rfl <;> exact h
  have hArgsT : ArgsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
      (linkCT O cd R L0) := by
    have h := argsTruth_link (cd := cd) (O := O) (R := R) (L := L) (C := codesT O R.program cd) (D := dataOf r)
    rcases hLL with rfl | rfl <;> exact h
  have hCodesT : CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
      (linkCT O cd R L0) := by
    have h := codesTruth_link (cd := cd) hO hTW hCC hit hυ hψ hwac
    rcases hLL with rfl | rfl <;> exact h
  have hConstsT : ∀ g, (L0.sig R).consts g = true → Inox.Lowered.ConstOk
      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) g
        ((L0.sig R).constKey g) := by
    have h := fun g => constOk_link (cd := cd) (O := O) (C := codesT O R.program cd)
      (D := dataOf r) (P := linkProgram R r L0) (g := g) hcsc
    rcases hLL with rfl | rfl <;> exact h
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  -- the counterexamples of quantifiers over function values that the graphs of `wa` apply are
  -- function values of the types of those graphs
  have hCgW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L) := by
    refine ⟨fun U g hk vars v ht => ?_, fun U k hk vars v ht =>
      witEl_has (cd := cd) hO hTW hdm hC hk ht, fun s tps i hd hcl vars v ht =>
      has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1,
      fun _ h => h⟩
    obtain ⟨hs, -, g', hg', hf⟩ := witFnKind_shape hk
    cases hg'
    obtain ⟨Ts, W, happ, he, hP⟩ := witGraph_wg hf
    exact codeTy_of_typed happ (funPlain_at hO hTW (isArrow_of hs) ht rfl he)
      fun hlo E => by
        rw [he]
        exact has_type_erase_fn hO hTW hs (fun h => totalFnTy_shape hs
          (totalFnTy_mono (D' := R.detTy) (fun _ h => by cases h)
            (hP ((loose_erase he).symm.trans hlo) h))) ht E
  -- the typing functions of the link
  have htyp' := htyp
  simp only [typFnsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    at htyp'
  rw [← hLp0] at htyp'
  obtain ⟨htf, ⟨htfe, hinvs⟩, -⟩ := htyp'
  rw [hnq, Option.isSome_none, Bool.false_and, Bool.false_or] at htf
  simp only [Bool.and_eq_true, List.isEmpty_iff] at htf
  obtain ⟨⟨hsy, htf⟩, htk⟩ := htf
  -- the typing functions of `typFnsK`
  simp only [typFnsKOk, Bool.and_eq_true, decide_eq_true_eq] at htk
  rw [← hLp0] at htk
  obtain ⟨⟨hkE, hkN⟩, hkS⟩ := htk
  have hKd : ∀ e ∈ L.typFnsK, (∀ m ∈ keptPairs R L (linkProgram R r L0) L.sortPairs, m.2.2 ≠ e.2.2) ∧
      (∀ t ∈ L.typFns, t.2.2 ≠ e.2.2) ∧ (∀ t ∈ L.invSorts, t.2.2 ≠ e.2.2) ∧
      ∃ x ∈ r.equations, (sigOf x).name = e.2.1 := by
    rintro ⟨T0, g0, s0⟩ he
    have h := List.all_eq_true.mp hkS _ he
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨fun m hm hs => h2 m hm hs, fun t ht hs => h3 t ht hs, fun t ht hs => h4 t ht hs, h1⟩
  have hGtyp : ∀ T g s', (T, g, s') ∈ L.typFns → appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro T g s' hm
    obtain ⟨e, he, hn⟩ := htfe _ hm
    have hn' : (sigOf e).name = g := hn
    rw [← hn']
    exact hGe e he
  have hGtypK : ∀ T g s', (T, g, s') ∈ L.typFnsK →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro T g s' hm
    obtain ⟨e, he, hn⟩ := (hKd _ hm).2.2.2
    have hn' : (sigOf e).name = g := hn
    rw [← hn']
    exact hGe e he
  -- the typing functions hold at the values of Logos that values of their types are lowered to
  have hTFt : typFnsSimple R L.typFns = true → ∀ (tenv : List TypeBinding) v,
      TrueAtV (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0) L.typFns
        L.nm (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) tenv v :=
    fun hS tenv v => typing_trueV hO hTW htf hS hGtyp (fun _ _ _ _ _ _ _ _ _ _ => rfl) _ v
      (Nat.lt_succ_self _) tenv
  -- the values of the query of the datatypes of the wrappers of type parameters wrap integers
  have hWrap : ∀ v' a c s' E', (L.sig R).wraps a = some (c, s') →
      O.has_type (linkProgram R r L0) E' v' (.ADTType s' []) = true → ∃ i, v' = .ADTV c [] [.IntV i] := by
    intro v' a c s' E' hw h
    simp only [Link.sig] at hw
    split at hw
    · next c0 s0 h1 h2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hc := List.all_eq_true.mp (wrapLinkCheck.ctors hwl) _ (Inox.Lowered.mem_of_lookup h1)
      simp only [h2] at hc
      exact wrap_typed hO hTQ hc h
    · cases hw
  -- the values of the sorts of types that need no guard
  have hFreeH : ∀ T T' k, L.freeElem R r T = some (T', k) → ∀ E w,
      O.has_type (linkProgram R r L0) E w T' = true → ∃ u, O.has_type R.program (.Env [] []) u T = true ∧
        Has (L.sig R).kinds (CodeTy O R L) k u ∧
        VK (L.sig R).cmap (codesT O R.program cd) k u w (linkCT O cd R L) := by
    intro T T' k hf E w hw
    obtain ⟨-, h⟩ := guardUp_free_link (G := appGraph cd O R L (codesT O R.program cd) (dataOf r)) hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hC hrmF hLrefs hWrap hf E w
    obtain ⟨_, rfl, h⟩ := h hw
    obtain ⟨u, -, hh, hu, ht⟩ := h rfl (.Env [] []) rfl
    have her : erase T = T := by
      have h := hf
      unfold Link.freeElem at h
      have hc := (Option.ite_none_right_eq_some.mp h).1
      simp only [Bool.and_eq_true, Link.typesTcv] at hc
      exact Inox.Lowered.tyEq_eq _ _ _ hc.1.1.1
    exact ⟨u, ht.elim id fun h => her ▸ h.2, hh, hu⟩
  have hFreeE : ∀ T T' k, L.freeElem R r T = some (T', k) → ∀ E w,
      O.has_type (linkProgram R r L0) E w T' = true → ∃ u, O.has_type R.program (.Env [] []) u T = true ∧
        VK (L.sig R).cmap (codesT O R.program cd) k u w (linkCT O cd R L) := fun T T' k hf E w hw =>
    let ⟨u, h1, _, h3⟩ := hFreeH T T' k hf E w hw
    ⟨u, h1, h3⟩
  have hUp : UpOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0) (L.sig R)
      (codesT O R.program cd) (CodeTy O R L)
      (upVK O R.program (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
        (L.sig R).kinds (CodeTy O R L) L.nm L.typFnsK (upV L L.targs))
      (keptPairs R L (linkProgram R r L0) L.sortPairs)
      (linkCT O cd R L) := by
    refine ⟨fun v hv => ?_, fun v' s Ts s' E E' hm hE h => ?_,
      hWrap, fun vs hv => ?_,
      fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_,
      fun _ _ _ h => (has_type_tuple hO hTQ).mp h, fun e he => absurd (show e ∈ L.typSyms from he) (by simp [hsy]),
      fun _ T k g A _ _ he => absurd (show (T, k, g, A) ∈ L.typSyms from he) (by simp [hsy]),
      fun _ T k g A _ _ he => absurd (show (T, k, g, A) ∈ L.typSyms from he) (by simp [hsy]),
      fun v' s Ts f s' E E' hm hE h => ?_, shapesAll_link R L,
      fun T g hg E i hE => qfn_code hO hTW hCC.1 hg E i hE⟩
    · rw [upVK_of_notADT fun c tps vs h => by subst h; simp [IsPrim] at hv]
      exact upV_prim hv
    · rw [upVK_of_sort hO hTQ h fun e he hes => (hKd e he).1 _ hm hes.symm]
      have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true, dataPairOk, dataEntry] at hc
      obtain ⟨a1, a2, a3, a4⟩ := up_typed (C := (codesT O R.program cd)) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl)
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO hc.1.1.1) h
      exact ⟨a1, a3, a2⟩
    · rw [upVK_of_notADT fun _ _ _ h => by cases h]
      revert hv
      simp [upV]
    · simp only [Link.sig] at hm
      exact typing_totalK hO hTQ hkE hGtypK
        (fun n v hsz U g s' E tenv hm h => typing_total hO hTQ htf hGtyp n v hsz U g s' E tenv hm h)
        (sizeOf v' + 1) v' (by omega) T g s' E tenv hm h
    · simp only [Link.sig] at hm
      rcases List.mem_append.mp hm with hm | hm
      · rw [upVK_of_sort hO hTQ h fun e he hes => (hKd e he).2.1 _ hm hes.symm]
        have hc := List.all_eq_true.mp htf _ hm
        simp only [typFnEntryOk] at hc
        cases T with
        | ADTType s Ts =>
          simp only [Bool.and_eq_true] at hc
          obtain ⟨a1, a2, a3, a4⟩ := up_guarded (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl htf hGtyp
            (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
            (fun _ h => h) (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
            (by rw [hE]; exact resolve_argTys hO hc.1.1.1.1.1.1) h hf
          exact ⟨a1, a3, a2⟩
        | _ => simp at hc
      · have hold : ∀ n, UpKIH O (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) R.program (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) (L.sig R).kinds (CodeTy O R L) L.nm L.typFns n := by
          intro n w hsz U g s' E' hm h hf
          have hc := List.all_eq_true.mp htf _ hm
          simp only [typFnEntryOk] at hc
          cases U with
          | ADTType s Ts =>
            simp only [Bool.and_eq_true] at hc
            obtain ⟨a1, a2, a3, a4⟩ := up_guarded (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl htf hGtyp
              (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
              (fun _ h => h) n w hsz s Ts g s' (.Env [] []) E' Ts hm
              (resolve_argTys hO hc.1.1.1.1.1.1) h hf
            exact ⟨_, a1, a3, a2⟩
          | _ => simp at hc
        have hu := upK_guarded (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hkE hGtypK
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => rfl) hFreeH hold
          (sizeOf v' + 1) v' (by omega) T g s' E' (List.mem_append_right _ hm) h hf
        obtain ⟨a1, a2, a3⟩ := upVK_spec (up := upV L L.targs) hO hTQ hkN hm h hu
        cases E with
        | Env tps vars =>
          simp only [env_types] at hE
          subst hE
          refine ⟨has_type_openK hTW ?_ a1, a2, a3⟩
          have hc := List.all_eq_true.mp hkE _ hm
          cases T with
          | ADTType s Ts =>
            cases Ts with
            | nil => unfold closedIn; rfl
            | cons => simp [typFnEntryK] at hc
          | _ => simp [typFnEntryK] at hc
    · rw [upVK_of_sort hO hTQ h fun e he hes => (hKd e he).2.2.1 _ hm hes.symm]
      obtain ⟨a1, a2, a3⟩ := up_inv (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (fun _ => trivial) (fun _ _ _ => rfl)
        (hinvs _ hm) hE h
      exact ⟨a1, a3, a2⟩
  -- the types of the quantifiers in the bodies of functions have the same values as those of the query
  have hQty : QTysOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
      (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) := by
    have ht := htyped
    simp only [typedCheck, typedCheckW, Bool.and_eq_true] at ht
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    refine qtysOk_link hO hnq hTW hCC.1 hTQ (dataOk_of_check hsrc2.1.1.1.1) (foData_of_source hsrc) hC hdm hrm
      hrmF hLrefs (fun p hp => ?_)
      (tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys) htys
      (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1)
      (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check hsrc2.1.1.1.1) hLrefs s'
        (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
      (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl)
      (fun v => typing_true hO hTW hTQ htf hGtyp (fun _ _ _ _ _ _ _ _ _ _ => rfl) _ v (Nat.lt_succ_self _) [])
      (List.all_eq_true.mp ?_)
    · have h := ht.1.2
      rw [hLrefs, hLτ] at h
      exact List.all_eq_true.mp h p hp
    · have h := ht.2.2
      rcases hLL with rfl | rfl
      · rw [qtyOk_inBs, qtyOk_withUr (L := L0) (u := []) (f := L0.rf)]; exact h
      · rw [qtyOk_inBs, qtyOk_withRefs]; exact h
  have hUc : UconstsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
    uconstsOk_link hO hRsp hTW hCC hD hit hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R) huknd
      hLur
  -- the signature that the bodies of lemmas are lowered with
  have hSrcL : Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (linkProgram R r L0) (L.sig R).lemSig (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
    source_none hO hC.lemSig hEqS codesT_plain codeTy_clo (fun _ => trivial)
      (fun _ _ => by simp [Link.sig, LSig.lemSig, hnq]) (fun _ _ => by simp [Link.sig, LSig.lemSig, hnq])
      (fun _ _ => by simp [Link.sig, LSig.lemSig, hnq]) (by simp [Link.sig, LSig.lemSig, hnq])
      (.inr fun _ => Iff.rfl) (fun _ => rfl) (fun _ h env => closedTrue_holds (Bool.and_eq_true_iff.mp h).2 env) hQty
      hUc.lemSig (invPOk_none fun _ => rfl)
  have hInl0 : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig, hnq, Option.any_none, Bool.false_eq_true, ite_false] at h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, _, _, hl⟩
      · cases h
    · cases h
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program ∧
        ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    obtain ⟨tparams, hf⟩ := hInl0 f ps b h
    refine ⟨tparams, hf, fun ts ht => ?_⟩
    obtain ⟨_, _, hf'⟩ : ∃ pts r, lookup_fun R.funs f = .Ok (.FunDef f tparams ps pts r b) := hf
    simp only [Link.sig, hf'] at ht
    simpa using ht.symm
  -- the values of the variables of the query: those of the variables of the input, as Logos
  -- reads them, and the codes of the function values
  -- and the values of the witnesses of the quantifiers that are false, with any values for the others
  let AW0 := (Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs))
  let AW := L.allWits O R AW0
  let AWg := (Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs))
  -- and the values of the variables for the truth of quantifiers
  let WD := truthVal O R r L (Env.Env [] bs)
  let gS : Id → Value := queryVal O cd R r L bs AW AWg WD
  have key : ∃ bs',
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map gS) = .Ok bs' ∧
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs')
        (linkCT O cd R L) ∧
      (∀ y ∈ ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst), lookup_var bs' y = .Ok (gS y)) ∧
      List.Forall₂ (HasV (dataOf r)) (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map gS)
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map gS)
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, (∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true) ∨
        Inox.Bridge.qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        Inox.Bridge.QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q) ∨
        (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q).isNone ∧
          Inox.Bridge.boolAppsT q = [] ∧ ∃ n, ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) n (Env.Env [] bs') q = .Ok true) ∧
      FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      (∀ env, GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r))) ∧
      Inox.TypedTerms.LowerTruth noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (codesT O R.program cd) (CodeTy O R L)
        (L.sig R) (linkCT O cd R L) ∧
      LinkTyped O R r L0 ∧ SideRead cd O R r L (linkProgram R r L0) bs bs' ∧
      LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) R.program
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ∧
      LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program ∧
      (∃ bsI B0, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs')
        (linkCT O cd R L)) ∧
      (∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) ∧
      (∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) ∧
      Inox.Subst.ConstsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (L.lmArgsW false)
          bs' := by
    have hK0 : LinkModelCtx0 O r R L0 vs bs cd L AW0 AW AWg WD gS :=
      ⟨hO, hEC, hRsp, hty, hsrc, inferInstance, hplain, hlink, htyped, hft, hself, hfnT, hinst,
        hit, inferInstance, inferInstance, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC,
        hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ,
        hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq,
        this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ,
        hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF,
        htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU,
        hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe,
        hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW,
        htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl, hgiOk⟩
    obtain ⟨bs', hK1⟩ := linkModel_keyA hK0
    have hKR := linkModel_keyB hK1
    obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hKR.toLinkModelCtx1
    obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := id hKR
    refine ⟨bs', hbs', hEnv, hl', hvs', hvsT', ?_,
      freeOk_of_bodiesApp _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        hsrc'.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.2.1) hSafe, (fun env => by
        have hty0 : L0.guardSyms R r = L.guardSyms R r := by rcases hLL with rfl | rfl <;> rfl
        rw [hty0]
        exact guardsOk_link hO hTW hTQ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) hlinkL hLrefs hLp0 hFb0 hRCw hIL hC hRCA hILA
          (by rcases hLL with rfl | rfl <;> rfl) env),
        hTV, Inox.TypedTerms.lowerTruth_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS fun _ => hGf,
        linkTyped_link (dataOk_of_check hsrc'.1.1.1.1) hO hTW hTQ hlinkL hLrefs hLp0 hFb0 hLc hLμ
          hRCw hIL (by rcases hLL with rfl | rfl <;> exact ⟨(capInj_link hC).1, (capInj_link hC).2⟩)
          (by
            have h := lowEl_ok (cd := linkCd O R.program) hO hTW (foData_of_check hsrc'.1.1.1.1) hdm hrm hrmF hC
            rcases hLL with rfl | rfl <;> exact h), hSide, hSim, hLift, ⟨_, _, hEnv⟩, hLV, hLVF,
          hCs false bs' (fun h => by cases h) hl'⟩
    intro q' hq'
    obtain ⟨Nt0, Np0, hK3⟩ := linkModel_keyC hKR q' hq'
    have hK4 := linkModel_keyD hK3
    exact linkModel_keyG ⟨hK4, fun f0 q q'' hplow hf0 =>
      linkModel_keyF (linkModel_keyE2 (linkModel_keyE1 hK4 f0 q q'' hplow hf0))⟩
  obtain ⟨bs0, hbs0, hEnvI, hl0, hvs0, hvsT0, hsol0, hFree, hGd, hTV0, hTr0, hTy0, hSide0,
    hSim0, hLift0, hEnv0, hLV0, hLVF0, hCs0⟩ := key
  -- the functions of the failures of the applications of codes
  have hFails : ∀ p ∈ L0.nf, nfCheck R r L0 p = true ∧
      NoAnswer (appGraph cd O R L (codesT O R.program cd) (dataOf r)) p.1 p.2 :=
    nf_noAnswer hLL hnfnd
  have hGuardE : ∀ g T T' k, L.guardTy R r g = some (T, T', k) → ∀ E w,
      O.has_type (linkProgram R r L0) E w T' = true →
      GuardVal (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (some g) w true →
      ∃ u, O.has_type R.program (.Env [] []) u T = true ∧
        VK (L.sig R).cmap (codesT O R.program cd) k u w (linkCT O cd R L) := by
    intro g T T' k hf E w hw hv
    unfold Link.guardTy at hf
    split at hf
    swap
    · cases hf
    split at hf
    swap
    · cases hf
    next her =>
    split at hf
    swap
    · cases hf
    next hgp =>
    obtain ⟨hgg, he⟩ := Option.ite_none_right_eq_some.mp hf
    cases he
    cases beq_iff_eq.mp hgg
    have hD := dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)
    obtain ⟨T1, hp, hg⟩ := guardUp_link hO hnq hTW hCC.1 hTQ hD hdm hC hrm hrmF hLrefs (tysGraph_appGraph htys) htys
      (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1)
      (fun s Ts s' hm => qdOf_wf hO hD hLrefs s'
        (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
      (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl _ _ _ _ _ hgp
    cases hp
    obtain ⟨bb, hb, h⟩ := (hg E w).2 hw
    obtain ⟨u, -, -, hu, ht⟩ := h (guardVal_det hb hv) (.Env [] []) rfl
    exact ⟨u, ht.elim id fun h => Inox.Lowered.tyEq_eq _ _ _ her ▸ h.2, hu⟩
  have hLcm : (L0.sig R).cmap = (L.sig R).cmap := by rcases hLL with rfl | rfl <;> rfl
  refine ⟨_, _, hGe, hFree, hGd, List.Forall₂.imp (fun _ _ k hc =>
      hTQ.det hO (q := .has_type _ _ _ _) (k hc)) hvsT0,
    fun bs hb => ?_, ⟨L, hlinkL, rfl, by
      have hFC : L0.fnCodes O (linkCd O R.program) R = L.fnCodes O cd R := by
        rcases hLL with rfl | rfl <;> rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hOp : L0.mngC O (linkCd O R.program) R = L.mngC O cd R := by
        have h : L0.mng R = L.mng R := by rcases hLL with rfl | rfl <;> rfl
        funext t
        rw [Link.mngC, Link.mngC, hCT, h]
      rw [hLcm, hLtys, hFC, hOp]; exact tysGraph_appGraph htys, by
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hCd : CodeTy O R L0 = CodeTy O R L := by rcases hLL with rfl | rfl <;> rfl
      have hSg : (L0.accepted R r).sig R = L.sig R := hLA
      exact ⟨by rw [hCT, hCd, hSg]; exact hTr0, hTy0, hAppsT, hFails, hCodesT, hGfsT, hit,
        fun g K V h => mapConsts_graph (by rcases hLL with rfl | rfl <;> exact h), hArgsT,
        fun g h => appGraph_same (by rcases hLL with rfl | rfl <;> exact h),
        by
          have h := appArgs_link (R := R) hO hψ hψr hgtc hwac hnq
          rcases hLL with rfl | rfl <;> exact h,
        by rcases hLL with rfl | rfl <;> exact hFreeE,
        by
          have hGT : ∀ g, L0.guardTy R r g = L.guardTy R r g := fun g => by
            rcases hLL with rfl | rfl
            · exact ((guardTy_inBs (L := { L0 with ur := [] }) g).trans
                (guardTy_withUr (L := L0) (u := []) (f := L0.rf) g)).symm
            · exact ((guardTy_inBs (L := L0.withRefs R r) g).trans (guardTy_withUr (L := L0) g)).symm
          intro g T T' k h
          rw [hGT] at h
          have h := hGuardE g T T' k h
          rcases hLL with rfl | rfl <;> exact h, hq0, hAnsT,
        fun hS tenv v => by
          have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
            rcases hLL with rfl | rfl <;> rfl
          have hTF : L0.typFns = L.typFns := by rcases hLL with rfl | rfl <;> rfl
          have hNm : L0.nm = L.nm := by rcases hLL with rfl | rfl <;> rfl
          rw [hCT, hTF, hNm, hLcm]
          rw [hTF] at hS
          exact hTFt hS tenv v⟩, fun bs hb => by
      rw [hbs0] at hb; cases hb
      have hTVeq : ∀ Γ, Inox.TypedTerms.qVars R L0 Γ = Inox.TypedTerms.qVars R L Γ := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hWGeq : ∀ Γ, Inox.TypedTerms.witGroups R L0 Γ = Inox.TypedTerms.witGroups R L Γ := by
        rcases hLL with rfl | rfl <;> intro Γ <;>
          exact ((witGroups_inBs R _ _ Γ).trans (witGroups_refs R L0 _ _ Γ)).symm
      have hDG : ∀ G, DepGraph O R r L0 G = DepGraph O R r L G := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hOu : L0.outer = L.outer := by rcases hLL with rfl | rfl <;> rfl
      rw [hLcm, hTVeq, hWGeq, hCT, hOu, hDG]; exact hTV0,
      ⟨_, hLL⟩, stepGt_sub hO hTW, hSim0, hAB, hLift0, fun bs hb => by rw [hbs0] at hb; cases hb; exact hEnv0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLV0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLVF0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hCs0,
      fun bs hb c h T hc => by
        rw [hbs0] at hb; cases hb
        have hc : inLamAt R r L c h T = true := by
          simp only [inLamOk, Bool.and_eq_true] at hc
          rcases hLL with rfl | rfl <;> rw [inLamAt_inBs]
          · exact hc.1
          · exact hc.2
        unfold inLamAt at hc
        split at hc
        rotate_left
        · cases hc
        next ps b h' _ =>
        simp only [Bool.and_eq_true, sideLow] at hc
        obtain ⟨⟨-, hT⟩, ⟨hy, hcd⟩, hlow⟩ := hc
        obtain ⟨T', hT', he⟩ := Option.any_eq_true _ _ |>.mp hT
        obtain rfl := ebeq_sound he
        obtain ⟨v, m, hv, hvt⟩ := inLamTy_ok hO hRsp hTW (PerLink.res (L := L)) hSolIn hbs hT'
        obtain ⟨v', h1, -, h3, -⟩ := hSide0.1 (.inl rfl) hlow hcd hy m v hv
        have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
          rcases hLL with rfl | rfl <;> rfl
        exact ⟨v, v', h1, hvt, by rw [hLcm, hCT]; exact h3⟩,
      fun bs1 hb => by
        rw [hbs0] at hb; cases hb
        refine ⟨bs, 0, hEnvI, fun x T hx hg => ?_⟩
        obtain ⟨v, hv, ht⟩ := hVO x T hx
        refine ⟨v, hv, fun E => ?_⟩
        rcases (Bool.or_eq_true ..).mp hg with hg | hg
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
          obtain ⟨v', hv', h⟩ := bind_lookup_typed R.vars vs bs hbs hvsE x T hx
          rw [hv] at hv'; cases hv'
          exact h hg.1 hg.2 E
        · rw [ebeq_sound hg] at ht
          rw [Inox.Encoded.has_type_vars hO hTW.toAnswered (erase_erase T) _ E bs]; exact ht⟩,
      ⟨hvs0, bs0, hbs0, fun q hq => (hsol0 q hq).elim
      (fun h => h.imp fun _ h => h.imp Inox.FMono.ftruth_of_bool fun h => ⟨h.1,
        queryQ_of_fnEq hplain hq h.1, h.2⟩) fun h => h.2.2.imp fun _ h => .inl h⟩, hAnsN⟩
  · -- the variables of the witnesses that two function values differ are those of definitions that
    -- the check takes, whose arguments are where the functions differ, and whose variable is true
    rw [hbs0] at hb
    cases hb
    have hwF : ∀ {has : Bool} {t : Sig} {a b : Expr} {ws : List Id}, diffWitOk R r L has t a b ws = true → _ :=
      fun {has t a b ws} h => diffWitOk_sound hO hTW hCC (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1))
        (foData_of_source hsrc) (progData_programWithR _ _ _ _ _) hdm hrm hrmF hψ hψr hgtc hwac hnq hC hKp hEnvI
        (by rw [hLdw]; exact (hWI bs hbs).1) (fun h => chainCodeT_eq h) hSide0 h
    unfold WitsW
    dsimp only
    rw [← and_assoc]
    refine ⟨?_, fun has w hw => ?_⟩
    swap
    · -- the witnesses without failures
      simp only [witTOk, Bool.and_eq_true] at hw
      obtain ⟨n0, bg, h0, hw'⟩ := hwF (t := w.app) (a := w.a) (b := w.b) (ws := w.ws.map Prod.fst) (by
        rcases hLL with rfl | rfl <;> rw [diffWitOk_inBs]
        · exact hw.1
        · exact hw.2)
      refine ⟨n0, bg, h0, fun hb => ?_⟩
      obtain ⟨f, ca, cb, cs, h1, h2, h3, h4⟩ := hw' hb
      exact ⟨f, ca, cb, cs, h1, h2, List.forall₂_map_left_iff.mp h3, fun h => (h4 h).2⟩
    have hwL : ∀ w, witOkF R r L0 w = true → witOkAt R r L w = true := by
      intro w
      simp only [witOkF, Bool.and_eq_true]
      rcases hLL with rfl | rfl <;> rw [witOkAt_inBs]
      · exact And.left
      · exact And.right
    have hLnf : L.nf = L0.nf := by rcases hLL with rfl | rfl <;> rfl
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · -- the applications that the constraints of the query need have values, as these hold
      simp only [appOksOf, List.mem_flatMap] at ha
      obtain ⟨q, hq, ha⟩ := ha
      obtain ⟨⟨f, cs⟩, hfc, hp⟩ := List.mem_filterMap.mp ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hp
      obtain ⟨T, -, s, -, rfl⟩ := hp
      obtain ⟨n, hn⟩ := (hsol0 q hq).resolve_right fun h => by rw [h.2.1] at hfc; cases hfc
      obtain ⟨cf, x, h1, h2⟩ := query_apps (hn.imp id (fun h => h.2)) (f, cs) hfc
      exact ⟨cf, h1, n, x, h2⟩
    · -- the witnesses with failures
      obtain ⟨-, hw'⟩ := List.mem_filter.mp hw
      have hw' := hwL w hw'
      simp only [witOkAt, Bool.and_eq_true] at hw'
      obtain ⟨hnf, hw'⟩ := hw'
      obtain ⟨n0, bg, h0, hw1⟩ := hwF hw'
      -- variables have values without a condition
      have hbt : bg = true := by
        rw [show sideGuard (dataGuard (dataOf r)) (.Variable w.2.2.1.1) (.Variable w.2.2.2.1.1) =
          .And [] from rfl, fevalA, feval_andA] at h0
        cases h0; rfl
      obtain ⟨f, ca, cb, cs, h1, h2, h3, h4⟩ := hw1 hbt
      simp only [fevalA] at h1 h2
      replace h3 := List.forall₂_map_left_iff.mp h3
      cases happ : w.2.1.app with
      | true =>
        have hfl : w.1.fail = true := by
          simpa [happ] using (List.mem_filter.mp (List.mem_filter.mp hw).1).2
        refine ⟨ca, cb, cs, h1, h2, h3, _, _, .inl ⟨hfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩,
          .inl ⟨hfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩, fun h => ?_⟩
        rcases (h4 h).1 happ with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨n, x, m, y, hx, hy, hxy⟩
        · exact .inl fun e => h6 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp
            (e.symm.trans ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h5)))
        · exact .inl fun e => h5 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp
            (e.trans ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h6)))
        · exact .inr ⟨decide_eq_false fun hf => hf n x hx, decide_eq_false fun hf => hf m y hy,
            x, y, .inl ⟨happ, n, hx⟩, .inl ⟨happ, m, hy⟩, hxy⟩
      | false =>
        -- of codes, whose failures the graph answers by whether it answers the applications
        simp only [happ, Bool.false_or, List.contains_iff_mem] at hnf
        obtain ⟨gg, ff, hgg, hff, hno⟩ := (hFails (w.1.name, w.2.1.name) (hLnf ▸ hnf)).2
        obtain ⟨ba, hba, hna⟩ := hno (ca :: cs)
        obtain ⟨bb, hbb, hnb⟩ := hno (cb :: cs)
        have hs := fun P vs => sres_graph (O := O) (P := P) (vs := vs) happ
          (diffWitOk_prop hw' happ) hgg
        refine ⟨ca, cb, cs, h1, h2, h3, ba, bb, .inr ⟨1, [], fcall_of_graph hff hba⟩,
          .inr ⟨1, [], fcall_of_graph hff hbb⟩, fun h => ?_⟩
        have h5 := (h4 h).2.1 happ
        simp only [hs] at h5
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨n, x, m, y, hx, hy, hxy⟩
        · exact .inl fun e => hna.mp (e ▸ hnb.mpr h6) h5
        · exact .inl fun e => hnb.mp (e ▸ hna.mpr h5) h6
        · have hx' := (hs _ _).1 ⟨n, x, hx⟩
          have hy' := (hs _ _).1 ⟨m, y, hy⟩
          exact .inr ⟨Bool.eq_false_iff.mpr fun e => hna.mp e hx',
            Bool.eq_false_iff.mpr fun e => hnb.mp e hy', x, y,
            .inr ⟨n, [], (hx.resolve_right fun h => by rw [happ] at h; cases h.1).2⟩,
            .inr ⟨m, [], (hy.resolve_right fun h => by rw [happ] at h; cases h.1).2⟩, hxy⟩

/-- The input half without trusting the facts: a solution of the input gives a base model of
the query (`LinkModelBase`) where the link check holds, whose graph also answers the calls of no function that the
tables of the link don't name (`Link.answers`), such as a function of the query that no equation
defines and whose body is that of the function of the input matched with it. -/
theorem input_link_model_base_free {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link} [PerLink O R L0]
    (hplain : predsCheckP (linkQuants R r L0) r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hsol
  obtain ⟨G, vs', hG, hU, hGd, hT, hWv, hL, hS, hAns⟩ :=
    input_link_model_base_core hO hEC hRsp hty hsrc hplain hlink htyped hft hself hfnT hinst hit hTW hTQ vs hWI hsol
  exact ⟨G, vs', ⟨hG, hU, hGd,
    fun ht => hT.imp fun _ _ k => k (.inl (List.isEmpty_iff.mp ht)),
    hWv, hL, hS⟩, hAns⟩

/-- The constructors that a link matches with one of the query are the same. -/
theorem ctorInj_link {R : InputRead} {r : TermSteps} {L : Link}
    (hlink : linkCheck R r L = true) :
    ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d := by
  have hlink := linkCheckAt_accepted hlink
  have hc : (L.sig R).ctors = ((L.accepted R r).sig R).ctors := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  change ∀ c θ d θ' c', (L.sig R).ctors c θ = some c' → (L.sig R).ctors d θ' = some c' → c = d
  rw [hc]
  generalize L.accepted R r = L at hlink
  unfold linkCheckAt linkCheckWith linkCheckOn qArms at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
  intro c θ d θ' c' hc hd
  change L.ctorAt R c θ = some c' at hc
  change L.ctorAt R d θ' = some c' at hd
  unfold Link.ctorAt at hc hd
  split at hc
  swap
  · cases hc
  split at hd
  swap
  · cases hd
  have hk := (hκ _ (mem_of_lookupB hc) _ (mem_of_lookupB hd)).1
  simp only [hc, hd] at hk
  simpa using hk

end Inox.Joined
