/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.CaptureKinds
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

/-- The lowerings of the variables that a lambda captures have the values that stand for theirs. -/
theorem capArgs_eval {S : LSig} {G : Graph} {O : Oracle} {P : Program} {C : Codes}
    {Cd : Vals} {CT : DCodes} {Γ : Id → Option (Expr × LK)} {bs bs' : List Binding}
    (hEnv : EnvOk G O P S.cmap C S.kinds Cd 0 Γ (Env.Env [] bs) (Env.Env [] bs') CT) {c : Id} :
    ∀ {l : List (Id × Id)} {as : List Expr}, List.Forall₂ (CapArg S c Γ) l as →
      ∃ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars (Env.Env [] bs)) p.1 = .Ok w ∧
          Inox.Lowered.LamArgV CT S C Cd c p.1 w v) l vs ∧
        ∀ f : Int, 0 ≤ f → feval_list G O P f (Env.Env [] bs') as = .Ok vs
  | [], [], .nil => ⟨[], .nil, fun f _ => by simp [feval_listA]⟩
  | p :: l, a :: as, .cons ⟨a0, k0, hk, ha⟩ hr => by
    obtain ⟨vs, h1, h2⟩ := capArgs_eval hEnv hr
    obtain ⟨w, hw, hH, w', hv, he⟩ := hEnv _ _ _ hk
    rcases capAt_spec ha with ⟨rfl, rfl⟩ | ⟨n, hK, rfl, rfl⟩
    · exact ⟨w' :: vs, .cons ⟨w, hw, hH, hv⟩ h1, fun f hfB => by
        simp only [feval_listA, he f hfB, h2 f hfB]⟩
    · cases hH with
      | @bv _ _ x hb =>
        rw [vk_prim_eq hv rfl] at he
        refine ⟨.BVV false n x :: vs, .cons ⟨_, hw, ?_⟩ h1, fun f hfB => by
          simp only [feval_listA, unsigned_of he f hfB, h2 f hfB]⟩
        rw [LamArgV, show S.lamKind c _ = _ from hK]
        exact ⟨.sbv hb, _, rfl, rfl, hb⟩

/-- The closure that a function value of the dispatcher `h` is lowered to, of the parameters
`fnParams`, has the code of the function value at the type of `h`: where an integer that is no code
stands for a function value of this type too, this is so of a closure with the code of the value. -/
theorem vk_fn_code {O : Oracle} {R : InputRead} {L : Link} (hCC : ClassCd O R.program cd) {h : Id}
    {n : Nat} {v v' : Value} (hc : ∃ ps b e, v = .ClosureV ps b e)
    (hv : VK (L.sig R).cmap (codesT O R.program cd) (.fn h n) v v' (linkCT O cd R L))
    (hq : L.jfTy (erase (L.dTy R h)) = true → ∃ ps, v' = mkClo h ps (cd (L.dTy R h) v))
    (hp : ∀ h ps j, v' = mkClo h ps j → ps = fnParams ps.length) :
    v' = mkClo h (fnParams n) (cd (L.dTy R h) v) := by
  obtain ⟨ps, b, e, rfl⟩ := hc
  obtain ⟨j, qs, B, hj, hB, rfl, -, hl⟩ := vk_fn_inv hv
  have hqs := hp h qs j rfl
  rw [Inox.Simplified.param_ids_length] at hl
  rw [hl] at hqs
  have hct := (codesAt_inv hj hB).2
  simp only [linkCT, decide_eq_true_eq] at hct
  have he : j = cd (L.dTy R h) (.ClosureV ps b e) := by
    rcases hct with ⟨T, hT, rfl⟩ | ⟨hqf, -⟩
    · obtain ⟨-, c, hcd, -⟩ := hCC
      rw [hcd]
      simp only [hT]
    · obtain ⟨ps', he⟩ := hq hqf
      exact mkClo_inj he
  rw [hqs, he]

theorem ansTy_spec {L : Link} {R : InputRead} {r : TermSteps} {U T' : Ty}
    (h : L.ansTy R r U T' = true) :
    resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ T' = .IntegerType ∧ fnRes L.fg U = none := by
  simp only [Link.ansTy, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  refine h.imp id fun ⟨⟨h1, h2⟩, h3⟩ => ?_
  cases U <;> cases T' <;> simp at h1 h2; exact ⟨⟨_, _, rfl⟩, rfl, h3⟩

/-- The values that the graph answers are of the type that `Link.ansTy` allows. -/
theorem appGraph_ans {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {r : TermSteps}
    (hF : FoData (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    {h : Id} {Ts : List Ty} {U T' : Ty} (hT : L.appTy R h = some (.FunctionType Ts U))
    (hr : L.ansTy R r U T' = true) (gg : List Value → Result Value) (vs : List Value) (v : Value)
    (hg : appGraph cd O R L C (dataOf r) h = some gg) (hv : gg vs = .Ok v) :
    HasV (dataOf r) v T' := by
  have hr := ansTy_spec hr
  rw [appGraph_app hT (hr.elim fnRes_resOk (·.2.2)), Option.some.injEq] at hg
  subst hg
  rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, rfl, -⟩
  · exact appFun_ty hdm hF (dataHasV_link hdm hF hrm) (lowHasV_link hF hrf) hr vs v hv
  · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
    simp [HasV]

/-- Results that `Link.injTy` takes are of one class where they are lowered to one SMT value. -/
theorem injTy_resInj {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} {Pq : Program} (hD : DataOk (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {k : LK} {U T' : Ty} (h : L.injTy R r k U T' = true) :
    ResInj O R.program (L.sig R).cmap (L.sig R).kinds (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) (dataOf r) k U (HasV (dataOf r) · T') := by
  simp only [Link.injTy, Bool.and_eq_true, Bool.or_eq_true] at h
  have hT' := eqTy_of_check hD h.1.2
  have hE : IsExt R.program := by simp [IsExt, InputRead.program, h.1.1]
  rcases h.2 with ⟨hk, hU⟩ | ⟨hS, hk⟩
  · exact resInj_eqK hO hTW hEC hE hD hPD (eqK_link hO hKp _ hk) hU hT'
  · intro a c x y _ _ ta tc vx vy tx ty he
    exact classOk_csame hK hC hS hk ta tc vx vy ((trV_canonD_eq hD hT' tx ty).1 he)

/-- A witness of `witFOk` is one at the values that the link gives the variables of the query,
where those of the input are where the expressions of `Link.dw` differ. -/
theorem witFOk_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    {Pq : Program} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {bs bs' : List Binding}
    (hEnv : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq (L.sig R).cmap (codesT O R.program cd)
      (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hdw : ∀ p ∈ L.dw, DiffAt O R.program R.total bs p)
    (hcd : ∀ {T : Ty} {a b : Value}, CSame O R.program (erase T) a b → cd T a = cd T b)
    (hS : SideRead cd O R r L bs bs') {w : WitF} (h : witFOk R r L w = true) :
    ∃ ca cb cs, lookup_var bs' w.2.2.1.1 = .Ok ca ∧ lookup_var bs' w.2.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var bs' q.1 = .Ok c) w.2.2.2.2 cs ∧
      (trV (dataOf r) ca ≠ trV (dataOf r) cb →
        ((Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq ca cs ∧
          ¬Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq cb cs) ∨
        (¬Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq ca cs ∧
          Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq cb cs) ∨
        ∃ n x m y, fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n ca cs = .Ok x ∧
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m cb cs = .Ok y ∧
          trV (dataOf r) x ≠ trV (dataOf r) y) ∧
        (R.total = true → ∃ n x m y,
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n ca cs = .Ok x ∧
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m cb cs = .Ok y ∧
          trV (dataOf r) x ≠ trV (dataOf r) y)) := by
  unfold witFOk at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  next g hg =>
  split at h
  rotate_left
  · cases h
  next ks k Ts U ha hT =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, sideLow] at h
  obtain ⟨⟨⟨hinj, hr⟩, hargs⟩, ⟨f1, f2, ys, Tw⟩, hm, ⟨⟨hys, hTw⟩, ⟨hy1, hc1⟩, hl1⟩, ⟨hy2, hc2⟩, hl2⟩ := h
  simp only at hys hTw hl1 hl2 hc1 hc2
  subst hys
  obtain ⟨fl, fv, gv, xs, hf, hg, hxs, hd⟩ := hdw _ hm
  simp only at hf hg hxs
  -- the two function values and their closures, and the arguments
  obtain ⟨fv', hfl', hfk, hfv, hfq⟩ := hS.1 hl1 hc1 hy1 fl fv hf
  obtain ⟨gv', hgl', hgk, hgv, hgq⟩ := hS.1 hl2 hc2 hy2 fl gv hg
  have hclo : ∀ {v : Value}, Has (L.sig R).kinds (CodeTy O R L) (.fn g ks.length) v →
      ∃ ps b e, v = .ClosureV ps b e := by
    intro v hk
    cases hk with
    | fn hc => obtain ⟨T, -, hP, -⟩ := hc; exact funPlain_closure hP
  have hfc := hclo hfk
  have hgc := hclo hgk
  obtain ⟨xs', hxs', hlen, hxk, hxv⟩ := witArgsOk_spec hEnv hargs hxs
  -- the values that the graph answers are of the type of the results of the query
  have hret := appGraph_ans hF hdm hrm hrf (C := codesT O R.program cd) (cd := cd) (O := O) hT hr
  refine ⟨fv', gv', xs', hfl', hgl', List.forall₂_map_left_iff.mp hxs', fun hne => ?_⟩
  -- the results are of the type of the graph
  replace hd := hd.imp_left fun ⟨Ts0, U0, h0, h⟩ => by
    rw [Inox.Lowered.tyEq_eq _ _ _ hTw] at h0
    simp only [erase, Ty.FunctionType.injEq] at h0
    exact h0.2 ▸ h
  -- function values of one class have one code, so that their closures are equal
  replace hd := hd.resolve_right fun hc => hne <| by
    have he : cd (L.dTy R g) fv = cd (L.dTy R g) gv := hcd <| by
      rw [Link.dTy, hT, Option.getD_some, ← Inox.Lowered.tyEq_eq _ _ _ hTw]
      exact hc
    rw [vk_fn_code hCC hfc hfv hfq (hS.2.1 hy1 hfl'), vk_fn_code hCC hgc hgv hgq (hS.2.1 hy2 hgl'), he]
  have hA := appsBoth_link hO hTW hCC hdm hψ hψr hgt hwa hC.ctorInj (dataFo_link L R) ha
  have hinj' := injTy_resInj hO hEC hTW hCC.1 hD hPD hC.ctorInj hKp hinj
  exact witF_apps hA hA hinj' hret hret rfl rfl hfc hgc hfk hgk hfv hgv
      hlen hxk hxv hd

/-- A witness of `witCOk` is one at the values that the link gives the variables of the query, where
those of the input are where the expressions of `Link.dw` differ: the graph answers the call with the
code of one of the two function values and not that with the other, or it answers both, as it does
where functions are total, with different values. -/
theorem witCOk_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    {Pq : Program} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {bs bs' : List Binding}
    (hEnv : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq (L.sig R).cmap (codesT O R.program cd)
      (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hdw : ∀ p ∈ L.dw, DiffAt O R.program R.total bs p)
    (hcd : ∀ {T : Ty} {a b : Value}, CSame O R.program (erase T) a b → cd T a = cd T b)
    (hS : SideRead cd O R r L bs bs') {w : WitF} (h : witCOk R r L w = true) :
    ∃ ca cb cs, lookup_var bs' w.2.2.1.1 = .Ok ca ∧ lookup_var bs' w.2.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var bs' q.1 = .Ok c) w.2.2.2.2 cs ∧
      (trV (dataOf r) ca ≠ trV (dataOf r) cb →
        ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) w.2.1.name = some gg ∧
          (((¬∃ x, gg (ca :: cs) = .Ok x) ∧ ∃ y, gg (cb :: cs) = .Ok y) ∨
            ((∃ x, gg (ca :: cs) = .Ok x) ∧ ¬∃ y, gg (cb :: cs) = .Ok y) ∨
            ∃ x y, gg (ca :: cs) = .Ok x ∧ gg (cb :: cs) = .Ok y ∧
              trV (dataOf r) x ≠ trV (dataOf r) y) ∧
          (R.total = true → ∃ x y, gg (ca :: cs) = .Ok x ∧ gg (cb :: cs) = .Ok y ∧
            trV (dataOf r) x ≠ trV (dataOf r) y)) := by
  unfold witCOk at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  next ks k Ts U ha hT =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hinj, hr⟩, hargs⟩, ⟨f1, f2, ys, Tw⟩, hm, ⟨⟨hys, hTw⟩, hl1⟩, hl2⟩ := h
  simp only at hys hTw hl1 hl2
  subst hys
  obtain ⟨fl, fv, gv, xs, hf, hg, hxs, hd⟩ := hdw _ hm
  simp only at hf hg hxs
  -- the two function values and their codes, and the arguments
  obtain ⟨fv', hfl', hfk, hfv, hfc⟩ := hS.2.2 hl1 fl fv hf
  obtain ⟨gv', hgl', hgk, hgv, hgc⟩ := hS.2.2 hl2 fl gv hg
  obtain ⟨xs', hxs', -, hxk, hxv⟩ := witArgsOk_spec hEnv hargs hxs
  refine ⟨fv', gv', xs', hfl', hgl', List.forall₂_map_left_iff.mp hxs', fun hne => ?_⟩
  -- the results are of the type of the graph
  replace hd := hd.imp_left fun ⟨Ts0, U0, h0, h⟩ => by
    rw [Inox.Lowered.tyEq_eq _ _ _ hTw] at h0
    simp only [erase, Ty.FunctionType.injEq] at h0
    exact h0.2 ▸ h
  -- function values of one class have one code
  replace hd := hd.resolve_right fun hc => hne <| by
    have he : cd (L.dTy R w.2.1.name) fv = cd (L.dTy R w.2.1.name) gv := hcd <| by
      rw [Link.dTy, hT, Option.getD_some, ← Inox.Lowered.tyEq_eq _ _ _ hTw]
      exact hc
    rw [hfc, hgc, he]
  -- the values that the graph answers are of the type of the results of the query
  have hret := appGraph_ans hF hdm hrm hrf (C := codesT O R.program cd) (cd := cd) (O := O) hT hr
  have hinj' := injTy_resInj hO hEC hTW hCC.1 hD hPD hC.ctorInj hKp hinj
  exact witC_apps
    (appsBoth_link hO hTW hCC hdm hψ hψr hgt hwa hC.ctorInj (dataFo_link L R) ha)
    hinj' hret hfk hgk hfv hgv hxk hxv hd

/-- A function that the graph answers is called with its answer. -/
theorem fcall_of_graph {G : Graph} {O : Oracle} {P : Program} {f : Id}
    {gg : List Value → Result Value} (hg : G f = some gg) {vs : List Value} {v : Value}
    (hv : gg vs = .Ok v) : fcall G O P 1 f [] [] vs = .Ok v := by
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hg]
  exact hv

/-- The checks of the link on constructors and fields are sound for the program of the query. -/
theorem ctors_link {R : InputRead} {r : TermSteps} {L L0 : Link}
    (hLrefs : L0.refinements R = L.refinements R)
    (hctors : ∀ p ∈ L.κ, (match L.κ.lookup p.1 with
      | some c' => ctorCheck (L.sig R) R.ctors R.sorts
          ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) p.1.2 p.1.1 c'
      | none => true) = true)
    (hκ : ∀ p ∈ L.κ, ∀ q ∈ L.κ,
      ((!(L.κ.lookup p.1 == L.κ.lookup q.1) || p.1.1 == q.1.1) &&
        (p.1.1 != q.1.1 || ctorsApart (dataOf r) (L.κ.lookup p.1) (L.κ.lookup q.1))) = true)
    (hσ : ∀ p ∈ L.σ, ∀ q ∈ L.σ,
      (!(p.1.1 == q.1.1 && (L.sig R).fields p.1.1 p.1.2 == (L.sig R).fields p.1.1 q.1.2) ||
        p.1.2 == q.1.2) = true)
    (hfk : ∀ p ∈ L.κ, (match lookup_ctor R.ctors p.1.1 with
      | .Ok (.Constructor _ _ fs) =>
        (L.instFields R p.1.2 fs).all
          (fieldKindOk ((L.sig R).fieldKinds p.1.2) (L.fieldKind R p.1.2))
      | _ => true) = true)
    (htdc : ∀ t ∈ L.td, tdCtorCheck ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
      ((dataOf r).map fun d => .Sort d.name [] none none) t.2.1 t.2.2 = true) :
    Ctors R.program (linkProgram R r L0) (L.sig R) := by
  refine
    { ctor := fun c θ c' hc => ?_, ctorInj := fun c θ d θ' c' hc hd => ?_,
      ctor1 := fun c c' hc θ => ?_, fieldInj := fun i f g f' hf hg => ?_,
      field1 := fun f f' hf i => ?_, targs := fun c s θ ks hk => ?_,
      kinds := fun c s θ ks hk => ?_, inv := fun c p fs B hv => ?_,
      noEq := sortEq_programWithR _ _ _ _, elFields := fun c s θ ks hk hs => link_eqKinds hk hs,
      eqCl := (link_clKinds L R).2.1, clFields := (link_clKinds L R).2.2,
      partialP := fun _ => by simp [linkProgram, programWithR, partialFns],
      totalP := fun h => by simp [Link.sig] at h; simp [InputRead.program, partialFns, h],
      quotF := fun _ _ _ h => by simp [Link.sig] at h,
      noInv := fun hp c θ c' hc hi => ?_, tctor := fun c fs h => ?_, shapes := shapesAll_link R L }
  · have hc0 := hc
    simp only [Link.sig, Link.ctorAt] at hc0
    split at hc0
    swap
    · cases hc0
    next c0 s fs h1 =>
    obtain ⟨_, _, _, he⟩ := lookup_ctor_mem h1
    cases he
    have hk := hctors ((c, L.nm s θ), c') (mem_of_lookupB hc0)
    simp only [hc0] at hk
    unfold ctorCheck at hk
    rw [h1] at hk
    split at hk
    · next c0 s fs c1 s' fs' h1' h2 =>
      cases h1'
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨⟨-, rfl⟩, hs'⟩, hfs⟩ := hk
      rw [← hLrefs] at h2
      refine ⟨L.nm s θ, fs, fs', ⟨s, h1⟩, ctorOf_of h2 hs'.1, fieldsOk_of hfs, fun s'' ks hks => ?_⟩
      obtain ⟨fs2, h1', hnm, -⟩ := link_kinds_inv hks
      rw [h1] at h1'
      simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at h1'
      rw [h1'.1, hnm]
    · cases hk
  · simp only [Link.sig, Link.ctorAt] at hc hd
    split at hc
    swap
    · cases hc
    split at hd
    swap
    · cases hd
    have hk := (Bool.and_eq_true_iff.mp (hκ _ (mem_of_lookupB hc) _ (mem_of_lookupB hd))).1
    simpa [hc, hd] using hk
  · simp only [Link.sig] at hc
    split at hc
    · next h1 =>
      split at hc
      · next h2 => simp only [Link.sig, Link.ctorAt, h1, nm_oneInst h2]; exact hc
      · cases hc
    · cases hc
  · have hf0 : L.σ.lookup (i, f) = some f' := hf
    have hg0 : L.σ.lookup (i, g) = some f' := hg
    have hk := hσ _ (mem_of_lookupB hf0) _ (mem_of_lookupB hg0)
    simpa [Link.sig, hf0, hg0] using hk
  · simp only [Link.sig] at hf ⊢
    split at hf
    swap
    · cases hf
    split at hf
    swap
    · cases hf
    next hall =>
    cases hf
    have hall := List.all_eq_true.mp hall
    constructor
    · rcases h : L.σ.lookup (i, f) with _ | g'
      · exact .inr rfl
      · have := hall _ (mem_of_lookupB h)
        simp only [beq_self_eq_true, Bool.true_beq, beq_iff_eq, Bool.and_eq_true, bne_self_eq_false,
          Bool.false_or] at this
        refine .inl ⟨by rw [this.1], fun k hk => ?_⟩
        have hk : L.fieldKindAt R i f = some k := hk
        simpa [hk] using this.2
    · intro g h
      simpa using (Bool.and_eq_true_iff.mp (hall _ (mem_of_lookupB h))).1
  · obtain ⟨-, -, -, rfl, -⟩ := link_kinds_inv hk
    rfl
  · obtain ⟨fs, h2, hnm, rfl, rfl⟩ := link_kinds_inv hk
    obtain ⟨c', h1⟩ := link_kinds_κ hk
    have hf := hfk ((c, s), c') (mem_of_lookupB h1)
    simp only [h2] at hf
    exact ⟨fs, ⟨_, h2⟩, fieldKinds_instFields (fieldKinds_of hf)⟩
  · simp only [Link.sig] at hv
    split at hv
    · next c0 s fs0 h1 =>
      split at hv
      · next s0 tps inv eq h2 =>
        split at hv
        · next g tps' p0 _ _ B0 h3 =>
          split at hv
          · next hg =>
            subst hg
            simp only [Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl, rfl⟩ := hv
            exact ⟨_, _, _, _, _, _, c0, s, s0, tps, eq, g, tps', rfl, h1, h2, ⟨_, _, h3⟩⟩
          · cases hv
        · cases hv
      · cases hv
    · cases hv
  · simp only [Link.sig, Link.ctorAt] at hc
    split at hc
    swap
    · cases hc
    have hk := hctors _ (mem_of_lookupB hc)
    simp only [hc] at hk
    exact ctorCheck_ctorOf hk hp hi
  · simp only [Link.sig, Option.map_eq_some_iff] at h
    obtain ⟨⟨y, c1, fs1⟩, hf, hfs⟩ := h
    have hc1 := List.find?_some hf
    simp only [beq_iff_eq] at hc1 hfs
    subst hc1 hfs
    have hm := htdc _ (List.mem_of_find?_eq_some hf)
    rw [← hLrefs] at hm
    exact tdCtorCheck_sound hm

theorem nfCheck_congr (R : InputRead) (r : TermSteps) {L L' : Link} (h : L'.appTy R = L.appTy R)
    (h1 : L'.υ = L.υ ∧ L'.mg = L.mg ∧ L'.cs = L.cs ∧ L'.fps = L.fps ∧ L'.lm = L.lm ∧ L'.lc = L.lc ∧
      L'.lf = L.lf ∧ L'.tysAll = L.tysAll ∧ L'.gf = L.gf ∧ L'.φ = L.φ) :
    nfCheck R r L' = nfCheck R r L := by
  funext ⟨f, g⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h1
  simp only [nfCheck, h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- The variables of the query that witness the parameters of quantifiers, with the values of the
witnesses where the variables of the input have the values `bs`. -/
noncomputable def Link.witBs (O : Oracle) (R : InputRead) (L : Link) (bs : List Binding) :
    List Binding :=
  ((Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs))).map
    fun p => .Binding p.1 p.2

theorem lookup_witBs {l : List (Id × Value)} (hn : (l.map Prod.fst).Nodup) {y : Id} {v : Value}
    (h : (y, v) ∈ l) : lookup_var (l.map fun p => .Binding p.1 p.2) y = .Ok v := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, lookup_var]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : y ≠ p.1 := fun he => hn.1 (he ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      rw [dite_eq_right hne]
      exact ih hn.2 h

theorem lookup_bound_append {vs ws : List Binding} {xs : List Id} {us : List Value} {y : Id}
    (hb : bind_all xs us = .Ok vs) (h : y ∉ xs) :
    lookup_var (vs ++ ws) y = lookup_var ws y := by
  induction xs generalizing us vs with
  | nil =>
    cases us with
    | nil => simp only [bind_all, Result.Ok.injEq] at hb; subst hb; rfl
    | cons _ _ => simp [bind_all] at hb
  | cons x xs ih =>
    cases us with
    | nil => simp [bind_all] at hb
    | cons u us =>
      simp only [bind_all] at hb
      split at hb
      · next bs hbs =>
        cases hb
        simp only [List.mem_cons, not_or] at h
        simp only [List.cons_append, lookup_var]
        rw [dite_eq_right h.1]
        exact ih hbs h.2
      · cases hb
      · cases hb

/-- The functions of the failures of the applications of codes are those of the link of the graph. -/
theorem nf_noAnswer {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {C : Codes}
    {D : List Data} {bs : List Binding}
    (hLL : L = { L0 with ur := [] }.withInBs bs ∨ L = (L0.withRefs R r).withInBs bs)
    (hnf : (L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true) :
    ∀ p ∈ L0.nf, nfCheck R r L0 p = true ∧ NoAnswer (appGraph cd O R L C D) p.1 p.2 := by
  intro p hp
  have h : nfCheck R r L = nfCheck R r L0 ∧ L.nf = L0.nf := by
    rcases hLL with rfl | rfl <;>
      exact ⟨nfCheck_congr R r rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [← h.2] at hp
  obtain ⟨gg, ff, _, _, h1, h2, -, h3⟩ :=
    nf_graph_check (cd := cd) (O := O) (C := C) (D := D) hnf.1 hp (hnf.2 p hp)
  exact ⟨h.1 ▸ hnf.2 p hp, gg, ff, h1, h2, h3⟩

theorem dataWit_congr {S S' : LSig} (hs : S.dsorts = S'.dsorts) (hi : S.instOf = S'.instOf) :
    (dataWit S, S.instOf) = (dataWit S', S'.instOf) := by
  refine Prod.ext (funext₂ fun s tps => ?_) hi
  simp only [dataWit, hs]

/-- The witnesses of the query are the same for a link with other refinements of results. -/
theorem witGroups_refs (R : InputRead) (L : Link) (ur : List (Id × List Id × Id × Expr))
    (rf : List Id) (Γ : List (Id × Ty)) :
    Inox.TypedTerms.witGroups R { L with ur := ur, rf := rf } Γ = Inox.TypedTerms.witGroups R L Γ := by
  refine Inox.TypedTerms.witGroups_congr (L := { L with ur := ur, rf := rf }) (L' := L)
    (dataWit_congr ?_ ?_) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The witnesses of the query are the same for a link with another solution of the input. -/
theorem witGroups_inBs (R : InputRead) (L : Link) (bs : List Binding) (Γ : List (Id × Ty)) :
    Inox.TypedTerms.witGroups R (L.withInBs bs) Γ = Inox.TypedTerms.witGroups R L Γ := by
  refine Inox.TypedTerms.witGroups_congr (L := L.withInBs bs) (L' := L)
    (dataWit_congr ?_ ?_) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The constructors of a signature are those of the signature at other types of the type
parameters. -/
theorem lookup_ne_none_of_mem {β : Type} : ∀ {l : List (Id × β)} {a : Id} {b : β}, (a, b) ∈ l →
    l.lookup a ≠ none
  | (c, d) :: l, a, b, h => by
    simp only [List.lookup]
    split
    · simp
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hne
      · exact lookup_ne_none_of_mem h

theorem ctors_at {Ps P : Program} {S : LSig} (hC : Inox.Lowered.Ctors Ps P S) (Θ : List (Id × Ty)) :
    Inox.Lowered.Ctors Ps P (S.at Θ) := { hC with }

theorem source_at {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : Inox.Lowered.Source Gs G O Ps P S C Cd CT) (Θ : List (Id × Ty)) :
    Inox.Lowered.Source Gs G O Ps P (S.at Θ) C Cd CT := { h with }

theorem valuesOk_at {CT : DCodes} {S : LSig} {C : Codes} {Cd : Vals} {Gs G : Graph} {O : Oracle}
    {Ps : Program} (h : Inox.Lowered.ValuesOk CT S C Cd Gs G O Ps) (Θ : List (Id × Ty)) :
    Inox.Lowered.ValuesOk CT (S.at Θ) C Cd Gs G O Ps := { h with }

theorem upOk_at {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {up : Value → Value} {M : List (Id × List Ty × Id)} {CT : DCodes}
    (h : UpOk G O Ps P S C Cd up M CT) (Θ : List (Id × Ty)) : UpOk G O Ps P (S.at Θ) C Cd up M CT :=
  { h with }

/-- The type parameters of the signature of the link are types of their own where no type is bound. -/
theorem Link.sig_tyOk0 (L : Link) (R : InputRead) {O : Oracle} (hO : O.Sound) : TyOk0 O (L.sig R) :=
  fun _ he => tyOk_abs hO _ he

end Inox.Joined
