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
public import Inox.Joined.LamDet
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

/-- The tables that the program of the checks of the link accepts are tables of the input: it has
the functions and the datatypes of the input, and no interpretation. -/
theorem gtOk_sorted_program (R : InputRead) {GT : List (Callee × List Ty × List Ty × Ty)}
    (h : GTOk R.sorted GT) : GTOk R.program GT := by
  intro q hq
  have h := h q hq
  obtain ⟨c, tps, Ts, U⟩ := q
  cases c with
  | DefinedFun g => exact h
  | UninterpretedFun f =>
    obtain ⟨-, _, _, _, _, _, _, hl, -⟩ := h
    simp [InputRead.sorted, pIs, lookup_interpretation] at hl
  | Assumption p σ Γ => exact h

/-- The functions of the input are partial where the signature of the link doesn't say they are total. -/
theorem link_partial (L : Link) (R : InputRead) (h : (L.sig R).total = false) :
    partialFns R.program = true := by
  simp [Link.sig] at h; simp [InputRead.program, partialFns, h]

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
theorem injTy_resInj {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} {Pq : Program} (hD : DataOk (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {k : LK} {U T' : Ty} (h : L.injTy R r k U T' = true) :
    ResInj O R.program (L.sig R).cmap (L.sig R).kinds (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) (dataOf r) k U (HasV (dataOf r) · T') := by
  simp only [Link.injTy, Bool.and_eq_true, Bool.or_eq_true] at h
  have hT' := eqTy_of_check hD h.1
  rcases h.2 with ⟨⟨hk, hU⟩, hUk⟩ | ⟨⟨hS, hk⟩, hf⟩
  · exact resInj_eqK hO hD hPD (eqK_link hO hKp _ hk) hU hUk hT'
  · intro a c x y _ _ ta tc vx vy tx ty he
    exact classOk_csame hO hK hC hS hk ta tc vx vy
      ((trV_canonD_eq hD hT' tx ty (noFin_hasV hf tx) (noFin_hasV hf ty)).1 he)

/-- A function that the graph answers is called with its answer. -/
theorem fcall_of_graph {G : Graph} {O : Oracle} {P : Program} {f : Id}
    {gg : List Value → Result Value} (hg : G f = some gg) {vs : List Value} {v : Value}
    (hv : gg vs = .Ok v) : fcall G O P 1 f [] [] vs = .Ok v := by
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hg]
  exact hv

/-- A call of a function that the graph answers has its answer. -/
theorem graph_of_fcall {G : Graph} {O : Oracle} {P : Program} {f : Id}
    {gg : List Value → Result Value} (hg : G f = some gg) {vs : List Value} {n : Int} {v : Value}
    (hv : fcall G O P n f [] [] vs = .Ok v) : gg vs = .Ok v := by
  rw [fcallA] at hv
  split at hv
  · cases hv
  · rw [hg] at hv
    exact hv

/-- The results of the calls of a function that the graph answers are its answers. -/
theorem sres_graph {G : Graph} {O : Oracle} {P : Program} {t : Sig} (ha : t.app = false)
    (hp : t.prop = false) {gg : List Value → Result Value} (hg : G t.name = some gg)
    {vs : List Value} : (∃ n x, SRes G O P n t vs x) ↔ ∃ x, gg vs = .Ok x := by
  refine ⟨fun ⟨n, x, h⟩ => ?_, fun ⟨x, h⟩ => ⟨1, x, .inl ⟨hp, fcall_of_graph hg h⟩⟩⟩
  rcases h with h | h
  · exact ⟨x, graph_of_fcall hg h.2⟩
  · rw [ha] at h; cases h.1

/-- The function of a witness of codes is not a predicate. -/
theorem diffWitOk_prop {R : InputRead} {r : TermSteps} {L : Link} {t : Sig} {a b : Expr}
    {ws : List Id} {has : Bool} (h : diffWitOk R r L has t a b ws = true) (ha : t.app = false) : t.prop = false := by
  unfold diffWitOk at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  split at h
  rotate_left
  · cases h
  simp only [ha, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.1.2

/-- The code that a function value is lowered to is its code, where what it is lowered to is a code. -/
theorem vk_isCode {O : Oracle} {R : InputRead} {L : Link} (hCC : ClassCd O R.program cd) {h : Id}
    {v v' : Value} (hH : Has (L.sig R).kinds (CodeTy O R L) (.code h) v)
    (hv : VK (L.sig R).cmap (codesT O R.program cd) (.code h) v v' (linkCT O cd R L))
    (hc : IsCode cd O R.program (L.dTy R h) v') : v' = .IntV (cd (L.dTy R h) v) := by
  obtain ⟨ps, b, e, j, B, rfl, rfl, hj, hB⟩ := Inox.Lowered.vk_code_clo hv
  obtain ⟨T', w, hT, hw, rfl⟩ := isCode_kindVal (k := .code h) hc
  obtain ⟨-, c, hcd, -⟩ := hCC
  subst hcd
  rcases (standsFor_codesAt hj hB) with ⟨T, hT', he⟩ | ⟨-, -, hn⟩
  · simp only [hT'] at he
    simp only [he]
  · exact absurd rfl (hn T' w hT hw)

/-- `vk_fn_code`, or that the code that a function value is lowered to is its code. -/
theorem vk_side_code {O : Oracle} {R : InputRead} {L : Link} (hCC : ClassCd O R.program cd)
    {a : Bool} {h : Id} {n : Nat} {v v' : Value} (hc : ∃ ps b e, v = .ClosureV ps b e)
    (hv : VK (L.sig R).cmap (codesT O R.program cd) (sideKind a h n) v v' (linkCT O cd R L))
    (hq : L.jfTy (erase (L.dTy R h)) = true → codeVal (sideKind a h n) v' (cd (L.dTy R h) v))
    (hp : a = true → ∀ h ps j, v' = mkClo h ps j → ps = fnParams ps.length) :
    v' = if a then mkClo h (fnParams n) (cd (L.dTy R h) v) else .IntV (cd (L.dTy R h) v) := by
  cases a with
  | true => exact vk_fn_code hCC hc hv hq (hp rfl)
  | false =>
    obtain ⟨ps, b, e, j, B, rfl, rfl, hj, hB⟩ := Inox.Lowered.vk_code_clo hv
    have hct := (codesAt_inv hj hB).2
    simp only [linkCT, decide_eq_true_eq] at hct
    rcases hct with ⟨T, hT, rfl⟩ | ⟨hqf, -⟩
    · obtain ⟨-, c, hcd, -⟩ := hCC
      rw [hcd]
      simp only [hT]
      rfl
    · exact hq hqf

/-- What `SideRead` gives of an expression `e` of the input that is lowered to an expression `e'` of the
query (`sideLowE`). -/
theorem sideLowE_read {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} {Pq : Program}
    {bs bs' : List Binding} (hS : SideRead cd O R r L Pq bs bs') {a : Bool} {h : Id} {n : Nat}
    {e e' : Expr} (he : sideLowE R r L h (sideKind a h n) e e' = true) {fuel : Int} {v : Value}
    (hv : feval noGraph O R.program fuel (.Env [] bs) e = .Ok v) :
    ∃ m v', feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m (.Env [] bs') e' = .Ok v' ∧
      Has (L.sig R).kinds (CodeTy O R L) (sideKind a h n) v ∧
      VK (L.sig R).cmap (codesT O R.program cd) (sideKind a h n) v v' (linkCT O cd R L) ∧
      (L.jfTy (erase (L.dTy R h)) = true → codeVal (sideKind a h n) v' (cd (L.dTy R h) v)) ∧
      (a = true → ∀ h ps j, v' = mkClo h ps j → ps = fnParams ps.length) := by
  unfold sideLowE at he
  split at he
  · next y =>
    simp only [sideLow, Bool.and_eq_true] at he
    obtain ⟨⟨hy, hc⟩, hl⟩ := he
    obtain ⟨v', h1, h2, h3, h4⟩ := hS.1 (sideKind_cases _ _ _) hl hc hy fuel v hv
    exact ⟨0, v', by simpa only [fevalA, env_vars] using h1, h2, h3, h4, fun _ => hS.2.1 hy h1⟩
  · simp only [Bool.and_eq_true] at he
    obtain ⟨⟨hk, hq⟩, hl⟩ := he
    obtain ⟨m, v', h1, h2, h3⟩ := hS.2.2.2 hl fuel v hv
    refine ⟨m, v', h1, h2, h3, fun h => ?_, fun ha => ?_⟩
    · cases a with
      | true => simp [sideKind] at hk
      | false =>
        simp only [codeShape, h, Bool.not_true, Bool.false_or] at hq
        exact vk_isCode hCC h2 h3 (leafShape_val (fun h hv =>
          hS.codeLeaf hO hTW (fun _ _ => rfl) h hv) hq h1)
    · subst ha; simp [sideKind] at hk

/-- What the query says of a variable of a let that holds function values (`letDefOk`) holds at the values that the
link gives the variables of the query, where the variable of the input has the value that the let binds. -/
theorem letDefOk_sound {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R)) {bs bs' : List Binding} (hS : SideRead cd O R r L Pq bs bs')
    (hlets : ∀ p ∈ L.lets, LetAt O R.program bs p) {q' : Expr} (h : letDefOk R r L q' = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m (.Env [] bs') q' =
      .Ok (.BoolV true) := by
  unfold letDefOk at h
  split at h
  swap
  · cases h
  next a b =>
  obtain ⟨⟨x, e⟩, hm, h⟩ := List.any_eq_true.mp h
  dsimp only at h
  split at h
  swap
  · cases h
  next k _ =>
  obtain ⟨n, v, hx, he⟩ := hlets _ hm
  replace hx : feval noGraph O R.program n (.Env [] bs) (.Variable x) = .Ok v := by simpa only [fevalA, env_vars] using hx
  -- both sides have equal values
  suffices h : ∃ (va vb : Value) (m1 m2 : Int),
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m1 (.Env [] bs') a = .Ok va ∧
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m2 (.Env [] bs') b = .Ok vb ∧
        ∀ fuel, O.value_eq Pq fuel va vb = .Ok true by
    obtain ⟨va, vb, m1, m2, h1, h2, heq⟩ := h
    refine ⟨max m1 m2, fun m hm => ?_⟩
    simp only [fevalA, Inox.Bridge.val_le hO (le_trans (le_max_left _ _) hm) h1,
      Inox.Bridge.val_le hO (le_trans (le_max_right _ _) hm) h2, heq m]
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    swap
    · cases h
    next g _ _ =>
    simp only [Bool.and_eq_true] at h
    have key : ∀ {e e' : Expr}, sideLowE R r L g (.code g) e e' = true →
        feval noGraph O R.program n (.Env [] bs) e = .Ok v → ∃ m : Int,
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m (.Env [] bs') e' =
            .Ok (.IntV (cd (L.dTy R g) v)) := by
      intro e e' hl hv
      obtain ⟨m, v', h1, h2, h3, h4, h5⟩ := sideLowE_read (a := false) (n := 0) hO hTW hCC hS hl hv
      have hc : ∃ ps b e, v = .ClosureV ps b e := by
        cases h2 with
        | code hc => obtain ⟨T, -, hP, -⟩ := hc; exact funPlain_closure hP
      rw [vk_side_code hCC hc h3 h4 h5] at h1
      exact ⟨m, h1⟩
    obtain ⟨m1, h1⟩ := key h.1 hx
    obtain ⟨m2, h2⟩ := key h.2 he
    exact ⟨_, _, m1, m2, h1, h2, fun _ => by rw [hO.value_eq]; simp⟩
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hk, ha⟩, hb⟩ := h
    obtain ⟨m1, va, h1, hH, hva⟩ := hS.2.2.2 ha n v hx
    obtain ⟨m2, vb, h2, -, hvb⟩ := hS.2.2.2 hb n v he
    refine ⟨va, vb, m1, m2, h1, h2, ?_⟩
    rcases (Bool.or_eq_true ..).mp hk with hk | hk
    swap
    · -- one normal form, by which the query compares these values
      simp only [Bool.and_eq_true] at hk
      have hinj : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d :=
        hC.ctorInj
      have hva := (vk_own codesT_plain).mp hva
      have hvb := (vk_own codesT_plain).mp hvb
      classical
      intro fuel
      rw [(Inox.Lowered.Own.eqC2_cl hO hinj (link_clKinds L R) hC.noEq (LSig.keysInfIn_cmap hC.wrapInf) hk.2 hva hvb).1 fuel,
        decide_eq_true (Inox.Lowered.Own.vk_canon hinj (link_elKinds L R) (link_clKinds L R) (oneCode_link hCC)
          hk.2 hk.1 hH hva hvb)]
    refine fun fuel => EqVal.eq ((vk_detP_eq codesT_plain (fun _ _ _ _ h => (kinds_targs h).1)
      (fun _ _ _ _ => detSorts_spec) (fun h' hk' v j j' h1 h2 => ?_) hH).1 va vb hk hva hvb) hO hC.noEq fuel
    have hn : L.jfTy (erase (L.dTy R h')) = false := by simpa using hk'
    obtain ⟨-, c1, hc1, -⟩ := hCC
    obtain ⟨T1, hT1, rfl⟩ := linkCT_ct_cd h1 hn
    obtain ⟨T2, hT2, rfl⟩ := linkCT_ct_cd h2 hn
    rw [hc1]
    show c1 (erase T1) v = c1 (erase T2) v
    rw [hT1, hT2]

/-- A witness of `diffWitOk` is one at the values that the link gives the variables of the query,
where those of the input are where the expressions of `Link.dw` differ. -/
theorem diffWitOk_sound {O : Oracle} (hO : O.Sound) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    [PerLink O R L]
    {Pq : Program} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) (hnq : L.quots = none)
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {bs bs' : List Binding}
    (hEnv : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq (L.sig R).cmap (codesT O R.program cd)
      (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hdw : ∀ p ∈ L.dw, DiffAt O R.program R.total bs p)
    (hcd : ∀ {T : Ty} {a b : Value}, CSame O R.program (erase T) a b → cd T a = cd T b)
    (hS : SideRead cd O R r L Pq bs bs') {t : Sig} {a b : Expr} {ws : List Id}
    {has : Bool} (h : diffWitOk R r L has t a b ws = true) :
    ∃ n0 bg, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n0 (.Env [] bs')
        (sideGuard (dataGuard (dataOf r)) a b) = .Ok (.BoolV bg) ∧ (bg = true →
    ∃ f ca cb cs, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq f (.Env [] bs') a = .Ok ca ∧
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq f (.Env [] bs') b = .Ok cb ∧
      List.Forall₂ (fun y c => lookup_var bs' y = .Ok c) ws cs ∧
      (trV (dataOf r) ca ≠ trV (dataOf r) cb →
        (t.app = true → (Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq ca cs ∧
          ¬Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq cb cs) ∨
        (¬Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq ca cs ∧
          Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq cb cs) ∨
        ∃ n x m y, fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n ca cs = .Ok x ∧
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m cb cs = .Ok y ∧
          trV (dataOf r) x ≠ trV (dataOf r) y) ∧
        (t.app = false → ((∃ n x, SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n t (ca :: cs) x) ∧
            ¬∃ n x, SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n t (cb :: cs) x) ∨
          ((¬∃ n x, SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n t (ca :: cs) x) ∧
            ∃ n x, SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n t (cb :: cs) x) ∨
          ∃ n x m y, SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n t (ca :: cs) x ∧
            SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m t (cb :: cs) y ∧
            trV (dataOf r) x ≠ trV (dataOf r) y) ∧
        ((R.total || has) = true → ∃ n x m y,
          SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n t (ca :: cs) x ∧
          SRes (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m t (cb :: cs) y ∧
          trV (dataOf r) x ≠ trV (dataOf r) y))) := by
  unfold diffWitOk at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  next g hg =>
  split at h
  rotate_left
  · cases h
  next ks k Ts U ha hT =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hap, hinj⟩, hr⟩, hargs⟩, ⟨f1, f2, ys, Tw⟩, hm, ⟨⟨⟨⟨hys, hTw⟩, hhas⟩, hl1⟩, hl2⟩, hlG⟩ := h
  simp only at hys hTw hhas hl1 hl2 hlG
  subst hys
  -- the conditions under which the function values exist have one value
  obtain ⟨kg, bg, hbg, hdg⟩ := hdw _ hm
  obtain ⟨m0, v0, hm0, -, hv0⟩ := hS.2.2.2 hlG kg _ hbg
  cases vk_prim_eq hv0 rfl
  refine ⟨m0, bg, hm0, fun hbt => ?_⟩
  obtain ⟨fl, fv, gv, xs, hf, hg, hxs, hd⟩ := hdg hbt
  simp only at hf hg hxs
  -- the two function values and their closures, and the arguments
  obtain ⟨m1, fv', hfl', hfk, hfv, hfq, hfp⟩ := sideLowE_read hO hTW hCC hS hl1 hf
  obtain ⟨m2, gv', hgl', hgk, hgv, hgq, hgp⟩ := sideLowE_read hO hTW hCC hS hl2 hg
  have hclo : ∀ {v : Value}, Has (L.sig R).kinds (CodeTy O R L)
      (sideKind t.app g ks.length) v → ∃ ps b e, v = .ClosureV ps b e := by
    intro v hk
    cases ha : t.app <;> rw [ha] at hk
    · cases hk with
      | code hc => obtain ⟨T, -, hP, -⟩ := hc; exact funPlain_closure hP
    · cases hk with
      | fn hc => obtain ⟨T, -, hP, -⟩ := hc; exact funPlain_closure hP
  have hfc := hclo hfk
  have hgc := hclo hgk
  obtain ⟨xs', hxs', hlen, hxk, hxv⟩ := witArgsOk_spec hEnv hargs hxs
  -- the values that the graph answers are of the type of the results of the query
  have hret := appGraph_ans hF hdm hrm hrf (C := codesT O R.program cd) (cd := cd) (O := O) hT hr
  refine ⟨max m1 m2, fv', gv', xs', val_le hO (le_max_left _ _) hfl', val_le hO (le_max_right _ _) hgl',
    hxs', fun hne => ?_⟩
  -- the results are of the type of the graph
  replace hd := hd.imp_left fun ⟨Ts0, U0, h0, h⟩ => WDiff.mono (tot := R.total || hasTy Tw) (tot' := R.total || has) (fun ht => by
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at ht hhas ⊢
    exact ht.imp_right fun h => hhas.resolve_left (by simp [h])) <| by
    rw [Inox.Lowered.tyEq_eq _ _ _ hTw] at h0
    simp only [erase, Ty.FunctionType.injEq] at h0
    exact h0.2 ▸ h
  -- function values of one class have one code, so that their closures are equal
  replace hd := hd.resolve_right fun hc => hne <| by
    have he : cd (L.dTy R g) fv = cd (L.dTy R g) gv := hcd <| by
      rw [Link.dTy, hT, Option.getD_some, ← Inox.Lowered.tyEq_eq _ _ _ hTw]
      exact hc
    rw [vk_side_code hCC hfc hfv hfq hfp, vk_side_code hCC hgc hgv hgq hgp, he]
  have hA := appsBoth_link hO hTW hCC hdm hψ hψr hgt hwa hnq hC.ctorInj (dataFo_link L R) ha
  have hinj' := injTy_resInj hO hCC.1 hD hPD hC.ctorInj hKp hinj
  cases happ : t.app with
  | true =>
    rw [happ] at hfk hgk hfv hgv
    obtain ⟨h1, h2⟩ := witF_apps (P := Pq) hA hA hinj' hret hret rfl rfl hfc hgc hfk hgk hfv hgv
      hlen hxk hxv hd
    exact ⟨fun _ => h1, fun h => (by cases h), fun ht => let ⟨n, x, m, y, hx, hy, hne⟩ := h2 ht
      ⟨n, x, m, y, .inr ⟨happ, _, _, rfl, hx⟩, .inr ⟨happ, _, _, rfl, hy⟩, hne⟩⟩
  | false =>
    -- the query calls the dispatcher at the codes
    rw [happ] at hfk hgk hfv hgv
    simp only [happ, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hap
    obtain ⟨hnm, hnp⟩ := hap
    obtain ⟨gg, hgg, h1, h2⟩ := witC_apps hA hinj' hret hfk hgk hfv hgv hxk hxv hd
    rw [← hnm] at hgg
    have hs := fun vs => sres_graph (vs := vs) (O := O) (P := Pq) happ hnp hgg
    simp only [hs]
    refine ⟨fun h => (by cases h), fun _ => ?_, fun ht => ?_⟩
    · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x, y, hx, hy, hne⟩
      · exact .inr (.inl ⟨h1, h2⟩)
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr ⟨1, x, 1, y, .inl ⟨hnp, fcall_of_graph hgg hx⟩,
          .inl ⟨hnp, fcall_of_graph hgg hy⟩, hne⟩)
    · obtain ⟨x, y, hx, hy, hne⟩ := h2 ht
      exact ⟨1, x, 1, y, .inl ⟨hnp, fcall_of_graph hgg hx⟩, .inl ⟨hnp, fcall_of_graph hgg hy⟩, hne⟩

/-- The checks of the link on constructors and fields are sound for the program of the query. -/
theorem ctors_link {R : InputRead} {r : TermSteps} {L L0 : Link}
    (hquotF : ∀ c fs, CtorIn c fs R.program → (L.sig R).quots c = true →
      ∀ f ∈ fieldNames fs, (L.sig R).quotf f = true)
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
      ((dataOf r).map fun d => .Sort d.name [] none none) t.2.1 t.2.2 = true)
    (hwk : wrapKeysCheck L (linkProgram R r L0) = true) :
    Ctors R.program (linkProgram R r L0) (L.sig R) := by
  refine
    { ctor := fun c θ c' hc => ?_, ctorInj := fun c θ d θ' c' hc hd => ?_,
      ctor1 := fun c c' hc θ => ?_, fieldInj := fun i f g f' hf hg => ?_,
      field1 := fun f f' hf i => ?_, targs := fun c s θ ks hk => ?_,
      kinds := fun c s θ ks hk => ?_, inv := fun c p fs B hv => ?_, invHead := fun _ h => invHeadB_sound h, invFn := fun c f hf => ?_,
      noEq := sortEq_programWithR _ _ _ _,
      wrapInf := fun _ hs => noCount_wrapKeys hwk (by simpa only [Link.sig] using hs) [], elFields := fun c s θ ks hk hs => link_eqKinds hk hs,
      eqCl := (link_clKinds L R).2.1, clFields := (link_clKinds L R).2.2,
      partialP := fun _ => by simp [linkProgram, programWithR, partialFns],
      totalP := fun h => by simp [Link.sig] at h; simp [InputRead.program, partialFns, h],
      quotF := hquotF,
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
  · simp only [Link.sig] at hf
    split at hf
    · next c0 s fs0 h1 =>
      split at hf
      · next s0 tps inv eq h2 =>
        cases hf
        exact ⟨_, _, _, _, _, _, c0, s, fs0, s0, tps, eq, rfl, h1, h2⟩
      · cases hf
    · cases hf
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
