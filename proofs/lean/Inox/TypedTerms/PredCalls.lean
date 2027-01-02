/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.PredLinked
public import Inox.Joined.LinkModel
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

/-!
# The calls that predicates that hold go through

A value of a refined type makes its predicate true, so that the evaluation of the predicate ends: the
calls that it goes through have values. The predicate `r > h(x)` of the result of an uninterpreted
function says that the function value `h` has a value at `x`, which the query states of the terms of its
applications (`Inox.Rules.calledClauses`).

`predCalls` gives these calls, as `predTr` gives the translations of the parts of the predicate: each
with the conditions under which the evaluation of the predicate may not go through it, those of the
branches that it is in (`operandsUnder`). `predCalls_ev` is the one theorem about it (`PredCallsEv`),
`leafCalls` follows it from the typings of the terms of the query, and `linkPredCalls` is that of an input
that is linked to its query.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-! ## The calls -/

/-- The operands of the logical operations of a term, down to the terms that aren't any, each with the
literals under which it is evaluated, after those of `G`. -/
def operandsUnder (G : List (SmtTerm × Bool)) : SmtTerm → List (List (SmtTerm × Bool) × SmtTerm)
  | .not x => operandsUnder G x
  | .and x y => operandsUnder G x ++ operandsUnder ((x, true) :: G) y
  | .imp x y => operandsUnder G x ++ operandsUnder ((x, true) :: G) y
  | .or x y => operandsUnder G x ++ operandsUnder ((x, false) :: G) y
  | .ite x y z => operandsUnder G x ++
      (operandsUnder ((x, true) :: G) y ++ operandsUnder ((x, false) :: G) z)
  | t => [(G, t)]

/-- The term that is true where the literal isn't. -/
def refuter (q : SmtTerm × Bool) : SmtTerm := if q.2 then .not q.1 else q.1

/-- The conjuncts of a proposition, to the depth `n`. -/
def propParts : Nat → Expr → List Expr
  | n + 1, .PropAnd es => es.flatMap (propParts n)
  | _, e => [e]

/-- The calls that evaluating the Boolean term `t`, which is true, goes through, each with the literals
under which it does. -/
def trueCalls (t : SmtTerm) : List (List (SmtTerm × Bool) × SmtTerm) :=
  (operandsUnder [] t).flatMap fun (G, u) =>
    let K := G.flatMap (fun q => lits q.1 q.2) ++ lits t true
    (appTerms u).filterMap fun a => if isCall a && reaches K a true t then some (G, a) else none

/-- A translation of the predicates of the input to calls that have values where they hold, unless
one of the terms that come with them is true. -/
abbrev CallTr := List TypeBinding → List CVar → Expr → List (List SmtTerm × SmtTerm)

/-- The calls that the predicate `p` of the input goes through where it holds, in the type environment
`tenv` and at the terms of `ctx`: those of each of its parts that the lowering covers. -/
def predCalls (c : PredSig) : CallTr := fun tenv ctx p =>
  let qs := (List.range ctx.length).map ctxName
  if decide qs.Nodup &&
      (qs.all fun q => decide (Unreserved (nm q)) && c.sigs.all fun s => decide (q ≠ s.name)) &&
      (ctx.all fun v => plainHead v.t && noVarB v.t) then
    ((lowPreds c (tenvTys tenv) (ctxLow c tenv ctx qs) p).flatMap (propParts c.depth)).flatMap fun p' =>
      if infer c.data c.sigs (ctxTys ctx qs) p' = some .bool then
        let σ := ctxSub c.data ctx qs
        (trueCalls (tr c.data c.sigs (ctxTys ctx qs) p')).filterMap fun (G, a) =>
          if G.all (fun q => quantOnly q.1 && decide (__smtx_typeof (substSmt σ q.1) = .Bool)) &&
              (smtArgs a).all quantOnly then
            some (G.map fun q => substSmt σ (refuter q), substSmt σ a)
          else none
      else []
  else []

/-- The calls that the typings of the terms `gs` give, by the predicates of the refinements of their
types and the invariants of the datatypes. -/
def leafCalls (ss : List ADTSort) (pr : CallTr) (gs : List (List SmtTerm × TRef)) :
    List (List SmtTerm × SmtTerm) :=
  gs.flatMap fun (G, r) =>
    ((match r.T with
      | .RefinementType y U p => pr r.tenv (⟨y, r.k, U, r.A, r.z⟩ :: r.ctx) p
      | .ADTType s args => match lookup_sort ss s with
        | .Ok (.Sort _ _ (some f) _) =>
          pr r.tenv (⟨invVar, r.k, r.T, r.A, r.z⟩ :: r.ctx)
            (.FunctionInvocation f args [.Variable invVar])
        | _ => []
      | _ => [])).map fun (G', c) => (G ++ G', c)

/-- `predCalls` for the query that the link `L` gives the input `R`. -/
@[macro_inline] def linkPredCalls [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : CallTr :=
  predCalls (linkPred R r (L.accepted R r))

unseal Inox.Joined.Link.rtypSym in
theorem linkPredCalls_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkPredCalls { R with interps := is } r L = linkPredCalls R r L := by
  simp only [linkPredCalls, accepted_interps]
  unfold linkPred
  rw [refs_interps]
  rfl

/-! ## Soundness -/

/-- One of the conditions `G` holds in `M`, or the call `c` has a value. -/
def CalledUnder [FunTyping] [FunCodes] (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (M : SmtModel) (q : List SmtTerm × SmtTerm) : Prop :=
  (∃ g ∈ q.1, __smtx_model_eval M g = .Boolean true) ∨ Called G O P D S M q.2

/-- The calls that `pr` gives of the predicates that hold have values. -/
def PredCallsOk [FunTyping] [FunCodes] (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (CT : DCodes) (M : SmtModel) (Cl : List SmtTerm × SmtTerm → Prop) (pr : CallTr) : Prop :=
  ∀ tenv ctx bs p, CtxOk D O Ps K C CT M tenv ctx bs → O.holds Ps (.Env tenv bs) p = true →
    ∀ q ∈ pr tenv ctx p, Cl q

/-- The calls that `pr` gives of the predicates that evaluate to true have values. -/
def PredCallsEv [FunTyping] [FunCodes] (D : List Data) (Gs : Graph) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Codes) (CT : DCodes) (M : SmtModel) (Cl : List SmtTerm × SmtTerm → Prop) (pr : CallTr) : Prop :=
  ∀ tenv ctx bs p, CtxOk D O Ps K C CT M tenv ctx bs →
    (∃ n, ftruth Gs O Ps n (.Env tenv bs) p = .Ok true) → ∀ q ∈ pr tenv ctx p, Cl q

theorem propParts_true {G : Graph} {O : Oracle} {P : Program} : ∀ (n : Nat) {e : Expr} {m : Int}
    {env : Env}, ftruth G O P m env e = .Ok true → ∀ e' ∈ propParts n e, ftruth G O P m env e' = .Ok true
  | 0, e, m, env, h, e', he => by
    simp only [propParts, List.mem_singleton] at he; subst he; exact h
  | n + 1, e, m, env, h, e', he => by
    rw [propParts.eq_def] at he
    split at he
    · next k es hk =>
      cases hk
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp he
      rw [ftruthA] at h
      exact propParts_true n (ftruth_all_true h a ha) e' he
    · simp only [List.mem_singleton] at he; subst he; exact h

section Sound

variable [FunTyping] [FunCodes]
variable {c : PredSig} {Gs G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {Cd : Vals}
  {CT : DCodes} {M : SmtModel}

/-- What `predCalls` gives of a predicate that evaluates to true has values, in the models where the calls of the
functions and of the predicates agree with their evaluation. -/
theorem predCalls_ev [G.Reads] (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk c.data c.sigs) (hFo : FoData c.data) (hP : ProgTy G O c.data c.sigs P)
    (hct : ∀ m, CallTy G O P c.data c.sigs m)
    (hL : LowerTruth Gs G O Ps P C Cd c.low CT)
    (hA : AtomsOk O Ps c.low.cmap C c.low.kinds Cd CT c.atomH c.atomR)
    (hw : model_wf M) (hc : ∀ m, CallsOk G O P c.data c.sigs m M)
    (hp : ∀ m, PCallsOk G O P c.data c.sigs m M) :
    PredCallsEv c.data Gs O Ps c.low.cmap C CT M (CalledUnder G O P c.data c.sigs M) (predCalls c) := by
  intro tenv ctx bs p hctx ⟨n, hn⟩ q hq
  simp only [predCalls] at hq
  split at hq
  swap
  · cases hq
  next hg =>
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hnd, hqs⟩, hts⟩ := hg
  obtain ⟨p'', hp'', hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨p', hp', hp''⟩ := List.mem_flatMap.mp hp''
  split at hq
  swap
  · cases hq
  next hin =>
  obtain ⟨⟨Gs, a⟩, ha, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hck =>
  cases hq
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨Gs', u⟩, -, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨a', -, ha⟩ := List.mem_filterMap.mp ha
  split at ha
  swap
  · cases ha
  next hr =>
  cases ha
  simp only [Bool.and_eq_true] at hr
  obtain ⟨bs', hv⟩ := ctxVals_of (M := M) hO hTW hA hnd (by simp) hctx
  obtain ⟨m, hm⟩ := lowPreds_true hO hL (envOk_ctx hv) (tyOk_tenv hO tenv bs) hn p' hp'
  obtain ⟨hw', hc', hpc', hV'⟩ := ctxModel (G := G) (O := O) (P := P) hS hv
    (fun q hq s hs => (hqs q hq).2 s hs) hw hc hp
  have hσ : ∀ e ∈ ctxSub c.data ctx ((List.range ctx.length).map ctxName),
      Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true := by
    intro e he
    obtain ⟨⟨q, hq, hqe⟩, -⟩ := hv.sub e he
    refine ⟨hqe ▸ (hqs q hq).1, ?_⟩
    obtain ⟨u, hu, hue⟩ : ∃ u ∈ ctx, e.2.2 = u.t := by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
      simp only [ctxSub, List.getElem?_zipWith_eq_some] at hi
      obtain ⟨u, q', h1, -, rfl⟩ := hi
      exact ⟨u, List.mem_of_getElem? h1, rfl⟩
    rw [hue]; exact hts u hu
  -- one of the conditions holds, or the literals of the path do
  by_cases hG : ∃ g ∈ Gs.map fun q => substSmt
      (ctxSub c.data ctx ((List.range ctx.length).map ctxName)) (refuter q),
      __smtx_model_eval M g = .Boolean true
  · exact .inl hG
  refine .inr ?_
  have hEnv : EnvTy c.data (ctxTys ctx ((List.range ctx.length).map ctxName)) (.Env [] bs') := by
    intro q A hqA v hqv
    obtain ⟨w, _, h1, h2, -⟩ := hv.vars q A hqA
    have hqv' : lookup_var bs' q = .Ok v := hqv
    rw [h1] at hqv'; cases hqv'; exact h2
  have hT := infer_sound hS.data hFo _ _ _ _ hin
  have ht := propParts_true _ (hm m (Int.le_refl _)) p'' hp''
  have hev := ev hO hty hS hP.data (hct m) hT
  have hb := Inox.FMono.ftruth_bool ht fun v hv => hasV_bool (hev _ v hEnv hv).1
  have htt := (hev _ _ hEnv hb).2 _ hw' (hc' m) hV'
  have hK : KSound (setConsts M (bindingValues M
      (ctxSub c.data ctx ((List.range ctx.length).map ctxName))))
      (Gs.flatMap (fun q => lits q.1 q.2) ++
        lits (tr c.data c.sigs (ctxTys ctx ((List.range ctx.length).map ctxName)) p'') true) := by
    refine kSound_append (fun l hl => ?_) (lits_sound _ true htt)
    obtain ⟨⟨g, b⟩, hg, hl⟩ := List.mem_flatMap.mp hl
    refine lits_sound g b ?_ l hl
    obtain ⟨hgq, hgb⟩ := hck.1 _ hg
    rw [← eval_substQ hσ M g hgq]
    obtain ⟨d, hd⟩ := Inox.Extend.eval_bool hty hw hgb
    have hne : __smtx_model_eval M (substSmt
        (ctxSub c.data ctx ((List.range ctx.length).map ctxName)) (refuter (g, b))) ≠
          .Boolean true := fun h => hG ⟨_, List.mem_map_of_mem hg, h⟩
    rw [hd]
    cases b <;> cases d
    · rfl
    · exact absurd hd hne
    · refine absurd ?_ hne
      show __smtx_model_eval M (.not (substSmt _ g)) = _
      simp only [__smtx_model_eval, hd]
      rfl
    · rfl
  obtain ⟨s, hs, us, vs, rfl, hus, hvs, hres⟩ :=
    called_of_reaches hO hty hS hP (hct m) hT hEnv hb hw' (hc' m) hV' hK hr.2
  refine ⟨s, hs, us.map (substSmt (ctxSub c.data ctx
    ((List.range ctx.length).map ctxName))), vs, ?_, ?_, hvs, hres⟩
  · rw [substSmt_spine]
    simp only [substSmt, substConst]
    rw [show List.find? _ _ = none from bindingOf_none _ fun e he hn => ?_]
    obtain ⟨⟨q, hqm, hqe⟩, -⟩ := hv.sub e he
    exact (hqs q hqm).2 s hs (nm_inj (hqe.symm.trans hn))
  · refine Eq.trans ?_ hus
    rw [List.map_map]
    refine List.map_congr_left fun u hu => eval_substQ hσ M u (hck.2 u ?_)
    rw [smtArgs_uconst_spine]
    exact hu

/-- What `leafCalls` gives of the typings that hold has values. -/
theorem leafCalls_ok (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality}
    {ft : FunctionTypes} {D : List Data} {S : List Sig} {K : CMap} {pr : CallTr}
    (hR : C.RepTyped O (.Program fns cs ss is fe ft))
    (h : PredCallsOk D O (.Program fns cs ss is fe ft) K C CT M (CalledUnder G O P D S M) pr)
    {gs : List (List SmtTerm × TRef)} (hgs : GHold D O (.Program fns cs ss is fe ft) K C CT M gs) :
    ∀ q ∈ leafCalls ss pr gs, CalledUnder G O P D S M q := by
  intro q hq
  obtain ⟨⟨Gs, ⟨tenv, ctx, z, k, T, A⟩⟩, hg, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  clear hq
  rcases hgs _ _ hg with ⟨g, hg, hgt⟩ | ⟨bs, hc, v, w, hv⟩
  · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
  suffices hs : CalledUnder G O P D S M q' from
    hs.imp_left fun ⟨g, hg, hgt⟩ => ⟨g, List.mem_append_right _ hg, hgt⟩
  simp only at hq' hc hv
  split at hq'
  · next y U p =>
    obtain ⟨he, hA, hT, hV⟩ := hv
    obtain ⟨hU, hp⟩ := typed_unfold hO hTW hR hT
    exact h tenv (⟨y, k, U, A, z⟩ :: ctx) (.Binding y v :: bs) p ⟨rfl, ⟨w, he, hA, hU, hV⟩, hc⟩ hp _ hq'
  · next s args =>
    split at hq'
    · next s1 tps1 f eq1 hls =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hls', _, _, hi⟩ :=
        typed_unfold hO hTW hR hv.2.2.1
      rw [hls] at hls'
      cases hls'
      exact h tenv (⟨invVar, k, _, A, z⟩ :: ctx) (.Binding invVar v :: bs) _
        ⟨rfl, ⟨w, hv⟩, hc⟩ (holds_call_of_invariant hTW (hi.1 f rfl)) _ hq'
    · cases hq'
  · cases hq'

end Sound

/-- What `linkPredCalls` gives of the predicates of the input that evaluate to true has values, in the
models that agree with the evaluation. -/
theorem linkPredCalls_ev [FunTyping] [ByResults] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link}
    [PerLink O R L] [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    PredCallsEv (dataOf r) noGraph O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M
      (CalledUnder G O (linkProgram R r L) (dataOf r) (sigsR r) M) (linkPredCalls R r L) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hc : (L.sig R).cmap = ((L.accepted R r).sig R).cmap := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  rw [hc]
  exact predCalls_ev (c := linkPred R r (L.accepted R r)) hO hTW hty hS hFo hP
    (fun m => call_ty' hO hty hS hP m) hL.truth
    (atomsOk_link hO hTW (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h) (fun _ _ _ _ _ _ _ => by rw [codesT_plain]) fun _ T _ hT hf ht => codeTy_of_typed (by
      rcases accepted_cases L R r with h | h <;> rw [h] at hT <;> exact hT) hf ht)
    hw hM.1 hM.2.2

/-- `linkPredCalls_ev`, of the predicates that hold. -/
theorem linkPredCalls_ok [FunTyping] [ByResults] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link}
    [PerLink O R L] [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    PredCallsOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M
      (CalledUnder G O (linkProgram R r L) (dataOf r) (sigsR r) M) (linkPredCalls R r L) :=
  fun tenv ctx bs p hc h => linkPredCalls_ev hO hTW hty hsrc hP hL hM hw tenv ctx bs p hc
    (holdsEval_program hO hRsp hTW _ _ h)

end Inox.TypedTerms
