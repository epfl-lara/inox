/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.NestClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The assumptions of bodies under their bindings

A function that builds a value of a sort with an invariant assumes the invariant of this value, which it binds
the representation of before. `assumedX` states, of each call that has a value, that the assumptions of its body hold, also
of those under bindings, among the calls that definitions of the steps negate: the solver defines a symbol as whether
the invariant fails.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

/-- The assumptions that evaluating `e` goes through, as their terms through `w`, under the bindings of `e`, each with the
conditions of the branches that it is in, and whether it is a call. -/
def letAssumes (D : List Data) (S : List Sig) :
    List (Id × Ty) → (SmtTerm → SmtTerm) → Expr → List (List SmtTerm × SmtTerm × Bool)
  | Γ, w, .Let x v b =>
    letAssumes D S ((x, tyE D S Γ v) :: Γ)
      (fun t => w (substSmt [(nm x, trT D (tyE D S Γ v), tr D S Γ v)] t)) b
  | Γ, w, .Assume p b => ([], w (tr D S Γ p), (tr D S Γ p matches .Apply _ _) && isCall (tr D S Γ p)) :: letAssumes D S Γ w b
  | Γ, w, .IfExpr c a b =>
    (letAssumes D S Γ w a).map (fun q => (w (tr D S Γ c) :: q.1, q.2)) ++
      (letAssumes D S Γ w b).map fun q => (.not (w (tr D S Γ c)) :: q.1, q.2)
  | Γ, w, .ADT _ _ es | Γ, w, .Tuple es => es.attach.flatMap fun e => letAssumes D S Γ w e.1
  | _, _, _ => []
termination_by _ _ e => sizeOf e
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem e.2; simp; omega)
    | (simp; omega)
    | simp

/-- The calls that the term `t` negates under its connectives. -/
def negatedCalls : SmtTerm → List SmtTerm
  | .not (.Apply f a) => [.Apply f a]
  | .not u => negatedCalls u
  | .and a b | .or a b | .imp a b | .eq a b => negatedCalls a ++ negatedCalls b
  | .ite c a b => negatedCalls c ++ (negatedCalls a ++ negatedCalls b)
  | _ => []

/-- The assumptions of the bodies of the calls `J` that are calls which definitions of the steps of `r` negate, with the
guard of the call of `J` and the conditions of the branches of the body. -/
def assumedOf (r : TermSteps) : List (SmtTerm × SmtTerm) → List (List SmtTerm × SmtTerm × Bool) :=
  let es := (funEqs r).filter fun e => !(Inox.Input.allE (fun | .Assume _ _ => [()] | _ => []) (bodyOf e)).isEmpty
  if es.isEmpty then fun _ => [] else
  let cs := ((stepDefs r).flatMap fun p => negatedCalls p.2).eraseDups
  if cs.isEmpty then fun _ => [] else
    let D := dataOf r
    let S := sigsR r
    fun J => (leastGuards J).flatMap fun q => es.flatMap fun e =>
      if decide (smtHead (lhsOf e) = smtHead q.2) && paramsB e.params (smtArgs q.2) then
        ((letAssumes D S (sigOf e).params (substSmt (bindParams e.params (smtArgs q.2))) (bodyOf e)).filter fun a =>
          cs.any (fun c => decide (c = a.2.1)) && (q.1 :: a.2.1 :: a.1).all fun t => decide (__smtx_typeof t = .Bool)).map
            fun a => (q.1 :: a.1, a.2)
      else []

/-- That the calls of `assumedOf` hold, under their conditions. -/
def assumedX (r : TermSteps) : List (SmtTerm × SmtTerm) → List SmtTerm :=
  let A := assumedOf r
  fun J => (A J).map fun a => impsOf a.1 a.2.1

/-- The calls of `assumedOf` have values, under the conjunction of their conditions. -/
def assumedV (r : TermSteps) : List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm) :=
  let A := assumedOf r
  fun J => (A J).filterMap fun a => if a.2.2 then
      some ((match a.1 with | [] => .Boolean true | g :: gs => gs.foldl .and g), a.2.1)
    else none

section
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The expressions of a list that has values have types and values. -/
theorem feval_list_mem {n : Int} {Γ : List (Id × Ty)} {env : Env} : ∀ {es : List Expr} {Ts : List Ty} {vs : List Value},
    es.length = Ts.length → (∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2) → feval_list G O P n env es = .Ok vs →
    ∀ e ∈ es, ∃ T v, HasTy D S Γ e T ∧ feval G O P n env e = .Ok v
  | a :: es, T :: Ts, vs, hl, ht, h, e, he => by
    rw [feval_listA] at h
    ok_split h
    rename_i v hv
    ok_split h
    rename_i ws hws
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨T, v, ht (e, T) (.head _), hv⟩
    · exact feval_list_mem (by simpa using hl) (fun p hp => ht p (.tail _ hp)) hws e he
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl

/-- A substitution of other constants than a function keeps the head of its calls. -/
theorem substSmt_call {σ : List (native_String × SmtType × SmtTerm)} {c : native_String} {T : SmtType}
    (h : ∀ b ∈ σ, b.1 ≠ c) (us : List SmtTerm) :
    substSmt σ (spine (.UConst c T) us) = spine (.UConst c T) (us.map (substSmt σ)) := by
  rw [substSmt_spine]
  congr 1
  simp only [substSmt, substConst]
  rw [List.find?_eq_none.mpr]
  intro b hb hbe
  simp only [Bool.and_eq_true, beq_iff_eq] at hbe
  exact h b hb hbe.1

/-- An assumption of `letAssumes` holds where its conditions do and the expression has a value, and is a call that has
one where it is a call. -/
theorem letAssumes_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {n : Int}
    (hct : CallTy G O P D S n) {N : SmtModel} (hN : model_wf N) {e : Expr} :
    ∀ {Γ : List (Id × Ty)} {w : SmtTerm → SmtTerm} {T : Ty} {env : Env} {v : Value} {M : SmtModel},
    (∀ t, __smtx_model_eval N (w (.not t)) = __smtx_model_eval N (.not (w t))) →
    (∀ s ∈ S, ∀ us, w (spine (.UConst (nm s.name) (s.toDef D).ty) us) =
      spine (.UConst (nm s.name) (s.toDef D).ty) (us.map w)) →
    HasTy D S Γ e T → EnvTy D Γ env → feval G O P n env e = .Ok v → model_wf M → CallsOk G O P D S n M →
    VarsOk D Γ env M → Through D S Γ w N M → ∀ q ∈ letAssumes D S Γ w e,
    (∀ g ∈ q.1, __smtx_model_eval N g = .Boolean true) → __smtx_model_eval N q.2.1 = .Boolean true ∧
      (q.2.2 = true → Called G O P D S N q.2.1) := by
  have hPD := hP.data
  intro Γ w
  fun_induction letAssumes D S Γ w e with
  | case1 Γ w x a b ih =>
    intro T env v M hn hsp h hE he hw hc hV hT
    cases h with
    | @letIn _ _ _ _ T' _ hx hu ha hb =>
    rw [fevalA] at he
    ok_split he
    rename_i u hu'
    obtain ⟨huT, huM⟩ := ev hO hty hS hPD hct ha env u hE hu'
    obtain ⟨hw', hc', hV'⟩ := letIn_model hS hx huT hw hc hV (huM M hw hc hV)
    rw [tyE_eq ha] at ih ⊢
    refine ih (fun t => by simpa only [substSmt] using hn _) (fun s hs us => ?_) hb (envTy_bind hE huT) he hw' hc' hV' fun e U' he' => ?_
    · beta_reduce
      rw [substSmt_call (fun b hb => ?_), hsp s hs, List.map_map]
      · rfl
      · obtain rfl := List.mem_singleton.mp hb
        exact fun h => hx s hs (nm_inj h)
    have h1 := hT _ _ (HasTy.letIn hx hu ha he')
    rw [eval_tr_let hu ha he'] at h1
    simpa only [tr, tyE_eq ha] using h1
  | case2 Γ w p b ih =>
    intro T env v M hn hsp h hE he hw hc hV hT q hq
    cases h with
    | assume hp hb =>
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · simp at he
    replace he : feval G O P n env b = .Ok v := by simpa using he
    rcases List.mem_cons.mp hq with rfl | hq
    · intro _
      refine ⟨by rw [hT _ _ hp, (ev hO hty hS hPD hct hp env _ hE (eval_bool_ok hx)).2 M hw hc hV]; rfl, fun hcl => ?_⟩
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcl
      obtain ⟨s, hs, us, vs, h3, h4, h5, h6⟩ := called_of_reachesW hO hty hS hP hct hp env _ hE (eval_bool_ok hx) M hw hc hV
        N w hN hT [] (fun _ h => absurd h List.not_mem_nil) (w (tr D S Γ p)) (by
          split at h1
          · next hp' => rw [hp'] at h2 ⊢; simp only [isCall] at h2; simp [reachesW, h2]
          · cases h1)
      exact ⟨s, hs, us.map w, vs, h3.trans (hsp s hs us), by rw [List.map_map]; exact h4, h5, h6⟩
    · exact ih hn hsp hb hE he hw hc hV hT q hq
  | case3 Γ w c a b iha ihb =>
    intro T env v M hn hsp h hE he hw hc hV hT q hq hg
    cases h with
    | ite hcT haT hbT =>
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    have hcv : __smtx_model_eval N (w (tr D S Γ c)) = .Boolean x := by
      rw [hT _ _ hcT, (ev hO hty hS hPD hct hcT env _ hE (eval_bool_ok hx)).2 M hw hc hV]
      rfl
    rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    · have h1 := hg _ List.mem_cons_self
      rw [hcv] at h1
      obtain rfl : x = true := by simpa using h1
      exact iha hn hsp haT hE (by simpa using he) hw hc hV hT q' hq' fun g h => hg g (List.mem_cons_of_mem _ h)
    · have h1 := hg _ List.mem_cons_self
      simp only [__smtx_model_eval, hcv, __smtx_model_eval_not, native_not] at h1
      obtain rfl : x = false := by simpa using h1
      exact ihb hn hsp hbT hE (by simpa using he) hw hc hV hT q' hq' fun g h => hg g (List.mem_cons_of_mem _ h)
  | case4 Γ w c tps es ih =>
    intro T env v M hn hsp h hE he hw hc hV hT q hq
    cases h with
    | adt _ hl hes =>
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    obtain ⟨e, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨U, u, hU, hu⟩ := feval_list_mem (by simpa using hl) hes hvs e.1 e.2
    exact ih e hn hsp hU hE hu hw hc hV hT q hq
  | case5 Γ w es ih =>
    intro T env v M hn hsp h hE he hw hc hV hT q hq
    cases h with
    | tuple _ hl hes =>
    rw [fevalA] at he
    ok_split he
    rename_i vs hvs
    obtain ⟨e, -, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨U, u, hU, hu⟩ := feval_list_mem hl hes hvs e.1 e.2
    exact ih e hn hsp hU hE hu hw hc hV hT q hq
  | case6 => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq; cases hq

/-- The calls of `assumedOf` hold and have values where their conditions, which are propositions, do, in a model where
the calls of `J` have values. -/
theorem assumedOf_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hctx : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ a ∈ assumedOf r J, (∀ t ∈ a.2.1 :: a.1, ∃ b, __smtx_model_eval M t = .Boolean b) ∧
      ((∀ g ∈ a.1, __smtx_model_eval M g = .Boolean true) → __smtx_model_eval M a.2.1 = .Boolean true ∧
        (a.2.2 = true → Called G O P (dataOf r) (sigsR r) M a.2.1)) := by
  intro φ hc
  unfold assumedOf at hc
  dsimp only at hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  obtain ⟨⟨g, c'⟩, hq, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next hcond =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨hhead, hparams⟩ := hcond
  obtain ⟨⟨gs, ψ, cb⟩, hψ, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hr, hψ⟩ := List.mem_filter.mp hψ
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hψ
  have hb : ∀ t ∈ g :: ψ :: gs, ∃ b, __smtx_model_eval M t = .Boolean b := fun t ht => eval_bool hty hctx.wf (hψ.2 t ht)
  refine ⟨fun t ht => hb t (by simp at ht ⊢; tauto), fun hgs => ?_⟩
  have hbg := hgs g List.mem_cons_self
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e (List.mem_of_mem_filter he)
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hJ _ (List.mem_of_mem_filter hq) hbg
  simp only [lhsOf, hterm, smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hparams hr
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hctx.wf hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hctx.wf hvs
  have hT : Through (dataOf r) (sigsR r) (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys (dataOf r) (sigOf e).params) (vs.map (trV (dataOf r))))) := by
    intro e' T' h'
    rw [← hus, ← hpe, ← bindingValues_bindParams]
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨bs, m, _w, hbs, hE', hrun, -⟩ := hbody.run hvs (hcall.call hP hs hbody)
  refine letAssumes_sound hO hty hS hP (call_ty' hO hty hS hP m) hctx.wf (fun t => by simp only [substSmt])
    (fun s hs1 us1 => ?_) hbty hE' hrun hw'
    (hc0' m (hctx.calls m)) (hV' bs hbs) hT (gs, ψ, cb) hr fun t ht => hgs t (List.mem_cons_of_mem _ ht)
  refine substSmt_call (fun b hb' => ?_) us1
  have hm := mem_bindParams hb'
  rw [hpe] at hm
  simp only [ptys, List.mem_map] at hm
  obtain ⟨q, hq, hqe⟩ := hm
  exact fun h => hS.fresh _ hs q hq s hs1 (nm_inj ((congrArg Prod.fst hqe).trans h))

/-- The clauses `assumedX` hold in a model where the calls of `J` have values. -/
theorem assumedX_holds [G.Reads] (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hctx : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) :
    ∀ c ∈ assumedX r J, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hb, h⟩ := assumedOf_ok hO hty hS hP hctx hE hJ a ha
  exact (impsOf_holds (hb _ List.mem_cons_self) fun t ht => hb t (List.mem_cons_of_mem _ ht)).2 fun hg => (h hg).1

/-- The parts of a conjunction that holds do. -/
theorem foldl_and_true {M : SmtModel} : ∀ {gs : List SmtTerm} {g : SmtTerm},
    __smtx_model_eval M (gs.foldl .and g) = .Boolean true → ∀ t ∈ g :: gs, __smtx_model_eval M t = .Boolean true
  | [], g, h, t, ht => by obtain rfl := List.mem_singleton.mp ht; exact h
  | a :: gs, g, h, t, ht => by
    have ih := foldl_and_true (gs := gs) (g := .and g a) h
    have hga := ih _ List.mem_cons_self
    rw [__smtx_model_eval] at hga
    unfold __smtx_model_eval_and at hga
    split at hga
    swap
    · cases hga
    next x y hx hy =>
    simp only [SmtValue.Boolean.injEq, SmtEval.native_and, Bool.and_eq_true] at hga
    obtain ⟨rfl, rfl⟩ := hga
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · exact hx
    · exact hy
    · exact ih t (List.mem_cons_of_mem _ ht)

/-- The calls `assumedV` have values in a model where the calls of `J` do. -/
theorem assumedV_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hctx : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) : Inv G O P (dataOf r) (sigsR r) M (assumedV r J) := by
  intro q hq hg
  obtain ⟨a, ha, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hcl =>
  cases hq
  refine ((assumedOf_ok hO hty hS hP hctx hE hJ a ha).2 ?_).2 hcl
  dsimp only at hg
  split at hg
  · next h => rw [h]; exact fun _ h => absurd h List.not_mem_nil
  · next h => rw [h]; exact foldl_and_true hg

end

end Inox.Certify
