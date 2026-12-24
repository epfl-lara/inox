/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FnArgs
public import Inox.Bridge.Complete
public import Inox.Joined.AlwaysValued
public import Inox.Joined.LamHasType
public import Inox.Joined.TcvOfOpen
public import Inox.TypedTerms.FnTypes
public import Inox.Joined.TkNoAsm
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
# Inox types the closures of lambdas of integers and Booleans

Under total functions, a closure is of a type of function values only if its applications have
values. Those of a lambda whose parameters and whose result are integers and Booleans have one where
its body is of the expressions that `tk` reads, which only call functions of such bodies
(`typed_lam`). At other types they have values where `valuedIn` finds one of the body, which may call
functions that terminate (`typed_lam_in`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)
open Inox.TypedTerms (lookup_append_ok)

theorem skOf_spec {T : Ty} {k : SK} (h : skOf T = some k) :
    T = .IntegerType ∧ k = .int ∨ T = .BooleanType ∧ k = .bool := by
  unfold skOf at h
  split at h <;> cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- Values of the types of integers and Booleans are of their kinds. -/
theorem hasL_of_types {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {ks : List SK}
    {vs : List Value}, Ts.map skOf = ks.map some → List.Forall₂ (OfTy cs ss) Ts vs → SK.hasL ks vs
  | [], [], _, _, h => by cases h; trivial
  | T :: Ts, k :: ks, _, h, .cons hv hvs => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨?_, hasL_of_types h.2 hvs⟩
    rcases skOf_spec h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hv <;> exact ⟨_, rfl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h

/-- The variables of an environment over another one: the parameters, over the variables that they
don't hide. -/
theorem envK_append {params : List Id} {ks : List SK} {bs vars : List Binding}
    {vs : List Value} {Γ : List (Id × SK)} {tys : List TypeBinding}
    (hb : bind_all params vs = .Ok bs) (hl : params.length = ks.length)
    (h1 : EnvK (params.zip ks) (.Env tys bs)) (h2 : EnvK Γ (.Env tys vars)) :
    EnvK (params.zip ks ++ Γ) (.Env tys (append_env bs vars)) := by
  intro x k hx
  rw [List.lookup_append] at hx
  cases h : (params.zip ks).lookup x with
  | some k' =>
    rw [h] at hx
    simp only [Option.some_or, Option.some.injEq] at hx
    subst hx
    obtain ⟨v, hv, hk⟩ := h1 x k' h
    exact ⟨v, lookup_append_ok hv, hk⟩
  | none =>
    rw [h, Option.none_or] at hx
    obtain ⟨v, hv, hk⟩ := h2 x k hx
    refine ⟨v, ?_, hk⟩
    have hn : x ∉ params := by
      intro hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have : (params[i], ks[i]'(hl ▸ hi)) ∈ params.zip ks := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hl ▸ hi], by simp⟩
      have := List.lookup_eq_none_iff.mp h _ this
      simp at this
    exact (lookup_append_not hb hn).trans hv
where
  lookup_append_not {x : Id} {vars : List Binding} : ∀ {params : List Id} {vs : List Value}
      {bs : List Binding}, bind_all params vs = .Ok bs → x ∉ params →
      lookup_var (append_env bs vars) x = lookup_var vars x
    | [], [], _, h, _ => by simp [bind_all] at h; subst h; simp [append_env]
    | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [bind_all] at h
    | y :: ys, v :: vs, _, h, hn => by
      simp only [List.mem_cons, not_or] at hn
      simp only [bind_all] at h
      split at h <;> cases h
      next bs' hb =>
      rw [append_env, lookup_var]
      simp only [hn.1, dite_false]
      exact lookup_append_not hb hn.2

theorem ofTys_of_tcvl {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    (∀ T ∈ Ts, T = .IntegerType ∨ T = .BooleanType) → TCVL O P Ts vs →
    List.Forall₂ (OfTy (pCs P) (pSs P)) Ts vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, hp, h => by
    cases h with
    | cons h hs =>
      refine .cons (ofTy_of_tcv (O := O) ?_) (ofTys_of_tcvl (fun T hT => hp T (.tail _ hT)) hs)
      rcases hp _ (.head _) with rfl | rfl <;> exact h

/-- The value `v` is of the type `T` as Inox types it, in every environment of variables. -/
def TypedV (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop :=
  ∀ E : List Binding, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true

/-- A closure that type checks is of the type of its values as Inox types it, where its applications to
values of the types of the parameters have values of the type of the result: also under total
functions, where Inox asks for these. The parameters and the results are of types whose values
evaluation tells apart (`congTy`). -/
theorem typed_lam_res {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) (hN : O.AdmitNeed P (.ClosureV ps b e))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts)
    (hE2 : erase U = U) (hc1 : congTys (pCs P) (pSs P) Ts = true)
    (hc2 : congTy (pCs P) (pSs P) U = true)
    (hval : ∀ qa, O.ConsistentC qa → ∀ vs, TCVL O P Ts vs → (∀ x ∈ vs, O.AdmitNeed P x) →
      ∃ (n : Int) (r : Value), apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r ∧ TypedV O P U r) :
    TypedV O P (.FunctionType Ts U) (.ClosureV ps b e) := by
  intro E
  have hV : ∀ vs, openAns O (.have_types P (.Env [] E) vs Ts) = true → TCVL O P Ts vs :=
    fun _ hv => hE1 ▸ tcvl_of_open hO hTW (hE1.symm ▸ hTs) hv
  have hV' : ∀ vs, openAns O (.have_types P (.Env [] E) vs Ts) = true → ∀ x ∈ vs, O.AdmitNeed P x :=
    fun _ hv => admitNeed_of_types hO hTW (fun T hT => by
      rw [erased_mem hE1 hT]; exact tcvTys_all.mp hTs T hT) hv
  refine typed_of_tcv_res hO hTW hTs hE1 hE2 E h hN (fun qa hqa vs hvs hvN n r hr => ?_) ?_
    (congruent_of_congTy hO hTW h hTs hE1 hc1 hc2)
  · obtain ⟨m, r', hr', ht⟩ := hval qa hqa vs hvs hvN
    have h1 := (Inox.BridgeWith.apply_mono_all hO (le_max_left n m) _ _).ok hr
    have h2 := (Inox.BridgeWith.apply_mono_all hO (le_max_right n m) _ _).ok hr'
    rw [h1] at h2
    cases h2
    exact ht E
  refine hTW.step fun qa hqa => ?_
  have key : ∀ vs, qa (.have_types P (.Env [] E) vs Ts) = false ∨
      ∃ (fuel : Int) (r : Value), apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r := fun vs => by
    cases hv : qa (.have_types P (.Env [] E) vs Ts)
    · exact .inl rfl
    · obtain ⟨m, r, hr, -⟩ := hval qa hqa vs (hV vs (openAns_of hqa hv))
        (hV' vs (openAns_of hqa hv))
      exact .inr ⟨m, r, hr⟩
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | PartialFunctions => simp only [Oracle.rhsWith]
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    exact key

/-- `typed_lam_res`, where the results hold no function values if functions are total
(`typed_of_tcv`). -/
theorem typed_lam_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) (hN : O.AdmitNeed P (.ClosureV ps b e))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts)
    (hE2 : erase U = U) (hc1 : congTys (pCs P) (pSs P) Ts = true)
    (hc2 : congTy (pCs P) (pSs P) U = true) (hU : typedTy (pCs P) (pSs P) U = true)
    (hfn : Inox.Typing.PartialFns P ∨ noFun U = true)
    (hval : ∀ qa, O.ConsistentC qa → ∀ vs, TCVL O P Ts vs →
      ∃ (n : Int) (r : Value), apply_with O qa P true n (.ClosureV ps b e) vs = .Ok r)
    (E : List Binding) :
    O.has_type P (.Env [] E) (.ClosureV ps b e) (.FunctionType Ts U) = true :=
  hTW.detC _ _ (typed_lam_res hO hTW h hN hTs hE1 hE2 hc1 hc2 (fun qa hqa vs hvs _ => by
    obtain ⟨n, r, hr⟩ := hval qa hqa vs hvs
    exact ⟨n, r, hr, fun E => typed_of_tcv hO hTW U hfn hU hE2 E
      (resAll_tcv hO h hvs qa hqa n r hr)⟩) E)

/-- The closure of a lambda that type checks, whose parameters and whose result are integers and
Booleans, is of the type of its values as Inox types it, where its body is of the expressions that `tk`
reads and what it captures is of the kinds `Γ`. -/
theorem typed_lam {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) {ks : List SK} {k : SK}
    (hTs : Ts.map skOf = ks.map some) (hU : skOf U = some k) {fk : GFK}
    (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} (hΓ : EnvK Γ e)
    (hps : (param_ids ps).length = ks.length) {n : Nat}
    (hb : tk false fk ((param_ids ps).zip ks ++ Γ) b = some (k, n)) (E : List Binding) :
    O.has_type P (.Env [] E) (.ClosureV ps b e) (.FunctionType Ts U) = true := by
  have hN : O.AdmitNeed P (.ClosureV ps b e) := .inr (.inr (noAsmV_tk hfk hb hΓ))
  have hprim : ∀ T ∈ Ts, T = .IntegerType ∨ T = .BooleanType := fun T hT => by
    have : skOf T ∈ ks.map some := hTs ▸ List.mem_map_of_mem hT
    obtain ⟨k', -, hk'⟩ := List.mem_map.mp this
    rcases skOf_spec hk'.symm with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  have hE1 : erase_all Ts = Ts := by
    clear hTs h
    induction Ts with
    | nil => rfl
    | cons T Ts ih =>
      rw [erase_all, ih fun T h => hprim T (.tail _ h)]
      rcases hprim T (.head _) with rfl | rfl <;> rfl
  have hU' : U = .IntegerType ∨ U = .BooleanType := by
    rcases skOf_spec hU with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  refine typed_lam_of hO hTW h hN
    (tcvTys_all.mpr fun T hT => by rcases hprim T hT with rfl | rfl <;> simp [tcvTyC]) hE1
    (by rcases hU' with rfl | rfl <;> rfl)
    (congTys_iff.2 fun T hT => by rcases hprim T hT with rfl | rfl <;> simp [congTy, foTy])
    (by rcases hU' with rfl | rfl <;> simp [congTy, foTy])
    (by rcases hU' with rfl | rfl <;> simp [typedTy, argTyOk0])
    (.inr (by rcases hU' with rfl | rfl <;> rfl)) (fun qa hqa vs hvs => ?_) E
  have hks := hasL_of_types hTs (ofTys_of_tcvl hprim hvs)
  obtain ⟨bs, hbs, hE'⟩ := envK_bind_all (params := param_ids ps) hks hps
  obtain ⟨tys, vars⟩ := e
  obtain ⟨r, hr, -⟩ := tk_total hO hfk hb
    (envK_append hbs hps (hE' tys) hΓ)
  have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa hr
  refine ⟨n + 1, r, ?_⟩
  have h1 : ¬ (n : Int) + 1 ≤ 0 := by omega
  rw [apply_with]
  simp only [h1, dite_false, hbs, Int.add_sub_cancel]
  simpa using hr

/-- The functions of `W`, at the type arguments that it gives, have only values of its type at every
argument of the types that it gives, as Inox types them. -/
def CallsT (O : Oracle) (P : Program) (W : List (Id × List Ty × List Ty × Ty)) : Prop :=
  ∀ q ∈ W, ∀ xs, TCVL O P q.2.2.1 xs → ∀ n r, call O P true n q.1 q.2.1 [] xs = .Ok r →
    TypedV O P q.2.2.2 r

/-- The function values of `D` are of its types as Inox types them. -/
def VarsT (O : Oracle) (P : Program) (D : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T w, D.lookup x = some T → lookup_var vs x = .Ok w → TypedV O P T w

/-- The value of the expression `e`, if it has one, is of the type `U` as Inox types it, where the
functions of `W` have values and those of `V` have values of their types, and the variables of `D` are of
theirs: `U` holds no function values, or the function values that it holds are of lambdas whose bodies
have values, of `D` or of calls of `V`. -/
def typedAs (W : List (Id × List Ty × List Ty)) (V : List (Id × List Ty × List Ty × Ty))
    (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Id × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × List Ty) → List (Id × Ty) → List (Id × Ty) → Expr → Ty → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, σ, F, Γ, D, e, U =>
    typedTy cs ss U && noFun U ||
    match e with
    | .Variable x => match D.lookup x with
      | some T => ebeq T U
      | none => false
    | .Let y v b => match tcE cs ss GT σ Γ v with
      | some T => typedAs W V fs cs ss GT n σ (F.filter (·.1 != y)) ((y, T) :: Γ)
          (D.filter (·.1 != y)) b U
      | none => false
    | .IfExpr _ t f => typedAs W V fs cs ss GT n σ F Γ D t U && typedAs W V fs cs ss GT n σ F Γ D f U
    | .FunctionInvocation f tps es => match tcL cs ss GT σ Γ es with
      | some As => V.any fun q => q.1 == f &&
          ebeqs tps q.2.1 && ebeqs As q.2.2.1 && ebeq q.2.2.2 U
      | none => false
    | .Lambda ps b => match U with
      | .FunctionType Ts R =>
        (tcvTys ss (tcvSorts cs ss) Ts && congTys cs ss Ts && congTy cs ss R &&
          (param_ids ps).length == Ts.length) &&
        valuedIn W fs cs ss GT noRich 200 false σ (F.filter fun p => !mem_id p.1 (param_ids ps))
          ((param_ids ps).zip Ts ++ Γ) b &&
        typedAs W V fs cs ss GT n σ (F.filter fun p => !mem_id p.1 (param_ids ps))
          ((param_ids ps).zip Ts ++ Γ) (D.filter fun p => !mem_id p.1 (param_ids ps)) b R
      | _ => false
    | _ => false

theorem varsT_bind {O : Oracle} {P : Program} {D : List (Id × Ty)} {vs bs : List Binding}
    (h : VarsT O P D vs) {ids : List Id} {xs : List Value} (hb : bind_all ids xs = .Ok bs)
    {q : Id → Bool} (hq : ∀ f, q f = true → f ∉ ids) :
    VarsT O P (D.filter fun p => q p.1) (append_env bs vs) := by
  intro f T w hf hw
  obtain ⟨h1, h2⟩ := lookup_filter_some hf
  rw [Inox.Bridge.lookup_bind_not vs hb (hq f h1)] at hw
  exact h f T w h2 hw

/-- Type-checked operands have values of type-checked closures. -/
theorem tcvl_of_evals {O : Oracle} (hO : O.Sound) {P : Program}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs : List Binding} (hΓ : CtxV O P Γ vs) {m : Int} :
    ∀ {es : List Expr} {Ts : List Ty} {xs : List Value}, (∀ e ∈ es, CtxBound Γ vs e) →
      tcL (pCs P) (pSs P) GT σ Γ es = some Ts → eval_list O P true m (.Env tys vs) es = .Ok xs →
        TCVL O P Ts xs
  | [], Ts, xs, _, ht, h => by
    rw [tcL] at ht; cases ht
    rw [eval_list] at h; cases h; exact .nil
  | e :: es, Ts, xs, hB, ht, h => by
    rw [tcL] at ht
    split at ht
    · next T Ts' h1 h2 =>
      cases ht
      obtain ⟨x, xs, hx, hxs, rfl⟩ := evals_cons.1 h
      have := tcv_eval hO.toSoundRest (evalOk_of_sound hO).call m GT hGT σ Γ e T tys vs h1 hΓ
        (hB e (.head _)) hag x hx
      exact .cons (by rwa [tcE_erased' h1] at this)
        (tcvl_of_evals hO hGT hag hΓ (fun a ha => hB a (.tail _ ha)) h2 hxs)
    · cases ht

section
variable {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {P : Program} (hTW : O.TypingWF P)
  {W : List (Id × List Ty × List Ty)} (hW : CallsV O P W)
  {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
include hO hRsp hTW hW hGT

omit hRsp hTW in
/-- The body `b` of a closure has a value at arguments of the types `Ts` of its parameters, where
`valuedIn` finds one: in an environment of values of the types `Γ`, where the functions of `W` have
values at arguments of its types, and so do the captured function values of `F`. -/
theorem lam_body_value {Ts : List Ty} {ps : List Param} {b : Expr} {vars : List Binding}
    (hE1 : erase_all Ts = Ts) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {F : List (Id × List Ty)} (hF : FunsV O P F vars) (hps : (param_ids ps).length = Ts.length)
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT noRich n false σ (F.filter fun p => !mem_id p.1 (param_ids ps))
      ((param_ids ps).zip Ts ++ Γ) b = true) {vs : List Value} (hvs : TCVL O P Ts vs) :
    ∃ bs m r, bind_all (param_ids ps) vs = .Ok bs ∧
      CtxV O P ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) ∧
      CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b ∧
      FunsV O P (F.filter fun p => !mem_id p.1 (param_ids ps)) (append_env bs vars) ∧
      eval O P true m (.Env [] (append_env bs vars)) b = .Ok r := by
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hps.trans (tcvl_length hvs))
  have h1 : CtxV O P ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) :=
    ctxV_bind hΓ (by rw [hE1]; exact hvs) hbs
  have h2 : CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b :=
    CtxBound.bind hps hbs fun x hx hn => hB x (by simp [occurs_free, hx, hn])
  have h3 : FunsV O P (F.filter fun p => !mem_id p.1 (param_ids ps)) (append_env bs vars) :=
    funsV_bind hF hbs (q := fun f => !mem_id f (param_ids ps)) fun f hf hm => by
      simp [Inox.Canon.mem_id_iff.mpr hm] at hf
  obtain ⟨r, ⟨m, hm⟩, -⟩ := valuedIn_sound (evalOk_of_sound hO) hW hGT rich_none n _ (.inr rfl) hag _ _ b
    (append_env bs vars) hb h1 h2 h3 fun h => by cases h
  exact ⟨bs, m, r, hbs, h1, h2, h3, hm⟩

omit hRsp hTW in
/-- The applications of a closure have values at arguments of the types of its parameters, where
`valuedIn` finds that its body has one (`lam_body_value`). -/
theorem lam_applies {Ts : List Ty} {ps : List Param} {b : Expr} {vars : List Binding}
    (hE1 : erase_all Ts = Ts) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {F : List (Id × List Ty)} (hF : FunsV O P F vars) (hps : (param_ids ps).length = Ts.length)
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT noRich n false σ (F.filter fun p => !mem_id p.1 (param_ids ps))
      ((param_ids ps).zip Ts ++ Γ) b = true) {vs : List Value} (hvs : TCVL O P Ts vs) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env [] vars)) vs = .Ok r := by
  obtain ⟨bs, m, r, hbs, -, -, -, hm⟩ :=
    lam_body_value hO hW hGT hE1 hag hΓ hB hF hps hb hvs
  refine ⟨max m 0 + 1, r, ?_⟩
  have h1 : ¬ max m 0 + 1 ≤ 0 := by omega
  rw [apply]
  simp only [h1, dite_false, hbs, Int.add_sub_cancel]
  simpa using eval_up (evalOk_of_sound hO) (le_max_left m 0) hm

/-- A closure that type checks is of the type of its values as Inox types it, where `valuedIn` finds
that its body has a value: in an environment of values of the types `Γ`, where the functions of `W`
have values at arguments of its types, as functions that terminate do, and so do the captured
function values of `F`. The value of the body has to be of the type of the result. -/
theorem typed_lam_in {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr}
    {vars : List Binding}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vars)))
    (hN : O.AdmitNeed P (.ClosureV ps b (.Env [] vars)))
    (hTs : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE1 : erase_all Ts = Ts)
    (hE2 : erase U = U) (hc1 : congTys (pCs P) (pSs P) Ts = true)
    (hc2 : congTy (pCs P) (pSs P) U = true) {n : Nat} {σ Γ : List (Id × Ty)}
    (hag : TyAgree σ []) (hΓ : CtxV O P Γ vars) (hB : CtxBound Γ vars (.Lambda ps b))
    {F : List (Id × List Ty)} (hF : FunsV O P F vars) (hps : (param_ids ps).length = Ts.length)
    (hb : valuedIn W (pFs P) (pCs P) (pSs P) GT noRich n false σ (F.filter fun p => !mem_id p.1 (param_ids ps))
      ((param_ids ps).zip Ts ++ Γ) b = true)
    (hres : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → CtxV O P ((param_ids ps).zip Ts ++ Γ)
      (append_env bs vars) → CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs vars) b →
      FunsV O P (F.filter fun p => !mem_id p.1 (param_ids ps)) (append_env bs vars) →
      ∀ m r, eval O P true m (.Env [] (append_env bs vars)) b = .Ok r → TCV O P U r →
        O.AdmitNeed P r → TypedV O P U r) :
    TypedV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vars)) := by
  refine typed_lam_res hO hTW h hN hTs hE1 hE2 hc1 hc2 (fun qa hqa vs hvs hvN => ?_)
  obtain ⟨bs, m, r, hbs, h1, h2, h3, hm⟩ :=
    lam_body_value hO hW hGT hE1 hag hΓ hB hF hps hb hvs
  have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa
    (Inox.Complete.feval_of_eval hO hRsp hTW
      (eval_up (evalOk_of_sound hO) (le_max_left m 0) hm))
  have ha : apply_with O qa P true (max m 0 + 1) (.ClosureV ps b (.Env [] vars)) vs = .Ok r := by
    have h1 : ¬ max m 0 + 1 ≤ 0 := by omega
    rw [apply_with]
    simp only [h1, dite_false, hbs, Int.add_sub_cancel]
    simpa using hr
  exact ⟨_, r, ha, hres vs bs hbs h1 h2 h3 m r hm (resAll_tcv hO h hvs qa hqa _ r ha)
    (admitNeed_apply hO.toSoundRest hN hvN ha)⟩

/-- The value of an expression of `typedAs` is of its type as Inox types it, where the closures that it
holds are ones that the typings need (`Oracle.AdmitNeed`). -/
theorem typedAs_sound {V : List (Id × List Ty × List Ty × Ty)} (hV : CallsT O P V) :
    ∀ (n : Nat) {σ : List (Id × Ty)} (_ : TyAgree σ [])
      (F : List (Id × List Ty)) (Γ D : List (Id × Ty)) (e : Expr) (U : Ty) (vs : List Binding),
      typedAs W V (pFs P) (pCs P) (pSs P) GT n σ F Γ D e U = true → erase U = U → CtxV O P Γ vs →
      CtxBound Γ vs e → FunsV O P F vs → VarsT O P D vs →
      ∀ m r, eval O P true m (.Env [] vs) e = .Ok r → TCV O P U r → O.AdmitNeed P r → TypedV O P U r
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [typedAs] at h
  | n + 1, σ, hag, F, Γ, D, e, U, vs, h, hU, hΓ, hB, hF, hD, m, r, hr, ht, hN => by
    have ih := @typedAs_sound V hV n
    unfold typedAs at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      exact fun E => typed_of_tcv hO hTW U (.inr h.2) h.1 hU E ht
    split at h
    · next x =>
      split at h
      swap
      · cases h
      next T hT =>
      obtain rfl := ebeq_sound h
      rw [eval] at hr
      exact hD x T r hT hr
    · next y v b =>
      split at h
      swap
      · cases h
      next T hT =>
      rw [eval] at hr
      split at hr
      · next w hw =>
        have hwt := tcv_eval hO.toSoundRest (evalOk_of_sound hO).call m GT hGT σ Γ v T [] vs hT hΓ
          (fun x hx => hB x (by simp [occurs_free, hx])) hag w hw
        have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
        refine ih hag _ _ _ b U (.Binding y w :: vs) h hU (ctxV_cons hΓ y hwt)
          (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w) ?_ ?_ m r hr ht hN
        · have := funsV_bind hF hb1 (q := fun f => f != y) (by simp)
          simpa [append_env] using this
        · have := varsT_bind hD hb1 (q := fun f => f != y) (by simp)
          simpa [append_env] using this
      · cases hr
      · cases hr
    · next c t f =>
      simp only [Bool.and_eq_true] at h
      rw [eval] at hr
      split at hr
      · split at hr
        · exact ih hag F Γ D t U vs h.1 hU hΓ (fun x hx => hB x (by simp [occurs_free, hx])) hF hD m r hr ht hN
        · exact ih hag F Γ D f U vs h.2 hU hΓ (fun x hx => hB x (by simp [occurs_free, hx])) hF hD m r hr ht hN
      · cases hr
      · cases hr
    · next f tps es =>
      split at h
      swap
      · cases h
      next As hAs =>
      obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, hθ⟩, hA⟩, hqU⟩ := h
      rw [eval] at hr
      split at hr
      · next xs hxs =>
        have hx := tcvl_of_evals hO hGT hag hΓ (fun a ha x hx => hB x (by
          simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hAs hxs
        obtain rfl := ebeqs_sound hθ
        exact ebeq_sound hqU ▸ hV q hq xs (ebeqs_sound hA ▸ hx) m r hr
      · cases hr
      · cases hr
    · next ps b =>
      split at h
      swap
      · cases h
      next Ts R =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      rw [eval] at hr
      simp only [erase, Ty.FunctionType.injEq] at hU
      simp only [capture, Result.Ok.injEq] at hr
      subst hr
      exact typed_lam_in hO hRsp hTW hW hGT ht hN h1 hU.1 hU.2 h2 h3 hag (ctxV_trim hΓ _) hB.trim
        (fun f Ts w hf hw => hF f Ts w hf (lookup_trim_ok hw).2) h4 h5
        (fun vs' bs hbs hv hb hf m r hr ht hN => ih hag _ _ _ b R _ h6 hU.2 hv hb hf
          (varsT_bind (fun f T w hf hw => hD f T w hf (lookup_trim_ok hw).2) hbs
            (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
              simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) m r hr ht hN)
    · cases h
  termination_by n => n

/-- `typedAs_sound` of a lambda, for its closure in an environment that also has other variables. -/
theorem typedAs_clo {V : List (Id × List Ty × List Ty × Ty)} (hV : CallsT O P V) (n : Nat)
    {σ : List (Id × Ty)} (hag : TyAgree σ []) {F : List (Id × List Ty)}
    {Γ D : List (Id × Ty)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding}
    (h : typedAs W V (pFs P) (pCs P) (pSs P) GT n σ F Γ D (.Lambda ps b) (.FunctionType Ts U) = true)
    (hU : erase (.FunctionType Ts U) = .FunctionType Ts U) (hΓ : CtxV O P Γ vs)
    (hB : CtxBound Γ vs (.Lambda ps b)) (hF : FunsV O P F vs) (hD : VarsT O P D vs)
    (ht : TCV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)))
    (hN : O.AdmitNeed P (.ClosureV ps b (.Env [] vs))) :
    TypedV O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) := by
  cases n with
  | zero => simp [typedAs] at h
  | succ n =>
    simp only [typedAs, noFun, Bool.and_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    simp only [erase, Ty.FunctionType.injEq] at hU
    exact typed_lam_in hO hRsp hTW hW hGT ht hN h1 hU.1 hU.2 h2 h3 hag hΓ hB hF h4 h5
      (fun _ _ hbs hv hb hf m r hr ht hN => typedAs_sound hO hRsp hTW hW hGT hV n hag _ _ _ b U _ h6 hU.2
        hv hb hf (varsT_bind hD hbs (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
          simp [Inox.Canon.mem_id_iff.mpr hm] at hf)) m r hr ht hN)

end

end Inox.Joined
