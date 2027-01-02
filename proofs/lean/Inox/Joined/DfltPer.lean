/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedLow
public import Inox.Joined.PerCheck
public import Inox.Joined.TypedEval
public import Inox.Joined.WitFns
public import Inox.LocalTyping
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
# The default function values where the classes go by results

The default function values (`dfltV`) have results of one class at any arguments: the values of their
bodies in related environments are related (`dfltE_per`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- First-order types whose keys pass the check of keys are of `perTy`. -/
theorem perTy_of_fo (T : Ty) (h : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (hk : foKeys (pCs P) (pSs P) T = true) : perTy P T = true :=
  perTy_of_perFo T (by simp only [perFo, h, hk, Bool.and_self])

theorem dfltCtx_ok : ∀ L : List Id, DfltCtxOk (dfltCtx L) L
  | [], _, h, _, _ => by cases h
  | b :: L, a, h, T, hT => by
    simp only [dfltCtx, List.map_cons, ibVarTy] at hT
    split at hT
    · next hab =>
      cases hT
      have : a = b := by simpa [dfltN] using hab
      rw [this, erase]
    · next hab => exact dfltCtx_ok L a ((List.mem_cons.mp h).resolve_left fun h => hab (by rw [h])) T hT

theorem lamTys_dflt {Ts : List Ty} (hE : erase_all Ts = Ts) :
    lamTys ([] : List (Id × Ty)) (Ts.map (.Param "$x")) = Ts := by
  simp only [param_types_dflt, esubsts_nil, hE]

/-- An expression that `dfltE` gives. -/
def IsDflt (P : Program) (e : Expr) : Prop :=
  ∃ S L n seen T, dfltE (pCs P) (pSs P) S L n seen T = some e

theorem allSome_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, allSome f l = some r →
    ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], _, h, _, hy => by cases h; cases hy
  | a :: l, _, h, y, hy => by
    simp only [allSome] at h
    split at h
    · next ha hl =>
      cases h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨x, hx, h⟩ := allSome_mem hl y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · cases h

theorem pure_exprs_mem {ss : List ADTSort} : ∀ {es : List Expr}, pure_exprs ss es = true → ∀ e ∈ es,
    pure_expr ss e = true
  | _ :: _, h, _, he => by
    simp only [pure_exprs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact pure_exprs_mem h.2 _ he


/-- The parts of a default expression are default expressions. -/
theorem IsDflt.kid {e a : Expr} (h : IsDflt P e) (ha : a ∈ valKids e) (hp : pure_expr (pSs P) e = true) :
    IsDflt P a ∧ pure_expr (pSs P) a = true ∧ ∀ x, occurs_free x a = true → occurs_free x e = true := by
  obtain ⟨S, L, n, seen, T, h⟩ := h
  cases n with
  | zero => cases h
  | succ n =>
    have key : ∀ {seen Ts es}, allSome (dfltE (pCs P) (pSs P) S L n seen) Ts = some es → a ∈ es → IsDflt P a :=
      fun h ha => let ⟨T, _, h⟩ := allSome_mem h a ha; ⟨S, L, n, _, T, h⟩
    cases T <;> simp only [dfltE, Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at h
    case TypeParameter =>
      split at h <;> cases h
      simp [valKids] at ha
    case MapType =>
      obtain ⟨d, hd, rfl⟩ := h
      simp only [valKids, List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only [pure_expr, Bool.and_eq_true] at hp
      exact ⟨⟨S, L, n, _, _, hd⟩, by simp_all, fun x hx => by simp [occurs_free, hx]⟩
    case TupleType =>
      obtain ⟨es, hes, rfl⟩ := h
      simp only [valKids] at ha
      simp only [pure_expr] at hp
      exact ⟨key hes ha, pure_exprs_mem hp _ ha, fun x hx => by
        simp [occurs_free, occurs_free_exprs_of_mem hx ha]⟩
    case FunctionType => obtain ⟨b, -, rfl⟩ := h; simp [valKids] at ha
    case ADTType =>
      split at h
      · cases h
      split at h
      rotate_left
      · cases h
      split at h
      rotate_left
      · cases h
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [valKids] at ha
      simp only [pure_expr, Bool.and_eq_true] at hp
      exact ⟨key hes ha, pure_exprs_mem hp.2 _ ha, fun x hx => by
        simp [occurs_free, occurs_free_exprs_of_mem hx ha]⟩
    all_goals subst h; simp [valKids] at ha

theorem IsDflt.not_let {y : Id} {a c : Expr} (h : IsDflt P (.Let y a c)) : False := by
  obtain ⟨S, L, n, seen, T, h⟩ := h
  cases n with
  | zero => cases h
  | succ n =>
    cases T <;> simp only [dfltE, Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff, and_false,
      exists_false] at h
    case TypeParameter => split at h <;> cases h
    case ADTType =>
      split at h
      · cases h
      split at h
      rotate_left
      · cases h
      split at h
      rotate_left
      · cases h
      obtain ⟨es, -, h⟩ := Option.map_eq_some_iff.mp h
      cases h

/-- The semantics admits the closures that a pure default expression makes. -/
theorem lamsOk_dflt [KeepsAdmitted O P] (hO : O.Sound) {Γ : List (Id × Ty)} {e : Expr} (h : IsDflt P e)
    (hp : pure_expr (pSs P) e = true) (hd : CtxDecl (pSs P) Γ e) :
    LamsOk (.admitted O P) P [] [] Γ e := by
  refine ⟨?_, fun Δ p h' => absurd hp (by simp [not_assumed_of_pure h'.assumed])⟩
  intro Δ ps b hm
  induction hm with
  | lam =>
    intro U hb tys vs _ hT hbd hval
    cases hT.1 rfl
    simp only [pure_expr, Bool.and_eq_true] at hp
    exact (KeepsAdmitted.pure (O := O) (P := P)).cloAsk hp.2
      (admissible_of_clo KeepsAdmitted.distinct hO.toSoundRest gtOk_nil hb tyAgree_nil hp.2
        (reads_declared_of_declared hp.1) hbd hd hval)
  | kid ha _ ih =>
    obtain ⟨h1, h2, h3⟩ := h.kid ha hp
    exact ih h1 h2 fun x T hT hx => hd x T hT (h3 x hx)
  | letV => exact h.not_let.elim
  | letA => exact h.not_let.elim

/-- A variable that a body reads is a parameter, of a declared type, or one that the lambda captures. -/
theorem ibVarTy_params {ss : List ADTSort} {Γ : List (Id × Ty)} {b : Expr} {x : Id} {T : Ty}
    (hx : occurs_free x b = true) : ∀ {ps : List Param}, reads_declared ss ps b = true →
      ibVarTy ((param_ids ps).zip (param_types ps) ++ Γ) x = some T →
        declared_type ss (erase T) = true ∨ x ∉ param_ids ps ∧ ibVarTy Γ x = some T
  | [], _, h => .inr ⟨by simp [param_ids], h⟩
  | .Param y U :: ps, hr, h => by
    simp only [reads_declared, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hr
    simp only [param_ids, param_types, List.zip_cons_cons, List.cons_append, ibVarTy] at h
    split at h
    · next e =>
      cases h; subst e
      exact .inl (declared_erase _ _ (hr.1.resolve_left (by simp [hx])))
    · next e =>
      exact (ibVarTy_params hx hr.2 h).imp id fun h => ⟨by
        simp only [param_ids, List.mem_cons, not_or]; exact ⟨e, h.1⟩, h.2⟩

/-- The variables that a body reads are of declared types, where those that the lambda captures and the
parameters that the body reads are. -/
theorem ctxDecl_params {ss : List ADTSort} {Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (hr : reads_declared ss ps b = true) (hd : CtxDecl ss Γ (.Lambda ps b)) :
    CtxDecl ss ((param_ids ps).zip (param_types ps) ++ Γ) b := fun x T hT hx =>
  (ibVarTy_params hx hr hT).elim id fun h => hd x T h.2 (by
    have : mem_id x (param_ids ps) = false := by
      cases hm : mem_id x (param_ids ps)
      · rfl
      · exact absurd (mem_id_iff.1 hm) h.1
    simp [occurs_free, hx, this])

/-- Closures of one body in related environments are related, where the body has related values in
related environments, and the semantics admits them. -/
theorem per_clo [ByResults] [KeepsAdmitted O P] (hO : O.Sound) {Γ : List (Id × Ty)}
    {Ts : List Ty} {U B : Ty} {b : Expr} {vs vs' : List Binding} (hEs : erase_all Ts = Ts)
    (hT : perTys P Ts = true) (hU : perTy P U = true)
    (hb : tcE (pCs P) (pSs P) [] [] ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) b = some B)
    (hB : erase B = U) (hpe : pure_expr (pSs P) b = true)
    (hrd : reads_declared (pSs P) (Ts.map (.Param "$x")) b = true)
    (hd : CtxDecl (pSs P) Γ (.Lambda (Ts.map (.Param "$x")) b)) (hE : TEnvp (fnSpec O P) Γ vs vs')
    (hV : CtxV O P Γ vs) (hV' : CtxV O P Γ vs')
    (b1 : CtxBound Γ vs (.Lambda (Ts.map (.Param "$x")) b))
    (b2 : CtxBound Γ vs' (.Lambda (Ts.map (.Param "$x")) b))
    (h : ∀ ws ws', TEnvp (fnSpec O P) ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws ws' →
      CtxV O P ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws →
      CtxV O P ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws' →
      CtxBound ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws b →
      CtxBound ((param_ids (Ts.map (.Param "$x"))).zip Ts ++ Γ) ws' b → ∃ m v v',
        eval O P true m (.Env [] ws) b = .Ok v ∧ eval O P true m (.Env [] ws') b = .Ok v' ∧
          PerS O P U v v') :
    PerS O P (.FunctionType Ts U) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] vs))
      (.ClosureV (Ts.map (.Param "$x")) b (.Env [] vs')) := by
  subst hB
  have hl := lamTys_dflt hEs
  unfold lamTys at hl
  have hadm : ∀ {ws}, CtxV O P Γ ws → CtxBound Γ ws (.Lambda (Ts.map (.Param "$x")) b) →
      (fnSpec O P).adm (.FunctionType Ts (erase B)) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] ws)) := by
    intro ws hv hB
    have he : erase (.FunctionType Ts (erase B)) = .FunctionType Ts (erase B) := by
      simp only [erase, hEs, erase_erase]
    have hA := (KeepsAdmitted.pure (O := O) (P := P)).cloAsk hpe
      (admissible_of_clo KeepsAdmitted.distinct hO.toSoundRest gtOk_nil (σ := []) (ps := Ts.map (.Param "$x"))
        (by rw [hl]; exact hb) tyAgree_nil hpe hrd hB hd hv)
    have ht : TCV O P (.FunctionType Ts (erase B)) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] ws)) := by
      have := TCVA.clo (A := .admitted O P) (P := P) (tys := []) (hA := ⟨hA⟩) [] gtOk_nil [] Γ
        (ps := Ts.map (.Param "$x")) (by rw [hl]; exact hb) hB hv tyAgree_nil
      rwa [hl] at this
    exact ⟨he, by simp only [perTy, hT, hU, Bool.and_self], ht⟩
  refine perT_fn_intro (by simp only [perTy, hT, hU, Bool.and_self]) (hadm hV b1)
    (hadm hV' b2) fun xs ys hxy => ?_
  have hlen : (param_ids (Ts.map (.Param "$x"))).length = Ts.length := by
    simp [Inox.Typing.param_ids_length']
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hlen.trans (tcvl_length (perL_tcvl hxy)))
  obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := Ts) hE
    (by rw [hEs]; exact trlp_of_per hxy) hbs
  obtain ⟨m, v, v', h1, h2, hr⟩ := h _ _ hE' (ctxV_bind hV (by rw [hEs]; exact perL_tcvl hxy) hbs)
    (ctxV_bind hV' (by rw [hEs]; exact perL_tcvl_right hxy) hbs')
    (.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]))
    (.bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb]))
  have key : ∀ {bs us zs v}, bind_all (param_ids (Ts.map (.Param "$x"))) zs = .Ok bs →
      eval O P true m (.Env [] (append_env bs us)) b = .Ok v →
      apply O P true (max m 0 + 1) (.ClosureV (Ts.map (.Param "$x")) b (.Env [] us)) zs = .Ok v := by
    intro bs us zs v hb hv
    rw [apply, dite_eq_right (by omega), hb]
    exact eval_up (evalOk_of_sound hO) (by omega) hv
  have a1 := key hbs h1
  have a2 := key hbs' h2
  refine ⟨fun _ => ⟨_, v, a1⟩, fun m r' hr' => ?_, fun m s' hs' => ?_⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO a1 hr'
    exact ⟨_, v', a2, hr⟩
  · obtain rfl := Inox.Bridge.apply_ok_unique hO a2 hs'
    exact ⟨_, v, a1, hr⟩

/-- The default expression of a type has related values in related environments. -/
theorem dfltE_per [ByResults] [KeepsAdmitted O P] (hO : O.Sound) (hcc : O.ConsistentC O.answer) {S : List (Id × Id)}
    {L : List Id} : ∀ (n : Nat) {seen : List Ty} {T A : Ty} {e : Expr} {Γ : List (Id × Ty)},
      DfltCtxOk Γ L → dfltE (pCs P) (pSs P) S L n seen T = some e → erase T = T → perTy P T = true →
      tcE (pCs P) (pSs P) [] [] Γ e = some A → pure_expr (pSs P) e = true → CtxDecl (pSs P) Γ e → ∀ vs vs', TEnvp (fnSpec O P) Γ vs vs' →
        CtxV O P Γ vs → CtxV O P Γ vs' →
        CtxBound Γ vs e → CtxBound Γ vs' e → ∃ m v v', eval O P true m (.Env [] vs) e = .Ok v ∧
          eval O P true m (.Env [] vs') e = .Ok v' ∧ PerS O P T v v' := by
  have hσ : ∀ T : Ty, erase (esubst (fun y => ([] : List (Id × Ty)).lookup y) T) = erase T :=
    fun T => (congrArg erase (esubst_nil T)).trans (erase_erase T)
  have hO' := evalOk_of_sound (P := P) hO
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro seen T A e Γ hΓ h hE hp ht hpe hdc vs vs' hvs hV hV' b1 b2
    -- the values of each of the components are related
    have ihL : ∀ {seen : List Ty} {Ts As : List Ty} {es : List Expr},
        allSome (dfltE (pCs P) (pSs P) S L n seen) Ts = some es → erase_all Ts = Ts →
        perTys P Ts = true → tcL (pCs P) (pSs P) [] [] Γ es = some As → pure_exprs (pSs P) es = true →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
          ∃ m xs xs', eval_list O P true m (.Env [] vs) es = .Ok xs ∧
            eval_list O P true m (.Env [] vs') es = .Ok xs' ∧ PerL (fnSpec O P) Ts xs xs' := by
      intro seen Ts
      induction Ts with
      | nil =>
        intro As es h _ _ _ _ _
        cases h
        exact ⟨0, [], [], by rw [eval_list], by rw [eval_list], by simp only [PerL]⟩
      | cons T Ts ihT =>
        intro As es h hE hp ht hpe hx
        simp only [allSome] at h
        split at h
        · next e' es' he hes =>
          cases h
          simp only [tcL] at ht
          split at ht
          · next B Bs hB hBs =>
            cases ht
            simp only [erase_all, List.cons.injEq] at hE
            simp only [perTys, Bool.and_eq_true] at hp
            simp only [pure_exprs, Bool.and_eq_true] at hpe
            obtain ⟨m, v, v', h1, h2, hv⟩ := ih hΓ he hE.1 hp.1 hB hpe.1
              (fun x T hT h => hdc x T hT (hx x (by simp [occurs_free_exprs, h]))) vs vs' hvs hV hV'
              (fun x h => b1 x (hx x (by simp [occurs_free_exprs, h])))
              (fun x h => b2 x (hx x (by simp [occurs_free_exprs, h])))
            obtain ⟨k, xs, xs', h3, h4, hxs⟩ := ihT hes hE.2 hp.2 hBs hpe.2
              (fun x h => hx x (by simp [occurs_free_exprs, h]))
            refine ⟨max m k, v :: xs, v' :: xs', ?_, ?_, by simp only [PerL]; exact ⟨hv, hxs⟩⟩
            · rw [eval_list, eval_up hO' (le_max_left m k) h1]
              simp only [up_list hO' (le_max_right m k) _ h3]
            · rw [eval_list, eval_up hO' (le_max_left m k) h2]
              simp only [up_list hO' (le_max_right m k) _ h4]
          · cases ht
        · cases h
    have hty := dfltE_ty hσ (n + 1) hΓ h ht
    rw [hE] at hty
    subst hty
    have tv : ∀ {ws m v}, CtxV O P Γ ws → CtxBound Γ ws e →
        eval O P true m (.Env [] ws) e = .Ok v → TCV O P A v := fun hE' hB hv => by
      have : CollsOk (.admitted O P) (O.withAnswers O.answer) P := KeepsAdmitted.collsWith hcc
      have := eval_with_tcva hO O.answer (gtOk_nil (P := P)) ht
        (lamsOk_dflt hO ⟨_, _, _, _, _, h⟩ hpe hdc) hE' hB tyAgree_nil (.inr tysOk_nil)
        (by rw [eval_with_answer]; exact hv)
      rwa [hE] at this
    -- values of one normal form of a first-order type are related
    have fo : ∀ {m v v'}, foI P A →
        eval O P true m (.Env [] vs) e = .Ok v → eval O P true m (.Env [] vs') e = .Ok v' →
        canonD v = canonD v' → ∃ m v v', eval O P true m (.Env [] vs) e = .Ok v ∧
          eval O P true m (.Env [] vs') e = .Ok v' ∧ PerS O P A v v' := fun hf h1 h2 hc =>
      ⟨_, _, _, h1, h2, perT_of_foI _ _ _ hf.1 hf.2 hp (tv hV b1 h1)
        (tv hV' b2 h2) hc⟩
    cases A <;> simp only [dfltE, Option.some.injEq, reduceCtorEq] at h
    case IntegerType | BooleanType | UnitType | CharType | StringType | RoundingModeType | BVType
        | FPType =>
      subst h
      exact fo (m := 0) (perFo_foI (by simpa only [perTy] using hp)) (by rw [eval]) (by rw [eval]) rfl
    case RealType =>
      subst h
      exact fo (m := 0) (perFo_foI (by simpa only [perTy] using hp)) (by rw [eval]; rfl) (by rw [eval]; rfl) rfl
    case TypeParameter a =>
      split at h
      rotate_left
      · cases h
      cases h
      simp only [tcE, Option.map_eq_some_iff] at ht
      obtain ⟨B, hB, hB'⟩ := ht
      obtain ⟨v, hv⟩ := (b1 (dfltN a) (by simp [occurs_free])).1 (by rw [hB]; rfl)
      obtain ⟨v', hv'⟩ := (b2 (dfltN a) (by simp [occurs_free])).1 (by rw [hB]; rfl)
      have hr := hvs.2.1 _ _ _ _ hB hv hv'
      rw [hB'] at hr
      exact ⟨0, v, v', by simp [eval, env_vars, hv], by simp [eval, env_vars, hv'],
        (trq_iff_per hO.toSoundRest _ hp ⟨tv hV b1 (m := 0) (by simp [eval, env_vars, hv]),
          tv hV' b2 (m := 0) (by simp [eval, env_vars, hv'])⟩).1 hr⟩
    case SetType T =>
      subst h
      have e1 : eval O P true 0 (.Env [] vs) (.FiniteSet [] T) = .Ok (.SetV (O.resolve [] T) []) := by
        simp [eval, eval_list]; rfl
      have e2 : eval O P true 0 (.Env [] vs') (.FiniteSet [] T) = .Ok (.SetV (O.resolve [] T) []) := by
        simp [eval, eval_list]; rfl
      by_cases hf : foI P (.SetType T)
      · exact fo (m := 0) hf e1 e2 rfl
      · exact ⟨0, _, _, e1, e2, perT_set_intro hf ⟨tv hV b1 e1, tv hV' b2 e2⟩ hp ⟨by simp, by simp⟩⟩
    case BagType T =>
      subst h
      exact fo (m := 0) (perFo_foI (by simpa only [perTy] using hp)) (by simp [eval, eval_bag_entries]; rfl)
        (by simp [eval, eval_bag_entries]; rfl) (by simp [env_types])
    case MapType K V =>
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      have hpV : perTy P V = true := by
        cases hf : perFo P (.MapType K V)
        · exact (perTy_rk_map hp hf).2.1
        · have h1 := perFo_fo hf
          simp only [FoTy, foTy, Bool.and_eq_true] at h1
          exact perTy_of_fo _ h1.2 (perFo_keysB hf).mapV
      simp only [erase, Ty.MapType.injEq] at hE
      have ht' := ht
      simp only [tcE] at ht'
      split at ht'
      rotate_left
      · cases ht'
      next B hB =>
      obtain ⟨m, v, v', h1, h2, hv⟩ := ih hΓ hd hE.2 hpV hB (by simp only [pure_expr, Bool.and_eq_true] at hpe; simp_all)
        (fun x T hT h => hdc x T hT (by simp [occurs_free, h])) vs vs' hvs hV hV'
        (fun x h => b1 x (by simp [occurs_free, h])) (fun x h => b2 x (by simp [occurs_free, h]))
      have e1 : eval O P true m (.Env [] vs) (.FiniteMap [] d K V) =
          .Ok (.MapV (O.resolve [] K) (O.resolve [] V) [] v) := by
        rw [eval]; simp only [h1, eval_map_entries]; rfl
      have e2 : eval O P true m (.Env [] vs') (.FiniteMap [] d K V) =
          .Ok (.MapV (O.resolve [] K) (O.resolve [] V) [] v') := by
        rw [eval]; simp only [h2, eval_map_entries]; rfl
      by_cases hf : foI P (.MapType K V)
      · have hf' := hf.1
        simp only [foTy, Bool.and_eq_true] at hf'
        exact fo (m := m) hf e1 e2
          (by simp only [canonD, canonDE, firstKeys, List.filter_nil,
            perT_foI_fo _ _ _ hf'.2 hf.2.mapV hv])
      · obtain ⟨_, _, _, _, hm, -, -, hs, hu⟩ := tcv_map (tv hV b1 e1)
        cases hm
        exact ⟨m, _, _, e1, e2, perT_map_intro hf ⟨tv hV b1 e1, tv hV' b2 e2⟩ hp hv ⟨⟨hs, hs⟩, hu, hu⟩
          fun κ => .inl (by simp [clsE, RelM])⟩
    case TupleType Ts =>
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      have ht' := ht
      simp only [tcE, Option.map_eq_some_iff] at ht'
      obtain ⟨As, hAs, -⟩ := ht'
      simp only [erase, Ty.TupleType.injEq] at hE
      simp only [perTy] at hp
      obtain ⟨m, xs, xs', h1, h2, hx⟩ := ihL hes hE hp hAs (by simpa only [pure_expr] using hpe) fun x h => by simpa [occurs_free] using h
      exact ⟨m, _, _, by rw [eval]; simp only [h1], by rw [eval]; simp only [h2],
        perT_tuple.2 ⟨_, _, rfl, rfl, hx⟩⟩
    case FunctionType Ts U =>
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      have ht' := ht
      simp only [tcE] at ht'
      obtain ⟨B, hB, hBU⟩ := Option.map_eq_some_iff.mp (ite_none_some ht')
      simp only [erase, Ty.FunctionType.injEq] at hE
      have hl := lamTys_dflt hE.1
      unfold lamTys at hl
      rw [hl] at hB hBU
      have hBU : B = U := by simpa using hBU
      have hBU : erase B = U := by rw [hBU, hE.2]
      simp only [perTy, Bool.and_eq_true] at hp
      simp only [pure_expr, Bool.and_eq_true] at hpe
      refine ⟨0, _, _, by rw [eval]; rfl, by rw [eval]; rfl,
        per_clo hO hE.1 hp.1 hp.2 hB hBU hpe.2 (reads_declared_of_declared hpe.1) hdc (tenv_trim hvs _)
          (ctxV_trim hV _) (ctxV_trim hV' _) b1.trim b2.trim fun ws ws' hw v1 v2 c1 c2 => ih (dfltCtxOk_params hΓ _ _) hb hE.2 hp.2 hB hpe.2 (by
            simpa only [param_types_dflt] using ctxDecl_params (reads_declared_of_declared hpe.1) hdc) ws ws' hw v1 v2 c1 c2⟩
    case ADTType s Us =>
      split at h
      · cases h
      split at h
      rotate_left
      · cases h
      next c hc =>
      split at h
      rotate_left
      · cases h
      next Fs hF =>
      obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp h
      have hpF : perTys P (erase_all Fs) = true := perTys_iff.2 fun T hT => by
        cases hf : perFo P (.ADTType s Us)
        · exact (perTy_rk_adt hp hf hF T hT).1
        · exact perTy_of_fo T (foTys_all.1 (ctorTys_foTys hF (perFo_fo hf)) T hT)
            ((perFo_keysB hf).ctorTys hF T hT)
      have ht' := ht
      simp only [tcE] at ht'
      split at ht'
      rotate_left
      · cases ht'
      next s' hs' =>
      split at ht'
      rotate_left
      · cases ht'
      next Gs As hG hAs =>
      split at ht'
      rotate_left
      · cases ht'
      next hc' =>
      simp only [Option.some.injEq, Ty.ADTType.injEq] at ht'
      obtain ⟨rfl, -⟩ := ht'
      simp only [Bool.and_eq_true] at hc'
      obtain ⟨m, xs, xs', h1, h2, hx⟩ := ihL hes (erase_all_erase_all _)
        hpF hAs (by simp only [pure_expr, Bool.and_eq_true] at hpe; simp_all) fun x h => by simp [occurs_free, h]
      have hcon : ∀ {ws m xs}, eval_list O P true m (.Env [] ws) es = .Ok xs →
          eval O P true m (.Env [] ws) (.ADT c Us es) =
            .Ok (.ADTV c (erase_all (O.resolve_all [] Us)) xs) := by
        intro ws m xs h1
        have h3 := hc'.1.1.1
        rw [eval]
        simp only [h1]
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pCs, pSs] at h3 hs' hF
        obtain ⟨c', fl, hk⟩ : ∃ c' fl, lookup_ctor cs c = .Ok (.Constructor c' s' fl) := by
          unfold ctorSortP at hs'
          split at hs'
          · next hk => cases hs'; exact ⟨_, _, hk⟩
          · cases hs'
        obtain ⟨nm, tp, eqf, hs⟩ : ∃ nm tp eqf, lookup_sort ss s' = .Ok (.Sort nm tp none eqf) := by
          unfold invOk at h3
          split at h3
          · next hs => exact ⟨_, _, _, hs⟩
          · simp [findInst, findK] at h3
          · cases h3
        simp only [construct, hk, hs]
        rfl
      by_cases hf : foI P (.ADTType s' Us)
      · exact fo (m := m) hf (hcon h1) (hcon h2) (by
          simp only [canonD, perL_foI (foTys_all.1 (ctorTys_foTys hF hf.1)) (hf.2.ctorTys hF) hx])
      · obtain ⟨_, _, _, hv, -, -⟩ := tcv_adt (tv hV b1 (hcon h1))
        simp only [Value.ADTV.injEq] at hv
        exact ⟨m, _, _, hcon h1, hcon h2,
          (perT_adt hf).2 ⟨hp, c, xs, xs', Fs, by rw [hv.2.1], by rw [hv.2.1], hF, hx⟩⟩

/-- Where the oracle is one of the typings, the default function values are of a class. -/
theorem dfltPer_of [ByResults] [KeepsAdmitted O P] (hO : O.Sound) (hcc : O.ConsistentC O.answer) : DfltPer O P := by
  have key : ∀ T v, erase T = T → perTy P T = true → dfltV (pCs P) (pSs P) T = some v →
      PerS O P T v v := by
    intro T v hE hp h
    cases T <;> simp only [dfltV, reduceCtorEq] at h
    case FunctionType Ts U =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [perTy, Bool.and_eq_true] at hp
    simp only [erase, Ty.FunctionType.injEq] at hE
    have ht := dfltB_tc hb
    have hl := lamTys_dflt hE.1
    unfold lamTys at hl
    rw [hl] at ht
    have hbd : ∀ e, CtxBound (dfltCtx (tyPars (erase U))) (dfltVars (tyPars (erase U))) e := fun e x _ =>
      ⟨fun h => by
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨a, -, ha⟩ := ibVarTy_dfltCtx hT
        exact ⟨_, ha⟩, fun ⟨_, h⟩ => lookup_dfltVars h⟩
    have hvs : TEnvp (fnSpec O P) (dfltCtx (tyPars (erase U))) (dfltVars (tyPars (erase U)))
        (dfltVars (tyPars (erase U))) := by
      refine ⟨fun x T a _ ha h => (by rw [ha] at h; cases h), fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
      obtain ⟨p, rfl, hp⟩ := ibVarTy_dfltCtx hx
      rw [hp] at ha ha'
      cases ha; cases ha'
      simp only [erase]
      exact trp_of_per
        (perT_self_fo (by simp [FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy]) (.base (by simp [baseV])))
    have hV : CtxV O P (dfltCtx (tyPars (erase U))) (dfltVars (tyPars (erase U))) := fun x T a hx ha => by
      obtain ⟨p, rfl, hp⟩ := ibVarTy_dfltCtx hx
      rw [hp] at ha
      cases ha
      simp only [erase]
      exact .base (by simp [baseV])
    have hpu := dfltB_pure hb
    simp only [lamsPure, partsOk, pureParts, Bool.and_eq_true, List.isEmpty_nil, Bool.true_or, and_true,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpu
    obtain ⟨⟨hpe, hrd⟩, hdc⟩ := hpu
    have hdc : CtxDecl (pSs P) (dfltCtx (tyPars (erase U))) (.Lambda (Ts.map (.Param "$x")) b) :=
      ctxDecl_of_mem fun p hp hx => (hdc p hp).resolve_left (by simp [hx])
    have hbE := (Option.filter_eq_some_iff.mp hb).1
    rw [hE.2] at hbE ht hbd hvs hdc hV ⊢
    exact per_clo hO hE.1 hp.1 hp.2 ht hE.2 hpe hrd hdc hvs hV hV (hbd _) (hbd _) fun ws ws' hw v1 v2 c1 c2 =>
      dfltE_per hO hcc 100 (dfltCtxOk_params (dfltCtx_ok _) _ _) hbE hE.2 hp.2 ht hpe (by
        simpa only [param_types_dflt] using ctxDecl_params hrd hdc) ws ws' hw v1 v2 c1 c2
  intro T v hp h
  exact key (erase T) v (erase_erase T) hp h

end Inox.Joined
