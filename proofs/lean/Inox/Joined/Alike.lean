/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SideTyping
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Function values that fail at the same arguments

`λx. h(x) + x` has a value exactly where `h(x)` has one, and so has `λx. x + h(x)`. `sideAlike` checks of two
function values that each has a value wherever the other has one (`side_alike`), so that both have values at an
argument where they differ. The body of one is evaluated where that of the other has a value: the
expressions that this one evaluates have values (`Inox.Halts.readAll`), and with these known, the body has one
(`valuedIn`), in each branch of the conditionals at the top of either (`alikeIn`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Simplified

/-- `b` with the variables `ws` for `ps`. -/
def renamed : List Id → List Id → Expr → Option Expr
  | [], [], b => some b
  | p :: ps, w :: ws, b => (substL p (.Variable w) 1000 b).bind (renamed ps ws)
  | _, _, _ => none

/-- The application of the function value of `e` to the variables `ws`: for a lambda, its body. -/
def bodyWith (ws : List Id) : Expr → Option Expr
  | .Lambda ps b => if ws.all fun w => !(param_ids ps).contains w then renamed (param_ids ps) ws b else none
  | e => some (.Application e (ws.map .Variable))

/-- What is known has a condition with both values. -/
def Known.absurd (K : Known) : Bool :=
  K.trues.any fun p => K.trues.any fun q => p.1 != q.1 && exprBeq p.2 q.2

/-- The expression `b` has a value where `a` has one. -/
def alikeIn (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Nat → Known → List (Id × Ty) → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, K, Γ, a, b =>
    let K : Known := { K with vals := Inox.Halts.readAll 1000 a ++ K.vals }
    let V := valuedIn W fs cs ss GT noRich 1000 false [] K Γ
    K.absurd || V b ||
    (match a with
      | .IfExpr c t f => alikeIn W fs cs ss GT n (K.assume true c) Γ t b && alikeIn W fs cs ss GT n (K.assume false c) Γ f b
      | .Assume c t => alikeIn W fs cs ss GT n (K.assume true c) Γ t b
      | _ => false) ||
    match b with
      | .IfExpr c t f => isTy .BooleanType (tcE cs ss GT [] Γ c) && V c &&
        alikeIn W fs cs ss GT n (K.assume true c) Γ a t && alikeIn W fs cs ss GT n (K.assume false c) Γ a f
      | .Assume c t => K.trues.any (fun p => p.1 && exprBeq p.2 c) && alikeIn W fs cs ss GT n K Γ a t
      | _ => false

variable {O : Oracle} {P : Program}

theorem Known.absurd_ok (hO : EvalOk O P) {A : Ask} {tys : List TypeBinding} {K : Known} {vs : List Binding}
    (h : KnownV A O P tys K vs) (ha : K.absurd = true) : False := by
  simp only [Known.absurd, List.any_eq_true, Bool.and_eq_true] at ha
  obtain ⟨p, hp, q, hq, hne, he⟩ := ha
  obtain ⟨m, hm⟩ := h.trues p hp
  obtain ⟨k, hk⟩ := h.trues q hq
  rw [exprBeq_eq _ _ he] at hm
  have h1 := eval_up hO (le_max_left m k) hm
  rw [eval_up hO (le_max_right m k) hk] at h1
  simp only [Result.Ok.injEq, Value.BoolV.injEq] at h1
  simp [h1] at hne

set_option maxHeartbeats 1000000 in
/-- An expression of `alikeIn` has a value. -/
theorem alikeIn_sound [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hS : O.Sound) (hRsp : O.Respects)
    (hTW : O.TypingWF P) (hO : EvalOk O P)
    {W : List (Callee × List Ty × List Ty)} {R : Ty → Value → Prop} (hW : CallsV O P R W)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {E : List (Id × Ty) → List Binding → Prop} (hA : Rich O P GT noRich R E)
    {Γ Γ0 : List (Id × Ty)} {vs vs0 : List Binding} (hRt : Rooted Γ0 vs0 Γ vs) (hV : CtxV O P Γ vs) :
    ∀ (n : Nat) (K : Known) (a b : Expr), alikeIn W (pFs P) (pCs P) (pSs P) GT n K Γ a b = true →
      LamsAt (.admitted O P) P GT [] Γ0 [] vs0 Γ b → CtxBound Γ vs b → KnownV (.admitted O P) O P [] K vs →
      (∃ m v, eval O P true m (.Env [] vs) a = .Ok v) → ∃ m v, eval O P true m (.Env [] vs) b = .Ok v
  | 0, _, _, _, h, _, _, _, _ => by simp [alikeIn] at h
  | n + 1, K, a, b, h, hL, hB, hK, ⟨m, v, hv⟩ => by
    have ih := alikeIn_sound hS hRsp hTW hO hW hGT hA hRt hV n
    unfold alikeIn at h
    dsimp only at h
    generalize hK0 : ({ K with vals := Inox.Halts.readAll 1000 a ++ K.vals } : Known) = K' at h
    have hK' : KnownV (.admitted O P) O P [] K' vs := by
      subst hK0
      refine ⟨hK.funs, fun e he => ?_, hK.trues, hK.lams⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨w, hw⟩ := Inox.Halts.readAll_ok (Inox.Complete.feval_of_eval hS hRsp hTW hv) he
        exact ⟨w, m, Inox.Truth.feval_sound_guarded hS hTW.toAnswered hw⟩
      · exact hK.vals e he
    have hval : ∀ {e : Expr}, valuedIn W (pFs P) (pCs P) (pSs P) GT noRich 1000 false [] K' Γ e = true →
        LamsAt (.admitted O P) P GT [] Γ0 [] vs0 Γ e → CtxBound Γ vs e → Val (.admitted O P) O P GT [] [] Γ vs e :=
      fun he hL hB => valuedIn_sound hO hW hGT hA _ _ ⟨.inr rfl, fun _ => rfl⟩ tyAgree_nil _ _ _ _ he hL hRt hV hB hK'
        (fun h => by cases h)
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact (Known.absurd_ok hO hK' h).elim
    · obtain ⟨w, ⟨k, hk⟩, -⟩ := hval h hL hB
      exact ⟨k, w, hk⟩
    · split at h
      · next c t f =>
        simp only [Bool.and_eq_true] at h
        rw [eval, eval_bool] at hv
        cases hc : eval O P true m (.Env [] vs) c with
        | Stuck => simp [hc] at hv
        | OutOfFuel => simp [hc] at hv
        | Ok u =>
          rw [hc] at hv
          cases u <;> simp only [reduceCtorEq] at hv
          rename_i d
          cases d
          · exact ih _ _ _ h.2 hL hB (knownV_assume hK' hc) ⟨m, v, by simpa using hv⟩
          · exact ih _ _ _ h.1 hL hB (knownV_assume hK' hc) ⟨m, v, by simpa using hv⟩
      · next c t =>
        rw [eval, eval_bool] at hv
        cases hc : eval O P true m (.Env [] vs) c with
        | Stuck => simp [hc] at hv
        | OutOfFuel => simp [hc] at hv
        | Ok u =>
          rw [hc] at hv
          cases u <;> simp only [reduceCtorEq] at hv
          rename_i d
          cases d
          · simp at hv
          · exact ih _ _ _ h hL hB (knownV_assume hK' hc) ⟨m, v, by simpa using hv⟩
      · cases h
    · split at h
      · next c t f =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := h
        have hB' : ∀ {e}, (∀ x, occurs_free x e = true → occurs_free x (.IfExpr c t f) = true) → CtxBound Γ vs e :=
          fun hs x hx => hB x (hs x hx)
        obtain ⟨d, k, hk⟩ := val_bool hc (hval h1 (hL.kid (by simp [valKids])) (hB' fun x hx => by simp [occurs_free, hx]))
        cases d
        · obtain ⟨l, w, hl⟩ := ih _ _ _ h3 (hL.kid (by simp [valKids])) (hB' fun x hx => by simp [occurs_free, hx])
            (knownV_assume hK' hk) ⟨m, v, hv⟩
          refine ⟨max k l, w, ?_⟩
          rw [eval]
          simp only [eval_bool, eval_up hO (le_max_left k l) hk, Bool.false_eq_true, dite_false]
          exact eval_up hO (le_max_right k l) hl
        · obtain ⟨l, w, hl⟩ := ih _ _ _ h2 (hL.kid (by simp [valKids])) (hB' fun x hx => by simp [occurs_free, hx])
            (knownV_assume hK' hk) ⟨m, v, hv⟩
          refine ⟨max k l, w, ?_⟩
          rw [eval]
          simp only [eval_bool, eval_up hO (le_max_left k l) hk, dite_true]
          exact eval_up hO (le_max_right k l) hl
      · next c t =>
        simp only [Bool.and_eq_true, List.any_eq_true] at h
        obtain ⟨⟨p, hp, h1, h2⟩, h⟩ := h
        obtain ⟨k, hk⟩ := hK'.trues p (by subst hK0; exact hp)
        rw [h1, exprBeq_eq _ _ h2] at hk
        obtain ⟨l, w, hl⟩ := ih _ _ _ h (hL.kid (by simp [valKids])) (fun x hx => hB x (by simp [occurs_free, hx])) hK'
          ⟨m, v, hv⟩
        refine ⟨max k l, w, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left k l) hk, dite_true]
        exact eval_up hO (le_max_right k l) hl
      · cases h

theorem renamed_len : ∀ {ps ws : List Id} {b b' : Expr}, renamed ps ws b = some b' → ps.length = ws.length
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _, _, h => by
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    simp [renamed_len h]
  | [], _ :: _, _, _, h => by simp [renamed] at h
  | _ :: _, [], _, _, h => by simp [renamed] at h

/-- What is bound to variables has the same value in front of any environment. -/
theorem lookup_append_same : ∀ {ids : List Id} {xs : List Value} {cs : List Binding}, bind_all ids xs = .Ok cs →
    ∀ {x : Id}, x ∈ ids → ∀ E E' : List Binding, lookup_var (append_env cs E) x = lookup_var (append_env cs E') x
  | [], _, _, _, _, hx, _, _ => by cases hx
  | y :: ids, [], _, h, _, _, _, _ => by simp [bind_all] at h
  | y :: ids, v :: xs, cs, h, x, hx, E, E' => by
    rw [bind_all] at h
    split at h
    · next cs' hcs =>
      cases h
      simp only [append_env, lookup_var]
      by_cases hxy : x = y
      · simp [hxy]
      · simpa [hxy] using lookup_append_same hcs (List.mem_of_ne_of_mem hxy hx) E E'
    · cases h
    · cases h

/-- Distinct variables have the values that they are bound to. -/
theorem lookup_bind_self : ∀ {ids : List Id} {xs : List Value} {cs : List Binding}, ids.Nodup → bind_all ids xs = .Ok cs →
    ∀ E : List Binding, List.Forall₂ (fun w y => lookup_var (append_env cs E) w = .Ok y) ids xs
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, h, _ => by simp [bind_all] at h
  | y :: ids, v :: xs, cs, hnd, h, E => by
    rw [List.nodup_cons] at hnd
    rw [bind_all] at h
    split at h
    · next cs' hcs =>
      cases h
      have hr := List.forall₂_iff_zip.mp (lookup_bind_self hnd.2 hcs E)
      refine .cons (by simp [append_env, lookup_var]) (List.forall₂_iff_zip.mpr ⟨hr.1, fun {w x} hm => ?_⟩)
      have hl := hr.2 hm
      have : w ≠ y := fun he => hnd.1 (he ▸ (List.of_mem_zip hm).1)
      simp [append_env, lookup_var, this, hl]
    · cases h
    · cases h

/-- The variables `ws` for `ps` have the values that `ps` have. -/
theorem renamed_eval {tys : List TypeBinding} {E : List Binding} {n : Int} :
    ∀ {ps ws : List Id} {ys : List Value} {b b' : Expr} {cs : List Binding}, renamed ps ws b = some b' →
      bind_all ps ys = .Ok cs → (∀ w ∈ ws, w ∉ ps) → List.Forall₂ (fun w y => lookup_var E w = .Ok y) ws ys →
      feval noGraph O P n (.Env tys (append_env cs E)) b = feval noGraph O P n (.Env tys E) b'
  | [], [], ys, b, b', cs, h, hb, _, hl => by
    cases hl
    rw [bind_all] at hb; cases hb
    cases h; rfl
  | p :: ps, w :: ws, ys, b, b', cs, h, hb, hd, hl => by
    cases hl with
    | @cons _ y _ ys hy hl =>
    obtain ⟨b1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [bind_all] at hb
    split at hb
    · next cs' hcs =>
      cases hb
      have hw : lookup_var (append_env cs' E) w = .Ok y := by
        rw [Inox.Bridge.lookup_bind_not _ hcs fun hm => hd w List.mem_cons_self (.tail _ hm)]; exact hy
      rw [← renamed_eval h2 hcs (fun w' hw' hm => hd w' (.tail _ hw') (.tail _ hm)) hl]
      exact substL_eval Inox.FLocal.asmC_local (env := .Env tys (append_env cs' E)) (by rw [fevalA, env_vars, hw]) 1000 b b1 h1
    · cases hb
    · cases hb
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp [renamed] at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp [renamed] at h

/-- A value of `bodyWith` where the variables `ws` have the values `ys` is a result of the function value at `ys`. -/
theorem bodyWith_has (hS : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF P) (hO : EvalOk O P) {ws : List Id}
    {e b : Expr} (h : bodyWith ws e = some b) {bs cs : List Binding} {ys : List Value} (hcs : bind_all ws ys = .Ok cs)
    (hws : ∀ w ∈ ws, occurs_free w e = false)
    (hl : List.Forall₂ (fun w y => lookup_var (append_env cs bs) w = .Ok y) ws ys)
    {m : Int} {v : Value} (hv : eval O P true m (.Env [] bs) e = .Ok v) :
    (∃ a, Has O P v ys a) ↔ ∃ k a, eval O P true k (.Env [] (append_env cs bs)) b = .Ok a := by
  have hag : Inox.Local.Agree e (append_env cs bs) bs := fun z hz =>
    Inox.Bridge.lookup_bind_not _ hcs fun hm => by rw [hws z hm] at hz; cases hz
  unfold bodyWith at h
  split at h
  · next ps b0 =>
    split at h
    swap
    · cases h
    next hd =>
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
    simp only [eval, Result.Ok.injEq] at hv
    subst hv
    have hlen : (param_ids ps).length = ys.length := (renamed_len h).trans hl.length_eq
    obtain ⟨ds, hds⟩ := Inox.Lowered.bind_all_ok' hlen
    -- the body in the environment that the closure has, and in that of the variables
    have hb : ∀ k, eval O P true k (.Env [] (append_env ds (sort_bindings (trim_vars (.Lambda ps b0) [] bs)))) b0 =
        eval O P true k (.Env [] (append_env ds (append_env cs bs))) b0 := fun k => by
      refine Inox.Local.eval_local (fun z hz => ?_) k
      by_cases hm : z ∈ param_ids ps
      · exact lookup_append_same hds hm _ _
      · have ho : occurs_free z (.Lambda ps b0) = true := by
          have hm : mem_id z (param_ids ps) = false := by
            rw [← Bool.not_eq_true, Inox.Canon.mem_id_iff]; exact hm
          simp [occurs_free, hz, hm]
        rw [Inox.Bridge.lookup_bind_not _ hds hm, Inox.Bridge.lookup_bind_not _ hds hm, hag z ho]
        exact Inox.Canon.lookup_sort_trim ho bs
    have hr := fun n => renamed_eval (O := O) (P := P) (tys := []) (n := n) h hds hd hl
    constructor
    · rintro ⟨a, k, ha⟩
      simp only [apply, capture] at ha
      split at ha
      · cases ha
      · rw [hds] at ha
        simp only at ha
        rw [hb] at ha
        have := Inox.Complete.feval_of_eval hS hRsp hTW ha
        rw [hr] at this
        exact ⟨_, a, Inox.Truth.feval_sound_guarded hS hTW.toAnswered this⟩
    · rintro ⟨k, a, ha⟩
      have := Inox.Complete.feval_of_eval hS hRsp hTW ha
      rw [← hr] at this
      have := Inox.Truth.feval_sound_guarded hS hTW.toAnswered this
      rw [← hb] at this
      refine ⟨a, max k 0 + 1, ?_⟩
      have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
      simp only [apply, capture, hn, hds, dite_false, add_sub_cancel_right]
      exact eval_up hO (le_max_left _ _) this
  · cases h
    have he : ∀ k, eval O P true k (.Env [] (append_env cs bs)) e = eval O P true k (.Env [] bs) e :=
      Inox.Local.eval_local hag
    have hvars : ∀ k, eval_list O P true k (.Env [] (append_env cs bs)) (ws.map .Variable) = .Ok ys := fun k => by
      clear hws hcs hag he
      induction hl with
      | nil => rw [List.map_nil, eval_list]
      | cons h _ ih => simp only [List.map_cons, eval_list, eval, env_vars, h, ih]
    constructor
    · rintro ⟨a, k, ha⟩
      refine ⟨max m k, a, ?_⟩
      rw [eval, he, eval_up hO (le_max_left m k) hv]
      simp only [hvars]
      exact (hO.apply (le_max_right m k) _ _).ok ha
    · rintro ⟨k, a, ha⟩
      rw [eval, he] at ha
      split at ha
      · next w hw =>
        simp only [hvars] at ha
        have h1 := eval_up hO (le_max_left m k) hv
        rw [eval_up hO (le_max_right m k) hw] at h1
        cases h1
        exact ⟨a, k, ha⟩
      · cases ha
      · cases ha

/-- The function value of the expression `g`, of parameters of the types `Ts`, has a value wherever that of `f` has one,
where the constraints and the condition `c` hold; `ws` are variables that `f` and `g` don't mention. -/
def sideHasLike (R : InputRead) (c : Expr) (ws : List Id) (Ts : List Ty) (f g : Expr) : Bool :=
  match bodyWith ws f, bodyWith ws g with
  | some a, some b =>
    let e := Expr.Tuple [f, g]
    let Γ := ws.zip Ts ++ sideCtx R e
    ws.length == Ts.length && ws.all (fun w => !(fvE e).contains w) && sideVars R e &&
      (fvE b).all (fun x => ws.contains x || (fvE e).contains x) &&
      lamsPure R.ctors R.sorts (R.stepGt b) [] Γ b &&
      alikeIn (sideUnints R) R.funs R.ctors R.sorts (R.stepGt b) 100 ((sideKnown R c e).keep fun x => !ws.contains x) Γ a b
  | _, _ => false

/-- `sideHasLike`. -/
theorem side_hasLike (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    {c : Expr} (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true))
    {f g : Expr} {ws : List Id} {Ts : List Ty} (hnd : ws.Nodup) (hTs : erase_all Ts = Ts) (he : sideHasLike R c ws Ts f g = true)
    {fv gv : Value} {m : Int}
    (hf : feval noGraph O R.program m (.Env [] bs) f = .Ok fv) (hg : feval noGraph O R.program m (.Env [] bs) g = .Ok gv)
    {ys : List Value} (hyt : TCVL O R.program Ts ys) (hv : ∃ a, Has O R.program fv ys a) :
    ∃ a, Has O R.program gv ys a := by
  unfold sideHasLike at he
  split at he
  swap
  · cases he
  next a b hfa hgb =>
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨⟨hl, hfr⟩, hs⟩, hfv⟩, hp⟩, hal⟩ := he
  simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hfr
  have hlen : ws.length = ys.length := hl.trans (tcvl_length hyt)
  obtain ⟨cs, hcs⟩ := Inox.Lowered.bind_all_ok' hlen
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
  have hGT := stepGt_sub hO hTW b
  have hK := sideKnown_ok hO hTW h hbs hc (.Tuple [f, g])
  have hE := evalOk_of_sound (P := R.program) hO
  have hfree : ∀ e ∈ [f, g], ∀ w ∈ ws, occurs_free w e = false := fun e hm w hw => by
    rw [← Bool.not_eq_true]
    exact fun ho => hfr w hw (fvE_sound _ (by rw [occurs_free]; exact occurs_free_exprs_of_mem ho hm))
  have hlk := lookup_bind_self hnd hcs bs
  have hf' := Inox.Truth.feval_sound_guarded hO hTW.toAnswered hf
  have hg' := Inox.Truth.feval_sound_guarded hO hTW.toAnswered hg
  rw [bodyWith_has hO hRsp hTW hE hfa hcs (hfree f (by simp)) hlk hf'] at hv
  rw [bodyWith_has hO hRsp hTW hE hgb hcs (hfree g (by simp)) hlk hg']
  have hK' := knownV_keep (A := .admitted O R.program) (vs' := append_env cs bs)
    ⟨fun f As w hf hw xs hx => hK.funs f As w hf hw xs hx.weak, hK.vals, hK.trues, hK.lams⟩
    (q := fun x => !ws.contains x) fun x hx => by
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hx
      exact Inox.Bridge.lookup_bind_not _ hcs hx
  exact alikeIn_sound hO hRsp hTW hE
    (sideUnints_ok InterpsOk.typed hO.toSoundRest fun htot h hsh hxs => typed_total hO hTW htot h hsh hxs) hGT rich_none
    rooted_self (ctxV_bind hV (by rw [hTs]; exact hyt) hcs) _ _ a b hal
    ((KeepsAdmitted.lamsOk_sub hO hGT hp).root (.inr tysOk_nil))
    (CtxBound.bind hl hcs fun x h1 h2 => hB x (by
      have := List.all_eq_true.mp hfv x (fvE_sound _ h2)
      simp only [Bool.or_eq_true, List.contains_iff_mem] at this
      exact fvE_complete _ (this.resolve_left fun hm => by rw [Inox.Canon.mem_id_iff.mpr hm] at h1; cases h1)))
    hK' hv

end Inox.Joined
