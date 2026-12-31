/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.DiffInput
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Expressions whose function values have values at every argument

`totS fs cs ss GT n σ S F Γ e Ts` checks that in a program of total functions, a function value of the
expression `e` has a value at every argument of the types `Ts` (`TotV`), where the variables of `S`
have values of their types for the semantics, and those of `F` function values that have values at
the arguments of the types that `F` gives (`totS_sound`): `e` is an expression that the semantics
gives a type of functions of the parameters `Ts` (`hasTyE`), a lambda whose body always has a value
(`valuedS`), or a let, a conditional, an application of a lambda or a call whose result is so.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- Values of the types `Ts` that the variables `ids` are bound to. -/
theorem bind_all_typed {O : Oracle} {P : Program} {E : Env} : ∀ {ids : List Id} {Ts : List Ty}
    {vs : List Value} {bs : List Binding}, ids.length = Ts.length → bind_all ids vs = .Ok bs →
    List.Forall₂ (fun v T => O.has_type P E v T = true) vs Ts → ∀ {x : Id}, x ∈ ids →
    ∃ T, (ids.zip Ts).lookup x = some T ∧ ∃ w, lookup_var bs x = .Ok w ∧ O.has_type P E w T = true
  | [], _, _, _, _, _, _, _, hx => by cases hx
  | y :: ids, [], _, _, hl, _, _, _, _ => by simp at hl
  | y :: ids, T :: Ts, [], _, _, h, _, _, _ => by simp [bind_all] at h
  | y :: ids, T :: Ts, v :: vs, bs, hl, h, .cons ht hts, x, hx => by
    simp only [bind_all] at h
    split at h
    · next bs' h' =>
      simp only [Result.Ok.injEq] at h; subst h
      by_cases hxy : x = y
      · subst hxy
        exact ⟨T, by simp, v, by simp [lookup_var], ht⟩
      · obtain ⟨T', h1, w, h2, h3⟩ := bind_all_typed (by simpa using hl) h' hts
          ((List.mem_cons.mp hx).resolve_left hxy)
        have hb : (x == y) = false := by simpa using hxy
        exact ⟨T', by rw [List.zip_cons_cons, List.lookup_cons, hb]; exact h1, w,
          by simp [lookup_var, hxy, h2], h3⟩
    · cases h
    · cases h

theorem lookup_zip_not_mem : ∀ {ids : List Id} {Ts : List Ty} {x : Id}, x ∉ ids →
    (ids.zip Ts).lookup x = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | y :: ids, T :: Ts, x, hx => by
    simp only [List.mem_cons, not_or] at hx
    have hb : (x == y) = false := by simpa using hx.1
    rw [List.zip_cons_cons, List.lookup_cons, hb]
    exact lookup_zip_not_mem hx.2

/-- The variables of `S` that the closure of the lambda `l` captures, under its parameters `ids`, of
the types `Bs` where these are known. -/
def underS (S : List (Id × Ty)) (l : Expr) (ids : List Id) (Bs : Option (List Ty)) : List (Id × Ty) :=
  (match Bs with
    | some Bs => if ids.length == Bs.length then ids.zip Bs else []
    | none => []) ++
    (S.filter fun p => occurs_free p.1 l).filter fun p => !mem_id p.1 ids

/-- The function values of `e` have values at every argument of the types `Ts`, as found within `n`
of its nested expressions. -/
def totS (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × Ty) → Known → List (Id × Ty) → Expr → List Ty → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, σ, S, F, Γ, e, Ts =>
    (match hasTyE fs cs ss GT n σ S F Γ e with
      | some (.FunctionType Us _) => ebeqs Us Ts
      | _ => false) ||
    match e with
    | .Lambda ps b => (param_ids ps).length == Ts.length &&
      valuedS fs cs ss GT n σ (underS S e (param_ids ps) (some Ts))
        (F.keep fun x => occurs_free x e && !mem_id x (param_ids ps)) ((param_ids ps).zip Ts ++ Γ) b
    | .Let y v b => match tcE cs ss GT σ Γ v with
      | some T => totS fs cs ss GT n σ
        ((match hasTyE fs cs ss GT n σ S F Γ v with
          | some U => [(y, U)]
          | none => []) ++ S.filter (·.1 != y)) (F.keep (· != y)) ((y, T) :: Γ) b Ts
      | none => false
    | .IfExpr c t f => totS fs cs ss GT n σ S (F.assume true c) Γ t Ts &&
      totS fs cs ss GT n σ S (F.assume false c) Γ f Ts
    | .Application (.Lambda ps b) es => match tcL cs ss GT σ Γ es with
      | some As => (param_ids ps).length == As.length &&
        totS fs cs ss GT n σ
          (underS S (.Lambda ps b) (param_ids ps) (es.mapM (hasTyE fs cs ss GT n σ S F Γ)))
          (F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)) ((param_ids ps).zip As ++ Γ) b Ts
      | none => false
    | .FunctionInvocation f tps es => match tcL cs ss GT σ Γ es with
      | some As => match lookup_fun fs f with
        | .Ok (.FunDef _ tparams xs _ _ b) => xs.length == As.length &&
          totS fs cs ss GT n (tparams.zip (erase_all (tps.map (esubst fun x => σ.lookup x)))) (underS [] (.Lambda [] b) xs (es.mapM (hasTyE fs cs ss GT n σ S F Γ)))
            {} (xs.zip As) b Ts
        | _ => false
      | none => false
    | _ => false

/-- The function value `v` has a value at every argument of the types `Ts`. -/
def TotV (O : Oracle) (P : Program) (Ts : List Ty) (v : Value) : Prop :=
  ∀ ys, TCVLA (.none O) P Ts ys → O.have_types P (.Env [] []) ys Ts = true → ∃ a, Has O P v ys a

variable {O : Oracle} {P : Program}

/-- `TysV` of variables bound to values of their types, and the others of `S`. -/
theorem tysV_append {S : List (Id × Ty)} {vs vs' : List Binding} (h : TysV O P S vs)
    (hP : O.Sound ∧ O.TypingWF P ∧ TotalFns P) {ids : List Id} {Bs : List Ty} {xs : List Value}
    {bs : List Binding} {q : Id → Bool} (hv : ∀ x, q x = true → lookup_var vs' x = lookup_var vs x)
    (hl : ids.length = Bs.length) (hb : bind_all ids xs = .Ok bs)
    (hx : List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs Bs) :
    TysV O P (ids.zip Bs ++ (S.filter fun p => q p.1).filter fun p => !mem_id p.1 ids)
      (append_env bs vs') := by
  refine ⟨fun _ => hP, fun x T hT => ?_⟩
  by_cases hm : x ∈ ids
  · obtain ⟨T', hT', w, hw, ht⟩ := bind_all_typed hl hb hx hm
    rw [List.lookup_append, hT', Option.some_or, Option.some.injEq] at hT
    subst hT
    exact ⟨w, by rw [append_env_list, lookup_append_of_ok hw], ht⟩
  · rw [List.lookup_append, lookup_zip_not_mem hm, Option.none_or] at hT
    obtain ⟨-, hT⟩ := lookup_filter_some (q := fun y => !mem_id y ids) hT
    obtain ⟨hq, hT⟩ := lookup_filter_some (q := q) hT
    rw [Inox.Bridge.lookup_bind_not _ hb hm, hv x hq]
    exact h.2 x T hT

/-- `TysV` of the variables of the body of a lambda (`underS`), where its closure is applied. -/
theorem tysV_under {S : List (Id × Ty)} {vs : List Binding} (h : TysV O P S vs)
    (hP : O.Sound ∧ O.TypingWF P ∧ TotalFns P) {l : Expr} {ids : List Id} {Bs : Option (List Ty)}
    {xs : List Value} {bs vs' : List Binding}
    (hv : ∀ x, occurs_free x l = true → lookup_var vs' x = lookup_var vs x)
    (hb : bind_all ids xs = .Ok bs)
    (hx : ∀ Bs', Bs = some Bs' →
      List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs Bs') :
    TysV O P (underS S l ids Bs) (append_env bs vs') := by
  have h0 : TysV O P ((S.filter fun p => occurs_free p.1 l).filter fun p => !mem_id p.1 ids)
      (append_env bs vs') :=
    tysV_filter (q := fun x => !mem_id x ids) (tysV_filter (q := fun x => occurs_free x l) h hv)
      fun x hx => Inox.Bridge.lookup_bind_not _ hb fun hm => by
        simp [Inox.Canon.mem_id_iff.mpr hm] at hx
  unfold underS
  cases Bs with
  | none => exact h0
  | some Bs =>
    by_cases hl : ids.length = Bs.length
    · simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact tysV_append h hP (q := fun x => occurs_free x l) hv hl hb (hx _ rfl)
    · simp only [beq_eq_false_iff_ne.mpr hl, Bool.false_eq_true, ↓reduceIte]
      exact h0

/-- The values of a list of expressions of `hasTyE` are of the types that it gives. -/
theorem hasTyEs_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    (n : Nat) {σ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    {S : List (Id × Ty)} {F : Known} {Γ : List (Id × Ty)} {vs : List Binding}
    [EvalAdmits (.none O) P] [CollsOk (.none O) O P]
    (hV : CtxVA (.none O) P Γ vs) (hF : KnownV (.none O) O P tys F vs) (hS : TysV O P S vs) :
    ∀ {es : List Expr} {Bs : List Ty}, (∀ a ∈ es, CtxBound Γ vs a) →
      es.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = some Bs → ∀ {m : Int} {xs : List Value},
      eval_list O P true m (.Env tys vs) es = .Ok xs →
      List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) xs Bs
  | [], Bs, _, h, m, xs, hx => by
    simp only [List.mapM_nil] at h
    cases h
    rw [eval_list] at hx; cases hx; exact .nil
  | a :: l, Bs, hB, h, m, xs, hx => by
    rw [List.mapM_cons] at h
    cases ha : hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ a with
    | none => simp [ha] at h
    | some B =>
    cases hl : l.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) with
    | none => simp [ha, hl] at h
    | some Bs' =>
    simp [ha, hl] at h
    subst h
    rw [eval_list] at hx
    split at hx
    · next v hv =>
      split at hx
      · next xs' hxs =>
        cases hx
        obtain ⟨v', k, hv', ht⟩ := hasTyE_sound hO hGT n hag (.inl fun _ _ _ => trivial) S F Γ a vs ha ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self hV
          (hB a (.head _)) hF hS
        have h1 := eval_up hO (le_max_left m k) hv
        rw [eval_up hO (le_max_right m k) hv'] at h1
        cases h1
        exact .cons ht (hasTyEs_sound hO hGT n hag hV hF hS
          (fun b hb => hB b (.tail _ hb)) hl hxs)
      · cases hx
      · cases hx
    · cases hx
    · cases hx

/-- `TotV` of a function value of a type of functions for the semantics, in a program of total
functions. -/
theorem totV_of_has_type (hSo : O.Sound) (hTW : O.TypingWF P) (hft : TotalFns P) {Ts : List Ty} {U : Ty}
    {v : Value} (h : O.has_type P (.Env [] []) v (.FunctionType Ts U) = true) : TotV O P Ts v := by
  intro ys _ hy
  obtain ⟨ps, body, cenv, rfl, -, -, hfr, -⟩ := (Inox.Lowered.has_type_fn hSo hTW.toAnswered).mp h
  obtain ⟨n, r, hr⟩ := terminates_apply hSo hTW.toAnswered hft hfr hy
  exact ⟨r, n, hr⟩

/-- The value of the body of a lambda, where its closure has a value at arguments. -/
theorem apply_lambda {tys : List TypeBinding} {vs : List Binding} {ps : List Param} {b : Expr} {m : Int}
    {xs : List Value} {v : Value}
    (h : apply O P true m (.ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))) xs = .Ok v) :
    ∃ bs k, bind_all (param_ids ps) xs = .Ok bs ∧
      eval O P true k (.Env tys (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs)))) b =
        .Ok v := by
  simp only [apply, capture] at h
  split at h
  · cases h
  split at h
  · next bs hbs => exact ⟨bs, _, hbs, h⟩
  all_goals cases h

/-- The function value of an expression of `totS` has a value at every argument of the types. -/
theorem totS_sound (hO : EvalOk O P) (hSo : O.Sound) (hTW : O.TypingWF P) (hft : TotalFns P)
    [EvalAdmits (.none O) P] [CollsOk (.none O) O P]
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {Ts : List Ty}
    (hTs : ∀ T ∈ Ts, erase T = T) :
    ∀ (n : Nat) {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (S : List (Id × Ty)) (F : Known) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding),
      totS (pFs P) (pCs P) (pSs P) GT n σ S F Γ e Ts = true → CtxVA (.none O) P Γ vs →
      CtxBound Γ vs e → KnownV (.none O) O P tys F vs → TysV O P S vs →
      ∀ {m : Int} {v : Value}, eval O P true m (.Env tys vs) e = .Ok v → TotV O P Ts v
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [totS] at h
  | n + 1, σ, tys, hag, S, F, Γ, e, vs, h, hV, hB, hF, hS, m, v, hev => by
    have hP : O.Sound ∧ O.TypingWF P ∧ TotalFns P := ⟨hSo, hTW, hft⟩
    -- the arguments of a call, of the types that the semantics gives them
    have args : ∀ {es : List Expr} {As : List Ty} {k : Int} {xs : List Value},
        (∀ a ∈ es, CtxBound Γ vs a) → tcL (pCs P) (pSs P) GT σ Γ es = some As →
        eval_list O P true k (.Env tys vs) es = .Ok xs → TCVLA (.none O) P As xs ∧
          ∀ Bs, es.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = some Bs →
            List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) xs Bs :=
      fun {es As k xs} hb hAs hxs => ⟨by
        rw [← tcL_erased' hAs]
        exact tcv_list hAs (fun a ha T hT v hv => tcva_eval_sub hO.rest hO.call k hGT hT
          ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self hV (hb a ha) hag v hv) hxs, fun Bs hBs => hasTyEs_sound hO hGT n hag hV hF hS hb hBs hxs⟩
    unfold totS at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · -- the semantics gives it a type of functions
      split at h
      · next Us U hT =>
        obtain rfl := ebeqs_sound h
        obtain ⟨w, k, hw, ht⟩ := hasTyE_sound hO hGT n hag (.inl fun _ _ _ => trivial) S F Γ e vs hT ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self hV hB hF hS
        have h1 := eval_up hO (le_max_left m k) hev
        rw [eval_up hO (le_max_right m k) hw] at h1
        cases h1
        exact totV_of_has_type hSo hTW hft ht
      · cases h
    split at h
    · next ps b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, h⟩ := h
      rw [eval] at hev
      cases hev
      intro ys hyt hyh
      obtain ⟨cs, hcs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hyt))
      obtain ⟨a, ⟨k, hk⟩, -⟩ := valuedS_sound (A := .none O) hO hGT n hag (.inl fun _ _ _ => trivial) _ _ _ b
        (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) h ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self
        (ctxV_bind (ctxV_trim hV _) (by rwa [erase_all_id hTs]) hcs)
        (CtxBound.bind hl hcs fun x h1 h2 => hB.trim x (by simp [occurs_free, h1, h2]))
        (knownV_keep hF fun x hx => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
          rw [Inox.Bridge.lookup_bind_not _ hcs fun hm => by
            simp [Inox.Canon.mem_id_iff.mpr hm] at hx]
          exact Inox.Canon.lookup_sort_trim hx.1 vs)
        (tysV_under hS hP (fun x hx => Inox.Canon.lookup_sort_trim hx vs) hcs fun Bs hBs => by
          cases hBs; exact (Inox.Lowered.have_types_iff hSo hTW.toAnswered).mp hyh)
      refine ⟨a, max k 0 + 1, ?_⟩
      have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
      simp only [apply, capture, hn, hcs, ↓reduceDIte, add_sub_cancel_right]
      exact eval_up hO (le_max_left _ _) hk
    · next y w b =>
      split at h
      rotate_left
      · cases h
      next T hT =>
      rw [eval] at hev
      split at hev
      rotate_left
      · cases hev
      · cases hev
      next u hu =>
      have hBv : CtxBound Γ vs w := fun x hx => hB x (by simp [occurs_free, hx])
      have hwc := tcva_eval_sub hO.rest hO.call m hGT hT ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial))
        rooted_self hV hBv hag u hu
      have hb1 : bind_all [y] [u] = .Ok [.Binding y u] := by simp [bind_all]
      refine totS_sound hO hSo hTW hft hGT hTs n hag _ _ _ b (.Binding y u :: vs) h
        (ctxV_cons hV y hwc)
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T u)
        (knownV_keep hF fun x hx => by
          have hxy : x ≠ y := by simpa using hx
          simp [lookup_var, hxy]) ?_ hev
      have h0 : TysV O P (S.filter (·.1 != y)) (.Binding y u :: vs) :=
        tysV_filter (q := fun x => x != y) hS fun x hx => by
          have hxy : x ≠ y := by simpa using hx
          simp [lookup_var, hxy]
      split
      · next U hU =>
        obtain ⟨u', k, hu', ht⟩ := hasTyE_sound hO hGT n hag (.inl fun _ _ _ => trivial) S F Γ w vs hU ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self hV hBv hF hS
        have h1 := eval_up hO (le_max_left m k) hu
        rw [eval_up hO (le_max_right m k) hu'] at h1
        cases h1
        refine ⟨fun _ => hP, fun x X hx => ?_⟩
        by_cases hxy : x = y
        · subst hxy
          simp only [List.singleton_append, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
          subst hx
          exact ⟨u, by simp [lookup_var], ht⟩
        · have hb : (x == y) = false := by simpa using hxy
          rw [List.singleton_append, List.lookup_cons, hb] at hx
          exact h0.2 x X hx
      · exact h0
    · next _ t f =>
      rw [Bool.and_eq_true] at h
      rw [eval] at hev
      split at hev
      · next d hd =>
        split at hev
        · next ht =>
          subst ht
          exact totS_sound hO hSo hTW hft hGT hTs n hag S _ Γ t vs h.1 hV
            (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF (of_eval_bool hd)) hS hev
        · next ht =>
          rw [Bool.not_eq_true] at ht
          subst ht
          exact totS_sound hO hSo hTW hft hGT hTs n hag S _ Γ f vs h.2 hV
            (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF (of_eval_bool hd)) hS hev
      · cases hev
      · cases hev
    · next ps b es =>
      split at h
      rotate_left
      · cases h
      next As hAs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, h⟩ := h
      rw [eval] at hev
      rw [eval] at hev
      simp only at hev
      split at hev
      rotate_left
      · cases hev
      · cases hev
      next xs hxs =>
      obtain ⟨hx, hxt⟩ := args (fun a ha x hx => hB x (by
        simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hAs hxs
      obtain ⟨bs, k, hbs, hk⟩ := apply_lambda hev
      have hB' : CtxBound Γ vs (.Lambda ps b) := fun x hx => hB x (by
        rw [occurs_free, hx, Bool.true_or])
      exact totS_sound hO hSo hTW hft hGT hTs n hag _ _ _ b _ h
        (ctxV_bind (ctxV_trim hV _) (by rw [tcL_erased' hAs]; exact hx) hbs)
        (CtxBound.bind hl hbs fun x h1 h2 => hB'.trim x (by simp [occurs_free, h1, h2]))
        (knownV_keep hF fun x hx => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
          rw [Inox.Bridge.lookup_bind_not _ hbs fun hm => by
            simp [Inox.Canon.mem_id_iff.mpr hm] at hx]
          exact Inox.Canon.lookup_sort_trim hx.1 vs)
        (tysV_under hS hP (fun x hx => Inox.Canon.lookup_sort_trim hx vs) hbs hxt) hk
    · next f tps es =>
      split at h
      rotate_left
      · cases h
      next As hAs =>
      split at h
      rotate_left
      · cases h
      next g tparams ids ptys res b hg =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, h⟩ := h
      rw [eval] at hev
      split at hev
      rotate_left
      · cases hev
      · cases hev
      next xs hxs =>
      obtain ⟨hx, hxt⟩ := args (fun a ha x hx => hB x (by
        simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hAs hxs
      obtain ⟨bs, k, hbs, hk⟩ : ∃ bs k, bind_all ids xs = .Ok bs ∧
          eval O P true k (.Env (bind_types tparams tps tys) bs) b = .Ok v := by
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pFs] at hg
        simp only [call, hg, env_types] at hev
        split at hev
        · cases hev
        split at hev
        · next bs hbs => exact ⟨bs, _, hbs, hev⟩
        all_goals cases hev
      have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
      refine totS_sound hO hSo hTW hft hGT hTs n (tyAgree_bind hag tparams tps) _ _ _ b bs h ?_ ?_
        knownV_nil ?_ hk
      · have := ctxV_bind (A := .none O) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := As)
          (by rw [tcL_erased' hAs]; exact hx) hbs
        rwa [List.append_nil, hap] at this
      · have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by
          simp [ibVarTy, lookup_var]
        rwa [List.append_nil, hap] at this
      · have := tysV_under (l := .Lambda [] b) (tysV_nil (O := O) (P := P) (vs := [])) hP (vs' := [])
          (fun _ _ => rfl) hbs hxt
        rwa [hap] at this
    · cases h

end Inox.Joined
