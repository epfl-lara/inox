/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SideTyping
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
# Function values that have values at their arguments

`Defd O P T v` says of a function value `v` of the type `T` that it has a value at all arguments of the types of its
parameters, where the function values among these do so too, and that these values are such again. It holds whether functions are
total or not. `defdE` finds expressions whose values are so: lambdas with bodies of `valuedIn`, and what calls, applications and
conditionals give of these (`defdE_sound`). `valuedIn` then knows that an application of such a value has a value
(`defdRich_ok`), as in `f(x => x + n)` where `f` applies its parameter.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

mutual
/-- The value `v` of the type `T` is first-order, or a function value that has values of `Defd` at arguments of `Defd`. -/
def Defd (O : Oracle) (P : Program) : Ty → Value → Prop
  | .FunctionType Ts U, v => ∀ xs, DefdL O P Ts xs → ∃ r, Has O P v xs r ∧ Defd O P U r
  | T, _ => FoTy P T

/-- The values `xs` are of the types `Ts`, and of `Defd`. -/
def DefdL (O : Oracle) (P : Program) : List Ty → List Value → Prop
  | [], xs => xs = []
  | T :: Ts, xs => ∃ x ys, xs = x :: ys ∧ (TCV O P T x ∧ Defd O P T x) ∧ DefdL O P Ts ys
end

/-- The values of the variables of the types `Γ` are of `Defd`. -/
def DefdEnv (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T w, ibVarTy Γ x = some T → lookup_var vs x = .Ok w → Defd O P (erase T) w

/-- The value of the expression `e`, if it has one, is of `Defd`, where those of the variables are: it is first-order,
a variable, a lambda whose body has such a value, or an application or a call, whose arguments are of this form, or an expression
that gives one of these. -/
def defdE (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) : Nat → List (Id × Ty) → Expr → Bool
  | 0, _, _ => false
  | n + 1, Γ, e =>
    let ty := tcE cs ss GT [] Γ
    (ty e).any (foTy ss (foSorts cs ss)) || match e with
    | .Variable _ => true
    | .Let y a b => match ty a with
      | some T => defdE W fs cs ss GT n Γ a && defdE W fs cs ss GT n ((y, T) :: Γ) b
      | none => false
    | .IfExpr _ a b => match ty e, ty a, ty b with
      | some U, some T, some T' => ebeq T U && ebeq T' U && defdE W fs cs ss GT n Γ a && defdE W fs cs ss GT n Γ b
      | _, _, _ => false
    | .Application f es => match ty f, tcL cs ss GT [] Γ es with
      | some (.FunctionType Ts _), some As =>
        ebeqs As Ts && defdE W fs cs ss GT n Γ f && es.all (defdE W fs cs ss GT n Γ)
      | _, _ => false
    | .FunctionInvocation f [] es => match lookup_fun fs f, findK GT (.DefinedFun f) [], tcL cs ss GT [] Γ es, ty e with
      | .Ok (.FunDef _ [] xs _ _ b), some (Ts, _), some As, some U =>
        ebeqs As (erase_all Ts) && (tcE cs ss GT [] (xs.zip Ts) b).any (ebeq · U) && es.all (defdE W fs cs ss GT n Γ) &&
          defdE W fs cs ss GT n (xs.zip Ts) b
      | _, _, _, _ => false
    | .Lambda ps b => match ty e with
      | some (.FunctionType Ts U) =>
        let Γ' := (param_ids ps).zip Ts ++ Γ
        (param_ids ps).length == Ts.length && (tcE cs ss GT [] Γ' b).any (ebeq · U) && lamsPure cs ss GT [] Γ' b &&
          valuedIn W fs cs ss GT ⟨fun σ Γ e => σ.isEmpty && defdE W fs cs ss GT n Γ e, fun _ _ => false, fun _ _ _ _ => false⟩
            200 true [] {} Γ' b &&
          defdE W fs cs ss GT n Γ' b
      | _ => false
    | _ => false

/-- The expressions of `defdE` within `n`, where no type parameters are bound. -/
def defdRich (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (n : Nat) : RichOn :=
  ⟨fun σ Γ e => σ.isEmpty && defdE W fs cs ss GT n Γ e, fun _ _ => false, fun _ _ _ _ => false⟩

section
variable {O : Oracle} {P : Program}

/-- The value is of the type `T` and of `Defd`. -/
def DefdV (O : Oracle) (P : Program) (T : Ty) (v : Value) : Prop := TCV O P T v ∧ Defd O P T v

theorem defdL_iff : ∀ {Ts : List Ty} {xs : List Value}, DefdL O P Ts xs ↔ List.Forall₂ (DefdV O P) Ts xs
  | [], xs => by simp only [DefdL]; exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | T :: Ts, xs => by
    simp only [DefdL]
    constructor
    · rintro ⟨x, ys, rfl, h, hs⟩; exact .cons h (defdL_iff.1 hs)
    · intro h; cases h with | cons h hs => exact ⟨_, _, rfl, h, defdL_iff.2 hs⟩

theorem defdL_tcvl : ∀ {Ts : List Ty} {xs : List Value}, List.Forall₂ (DefdV O P) Ts xs → TCVL O P Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.1 (defdL_tcvl hs)

/-- Functions without function-valued parameters have values whatever is asked of function values. -/
theorem callsV_noArrow {R R' : Ty → Value → Prop} {W : List (Callee × List Ty × List Ty)} (h : CallsV O P R W) :
    CallsV O P R' (W.filter fun q => !q.2.2.any arrowTy) := fun q hq xs hx _ => by
  obtain ⟨hq, ha⟩ := List.mem_filter.mp hq
  exact h q hq xs hx (arrowArgs_none hx (by simpa using ha))

theorem defd_of_fo {T : Ty} (h : FoTy P T) (v : Value) : Defd O P T v := by
  cases T <;> first | (simp only [Defd]; exact h) | simp [FoTy, foTy] at h

theorem defdEnv_cons {Γ : List (Id × Ty)} {vs : List Binding} (h : DefdEnv O P Γ vs) (y : Id) {T : Ty}
    {a : Value} (ha : Defd O P (erase T) a) : DefdEnv O P ((y, T) :: Γ) (.Binding y a :: vs) := by
  intro x U w hx hw
  by_cases hxy : x = y
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hx
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hw
    subst hx hw; exact ha
  · simp only [ibVarTy, hxy, ite_false] at hx
    simp only [lookup_var, hxy, dite_false] at hw
    exact h x U w hx hw

theorem defdEnv_bind {Γ : List (Id × Ty)} {vs : List Binding} (h : DefdEnv O P Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding},
      List.Forall₂ (DefdV O P) (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      DefdEnv O P (ids.zip Ts ++ Γ) (append_env bs vs)
  | [], Ts, xs, bs, hx, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, [], xs, bs, hx, hb => by cases hx; simp [bind_all] at hb
  | y :: ids, T :: Ts, xs, bs, hx, hb => by
    rw [erase_all_cons] at hx
    cases hx with
    | cons ha hx =>
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' =>
        cases hb
        simpa [append_env] using defdEnv_cons (defdEnv_bind h hx hb') y ha.2
      all_goals cases hb

theorem defdEnv_nil : DefdEnv O P [] [] := fun _ _ _ h => by simp [ibVarTy] at h

/-- Variables of first-order types have values of `Defd`. -/
theorem defdEnv_fo {Γ : List (Id × Ty)} {vs : List Binding} (h : (Γ.all fun p => foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase p.2)) = true) :
    DefdEnv O P Γ vs := fun _ _ w hx _ =>
  defd_of_fo (List.all_eq_true.mp h _ (mem_of_ibVarTy hx)) w

variable [KeepsAdmitted O P] (hO : O.Sound) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
  {W : List (Callee × List Ty × List Ty)} (hW : CallsV O P (DefdV O P) W)
include hO hGT

/-- What `valuedIn` needs of `defdRich`, where `defdE` is right. -/
theorem defdRich_of {n : Nat}
    (ih : ∀ (Γ0 : List (Id × Ty)) (vs0 : List Binding) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) (vs : List Binding) (m : Int) (v : Value),
      defdE W (pFs P) (pCs P) (pSs P) GT n Γ e = true → tcE (pCs P) (pSs P) GT [] Γ e = some T →
      LamsAt (.admitted O P) P GT [] Γ0 [] vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxV O P Γ vs → CtxBound Γ vs e →
      DefdEnv O P Γ vs → eval O P true m (.Env [] vs) e = .Ok v → Defd O P T v) :
    Rich O P GT (defdRich W (pFs P) (pCs P) (pSs P) GT n) (DefdV O P) (DefdEnv O P) False where
  fo _ v h1 _ h2 := ⟨h2, defd_of_fo h1 v⟩
  nil := defdEnv_nil
  bind _ _ _ _ _ _ hE hx hb := defdEnv_bind hE hx hb
  trim _ _ _ hE := fun x T w hx hw => hE x T w hx (lookup_trim_ok hw).2
  eval σ Γ e T tys vs m v Γ0 vs0 hA hT hL hRt _ hag htys hV' hB hE hv := by
    obtain rfl := htys.resolve_left id
    simp only [defdRich, Bool.and_eq_true, List.isEmpty_iff] at hA
    obtain ⟨rfl, hA⟩ := hA
    have := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hT hL hRt hV' hB hag v hv
    rw [tcE_erased' hT] at this
    exact ⟨this, ih Γ0 vs0 Γ e T vs m v hA hT hL hRt hV' hB hE hv⟩
  app Ts U w xs hw hx := by
    have h := hw.2
    simp only [Defd] at h
    obtain ⟨r, hr, -⟩ := h xs (defdL_iff.2 hx)
    exact ⟨r, hr⟩
  interp _ _ _ h := by simp [defdRich] at h
  call _ _ _ _ _ _ h := by simp [defdRich] at h

omit [KeepsAdmitted O P] hO hGT in
/-- The values of the expressions `es` are of `Rv`, where those of the expressions of `A` are. -/
theorem defdL_at {A : Expr → Bool} {Rv : Ty → Value → Prop} {Γ : List (Id × Ty)} {env : Env} {m : Int} :
    ∀ {es : List Expr} {Ts : List Ty} {xs : List Value},
      (∀ e ∈ es, ∀ T v, A e = true → tcE (pCs P) (pSs P) GT [] Γ e = some T → eval O P true m env e = .Ok v → Rv T v) →
      es.all A = true → tcL (pCs P) (pSs P) GT [] Γ es = some Ts →
      eval_list O P true m env es = .Ok xs → List.Forall₂ Rv Ts xs
  | [], Ts, xs, _, _, ht, h => by
    rw [tcL] at ht; cases ht
    rw [eval_list] at h; cases h; exact .nil
  | e :: es, Ts, xs, hA, ha, ht, h => by
    rw [tcL] at ht
    split at ht
    · next T Ts' h1 h2 =>
      cases ht
      obtain ⟨x, xs, hx, hxs, rfl⟩ := evals_cons.1 h
      rw [List.all_cons, Bool.and_eq_true] at ha
      exact .cons (hA e (.head _) T x ha.1 h1 hx) (defdL_at (fun a h => hA a (.tail _ h)) ha.2 h2 hxs)
    · cases ht

omit [KeepsAdmitted O P] hGT in
/-- An application has one value. -/
theorem has_unique {f : Value} {xs : List Value} {m : Int} {a r : Value} (h : apply O P true m f xs = .Ok a)
    (hr : Has O P f xs r) : r = a := by
  obtain ⟨k, hk⟩ := hr
  have h1 := ((evalOk_of_sound (P := P) hO).apply (le_max_left m k) f xs).ok h
  have h2 := ((evalOk_of_sound (P := P) hO).apply (le_max_right m k) f xs).ok hk
  exact Result.Ok.inj (h2.symm.trans h1)

include hW in
/-- **The values of the expressions of `defdE` are of `Defd`.** -/
theorem defdE_sound : ∀ (n : Nat) (Γ0 : List (Id × Ty)) (vs0 : List Binding) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) (vs : List Binding) (m : Int) (v : Value),
      defdE W (pFs P) (pCs P) (pSs P) GT n Γ e = true → tcE (pCs P) (pSs P) GT [] Γ e = some T →
      LamsAt (.admitted O P) P GT [] Γ0 [] vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxV O P Γ vs → CtxBound Γ vs e →
      DefdEnv O P Γ vs → eval O P true m (.Env [] vs) e = .Ok v → Defd O P T v
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => by simp [defdE] at h
  | n + 1, Γ0, vs0, Γ, e, T, vs, m, v, h, hT, hL, hRt, hΓ, hB, hE, hv => by
    have ih := defdE_sound n
    have args : ∀ {es : List Expr} {As : List Ty} {xs : List Value}, (∀ a ∈ es, a ∈ valKids e) →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        es.all (defdE W (pFs P) (pCs P) (pSs P) GT n Γ) = true → tcL (pCs P) (pSs P) GT [] Γ es = some As →
        eval_list O P true m (.Env [] vs) es = .Ok xs → List.Forall₂ (DefdV O P) As xs := fun hk hx ha hAs hxs =>
      defdL_at (fun a ha T v h1 hT hv =>
        have hLa := hL.kid (hk a ha)
        have hBa : CtxBound Γ vs a := fun x hf => hB x (hx x (occurs_free_exprs_of_mem hf ha))
        ⟨by
          have := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hT hLa hRt hΓ hBa tyAgree_nil _ hv
          rwa [tcE_erased' hT] at this, ih Γ0 vs0 Γ a T vs m v h1 hT hLa hRt hΓ hBa hE hv⟩) ha hAs hxs
    unfold defdE at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hT] at h
      exact defd_of_fo h v
    split at h
    · next x =>
      simp only [tcE, Option.map_eq_some_iff] at hT
      obtain ⟨U, hU, rfl⟩ := hT
      rw [eval] at hv
      exact hE x U v hU hv
    · next y a b =>
      split at h
      swap
      · cases h
      next U hU =>
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      simp only [tcE, hU] at hT
      rw [eval] at hv
      split at hv
      · next w hw =>
        have hBa : CtxBound Γ vs a := fun x hx => hB x (by simp [occurs_free, hx])
        have hwt := tcva_eval_sub hO.toSoundRest (evalOk_of_sound hO).call m hGT hU hL.letA hRt hΓ hBa tyAgree_nil w hw
        refine ih Γ0 vs0 _ b T _ m v h2 hT (hL.letV hU) (hRt.cons y U w) (ctxV_cons hΓ y hwt)
          (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) U w) (defdEnv_cons hE y ?_) hv
        rw [tcE_erased' hU]
        exact ih Γ0 vs0 Γ a U vs m w h1 hU hL.letA hRt hΓ hBa hE hw
      all_goals cases hv
    · next c a b =>
      split at h
      swap
      · cases h
      next U T1 T2 hU h1 h2 =>
      cases hU.symm.trans hT
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨he1, he2⟩, ha⟩, hb⟩ := h
      obtain rfl := ebeq_sound he1
      obtain rfl := ebeq_sound he2
      rw [eval] at hv
      split at hv
      · split at hv
        · exact ih Γ0 vs0 Γ a _ vs m v ha h1 (hL.kid (by simp [valKids])) hRt hΓ
            (fun x hx => hB x (by simp [occurs_free, hx])) hE hv
        · exact ih Γ0 vs0 Γ b _ vs m v hb h2 (hL.kid (by simp [valKids])) hRt hΓ
            (fun x hx => hB x (by simp [occurs_free, hx])) hE hv
      all_goals cases hv
    · next f es =>
      split at h
      swap
      · cases h
      next Ts U As hf hAs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hA, hf'⟩, hes⟩ := h
      obtain rfl := ebeqs_sound hA
      obtain rfl : U = T := by
        simp only [tcE, hf, hAs] at hT
        split at hT
        · cases hT; rfl
        · cases hT
      rw [eval] at hv
      split at hv
      · next w hw =>
        split at hv
        · next xs hxs =>
          have hw := ih Γ0 vs0 Γ f _ vs m w hf' hf (hL.kid (by simp [valKids])) hRt hΓ
            (fun x hx => hB x (by simp [occurs_free, hx])) hE hw
          simp only [Defd] at hw
          obtain ⟨r, hr, hd⟩ := hw xs (defdL_iff.2 (args (fun a ha => by simp [valKids, ha])
            (fun x hx => by simp [occurs_free, hx]) hes hAs hxs))
          exact has_unique hO hv hr ▸ hd
        all_goals cases hv
      all_goals cases hv
    · next f es =>
      split at h
      swap
      · cases h
      next nm xs pts res b Ts R0 As U hg hfi hAs hU =>
      cases hU.symm.trans hT
      simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨⟨hA, U, hb, hU'⟩, hes⟩, hd⟩ := h
      obtain rfl := ebeq_sound hU'
      have hA := ebeqs_sound hA
      rw [eval] at hv
      split at hv
      · next ys hys =>
        have hys := args (fun a ha => by simp [valKids, ha]) (fun x hx => by simp [occurs_free, hx]) hes hAs hys
        obtain ⟨-, hLb⟩ := lamsOk_call (A := .admitted O P) hGT hfi (by rw [show progFuns P = pFs P by cases P; rfl]; exact hg)
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pFs] at hg
        rw [call] at hv
        split at hv
        · cases hv
        simp only [hg, bind_types] at hv
        split at hv
        · next bs hbs =>
          have hyt : TCVL O (.Program fs cs ss is eqs ft) (erase_all Ts) ys := hA ▸ defdL_tcvl hys
          have hl : xs.length = Ts.length := by
            rw [← erase_all_len Ts, tcvl_length hyt]; exact (bind_all_length hbs).symm
          have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
          refine ih [] bs (xs.zip Ts) b _ bs _ v hd hb (hLb.root (.inr tysOk_nil)) rooted_self ?_ ?_ ?_ hv
          · have := ctxV_bind (A := .admitted O (.Program fs cs ss is eqs ft)) (P := .Program fs cs ss is eqs ft) (ctxV_nil (vs := [])) (ids := xs) (Ts := Ts) hyt hbs
            rwa [List.append_nil, hap] at this
          · have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by simp [ibVarTy, lookup_var]
            rwa [List.append_nil, hap] at this
          · have := defdEnv_bind defdEnv_nil (Ts := Ts) (hA ▸ hys) hbs
            rwa [List.append_nil, hap] at this
        all_goals cases hv
      all_goals cases hv
    · next ps b =>
      split at h
      swap
      · cases h
      next Ts U hU =>
      cases hU.symm.trans hT
      simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hl, U, hb, hU'⟩, hp⟩, hk⟩, hd⟩ := h
      obtain rfl := ebeq_sound hU'
      have hTs : erase_all Ts = Ts := by
        have := tcE_erased' hT
        simp only [erase, Ty.FunctionType.injEq] at this
        exact this.1
      rw [eval] at hv
      cases hv
      simp only [capture, Defd]
      intro xs hxs
      have hxs := defdL_iff.1 hxs
      have hxt := defdL_tcvl hxs
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hxt))
      have hV' := ctxV_bind (ctxV_trim hΓ (.Lambda ps b)) (by rw [hTs]; exact hxt) hbs
      have hB' : CtxBound ((param_ids ps).zip Ts ++ Γ) (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) b :=
        CtxBound.bind hl hbs fun x h1 h2 => hB.trim x (by simp [occurs_free, h1, h2])
      have hE' : DefdEnv O P ((param_ids ps).zip Ts ++ Γ) (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) :=
        defdEnv_bind (fun x T w hx hw => hE x T w hx (lookup_trim_ok hw).2) (by rw [hTs]; exact hxs) hbs
      have hL' := (KeepsAdmitted.lamsOk_sub (O := O) hO hGT hp).root (Γ0 := [])
        (vs0 := append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) (.inr tysOk_nil)
      obtain ⟨r, ⟨k, hr⟩, -⟩ := valuedIn_sound (evalOk_of_sound hO) hW hGT (defdRich_of hO hGT ih) 200 true ⟨.inr rfl, fun _ => rfl⟩
        tyAgree_nil {} _ b _ hk hL' rooted_self hV' hB' knownV_nil fun _ => hE'
      refine ⟨r, ⟨max k 0 + 1, ?_⟩, ih _ _ _ b _ _ k r hd hb hL' rooted_self hV' hB' hE' hr⟩
      have h1 : ¬ max k 0 + 1 ≤ 0 := by omega
      rw [apply]
      simp only [h1, dite_false, hbs, Int.add_sub_cancel]
      simpa using eval_up (evalOk_of_sound hO) (le_max_left k 0) hr
    · cases h

include hW in
/-- **What `valuedIn` needs of the expressions of `defdE`.** -/
theorem defdRich_ok (n : Nat) :
    Rich O P GT (defdRich W (pFs P) (pCs P) (pSs P) GT n) (DefdV O P) (DefdEnv O P) False :=
  defdRich_of hO hGT (defdE_sound hO hGT hW n)

end

end Inox.Joined
