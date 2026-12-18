/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehOps
import Inox.Joined.EvalBnd
import Inox.MonoAll

/-!
# Evaluation keeps Howe's closure

Environments related by Howe's closure give eventually related results (`hv_eval`), by induction
on the fuel and then on the expression, through the chains of `bnd` of `EvalBnd`. Applying a
closure built alike runs its body in related environments, one unit of fuel lower; a bisimilarity
step after it is absorbed by `hv_bisim`, with the fuel that the bisimilar closure needs, which
monotonicity of the fuel (`apply_mono_all`) makes eventual.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

variable {O : Oracle} {P : Program}

/-! ## Environments -/

theorem he_lookup (x : Id) : ∀ {vs ws : List Binding}, HE O P vs ws →
    RR (HV O P) (lookup_var vs x) (lookup_var ws x)
  | [], [], .nil => by simp [lookup_var, RR]
  | .Binding y _ :: _, .Binding _ _ :: _, .cons h t => by
    simp only [lookup_var]
    by_cases hxy : x = y
    · simp only [hxy, dite_true]; exact h
    · simp only [hxy, dite_false]; exact he_lookup x t

theorem he_trim (e : Expr) : ∀ {vs ws : List Binding} (seen : List Id), HE O P vs ws →
    HE O P (trim_vars e seen vs) (trim_vars e seen ws)
  | [], [], _, .nil => by simp only [trim_vars]; exact .nil
  | .Binding y _ :: _, .Binding _ _ :: _, seen, .cons h t => by
    simp only [trim_vars]
    split
    · exact .cons h (he_trim e _ t)
    · exact he_trim e _ t

theorem he_insert {x : Id} {a b : Value} (hab : HV O P a b) : ∀ {vs ws : List Binding},
    HE O P vs ws → HE O P (insert_binding (.Binding x a) vs) (insert_binding (.Binding x b) ws)
  | [], [], .nil => by simp only [insert_binding]; exact .cons hab .nil
  | .Binding y _ :: _, .Binding _ _ :: _, .cons h t => by
    simp only [insert_binding]
    split
    · exact .cons hab (.cons h t)
    · exact .cons h (he_insert hab t)

theorem he_sort : ∀ {vs ws : List Binding}, HE O P vs ws →
    HE O P (sort_bindings vs) (sort_bindings ws)
  | [], [], .nil => by simp only [sort_bindings]; exact .nil
  | .Binding _ _ :: _, .Binding _ _ :: _, .cons h t => by
    simp only [sort_bindings]; exact he_insert h (he_sort t)

theorem he_capture (e : Expr) {tys : List TypeBinding} {vs ws : List Binding}
    (h : HE O P vs ws) : ∃ vs' ws', capture (.Env tys vs) e = .Env tys vs' ∧
      capture (.Env tys ws) e = .Env tys ws' ∧ HE O P vs' ws' :=
  ⟨_, _, rfl, rfl, he_sort (he_trim e [] h)⟩

theorem he_append : ∀ {bs cs vs ws : List Binding}, HE O P bs cs → HE O P vs ws →
    HE O P (append_env bs vs) (append_env cs ws)
  | [], [], _, _, .nil, h => by simp only [append_env]; exact h
  | _ :: _, _ :: _, _, _, .cons hb t, h => by simp only [append_env]; exact .cons hb (he_append t h)

theorem he_bind_all : ∀ (ids : List Id) {xs ys : List Value}, HL O P xs ys →
    RR (HE O P) (bind_all ids xs) (bind_all ids ys)
  | [], [], [], .nil => by simp [bind_all, RR]; exact .nil
  | [], _ :: _, _ :: _, .cons _ _ => by simp [bind_all, RR]
  | _ :: _, [], [], .nil => by simp [bind_all, RR]
  | x :: ids, _ :: _, _ :: _, .cons h t => by
    simp only [bind_all]
    have := he_bind_all ids t
    revert this
    cases bind_all ids _ <;> cases bind_all ids _ <;> simp [RR] <;> exact fun hb => .cons h hb

theorem hl_nth : ∀ (i : Int) {xs ys : List Value}, HL O P xs ys → RR (HV O P) (nth xs i) (nth ys i)
  | _, [], [], .nil => by simp [nth, RR]
  | i, _ :: _, _ :: _, .cons h t => by
    simp only [nth]
    by_cases hi : i = 1
    · simp only [hi, dite_true]; exact h
    · simp only [hi, dite_false]; exact hl_nth _ t

theorem hl_select (sel : Id) : ∀ (fs : List Param) {xs ys : List Value}, HL O P xs ys →
    RR (HV O P) (select_field fs xs sel) (select_field fs ys sel)
  | [], _, _, _ => by simp [select_field, RR]
  | .Param _ _ :: _, [], [], .nil => by simp [select_field, RR]
  | .Param f _ :: fs, _ :: _, _ :: _, .cons h t => by
    simp only [select_field]
    by_cases hf : f = sel
    · simp only [hf, dite_true]; exact h
    · simp only [hf, dite_false]; exact hl_select sel fs t

/-! ## Applications and calls -/

/-- Evaluation keeps Howe's closure at the fuel `n`, in every pair of related environments. -/
def HvEval (O : Oracle) (P : Program) (gd : Bool) (n : Int) : Prop :=
  ∀ tys vs ws e, HE O P vs ws →
    ER2 (HV O P) (eval O P gd n (.Env tys vs) e) (fun m => eval O P gd m (.Env tys ws) e)

theorem er2_shift {α β : Type} {R : α → β → Prop} {r : Result α} {G : Int → Result β}
    (h : ER2 R r G) : ER2 R r (fun m => G (m - 1)) := by
  intro hne
  obtain ⟨N, r', hr, hG⟩ := h hne
  exact ⟨N + 1, r', hr, fun m hm => hG _ (by omega)⟩

/-- A run that eventually ends in a related result is matched by a bisimilar closure. -/
theorem er2_bisim {gd : Bool} (hO : O.Sound) {r : Result Value} {u g : Value} {ys : List Value}
    (h : ER2 (HV O P) r (fun m => apply O P gd m u ys))
    (hcu : ∃ ps b env, u = .ClosureV ps b env) (hcg : ∃ ps b env, g = .ClosureV ps b env)
    (hb : Bisim O P u g) : ER2 (HV O P) r (fun m => apply O P gd m g ys) := by
  intro hne
  obtain ⟨N, r', hr, hG⟩ := h hne
  have hs := bisim_step hb
  obtain ⟨ps, b, env, rfl⟩ := hcu
  obtain ⟨ps', b', env', rfl⟩ := hcg
  simp only [BStep] at hs
  obtain ⟨h1, -, h3⟩ := hs gd ys
  cases r with
  | OutOfFuel => exact absurd rfl hne
  | Stuck =>
    cases r' <;> simp only [RR] at hr
    obtain ⟨m', hm'⟩ := h3.1 ⟨N, hG N (Int.le_refl _)⟩
    exact ⟨m', .Stuck, trivial, fun m hm =>
      Inox.Bridge.Le.stuck (Inox.Bridge.apply_mono_all hO hm _ _) hm'⟩
  | Ok a =>
    cases r' <;> simp only [RR] at hr
    rename_i c
    obtain ⟨m', c', hm', hcc⟩ := h1 N c (hG N (Int.le_refl _))
    exact ⟨m', .Ok c', hv_bisim hr hcc, fun m hm =>
      Inox.Bridge.Le.ok (Inox.Bridge.apply_mono_all hO hm _ _) hm'⟩

/-- Applying related values to related arguments, given that evaluation one unit of fuel lower
keeps Howe's closure. -/
theorem hv_apply {gd : Bool} (hO : O.Sound) {n : Int} (hpred : 0 < n → HvEval O P gd (n - 1)) {f g : Value}
    {xs ys : List Value} (hf : HV O P f g) (hl : HL O P xs ys) :
    ER2 (HV O P) (apply O P gd n f xs) (fun m => apply O P gd m g ys) := by
  cases f with
  | ClosureV ps b env =>
    cases env with
    | Env tys vs =>
      obtain ⟨ws, hvw, hb, hcg⟩ := hv_clo hf
      refine er2_bisim hO ?_ ⟨_, _, _, rfl⟩ hcg hb
      simp only [apply_bnd]
      by_cases hn : n ≤ 0
      · intro hne; simp [hn] at hne
      · simp only [hn, dite_false]
        refine er2_tail 1 (G' := fun m => bnd (bind_all (param_ids ps) ys) (fun bs =>
          eval O P gd (m - 1) (.Env tys (append_env bs ws)) b)) (fun m hm => by
            simp only [show ¬ m ≤ 0 by omega, dite_false]) ?_
        refine er2_bnd (er2_const (he_bind_all _ hl)) fun bs cs hbc => ?_
        exact er2_shift (hpred (by omega) tys _ _ b (he_append hbc hvw))
  | _ =>
    have hk := hv_kind hf
    cases g <;> simp [vkind] at hk <;> simp only [apply_bnd] <;> exact er2_const trivial

theorem er2_refl {α : Type} (r : Result α) : ER2 Eq r (fun _ => r) :=
  er2_const (RR.refl (fun _ => rfl) r)

theorem hv_call {gd : Bool} {n : Int} (hpred : 0 < n → HvEval O P gd (n - 1)) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) {xs ys : List Value} (hl : HL O P xs ys) :
    ER2 (HV O P) (call O P gd n f tps tenv xs) (fun m => call O P gd m f tps tenv ys) := by
  simp only [call_bnd]
  by_cases hn : n ≤ 0
  · intro hne; simp [hn] at hne
  · simp only [hn, dite_false]
    cases P with
    | Program fs cs ss is eqs ft =>
      refine er2_tail 1 (G' := fun m => bnd (lookup_fun fs f) (fun fd => match fd with
        | .FunDef _ tparams params _ _ body => bnd (bind_all params ys) (fun bs =>
          eval O (.Program fs cs ss is eqs ft) gd (m - 1) (.Env (bind_types tparams tps tenv) bs)
            body))) (fun m hm => by simp only [show ¬ m ≤ 0 by omega, dite_false]) ?_
      refine er2_eq_bnd (er2_refl _) fun fd => ?_
      cases fd with
      | FunDef _ tparams params _ _ body =>
        exact er2_bnd (er2_const (he_bind_all _ hl)) fun bs cs hbc =>
          er2_shift (hpred (by omega) _ _ _ body hbc)

theorem hv_hc {v w : Value} (h : HC O P v w) : HV O P v w := .mk h (bisim_refl _)

theorem hv_construct {gd : Bool} {n : Int} (hpred : 0 < n → HvEval O P gd (n - 1)) {tys : List TypeBinding}
    {e1 e2 : Env} (h1 : env_types e1 = tys) (h2 : env_types e2 = tys) (c : Id) (tps : List Ty)
    {xs ys : List Value} (hl : HL O P xs ys) :
    ER2 (HV O P) (construct O P gd n e1 c tps xs) (fun m => construct O P gd m e2 c tps ys) := by
  simp only [construct_bnd, h1, h2]
  have hadt := hv_hc (O := O) (P := P) (HC.adt (c := c)
    (t := erase_all (O.resolve_all tys tps)) hl)
  cases P with
  | Program fs cs ss is eqs ft =>
    refine er2_eq_bnd (er2_refl _) fun k => ?_
    cases k with
    | Constructor _ s _ =>
      refine er2_eq_bnd (er2_refl _) fun srt => ?_
      cases srt with
      | «Sort» _ _ inv _ =>
        cases inv with
        | none => exact er2_const hadt
        | some inv =>
          refine er2_bnd (hv_call hpred inv tps tys (.cons hadt .nil)) fun x y hxy => ?_
          have hk := hv_kind hxy
          rcases hv_scalar_or hxy with rfl | ⟨h1, h2⟩
          · cases x <;> (try (rename_i b; cases b)) <;> first
              | exact er2_const trivial | exact er2_const hadt
          · cases x <;> simp [scalar] at h1 <;> cases y <;> simp [vkind] at hk <;> first
              | exact er2_const trivial | exact er2_const hadt

/-! ## The cases of evaluation -/

theorem er2_dite {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {A : c → Result α}
    {B : ¬c → Result α} {A' : Int → c → Result β} {B' : Int → ¬c → Result β}
    (ha : ∀ h : c, ER2 R (A h) (fun m => A' m h)) (hb : ∀ h : ¬c, ER2 R (B h) (fun m => B' m h)) :
    ER2 R (dite c A B) (fun m => dite c (A' m) (B' m)) := by
  by_cases h : c
  · simp only [h, dite_true]; exact ha h
  · simp only [h, dite_false]; exact hb h

theorem hv_strict3 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a)
    (g : Value → Value → Value → Result α)
    (h1 : ∀ a b c, scalar a = false → g a b c = .Stuck)
    (h2 : ∀ a b c, scalar b = false → g a b c = .Stuck)
    (h3 : ∀ a b c, scalar c = false → g a b c = .Stuck) {a a' b b' c c' : Value}
    (ha : HV O P a a') (hb : HV O P b b') (hc : HV O P c c') : RR R (g a b c) (g a' b' c') := by
  rcases hv_scalar_or ha with rfl | ⟨k1, k2⟩
  · exact hv_strict2 hR (g a) (fun x y h => h2 a x y h) (fun x y h => h3 a x y h) hb hc
  · rw [h1 _ _ _ k1, h1 _ _ _ k2]; exact trivial

macro "strict_tac" : tactic => `(tactic| (
  intros a b h
  first
  | (cases a <;> simp [scalar] at h <;> rfl)
  | (cases b <;> simp [scalar] at h <;> cases a <;> rfl)))

macro "strict3_tac" : tactic => `(tactic| (
  intros a b c h
  first
  | (cases a <;> simp [scalar] at h <;> rfl)
  | (cases b <;> simp [scalar] at h <;> cases a <;> rfl)
  | (cases c <;> simp [scalar] at h <;> cases a <;> cases b <;> rfl)))

macro "strict1_tac" : tactic => `(tactic| (intros a h; cases a <;> simp [scalar] at h <;> rfl))

macro "hv_auto" : tactic => `(tactic| repeat' (first
  | exact er2_const trivial
  | exact er2_const (hv_refl _)
  | exact er2_const (RR.refl (fun _ => rfl) _)
  | exact er2_const (RR.refl hv_refl _)
  | assumption
  | exact er2_and (by assumption)
  | exact er2_or (by assumption)
  | exact er2_const (hv_hc (HC.tuple (by assumption)))
  | exact er2_const (hv_hc (HC.set (by assumption)))
  | exact er2_const (hv_hc (HC.bag (by assumption)))
  | (refine er2_bnd (by assumption) fun _ _ h => ?_
     rcases hv_scalar_or h with e | ⟨_, _⟩ <;> (try subst e))
  | (refine er2_eq_bnd (er2_bool (by assumption)) fun _ => ?_)
  | (refine er2_eq_bnd (er2_int (by assumption)) fun _ => ?_)
  | (refine er2_eq_bnd (er2_rm (by assumption)) fun _ => ?_)
  | (refine er2_eq_bnd (er2_string (by assumption)) fun _ => ?_)
  | (refine er2_bnd (er2_set (by assumption)) fun _ _ _ => ?_)
  | (refine er2_bnd (er2_bag (by assumption)) fun _ _ _ => ?_)
  | (refine er2_bnd (er2_list (by assumption)) fun _ _ _ => ?_)
  | (refine er2_dite (fun _ => ?_) (fun _ => ?_))
  | (refine er2_eq_bnd (er2_refl _) fun _ => ?_)
  | (exact er2_const (by
      (try simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
        arith_neg, arith_lt, arith_le, bv_binary, bv_cast, fp_class, fp_binary, fp_rel, fp_cast])
      (repeat' split) <;> simp_all [RR, scalar, hv_refl, bnd]))))

end Inox.Joined
