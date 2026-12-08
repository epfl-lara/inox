/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Mono
import Inox.Founded

/-!
# Fuel monotonicity of the generated evaluator, on every expression

`Inox/Mono.lean` proves that more fuel never changes another result than `OutOfFuel` for the
expressions of a first-order fragment. This module proves it of every expression, in every
program (`eval_mono_all`, `apply_mono_all`), where the oracle is sound: a closure applied with
more fuel has the same result, unless it ran out of fuel, whatever its body. A Boolean
quantifier is evaluated at every instance with the same fuel, and types its parameters with one
unit less, where typing is monotone too (`le_typed_at_k`), so its result is that of its instances
(`le_bool_forall`); a proposition evaluates to itself, and the other answers of the oracle don't
depend on the fuel.
-/

namespace Inox.Bridge
open Inox.Semantics

section
variable {O : Oracle} {P : Program} {n m : Int}

theorem le_int {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_int O P n env e) (eval_int O P m env e) := by
  rw [eval_int, eval_int]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_rm O P n env e) (eval_rm O P m env e) := by
  rw [eval_rm, eval_rm]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_string O P n env e) (eval_string O P m env e) := by
  rw [eval_string, eval_string]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_bag O P n env e) (eval_bag O P m env e) := by
  rw [eval_bag, eval_bag]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (eval O P n env a) (eval O P m env a)) →
      Le (eval_list O P n env es) (eval_list O P m env es) :=
  fun h => le_list h

theorem le_bag_entries (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P n env k) (eval O P m env k) ∧ Le (eval O P n env c) (eval O P m env c)) →
      Le (eval_bag_entries O P n env acc es) (eval_bag_entries O P m env acc es)
  | [], acc, _ => by rw [eval_bag_entries, eval_bag_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_bag_entries, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    le_step (le_bag_set hO hve)
    exact le_bag_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_map_entries (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P n env k) (eval O P m env k) ∧ Le (eval O P n env c) (eval O P m env c)) →
      Le (eval_map_entries O P n env acc es) (eval_map_entries O P m env acc es)
  | [], acc, _ => by rw [eval_map_entries, eval_map_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_map_entries, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    le_step (le_map_put hO hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_instance {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ env', Le (eval O P n env' body) (eval O P m env' body)) (vs : List Value) :
    Le (instance_ O P n env ps vs body) (instance_ O P m env ps vs body) := by
  cases env
  simp only [instance_]
  split
  · exact h _
  · exact Le.refl _
  · exact Le.refl _

theorem le_and_then {a a' b b' : Result Bool} (ha : Le a a') (hb : Le b b') :
    Le (and_then a b) (and_then a' b') := by
  cases ha with
  | inl h => subst h; exact Or.inl rfl
  | inr h =>
    rw [h]
    cases a with
    | Ok x => cases x <;> simp only [and_then] <;> first | exact hb | exact Le.refl _
    | _ => exact Le.refl _

theorem lookup_type_sizes : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf u + sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp +arith
    · have := lookup_type_sizes h
      simp +arith only [List.cons.sizeOf_spec] at *
      omega

section TypedAt
variable (hO : O.Sound)
include hO

/-- The types of values whose typing with fuel is monotone in the fuel. -/
abbrev TMono (O : Oracle) (P : Program) (n m : Int) (w : Value) : Prop :=
  ∀ env t, Le (O.typed_at P n env w t) (O.typed_at P m env w t)

theorem le_have_types_at : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env ts, Le (O.have_types_at P n env vs ts) (O.have_types_at P m env vs ts)
  | [], _, env, ts => by rw [hO.have_types_at, hO.have_types_at]; exact Le.refl _
  | w :: ws, h, env, ts => by
    rw [hO.have_types_at, hO.have_types_at]
    cases ts with
    | nil => exact Le.refl _
    | cons t ts =>
      exact le_and_then (h w List.mem_cons_self _ _)
        (le_have_types_at (fun w hw => h w (List.mem_cons_of_mem _ hw)) env ts)

theorem le_params_typed_at_of : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env ps, Le (O.params_typed_at P n env vs ps) (O.params_typed_at P m env vs ps)
  | [], _, env, ps => by
    rw [hO.params_typed_at, hO.params_typed_at]; cases ps <;> exact Le.refl _
  | w :: ws, h, env, ps => by
    rw [hO.params_typed_at, hO.params_typed_at]
    cases ps with
    | nil => exact Le.refl _
    | cons p ps =>
      cases p with
      | Param x t =>
      exact le_and_then (h w List.mem_cons_self _ _)
        (le_params_typed_at_of (fun w hw => h w (List.mem_cons_of_mem _ hw)) _ ps)

theorem le_sigma_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env ps to, Le (O.sigma_typed_at P n env vs ps to) (O.sigma_typed_at P m env vs ps to)
  | [], _, env, ps, to => by
    rw [hO.sigma_typed_at, hO.sigma_typed_at]
    cases ps with
    | nil => exact Le.refl _
    | cons p ps => cases p; exact Le.refl _
  | w :: ws, h, env, ps, to => by
    rw [hO.sigma_typed_at, hO.sigma_typed_at]
    cases ps with
    | nil =>
      cases ws with
      | nil => exact h w List.mem_cons_self _ _
      | cons _ _ => exact Le.refl _
    | cons p ps =>
      cases p with
      | Param x t =>
      exact le_and_then (h w List.mem_cons_self _ _)
        (le_sigma_typed_at (fun w hw => h w (List.mem_cons_of_mem _ hw)) _ ps to)

theorem le_all_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env t, Le (O.all_typed_at P n env vs t) (O.all_typed_at P m env vs t)
  | [], _, env, t => by rw [hO.all_typed_at, hO.all_typed_at]; exact Le.refl _
  | w :: ws, h, env, t => by
    rw [hO.all_typed_at, hO.all_typed_at]
    exact le_and_then (h w List.mem_cons_self _ _)
      (le_all_typed_at (fun w hw => h w (List.mem_cons_of_mem _ hw)) env t)

theorem le_bag_typed_at : ∀ {xs : List BagEntry}, (∀ x c, BagEntry.BagEntry x c ∈ xs → TMono O P n m x) →
    ∀ env t, Le (O.bag_typed_at P n env xs t) (O.bag_typed_at P m env xs t)
  | [], _, env, t => by rw [hO.bag_typed_at, hO.bag_typed_at]; exact Le.refl _
  | .BagEntry x c :: es, h, env, t => by
    rw [hO.bag_typed_at, hO.bag_typed_at]
    exact le_and_then (Le.refl _) (le_and_then (h x c List.mem_cons_self _ _)
      (le_bag_typed_at (fun x c hx => h x c (List.mem_cons_of_mem _ hx)) env t))

theorem le_map_typed_at : ∀ {xs : List MapEntry},
    (∀ x y, MapEntry.MapEntry x y ∈ xs → TMono O P n m x ∧ TMono O P n m y) →
    ∀ env t u, Le (O.map_typed_at P n env xs t u) (O.map_typed_at P m env xs t u)
  | [], _, env, t, u => by rw [hO.map_typed_at, hO.map_typed_at]; exact Le.refl _
  | .MapEntry x y :: es, h, env, t, u => by
    rw [hO.map_typed_at, hO.map_typed_at]
    exact le_and_then ((h x y List.mem_cons_self).1 _ _)
      (le_and_then ((h x y List.mem_cons_self).2 _ _)
        (le_map_typed_at (fun x y hx => h x y (List.mem_cons_of_mem _ hx)) env t u))

/-- Typing with fuel is monotone in the fuel, where evaluation and calls are. -/
theorem le_typed_at_k
    (he : ∀ e env, Le (eval O P n env e) (eval O P m env e))
    (hc : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs)) :
    ∀ (s : Nat) (v : Value), sizeOf v < s → ∀ (k : Nat) (env : Env) (t : Ty),
      sizeOf (env_types env) + sizeOf t < k →
        Le (O.typed_at P n env v t) (O.typed_at P m env v t) := by
  have hve := le_value_eq' hO hc
  intro s
  induction s with
  | zero => intro v hv; omega
  | succ s ihs =>
  intro v hv k
  have hT : ∀ w, sizeOf w < s → TMono O P n m w :=
    fun w hw env t => ihs w hw _ env t (Nat.lt_succ_self _)
  have hlist : ∀ (ws : List Value), sizeOf ws < s → ∀ w ∈ ws, TMono O P n m w :=
    fun ws hws w hw => hT w (by have := List.sizeOf_lt_of_mem hw; omega)
  induction k with
  | zero => intro env t hk; omega
  | succ k ihk =>
  intro env t hk
  rw [hO.typed_at, hO.typed_at]
  cases t with
  | TypeParameter x =>
    simp only
    split
    · next y u uenv hl =>
      have := lookup_type_sizes hl
      exact ihk (.Env uenv []) u (by simp only [env_types]; simp at hk; omega)
    · exact Le.refl _
  | TupleType ts =>
    simp only
    split
    · exact le_have_types_at hO (hlist _ (by simp at hv; omega)) _ _
    · exact Le.refl _
  | SetType u =>
    simp only
    split
    · exact le_and_then (le_all_typed_at hO (hlist _ (by simp at hv; omega)) _ _)
        (le_distinct_values hO hve)
    · exact Le.refl _
  | BagType u =>
    simp only
    split
    · next xs =>
      refine le_and_then (le_bag_typed_at hO (fun x c hx => hT x ?_) _ _)
        (le_distinct_values hO hve)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.BagV.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at this hv
      omega
    · exact Le.refl _
  | MapType u w =>
    simp only
    split
    · next xs d =>
      simp only [Value.MapV.sizeOf_spec] at hv
      refine le_and_then (hT d (by omega) _ _)
        (le_and_then (le_map_typed_at hO (fun x y hx => ?_) _ _ _) (le_distinct_values hO hve))
      have := List.sizeOf_lt_of_mem hx
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨hT x (by omega), hT y (by omega)⟩
    · exact Le.refl _
  | SigmaType ps to =>
    simp only
    split
    · exact le_sigma_typed_at hO (hlist _ (by simp at hv; omega)) _ _ _
    · exact Le.refl _
  | ADTType s args =>
    simp only
    split
    · next c tps vs =>
      have hvs := hlist vs (by simp at hv; omega)
      cases P with
      | Program fs cs ss is eq ft =>
      simp only
      split
      · split
        · refine le_and_then (Le.refl _) (le_and_then (le_params_typed_at_of hO hvs _ _) ?_)
          split
          · exact Le.refl _
          · simp only [invariant_at]
            rcases hc _ _ _ _ with h | h
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Le.refl _
        · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
  | RefinementType x u p =>
    refine le_and_then (ihk env u (by simp at hk; omega)) ?_
    simp only [holds_at]
    rcases he p (env_bind env x v) with h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Le.refl _
  | _ => exact Le.refl _

theorem le_params_typed_at
    (he : ∀ e env, Le (eval O P n env e) (eval O P m env e))
    (hc : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs))
    (vs : List Value) (env : Env) (ps : List Param) :
    Le (O.params_typed_at P n env vs ps) (O.params_typed_at P m env vs ps) :=
  le_params_typed_at_of hO (fun w _ env t => le_typed_at_k hO he hc _ w (Nat.lt_succ_self _) _
    env t (Nat.lt_succ_self (sizeOf (env_types env) + sizeOf t))) env ps

end TypedAt

theorem le_typed_instance {n' m' : Int} {env : Env} {ps : List Param} {body : Expr}
    {vs : List Value}
    (hT : Le (O.params_typed_at P n' env vs ps) (O.params_typed_at P m' env vs ps))
    (hI : Le (instance_ O P n env ps vs body) (instance_ O P m env ps vs body))
    (hn : n' = n - 1) (hm : m' = m - 1) :
    Le (typed_instance O P n env ps vs body) (typed_instance O P m env ps vs body) := by
  subst hn hm
  simp only [typed_instance]
  rcases hT with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]
    split
    · exact hI
    · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

open Classical in
theorem le_bool_forall (hO : O.Sound) (hnm : n ≤ m) {env : Env} {ps : List Param} {body : Expr}
    (hi' : 0 < n → ∀ vs,
      Le (typed_instance O P n env ps vs body) (typed_instance O P m env ps vs body)) :
    Le (O.bool_forall_result P n env ps body) (O.bool_forall_result P m env ps body) := by
  rw [hO.bool_forall_result P n, hO.bool_forall_result P m]
  by_cases h0 : n ≤ 0
  · rw [dif_pos h0]; exact Or.inl rfl
  rw [dif_neg h0, dif_neg (show ¬ m ≤ 0 by omega)]
  have hi := hi' (by omega)
  by_cases hA : ∃ vs, typed_instance O P n env ps vs body = .Ok (.BoolV false)
  · have hA' : ∃ vs, typed_instance O P m env ps vs body = .Ok (.BoolV false) :=
      let ⟨vs, h⟩ := hA; ⟨vs, (hi vs).ok h⟩
    rw [dif_pos (show decide (∃ vs, decide (typed_instance O P n env ps vs body =
        .Ok (.BoolV false)) = true) = true by simpa using hA),
      dif_pos (show decide (∃ vs, decide (typed_instance O P m env ps vs body =
        .Ok (.BoolV false)) = true) = true by simpa using hA')]
    exact Le.refl _
  by_cases hB : ∃ vs, typed_instance O P n env ps vs body = .OutOfFuel
  · rw [dif_neg (show ¬ decide (∃ vs, decide (typed_instance O P n env ps vs body =
        .Ok (.BoolV false)) = true) = true by simpa using hA),
      dif_pos (show decide (∃ vs, decide (typed_instance O P n env ps vs body =
        .OutOfFuel) = true) = true by simpa using hB)]
    exact Or.inl rfl
  have heq : ∀ vs, typed_instance O P m env ps vs body = typed_instance O P n env ps vs body :=
    fun vs => by
      rcases hi vs with h | h
      · exact absurd ⟨vs, h⟩ hB
      · exact h
  simp only [heq]
  exact Le.refl _

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e))
    (f tps tenv vs) : Le (call O P n f tps tenv vs) (call O P m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call, call, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd _
      obtain ⟨g, tparams, params, body⟩ := fd
      dsimp only
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

theorem le_apply_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e))
    (f : Value) (vs : List Value) : Le (apply O P n f vs) (apply O P m f vs) := by
  unfold apply
  split
  · by_cases h0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
  · exact Le.refl _

set_option hygiene false in
/-- One step of the monotonicity proof of `eval`: the subexpressions are smaller than `s`. -/
macro "mono_auto" : tactic => `(tactic| repeat' (first
  | exact Le.refl _
  | exact Or.inl rfl
  | le_step (ih _ (by omega) _)
  | le_step (le_bool (ih _ (by omega) _))
  | le_step (le_int (ih _ (by omega) _))
  | le_step (le_set (ih _ (by omega) _))
  | le_step (le_bag (ih _ (by omega) _))
  | le_step (le_rm (ih _ (by omega) _))
  | le_step (le_string (ih _ (by omega) _))
  | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
  | le_step (le_bag_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_map_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (hpred (by omega) _ _)
  | le_step (hve _ _)
  | le_step (le_set_insert hO hve)
  | le_step (le_set_insert_all hO hve)
  | le_step (le_set_contains' hO hve)
  | le_step (le_subset' hO hve)
  | le_step (le_set_filter hO hve)
  | le_step (le_bag_get' hO hve)
  | le_step (le_bag_set hO hve)
  | le_step (le_bag_merge hO hve)
  | le_step (le_bag_add_all hO hve)
  | le_step (le_sub_bag' hO hve)
  | le_step (le_map_get' hO hve)
  | le_step (le_map_put hO hve)
  | le_step (le_map_without hO hve)
  | le_step (le_map_take hO hve)
  | exact le_map_get' hO hve
  | le_step (hcall _ _ _ _)
  | le_step (happ _ _)
  | exact ih _ (by omega) _
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_bool_forall hO hnm fun hn vs => le_typed_instance (htyped hn _ _ _)
      (le_instance (fun env' => ih _ (by omega) env') vs) rfl rfl
  | rw [construct, construct]
  | split
  | (exfalso; omega)))

set_option maxHeartbeats 2000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem eval_step (hO : O.Sound) (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e))
    (htyped : 0 < n → ∀ vs env ps,
      Le (O.params_typed_at P (n - 1) env vs ps) (O.params_typed_at P (m - 1) env vs ps)) :
    ∀ e env, Le (eval O P n env e) (eval O P m env e) := by
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve := le_value_eq' hO hcall
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P n env e) (eval O P m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (try simp at hs) <;> rw [eval, eval] <;> mono_auto

theorem eval_mono_all_k (hO : O.Sound) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env,
      Le (eval O P n env e) (eval O P m env e)
  | 0 => fun _ _ hn hnm => eval_step hO hnm (fun h => absurd h (by omega))
      (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm =>
    eval_step hO hnm (fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega))
      (fun _ => le_params_typed_at hO (eval_mono_all_k hO k _ _ (by omega) (by omega))
        (le_call_of (by omega) fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega)))

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem eval_mono_all (hO : O.Sound) (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (eval O P n env e) (eval O P m env e) :=
  eval_mono_all_k hO _ n m (Nat.le_refl _) hnm e env

theorem pred_mono_all (hO : O.Sound) (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e) :=
  fun _ => eval_mono_all hO (by omega)

theorem call_mono_all (hO : O.Sound) (hnm : n ≤ m) (f tps tenv vs) :
    Le (call O P n f tps tenv vs) (call O P m f tps tenv vs) :=
  le_call_of hnm (pred_mono_all hO hnm) f tps tenv vs

theorem value_eq_mono_all (hO : O.Sound) (hnm : n ≤ m) (a b : Value) :
    Le (O.value_eq P n a b) (O.value_eq P m a b) :=
  le_value_eq' hO (call_mono_all hO hnm) a b

theorem apply_mono_all (hO : O.Sound) (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (apply O P n f vs) (apply O P m f vs) :=
  le_apply_of hnm (pred_mono_all hO hnm) f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem apply_ok_unique (hO : O.Sound) {f : Value} {vs : List Value} {v v' : Value}
    (h : apply O P n f vs = .Ok v) (h' : apply O P m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (apply_mono_all hO hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (apply_mono_all hO hnm f vs).ok h'; rw [h] at this; cases this; rfl


/-! ## Typing at a fuel is sound

Where typing at a fuel has a value, it is the typing of the oracle: a predicate that has a value
at a fuel has it at every fuel where it doesn't run out of fuel, by monotonicity. -/

/-- Two results of an evaluation that don't run out of fuel are the same. -/
theorem eval_det (hO : O.Sound) {e : Expr} {env : Env} {n m : Int}
    (h : eval O P n env e ≠ .OutOfFuel) (h' : eval O P m env e ≠ .OutOfFuel) :
    eval O P n env e = eval O P m env e := by
  rcases Int.le_total n m with hnm | hnm
  · rcases eval_mono_all hO hnm e env with h1 | h1
    · exact absurd h1 h
    · exact h1.symm
  · rcases eval_mono_all hO hnm e env with h1 | h1
    · exact absurd h1 h'
    · exact h1

theorem call_det (hO : O.Sound) {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {n m : Int}
    (h : call O P n f tps tenv vs ≠ .OutOfFuel) (h' : call O P m f tps tenv vs ≠ .OutOfFuel) :
    call O P n f tps tenv vs = call O P m f tps tenv vs := by
  rcases Int.le_total n m with hnm | hnm
  · rcases call_mono_all hO hnm f tps tenv vs with h1 | h1
    · exact absurd h1 h
    · exact h1.symm
  · rcases call_mono_all hO hnm f tps tenv vs with h1 | h1
    · exact absurd h1 h'
    · exact h1

theorem holds_at_det (hO : O.Sound) {fuel : Int} {env : Env} {p : Expr} {b : Bool}
    (h : holds_at O P fuel env p = .Ok b) : O.Det (.holds P env p) b := by
  apply Oracle.Det.step
  intro qa _
  have hiff : ∀ r, eval O P fuel env p = r → r ≠ .OutOfFuel →
      (O.rhsWith qa (.holds P env p) = true ↔
        ∃ w, r = .Ok w ∧ value_holds_with O qa P w = true) := by
    intro r hr hn
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨f, w, h1, h2⟩
      refine ⟨w, ?_, h2⟩
      rw [← hr, eval_det hO (by rw [hr]; exact hn) (by rw [h1]; simp) (m := f), h1]
    · rintro ⟨w, h1, h2⟩
      exact ⟨fuel, w, by rw [hr, h1], h2⟩
  simp only [holds_at] at h
  cases he : eval O P fuel env p with
  | Ok w =>
    rw [he] at h
    have hi := hiff _ he (by simp)
    cases w <;> simp at h <;> subst_vars <;>
      first
      | (cases hb : O.rhsWith qa (.holds P env p) <;> simp_all [value_holds_with])
  | Stuck =>
    rw [he] at h
    cases h
    have hi := hiff _ he (by simp)
    cases hb : O.rhsWith qa (.holds P env p) <;> simp_all
  | OutOfFuel => rw [he] at h; cases h

theorem invariant_at_det (hO : O.Sound) {fuel : Int} {f : Id} {args : List Ty}
    {tenv : List TypeBinding} {v : Value} {b : Bool}
    (h : invariant_at O P fuel f args tenv v = .Ok b) :
    O.Det (.invariant_holds P f args tenv v) b := by
  apply Oracle.Det.step
  intro qa _
  simp only [invariant_at] at h
  split at h
  · next b' hc =>
    cases h
    simp only [Oracle.rhsWith]
    cases b with
    | true =>
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨fuel, .BoolV true, by simp [hc], by simp [value_holds_with]⟩
    | false =>
      rw [Bool.eq_false_iff]
      simp only [ne_eq, decide_eq_true_eq, Bool.and_eq_true, not_exists, not_and]
      intro f1 r h1 h2
      rw [call_det hO (by rw [h1]; simp) (by rw [hc]; simp) (m := fuel), hc] at h1
      cases h1
      simp [value_holds_with] at h2
  all_goals cases h

theorem and_then_sound {a c : Result Bool} {x y b : Bool} (ha : ∀ b, a = .Ok b → x = b)
    (hc : ∀ b, c = .Ok b → y = b) (h : and_then a c = .Ok b) : (x && y) = b := by
  cases a with
  | Ok x0 =>
    cases x0 with
    | true => simp only [and_then] at h; rw [ha _ rfl, hc _ h]; rfl
    | false => simp only [and_then, Result.Ok.injEq] at h; subst h; rw [ha _ rfl]; rfl
  | Stuck => simp [and_then] at h
  | OutOfFuel => simp [and_then] at h

/-- The values whose typing at the fuel, where it has a value, determines their typing. -/
abbrev TSound (O : Oracle) (P : Program) (fuel : Int) (w : Value) : Prop :=
  ∀ env t b, O.typed_at P fuel env w t = .Ok b → O.Det (.has_type P env w t) b

/-- The answer that answers consistent with determination give to a determined question. -/
theorem det_qa {qa : Question → Bool} (hqa : ∀ r γ, O.Det r γ → qa r = γ) {q : Question}
    {a : Result Bool} (h : ∀ b, a = .Ok b → O.Det q b) : ∀ b, a = .Ok b → qa q = b :=
  fun b e => hqa _ _ (h b e)

open Classical in
/-- The distinctness of values that has an answer at some fuel has it at every fuel where it has
one. -/
theorem distinct_det (hO : O.Sound) {fuel : Int} {xs : List Value} {b : Bool}
    (h : distinct_values O P fuel xs = .Ok b) :
    decide (∃ f, decide (distinct_values O P f xs = .Ok true) = true) = b := by
  have huniq : ∀ {f f' : Int} {c c' : Bool}, f ≤ f' → distinct_values O P f xs = .Ok c →
      distinct_values O P f' xs = .Ok c' → c = c' := by
    intro f f' c c' hle h1 h2
    have := (le_distinct_values hO (le_value_eq' hO (call_mono_all hO hle))).ok h1
    rw [h2] at this; cases this; rfl
  cases b with
  | true => exact decide_eq_true ⟨fuel, decide_eq_true h⟩
  | false =>
    refine decide_eq_false fun hex => ?_
    obtain ⟨f, hf⟩ := hex
    have hf := of_decide_eq_true hf
    rcases Int.le_total fuel f with hle | hle
    · exact Bool.false_ne_true (huniq hle h hf)
    · exact Bool.false_ne_true (huniq hle hf h).symm

section TypedSound
variable (hO : O.Sound) {fuel : Int}
include hO

theorem sound_have_types_at : ∀ {vs : List Value}, (∀ w ∈ vs, TSound O P fuel w) →
    ∀ env ts b, O.have_types_at P fuel env vs ts = .Ok b → O.Det (.have_types P env vs ts) b
  | [], _, env, ts, b, h => by
    apply Oracle.Det.step; intro qa _
    rw [hO.have_types_at] at h; simp only [Oracle.rhsWith]
    cases ts <;> (simp only [Result.Ok.injEq] at h; exact h)
  | w :: ws, hw, env, ts, b, h => by
    apply Oracle.Det.step; intro qa hqa
    rw [hO.have_types_at] at h; simp only [Oracle.rhsWith]
    cases ts with
    | nil => simp only [Result.Ok.injEq] at h; exact h
    | cons t ts =>
      exact and_then_sound (det_qa hqa (hw w List.mem_cons_self env t))
        (det_qa hqa (sound_have_types_at (fun w h => hw w (List.mem_cons_of_mem _ h)) env ts)) h

theorem sound_params_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TSound O P fuel w) →
    ∀ env ps b, O.params_typed_at P fuel env vs ps = .Ok b →
      O.Det (.params_have_types P env vs ps) b
  | [], _, env, ps, b, h => by
    apply Oracle.Det.step; intro qa _
    rw [hO.params_typed_at] at h; simp only [Oracle.rhsWith]
    cases ps <;> (simp only [Result.Ok.injEq] at h; exact h)
  | w :: ws, hw, env, ps, b, h => by
    apply Oracle.Det.step; intro qa hqa
    rw [hO.params_typed_at] at h; simp only [Oracle.rhsWith]
    cases ps with
    | nil => simp only [Result.Ok.injEq] at h; exact h
    | cons p ps =>
      cases p with
      | Param x t =>
      exact and_then_sound (det_qa hqa (hw w List.mem_cons_self env t))
        (det_qa hqa (sound_params_typed_at (fun w h => hw w (List.mem_cons_of_mem _ h)) _ ps)) h

theorem sound_sigma_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TSound O P fuel w) →
    ∀ env ps to b, O.sigma_typed_at P fuel env vs ps to = .Ok b →
      O.Det (.sigma_has_type P env vs ps to) b
  | [], _, env, ps, to, b, h => by
    apply Oracle.Det.step; intro qa _
    rw [hO.sigma_typed_at] at h; simp only [Oracle.rhsWith]
    cases ps with
    | nil => simp only [Result.Ok.injEq] at h; exact h
    | cons p ps => cases p; simp only [Result.Ok.injEq] at h; exact h
  | w :: ws, hw, env, ps, to, b, h => by
    apply Oracle.Det.step; intro qa hqa
    rw [hO.sigma_typed_at] at h; simp only [Oracle.rhsWith]
    cases ps with
    | nil =>
      cases ws with
      | nil => exact hqa _ _ (hw w List.mem_cons_self env to b h)
      | cons _ _ => simp only [Result.Ok.injEq] at h; exact h
    | cons p ps =>
      cases p with
      | Param x t =>
      exact and_then_sound (det_qa hqa (hw w List.mem_cons_self env t))
        (det_qa hqa (sound_sigma_typed_at (fun w h => hw w (List.mem_cons_of_mem _ h)) _ ps to)) h

theorem sound_all_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TSound O P fuel w) →
    ∀ env t b, O.all_typed_at P fuel env vs t = .Ok b → O.Det (.all_have_type P env vs t) b
  | [], _, env, t, b, h => by
    apply Oracle.Det.step; intro qa _
    rw [hO.all_typed_at] at h; simp only [Oracle.rhsWith]
    simp only [Result.Ok.injEq] at h; exact h
  | w :: ws, hw, env, t, b, h => by
    apply Oracle.Det.step; intro qa hqa
    rw [hO.all_typed_at] at h; simp only [Oracle.rhsWith]
    exact and_then_sound (det_qa hqa (hw w List.mem_cons_self env t))
      (det_qa hqa (sound_all_typed_at (fun w h => hw w (List.mem_cons_of_mem _ h)) env t)) h

theorem sound_bag_typed_at : ∀ {xs : List BagEntry},
    (∀ x c, BagEntry.BagEntry x c ∈ xs → TSound O P fuel x) →
    ∀ env t b, O.bag_typed_at P fuel env xs t = .Ok b → O.Det (.bag_has_type P env xs t) b
  | [], _, env, t, b, h => by
    apply Oracle.Det.step; intro qa _
    rw [hO.bag_typed_at] at h; simp only [Oracle.rhsWith]
    simp only [Result.Ok.injEq] at h; exact h
  | .BagEntry x c :: es, hw, env, t, b, h => by
    apply Oracle.Det.step; intro qa hqa
    rw [hO.bag_typed_at] at h; simp only [Oracle.rhsWith]
    have := and_then_sound (x := decide (0 < c)) (fun b h => by cases h; rfl)
      (fun b h => and_then_sound (det_qa hqa (hw x c List.mem_cons_self env t))
        (det_qa hqa (sound_bag_typed_at (fun x c h => hw x c (List.mem_cons_of_mem _ h)) env t))
        h) h
    rw [Bool.and_assoc]; exact this

theorem sound_map_typed_at : ∀ {xs : List MapEntry},
    (∀ x y, MapEntry.MapEntry x y ∈ xs → TSound O P fuel x ∧ TSound O P fuel y) →
    ∀ env t u b, O.map_typed_at P fuel env xs t u = .Ok b → O.Det (.map_has_type P env xs t u) b
  | [], _, env, t, u, b, h => by
    apply Oracle.Det.step; intro qa _
    rw [hO.map_typed_at] at h; simp only [Oracle.rhsWith]
    simp only [Result.Ok.injEq] at h; exact h
  | .MapEntry x y :: es, hw, env, t, u, b, h => by
    apply Oracle.Det.step; intro qa hqa
    rw [hO.map_typed_at] at h; simp only [Oracle.rhsWith]
    have := and_then_sound (det_qa hqa ((hw x y List.mem_cons_self).1 env t))
      (fun b h => and_then_sound (det_qa hqa ((hw x y List.mem_cons_self).2 env u))
        (det_qa hqa (sound_map_typed_at (fun x y h => hw x y (List.mem_cons_of_mem _ h))
          env t u)) h) h
    rw [Bool.and_assoc]; exact this

theorem typed_at_det_k :
    ∀ (s : Nat) (v : Value), sizeOf v < s → ∀ (k : Nat) (env : Env) (t : Ty),
      sizeOf (env_types env) + sizeOf t < k → ∀ b,
        O.typed_at P fuel env v t = .Ok b → O.Det (.has_type P env v t) b := by
  intro s
  induction s with
  | zero => intro v hv; omega
  | succ s ihs =>
  intro v hv k
  have hT : ∀ w, sizeOf w < s → TSound O P fuel w :=
    fun w hw env t => ihs w hw _ env t (Nat.lt_succ_self _)
  have hlist : ∀ (ws : List Value), sizeOf ws < s → ∀ w ∈ ws, TSound O P fuel w :=
    fun ws hws w hw => hT w (by have := List.sizeOf_lt_of_mem hw; omega)
  induction k with
  | zero => intro env t hk; omega
  | succ k ihk =>
  intro env t hk b h
  apply Oracle.Det.step
  intro qa hqa
  rw [hO.typed_at] at h
  simp only [Oracle.rhsWith]
  cases t with
  | TypeParameter x =>
    try simp only at h ⊢
    cases hl : lookup_type (env_types env) x with
    | none => rw [hl] at h; simp only [Result.Ok.injEq] at h; exact h
    | some tb =>
      cases tb with
      | TypeBinding y u uenv =>
      rw [hl] at h
      have := lookup_type_sizes hl
      exact hqa _ _ (ihk (.Env uenv []) u (by simp only [env_types]; simp at hk; omega) b h)
  | TupleType ts =>
    try simp only at h ⊢
    cases v
    case TupleV vs => exact hqa _ _ (sound_have_types_at hO (hlist _ (by simp at hv; omega)) _ _ _ h)
    all_goals (simp only [Result.Ok.injEq] at h; exact h)
  | SetType u =>
    try simp only at h ⊢
    cases v
    case SetV _ xs =>
      exact and_then_sound (det_qa hqa (sound_all_typed_at hO (hlist _ (by simp at hv; omega)) _ _))
        (fun b h => distinct_det hO h) h
    all_goals (simp only [Result.Ok.injEq] at h; exact h)
  | BagType u =>
    try simp only at h ⊢
    cases v
    case BagV _ xs =>
      refine and_then_sound (det_qa hqa (sound_bag_typed_at hO (fun x c hx => hT x ?_) _ _))
        (fun b h => distinct_det hO h) h
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.BagV.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at this hv
      omega
    all_goals (simp only [Result.Ok.injEq] at h; exact h)
  | MapType u w =>
    try simp only at h ⊢
    cases v
    case MapV _ _ xs d =>
      simp only [Value.MapV.sizeOf_spec] at hv
      have := and_then_sound (det_qa hqa (hT d (by omega) _ _))
        (fun b h => and_then_sound (det_qa hqa (sound_map_typed_at hO (fun x y hx => by
          have := List.sizeOf_lt_of_mem hx
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨hT x (by omega), hT y (by omega)⟩) _ _ _)) (fun b h => distinct_det hO h) h) h
      exact this
    all_goals (simp only [Result.Ok.injEq] at h; exact h)
  | SigmaType ps to =>
    try simp only at h ⊢
    cases v
    case TupleV vs =>
      exact hqa _ _ (sound_sigma_typed_at hO (hlist _ (by simp at hv; omega)) _ _ _ _ h)
    all_goals (simp only [Result.Ok.injEq] at h; exact h)
  | ADTType s args =>
    try simp only at h ⊢
    cases v
    case ADTV c tps vs =>
      have hvs := hlist vs (by simp at hv; omega)
      cases P with
      | Program fs cs ss is eq ft =>
      try simp only at h ⊢
      cases hl : lookup_ctor cs c with
      | Ok kc =>
        rw [hl] at h
        cases kc with
        | Constructor c1 s2 fields =>
        try simp only at h ⊢
        cases hs : lookup_sort ss s with
        | Ok srt =>
          rw [hs] at h
          rcases srt with ⟨s3, tparams, inv, eqf⟩
          try simp only at h ⊢
          refine and_then_sound (fun b h => by cases h; rfl)
            (fun b h => and_then_sound (det_qa hqa (sound_params_typed_at hO hvs _ _)) ?_ h) h
          intro b h
          cases inv with
          | none => cases h; rfl
          | some f => exact hqa _ _ (invariant_at_det hO h)
        | Stuck => rw [hs] at h; simp only [Result.Ok.injEq] at h; exact h
        | OutOfFuel => rw [hs] at h; simp only [Result.Ok.injEq] at h; exact h
      | Stuck => rw [hl] at h; simp only [Result.Ok.injEq] at h; exact h
      | OutOfFuel => rw [hl] at h; simp only [Result.Ok.injEq] at h; exact h
    all_goals (simp only [Result.Ok.injEq] at h; exact h)
  | RefinementType x u p =>
    exact and_then_sound (det_qa hqa (ihk env u (by simp at hk; omega)))
      (fun b h => hqa _ _ (holds_at_det hO h)) h
  | PropType => cases h
  | FunctionType _ _ => cases h
  | PiType _ _ => cases h
  | _ => simp only [Result.Ok.injEq] at h; exact h

/-- Where typing at a fuel has a value, it determines the typing question. -/
theorem typed_at_det {env : Env} {v : Value} {t : Ty} {b : Bool}
    (h : O.typed_at P fuel env v t = .Ok b) : O.Det (.has_type P env v t) b :=
  typed_at_det_k hO _ v (Nat.lt_succ_self _) _ env t (Nat.lt_succ_self _) b h

theorem params_typed_at_det {env : Env} {vs : List Value} {ps : List Param} {b : Bool}
    (h : O.params_typed_at P fuel env vs ps = .Ok b) : O.Det (.params_have_types P env vs ps) b :=
  sound_params_typed_at hO (fun _ _ _ _ _ h => typed_at_det hO h) env ps b h

/-- Where typing at a fuel has a value, it is the typing of the oracle. -/
theorem typed_at_sound {env : Env} {v : Value} {t : Ty} {b : Bool}
    (h : O.typed_at P fuel env v t = .Ok b) : O.has_type P env v t = b :=
  hO.det (typed_at_det hO h)

theorem params_typed_at_sound {env : Env} {vs : List Value} {ps : List Param} {b : Bool}
    (h : O.params_typed_at P fuel env vs ps = .Ok b) : O.params_have_types P env vs ps = b :=
  hO.det (params_typed_at_det hO h)

end TypedSound

end

end Inox.Bridge
