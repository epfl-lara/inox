/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Mono
import Inox.Founded

/-!
# Fuel monotonicity of the generated evaluator, on every expression

`Inox/Mono.lean` proves that more fuel never changes another result than `OutOfFuel` for the
expressions of a first-order fragment. This module proves it of every expression, in every
program (`eval_mono_all`, `apply_mono_all`), where the oracle is sound: a closure applied with
more fuel has the same result, unless it ran out of fuel, whatever its body. A proposition
evaluates to itself, and evaluation asks nothing of the oracle but its comparisons of values,
which are monotone too.
-/

namespace Inox.Bridge
open Inox.Semantics

section
variable {O : Oracle} {P : Program} {g : Bool} {n m : Int}

theorem le_int {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_int O P g n env e) (eval_int O P g m env e) := by
  rw [eval_int, eval_int]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_rm O P g n env e) (eval_rm O P g m env e) := by
  rw [eval_rm, eval_rm]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_string O P g n env e) (eval_string O P g m env e) := by
  rw [eval_string, eval_string]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_bag O P g n env e) (eval_bag O P g m env e) := by
  rw [eval_bag, eval_bag]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) →
      Le (eval_list O P g n env es) (eval_list O P g m env es) :=
  fun h => le_list h

theorem le_bag_entries (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P g n env k) (eval O P g m env k) ∧ Le (eval O P g n env c) (eval O P g m env c)) →
      Le (eval_bag_entries O P g n env acc es) (eval_bag_entries O P g m env acc es)
  | [], acc, _ => by rw [eval_bag_entries, eval_bag_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_bag_entries, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    le_step (le_bag_set hve)
    exact le_bag_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_map_entries (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P g n env k) (eval O P g m env k) ∧ Le (eval O P g n env c) (eval O P g m env c)) →
      Le (eval_map_entries O P g n env acc es) (eval_map_entries O P g m env acc es)
  | [], acc, _ => by rw [eval_map_entries, eval_map_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_map_entries, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    le_step (le_map_put hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P g (n - 1) env e) (eval O P g (m - 1) env e))
    (f tps tenv vs) : Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call, call, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd _
      obtain ⟨g, tparams, params, pts, rt, body⟩ := fd
      dsimp only
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

theorem le_apply_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P g (n - 1) env e) (eval O P g (m - 1) env e))
    (f : Value) (vs : List Value) : Le (apply O P g n f vs) (apply O P g m f vs) := by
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
  | le_step (le_bag_set hve)
  | le_step (le_bag_merge hO hve)
  | le_step (le_bag_add_all hO hve)
  | le_step (le_sub_bag' hO hve)
  | le_step (le_map_get' hO hve)
  | le_step (le_map_put hve)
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
  | rw [construct, construct]
  | split
  | (exfalso; omega)))

set_option maxHeartbeats 2000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem eval_step (hO : O.Sound) (hnm : n ≤ m)
    (hpred' : 0 < n → ∀ g' e env, Le (eval O P g' (n - 1) env e) (eval O P g' (m - 1) env e)) :
    ∀ e env, Le (eval O P g n env e) (eval O P g m env e) := by
  have hpred := fun h => hpred' h g
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve := le_value_eq' hO.toSoundRest (le_call_of (g := false) hnm fun h => hpred' h false)
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P g n env e) (eval O P g m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (simp at hs) <;> rw [eval, eval] <;> mono_auto

theorem eval_mono_all_k (hO : O.Sound) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ g e env,
      Le (eval O P g n env e) (eval O P g m env e)
  | 0 => fun _ _ hn hnm _ => eval_step hO hnm (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm _ =>
    eval_step hO hnm (fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega))

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem eval_mono_all (hO : O.Sound) (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (eval O P g n env e) (eval O P g m env e) :=
  eval_mono_all_k hO _ n m (Nat.le_refl _) hnm g e env

theorem pred_mono_all (hO : O.Sound) (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (eval O P g (n - 1) env e) (eval O P g (m - 1) env e) :=
  fun _ => eval_mono_all hO (by omega)

theorem call_mono_all (hO : O.Sound) (hnm : n ≤ m) (f tps tenv vs) :
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) :=
  le_call_of hnm (pred_mono_all hO hnm) f tps tenv vs

theorem value_eq_mono_all (hO : O.Sound) (hnm : n ≤ m) (a b : Value) :
    Le (O.value_eq P n a b) (O.value_eq P m a b) :=
  le_value_eq' hO.toSoundRest (call_mono_all (g := false) hO hnm) a b

theorem apply_mono_all (hO : O.Sound) (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (apply O P g n f vs) (apply O P g m f vs) :=
  le_apply_of hnm (pred_mono_all hO hnm) f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem apply_ok_unique (hO : O.Sound) {f : Value} {vs : List Value} {v v' : Value}
    (h : apply O P g n f vs = .Ok v) (h' : apply O P g m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (apply_mono_all hO hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (apply_mono_all hO hnm f vs).ok h'; rw [h] at this; cases this; rfl


/-- Two results of an evaluation that don't run out of fuel are the same. -/
theorem eval_det (hO : O.Sound) {e : Expr} {env : Env} {n m : Int}
    (h : eval O P g n env e ≠ .OutOfFuel) (h' : eval O P g m env e ≠ .OutOfFuel) :
    eval O P g n env e = eval O P g m env e := by
  rcases Int.le_total n m with hnm | hnm
  · rcases eval_mono_all hO hnm e env with h1 | h1
    · exact absurd h1 h
    · exact h1.symm
  · rcases eval_mono_all hO hnm e env with h1 | h1
    · exact absurd h1 h'
    · exact h1

theorem call_det (hO : O.Sound) {f : Id} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {n m : Int}
    (h : call O P g n f tps tenv vs ≠ .OutOfFuel) (h' : call O P g m f tps tenv vs ≠ .OutOfFuel) :
    call O P g n f tps tenv vs = call O P g m f tps tenv vs := by
  rcases Int.le_total n m with hnm | hnm
  · rcases call_mono_all hO hnm f tps tenv vs with h1 | h1
    · exact absurd h1 h
    · exact h1.symm
  · rcases call_mono_all hO hnm f tps tenv vs with h1 | h1
    · exact absurd h1 h'
    · exact h1


end

end Inox.Bridge
