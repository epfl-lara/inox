/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Guarded
import all Inox.Semantics

@[expose] public section


/-!
# Unguarded evaluation is guarded evaluation where every assumption holds

Evaluation without the guard goes through every assumption. Guarded evaluation with answers by
which every assumption of the program holds does the same (`eval_with_false_true`). So unguarded
evaluation with an oracle is guarded evaluation with the oracle `O.unguarded`, the same but that
every assumption holds (`eval_unguarded`), and the two oracles evaluate the same without the guard.
-/

namespace Inox.Semantics

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}
  (hq : ∀ env p, qa (.assumption_holds P env p) = true)

theorem call_with_ft (hpred : 0 < n → ∀ env e, eval_with O qa P false (n - 1) env e = eval_with O qa P true (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa P false n f tps tenv vs = call_with O qa P true n f tps tenv vs := by
  rw [call_with, call_with]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_with_ft (hpred : 0 < n → ∀ env e, eval_with O qa P false (n - 1) env e = eval_with O qa P true (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with O qa P false n f vs = apply_with O qa P true n f vs := by
  rw [apply_with.eq_def, apply_with.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

include hq in
theorem construct_with_ft (hpred : 0 < n → ∀ env e, eval_with O qa P false (n - 1) env e = eval_with O qa P true (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O qa P false n env c tps vs = construct_with O qa P true n env c tps vs := by
  rw [construct_with, construct_with]
  simp only [call_with_ft hpred]
  cases P
  simp only [hq, dite_true, Bool.false_eq_true, dite_false]


theorem eval_list_with_ft : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) →
    ∀ env, eval_list_with O qa P false n env es = eval_list_with O qa P true n env es
  | [], _, env => by rw [eval_list_with, eval_list_with]
  | e :: es, H, env => by
    rw [eval_list_with, eval_list_with, H e (by simp) env,
      eval_list_with_ft es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_with_ft {e : Expr} (H : ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) (env : Env) :
    eval_bool_with O qa P false n env e = eval_bool_with O qa P true n env e := by rw [eval_bool_with, eval_bool_with, H]

theorem eval_int_with_ft {e : Expr} (H : ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) (env : Env) :
    eval_int_with O qa P false n env e = eval_int_with O qa P true n env e := by rw [eval_int_with, eval_int_with, H]

theorem eval_rm_with_ft {e : Expr} (H : ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) (env : Env) :
    eval_rm_with O qa P false n env e = eval_rm_with O qa P true n env e := by rw [eval_rm_with, eval_rm_with, H]

theorem eval_string_with_ft {e : Expr} (H : ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) (env : Env) :
    eval_string_with O qa P false n env e = eval_string_with O qa P true n env e := by rw [eval_string_with, eval_string_with, H]

theorem eval_set_with_ft {e : Expr} (H : ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) (env : Env) :
    eval_set_with O qa P false n env e = eval_set_with O qa P true n env e := by rw [eval_set_with, eval_set_with, H]

theorem eval_bag_with_ft {e : Expr} (H : ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) (env : Env) :
    eval_bag_with O qa P false n env e = eval_bag_with O qa P true n env e := by rw [eval_bag_with, eval_bag_with, H]

theorem eval_and_with_ft : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) →
    ∀ env, eval_and_with O qa P false n env es = eval_and_with O qa P true n env es
  | [], _, env => by rw [eval_and_with, eval_and_with]
  | e :: es, H, env => by
    rw [eval_and_with, eval_and_with, eval_bool_with_ft (H e (by simp)) env,
      eval_and_with_ft es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_with_ft : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e) →
    ∀ env, eval_or_with O qa P false n env es = eval_or_with O qa P true n env es
  | [], _, env => by rw [eval_or_with, eval_or_with]
  | e :: es, H, env => by
    rw [eval_or_with, eval_or_with, eval_bool_with_ft (H e (by simp)) env,
      eval_or_with_ft es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_with_ft : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O qa P false n env k = eval_with O qa P true n env k) ∧
      (∀ env, eval_with O qa P false n env c = eval_with O qa P true n env c)) →
    ∀ env acc, eval_bag_entries_with O qa P false n env acc es = eval_bag_entries_with O qa P true n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries_with, hk.1, eval_int_with_ft hk.2]
    simp only [eval_bag_entries_with_ft es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_ft : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O qa P false n env k = eval_with O qa P true n env k) ∧
      (∀ env, eval_with O qa P false n env c = eval_with O qa P true n env c)) →
    ∀ env acc, eval_map_entries_with O qa P false n env acc es = eval_map_entries_with O qa P true n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries_with, hk.1, hk.2]
    simp only [eval_map_entries_with_ft es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

include hq in
/-- One step of the induction on the fuel. -/
theorem eval_with_ft_step
    (hpred : 0 < n → ∀ env e, eval_with O qa P false (n - 1) env e = eval_with O qa P true (n - 1) env e) :
    ∀ e env, eval_with O qa P false n env e = eval_with O qa P true n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O qa P false n env es = eval_list_with O qa P true n env es := fun es hes =>
      eval_list_with_ft es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O qa P false n env es = eval_and_with O qa P true n env es := fun es hes =>
      eval_and_with_ft es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O qa P false n env es = eval_or_with O qa P true n env es := fun es hes =>
      eval_or_with_ft es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O qa P false n env k = eval_with O qa P true n env k) ∧
          (∀ env, eval_with O qa P false n env c = eval_with O qa P true n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O qa P false n env acc es = eval_bag_entries_with O qa P true n env acc es := fun es hes =>
      eval_bag_entries_with_ft es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O qa P false n env acc es = eval_map_entries_with O qa P true n env acc es := fun es hes =>
      eval_map_entries_with_ft es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O qa P false n env e = eval_bool_with O qa P true n env e :=
      fun e he => eval_bool_with_ft (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O qa P false n env e = eval_int_with O qa P true n env e :=
      fun e he => eval_int_with_ft (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O qa P false n env e = eval_rm_with O qa P true n env e :=
      fun e he => eval_rm_with_ft (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O qa P false n env e = eval_string_with O qa P true n env e :=
      fun e he => eval_string_with_ft (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O qa P false n env e = eval_set_with O qa P true n env e :=
      fun e he => eval_set_with_ft (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O qa P false n env e = eval_bag_with O qa P true n env e :=
      fun e he => eval_bag_with_ft (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P false n env e = eval_with O qa P true n env e := ih
    cases e <;> simp at hs <;> rw [eval_with, eval_with] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
        call_with_ft hpred, apply_with_ft hpred, construct_with_ft hq hpred]
    case PropAssume p b => simp only [hq, dite_true, Bool.false_eq_true, dite_false]
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    split <;> first | rfl | (split; rfl; simp only [hpred (by omega)])

end

theorem eval_with_ft_k {O : Oracle} {qa : Question → Bool} {P : Program}
    (hq : ∀ env p, qa (.assumption_holds P env p) = true) : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O qa P false n env e = eval_with O qa P true n env e
  | 0, _, hk => fun env e => eval_with_ft_step hq (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_ft_step hq (fun _ => eval_with_ft_k hq k (n - 1) (by omega)) e env

/-- With answers by which every assumption of `P` holds, evaluation without the guard is guarded
evaluation. -/
theorem eval_with_false_true {O : Oracle} {qa : Question → Bool} {P : Program}
    (hq : ∀ env p, qa (.assumption_holds P env p) = true) (n : Int) (env : Env) (e : Expr) :
    eval_with O qa P false n env e = eval_with O qa P true n env e :=
  eval_with_ft_k hq _ n (Nat.le_refl _) env e

/-- The oracle `O`, but that every assumption holds. -/
def Oracle.unguarded (O : Oracle) : Oracle := { O with assumption_holds := fun _ _ _ => true }

section
variable {O : Oracle}

set_option smartUnfolding false in
theorem eval_with_unguarded_oracle : eval_with O.unguarded = eval_with O := by
  with_unfolding_all rfl

theorem unguarded_answer_holds (P : Program) (env : Env) (p : Expr) :
    O.unguarded.answer (.assumption_holds P env p) = true := rfl

/-- Unguarded evaluation is guarded evaluation with the oracle by which every assumption holds. -/
theorem eval_false_unguarded (P : Program) (n : Int) (env : Env) (e : Expr) :
    eval O P false n env e = eval O.unguarded P true n env e := by
  rw [← eval_with_answer, ← eval_with_answer, eval_with_congr (qa' := O.unguarded.answer) (fun h => Bool.noConfusion h),
    eval_with_false_true (unguarded_answer_holds P), eval_with_unguarded_oracle]

/-- The two oracles evaluate the same without the guard. -/
theorem eval_unguarded_false (P : Program) (n : Int) (env : Env) (e : Expr) :
    eval O.unguarded P false n env e = eval O P false n env e := by
  rw [← eval_with_answer, ← eval_with_answer, eval_with_congr (qa' := O.answer) (fun h => Bool.noConfusion h),
    eval_with_unguarded_oracle]

set_option smartUnfolding false in
theorem call_with_unguarded_oracle : call_with O.unguarded = call_with O := by
  with_unfolding_all rfl

/-- Unguarded calls are guarded calls with the oracle by which every assumption holds. -/
theorem call_false_unguarded (P : Program) (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call O P false n f tps tenv vs = call O.unguarded P true n f tps tenv vs := by
  rw [← call_with_answer', ← call_with_answer',
    call_with_congr' (qa' := O.unguarded.answer) (fun h => Bool.noConfusion h),
    call_with_ft (fun _ => eval_with_false_true (unguarded_answer_holds P) _), call_with_unguarded_oracle]

/-- The two oracles call the same without the guard. -/
theorem call_unguarded_false (P : Program) (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call O.unguarded P false n f tps tenv vs = call O P false n f tps tenv vs := by
  rw [← call_with_answer', ← call_with_answer', call_with_unguarded_oracle,
    call_with_congr' (qa' := O.answer) (fun h => Bool.noConfusion h)]

theorem call_unguarded_false_eq (P : Program) : call O.unguarded P false = call O P false := by
  funext n f tps tenv vs; exact call_unguarded_false P n f tps tenv vs

set_option smartUnfolding false in
theorem keys_cover_unguarded : keys_cover O.unguarded = keys_cover O := by
  with_unfolding_all rfl

/-- The oracle by which every assumption holds is as sound as `O` on the rest. -/
theorem Oracle.SoundRest.unguarded (hO : O.SoundRest) : O.unguarded.SoundRest :=
  { hO with
    value_eq := fun P fuel a b => by
      show O.value_eq P fuel a b = _
      exact (hO.value_eq P fuel a b).trans (by rw [call_unguarded_false_eq, keys_cover_unguarded]; rfl) }

theorem eval_unguarded_false_eq : eval O.unguarded P false = eval O P false := by
  funext n env e; exact eval_unguarded_false P n env e

theorem eval_false_unguarded_eq : eval O P false = eval O.unguarded P true := by
  funext n env e; exact eval_false_unguarded P n env e

end

end Inox.Semantics
