/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MonoWith
import all Inox.Semantics

@[expose] public section


/-!
# Monotonicity of evaluation with answers, in the fuel and in the answers to assumptions

The proof of `Inox/MonoWith.lean`, comparing evaluation with answers `qa` at fuel `n` to
evaluation with answers `qa'` at fuel `m ≥ n`, where `qa'` says at least as much as `qa` of the
assumptions of propositions (`AnsLe`): where `qa` says that an assumption holds, `qa'` does too,
and where `qa` says that it fails, `qa'` says so too. The evaluator reads its answers only at
`PropAssume`, so the first result is then the second one unless it is `OutOfFuel`.
-/

namespace Inox.AnswerMono
open Inox.Semantics Inox.Bridge

/-- The answers `qa'` say at least as much as `qa` of the assumptions of propositions of `P`, in
what the propositions capture of environments, as evaluation asks them. -/
def AnsLe (P : Program) (qa qa' : Question → Bool) : Prop :=
  ∀ env p, (qa (.assumption_holds P (capture env p) p) = true →
      qa' (.assumption_holds P (capture env p) p) = true) ∧
    (qa (.assumption_holds P (capture env p) p) = false →
      qa (.assumption_fails P (capture env p) p) = true →
      qa' (.assumption_holds P (capture env p) p) = false ∧
        qa' (.assumption_fails P (capture env p) p) = true)

theorem AnsLe.refl (P : Program) (qa : Question → Bool) : AnsLe P qa qa :=
  fun _ _ => ⟨id, fun h1 h2 => ⟨h1, h2⟩⟩

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n m : Int}


theorem le_bool {env : Env} {e : Expr} (h : Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)) :
    Le (eval_bool_with O qa P g n env e) (eval_bool_with O qa' P g m env e) := by
  rw [eval_bool_with, eval_bool_with]
  le_step h
  exact Le.refl _

theorem le_set {env : Env} {e : Expr} (h : Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)) :
    Le (eval_set_with O qa P g n env e) (eval_set_with O qa' P g m env e) := by
  rw [eval_set_with, eval_set_with]
  le_step h
  exact Le.refl _

theorem le_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval_with O qa P g n env a) (eval_with O qa' P g m env a)) :
    Le (eval_list_with O qa P g n env es) (eval_list_with O qa' P g m env es) := by
  induction es with
  | nil => rw [eval_list_with, eval_list_with]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_list_with, eval_list_with]
    le_step (h e List.mem_cons_self)
    le_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Le.refl _

theorem le_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval_with O qa P g n env a) (eval_with O qa' P g m env a)) :
    Le (eval_and_with O qa P g n env es) (eval_and_with O qa' P g m env es) := by
  induction es with
  | nil => rw [eval_and_with, eval_and_with]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_and_with, eval_and_with]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval_with O qa P g n env a) (eval_with O qa' P g m env a)) :
    Le (eval_or_with O qa P g n env es) (eval_or_with O qa' P g m env es) := by
  induction es with
  | nil => rw [eval_or_with, eval_or_with]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_or_with, eval_or_with]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem le_int {env : Env} {e : Expr} (h : Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)) :
    Le (eval_int_with O qa P g n env e) (eval_int_with O qa' P g m env e) := by
  rw [eval_int_with, eval_int_with]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)) :
    Le (eval_rm_with O qa P g n env e) (eval_rm_with O qa' P g m env e) := by
  rw [eval_rm_with, eval_rm_with]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)) :
    Le (eval_string_with O qa P g n env e) (eval_string_with O qa' P g m env e) := by
  rw [eval_string_with, eval_string_with]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)) :
    Le (eval_bag_with O qa P g n env e) (eval_bag_with O qa' P g m env e) := by
  rw [eval_bag_with, eval_bag_with]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (eval_with O qa P g n env a) (eval_with O qa' P g m env a)) →
      Le (eval_list_with O qa P g n env es) (eval_list_with O qa' P g m env es) :=
  fun h => le_list h

theorem le_bag_entries (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval_with O qa P g n env k) (eval_with O qa' P g m env k) ∧ Le (eval_with O qa P g n env c) (eval_with O qa' P g m env c)) →
      Le (eval_bag_entries_with O qa P g n env acc es) (eval_bag_entries_with O qa' P g m env acc es)
  | [], acc, _ => by rw [eval_bag_entries_with, eval_bag_entries_with]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_bag_entries_with, eval_bag_entries_with]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    le_step (le_bag_set hve)
    exact le_bag_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_map_entries (hO : O.Sound) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval_with O qa P g n env k) (eval_with O qa' P g m env k) ∧ Le (eval_with O qa P g n env c) (eval_with O qa' P g m env c)) →
      Le (eval_map_entries_with O qa P g n env acc es) (eval_map_entries_with O qa' P g m env acc es)
  | [], acc, _ => by rw [eval_map_entries_with, eval_map_entries_with]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_map_entries_with, eval_map_entries_with]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    le_step (le_map_put hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (m - 1) env e))
    (f tps tenv vs) : Le (call_with O qa P g n f tps tenv vs) (call_with O qa' P g m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [call_with, dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call_with, call_with, dite_eq_right_of_eq_false (eq_false h0),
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
    (hpred : 0 < n → ∀ e env, Le (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (m - 1) env e))
    (f : Value) (vs : List Value) : Le (apply_with O qa P g n f vs) (apply_with O qa' P g m f vs) := by
  unfold apply_with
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

/-- Building a value is monotone in the answers to the assumption of its invariant. -/
theorem le_construct (hA : AnsLe P qa qa')
    (hcall : ∀ f tps tenv vs, Le (call_with O qa P g n f tps tenv vs) (call_with O qa' P g m f tps tenv vs))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    Le (construct_with O qa P g n env c tps vs) (construct_with O qa' P g m env c tps vs) := by
  rw [construct_with, construct_with]
  cases P with
  | Program fs cs ss is eqs ft =>
  dsimp only
  cases lookup_ctor cs c with
  | Ok k =>
    cases k with
    | Constructor a s b =>
      dsimp only
      cases lookup_sort ss s with
      | Ok srt =>
        cases srt with
        | «Sort» i tp inv eq =>
          cases inv with
          | none => exact Le.refl _
          | some inv =>
            dsimp only
            rcases hcall inv tps (env_types env)
                [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with h | h
            · rw [h]; exact Or.inl rfl
            · rw [h]
              cases call_with O qa (Program.Program fs cs ss is eqs ft) g n inv tps (env_types env)
                  [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
              | Ok r =>
                cases r with
                | PropV t penv =>
                  dsimp only
                  by_cases hg : g = true
                  · rw [dite_eq_left hg, dite_eq_left hg]
                    by_cases h1 : qa (.assumption_holds (Program.Program fs cs ss is eqs ft) (capture penv t) t) = true
                    · rw [dite_eq_left h1, dite_eq_left ((hA _ _).1 h1)]; exact Le.refl _
                    · rw [dite_eq_right h1]
                      by_cases h2 : qa (.assumption_fails (Program.Program fs cs ss is eqs ft) (capture penv t) t) = true
                      · obtain ⟨h1', h2'⟩ := (hA _ _).2 (Bool.eq_false_iff.mpr h1) h2
                        rw [dite_eq_left h2, dite_eq_right (by simp [h1']), dite_eq_left h2']
                        exact Le.refl _
                      · rw [dite_eq_right h2]; exact Or.inl rfl
                  · rw [dite_eq_right hg, dite_eq_right hg]; exact Le.refl _
                | BoolV b => dsimp only; cases b <;> exact Le.refl _
                | _ => dsimp only; exact Le.refl _
              | Stuck => exact Le.refl _
              | OutOfFuel => exact Le.refl _
      | Stuck => exact Le.refl _
      | OutOfFuel => exact Le.refl _
  | Stuck => exact Le.refl _
  | OutOfFuel => exact Le.refl _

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
  | exact le_construct hA hcall _ _ _ _
  | le_step (le_construct hA hcall _ _ _ _)
  | split
  | (exfalso; omega)))


set_option maxHeartbeats 2000000 in
/-- Monotonicity of `eval` from `qa` at `n` to `qa'` at `m`, given it at `n - 1` and `m - 1`. -/
theorem eval_step (hO : O.Sound) (hA : AnsLe P qa qa') (hnm : n ≤ m)
    (hpred' : 0 < n → ∀ g' e env, Le (eval_with O qa P g' (n - 1) env e) (eval_with O qa' P g' (m - 1) env e)) :
    ∀ e env, Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) := by
  have hpred := fun h => hpred' h g
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve : ∀ a b, VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (simp at hs) <;> rw [eval_with, eval_with]
    case PropAssume pred body =>
      by_cases hg : g = true
      · rw [dite_eq_left hg, dite_eq_left hg]
        by_cases h1 : qa (.assumption_holds P (capture env pred) pred) = true
        · rw [dite_eq_left h1, dite_eq_left ((hA _ _).1 h1)]
          exact ih _ (by omega) _
        · rw [dite_eq_right h1]
          by_cases h2 : qa (.assumption_fails P (capture env pred) pred) = true
          · obtain ⟨h1', h2'⟩ := (hA _ _).2 (Bool.eq_false_iff.mpr h1) h2
            rw [dite_eq_left h2, dite_eq_right (by simp [h1']), dite_eq_left h2']
            exact Le.refl _
          · rw [dite_eq_right h2]
            exact Or.inl rfl
      · rw [dite_eq_right hg, dite_eq_right hg]
        exact ih _ (by omega) _
    all_goals mono_auto

theorem eval_mono_k (hO : O.Sound) (hA : AnsLe P qa qa') :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ g e env,
      Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)
  | 0 => fun _ _ hn hnm _ => eval_step hO hA hnm (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm _ =>
    eval_step hO hA hnm (fun _ => eval_mono_k hO hA k _ _ (by omega) (by omega))

/-- With more fuel and answers that say more of the assumptions, the result of `eval` is the same
unless it was `OutOfFuel`. -/
theorem eval_mono (hO : O.Sound) (hA : AnsLe P qa qa') (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) :=
  eval_mono_k hO hA _ n m (Nat.le_refl _) hnm g e env

end

end Inox.AnswerMono
