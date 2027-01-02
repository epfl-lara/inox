/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# What guarded evaluation reads of the answers

Evaluation with answers `qa` (`eval_with O qa`) consults the answers only where it is guarded, and
there only those of `assumption_holds` and `assumption_fails`, for the assumptions of propositions. So answers that
agree on these give the same evaluation (`eval_with_congr`), and unguarded evaluation reads no
answer (`eval_with_unguarded`). A value is found only where the assumptions hold, so answers with
more `true` keep every value (`eval_with_ok_mono`).
-/

namespace Inox.Semantics

/-- Answers that agree on what guarded evaluation consults. -/
def AgreeGuard (qa qa' : Question → Bool) : Prop :=
  (∀ P env p, qa (.assumption_holds P env p) = qa' (.assumption_holds P env p)) ∧
    (∀ P env p, qa (.assumption_fails P env p) = qa' (.assumption_fails P env p))

/-- Answers that agree on what guarded evaluation in `P` consults. -/
def AgreeGuardAt (P : Program) (qa qa' : Question → Bool) : Prop :=
  (∀ env p, qa (.assumption_holds P env p) = qa' (.assumption_holds P env p)) ∧
    (∀ env p, qa (.assumption_fails P env p) = qa' (.assumption_fails P env p))

theorem AgreeGuard.at {qa qa' : Question → Bool} (h : AgreeGuard qa qa') (P : Program) :
    AgreeGuardAt P qa qa' := ⟨h.1 P, h.2 P⟩

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_with_congr (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f tps tenv vs = call_with O qa' P g n f tps tenv vs := by
  rw [call_with, call_with]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_with_congr (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with O qa P g n f vs = apply_with O qa' P g n f vs := by
  rw [apply_with.eq_def, apply_with.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

theorem construct_with_congr (hg : g = true → AgreeGuardAt P qa qa')
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O qa P g n env c tps vs = construct_with O qa' P g n env c tps vs := by
  rw [construct_with, construct_with]
  simp only [call_with_congr hpred]
  by_cases hg' : g = true
  · have h := hg hg'
    cases P
    simp only [h.1, h.2]
  · simp only [hg', Bool.false_eq_true, dite_false]


theorem eval_list_with_congr : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es
  | [], _, env => by rw [eval_list_with, eval_list_with]
  | e :: es, H, env => by
    rw [eval_list_with, eval_list_with, H e (by simp) env,
      eval_list_with_congr es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e := by rw [eval_bool_with, eval_bool_with, H]

theorem eval_int_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_int_with O qa P g n env e = eval_int_with O qa' P g n env e := by rw [eval_int_with, eval_int_with, H]

theorem eval_rm_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_rm_with O qa P g n env e = eval_rm_with O qa' P g n env e := by rw [eval_rm_with, eval_rm_with, H]

theorem eval_string_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_string_with O qa P g n env e = eval_string_with O qa' P g n env e := by rw [eval_string_with, eval_string_with, H]

theorem eval_set_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_set_with O qa P g n env e = eval_set_with O qa' P g n env e := by rw [eval_set_with, eval_set_with, H]

theorem eval_bag_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_bag_with O qa P g n env e = eval_bag_with O qa' P g n env e := by rw [eval_bag_with, eval_bag_with, H]

theorem eval_and_with_congr : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_and_with O qa P g n env es = eval_and_with O qa' P g n env es
  | [], _, env => by rw [eval_and_with, eval_and_with]
  | e :: es, H, env => by
    rw [eval_and_with, eval_and_with, eval_bool_with_congr (H e (by simp)) env,
      eval_and_with_congr es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_with_congr : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_or_with O qa P g n env es = eval_or_with O qa' P g n env es
  | [], _, env => by rw [eval_or_with, eval_or_with]
  | e :: es, H, env => by
    rw [eval_or_with, eval_or_with, eval_bool_with_congr (H e (by simp)) env,
      eval_or_with_congr es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_with_congr : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
      (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c)) →
    ∀ env acc, eval_bag_entries_with O qa P g n env acc es = eval_bag_entries_with O qa' P g n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries_with, hk.1, eval_int_with_congr hk.2]
    simp only [eval_bag_entries_with_congr es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_congr : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
      (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c)) →
    ∀ env acc, eval_map_entries_with O qa P g n env acc es = eval_map_entries_with O qa' P g n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries_with, hk.1, hk.2]
    simp only [eval_map_entries_with_congr es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

/-- One step of the induction on the fuel. -/
theorem eval_with_congr_step (hg : g = true → AgreeGuardAt P qa qa')
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e) :
    ∀ e env, eval_with O qa P g n env e = eval_with O qa' P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es := fun es hes =>
      eval_list_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O qa P g n env es = eval_and_with O qa' P g n env es := fun es hes =>
      eval_and_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O qa P g n env es = eval_or_with O qa' P g n env es := fun es hes =>
      eval_or_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
          (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O qa P g n env acc es = eval_bag_entries_with O qa' P g n env acc es := fun es hes =>
      eval_bag_entries_with_congr es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O qa P g n env acc es = eval_map_entries_with O qa' P g n env acc es := fun es hes =>
      eval_map_entries_with_congr es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e :=
      fun e he => eval_bool_with_congr (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O qa P g n env e = eval_int_with O qa' P g n env e :=
      fun e he => eval_int_with_congr (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O qa P g n env e = eval_rm_with O qa' P g n env e :=
      fun e he => eval_rm_with_congr (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O qa P g n env e = eval_string_with O qa' P g n env e :=
      fun e he => eval_string_with_congr (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O qa P g n env e = eval_set_with O qa' P g n env e :=
      fun e he => eval_set_with_congr (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O qa P g n env e = eval_bag_with O qa' P g n env e :=
      fun e he => eval_bag_with_congr (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e := ih
    cases e <;> simp at hs <;> rw [eval_with, eval_with] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
        call_with_congr hpred, apply_with_congr hpred, construct_with_congr hg hpred]
    case PropAssume p b =>
      split
      · next hg' => simp only [(hg hg').1, (hg hg').2]
      · rfl
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    split <;> first | rfl | (split; rfl; simp only [hpred (by omega)])

end


theorem eval_with_congr_k {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuardAt P qa qa') : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O qa P g n env e = eval_with O qa' P g n env e
  | 0, _, hk => fun env e => eval_with_congr_step hg (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_congr_step hg (fun _ =>
    eval_with_congr_k hg k (n - 1) (by omega)) e env

/-- Answers that agree on what evaluation in `P` consults give the same evaluation in `P`. -/
theorem eval_with_congr_at {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuardAt P qa qa') (n : Int) (env : Env) (e : Expr) :
    eval_with O qa P g n env e = eval_with O qa' P g n env e :=
  eval_with_congr_k hg _ n (Nat.le_refl _) env e

/-- Answers that agree on `holds` and `fails` give the same evaluation. -/
theorem eval_with_congr {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') (n : Int) (env : Env) (e : Expr) :
    eval_with O qa P g n env e = eval_with O qa' P g n env e :=
  eval_with_congr_at (fun h => (hg h).at P) n env e

theorem call_with_congr' {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f tps tenv vs = call_with O qa' P g n f tps tenv vs :=
  call_with_congr (fun _ => eval_with_congr hg _) f tps tenv vs

theorem apply_with_congr' {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') (n : Int) (f : Value) (vs : List Value) :
    apply_with O qa P g n f vs = apply_with O qa' P g n f vs :=
  apply_with_congr (fun _ => eval_with_congr hg _) f vs

/-! ## More `true` answers keep every value -/

/-- Every value that `r` finds, `r'` finds. -/
def OkLe {α : Type} (r r' : Result α) : Prop := ∀ v, r = .Ok v → r' = .Ok v

theorem OkLe.refl {α : Type} (r : Result α) : OkLe r r := fun _ h => h
theorem OkLe.stuck {α : Type} (r' : Result α) : OkLe .Stuck r' := fun _ h => nomatch h
theorem OkLe.oof {α : Type} (r' : Result α) : OkLe .OutOfFuel r' := fun _ h => nomatch h

macro "ok_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact OkLe.stuck _
  | exact OkLe.oof _
  | (rw [$h _ heq]; dsimp only)))

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n : Int}

theorem call_with_mono (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    OkLe (call_with O qa P g n f tps tenv vs) (call_with O qa' P g n f tps tenv vs) := by
  rw [call_with, call_with]
  split
  · exact OkLe.refl _
  · next hn =>
    repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _ | exact hpred (by omega) _ _ | split)

theorem apply_with_mono (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    (f : Value) (vs : List Value) : OkLe (apply_with O qa P g n f vs) (apply_with O qa' P g n f vs) := by
  rw [apply_with.eq_def, apply_with.eq_def]
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _ | exact hpred (by omega) _ _ | split)

theorem construct_with_mono
    (hm : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    OkLe (construct_with O qa P g n env c tps vs) (construct_with O qa' P g n env c tps vs) := by
  have hc := call_with_mono hpred
  cases P
  rw [construct_with, construct_with]
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _ | ok_step (hc _ _ _ _) |
    (rename_i hh; rw [dite_eq_left (hm _ _ hh)]) | split)

theorem eval_list_with_mono : ∀ (es : List Expr),
    (∀ e ∈ es, ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_list_with O qa P g n env es) (eval_list_with O qa' P g n env es)
  | [], _, env => by rw [eval_list_with, eval_list_with]; exact OkLe.refl _
  | e :: es, H, env => by
    rw [eval_list_with, eval_list_with]
    ok_step (H e (by simp) env)
    ok_step (eval_list_with_mono es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env)
    exact OkLe.refl _

theorem eval_bool_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_bool_with O qa P g n env e) (eval_bool_with O qa' P g n env e) := by
  rw [eval_bool_with, eval_bool_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_int_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_int_with O qa P g n env e) (eval_int_with O qa' P g n env e) := by
  rw [eval_int_with, eval_int_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_rm_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_rm_with O qa P g n env e) (eval_rm_with O qa' P g n env e) := by
  rw [eval_rm_with, eval_rm_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_string_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_string_with O qa P g n env e) (eval_string_with O qa' P g n env e) := by
  rw [eval_string_with, eval_string_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_set_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_set_with O qa P g n env e) (eval_set_with O qa' P g n env e) := by
  rw [eval_set_with, eval_set_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_bag_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_bag_with O qa P g n env e) (eval_bag_with O qa' P g n env e) := by
  rw [eval_bag_with, eval_bag_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_and_with_mono : ∀ (es : List Expr),
    (∀ e ∈ es, ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_and_with O qa P g n env es) (eval_and_with O qa' P g n env es)
  | [], _, env => by rw [eval_and_with, eval_and_with]; exact OkLe.refl _
  | e :: es, H, env => by
    rw [eval_and_with, eval_and_with]
    ok_step (eval_bool_with_mono (H e (by simp)) env)
    split
    · exact eval_and_with_mono es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env
    · exact OkLe.refl _

theorem eval_or_with_mono : ∀ (es : List Expr),
    (∀ e ∈ es, ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_or_with O qa P g n env es) (eval_or_with O qa' P g n env es)
  | [], _, env => by rw [eval_or_with, eval_or_with]; exact OkLe.refl _
  | e :: es, H, env => by
    rw [eval_or_with, eval_or_with]
    ok_step (eval_bool_with_mono (H e (by simp)) env)
    split
    · exact OkLe.refl _
    · exact eval_or_with_mono es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env

theorem eval_bag_entries_with_mono : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      (∀ env, OkLe (eval_with O qa P g n env k) (eval_with O qa' P g n env k)) ∧
      (∀ env, OkLe (eval_with O qa P g n env c) (eval_with O qa' P g n env c))) →
    ∀ env acc, OkLe (eval_bag_entries_with O qa P g n env acc es)
      (eval_bag_entries_with O qa' P g n env acc es)
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries_with]; exact OkLe.refl _
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries_with]
    ok_step (hk.1 env)
    ok_step (eval_int_with_mono hk.2 env)
    split <;> first | exact OkLe.stuck _ | exact OkLe.oof _ | exact eval_bag_entries_with_mono es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) _ _

theorem eval_map_entries_with_mono : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      (∀ env, OkLe (eval_with O qa P g n env k) (eval_with O qa' P g n env k)) ∧
      (∀ env, OkLe (eval_with O qa P g n env c) (eval_with O qa' P g n env c))) →
    ∀ env acc, OkLe (eval_map_entries_with O qa P g n env acc es)
      (eval_map_entries_with O qa' P g n env acc es)
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries_with]; exact OkLe.refl _
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries_with]
    ok_step (hk.1 env)
    ok_step (hk.2 env)
    split <;> first | exact OkLe.stuck _ | exact OkLe.oof _ | exact eval_map_entries_with_mono es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) _ _

/-- One step of the induction on the fuel. -/
theorem eval_with_mono_step (hm : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e)) :
    ∀ e env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e) := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e) from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        OkLe (eval_list_with O qa P g n env es) (eval_list_with O qa' P g n env es) := fun es hes =>
      eval_list_with_mono es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        OkLe (eval_and_with O qa P g n env es) (eval_and_with O qa' P g n env es) := fun es hes =>
      eval_and_with_mono es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        OkLe (eval_or_with O qa P g n env es) (eval_or_with O qa' P g n env es) := fun es hes =>
      eval_or_with_mono es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, OkLe (eval_with O qa P g n env k) (eval_with O qa' P g n env k)) ∧
          (∀ env, OkLe (eval_with O qa P g n env c) (eval_with O qa' P g n env c)) :=
      fun es hes k c hm => by
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        OkLe (eval_bag_entries_with O qa P g n env acc es)
          (eval_bag_entries_with O qa' P g n env acc es) := fun es hes =>
      eval_bag_entries_with_mono es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        OkLe (eval_map_entries_with O qa P g n env acc es)
          (eval_map_entries_with O qa' P g n env acc es) := fun es hes =>
      eval_map_entries_with_mono es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_bool_with O qa P g n env e) (eval_bool_with O qa' P g n env e) :=
      fun e he => eval_bool_with_mono (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_int_with O qa P g n env e) (eval_int_with O qa' P g n env e) :=
      fun e he => eval_int_with_mono (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_rm_with O qa P g n env e) (eval_rm_with O qa' P g n env e) :=
      fun e he => eval_rm_with_mono (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_string_with O qa P g n env e) (eval_string_with O qa' P g n env e) :=
      fun e he => eval_string_with_mono (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_set_with O qa P g n env e) (eval_set_with O qa' P g n env e) :=
      fun e he => eval_set_with_mono (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_bag_with O qa P g n env e) (eval_bag_with O qa' P g n env e) :=
      fun e he => eval_bag_with_mono (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e) := ih
    cases e <;> simp at hs <;> rw [eval_with, eval_with]
    case PropAssume p b =>
      split
      · split
        · next hh => rw [dite_eq_left (hm _ _ hh)]; exact he _ (by omega) _
        · split
          · exact OkLe.stuck _
          · exact OkLe.oof _
      · exact he _ (by omega) _
    all_goals repeat' (first
      | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _
      | exact he _ (by omega) _ | exact hA _ (by omega) _ | exact hO _ (by omega) _
      | exact hpred (by omega) _ _
      | exact call_with_mono hpred _ _ _ _ | exact apply_with_mono hpred _ _
      | exact construct_with_mono hm hpred _ _ _ _
      | ok_step (he _ (by omega) _) | ok_step (hL _ (by omega) _) | ok_step (hb _ (by omega) _)
      | ok_step (hi _ (by omega) _) | ok_step (hr _ (by omega) _) | ok_step (hst _ (by omega) _)
      | ok_step (hse _ (by omega) _) | ok_step (hbg _ (by omega) _)
      | ok_step (hBE _ (by omega) _ _) | ok_step (hME _ (by omega) _ _)
      | ok_step (call_with_mono hpred _ _ _ _) | ok_step (apply_with_mono hpred _ _)
      | ok_step (construct_with_mono hm hpred _ _ _ _)
      | split)

theorem eval_with_mono_k {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true) : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)
  | 0, _, hk => fun env e => eval_with_mono_step hm (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_mono_step hm (fun _ =>
    eval_with_mono_k hm k (n - 1) (by omega)) e env

/-- Answers with more `true` keep every value that evaluation finds: a value is found only where
the assumptions hold. -/
theorem eval_with_ok_mono {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ q, qa q = true → qa' q = true) {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O qa P g n env e = .Ok v) : eval_with O qa' P g n env e = .Ok v :=
  eval_with_mono_k (fun _ _ => hm _) _ n (Nat.le_refl _) env e v h

theorem apply_with_ok_mono {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ q, qa q = true → qa' q = true) {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : apply_with O qa P g n f vs = .Ok v) : apply_with O qa' P g n f vs = .Ok v :=
  apply_with_mono (fun _ env e => eval_with_mono_k (fun _ _ => hm _) _ _ (Nat.le_refl _) env e) f vs v h

/-- `eval_with_ok_mono`, where only the answers on assumptions that hold matter. -/
theorem eval_with_ok_of_holds {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true) {n : Int} {env : Env}
    {e : Expr} {v : Value} (h : eval_with O qa P g n env e = .Ok v) : eval_with O qa' P g n env e = .Ok v :=
  eval_with_mono_k hm _ n (Nat.le_refl _) env e v h

/-- `apply_with_ok_mono`, where only the answers on assumptions that hold matter. -/
theorem apply_with_ok_of_holds {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true) {n : Int} {f : Value}
    {vs : List Value} {v : Value} (h : apply_with O qa P g n f vs = .Ok v) : apply_with O qa' P g n f vs = .Ok v :=
  apply_with_mono (fun _ env e => eval_with_mono_k hm _ _ (Nat.le_refl _) env e) f vs v h

end

/-! ## Evaluation with the oracle's answers is evaluation -/


section
variable {O : Oracle} {P : Program} {g : Bool} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O O.answer P g n f tps tenv vs = call O P g n f tps tenv vs := by
  rw [call_with, call]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with O O.answer P g n f vs = apply O P g n f vs := by
  rw [apply_with.eq_def, apply.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

theorem construct_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O O.answer P g n env c tps vs = construct O P g n env c tps vs := by
  rw [construct_with, construct]
  cases P
  simp only [call_with_answer hpred, Oracle.answer]
  rfl


theorem eval_list_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_list_with O O.answer P g n env es = eval_list O P g n env es
  | [], _, env => by rw [eval_list_with, eval_list]
  | e :: es, H, env => by
    rw [eval_list_with, eval_list, H e (by simp) env,
      eval_list_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_bool_with O O.answer P g n env e = eval_bool O P g n env e := by rw [eval_bool_with, eval_bool, H]

theorem eval_int_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_int_with O O.answer P g n env e = eval_int O P g n env e := by rw [eval_int_with, eval_int, H]

theorem eval_rm_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_rm_with O O.answer P g n env e = eval_rm O P g n env e := by rw [eval_rm_with, eval_rm, H]

theorem eval_string_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_string_with O O.answer P g n env e = eval_string O P g n env e := by rw [eval_string_with, eval_string, H]

theorem eval_set_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_set_with O O.answer P g n env e = eval_set O P g n env e := by rw [eval_set_with, eval_set, H]

theorem eval_bag_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_bag_with O O.answer P g n env e = eval_bag O P g n env e := by rw [eval_bag_with, eval_bag, H]

theorem eval_and_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_and_with O O.answer P g n env es = eval_and O P g n env es
  | [], _, env => by rw [eval_and_with, eval_and]
  | e :: es, H, env => by
    rw [eval_and_with, eval_and, eval_bool_with_answer (H e (by simp)) env,
      eval_and_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_or_with O O.answer P g n env es = eval_or O P g n env es
  | [], _, env => by rw [eval_or_with, eval_or]
  | e :: es, H, env => by
    rw [eval_or_with, eval_or, eval_bool_with_answer (H e (by simp)) env,
      eval_or_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_with_answer : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
      (∀ env, eval_with O O.answer P g n env c = eval O P g n env c)) →
    ∀ env acc, eval_bag_entries_with O O.answer P g n env acc es = eval_bag_entries O P g n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries, hk.1, eval_int_with_answer hk.2]
    simp only [eval_bag_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_answer : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
      (∀ env, eval_with O O.answer P g n env c = eval O P g n env c)) →
    ∀ env acc, eval_map_entries_with O O.answer P g n env acc es = eval_map_entries O P g n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries, hk.1, hk.2]
    simp only [eval_map_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

/-- One step of the induction on the fuel: evaluation at fuel `n` agrees where the oracles agree
up to `n` and evaluation agrees below `n`. -/
theorem eval_with_answer_step (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e) :
    ∀ e env, eval_with O O.answer P g n env e = eval O P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O O.answer P g n env es = eval_list O P g n env es := fun es hes =>
      eval_list_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O O.answer P g n env es = eval_and O P g n env es := fun es hes =>
      eval_and_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O O.answer P g n env es = eval_or O P g n env es := fun es hes =>
      eval_or_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
          (∀ env, eval_with O O.answer P g n env c = eval O P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O O.answer P g n env acc es = eval_bag_entries O P g n env acc es := fun es hes =>
      eval_bag_entries_with_answer es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O O.answer P g n env acc es = eval_map_entries O P g n env acc es := fun es hes =>
      eval_map_entries_with_answer es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O O.answer P g n env e = eval_bool O P g n env e :=
      fun e he => eval_bool_with_answer (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O O.answer P g n env e = eval_int O P g n env e :=
      fun e he => eval_int_with_answer (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O O.answer P g n env e = eval_rm O P g n env e :=
      fun e he => eval_rm_with_answer (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O O.answer P g n env e = eval_string O P g n env e :=
      fun e he => eval_string_with_answer (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O O.answer P g n env e = eval_set O P g n env e :=
      fun e he => eval_set_with_answer (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O O.answer P g n env e = eval_bag O P g n env e :=
      fun e he => eval_bag_with_answer (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e := ih
    cases e <;> simp at hs <;> rw [eval_with, eval] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
        Oracle.answer,
        call_with_answer hpred, apply_with_answer hpred, construct_with_answer hpred]
    all_goals try rfl
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    split <;> first | rfl | (split; rfl; simp only [hpred (by omega)])

end

theorem eval_with_answer_k {O : Oracle} {P : Program} {g : Bool} : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O O.answer P g n env e = eval O P g n env e
  | 0, _, hk => fun env e => eval_with_answer_step (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_answer_step (fun _ =>
    eval_with_answer_k k (n - 1) (by omega)) e env

/-- Evaluation with the oracle's answers is evaluation. -/
@[simp] theorem eval_with_answer {O : Oracle} (P : Program) (g : Bool) (n : Int) (env : Env) (e : Expr) :
    eval_with O O.answer P g n env e = eval O P g n env e :=
  eval_with_answer_k _ n (Nat.le_refl _) env e

theorem eval_with_answer_eq {O : Oracle} : eval_with O O.answer = eval O := by
  funext; simp

@[simp] theorem call_with_answer' {O : Oracle} (P : Program) (g : Bool) (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call_with O O.answer P g n f tps tenv vs = call O P g n f tps tenv vs :=
  call_with_answer (fun _ => eval_with_answer P g _) f tps tenv vs

theorem call_with_answer_eq {O : Oracle} : call_with O O.answer = call O := by
  funext; simp

@[simp] theorem apply_with_answer' {O : Oracle} (P : Program) (g : Bool) (n : Int) (f : Value) (vs : List Value) :
    apply_with O O.answer P g n f vs = apply O P g n f vs :=
  apply_with_answer (fun _ => eval_with_answer P g _) f vs

theorem apply_with_answer_eq {O : Oracle} : apply_with O O.answer = apply O := by
  funext; simp


end Inox.Semantics
