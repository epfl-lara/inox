/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The evaluator of the proofs is guarded evaluation

Without a graph, the evaluator of the proofs (`fevalA A`) is the guarded evaluation of the
semantics (`eval_with`) with the answers that the assignment `A` gives to the assumptions of
propositions (`qaOf A`): the two evaluators differ only at the assumption of a proposition, where
the one reads `A` and the other these answers (`feval_eq`).
-/

namespace Inox.FMono
open Inox.Semantics

/-- The answers that an assignment gives to the assumptions of propositions, and `false` to the
other questions. -/
def qaOf (A : Asm) : Question → Bool
  | .assumption_holds _ env p => A.as env p == some true
  | .assumption_fails _ env p => A.as env p == some false
  | _ => false

section
variable {A : Asm} {O : Oracle} {P : Program} {n : Int}

theorem feq_call (hpred : 0 < n → ∀ env e, fevalA A noGraph O P (n - 1) env e = eval_with O (qaOf A) P true (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    fcallA A noGraph O P n f tps tenv vs = call_with O (qaOf A) P true n f tps tenv vs := by
  rw [fcallA, call_with]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]; rfl

theorem feq_apply (hpred : 0 < n → ∀ env e, fevalA A noGraph O P (n - 1) env e = eval_with O (qaOf A) P true (n - 1) env e)
    (f : Value) (vs : List Value) : fapplyA A noGraph O P n f vs = apply_with O (qaOf A) P true n f vs := by
  unfold fapplyA apply_with
  cases f <;> try rfl
  rename_i ps body cenv
  cases cenv
  dsimp only
  by_cases h0 : n ≤ 0
  · simp only [h0, dite_true]
  · simp only [h0, dite_false, hpred (by omega)]; rfl

theorem feq_construct (hcap : ∀ env p, A.as (capture env p) p = A.as env p)
    (hpred : 0 < n → ∀ env e, fevalA A noGraph O P (n - 1) env e = eval_with O (qaOf A) P true (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    fconstructA A noGraph O P n env c tps vs = construct_with O (qaOf A) P true n env c tps vs := by
  rw [fconstructA, construct_with]
  simp only [feq_call hpred]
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
          | none => rfl
          | some inv =>
            dsimp only
            cases call_with O (qaOf A) (Program.Program fs cs ss is eqs ft) true n inv tps (env_types env)
                [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
            | Ok h =>
              cases h with
              | BoolV b => cases b <;> rfl
              | PropV t penv =>
                simp only [qaOf, hcap]
                cases A.as penv t with
                | none => rfl
                | some b => cases b <;> rfl
              | _ => rfl
            | Stuck => rfl
            | OutOfFuel => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
  | Stuck => rfl
  | OutOfFuel => rfl


theorem feq_eval_list : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) →
    ∀ env, feval_listA A noGraph O P n env es = eval_list_with O (qaOf A) P true n env es
  | [], _, env => by rw [feval_listA, eval_list_with]
  | e :: es, H, env => by
    rw [feval_listA, eval_list_with, H e (by simp) env,
      feq_eval_list es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]; rfl

theorem feq_eval_bool {e : Expr} (H : ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) (env : Env) :
    feval_boolA A noGraph O P n env e = eval_bool_with O (qaOf A) P true n env e := by rw [feval_boolA, eval_bool_with, H]; rfl

theorem feq_eval_int {e : Expr} (H : ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) (env : Env) :
    feval_intA A noGraph O P n env e = eval_int_with O (qaOf A) P true n env e := by rw [feval_intA, eval_int_with, H]; rfl

theorem feq_eval_rm {e : Expr} (H : ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) (env : Env) :
    feval_rmA A noGraph O P n env e = eval_rm_with O (qaOf A) P true n env e := by rw [feval_rmA, eval_rm_with, H]; rfl

theorem feq_eval_string {e : Expr} (H : ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) (env : Env) :
    feval_stringA A noGraph O P n env e = eval_string_with O (qaOf A) P true n env e := by rw [feval_stringA, eval_string_with, H]; rfl

theorem feq_eval_set {e : Expr} (H : ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) (env : Env) :
    feval_setA A noGraph O P n env e = eval_set_with O (qaOf A) P true n env e := by rw [feval_setA, eval_set_with, H]; rfl

theorem feq_eval_bag {e : Expr} (H : ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) (env : Env) :
    feval_bagA A noGraph O P n env e = eval_bag_with O (qaOf A) P true n env e := by rw [feval_bagA, eval_bag_with, H]; rfl

theorem feq_eval_and : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) →
    ∀ env, feval_andA A noGraph O P n env es = eval_and_with O (qaOf A) P true n env es
  | [], _, env => by rw [feval_andA, eval_and_with]
  | e :: es, H, env => by
    rw [feval_andA, eval_and_with, feq_eval_bool (H e (by simp)) env,
      feq_eval_and es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]; rfl

theorem feq_eval_or : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e) →
    ∀ env, feval_orA A noGraph O P n env es = eval_or_with O (qaOf A) P true n env es
  | [], _, env => by rw [feval_orA, eval_or_with]
  | e :: es, H, env => by
    rw [feval_orA, eval_or_with, feq_eval_bool (H e (by simp)) env,
      feq_eval_or es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]; rfl

theorem feq_eval_bag_entries : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, fevalA A noGraph O P n env k = eval_with O (qaOf A) P true n env k) ∧
      (∀ env, fevalA A noGraph O P n env c = eval_with O (qaOf A) P true n env c)) →
    ∀ env acc, feval_bag_entriesA A noGraph O P n env acc es = eval_bag_entries_with O (qaOf A) P true n env acc es
  | [], _, env, acc => by rw [feval_bag_entriesA, eval_bag_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [feval_bag_entriesA, eval_bag_entries_with, hk.1, feq_eval_int hk.2]
    simp only [feq_eval_bag_entries es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]; rfl

theorem feq_eval_map_entries : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, fevalA A noGraph O P n env k = eval_with O (qaOf A) P true n env k) ∧
      (∀ env, fevalA A noGraph O P n env c = eval_with O (qaOf A) P true n env c)) →
    ∀ env acc, feval_map_entriesA A noGraph O P n env acc es = eval_map_entries_with O (qaOf A) P true n env acc es
  | [], _, env, acc => by rw [feval_map_entriesA, eval_map_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [feval_map_entriesA, eval_map_entries_with, hk.1, hk.2]
    simp only [feq_eval_map_entries es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]; rfl

/-- One step of the induction on the fuel: evaluation at fuel `n` agrees where the oracles agree
up to `n` and evaluation agrees below `n`. -/
theorem feq_eval_step (hcap : ∀ env p, A.as (capture env p) p = A.as env p)
    (hpred : 0 < n → ∀ env e, fevalA A noGraph O P (n - 1) env e = eval_with O (qaOf A) P true (n - 1) env e) :
    ∀ e env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        feval_listA A noGraph O P n env es = eval_list_with O (qaOf A) P true n env es := fun es hes =>
      feq_eval_list es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        feval_andA A noGraph O P n env es = eval_and_with O (qaOf A) P true n env es := fun es hes =>
      feq_eval_and es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        feval_orA A noGraph O P n env es = eval_or_with O (qaOf A) P true n env es := fun es hes =>
      feq_eval_or es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, fevalA A noGraph O P n env k = eval_with O (qaOf A) P true n env k) ∧
          (∀ env, fevalA A noGraph O P n env c = eval_with O (qaOf A) P true n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        feval_bag_entriesA A noGraph O P n env acc es = eval_bag_entries_with O (qaOf A) P true n env acc es := fun es hes =>
      feq_eval_bag_entries es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        feval_map_entriesA A noGraph O P n env acc es = eval_map_entries_with O (qaOf A) P true n env acc es := fun es hes =>
      feq_eval_map_entries es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, feval_boolA A noGraph O P n env e = eval_bool_with O (qaOf A) P true n env e :=
      fun e he => feq_eval_bool (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, feval_intA A noGraph O P n env e = eval_int_with O (qaOf A) P true n env e :=
      fun e he => feq_eval_int (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, feval_rmA A noGraph O P n env e = eval_rm_with O (qaOf A) P true n env e :=
      fun e he => feq_eval_rm (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        feval_stringA A noGraph O P n env e = eval_string_with O (qaOf A) P true n env e :=
      fun e he => feq_eval_string (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, feval_setA A noGraph O P n env e = eval_set_with O (qaOf A) P true n env e :=
      fun e he => feq_eval_set (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, feval_bagA A noGraph O P n env e = eval_bag_with O (qaOf A) P true n env e :=
      fun e he => feq_eval_bag (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e := ih
    cases e <;> simp at hs <;> rw [fevalA, eval_with] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
                feq_call hpred, feq_apply hpred, feq_construct hcap hpred]
    case PropAssume p b =>
      simp only [qaOf, hcap]
      cases A.as env p with
      | none => rfl
      | some c => cases c <;> rfl
    case UninterpretedCall f tps args =>
      -- an uninterpreted call evaluates the body of its interpretation below the fuel
      cases eval_list_with O (qaOf A) P true n env args <;> try rfl
      by_cases h0 : n ≤ 0
      · simp only [h0, dite_true]
      · simp only [h0, dite_false, hpred (by omega)]; rfl
    all_goals rfl

end


theorem feq_eval_k {A : Asm} {O : Oracle} {P : Program}
    (hcap : ∀ env p, A.as (capture env p) p = A.as env p) : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e
  | 0, _, hk => fun env e => feq_eval_step hcap (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => feq_eval_step hcap (fun _ =>
    feq_eval_k hcap k (n - 1) (by omega)) e env

/-- Without a graph, the evaluator of the proofs is guarded evaluation with the answers of its
assignment to the assumptions of propositions, where these read only what they capture. -/
theorem feval_eq {A : Asm} {O : Oracle} {P : Program}
    (hcap : ∀ env p, A.as (capture env p) p = A.as env p) (n : Int) (env : Env) (e : Expr) :
    fevalA A noGraph O P n env e = eval_with O (qaOf A) P true n env e :=
  feq_eval_k hcap _ n (Nat.le_refl _) env e

/-- The evaluator of the proofs is guarded evaluation with the answers of the truth of
assumptions. -/
theorem feval_eq_asmC (O : Oracle) (P : Program) (n : Int) (env : Env) (e : Expr) :
    feval noGraph O P n env e = eval_with O (qaOf (asmC noGraph O P)) P true n env e :=
  feval_eq (asmD_as_capture _) n env e

end Inox.FMono
