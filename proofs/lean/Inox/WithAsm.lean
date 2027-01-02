/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FSound
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Guarded evaluation is `fevalA`

The evaluator of the oracle's questions (`eval_with O qa`) reads the assumptions of propositions
from the answers `qa`. It is the evaluator of the proofs without a graph, with the assignment that
reads them so (`asmW`), so what holds of `fevalA` for each assignment holds of it.
-/

namespace Inox.FMono
open Inox.Semantics

noncomputable section
open Classical

/-- The assignment that the answers `qa` give to the assumptions of propositions, which leaves the
quantifiers undecided: evaluation doesn't read these. -/
def asmW (qa : Question → Bool) (P : Program) : Asm where
  fa := fun _ _ _ => none
  as := fun env p =>
    if qa (.assumption_holds P (capture env p) p) = true then some true
    else if qa (.assumption_fails P (capture env p) p) = true then some false
    else none

end

section
variable {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}

local notation "F" => fevalA (asmW qa P) noGraph O P n
local notation "W" => eval_with O qa P true n

theorem eq_list {env : Env} {es : List Expr} (h : ∀ a ∈ es, F env a = W env a) :
    feval_listA (asmW qa P) noGraph O P n env es = eval_list_with O qa P true n env es := by
  induction es with
  | nil => rw [feval_listA, eval_list_with]
  | cons e rest ih =>
    rw [feval_listA, eval_list_with, h e List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl

theorem eq_and {env : Env} {es : List Expr} (h : ∀ a ∈ es, F env a = W env a) :
    feval_andA (asmW qa P) noGraph O P n env es = eval_and_with O qa P true n env es := by
  induction es with
  | nil => rw [feval_andA, eval_and_with]
  | cons e rest ih =>
    rw [feval_andA, eval_and_with, feval_boolA, eval_bool_with, h e List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl

theorem eq_or {env : Env} {es : List Expr} (h : ∀ a ∈ es, F env a = W env a) :
    feval_orA (asmW qa P) noGraph O P n env es = eval_or_with O qa P true n env es := by
  induction es with
  | nil => rw [feval_orA, eval_or_with]
  | cons e rest ih =>
    rw [feval_orA, eval_or_with, feval_boolA, eval_bool_with, h e List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl

theorem eq_bag_entries {env : Env} : ∀ {es : List ExprPair} (acc : List BagEntry),
    (∀ k c, ExprPair.ExprPair k c ∈ es → F env k = W env k ∧ F env c = W env c) →
    feval_bag_entriesA (asmW qa P) noGraph O P n env acc es =
      eval_bag_entries_with O qa P true n env acc es
  | [], acc, _ => by rw [feval_bag_entriesA, eval_bag_entries_with]
  | .ExprPair k c :: rest, acc, h => by
    have h1 := h k c List.mem_cons_self
    have ih := fun acc => eq_bag_entries (env := env) (es := rest) acc fun k c hm =>
      h k c (List.mem_cons_of_mem _ hm)
    simp only [feval_bag_entriesA, eval_bag_entries_with, feval_intA, eval_int_with, h1.1, h1.2, ih]
    rfl

theorem eq_map_entries {env : Env} : ∀ {es : List ExprPair} (acc : List MapEntry),
    (∀ k c, ExprPair.ExprPair k c ∈ es → F env k = W env k ∧ F env c = W env c) →
    feval_map_entriesA (asmW qa P) noGraph O P n env acc es =
      eval_map_entries_with O qa P true n env acc es
  | [], acc, _ => by rw [feval_map_entriesA, eval_map_entries_with]
  | .ExprPair k c :: rest, acc, h => by
    have h1 := h k c List.mem_cons_self
    have ih := fun acc => eq_map_entries (env := env) (es := rest) acc fun k c hm =>
      h k c (List.mem_cons_of_mem _ hm)
    simp only [feval_map_entriesA, eval_map_entries_with, h1.1, h1.2, ih]
    rfl

theorem asmW_branch {α : Type} (qa : Question → Bool) (P : Program) (penv : Env) (t : Expr)
    (x : Result α) :
    (match (asmW qa P).as penv t with
      | some true => x
      | some false => Result.Stuck
      | none => Result.OutOfFuel) =
    (if _h : true = true then
      (if _h : qa (.assumption_holds P (capture penv t) t) = true then x
      else if _h : qa (.assumption_fails P (capture penv t) t) = true then Result.Stuck
      else Result.OutOfFuel)
    else x) := by
  simp only [asmW, dite_true]
  cases qa (.assumption_holds P (capture penv t) t) <;>
    cases qa (.assumption_fails P (capture penv t) t) <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem feval_with_step
    (hpred : 0 < n → ∀ env e,
      fevalA (asmW qa P) noGraph O P (n - 1) env e = eval_with O qa P true (n - 1) env e) :
    ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, F env e = W env e := by
  have hcall : ∀ f tps tenv vs, fcallA (asmW qa P) noGraph O P n f tps tenv vs =
      call_with O qa P true n f tps tenv vs := by
    intro f tps tenv vs
    unfold fcallA call_with
    by_cases h0 : n ≤ 0
    · simp only [h0, dite_true]
    · simp only [h0, dite_false, hpred (by omega)]
      rfl
  have happ : ∀ f vs, fapplyA (asmW qa P) noGraph O P n f vs = apply_with O qa P true n f vs := by
    intro f vs
    unfold fapplyA apply_with
    by_cases h0 : n ≤ 0
    · simp only [h0, dite_true]
      rfl
    · simp only [h0, dite_false, hpred (by omega)]
      rfl
  have hcon : ∀ env c tps vs, fconstructA (asmW qa P) noGraph O P n env c tps vs =
      construct_with O qa P true n env c tps vs := by
    intro env c tps vs
    unfold fconstructA construct_with
    cases P with
    | Program fs cs ss is eq ft =>
    simp only [hcall]
    cases lookup_ctor cs c with
    | Ok k =>
      obtain ⟨_, s, _⟩ := k
      dsimp only
      cases lookup_sort ss s with
      | Ok srt =>
        obtain ⟨_, _, inv, _⟩ := srt
        cases inv with
        | none => rfl
        | some f =>
          dsimp only
          cases call_with O qa (.Program fs cs ss is eq ft) true n f tps (env_types env) _ with
          | Ok holds =>
            dsimp only
            cases holds <;> try (first | rfl | (rename_i b; cases b <;> rfl))
            rename_i t penv
            exact asmW_branch qa _ penv t _
          | _ => rfl
      | _ => rfl
    | _ => rfl
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hl : ∀ env (es : List Expr), sizeOf es < s → feval_listA (asmW qa P) noGraph O P n env es =
        eval_list_with O qa P true n env es := fun env es h =>
      eq_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
    have ha : ∀ env (es : List Expr), sizeOf es < s → feval_andA (asmW qa P) noGraph O P n env es =
        eval_and_with O qa P true n env es := fun env es h =>
      eq_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
    have ho : ∀ env (es : List Expr), sizeOf es < s → feval_orA (asmW qa P) noGraph O P n env es =
        eval_or_with O qa P true n env es := fun env es h =>
      eq_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
    have hbe : ∀ env acc (es : List ExprPair), sizeOf es < s →
        feval_bag_entriesA (asmW qa P) noGraph O P n env acc es =
          eval_bag_entries_with O qa P true n env acc es := fun env acc es h =>
      eq_bag_entries acc fun k c hm => by
        have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
        exact ⟨ih k (by omega) _, ih c (by omega) _⟩
    have hme : ∀ env acc (es : List ExprPair), sizeOf es < s →
        feval_map_entriesA (asmW qa P) noGraph O P n env acc es =
          eval_map_entries_with O qa P true n env acc es := fun env acc es h =>
      eq_map_entries acc fun k c hm => by
        have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
        exact ⟨ih k (by omega) _, ih c (by omega) _⟩
    by_cases h0 : n ≤ 0
    all_goals (try have hp := hpred (by omega))
    all_goals
      cases e <;> simp at hs <;> rw [fevalA, eval_with] <;>
        try first
          | (simp (disch := omega) only [ih, hl, ha, ho, hbe, hme, hcall, happ, hcon, feval_boolA,
              eval_bool_with, feval_intA, eval_int_with, feval_setA, eval_set_with, feval_bagA,
              eval_bag_with, feval_rmA, eval_rm_with, feval_stringA, eval_string_with]; done)
          | (simp (disch := omega) only [ih, hl, ha, ho, hbe, hme, hcall, happ, hcon, feval_boolA,
              eval_bool_with, feval_intA, eval_int_with, feval_setA, eval_set_with, feval_bagA,
              eval_bag_with, feval_rmA, eval_rm_with, feval_stringA, eval_string_with]; rfl)
    case pos.PropAssume | neg.PropAssume =>
      rename_i p b
      rw [ih b (by omega)]
      simp only [asmW]
      by_cases h1 : qa (.assumption_holds P (capture env p) p) = true
      · simp [h1]
      · by_cases h2 : qa (.assumption_fails P (capture env p) p) = true <;> simp [h1, h2]
    case pos.UninterpretedCall =>
      rw [hl _ _ (by omega)]
      simp only [h0, dite_true]
      rfl
    case neg.UninterpretedCall =>
      rw [hl _ _ (by omega)]
      cases P
      simp only [h0, dite_false, hp]
      rfl

theorem feval_with_k : ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ env e,
    fevalA (asmW qa P) noGraph O P n env e = eval_with O qa P true n env e
  | 0 => fun _ hn env e => feval_with_step (fun h => absurd h (by omega)) _ e (Nat.lt_succ_self _) env
  | k + 1 => fun _ hn env e => feval_with_step (fun _ => feval_with_k k _ (by omega)) _ e
      (Nat.lt_succ_self _) env

/-- Guarded evaluation with the answers `qa` is `fevalA` with the assignment that reads the
assumptions of propositions from these answers. -/
theorem feval_with (env : Env) (e : Expr) :
    fevalA (asmW qa P) noGraph O P n env e = eval_with O qa P true n env e :=
  feval_with_k _ n (Nat.le_refl _) env e

end

end Inox.FMono
