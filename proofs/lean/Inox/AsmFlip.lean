/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Evaluation under answers that keep the assumptions that hold

An evaluation that has a value reads only the assumptions that hold: one that fails would have
stopped it. So where another assignment says of each assumption that holds in `A` that it holds
too, the evaluation has the same value with it (`ok_of_keeps`), whatever it says of the others,
and where it may also say that such an assumption fails, the evaluation has the same value or
gets stuck (`OkTo`, `fevalA_okTo`). The quantifiers don't matter: `fevalA` doesn't decide them.
-/

namespace Inox.FMono
open Inox.Semantics

/-- Where `r` has a value, `r'` has it too, or, with `s`, is stuck. -/
def OkTo {α : Type} (s : Bool) (r r' : Result α) : Prop :=
  ∀ v, r = .Ok v → r' = .Ok v ∨ (s = true ∧ r' = .Stuck)

theorem OkTo.oof {α : Type} {s : Bool} {r' : Result α} : OkTo s .OutOfFuel r' :=
  fun _ h => by cases h

theorem OkTo.stuck {α : Type} {s : Bool} {r' : Result α} : OkTo s .Stuck r' :=
  fun _ h => by cases h

theorem OkTo.refl {α : Type} {s : Bool} (r : Result α) : OkTo s r r := fun _ h => .inl h

theorem OkTo.right_stuck {α : Type} {s : Bool} {r : Result α} (hs : s = true) :
    OkTo s r .Stuck := fun _ _ => .inr ⟨hs, rfl⟩

/-- `B` says of each assumption that holds in `A` that it holds, or, with `s`, that it fails. -/
def AsmOk (s : Bool) (A B : Asm) : Prop :=
  ∀ env p, A.as env p = some true → B.as env p = some true ∨ (s = true ∧ B.as env p = some false)

/-- One step: the results of the first evaluated expression relate by `OkTo`. -/
macro "ok_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact OkTo.oof
  | exact OkTo.stuck
  | (rcases ($h) _ heq with h' | ⟨hs, h'⟩ <;> rw [h'] <;>
      first | exact OkTo.right_stuck hs | (try dsimp only))))

/-- One step on a result that doesn't depend on the assignment. -/
macro "ok_same" : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact OkTo.oof
  | exact OkTo.stuck
  | (try rw [heq]); (try dsimp only)))

section
variable {s : Bool} {A B : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem ok_bool {env : Env} {e : Expr} (h : OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)) :
    OkTo s (feval_boolA A G O P n env e) (feval_boolA B G O P n env e) := by
  rw [feval_boolA, feval_boolA]
  ok_step h
  split <;> exact OkTo.refl _

theorem ok_int {env : Env} {e : Expr} (h : OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)) :
    OkTo s (feval_intA A G O P n env e) (feval_intA B G O P n env e) := by
  rw [feval_intA, feval_intA]
  ok_step h
  split <;> exact OkTo.refl _

theorem ok_rm {env : Env} {e : Expr} (h : OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)) :
    OkTo s (feval_rmA A G O P n env e) (feval_rmA B G O P n env e) := by
  rw [feval_rmA, feval_rmA]
  ok_step h
  split <;> exact OkTo.refl _

theorem ok_string {env : Env} {e : Expr} (h : OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)) :
    OkTo s (feval_stringA A G O P n env e) (feval_stringA B G O P n env e) := by
  rw [feval_stringA, feval_stringA]
  ok_step h
  split <;> exact OkTo.refl _

theorem ok_set {env : Env} {e : Expr} (h : OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)) :
    OkTo s (feval_setA A G O P n env e) (feval_setA B G O P n env e) := by
  rw [feval_setA, feval_setA]
  ok_step h
  split <;> exact OkTo.refl _

theorem ok_bag {env : Env} {e : Expr} (h : OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)) :
    OkTo s (feval_bagA A G O P n env e) (feval_bagA B G O P n env e) := by
  rw [feval_bagA, feval_bagA]
  ok_step h
  split <;> exact OkTo.refl _

theorem ok_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, OkTo s (fevalA A G O P n env a) (fevalA B G O P n env a)) :
    OkTo s (feval_listA A G O P n env es) (feval_listA B G O P n env es) := by
  induction es with
  | nil => rw [feval_listA, feval_listA]; exact OkTo.refl _
  | cons e rest ih =>
    rw [feval_listA, feval_listA]
    ok_step (h e List.mem_cons_self)
    ok_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact OkTo.refl _

theorem ok_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, OkTo s (fevalA A G O P n env a) (fevalA B G O P n env a)) :
    OkTo s (feval_andA A G O P n env es) (feval_andA B G O P n env es) := by
  induction es with
  | nil => rw [feval_andA, feval_andA]; exact OkTo.refl _
  | cons e rest ih =>
    rw [feval_andA, feval_andA]
    ok_step (ok_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact OkTo.refl _

theorem ok_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, OkTo s (fevalA A G O P n env a) (fevalA B G O P n env a)) :
    OkTo s (feval_orA A G O P n env es) (feval_orA B G O P n env es) := by
  induction es with
  | nil => rw [feval_orA, feval_orA]; exact OkTo.refl _
  | cons e rest ih =>
    rw [feval_orA, feval_orA]
    ok_step (ok_bool (h e List.mem_cons_self))
    split
    · exact OkTo.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem ok_bag_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        OkTo s (fevalA A G O P n env k) (fevalA B G O P n env k) ∧
          OkTo s (fevalA A G O P n env c) (fevalA B G O P n env c)) →
      OkTo s (feval_bag_entriesA A G O P n env acc es) (feval_bag_entriesA B G O P n env acc es)
  | [], acc, _ => by rw [feval_bag_entriesA, feval_bag_entriesA]; exact OkTo.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entriesA, feval_bag_entriesA]
    have h1 := h k c List.mem_cons_self
    ok_step h1.1
    ok_step (ok_int h1.2)
    ok_same
    exact ok_bag_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem ok_map_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        OkTo s (fevalA A G O P n env k) (fevalA B G O P n env k) ∧
          OkTo s (fevalA A G O P n env c) (fevalA B G O P n env c)) →
      OkTo s (feval_map_entriesA A G O P n env acc es) (feval_map_entriesA B G O P n env acc es)
  | [], acc, _ => by rw [feval_map_entriesA, feval_map_entriesA]; exact OkTo.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entriesA, feval_map_entriesA]
    have h1 := h k c List.mem_cons_self
    ok_step h1.1
    ok_step h1.2
    ok_same
    exact ok_map_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem ok_assume (hA : AsmOk s A B) {env : Env} {pred : Expr} {r r' : Result Value}
    (h : OkTo s r r') :
    OkTo s (match A.as env pred with
        | some true => r
        | some false => Result.Stuck
        | none => Result.OutOfFuel)
      (match B.as env pred with
        | some true => r'
        | some false => Result.Stuck
        | none => Result.OutOfFuel) := by
  cases h' : A.as env pred with
  | none => exact OkTo.oof
  | some b =>
    cases b
    · exact OkTo.stuck
    · rcases hA _ _ h' with e | ⟨hs, e⟩
      · rw [e]; exact h
      · rw [e]; exact OkTo.right_stuck hs

theorem ok_call_of
    (hpred : 0 < n → ∀ e env, OkTo s (fevalA A G O P (n - 1) env e) (fevalA B G O P (n - 1) env e))
    (f tps tenv vs) : OkTo s (fcallA A G O P n f tps tenv vs) (fcallA B G O P n f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [fcallA, dite_eq_left_of_eq_true (eq_true h0)]; exact OkTo.oof
  cases P with
  | Program fs cs ss is eq _ =>
    rw [fcallA, fcallA, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h0)]
    dsimp only
    split
    · exact OkTo.refl _
    split
    · rename_i fd _
      obtain ⟨g, tparams, params, pts, rt, body⟩ := fd
      dsimp only
      split
      · exact hpred (by omega) _ _
      · exact OkTo.refl _
      · exact OkTo.refl _
    · exact OkTo.refl _
    · exact OkTo.refl _

theorem ok_apply_of
    (hpred : 0 < n → ∀ e env, OkTo s (fevalA A G O P (n - 1) env e) (fevalA B G O P (n - 1) env e))
    (f : Value) (vs : List Value) : OkTo s (fapplyA A G O P n f vs) (fapplyA B G O P n f vs) := by
  unfold fapplyA
  split
  · exact OkTo.refl _
  split
  · by_cases h0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact OkTo.oof
    · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
      split
      · exact hpred (by omega) _ _
      · exact OkTo.refl _
      · exact OkTo.refl _
  · exact OkTo.refl _

set_option hygiene false in
/-- One step of the proof of `fevalA_okTo`: the subexpressions are smaller than `sz`. -/
macro "ok_auto" : tactic => `(tactic| repeat' (first
  | exact OkTo.refl _
  | exact OkTo.oof
  | exact OkTo.stuck
  | ok_step (ih _ (by omega) _)
  | ok_step (ok_bool (ih _ (by omega) _))
  | ok_step (ok_int (ih _ (by omega) _))
  | ok_step (ok_set (ih _ (by omega) _))
  | ok_step (ok_bag (ih _ (by omega) _))
  | ok_step (ok_rm (ih _ (by omega) _))
  | ok_step (ok_string (ih _ (by omega) _))
  | ok_step (ok_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
  | ok_step (ok_bag_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | ok_step (ok_map_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | ok_step (hcall _ _ _ _)
  | ok_step (happ _ _)
  | exact ih _ (by omega) _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact hpred (by omega) _ _
  | exact ok_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact ok_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | rw [fconstructA, fconstructA]
  | exact ok_assume hA (OkTo.refl _)
  | ok_same
  | split))

set_option maxHeartbeats 1000000 in
/-- The step of `fevalA_okTo` at the fuel `n`, given it at `n - 1`. -/
theorem okTo_step (hA : AsmOk s A B)
    (hpred : 0 < n → ∀ e env, OkTo s (fevalA A G O P (n - 1) env e) (fevalA B G O P (n - 1) env e)) :
    ∀ e env, OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e) := by
  have hcall := ok_call_of hpred
  have happ := ok_apply_of hpred
  suffices h : ∀ sz, ∀ e : Expr, sizeOf e < sz → ∀ env,
      OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro sz
  induction sz with
  | zero => intro e hs; omega
  | succ sz ih =>
    intro e hs env
    cases e <;> (simp at hs) <;> rw [fevalA, fevalA] <;> (try refine ok_assume hA ?_) <;> ok_auto

theorem fevalA_okTo_k (hA : AsmOk s A B) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env,
      OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e)
  | 0 => fun _ hn => okTo_step hA (fun h => absurd h (by omega))
  | k + 1 => fun _ hn => okTo_step hA (fun _ => fevalA_okTo_k hA k _ (by omega))

/-- An evaluation that has a value with `A` has it with `B`, or, with `s`, is stuck. -/
theorem fevalA_okTo (hA : AsmOk s A B) (n : Int) (e : Expr) (env : Env) :
    OkTo s (fevalA A G O P n env e) (fevalA B G O P n env e) :=
  fevalA_okTo_k hA _ n (Nat.le_refl _) e env

/-- An evaluation that has a value with `A` has it with an assignment that keeps the assumptions
that hold in `A`. -/
theorem ok_of_keeps (hA : ∀ env p, A.as env p = some true → B.as env p = some true) {n : Int}
    {e : Expr} {env : Env} {v : Value} (h : fevalA A G O P n env e = .Ok v) :
    fevalA B G O P n env e = .Ok v := by
  rcases fevalA_okTo (s := false) (fun env p hp => .inl (hA env p hp)) n e env v h with h | ⟨h, _⟩
  · exact h
  · cases h

/-- An evaluation that has a value with `A` has it, or is stuck, with an assignment that answers
each assumption that holds in `A`. -/
theorem ok_or_stuck (hA : ∀ env p, A.as env p = some true → B.as env p ≠ none) {n : Int}
    {e : Expr} {env : Env} {v : Value} (h : fevalA A G O P n env e = .Ok v) :
    fevalA B G O P n env e = .Ok v ∨ fevalA B G O P n env e = .Stuck := by
  have hA' : AsmOk true A B := fun env p hp => by
    have := hA env p hp
    cases h' : B.as env p with
    | none => exact absurd h' this
    | some b => cases b <;> simp
  rcases fevalA_okTo hA' n e env v h with h | ⟨_, h⟩
  · exact .inl h
  · exact .inr h

end

end Inox.FMono
