/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FMono

/-!
# The values of `feval` without a graph are values of `eval`

The evaluator of the proofs (`Inox/FEval.lean`) is that of the semantics but for the calls that
a graph answers and for the assumptions of propositions, which it only goes through where
`ftruthA A` says the proposition holds. So, without a graph, a value of `fevalA` is the value of
the evaluation of the semantics with the same fuel, with any answers `qa` that say these
propositions hold where its evaluation is guarded (`feval_sound_with`, `GuardOk`), and so the
value of unguarded `eval`, which goes through every assumption (`feval_sound`).
-/

namespace Inox.FMono
open Inox.Semantics

/-- `r'` is `r` where `r` is a value. -/
def Sub {α : Type} (r r' : Result α) : Prop := ∀ v, r = .Ok v → r' = .Ok v

theorem Sub.refl {α : Type} (r : Result α) : Sub r r := fun _ h => h

theorem Sub.stuck {α : Type} (r : Result α) : Sub .Stuck r := fun _ h => nomatch h

theorem Sub.oof {α : Type} (r : Result α) : Sub .OutOfFuel r := fun _ h => nomatch h

/-- The answers `qa` say that a proposition holds where `ftruthA A` says it does: guarded
evaluation with these answers goes through the assumptions that `fevalA A` goes through. -/
def GuardOk (A : Asm) (O : Oracle) (qa : Question → Bool) (P : Program) : Prop :=
  ∀ m env p, ftruthA A noGraph O P m env p = .Ok true →
    qa (.assumption_holds P (capture env p) p) = true

/-- `GuardOk` for the propositions that an evaluation with fuel `n` of an expression of size
below `S` goes through: those below that size at that fuel, and all of them below that fuel. -/
def GuardBelow (A : Asm) (O : Oracle) (qa : Question → Bool) (P : Program) (n : Int) (S : Nat) :
    Prop :=
  ∀ m env p, ((0 < n ∧ m < n) ∨ (m = n ∧ sizeOf p < S)) → ftruthA A noGraph O P m env p = .Ok true →
    qa (.assumption_holds P (capture env p) p) = true

macro "sub_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact Sub.stuck _
  | exact Sub.oof _
  | (rw [$h _ heq]; dsimp only)))

section
variable {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int}

local notation "F" => fevalA A noGraph O P n

theorem sub_bool {env : Env} {e : Expr} (h : Sub (F env e) (eval_with O qa P g n env e)) :
    Sub (feval_boolA A noGraph O P n env e) (eval_bool_with O qa P g n env e) := by
  rw [feval_boolA, eval_bool_with]; sub_step h; exact Sub.refl _

theorem sub_set {env : Env} {e : Expr} (h : Sub (F env e) (eval_with O qa P g n env e)) :
    Sub (feval_setA A noGraph O P n env e) (eval_set_with O qa P g n env e) := by
  rw [feval_setA, eval_set_with]; sub_step h; exact Sub.refl _

theorem sub_int {env : Env} {e : Expr} (h : Sub (F env e) (eval_with O qa P g n env e)) :
    Sub (feval_intA A noGraph O P n env e) (eval_int_with O qa P g n env e) := by
  rw [feval_intA, eval_int_with]; sub_step h; exact Sub.refl _

theorem sub_rm {env : Env} {e : Expr} (h : Sub (F env e) (eval_with O qa P g n env e)) :
    Sub (feval_rmA A noGraph O P n env e) (eval_rm_with O qa P g n env e) := by
  rw [feval_rmA, eval_rm_with]; sub_step h; exact Sub.refl _

theorem sub_string {env : Env} {e : Expr} (h : Sub (F env e) (eval_with O qa P g n env e)) :
    Sub (feval_stringA A noGraph O P n env e) (eval_string_with O qa P g n env e) := by
  rw [feval_stringA, eval_string_with]; sub_step h; exact Sub.refl _

theorem sub_bag {env : Env} {e : Expr} (h : Sub (F env e) (eval_with O qa P g n env e)) :
    Sub (feval_bagA A noGraph O P n env e) (eval_bag_with O qa P g n env e) := by
  rw [feval_bagA, eval_bag_with]; sub_step h; exact Sub.refl _

theorem sub_list {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (F env a) (eval_with O qa P g n env a)) :
    Sub (feval_listA A noGraph O P n env es) (eval_list_with O qa P g n env es) := by
  induction es with
  | nil => rw [feval_listA, eval_list_with]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_listA, eval_list_with]
    sub_step (h e List.mem_cons_self)
    sub_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sub.refl _

theorem sub_and {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (F env a) (eval_with O qa P g n env a)) :
    Sub (feval_andA A noGraph O P n env es) (eval_and_with O qa P g n env es) := by
  induction es with
  | nil => rw [feval_andA, eval_and_with]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_andA, eval_and_with]
    sub_step (sub_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sub.refl _

theorem sub_or {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (F env a) (eval_with O qa P g n env a)) :
    Sub (feval_orA A noGraph O P n env es) (eval_or_with O qa P g n env es) := by
  induction es with
  | nil => rw [feval_orA, eval_or_with]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_orA, eval_or_with]
    sub_step (sub_bool (h e List.mem_cons_self))
    split
    · exact Sub.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem sub_bag_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (F env k) (eval_with O qa P g n env k) ∧ Sub (F env c) (eval_with O qa P g n env c)) →
      Sub (feval_bag_entriesA A noGraph O P n env acc es) (eval_bag_entries_with O qa P g n env acc es)
  | [], acc, _ => by rw [feval_bag_entriesA, eval_bag_entries_with]; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entriesA, eval_bag_entries_with]
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step (sub_int h1.2)
    sub_step (Sub.refl _)
    exact sub_bag_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem sub_map_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (F env k) (eval_with O qa P g n env k) ∧ Sub (F env c) (eval_with O qa P g n env c)) →
      Sub (feval_map_entriesA A noGraph O P n env acc es) (eval_map_entries_with O qa P g n env acc es)
  | [], acc, _ => by rw [feval_map_entriesA, eval_map_entries_with]; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entriesA, eval_map_entries_with]
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step h1.2
    sub_step (Sub.refl _)
    exact sub_map_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem sub_call_of (hpred : 0 < n → ∀ e env,
      Sub (fevalA A noGraph O P (n - 1) env e) (eval_with O qa P g (n - 1) env e))
    (f tps tenv vs) : Sub (fcallA A noGraph O P n f tps tenv vs) (call_with O qa P g n f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [fcallA, dite_eq_left_of_eq_true (eq_true h0)]; exact Sub.oof _
  cases P with
  | Program fs cs ss is eq _ =>
    rw [fcallA, call_with, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h0)]
    dsimp only
    cases hl : lookup_fun fs f with
    | Ok fd =>
      obtain ⟨g, tparams, params, pts, rt, body⟩ := fd
      dsimp only
      cases hb : bind_all params vs with
      | Ok bs => exact hpred (by omega) _ _
      | Stuck => exact Sub.stuck _
      | OutOfFuel => exact Sub.oof _
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _

theorem sub_apply_of (hpred : 0 < n → ∀ e env,
      Sub (fevalA A noGraph O P (n - 1) env e) (eval_with O qa P g (n - 1) env e))
    (f : Value) (vs : List Value) : Sub (fapplyA A noGraph O P n f vs) (apply_with O qa P g n f vs) := by
  unfold fapplyA apply_with
  cases f <;> try exact Sub.stuck _
  rename_i ps body cenv
  cases cenv
  dsimp only
  by_cases h0 : n ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Sub.oof _
  · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h0)]
    cases bind_all (param_ids ps) vs with
    | Ok bs => exact hpred (by omega) _ _
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _

set_option hygiene false in
/-- One step of the proof of `feval_sound`: the subexpressions are smaller than `s`. -/
macro "sub_auto" : tactic => `(tactic| repeat' (first
  | exact Sub.refl _
  | exact Sub.stuck _
  | exact Sub.oof _
  | exact ih _ (by omega) _
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact sub_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact sub_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | sub_step (ih _ (by omega) _)
  | sub_step (sub_bool (ih _ (by omega) _))
  | sub_step (sub_int (ih _ (by omega) _))
  | sub_step (sub_set (ih _ (by omega) _))
  | sub_step (sub_bag (ih _ (by omega) _))
  | sub_step (sub_rm (ih _ (by omega) _))
  | sub_step (sub_string (ih _ (by omega) _))
  | sub_step (sub_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
  | sub_step (sub_bag_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | sub_step (sub_map_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | sub_step (hpred (by omega) _ _)
  | sub_step (hcall _ _ _ _)
  | sub_step (happ _ _)
  | rw [fconstructA, construct_with]
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
theorem feval_sound_step {S : Nat} (hG : g = true → GuardBelow A O qa P n S)
    (hpred : 0 < n → ∀ e env, Sub (fevalA A noGraph O P (n - 1) env e) (eval_with O qa P g (n - 1) env e)) :
    ∀ e, sizeOf e ≤ S → ∀ env, Sub (F env e) (eval_with O qa P g n env e) := by
  have hcall := sub_call_of hpred
  have happ := sub_apply_of hpred
  suffices h : ∀ s, s ≤ S + 1 → ∀ e : Expr, sizeOf e < s → ∀ env,
      Sub (F env e) (eval_with O qa P g n env e) from
    fun e he => h _ (by omega) e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro _ e hs; omega
  | succ s ih =>
    intro hsS e hs env
    replace ih := ih (by omega)
    cases e <;> (try simp at hs) <;> rw [fevalA, eval_with]
    case PropAssume p b =>
      split
      · next c hc =>
        split
        · next hct =>
          subst hct
          split
          · next hg =>
            rw [dite_eq_left (hG hg _ _ _ (Or.inr ⟨rfl, by omega⟩) hc)]
            exact ih _ (by omega) _
          · exact ih _ (by omega) _
        · exact Sub.stuck _
      · exact Sub.stuck _
      · exact Sub.oof _
    all_goals sub_auto

end

theorem GuardBelow.down {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int}
    {S S' : Nat} (h : GuardBelow A O qa P n S) (hn : 0 < n) :
    GuardBelow A O qa P (n - 1) S' :=
  fun m env p hm => h m env p (Or.inl (by omega))

theorem feval_sound_below_k {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ S, (g = true → GuardBelow A O qa P n S) → ∀ e,
      sizeOf e ≤ S → ∀ env, Sub (fevalA A noGraph O P n env e) (eval_with O qa P g n env e)
  | 0 => fun _ hn _ hG => feval_sound_step hG fun h => absurd h (by omega)
  | k + 1 => fun _ hn _ hG => feval_sound_step hG fun h e =>
    feval_sound_below_k k _ (by omega) (sizeOf e) (fun hg => (hG hg).down h) e (Nat.le_refl _)

/-- Without a graph, a value of the evaluator of the proofs is the value of the evaluator of the
semantics with answers that say the assumptions that it goes through hold: those of `e` and those
below its fuel. -/
theorem feval_sound_below {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool}
    {n : Int} {env : Env} {e : Expr} (hG : g = true → GuardBelow A O qa P n (sizeOf e))
    {v : Value} (h : fevalA A noGraph O P n env e = .Ok v) : eval_with O qa P g n env e = .Ok v :=
  feval_sound_below_k _ n (Nat.le_refl _) _ hG e (Nat.le_refl _) env v h

/-- Without a graph, a value of the evaluator of the proofs is the value of the evaluator of the
semantics with answers that say the assumptions it goes through hold, guarded or not. -/
theorem feval_sound_with {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool}
    (hG : g = true → GuardOk A O qa P) {n : Int} {env : Env} {e : Expr}
    {v : Value} (h : fevalA A noGraph O P n env e = .Ok v) : eval_with O qa P g n env e = .Ok v :=
  feval_sound_below (fun hg m env p _ => hG hg m env p) h

theorem fcall_sound_with {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool}
    (hG : g = true → GuardOk A O qa P) {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (h : fcallA A noGraph O P n f tps tenv vs = .Ok v) : call_with O qa P g n f tps tenv vs = .Ok v :=
  sub_call_of (fun _ _ _ _ h => feval_sound_with hG h) f tps tenv vs v h

theorem fapply_sound_with {A : Asm} {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool}
    (hG : g = true → GuardOk A O qa P) {n : Int} {f : Value}
    {vs : List Value} {v : Value} (h : fapplyA A noGraph O P n f vs = .Ok v) :
    apply_with O qa P g n f vs = .Ok v :=
  sub_apply_of (fun _ _ _ _ h => feval_sound_with hG h) f vs v h

/-- Without a graph, a value of the evaluator of the proofs is the value of unguarded evaluation
of the semantics: that of an evaluation in which the assumed propositions hold. -/
theorem feval_sound {A : Asm} {O : Oracle} {P : Program} {n : Int} {env : Env} {e : Expr}
    {v : Value} (h : fevalA A noGraph O P n env e = .Ok v) : eval O P false n env e = .Ok v := by
  have := feval_sound_with (qa := O.answer) (g := false) (fun h => nomatch h) h
  rwa [eval_with_answer] at this

theorem fcall_sound {A : Asm} {O : Oracle} {P : Program} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (h : fcallA A noGraph O P n f tps tenv vs = .Ok v) : call O P false n f tps tenv vs = .Ok v := by
  have := fcall_sound_with (qa := O.answer) (g := false) (fun h => nomatch h) h
  rwa [call_with_answer'] at this

theorem fapply_sound {A : Asm} {O : Oracle} {P : Program} {n : Int} {f : Value}
    {vs : List Value} {v : Value} (h : fapplyA A noGraph O P n f vs = .Ok v) :
    apply O P false n f vs = .Ok v := by
  have := fapply_sound_with (qa := O.answer) (g := false) (fun h => nomatch h) h
  rwa [apply_with_answer'] at this

end Inox.FMono
