/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval
import Inox.MonoAll

/-!
# Fuel monotonicity of `feval`

The proof of `Inox/MonoAll.lean`, for `feval G` (`Inox/FEval.lean`): with more fuel, an
expression has the same result unless it ran out of fuel (`feval_mono_all`). A call that `G`
answers has a result that doesn't depend on the fuel, and a quantifier is evaluated at its
instances with the same fuel (`le_forallOf`).
-/

namespace Inox.FMono
open Inox.Semantics
open Inox.Bridge (Le Le.ok Le.stuck Le.refl)

/-- A graph answers the calls of some functions: `G f = some g` gives the result `g vs` to the
calls of `f` to the values `vs`. -/
abbrev _root_.Inox.Semantics.Graph := Id → Option (List Value → Result Value)

section
variable {G : Graph} {O : Oracle} {P : Program} {n m : Int}

theorem le_bool {env : Env} {e : Expr} (h : Le (feval G O P n env e) (feval G O P m env e)) :
    Le (feval_bool G O P n env e) (feval_bool G O P m env e) := by
  rw [feval_bool, feval_bool]
  le_step h
  exact Le.refl _

theorem le_set {env : Env} {e : Expr} (h : Le (feval G O P n env e) (feval G O P m env e)) :
    Le (feval_set G O P n env e) (feval_set G O P m env e) := by
  rw [feval_set, feval_set]
  le_step h
  exact Le.refl _

theorem le_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (feval G O P n env a) (feval G O P m env a)) :
    Le (feval_list G O P n env es) (feval_list G O P m env es) := by
  induction es with
  | nil => rw [feval_list, feval_list]; exact Le.refl _
  | cons e rest ih =>
    rw [feval_list, feval_list]
    le_step (h e List.mem_cons_self)
    le_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Le.refl _

theorem le_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (feval G O P n env a) (feval G O P m env a)) :
    Le (feval_and G O P n env es) (feval_and G O P m env es) := by
  induction es with
  | nil => rw [feval_and, feval_and]; exact Le.refl _
  | cons e rest ih =>
    rw [feval_and, feval_and]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (feval G O P n env a) (feval G O P m env a)) :
    Le (feval_or G O P n env es) (feval_or G O P m env es) := by
  induction es with
  | nil => rw [feval_or, feval_or]; exact Le.refl _
  | cons e rest ih =>
    rw [feval_or, feval_or]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem call_zero (h : n ≤ 0) (f tps tenv vs) :
    Le (fcall G O P n f tps tenv vs) (fcall G O P m f tps tenv vs) := by
  rw [fcall, dite_eq_left_of_eq_true (eq_true h)]; exact Or.inl rfl

theorem le_int {env : Env} {e : Expr} (h : Le (feval G O P n env e) (feval G O P m env e)) :
    Le (feval_int G O P n env e) (feval_int G O P m env e) := by
  rw [feval_int, feval_int]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (feval G O P n env e) (feval G O P m env e)) :
    Le (feval_rm G O P n env e) (feval_rm G O P m env e) := by
  rw [feval_rm, feval_rm]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (feval G O P n env e) (feval G O P m env e)) :
    Le (feval_string G O P n env e) (feval_string G O P m env e) := by
  rw [feval_string, feval_string]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (feval G O P n env e) (feval G O P m env e)) :
    Le (feval_bag G O P n env e) (feval_bag G O P m env e) := by
  rw [feval_bag, feval_bag]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (feval G O P n env a) (feval G O P m env a)) →
      Le (feval_list G O P n env es) (feval_list G O P m env es) :=
  fun h => le_list h

theorem le_bag_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (feval G O P n env k) (feval G O P m env k) ∧
          Le (feval G O P n env c) (feval G O P m env c)) →
      Le (feval_bag_entries G O P n env acc es) (feval_bag_entries G O P m env acc es)
  | [], acc, _ => by rw [feval_bag_entries, feval_bag_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entries, feval_bag_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    split
    · exact le_bag_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)
    · exact Le.refl _
    · exact Le.refl _

theorem le_map_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (feval G O P n env k) (feval G O P m env k) ∧
          Le (feval G O P n env c) (feval G O P m env c)) →
      Le (feval_map_entries G O P n env acc es) (feval_map_entries G O P m env acc es)
  | [], acc, _ => by rw [feval_map_entries, feval_map_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entries, feval_map_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    split
    · exact le_map_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)
    · exact Le.refl _
    · exact Le.refl _

theorem le_instance {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ env', Le (feval G O P n env' body) (feval G O P m env' body)) (vs : List Value) :
    Le (finstance G O P n env ps vs body) (finstance G O P m env ps vs body) := by
  cases env
  simp only [finstance]
  split
  · exact h _
  · exact Le.refl _
  · exact Le.refl _

theorem le_finstance {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ env', Le (feval G O P n env' body) (feval G O P m env' body)) (vs : List Value) :
    Le (finstance G O P n env ps vs body) (finstance G O P m env ps vs body) := by
  cases env
  rw [finstance, finstance]
  split
  · exact h _
  · exact Le.refl _
  · exact Le.refl _

open Classical in
/-- The result of a quantifier, as `Oracle.Sound.forall_result` states it, of the typing `pht`
of the instances and of the results `i` of the instances. -/
noncomputable def forallOf (pht : List Value → Bool) (i : List Value → Result Value) :
    Result Value :=
  if _h : decide (∃ vs, (pht vs && decide (i vs = .Ok (.BoolV false))) = true) = true then
    .Ok (.BoolV false)
  else if _h : decide (∃ vs, (pht vs && decide (i vs = .OutOfFuel)) = true) = true then
    .OutOfFuel
  else if _h : decide (∀ vs, (!pht vs || decide (i vs = .Ok (.BoolV true))) = true) = true then
    .Ok (.BoolV true)
  else .Stuck

theorem le_forallOf (pht : List Value → Bool) {i i' : List Value → Result Value}
    (hi : ∀ vs, Le (i vs) (i' vs)) : Le (forallOf pht i) (forallOf pht i') := by
  unfold forallOf
  split
  · next hA =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hA
    obtain ⟨vs, h1, h2⟩ := hA
    split
    · exact Le.refl _
    · next hA' =>
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hA'
      exact absurd ⟨vs, h1, (hi vs).ok h2⟩ hA'
  · next hA =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hA
    split
    · exact Or.inl rfl
    · next hB =>
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hB
      have hA' : ¬ ∃ vs, pht vs = true ∧ i' vs = .Ok (.BoolV false) := by
        intro ⟨vs, h1, h2⟩
        rcases hi vs with h3 | h3
        · exact hB ⟨vs, h1, h3⟩
        · exact hA ⟨vs, h1, h3 ▸ h2⟩
      have hB' : ¬ ∃ vs, pht vs = true ∧ i' vs = .OutOfFuel := by
        intro ⟨vs, h1, h2⟩
        rcases hi vs with h3 | h3
        · exact hB ⟨vs, h1, h3⟩
        · exact hB ⟨vs, h1, h3 ▸ h2⟩
      have hiff : ∀ vs, pht vs = true → i' vs = i vs := by
        intro vs hp
        rcases hi vs with h3 | h3
        · exact absurd ⟨vs, hp, h3⟩ hB
        · exact h3
      split
      · next hC =>
        simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC
        split
        · next hA'' =>
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hA''
          exact absurd hA'' hA'
        · split
          · next hB'' =>
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hB''
            exact absurd hB'' hB'
          · split
            · exact Le.refl _
            · next hC' =>
              simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC'
              refine absurd (fun vs => ?_) hC'
              rcases hC vs with h1 | h1
              · exact .inl h1
              · cases hp : pht vs
                · exact .inl rfl
                · exact .inr ((hiff vs hp).trans h1)
      · next hC =>
        simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC
        split
        · next hA'' =>
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hA''
          exact absurd hA'' hA'
        · split
          · next hB'' =>
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hB''
            exact absurd hB'' hB'
          · split
            · next hC' =>
              simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC'
              refine absurd (fun vs => ?_) hC
              rcases hC' vs with h1 | h1
              · exact .inl h1
              · cases hp : pht vs
                · exact .inl rfl
                · exact .inr ((hiff vs hp).symm.trans h1)
            · exact Le.refl _

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (feval G O P (n - 1) env e) (feval G O P (m - 1) env e))
    (f tps tenv vs) : Le (fcall G O P n f tps tenv vs) (fcall G O P m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [fcall, fcall, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · exact Le.refl _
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
    (hpred : 0 < n → ∀ e env, Le (feval G O P (n - 1) env e) (feval G O P (m - 1) env e))
    (f : Value) (vs : List Value) : Le (fapply G O P n f vs) (fapply G O P m f vs) := by
  unfold fapply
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
  | le_step (le_bag_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_map_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (hpred (by omega) _ _)
  | le_step (hcall _ _ _ _)
  | le_step (happ _ _)
  | exact ih _ (by omega) _
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_forallOf _ (le_finstance fun env' => ih _ (by omega) env')
  | rw [fconstruct, fconstruct]
  | split
  | (exfalso; omega)))

/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem feval_step (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (feval G O P (n - 1) env e) (feval G O P (m - 1) env e)) :
    ∀ e env, Le (feval G O P n env e) (feval G O P m env e) := by
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      Le (feval G O P n env e) (feval G O P m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (try simp at hs) <;> rw [feval, feval] <;> mono_auto

theorem feval_mono_all_k :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env,
      Le (feval G O P n env e) (feval G O P m env e)
  | 0 => fun _ _ hn hnm => feval_step hnm fun h => absurd h (by omega)
  | k + 1 => fun _ _ hn hnm =>
    feval_step hnm fun _ => feval_mono_all_k k _ _ (by omega) (by omega)

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem feval_mono_all (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (feval G O P n env e) (feval G O P m env e) :=
  feval_mono_all_k _ n m (Nat.le_refl _) hnm e env

theorem fpred_mono_all (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (feval G O P (n - 1) env e) (feval G O P (m - 1) env e) :=
  fun _ => feval_mono_all (by omega)

theorem fcall_mono_all (hnm : n ≤ m) (f tps tenv vs) :
    Le (fcall G O P n f tps tenv vs) (fcall G O P m f tps tenv vs) :=
  le_call_of hnm (fpred_mono_all hnm) f tps tenv vs

theorem fapply_mono_all (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (fapply G O P n f vs) (fapply G O P m f vs) :=
  le_apply_of hnm (fpred_mono_all hnm) f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem fapply_ok_unique {f : Value} {vs : List Value} {v v' : Value}
    (h : fapply G O P n f vs = .Ok v) (h' : fapply G O P m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (fapply_mono_all hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (fapply_mono_all hnm f vs).ok h'; rw [h] at this; cases this; rfl

end

/-! ## Without a graph, `feval` is `eval`

With `G = none` no call is answered by the graph, and a quantifier is evaluated as the sound
oracle evaluates it, so `feval none` and `eval` have the same results (`feval_none`). -/

/-- The graph of no function. -/
abbrev _root_.Inox.Semantics.noGraph : Graph := fun _ => none

macro "eq_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;>
  (rw [(Eq.symm $h).trans heq]; try dsimp only)))

section
variable {O : Oracle} {P : Program} {n : Int}

local notation "F" => feval noGraph O P n

theorem eq_bool {env : Env} {e : Expr} (h : F env e = eval O P n env e) :
    feval_bool noGraph O P n env e = eval_bool O P n env e := by
  rw [feval_bool, eval_bool, h]; rfl

theorem eq_set {env : Env} {e : Expr} (h : F env e = eval O P n env e) :
    feval_set noGraph O P n env e = eval_set O P n env e := by
  rw [feval_set, eval_set, h]; rfl

theorem eq_int {env : Env} {e : Expr} (h : F env e = eval O P n env e) :
    feval_int noGraph O P n env e = eval_int O P n env e := by
  rw [feval_int, eval_int, h]; rfl

theorem eq_rm {env : Env} {e : Expr} (h : F env e = eval O P n env e) :
    feval_rm noGraph O P n env e = eval_rm O P n env e := by
  rw [feval_rm, eval_rm, h]; rfl

theorem eq_string {env : Env} {e : Expr} (h : F env e = eval O P n env e) :
    feval_string noGraph O P n env e = eval_string O P n env e := by
  rw [feval_string, eval_string, h]; rfl

theorem eq_bag {env : Env} {e : Expr} (h : F env e = eval O P n env e) :
    feval_bag noGraph O P n env e = eval_bag O P n env e := by
  rw [feval_bag, eval_bag, h]; rfl

theorem eq_list {env : Env} {es : List Expr} (h : ∀ a ∈ es, F env a = eval O P n env a) :
    feval_list noGraph O P n env es = eval_list O P n env es := by
  induction es with
  | nil => rw [feval_list, eval_list]
  | cons e rest ih =>
    rw [feval_list, eval_list, h e List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]; rfl

theorem eq_and {env : Env} {es : List Expr} (h : ∀ a ∈ es, F env a = eval O P n env a) :
    feval_and noGraph O P n env es = eval_and O P n env es := by
  induction es with
  | nil => rw [feval_and, eval_and]
  | cons e rest ih =>
    rw [feval_and, eval_and, eq_bool (h e List.mem_cons_self),
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]; rfl

theorem eq_or {env : Env} {es : List Expr} (h : ∀ a ∈ es, F env a = eval O P n env a) :
    feval_or noGraph O P n env es = eval_or O P n env es := by
  induction es with
  | nil => rw [feval_or, eval_or]
  | cons e rest ih =>
    rw [feval_or, eval_or, eq_bool (h e List.mem_cons_self),
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]; rfl

theorem eq_bag_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        F env k = eval O P n env k ∧ F env c = eval O P n env c) →
      feval_bag_entries noGraph O P n env acc es = eval_bag_entries O P n env acc es
  | [], acc, _ => by rw [feval_bag_entries, eval_bag_entries]
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entries, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    rw [h1.1, eq_int h1.2]
    have ih := fun acc => eq_bag_entries (es := rest) acc
      fun k c hm => h k c (List.mem_cons_of_mem _ hm)
    simp only [ih]; rfl

theorem eq_map_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        F env k = eval O P n env k ∧ F env c = eval O P n env c) →
      feval_map_entries noGraph O P n env acc es = eval_map_entries O P n env acc es
  | [], acc, _ => by rw [feval_map_entries, eval_map_entries]
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entries, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    rw [h1.1, h1.2]
    have ih := fun acc => eq_map_entries (es := rest) acc
      fun k c hm => h k c (List.mem_cons_of_mem _ hm)
    simp only [ih]; rfl

theorem eq_instance {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ env', F env' body = eval O P n env' body) (vs : List Value) :
    finstance noGraph O P n env ps vs body = instance_ O P n env ps vs body := by
  cases env
  rw [finstance]; simp only [instance_, h]; rfl

theorem eq_forall (hO : O.Sound) {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ vs, finstance noGraph O P n env ps vs body = instance_ O P n env ps vs body) :
    forallOf (fun vs => O.params_have_types P env vs ps)
      (fun vs => finstance noGraph O P n env ps vs body) = O.forall_result P n env ps body := by
  rw [show (fun vs => finstance noGraph O P n env ps vs body) =
      (fun vs => instance_ O P n env ps vs body) from funext h, hO.forall_result]
  rfl

theorem eq_call_of (hpred : 0 < n → ∀ e env,
      feval noGraph O P (n - 1) env e = eval O P (n - 1) env e)
    (f tps tenv vs) : fcall noGraph O P n f tps tenv vs = call O P n f tps tenv vs := by
  by_cases h0 : n ≤ 0
  · rw [fcall, call, dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h0)]
  cases P with
  | Program fs cs ss is eq _ =>
    rw [fcall, call, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h0)]
    simp only [hpred (by omega)]
    rfl

theorem eq_apply_of (hpred : 0 < n → ∀ e env,
      feval noGraph O P (n - 1) env e = eval O P (n - 1) env e)
    (f : Value) (vs : List Value) : fapply noGraph O P n f vs = apply O P n f vs := by
  unfold fapply apply
  cases f <;> try rfl
  rename_i ps body cenv
  cases cenv
  dsimp only
  split
  · rfl
  · simp only [hpred (by omega)]; rfl

set_option hygiene false in
/-- One step of the proof of `feval_none`: the subexpressions are smaller than `s`. -/
macro "eq_auto" : tactic => `(tactic| repeat' (first
  | rfl
  | eq_step (ih _ (by omega) _)
  | eq_step (eq_bool (ih _ (by omega) _))
  | eq_step (eq_int (ih _ (by omega) _))
  | eq_step (eq_set (ih _ (by omega) _))
  | eq_step (eq_bag (ih _ (by omega) _))
  | eq_step (eq_rm (ih _ (by omega) _))
  | eq_step (eq_string (ih _ (by omega) _))
  | eq_step (eq_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
  | eq_step (eq_bag_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | eq_step (eq_map_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | eq_step (hpred (by omega) _ _)
  | eq_step (hcall _ _ _ _)
  | eq_step (happ _ _)
  | exact ih _ (by omega) _
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact eq_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact eq_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact eq_forall hO (eq_instance fun env' => ih _ (by omega) env')
  | rw [fconstruct, construct]
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

theorem feval_none_step (hO : O.Sound)
    (hpred : 0 < n → ∀ e env, feval noGraph O P (n - 1) env e = eval O P (n - 1) env e) :
    ∀ e env, F env e = eval O P n env e := by
  have hcall := eq_call_of hpred
  have happ := eq_apply_of hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, F env e = eval O P n env e from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (try simp at hs) <;> rw [feval, eval] <;> eq_auto

end

theorem feval_none_k {O : Oracle} {P : Program} (hO : O.Sound) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env,
      feval noGraph O P n env e = eval O P n env e
  | 0 => fun _ hn => feval_none_step hO fun h => absurd h (by omega)
  | k + 1 => fun _ hn => feval_none_step hO fun _ => feval_none_k hO k _ (by omega)

/-- Without a graph, `feval` is the evaluator of the semantics. -/
theorem feval_none {O : Oracle} {P : Program} (hO : O.Sound) (n : Int) (env : Env) (e : Expr) :
    feval noGraph O P n env e = eval O P n env e :=
  feval_none_k hO _ n (Nat.le_refl _) e env

theorem fcall_none {O : Oracle} {P : Program} (hO : O.Sound) (n : Int) (f tps tenv vs) :
    fcall noGraph O P n f tps tenv vs = call O P n f tps tenv vs :=
  eq_call_of (fun _ e env => feval_none hO _ env e) f tps tenv vs

theorem fapply_none {O : Oracle} {P : Program} (hO : O.Sound) (n : Int) (f : Value)
    (vs : List Value) : fapply noGraph O P n f vs = apply O P n f vs :=
  eq_apply_of (fun _ e env => feval_none hO _ env e) f vs

end Inox.FMono
