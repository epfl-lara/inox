/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval
import Inox.MonoAll

/-!
# Fuel monotonicity of `feval`

The proof of `Inox/MonoAll.lean`, for `feval G` (`Inox/FEval.lean`): with more fuel, an
expression has the same result unless it ran out of fuel (`feval_mono_all`). A call that `G`
answers has a result that doesn't depend on the fuel, and a Boolean quantifier is evaluated at its
instances with the same fuel, typed by the program with one unit less (`le_bforallOf`).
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

theorem le_bag_entries (hO : O.Sound) (hve : ∀ a b, Inox.Bridge.VeLe O P n m a b) {env : Env} :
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
    le_step (Inox.Bridge.le_bag_set hO hve)
    exact le_bag_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_map_entries (hO : O.Sound) (hve : ∀ a b, Inox.Bridge.VeLe O P n m a b) {env : Env} :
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
    le_step (Inox.Bridge.le_map_put hO hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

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
/-- The result of a Boolean quantifier, as `Oracle.Sound.bool_forall_result` states it, with the
fuel `n`, of the results `i` of its instances, typed with one unit of fuel less. -/
noncomputable def bforallOf (n : Int) (i : List Value → Result Value) : Result Value :=
  if _h : n ≤ (0 : Int) then .OutOfFuel
  else if _h : decide (∃ vs, decide (i vs = .Ok (.BoolV false)) = true) = true then
    .Ok (.BoolV false)
  else if _h : decide (∃ vs, decide (i vs = .OutOfFuel) = true) = true then
    .OutOfFuel
  else if _h : decide (∀ vs, decide (i vs = .Ok (.BoolV true)) = true) = true then
    .Ok (.BoolV true)
  else .Stuck

open Classical in
theorem le_bforallOf (hnm : n ≤ m) {i i' : List Value → Result Value}
    (hi' : 0 < n → ∀ vs, Le (i vs) (i' vs)) : Le (bforallOf n i) (bforallOf m i') := by
  unfold bforallOf
  by_cases h0 : n ≤ 0
  · rw [dif_pos h0]; exact Or.inl rfl
  rw [dif_neg h0, dif_neg (show ¬ m ≤ 0 by omega)]
  have hi := hi' (by omega)
  by_cases hA : ∃ vs, i vs = .Ok (.BoolV false)
  · have hA' : ∃ vs, i' vs = .Ok (.BoolV false) := let ⟨vs, h⟩ := hA; ⟨vs, (hi vs).ok h⟩
    rw [dif_pos (show decide (∃ vs, decide (i vs = .Ok (.BoolV false)) = true) = true by
        simpa using hA),
      dif_pos (show decide (∃ vs, decide (i' vs = .Ok (.BoolV false)) = true) = true by
        simpa using hA')]
    exact Le.refl _
  by_cases hB : ∃ vs, i vs = .OutOfFuel
  · rw [dif_neg (show ¬ decide (∃ vs, decide (i vs = .Ok (.BoolV false)) = true) = true by
        simpa using hA),
      dif_pos (show decide (∃ vs, decide (i vs = .OutOfFuel) = true) = true by simpa using hB)]
    exact Or.inl rfl
  have heq : i' = i := funext fun vs => by
    rcases hi vs with h | h
    · exact absurd ⟨vs, h⟩ hB
    · exact h
  subst heq
  exact Le.refl _

theorem le_ftyped {env : Env} {ps : List Param} {body : Expr} {vs : List Value}
    (hT : Le (O.params_typed_at P (n - 1) env vs ps) (O.params_typed_at P (m - 1) env vs ps))
    (hI : Le (finstance G O P n env ps vs body) (finstance G O P m env ps vs body)) :
    Le (ftyped G O P n env ps vs body) (ftyped G O P m env ps vs body) := by
  rw [ftyped, ftyped]
  rcases hT with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]
    split
    · exact hI
    · exact Le.refl _
    · exact Le.refl _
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
  | le_step (le_bag_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_map_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (hpred (by omega) _ _)
  | le_step (hve _ _)
  | le_step (Inox.Bridge.le_set_insert hO hve)
  | le_step (Inox.Bridge.le_set_insert_all hO hve)
  | le_step (Inox.Bridge.le_set_contains' hO hve)
  | le_step (Inox.Bridge.le_subset' hO hve)
  | le_step (Inox.Bridge.le_set_filter hO hve)
  | le_step (Inox.Bridge.le_bag_get' hO hve)
  | le_step (Inox.Bridge.le_bag_set hO hve)
  | le_step (Inox.Bridge.le_bag_merge hO hve)
  | le_step (Inox.Bridge.le_bag_add_all hO hve)
  | le_step (Inox.Bridge.le_sub_bag' hO hve)
  | le_step (Inox.Bridge.le_map_get' hO hve)
  | le_step (Inox.Bridge.le_map_put hO hve)
  | le_step (Inox.Bridge.le_map_remove hO hve)
  | le_step (Inox.Bridge.le_map_without hO hve)
  | le_step (Inox.Bridge.le_map_take hO hve)
  | le_step (hcall _ _ _ _)
  | le_step (happ _ _)
  | exact ih _ (by omega) _
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact Inox.Bridge.le_map_get' hO hve
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_bforallOf hnm fun hn vs => le_ftyped (htyped hn vs _ _)
      (le_finstance (fun env' => ih _ (by omega) env') vs)
  | rw [fconstruct, fconstruct]
  | split
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem feval_step (hO : O.Sound) (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (feval G O P (n - 1) env e) (feval G O P (m - 1) env e))
    (htyped : 0 < n → ∀ vs env ps,
      Le (O.params_typed_at P (n - 1) env vs ps) (O.params_typed_at P (m - 1) env vs ps)) :
    ∀ e env, Le (feval G O P n env e) (feval G O P m env e) := by
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve : ∀ a b, Inox.Bridge.VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      Le (feval G O P n env e) (feval G O P m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (try simp at hs) <;> rw [feval, feval] <;> mono_auto

/-- Typing with fuel, which a Boolean quantifier asks of the program's evaluator, is monotone. -/
theorem typed_mono (hO : O.Sound) (hnm : n ≤ m) :
    0 < n → ∀ vs env ps,
      Le (O.params_typed_at P (n - 1) env vs ps) (O.params_typed_at P (m - 1) env vs ps) :=
  fun _ => Inox.Bridge.le_params_typed_at hO
    (fun e env => Inox.Bridge.eval_mono_all hO (by omega) e env)
    (fun f tps tenv vs => Inox.Bridge.call_mono_all hO (by omega) f tps tenv vs)

theorem feval_mono_all_k (hO : O.Sound) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env,
      Le (feval G O P n env e) (feval G O P m env e)
  | 0 => fun _ _ hn hnm => feval_step hO hnm (fun h => absurd h (by omega)) (typed_mono hO hnm)
  | k + 1 => fun _ _ hn hnm =>
    feval_step hO hnm (fun _ => feval_mono_all_k hO k _ _ (by omega) (by omega)) (typed_mono hO hnm)

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem feval_mono_all (hO : O.Sound) (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (feval G O P n env e) (feval G O P m env e) :=
  feval_mono_all_k hO _ n m (Nat.le_refl _) hnm e env

theorem fpred_mono_all (hO : O.Sound) (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (feval G O P (n - 1) env e) (feval G O P (m - 1) env e) :=
  fun _ => feval_mono_all hO (by omega)

theorem fcall_mono_all (hO : O.Sound) (hnm : n ≤ m) (f tps tenv vs) :
    Le (fcall G O P n f tps tenv vs) (fcall G O P m f tps tenv vs) :=
  le_call_of hnm (fpred_mono_all hO hnm) f tps tenv vs

theorem fapply_mono_all (hO : O.Sound) (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (fapply G O P n f vs) (fapply G O P m f vs) :=
  le_apply_of hnm (fpred_mono_all hO hnm) f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem fapply_ok_unique (hO : O.Sound) {f : Value} {vs : List Value} {v v' : Value}
    (h : fapply G O P n f vs = .Ok v) (h' : fapply G O P m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (fapply_mono_all hO hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (fapply_mono_all hO hnm f vs).ok h'; rw [h] at this; cases this; rfl

end

/-! ## Without a graph, `feval` is `eval`

With `G = none` no call is answered by the graph, and a Boolean quantifier is evaluated as the
sound oracle evaluates it, so `feval none` and `eval` have the same results (`feval_none`). -/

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

theorem eq_bool_forall (hO : O.Sound) {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ vs, finstance noGraph O P n env ps vs body = instance_ O P n env ps vs body) :
    bforallOf n (fun vs => ftyped noGraph O P n env ps vs body) =
      O.bool_forall_result P n env ps body := by
  have : (fun vs => ftyped noGraph O P n env ps vs body) =
      (fun vs => typed_instance O P n env ps vs body) := funext fun vs => by
    rw [ftyped, typed_instance, h]
    generalize O.params_typed_at P (n - 1) env vs ps = r
    rcases r with (_ | _) | _ | _ <;> rfl
  rw [this, hO.bool_forall_result]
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
  | exact eq_bool_forall hO (eq_instance fun env' => ih _ (by omega) env')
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
