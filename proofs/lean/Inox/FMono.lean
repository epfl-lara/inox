/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.MonoAll
public import Inox.Local
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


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


section
variable {A A' : Asm} {G : Graph} {O : Oracle} {P : Program} {n m : Int}

theorem le_bool {env : Env} {e : Expr} (h : Le (fevalA A G O P n env e) (fevalA A' G O P m env e)) :
    Le (feval_boolA A G O P n env e) (feval_boolA A' G O P m env e) := by
  rw [feval_boolA, feval_boolA]
  le_step h
  exact Le.refl _

theorem le_set {env : Env} {e : Expr} (h : Le (fevalA A G O P n env e) (fevalA A' G O P m env e)) :
    Le (feval_setA A G O P n env e) (feval_setA A' G O P m env e) := by
  rw [feval_setA, feval_setA]
  le_step h
  exact Le.refl _

theorem le_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (fevalA A G O P n env a) (fevalA A' G O P m env a)) :
    Le (feval_listA A G O P n env es) (feval_listA A' G O P m env es) := by
  induction es with
  | nil => rw [feval_listA, feval_listA]; exact Le.refl _
  | cons e rest ih =>
    rw [feval_listA, feval_listA]
    le_step (h e List.mem_cons_self)
    le_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Le.refl _

theorem le_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (fevalA A G O P n env a) (fevalA A' G O P m env a)) :
    Le (feval_andA A G O P n env es) (feval_andA A' G O P m env es) := by
  induction es with
  | nil => rw [feval_andA, feval_andA]; exact Le.refl _
  | cons e rest ih =>
    rw [feval_andA, feval_andA]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

/-- The assumption of a proposition, with more truth of assumptions. -/
theorem le_assume (hA : A.Le A') {env : Env} {pred : Expr} {r r' : Result Value} (h : Le r r') :
    Le (match A.as env pred with
        | some true => r
        | some false => Result.Stuck
        | none => Result.OutOfFuel)
      (match A'.as env pred with
        | some true => r'
        | some false => Result.Stuck
        | none => Result.OutOfFuel) := by
  cases h' : A.as env pred with
  | none => exact Or.inl rfl
  | some b =>
    rw [hA.2 _ _ _ h']
    cases b
    · exact Le.refl _
    · exact h

theorem le_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (fevalA A G O P n env a) (fevalA A' G O P m env a)) :
    Le (feval_orA A G O P n env es) (feval_orA A' G O P m env es) := by
  induction es with
  | nil => rw [feval_orA, feval_orA]; exact Le.refl _
  | cons e rest ih =>
    rw [feval_orA, feval_orA]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem call_zero (h : n ≤ 0) (f tps tenv vs) :
    Le (fcallA A G O P n f tps tenv vs) (fcallA A' G O P m f tps tenv vs) := by
  rw [fcallA, dite_eq_left_of_eq_true (eq_true h)]; exact Or.inl rfl

theorem le_int {env : Env} {e : Expr} (h : Le (fevalA A G O P n env e) (fevalA A' G O P m env e)) :
    Le (feval_intA A G O P n env e) (feval_intA A' G O P m env e) := by
  rw [feval_intA, feval_intA]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (fevalA A G O P n env e) (fevalA A' G O P m env e)) :
    Le (feval_rmA A G O P n env e) (feval_rmA A' G O P m env e) := by
  rw [feval_rmA, feval_rmA]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (fevalA A G O P n env e) (fevalA A' G O P m env e)) :
    Le (feval_stringA A G O P n env e) (feval_stringA A' G O P m env e) := by
  rw [feval_stringA, feval_stringA]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (fevalA A G O P n env e) (fevalA A' G O P m env e)) :
    Le (feval_bagA A G O P n env e) (feval_bagA A' G O P m env e) := by
  rw [feval_bagA, feval_bagA]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (fevalA A G O P n env a) (fevalA A' G O P m env a)) →
      Le (feval_listA A G O P n env es) (feval_listA A' G O P m env es) :=
  fun h => le_list h

theorem le_bag_entries (hO : O.Sound) (hve : ∀ a b, Inox.Bridge.VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (fevalA A G O P n env k) (fevalA A' G O P m env k) ∧
          Le (fevalA A G O P n env c) (fevalA A' G O P m env c)) →
      Le (feval_bag_entriesA A G O P n env acc es) (feval_bag_entriesA A' G O P m env acc es)
  | [], acc, _ => by rw [feval_bag_entriesA, feval_bag_entriesA]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entriesA, feval_bag_entriesA]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    le_step (Inox.Bridge.le_bag_set hve)
    exact le_bag_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_map_entries (hO : O.Sound) (hve : ∀ a b, Inox.Bridge.VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (fevalA A G O P n env k) (fevalA A' G O P m env k) ∧
          Le (fevalA A G O P n env c) (fevalA A' G O P m env c)) →
      Le (feval_map_entriesA A G O P n env acc es) (feval_map_entriesA A' G O P m env acc es)
  | [], acc, _ => by rw [feval_map_entriesA, feval_map_entriesA]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entriesA, feval_map_entriesA]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    le_step (Inox.Bridge.le_map_put hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

/-- Whether the value of an expression that isn't read as a proposition holds or fails, given
that of the propositions that it may hold. -/
def leafT (r : Result Value) (k : Expr → Env → Result Bool) : Result Bool :=
  match r with
  | .Ok (.BoolV b) => .Ok b
  | .Ok (.PropV t penv) => k t penv
  | .Ok _ => .Stuck
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

set_option maxHeartbeats 1000000 in
/-- An expression that isn't read as a proposition holds or fails as its value does. -/
theorem ftruthA_leaf (A : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env)
    {e : Expr} (h : propForm e = false) :
    ftruthA A G O P n env e = leafT (fevalA A G O P n env e) fun t penv =>
      if n ≤ 0 then .OutOfFuel else if propForm t then ftruthA A G O P (n - 1) penv t
      else .Stuck := by
  cases e <;> first
    | (simp [propForm] at h; done)
    | (rw [ftruthA] <;> first | (unfold leafT; split <;> simp_all) | simp)

theorem le_leafT {r r' : Result Value} {k k' : Expr → Env → Result Bool} (h : Le r r')
    (hk : ∀ t penv, Le (k t penv) (k' t penv)) : Le (leafT r k) (leafT r' k') := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · unfold leafT; split <;> first | exact Le.refl _ | exact hk _ _

theorem le_tall {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (ftruthA A G O P n env a) (ftruthA A' G O P m env a)) :
    Le (ftruth_allA A G O P n env es) (ftruth_allA A' G O P m env es) := by
  induction es with
  | nil => rw [ftruth_allA, ftruth_allA]; exact Le.refl _
  | cons e rest ih =>
    rw [ftruth_allA, ftruth_allA]
    le_step (h e List.mem_cons_self)
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_tany {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (ftruthA A G O P n env a) (ftruthA A' G O P m env a)) :
    Le (ftruth_anyA A G O P n env es) (ftruth_anyA A' G O P m env es) := by
  induction es with
  | nil => rw [ftruth_anyA, ftruth_anyA]; exact Le.refl _
  | cons e rest ih =>
    rw [ftruth_anyA, ftruth_anyA]
    le_step (h e List.mem_cons_self)
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (fevalA A G O P (n - 1) env e) (fevalA A' G O P (m - 1) env e))
    (f tps tenv vs) : Le (fcallA A G O P n f tps tenv vs) (fcallA A' G O P m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [fcallA, fcallA, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · exact Le.refl _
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
    (hpred : 0 < n → ∀ e env, Le (fevalA A G O P (n - 1) env e) (fevalA A' G O P (m - 1) env e))
    (f : Value) (vs : List Value) : Le (fapplyA A G O P n f vs) (fapplyA A' G O P m f vs) := by
  unfold fapplyA
  split
  · by_cases h0 : n ≤ 0
    · rw [ite_eq_left h0]; exact Or.inl rfl
    · rw [ite_eq_right h0, ite_eq_right (by omega)]; exact Le.refl _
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
  | le_step (ihT _ (by omega) _)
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
  | le_step (Inox.Bridge.le_bag_set hve)
  | le_step (Inox.Bridge.le_bag_merge hO hve)
  | le_step (Inox.Bridge.le_bag_add_all hO hve)
  | le_step (Inox.Bridge.le_sub_bag' hO hve)
  | le_step (Inox.Bridge.le_map_get' hO hve)
  | le_step (Inox.Bridge.le_map_put hve)
  | le_step (Inox.Bridge.le_map_remove hve)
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
  | rw [fconstructA, fconstructA]
  | exact le_assume hA (Le.refl _)
  | split
  | (exfalso; omega)))

set_option hygiene false in
/-- One step of the monotonicity proof of `ftruthA`. -/
macro "truth_auto" : tactic => `(tactic| repeat' (first
  | exact Le.refl _
  | exact Or.inl rfl
  | le_step (ihT _ (by omega) _)
  | exact ihT _ (by omega) _
  | exact le_tall fun a ha => ihT a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_tany fun a ha => ihT a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | split
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- Monotonicity of `eval` and of the truth of propositions at fuels `n ≤ m`, given them at
`n - 1` and `m - 1`. -/
theorem feval_step (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (fevalA A G O P (n - 1) env e) (fevalA A' G O P (m - 1) env e) ∧
      Le (ftruthA A G O P (n - 1) env e) (ftruthA A' G O P (m - 1) env e)) :
    ∀ e env, Le (fevalA A G O P n env e) (fevalA A' G O P m env e) ∧
      Le (ftruthA A G O P n env e) (ftruthA A' G O P m env e) := by
  have hpredT := fun h e env => (hpred h e env).2
  replace hpred := fun h e env => (hpred h e env).1
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve : ∀ a b, Inox.Bridge.VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      Le (fevalA A G O P n env e) (fevalA A' G O P m env e) ∧
        Le (ftruthA A G O P n env e) (ftruthA A' G O P m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have ihT := fun e h env => (ih e h env).2
    replace ih := fun e h env => (ih e h env).1
    have hE : Le (fevalA A G O P n env e) (fevalA A' G O P m env e) := by
      cases e <;> (simp at hs) <;> rw [fevalA, fevalA] <;> (try refine le_assume hA ?_) <;> mono_auto
    refine ⟨hE, ?_⟩
    by_cases hf : propForm e = false
    · rw [ftruthA_leaf _ _ _ _ _ _ hf, ftruthA_leaf _ _ _ _ _ _ hf]
      refine le_leafT hE fun t penv => ?_
      by_cases h0 : n ≤ 0
      · rw [ite_eq_left h0]; exact Or.inl rfl
      · rw [ite_eq_right h0, ite_eq_right (show ¬ m ≤ 0 by omega)]
        by_cases hp : propForm t = true
        · rw [ite_eq_left hp, ite_eq_left hp]; exact hpredT (by omega) _ _
        · rw [ite_eq_right hp, ite_eq_right hp]; exact Le.refl _
    · cases e <;> (simp [propForm] at hf) <;> (simp at hs) <;> rw [ftruthA, ftruthA]
      case Forall ps b =>
        cases h' : A env ps b with
        | none => exact Or.inl rfl
        | some r => rw [hA.1 _ _ _ _ h']; exact Le.refl _
      case ExtEquals l r =>
        le_step (ih l (by omega) env)
        le_step (ih r (by omega) env)
        exact Le.refl _
      case ExtElementOfSet l r =>
        le_step (ih l (by omega) env)
        rcases ih r (by omega) env with h | h
        · rw [h]; exact Or.inl rfl
        · rw [h]; exact Le.refl _
      case ExtSubsetOf l r =>
        rcases ih l (by omega) env with h | h
        · rw [h]; exact Or.inl rfl
        · rw [h]
          rcases ih r (by omega) env with h' | h'
          · split <;> (try rw [h']) <;> first | exact Or.inl rfl | exact Le.refl _
          · rw [h']; exact Le.refl _
      all_goals truth_auto

theorem feval_mono_all_k (hO : O.Sound) (hA : A.Le A') :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env,
      Le (fevalA A G O P n env e) (fevalA A' G O P m env e) ∧
        Le (ftruthA A G O P n env e) (ftruthA A' G O P m env e)
  | 0 => fun _ _ hn hnm => feval_step hO hA hnm (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm =>
    feval_step hO hA hnm (fun _ => feval_mono_all_k hO hA k _ _ (by omega) (by omega))

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem feval_mono_allA (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (fevalA A G O P n env e) (fevalA A' G O P m env e) :=
  (feval_mono_all_k hO hA _ n m (Nat.le_refl _) hnm e env).1

theorem fpred_mono_allA (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (fevalA A G O P (n - 1) env e) (fevalA A' G O P (m - 1) env e) :=
  fun _ => feval_mono_allA hO hA (by omega)

theorem fcall_mono_allA (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m) (f tps tenv vs) :
    Le (fcallA A G O P n f tps tenv vs) (fcallA A' G O P m f tps tenv vs) :=
  le_call_of hnm (fpred_mono_allA hO hA hnm) f tps tenv vs

theorem fapply_mono_allA (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (fapplyA A G O P n f vs) (fapplyA A' G O P m f vs) :=
  le_apply_of hnm (fpred_mono_allA hO hA hnm) f vs

theorem feval_mono_all (hO : O.Sound) (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (fevalA A G O P n env e) (fevalA A G O P m env e) :=
  feval_mono_allA hO (Asm.Le.refl A) hnm e env

theorem fcall_mono_all (hO : O.Sound) (hnm : n ≤ m) (f tps tenv vs) :
    Le (fcallA A G O P n f tps tenv vs) (fcallA A G O P m f tps tenv vs) :=
  fcall_mono_allA hO (Asm.Le.refl A) hnm f tps tenv vs

theorem fapply_mono_all (hO : O.Sound) (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (fapplyA A G O P n f vs) (fapplyA A G O P m f vs) :=
  fapply_mono_allA hO (Asm.Le.refl A) hnm f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem fapply_ok_unique (hO : O.Sound) {f : Value} {vs : List Value} {v v' : Value}
    (h : fapplyA A G O P n f vs = .Ok v) (h' : fapplyA A G O P m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (fapply_mono_allA hO (Asm.Le.refl A) hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (fapply_mono_allA hO (Asm.Le.refl A) hnm f vs).ok h'; rw [h] at this; cases this; rfl

end

/-! ## The truth of quantifiers

The truth of quantifiers at a depth (`asmD`) grows with the depth, and `asmC` is above them all:
a quantifier is true when each of its instances is, with the truth of quantifiers and some fuel
(`asmC_true_iff`), and false when one of them is false (`asmC_false_iff`). -/

section Truth
variable {G : Graph} {O : Oracle} {P : Program}

theorem finstance_mono {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n m : Int} (hnm : n ≤ m)
    (env : Env) (ps : List Param) (vs : List Value) (b : Expr) :
    Le (finstanceA A G O P n env ps vs b) (finstanceA A' G O P m env ps vs b) := by
  unfold finstanceA
  cases env with
  | Env tys vars =>
    dsimp only
    split
    · exact feval_mono_allA hO hA hnm _ _
    · exact Le.refl _
    · exact Le.refl _

theorem ftruth_mono_allA {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n m : Int} (hnm : n ≤ m)
    (e : Expr) (env : Env) : Le (ftruthA A G O P n env e) (ftruthA A' G O P m env e) :=
  (feval_mono_all_k hO hA n.toNat n m (Nat.le_refl _) hnm e env).2

theorem ftinstance_mono {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n m : Int} (hnm : n ≤ m)
    (env : Env) (ps : List Param) (vs : List Value) (b : Expr) :
    Le (ftinstanceA A G O P n env ps vs b) (ftinstanceA A' G O P m env ps vs b) := by
  unfold ftinstanceA
  cases env with
  | Env tys vars =>
    dsimp only
    split
    · exact ftruth_mono_allA hO hA hnm _ _
    · exact Le.refl _
    · exact Le.refl _

theorem ftinstance_le {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n : Int}
    {env : Env} {ps : List Param} {vs : List Value} {b : Expr} {v : Bool}
    (h : ftinstanceA A G O P n env ps vs b = .Ok v) :
    ftinstanceA A' G O P n env ps vs b = .Ok v :=
  (ftinstance_mono hO hA (Int.le_refl n) env ps vs b).ok h

theorem ftinstance_det {A : Asm} (hO : O.Sound) {n m : Int}
    {env : Env} {ps : List Param} {vs : List Value} {b : Expr} {v v' : Bool}
    (h : ftinstanceA A G O P n env ps vs b = .Ok v) (h' : ftinstanceA A G O P m env ps vs b = .Ok v') :
    v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (ftinstance_mono hO (Asm.Le.refl A) hnm env ps vs b).ok h
    rw [h'] at this; cases this; rfl
  · have := (ftinstance_mono hO (Asm.Le.refl A) hnm env ps vs b).ok h'
    rw [h] at this; cases this; rfl

/-- An expression that evaluates to a Boolean holds or fails as the Boolean says. -/
theorem ftruth_of_bool {A : Asm} {n : Int} {env : Env} {e : Expr} {r : Bool}
    (h : fevalA A G O P n env e = .Ok (.BoolV r)) : ftruthA A G O P n env e = .Ok r := by
  by_cases hf : propForm e = false
  · rw [ftruthA_leaf _ _ _ _ _ _ hf, h]; rfl
  · cases e <;> (simp [propForm] at hf) <;> rw [fevalA] at h <;> cases h

/-- An expression whose values are Booleans evaluates to `true` where it holds and to `false`
where it fails. -/
theorem ftruth_bool {A : Asm} {n : Int} {env : Env} {e : Expr} {r : Bool}
    (h : ftruthA A G O P n env e = .Ok r)
    (hb : ∀ v, fevalA A G O P n env e = .Ok v → ∃ c, v = .BoolV c) :
    fevalA A G O P n env e = .Ok (.BoolV r) := by
  by_cases hf : propForm e = false
  · rw [ftruthA_leaf _ _ _ _ _ _ hf] at h
    cases hv : fevalA A G O P n env e with
    | Ok v =>
      obtain ⟨c, rfl⟩ := hb v hv
      rw [hv] at h; cases h; rfl
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  · cases e <;> (simp [propForm] at hf) <;>
      (obtain ⟨c, hc⟩ := hb _ (by rw [fevalA]); cases hc)

/-- An instance of a quantifier that evaluates to a Boolean holds or fails as it says. -/
theorem ftinstance_of_bool {A : Asm} {n : Int} {env : Env} {ps : List Param} {vs : List Value}
    {b : Expr} {r : Bool} (h : finstanceA A G O P n env ps vs b = .Ok (.BoolV r)) :
    ftinstanceA A G O P n env ps vs b = .Ok r := by
  unfold finstanceA at h
  unfold ftinstanceA
  cases env with
  | Env tys vars =>
    dsimp only at h ⊢
    split at h
    · exact ftruth_of_bool h
    · cases h
    · cases h

/-- An instance of a quantifier whose values are Booleans evaluates to `true` where it holds and
to `false` where it fails. -/
theorem ftinstance_bool {A : Asm} {n : Int} {env : Env} {ps : List Param} {vs : List Value}
    {b : Expr} {r : Bool} (h : ftinstanceA A G O P n env ps vs b = .Ok r)
    (hb : ∀ v, finstanceA A G O P n env ps vs b = .Ok v → ∃ c, v = .BoolV c) :
    finstanceA A G O P n env ps vs b = .Ok (.BoolV r) := by
  unfold ftinstanceA at h
  unfold finstanceA at hb ⊢
  cases env with
  | Env tys vars =>
    dsimp only at h hb ⊢
    split at h
    · next bs hbs => rw [hbs] at hb; exact ftruth_bool h hb
    · cases h
    · cases h

theorem fevalA_le {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n : Int} {env : Env} {e : Expr}
    {v : Value} (h : fevalA A G O P n env e = .Ok v) : fevalA A' G O P n env e = .Ok v :=
  (feval_mono_allA hO hA (Int.le_refl n) e env).ok h

theorem ftruth_le {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n : Int} {env : Env} {e : Expr}
    {v : Bool} (h : ftruthA A G O P n env e = .Ok v) : ftruthA A' G O P n env e = .Ok v :=
  (ftruth_mono_allA hO hA (Int.le_refl n) e env).ok h

theorem ftruth_detA {A : Asm} (hO : O.Sound) {n m : Int} {env : Env} {e : Expr} {v v' : Bool}
    (h : ftruthA A G O P n env e = .Ok v) (h' : ftruthA A G O P m env e = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (ftruth_mono_allA hO (Asm.Le.refl A) hnm e env).ok h
    rw [h'] at this; cases this; rfl
  · have := (ftruth_mono_allA hO (Asm.Le.refl A) hnm e env).ok h'
    rw [h] at this; cases this; rfl

/-- What the truth at a depth says of an assumption. -/
theorem asmD_node_as_inv {g : Env → List Param → Expr → List Value → Depth} {env : Env}
    {p : Expr} {r : Bool} (h : (asmD G O P (.node g)).as env p = some r) :
    ∃ m, ftruthA (asmD G O P (g (capture env p) [] p [])) G O P m (capture env p) p = .Ok r := by
  simp only [asmD] at h
  split at h
  · next ht => cases h; exact ht
  · split at h
    · next hf => cases h; exact hf
    · cases h

theorem asmD_node_as (hO : O.Sound) {g : Env → List Param → Expr → List Value → Depth}
    {env : Env} {p : Expr} {r : Bool} {m : Int}
    (h : ftruthA (asmD G O P (g (capture env p) [] p [])) G O P m (capture env p) p = .Ok r) :
    (asmD G O P (.node g)).as env p = some r := by
  simp only [asmD]
  cases r
  · rw [ite_eq_right, ite_eq_left ⟨m, h⟩]
    rintro ⟨m', hm'⟩
    cases ftruth_detA hO h hm'
  · rw [ite_eq_left ⟨m, h⟩]

/-- A proposition that holds or fails has a value. -/
theorem ftruth_feval {A : Asm} {n : Int} {env : Env} {e : Expr} {r : Bool}
    (h : ftruthA A G O P n env e = .Ok r) : ∃ v, fevalA A G O P n env e = .Ok v := by
  by_cases hf : propForm e = false
  · rw [ftruthA_leaf _ _ _ _ _ _ hf] at h
    cases hv : fevalA A G O P n env e with
    | Ok v => exact ⟨v, rfl⟩
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  · cases e <;> simp [propForm] at hf <;> exact ⟨_, by rw [fevalA]⟩

/-- An instance of a quantifier that holds or fails has a value. -/
theorem ftinstance_finstance {A : Asm} {n : Int} {env : Env} {ps : List Param} {vs : List Value}
    {b : Expr} {r : Bool} (h : ftinstanceA A G O P n env ps vs b = .Ok r) :
    ∃ v, finstanceA A G O P n env ps vs b = .Ok v := by
  unfold ftinstanceA at h
  unfold finstanceA
  cases env with
  | Env tys vars =>
    dsimp only at h ⊢
    split at h
    · exact ftruth_feval h
    · cases h
    · cases h

/-- An instance of a quantifier that holds or fails doesn't get stuck, with any fuel. -/
theorem ftinstance_not_stuck {A : Asm} (hO : O.Sound) {n : Int} {env : Env} {ps : List Param}
    {vs : List Value} {b : Expr} {r : Bool} (h : ftinstanceA A G O P n env ps vs b = .Ok r) :
    ¬ ∃ m, finstanceA A G O P m env ps vs b = .Stuck := by
  rintro ⟨m, hm⟩
  obtain ⟨v, hv⟩ := ftinstance_finstance h
  have h1 := (finstance_mono (G := G) hO (Asm.Le.refl A) (Int.le_max_left n m) env ps vs b).ok hv
  have h2 := (finstance_mono (G := G) hO (Asm.Le.refl A) (Int.le_max_right n m) env ps vs b).stuck hm
  rw [h1] at h2; cases h2

/-- What the truth at a depth says of a quantifier. -/
theorem asmD_node_inv {g : Env → List Param → Expr → List Value → Depth} {env : Env}
    {ps : List Param} {b : Expr} {r : Bool} (h : asmD G O P (.node g) env ps b = some r) :
    (r = false ∧ ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧ O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
        ∃ m, ftinstanceA (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P m (capture env (.Forall ps b)) ps vs b = .Ok false) ∨
      (r = true ∧ ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstanceA (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P m (capture env (.Forall ps b)) ps vs b = .Stuck) →
        ∃ m, ftinstanceA (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P m (capture env (.Forall ps b)) ps vs b = .Ok true) := by
  rw [asmD] at h
  dsimp only at h
  split at h
  · next hf => cases h; exact .inl ⟨rfl, hf⟩
  · split at h
    · next ht => cases h; exact .inr ⟨rfl, ht⟩
    · cases h

theorem asmD_node_false {g : Env → List Param → Expr → List Value → Depth} {env : Env}
    {ps : List Param} {b : Expr}
    (h : ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧ O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
      ∃ m, ftinstanceA (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P m (capture env (.Forall ps b)) ps vs b = .Ok false) :
    asmD G O P (.node g) env ps b = some false := by
  rw [asmD]
  dsimp only
  rw [ite_eq_left h]

theorem asmD_node_true (hO : O.Sound) {g : Env → List Param → Expr → List Value → Depth}
    {env : Env} {ps : List Param} {b : Expr}
    (h : ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
      (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstanceA (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P m (capture env (.Forall ps b)) ps vs b = .Stuck) →
      ∃ m, ftinstanceA (asmD G O P (g (capture env (.Forall ps b)) ps b vs)) G O P m (capture env (.Forall ps b)) ps vs b = .Ok true) :
    asmD G O P (.node g) env ps b = some true := by
  rw [asmD]
  dsimp only
  rw [ite_eq_right, ite_eq_left h]
  rintro ⟨vs, _, hvs, m, hm⟩
  obtain ⟨m', hm'⟩ := h vs (fun _ => hvs) fun _ _ => ftinstance_not_stuck hO hm
  cases ftinstance_det hO hm hm'

/-- The truth at a depth whose instances are at depths with more truth has more truth. -/
theorem asmD_node_le (hO : O.Sound) {g g' : Env → List Param → Expr → List Value → Depth}
    (h : ∀ env ps b vs, (asmD G O P (g env ps b vs)).Le (asmD G O P (g' env ps b vs))) :
    (asmD G O P (.node g)).Le (asmD G O P (.node g')) := by
  refine ⟨fun env ps b r hr => ?_, fun env p r hr => ?_⟩
  · obtain ⟨rfl, vs, hwv, hvs, m, hm⟩ | ⟨rfl, ht⟩ := asmD_node_inv hr
    · exact asmD_node_false ⟨vs, hwv, hvs, m, ftinstance_le hO (h _ _ _ _) hm⟩
    · exact asmD_node_true hO fun vs hvs hns => by
        obtain ⟨m, hm⟩ := ht vs hvs fun hp hb ⟨m, hm⟩ => hns hp hb
          ⟨m, (finstance_mono hO (h _ _ _ _) (Int.le_refl m) _ ps vs b).stuck hm⟩
        exact ⟨m, ftinstance_le hO (h _ _ _ _) hm⟩
  · obtain ⟨m, hm⟩ := asmD_node_as_inv hr
    exact asmD_node_as hO (ftruth_le hO (h _ _ _ _) hm)

theorem asmD_zero_le (d : Depth) : (asmD G O P .zero).Le (asmD G O P d) :=
  ⟨fun _ _ _ _ h => by simp [asmD] at h, fun _ _ _ h => by simp [asmD] at h⟩

theorem asmD_join_left (hO : O.Sound) :
    ∀ d d' : Depth, (asmD G O P d).Le (asmD G O P (d.join d'))
  | .zero, _ => asmD_zero_le _
  | .node g, .zero => Asm.Le.refl _
  | .node g, .node g' => by
    rw [Depth.join]
    exact asmD_node_le hO fun env ps b vs => asmD_join_left hO _ _

theorem asmD_join_right (hO : O.Sound) :
    ∀ d d' : Depth, (asmD G O P d').Le (asmD G O P (d.join d'))
  | .zero, _ => Asm.Le.refl _
  | .node g, .zero => asmD_zero_le _
  | .node g, .node g' => by
    rw [Depth.join]
    exact asmD_node_le hO fun env ps b vs => asmD_join_right hO _ _

/-- The truth of a quantifier is the same at the depths that give it one. -/
theorem asmD_det (hO : O.Sound) {d d' : Depth} {env : Env} {ps : List Param} {b : Expr}
    {r r' : Bool} (h : asmD G O P d env ps b = some r) (h' : asmD G O P d' env ps b = some r') :
    r = r' := by
  have h1 := (asmD_join_left hO d d').1 _ _ _ _ h
  have h2 := (asmD_join_right hO d d').1 _ _ _ _ h'
  rw [h1] at h2
  cases h2; rfl

/-- The truth of an assumption is the same at the depths that give it one. -/
theorem asmD_as_det (hO : O.Sound) {d d' : Depth} {env : Env} {p : Expr}
    {r r' : Bool} (h : (asmD G O P d).as env p = some r) (h' : (asmD G O P d').as env p = some r') :
    r = r' := by
  have h1 := (asmD_join_left hO d d').2 _ _ _ h
  have h2 := (asmD_join_right hO d d').2 _ _ _ h'
  rw [h1] at h2
  cases h2; rfl

/-- Capturing the environment of an expression twice captures it once. -/
theorem capture_idem (env : Env) (e : Expr) : capture (capture env e) e = capture env e :=
  Inox.Local.capture_capture (fun _ h => h) env

/-- Capturing the environment of an expression, then of one whose free variables are free in it,
captures the environment of the latter. -/
theorem capture_sub {env : Env} {e a : Expr}
    (hs : ∀ z, occurs_free z a = true → occurs_free z e = true) :
    capture (capture env e) a = capture env a :=
  Inox.Local.capture_capture hs env

/-- What a quantifier captures holds what the types of its parameters read. -/
theorem capture_params (env : Env) (ps : List Param) (b : Expr) :
    capture (capture env (.Forall ps b)) (.Forall ps (.BooleanLiteral true)) =
      capture env (.Forall ps (.BooleanLiteral true)) :=
  capture_sub fun z hz => by
    simp only [occurs_free, Bool.and_false, Bool.or_false] at hz
    simp [occurs_free, hz]

/-- The truth of a quantifier depends on its environment only through what it captures. -/
theorem asmD_capture (d : Depth) (env : Env) (ps : List Param) (b : Expr) :
    asmD G O P d (capture env (.Forall ps b)) ps b = asmD G O P d env ps b := by
  cases d with
  | zero => rfl
  | node g => simp only [asmD]; rw [capture_idem, capture_params]

/-- The truth of an assumption depends on its environment only through what it captures. -/
theorem asmD_as_capture (d : Depth) (env : Env) (p : Expr) :
    (asmD G O P d).as (capture env p) p = (asmD G O P d).as env p := by
  cases d with
  | zero => rfl
  | node g => simp only [asmD]; rw [capture_idem]

/-- The truth of a quantifier at a depth whose instances, of this quantifier, are at depths with
more truth. -/
theorem asmD_node_le_at (hO : O.Sound) {g g' : Env → List Param → Expr → List Value → Depth}
    {env : Env} {ps : List Param} {b : Expr}
    (h : ∀ vs, (asmD G O P (g (capture env (.Forall ps b)) ps b vs)).Le
      (asmD G O P (g' (capture env (.Forall ps b)) ps b vs))) {r : Bool}
    (hr : asmD G O P (.node g) env ps b = some r) : asmD G O P (.node g') env ps b = some r := by
  obtain ⟨rfl, vs, hwv, hvs, m, hm⟩ | ⟨rfl, ht⟩ := asmD_node_inv hr
  · exact asmD_node_false ⟨vs, hwv, hvs, m, ftinstance_le hO (h vs) hm⟩
  · exact asmD_node_true hO fun vs hvs hns => by
      obtain ⟨m, hm⟩ := ht vs hvs fun hp hb ⟨m, hm⟩ => hns hp hb
        ⟨m, (finstance_mono hO (h vs) (Int.le_refl m) _ ps vs b).stuck hm⟩
      exact ⟨m, ftinstance_le hO (h vs) hm⟩

/-- The truth of quantifiers is above their truth at each depth. -/
theorem asmD_le_asmC (hO : O.Sound) (d : Depth) : (asmD G O P d).Le (asmC G O P) := by
  refine ⟨fun env0 ps b r hr => ?_, fun env0 p r hr => ?_⟩
  · rw [← asmD_capture] at hr
    suffices h : asmC G O P (capture env0 (.Forall ps b)) ps b = some r by
      rwa [asmC, asmD_capture] at h
    generalize hE : capture env0 (.Forall ps b) = env at hr ⊢
    have hidem : capture env (.Forall ps b) = env := by rw [← hE, capture_idem]
    have hex : ∃ d, asmD G O P d env ps b ≠ none := ⟨d, by rw [hr]; simp⟩
    have hc := Classical.choose_spec hex
    generalize hd0 : Classical.choose hex = d0 at hc
    cases d0 with
    | zero => rw [asmD] at hc; exact absurd rfl hc
    | node g0 =>
      cases hv : asmD G O P (.node g0) env ps b with
      | none => exact absurd hv hc
      | some r0 =>
        rw [asmD_det hO hr hv, asmC, dstar]
        refine asmD_node_le_at hO (fun vs => ?_) hv
        rw [hidem, dite_eq_left_of_eq_true (eq_true hex)]
        refine Asm.Le.trans ?_ (asmD_join_left hO _ _)
        split
        · next g hg => rw [hd0] at hg; cases hg; exact Asm.Le.refl _
        · next hg => rw [hd0] at hg; cases hg
  · rw [← asmD_as_capture] at hr
    suffices h : (asmC G O P).as (capture env0 p) p = some r by
      rwa [asmC, asmD_as_capture] at h
    generalize hE : capture env0 p = env at hr ⊢
    have hidem : capture env p = env := by rw [← hE, capture_idem]
    have hex : ∃ d, (asmD G O P d).as (capture env p) p ≠ none :=
      ⟨d, by rw [asmD_as_capture, hr]; simp⟩
    have hc := Classical.choose_spec hex
    generalize hd0 : Classical.choose hex = d0 at hc
    cases d0 with
    | zero => exact absurd rfl hc
    | node g0 =>
      cases hv : (asmD G O P (.node g0)).as (capture env p) p with
      | none => exact absurd hv hc
      | some r0 =>
        rw [asmD_as_capture] at hv
        rw [asmD_as_det hO hr hv]
        obtain ⟨m, hm⟩ := asmD_node_as_inv hv
        rw [asmC, dstar]
        refine asmD_node_as hO (m := m) (ftruth_le hO ?_ hm)
        rw [dite_eq_left (show [] = ([] : List Param) ∧ [] = ([] : List Value) ∧
          ∃ d, (asmD G O P d).as (capture env p) p ≠ none from ⟨rfl, rfl, hex⟩)]
        refine Asm.Le.trans ?_ (asmD_join_right hO _ _)
        split
        · next g hg => rw [hd0] at hg; cases hg; exact Asm.Le.refl _
        · next hg => rw [hd0] at hg; cases hg

/-- The truth of quantifiers says what the truth evaluator, reading it, says of a proposition in
what it captures of an environment. -/
theorem asmC_as_of_capture (hO : O.Sound) {env : Env} {p : Expr} {m : Int} {r : Bool}
    (hm : ftruth G O P m (capture env p) p = .Ok r) : (asmC G O P).as env p = some r :=
  (asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P)).2 _ _ _ (asmD_node_as hO hm)

/-- A quantifier is true when each of its instances at values that aren't determined to be of
other types than those of its parameters is, with some fuel. -/
theorem asmC_true_iff (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some true ↔
      ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) → O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstance G O P m (capture env (.Forall ps b)) ps vs b = .Stuck) →
        ∃ m, ftinstance G O P m (capture env (.Forall ps b)) ps vs b = .Ok true := by
  constructor
  · intro h
    rw [asmC, dstar] at h
    obtain ⟨e, -⟩ | ⟨-, ht⟩ := asmD_node_inv h
    · cases e
    · exact fun vs hvs hns => by
        obtain ⟨m, hm⟩ := ht vs hvs fun hp hb ⟨m, hm⟩ => hns hp hb
          ⟨m, (finstance_mono hO (asmD_le_asmC hO _) (Int.le_refl m) _ ps vs b).stuck hm⟩
        exact ⟨m, ftinstance_le hO (asmD_le_asmC hO _) hm⟩
  · intro ht
    exact (asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P)).1 _ _ _ _
      (asmD_node_true hO fun vs hvs hns => ht vs hvs fun hp hb ⟨m, hm⟩ => hns hp hb
        ⟨m, (finstance_mono hO (asmD_le_asmC hO _) (Int.le_refl m) _ ps vs b).stuck hm⟩)

/-- A quantifier is false when one of its instances at values determined to be of the types of
its parameters is, with some fuel. -/
theorem asmC_false_iff (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some false ↔
      ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧ O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
        ∃ m, ftinstance G O P m (capture env (.Forall ps b)) ps vs b = .Ok false := by
  constructor
  · intro h
    rw [asmC, dstar] at h
    obtain ⟨-, vs, hwv, hvs, m, hm⟩ | ⟨e, -⟩ := asmD_node_inv h
    · exact ⟨vs, hwv, hvs, m, ftinstance_le hO (asmD_le_asmC hO _) hm⟩
    · cases e
  · intro hf
    exact (asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P)).1 _ _ _ _
      (asmD_node_false hf)

/-- A proposition evaluates to itself: evaluation doesn't decide it. -/
theorem feval_propForm {A : Asm} {n : Int} {env : Env} {e : Expr}
    (h : propForm e = true) : fevalA A G O P n env e = .Ok (.PropV e (capture env e)) := by
  cases e <;> simp [propForm] at h <;> rw [fevalA]

/-- A quantifier evaluates to itself: evaluation doesn't decide it. -/
theorem feval_forall (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env)
    (ps : List Param) (b : Expr) :
    feval G O P n env (.Forall ps b) = .Ok (.PropV (.Forall ps b) (capture env (.Forall ps b))) := by
  rw [fevalA]

/-- A quantifier holds where its instances at the values of the types of its parameters all
evaluate to `true`. -/
theorem asmC_true (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr}
    (hw : ∀ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps))
    (h : ∀ vs, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true →
      ∃ m, finstance G O P m (capture env (.Forall ps b)) ps vs b = .Ok (.BoolV true)) :
    asmC G O P env ps b = some true :=
  (asmC_true_iff hO).2 fun vs hvs _ => (h vs (hvs (hw vs))).imp fun _ => ftinstance_of_bool

/-- What the truth of a quantifier says of its instances. -/
theorem asmC_inv (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} {r : Bool}
    (h : asmC G O P env ps b = some r) :
    (r = false ∧ ∃ vs, O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) ∧
        O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true ∧
        ∃ m, ftinstance G O P m (capture env (.Forall ps b)) ps vs b = .Ok false) ∨
      (r = true ∧ ∀ vs, (O.WFC (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) →
          O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps = true) →
        (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstance G O P m (capture env (.Forall ps b)) ps vs b = .Stuck) →
        ∃ m, ftinstance G O P m (capture env (.Forall ps b)) ps vs b = .Ok true) := by
  cases r with
  | false => exact .inl ⟨rfl, (asmC_false_iff hO).1 h⟩
  | true => exact .inr ⟨rfl, (asmC_true_iff hO).1 h⟩

/-- A quantifier holds or fails as the truth of quantifiers says. -/
theorem ftruth_forall (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env)
    (ps : List Param) (b : Expr) (r : Bool) :
    ftruth G O P n env (.Forall ps b) = .Ok r ↔ asmC G O P env ps b = some r := by
  rw [ftruthA]
  cases asmC G O P env ps b with
  | none => simp
  | some c => simp

/-- The truth of the assumption of a quantifier is the truth of the quantifier. -/
theorem asmC_as_forall (hO : O.Sound) (env : Env) (ps : List Param) (q : Expr) :
    (asmC G O P).as env (.Forall ps q) = asmC G O P env ps q := by
  cases h : asmC G O P env ps q with
  | some r =>
    have hm : ftruthA (asmD G O P (dstar G O P)) G O P 0 (capture env (.Forall ps q))
        (.Forall ps q) = .Ok r := by
      rw [ftruthA]
      change (match asmC G O P (capture env (.Forall ps q)) ps q with
        | some r => Result.Ok r | none => Result.OutOfFuel) = _
      rw [asmC, asmD_capture]; rw [asmC] at h; rw [h]
    exact (asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P)).2 _ _ _ (asmD_node_as hO hm)
  | none =>
    cases h' : (asmC G O P).as env (.Forall ps q) with
    | none => rfl
    | some r =>
      rw [asmC, dstar] at h'
      obtain ⟨m, hm⟩ := asmD_node_as_inv h'
      rw [ftruthA] at hm
      split at hm
      · next r' hr =>
        cases hm
        rw [asmD_capture] at hr
        rw [(asmD_le_asmC hO _).1 _ _ _ _ hr] at h
        cases h
      · cases hm

/-- The evaluation goes through the assumption of a quantifier where the quantifier holds. -/
theorem feval_assume_forall (hO : O.Sound) (n : Int) (env : Env)
    (ps : List Param) (q b : Expr) :
    feval G O P n env (.PropAssume (.Forall ps q) b) = match asmC G O P env ps q with
      | some true => feval G O P n env b
      | some false => .Stuck
      | none => .OutOfFuel := by
  rw [fevalA, asmC_as_forall hO]; rfl

/-- An expression under the assumption of a quantifier has a value only where the quantifier
holds, and it is the value of the expression. -/
theorem feval_assume_inv (hO : O.Sound) {n : Int} {env : Env} {ps : List Param} {q b : Expr}
    {v : Value} (h : feval G O P n env (.PropAssume (.Forall ps q) b) = .Ok v) :
    asmC G O P env ps q = some true ∧ feval G O P n env b = .Ok v := by
  rw [feval_assume_forall hO] at h
  split at h
  · next hr => exact ⟨hr, h⟩
  · cases h
  · cases h

/-- An expression under the assumption of a proposition has the value of the expression, where it
has one. -/
theorem feval_propAssume_body {A : Asm} {n : Int} {env : Env} {p b : Expr} {v : Value}
    (h : fevalA A G O P n env (.PropAssume p b) = .Ok v) : fevalA A G O P n env b = .Ok v := by
  rw [fevalA] at h
  split at h
  · exact h
  · cases h
  · cases h

end Truth

/-- The graph of no function. -/
abbrev _root_.Inox.Semantics.noGraph : Graph := { call := fun _ => none }

instance : noGraph.Unfolds := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance : noGraph.Reads := ⟨fun _ => rfl⟩

/-- The application of a closure evaluates its body, where the graph answers no application. -/
theorem _root_.Inox.Semantics.fapplyA_closure {A : Asm} {G : Graph} [hG : G.Unfolds] {O : Oracle}
    {P : Program} {n : Int} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars : List Binding} {vs : List Value} :
    fapplyA A G O P n (.ClosureV ps b (.Env tys vars)) vs =
      if _h : n ≤ 0 then .OutOfFuel else
        match bind_all (param_ids ps) vs with
        | .Ok bs => fevalA A G O P (n - 1) (.Env tys (append_env bs vars)) b
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel := by
  unfold fapplyA
  split
  · next h => rw [hG.app] at h; cases h
  · rfl

/-- The application of a value that is no closure is stuck, where the graph answers none. -/
theorem _root_.Inox.Semantics.fapplyA_other {A : Asm} {G : Graph} [hG : G.Unfolds] {O : Oracle}
    {P : Program} {n : Int} {f : Value} {vs : List Value} (hf : ∀ ps b e, f ≠ .ClosureV ps b e) :
    fapplyA A G O P n f vs = .Stuck := by
  unfold fapplyA
  split
  · next h => rw [hG.app] at h; cases h
  · split
    · exact absurd rfl (hf _ _ _)
    · rfl

end Inox.FMono
