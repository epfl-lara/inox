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
    le_step (Inox.Bridge.le_bag_set hO hve)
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
    le_step (Inox.Bridge.le_map_put hO hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_assumed (hA : A.Le A') (env : Env) (pred : Expr) {x y : Result Value} (h : Le x y) :
    Le (match assumedA A env pred with
        | Option.some true => x
        | Option.some false => Result.Stuck
        | Option.none => (Result.OutOfFuel : Result Value))
      (match assumedA A' env pred with
        | Option.some true => y
        | Option.some false => Result.Stuck
        | Option.none => Result.OutOfFuel) := by
  cases h' : assumedA A env pred with
  | none => exact Or.inl rfl
  | some r =>
    have e : assumedA A' env pred = some r := by
      cases pred <;> first
        | exact hA _ _ _ _ h'
        | exact h'
    rw [e]
    cases r
    · exact Le.refl _
    · exact h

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
      obtain ⟨g, tparams, params, body⟩ := fd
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
  | exact le_assumed hA _ _ (ih _ (by omega) _)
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
  | rw [fconstructA, fconstructA]
  | split
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem feval_step (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (fevalA A G O P (n - 1) env e) (fevalA A' G O P (m - 1) env e)) :
    ∀ e env, Le (fevalA A G O P n env e) (fevalA A' G O P m env e) := by
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve : ∀ a b, Inox.Bridge.VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      Le (fevalA A G O P n env e) (fevalA A' G O P m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e <;> (try simp at hs) <;> rw [fevalA, fevalA] <;> mono_auto

theorem feval_mono_all_k (hO : O.Sound) (hA : A.Le A') :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env,
      Le (fevalA A G O P n env e) (fevalA A' G O P m env e)
  | 0 => fun _ _ hn hnm => feval_step hO hA hnm (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm =>
    feval_step hO hA hnm (fun _ => feval_mono_all_k hO hA k _ _ (by omega) (by omega))

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem feval_mono_allA (hO : O.Sound) (hA : A.Le A') (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (fevalA A G O P n env e) (fevalA A' G O P m env e) :=
  feval_mono_all_k hO hA _ n m (Nat.le_refl _) hnm e env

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

theorem fpred_mono_all (hO : O.Sound) (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (fevalA A G O P (n - 1) env e) (fevalA A G O P (m - 1) env e) :=
  fpred_mono_allA hO (Asm.Le.refl A) hnm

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

theorem finstance_le {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n : Int}
    {env : Env} {ps : List Param} {vs : List Value} {b : Expr} {v : Value}
    (h : finstanceA A G O P n env ps vs b = .Ok v) :
    finstanceA A' G O P n env ps vs b = .Ok v :=
  (finstance_mono hO hA (Int.le_refl n) env ps vs b).ok h

theorem finstance_det {A : Asm} (hO : O.Sound) {n m : Int}
    {env : Env} {ps : List Param} {vs : List Value} {b : Expr} {v v' : Value}
    (h : finstanceA A G O P n env ps vs b = .Ok v) (h' : finstanceA A G O P m env ps vs b = .Ok v') :
    v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (finstance_mono hO (Asm.Le.refl A) hnm env ps vs b).ok h
    rw [h'] at this; cases this; rfl
  · have := (finstance_mono hO (Asm.Le.refl A) hnm env ps vs b).ok h'
    rw [h] at this; cases this; rfl

theorem fevalA_le {A A' : Asm} (hO : O.Sound) (hA : A.Le A') {n : Int} {env : Env} {e : Expr}
    {v : Value} (h : fevalA A G O P n env e = .Ok v) : fevalA A' G O P n env e = .Ok v :=
  (feval_mono_allA hO hA (Int.le_refl n) e env).ok h

/-- What the truth at a depth says of a quantifier. -/
theorem asmD_node_inv {g : Env → List Param → Expr → List Value → Depth} {env : Env}
    {ps : List Param} {b : Expr} {r : Bool} (h : asmD G O P (.node g) env ps b = some r) :
    (∀ vs, O.WF (.params_have_types P env vs ps)) ∧
      ((r = false ∧ ∃ vs, O.params_have_types P env vs ps = true ∧
          ∃ m, finstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Ok (.BoolV false)) ∨
        (r = true ∧ ∀ vs, O.params_have_types P env vs ps = true →
          ∃ m, finstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Ok (.BoolV true))) := by
  rw [asmD] at h
  dsimp only at h
  split at h
  · next hw =>
    refine ⟨hw, ?_⟩
    split at h
    · next hf => cases h; exact .inl ⟨rfl, hf⟩
    · split at h
      · next ht => cases h; exact .inr ⟨rfl, ht⟩
      · cases h
  · cases h

theorem asmD_node_false {g : Env → List Param → Expr → List Value → Depth} {env : Env}
    {ps : List Param} {b : Expr} (hw : ∀ vs, O.WF (.params_have_types P env vs ps))
    (h : ∃ vs, O.params_have_types P env vs ps = true ∧
      ∃ m, finstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Ok (.BoolV false)) :
    asmD G O P (.node g) env ps b = some false := by
  rw [asmD]
  dsimp only
  rw [if_pos hw, if_pos h]

theorem asmD_node_true (hO : O.Sound) {g : Env → List Param → Expr → List Value → Depth}
    {env : Env} {ps : List Param} {b : Expr} (hw : ∀ vs, O.WF (.params_have_types P env vs ps))
    (h : ∀ vs, O.params_have_types P env vs ps = true →
      ∃ m, finstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Ok (.BoolV true)) :
    asmD G O P (.node g) env ps b = some true := by
  rw [asmD]
  dsimp only
  rw [if_pos hw, if_neg, if_pos h]
  rintro ⟨vs, hvs, m, hm⟩
  obtain ⟨m', hm'⟩ := h vs hvs
  cases finstance_det hO hm hm'

/-- The truth at a depth whose instances are at depths with more truth has more truth. -/
theorem asmD_node_le (hO : O.Sound) {g g' : Env → List Param → Expr → List Value → Depth}
    (h : ∀ env ps b vs, (asmD G O P (g env ps b vs)).Le (asmD G O P (g' env ps b vs))) :
    (asmD G O P (.node g)).Le (asmD G O P (.node g')) := by
  intro env ps b r hr
  obtain ⟨hw, ⟨rfl, vs, hvs, m, hm⟩ | ⟨rfl, ht⟩⟩ := asmD_node_inv hr
  · exact asmD_node_false hw ⟨vs, hvs, m, finstance_le hO (h _ _ _ _) hm⟩
  · exact asmD_node_true hO hw fun vs hvs => by
      obtain ⟨m, hm⟩ := ht vs hvs
      exact ⟨m, finstance_le hO (h _ _ _ _) hm⟩

/-- A depth with the truth of two depths. -/
def _root_.Inox.Semantics.Depth.join : Depth → Depth → Depth
  | .zero, d => d
  | .node g, .zero => .node g
  | .node g, .node g' => .node fun env ps b vs => (g env ps b vs).join (g' env ps b vs)

theorem asmD_join_left (hO : O.Sound) :
    ∀ d d' : Depth, (asmD G O P d).Le (asmD G O P (d.join d'))
  | .zero, _ => fun _ _ _ _ h => by rw [asmD] at h; cases h
  | .node g, .zero => Asm.Le.refl _
  | .node g, .node g' => by
    rw [Depth.join]
    exact asmD_node_le hO fun env ps b vs => asmD_join_left hO _ _

theorem asmD_join_right (hO : O.Sound) :
    ∀ d d' : Depth, (asmD G O P d').Le (asmD G O P (d.join d'))
  | .zero, _ => Asm.Le.refl _
  | .node g, .zero => fun _ _ _ _ h => by rw [asmD] at h; cases h
  | .node g, .node g' => by
    rw [Depth.join]
    exact asmD_node_le hO fun env ps b vs => asmD_join_right hO _ _

/-- The truth of a quantifier is the same at the depths that give it one. -/
theorem asmD_det (hO : O.Sound) {d d' : Depth} {env : Env} {ps : List Param} {b : Expr}
    {r r' : Bool} (h : asmD G O P d env ps b = some r) (h' : asmD G O P d' env ps b = some r') :
    r = r' := by
  have h1 := asmD_join_left hO d d' _ _ _ _ h
  have h2 := asmD_join_right hO d d' _ _ _ _ h'
  rw [h1] at h2
  cases h2; rfl

/-- The truth of a quantifier at a depth depends on the depths of its instances only. -/
theorem asmD_node_congr (hO : O.Sound) {g g' : Env → List Param → Expr → List Value → Depth}
    {env : Env} {ps : List Param} {b : Expr} (h : ∀ vs, g env ps b vs = g' env ps b vs) {r : Bool}
    (hr : asmD G O P (.node g) env ps b = some r) : asmD G O P (.node g') env ps b = some r := by
  obtain ⟨hw, ⟨rfl, vs, hvs, m, hm⟩ | ⟨rfl, ht⟩⟩ := asmD_node_inv hr
  · exact asmD_node_false hw ⟨vs, hvs, m, by rw [← h]; exact hm⟩
  · exact asmD_node_true hO hw fun vs hvs => by
      obtain ⟨m, hm⟩ := ht vs hvs
      exact ⟨m, by rw [← h]; exact hm⟩

/-- The truth of quantifiers is above their truth at each depth. -/
theorem asmD_le_asmC (hO : O.Sound) (d : Depth) : (asmD G O P d).Le (asmC G O P) := by
  intro env ps b r hr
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
      refine asmD_node_congr hO (fun vs => ?_) hv
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      split
      · next g hg => rw [hd0] at hg; cases hg; rfl
      · next hg => rw [hd0] at hg; cases hg

/-- A value with the truth of quantifiers at a depth is a value with their truth. -/
theorem feval_of_depth (hO : O.Sound) {d : Depth} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : fevalA (asmD G O P d) G O P n env e = .Ok v) : feval G O P n env e = .Ok v :=
  fevalA_le hO (asmD_le_asmC hO d) h

/-- The values with the truth of quantifiers are values with their truth at a depth. -/
theorem feval_depth (G : Graph) (O : Oracle) (P : Program) :
    ∃ d, ∀ n env e, feval G O P n env e = fevalA (asmD G O P d) G O P n env e :=
  ⟨dstar G O P, fun _ _ _ => rfl⟩

/-- A quantifier is true when each of its instances at values of the types of its parameters is,
with some fuel. -/
theorem asmC_true_iff (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some true ↔ (∀ vs, O.WF (.params_have_types P env vs ps)) ∧
      ∀ vs, O.params_have_types P env vs ps = true →
        ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV true) := by
  constructor
  · intro h
    rw [asmC, dstar] at h
    obtain ⟨hw, ⟨e, -⟩ | ⟨-, ht⟩⟩ := asmD_node_inv h
    · cases e
    · exact ⟨hw, fun vs hvs => by
        obtain ⟨m, hm⟩ := ht vs hvs
        exact ⟨m, finstance_le hO (asmD_le_asmC hO _) hm⟩⟩
  · rintro ⟨hw, ht⟩
    exact asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P) _ _ _ _
      (asmD_node_true hO hw ht)

/-- A quantifier is false when one of its instances at values of the types of its parameters is,
with some fuel. -/
theorem asmC_false_iff (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} :
    asmC G O P env ps b = some false ↔ (∀ vs, O.WF (.params_have_types P env vs ps)) ∧
      ∃ vs, O.params_have_types P env vs ps = true ∧
        ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV false) := by
  constructor
  · intro h
    rw [asmC, dstar] at h
    obtain ⟨hw, ⟨-, vs, hvs, m, hm⟩ | ⟨e, -⟩⟩ := asmD_node_inv h
    · exact ⟨hw, vs, hvs, m, finstance_le hO (asmD_le_asmC hO _) hm⟩
    · cases e
  · rintro ⟨hw, hf⟩
    exact asmD_le_asmC hO (.node fun _ _ _ _ => dstar G O P) _ _ _ _
      (asmD_node_false hw hf)

/-- A quantifier evaluates to itself: evaluation doesn't decide it. -/
theorem feval_forall (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env)
    (ps : List Param) (b : Expr) :
    feval G O P n env (.Forall ps b) = .Ok (.PropV (.Forall ps b) env) := by
  rw [fevalA]

/-- The evaluation goes through the assumption of a quantifier where the quantifier holds. -/
theorem feval_assume_forall (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env)
    (ps : List Param) (q b : Expr) :
    feval G O P n env (.PropAssume (.Forall ps q) b) = match asmC G O P env ps q with
      | some true => feval G O P n env b
      | some false => .Stuck
      | none => .OutOfFuel := by
  rw [fevalA]; rfl

/-- An expression under the assumption of a quantifier has a value only where the quantifier
holds, and it is the value of the expression. -/
theorem feval_assume_inv {n : Int} {env : Env} {ps : List Param} {q b : Expr} {v : Value}
    (h : feval G O P n env (.PropAssume (.Forall ps q) b) = .Ok v) :
    asmC G O P env ps q = some true ∧ feval G O P n env b = .Ok v := by
  rw [feval_assume_forall] at h
  split at h
  · next hr => exact ⟨hr, h⟩
  · cases h
  · cases h

/-- A quantifier holds where its instances at the values of the types of its parameters all
evaluate to `true`. -/
theorem asmC_true (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr}
    (hw : ∀ vs, O.WF (.params_have_types P env vs ps))
    (h : ∀ vs, O.params_have_types P env vs ps = true →
      ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV true)) :
    asmC G O P env ps b = some true :=
  (asmC_true_iff hO).2 ⟨hw, h⟩

/-- A quantifier fails where an instance at values of the types of its parameters evaluates to
`false`. -/
theorem asmC_false (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr}
    (hw : ∀ vs, O.WF (.params_have_types P env vs ps))
    (h : ∃ vs, O.params_have_types P env vs ps = true ∧
      ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV false)) :
    asmC G O P env ps b = some false :=
  (asmC_false_iff hO).2 ⟨hw, h⟩

/-- What the truth of a quantifier says of its instances. -/
theorem asmC_inv (hO : O.Sound) {env : Env} {ps : List Param} {b : Expr} {r : Bool}
    (h : asmC G O P env ps b = some r) :
    (∀ vs, O.WF (.params_have_types P env vs ps)) ∧
      ((r = false ∧ ∃ vs, O.params_have_types P env vs ps = true ∧
          ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV false)) ∨
        (r = true ∧ ∀ vs, O.params_have_types P env vs ps = true →
          ∃ m, finstance G O P m env ps vs b = .Ok (.BoolV true))) := by
  cases r with
  | false => exact ⟨((asmC_false_iff hO).1 h).1, .inl ⟨rfl, ((asmC_false_iff hO).1 h).2⟩⟩
  | true => exact ⟨((asmC_true_iff hO).1 h).1, .inr ⟨rfl, ((asmC_true_iff hO).1 h).2⟩⟩

end Truth

/-- The graph of no function. -/
abbrev _root_.Inox.Semantics.noGraph : Graph := fun _ => none

end Inox.FMono
