/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BoolInv
import Inox.FLocal

/-!
# Evaluations that assume no proposition

The evaluator of the proofs (`fevalA`) differs from that of the semantics (`eval`) only where it
goes through the assumption of a proposition (`PropAssume`), and so, without a graph, also where
it applies a closure or calls an uninterpreted function, whose bodies the program doesn't give.
A held expression (`heldE B`, `Inox/Joined/HeldExpr.lean`) does none of these. Where the
functions of `B` have held bodies and the invariants of the sorts are of `B` (`heldOk`), a held
expression has in the evaluator of the proofs, without a graph and
whatever the truth of quantifiers, the value that it has in the semantics (`eval_held`).

So the invariants of the sorts have the same values in both evaluators (`invsHeld_of_heldOk`),
and so do the predicates of refinements that are held (`refsHeld_of_heldOk`), whatever the
values that they are evaluated at.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

section
variable {A : Asm} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {B : List Id} {n : Int}

local notation "P" => Program.Program fs cs ss is eqs ft
local notation "F" => fevalA A noGraph O P n

theorem held_body (hB : heldFuns fs B = true) {f g : Id} {tps ps} {body : Expr} (hf : B.contains f = true) (hl : lookup_fun fs f = .Ok (.FunDef g tps ps body)) :
    heldE B body = true := by
  have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
  simpa [hl] using this

theorem bool_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_bool O P n env e) (feval_boolA A noGraph O P n env e) := by
  rw [feval_boolA, eval_bool]; sub_step h; exact Sub.refl _

theorem set_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_set O P n env e) (feval_setA A noGraph O P n env e) := by
  rw [feval_setA, eval_set]; sub_step h; exact Sub.refl _

theorem int_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_int O P n env e) (feval_intA A noGraph O P n env e) := by
  rw [feval_intA, eval_int]; sub_step h; exact Sub.refl _

theorem rm_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_rm O P n env e) (feval_rmA A noGraph O P n env e) := by
  rw [feval_rmA, eval_rm]; sub_step h; exact Sub.refl _

theorem string_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_string O P n env e) (feval_stringA A noGraph O P n env e) := by
  rw [feval_stringA, eval_string]; sub_step h; exact Sub.refl _

theorem bag_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_bag O P n env e) (feval_bagA A noGraph O P n env e) := by
  rw [feval_bagA, eval_bag]; sub_step h; exact Sub.refl _

theorem list_held {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Sub (eval O P n env a) (F env a)) :
    Sub (eval_list O P n env es) (feval_listA A noGraph O P n env es) := by
  induction es with
  | nil => rw [feval_listA, eval_list]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_listA, eval_list]
    sub_step (h e List.mem_cons_self)
    sub_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sub.refl _

theorem and_held {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (eval O P n env a) (F env a)) :
    Sub (eval_and O P n env es) (feval_andA A noGraph O P n env es) := by
  induction es with
  | nil => rw [feval_andA, eval_and]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_andA, eval_and]
    sub_step (bool_held (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sub.refl _

theorem or_held {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (eval O P n env a) (F env a)) :
    Sub (eval_or O P n env es) (feval_orA A noGraph O P n env es) := by
  induction es with
  | nil => rw [feval_orA, eval_or]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_orA, eval_or]
    sub_step (bool_held (h e List.mem_cons_self))
    split
    · exact Sub.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem bag_entries_held {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (eval O P n env k) (F env k) ∧ Sub (eval O P n env c) (F env c)) →
      Sub (eval_bag_entries O P n env acc es) (feval_bag_entriesA A noGraph O P n env acc es)
  | [], acc, _ => by rw [feval_bag_entriesA, eval_bag_entries]; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entriesA, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step (int_held h1.2)
    sub_step (Sub.refl _)
    exact bag_entries_held _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem map_entries_held {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (eval O P n env k) (F env k) ∧ Sub (eval O P n env c) (F env c)) →
      Sub (eval_map_entries O P n env acc es) (feval_map_entriesA A noGraph O P n env acc es)
  | [], acc, _ => by rw [feval_map_entriesA, eval_map_entries]; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entriesA, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step h1.2
    sub_step (Sub.refl _)
    exact map_entries_held _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem call_held_of (hB : heldFuns fs B = true)
    (hpred : 0 < n → ∀ e env, heldE B e = true →
      Sub (eval O P (n - 1) env e) (fevalA A noGraph O P (n - 1) env e))
    (f : Id) (hf : B.contains f = true) (tps tenv vs) :
    Sub (call O P n f tps tenv vs) (fcallA A noGraph O P n f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [call, dite_eq_left_of_eq_true (eq_true h0)]; exact Sub.oof _
  rw [fcallA, call, dite_eq_right_of_eq_false (eq_false h0),
    dite_eq_right_of_eq_false (eq_false h0)]
  dsimp only
  cases hl : lookup_fun fs f with
  | Ok fd =>
    obtain ⟨g, tparams, params, body⟩ := fd
    dsimp only
    cases hb : bind_all params vs with
    | Ok bs => exact hpred (by omega) _ _ (held_body hB hf hl)
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _
  | Stuck => exact Sub.stuck _
  | OutOfFuel => exact Sub.oof _

theorem construct_held (hI : (invNames ss).all B.contains = true)
    (hcall : ∀ f, B.contains f = true → ∀ tps tenv vs,
      Sub (call O P n f tps tenv vs) (fcallA A noGraph O P n f tps tenv vs))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    Sub (construct O P n env c tps vs) (fconstructA A noGraph O P n env c tps vs) := by
  rw [fconstructA, construct]
  dsimp only
  cases lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    dsimp only
    cases hs : lookup_sort ss s with
    | Ok srt =>
      obtain ⟨s0, tps0, inv, eq⟩ := srt
      cases inv with
      | none => exact Sub.refl _
      | some inv =>
        dsimp only
        have hm : B.contains inv = true :=
          List.all_eq_true.mp hI inv (lookup_sort_inv hs)
        sub_step (hcall inv hm _ _ _)
        exact Sub.refl _
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _
  | Stuck => exact Sub.stuck _
  | OutOfFuel => exact Sub.oof _

set_option hygiene false in
/-- One step of the proof of `eval_held`: the subexpressions are smaller than `s`. -/
macro "held_auto" : tactic => `(tactic| repeat' (first
  | exact Sub.refl _
  | exact Sub.stuck _
  | exact Sub.oof _
  | exact ih _ (by omega) (by simp only [he]) _
  | exact hcall _ (by simp only [he]) _ _ _
  | exact and_held fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | exact or_held fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | sub_step (ih _ (by omega) (by simp only [he]) _)
  | sub_step (bool_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (int_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (set_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (bag_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (rm_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (string_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (list_held fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _)
  | sub_step (bag_entries_held _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (map_entries_held _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (hcall _ (by simp only [he]) _ _ _)
  | exact construct_held hI hcall _ _ _ _
  | sub_step (construct_held hI hcall _ _ _ _)
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
theorem eval_held_step (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true)
    (hpred : 0 < n → ∀ e env, heldE B e = true →
      Sub (eval O P (n - 1) env e) (fevalA A noGraph O P (n - 1) env e)) :
    ∀ e env, heldE B e = true → Sub (eval O P n env e) (F env e) := by
  have hcall := call_held_of hB hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → heldE B e = true → ∀ env,
      Sub (eval O P n env e) (F env e) from
    fun e env he => h _ e (Nat.lt_succ_self _) he env
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he env
    cases e <;> (try simp at hs) <;> simp only [heldE, Bool.and_eq_true] at he <;>
      (try exact absurd he Bool.false_ne_true) <;> rw [eval, fevalA] <;> held_auto

end

theorem eval_held_k {A : Asm} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env, heldE B e = true →
      Sub (eval O (.Program fs cs ss is eqs ft) n env e)
        (fevalA A noGraph O (.Program fs cs ss is eqs ft) n env e)
  | 0 => fun _ hn => eval_held_step hB hI fun h => absurd h (by omega)
  | k + 1 => fun _ hn => eval_held_step hB hI fun _ => eval_held_k hB hI k _ (by omega)

/-- A held expression has, in the evaluator of the proofs without a graph and whatever the truth
of quantifiers, the value that it has in the semantics, where the functions that it may call
have held bodies and the invariants of the sorts are among them. -/
theorem eval_held {A : Asm} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true) {n : Int} {env : Env}
    {e : Expr} (he : heldE B e = true) {v : Value}
    (h : eval O (.Program fs cs ss is eqs ft) n env e = .Ok v) :
    fevalA A noGraph O (.Program fs cs ss is eqs ft) n env e = .Ok v :=
  eval_held_k hB hI _ n (Nat.le_refl _) e env he v h

/-- A call of a function of `B` has the same value in both evaluators. -/
theorem call_held {A : Asm} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true) {n : Int} {f : Id}
    (hf : B.contains f = true) {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    {v : Value} (h : call O (.Program fs cs ss is eqs ft) n f tps tenv vs = .Ok v) :
    fcallA A noGraph O (.Program fs cs ss is eqs ft) n f tps tenv vs = .Ok v :=
  call_held_of hB (fun _ _ _ he _ h => eval_held hB hI he h) f hf tps tenv vs v h

/-- Where `heldOk` holds of the functions and the sorts of a program, the invariants of its
sorts have the same values in both evaluators, at any values. -/
theorem invsHeld_of_heldOk {O : Oracle} {fs cs ss is eqs ft} (h : heldOk fs ss = true) :
    InvsHeld O (.Program fs cs ss is eqs ft) := by
  simp only [heldOk, Bool.and_eq_true] at h
  intro s s0 tps f eq hs fuel targs tenv vs r hc
  exact call_held h.1 h.2 (List.all_eq_true.mp h.2 f (lookup_sort_inv hs)) hc

/-- Where `heldOk` holds of the functions and the sorts of a program, the predicates of
refinements that are held with the functions of `heldSet` have the same values in both
evaluators (`RefsHeld`). -/
theorem refsHeld_of_heldOk {O : Oracle} {fs cs ss is eqs ft} (h : heldOk fs ss = true) :
    RefsHeld O (.Program fs cs ss is eqs ft) (heldSet fs) := by
  simp only [heldOk, Bool.and_eq_true] at h
  intro E p hp fuel w he
  exact eval_held h.1 h.2 hp he

/-- Where `heldOk` holds of the functions and the sorts of a program, a predicate of a refinement
that is held has the same values in both evaluators, at any value and in any environment. -/
theorem refHeld_of_heldOk {O : Oracle} {fs cs ss is eqs ft} (h : heldOk fs ss = true)
    {p : Expr} (hp : heldE (heldSet fs) p = true) {E : Env} {fuel : Int} {w : Value}
    (he : eval O (.Program fs cs ss is eqs ft) fuel E p = .Ok w) :
    feval noGraph O (.Program fs cs ss is eqs ft) fuel E p = .Ok w := by
  simp only [heldOk, Bool.and_eq_true] at h
  exact eval_held h.1 h.2 hp he

end Inox.Joined

namespace Inox.Joined

open Inox.Semantics

/-- The predicates of refinements that aren't held may not have the same values in both
evaluators, whatever the program: the predicate `assume (∀ x : Int. false) in true` of a
refinement of the integers evaluates to `true` in the semantics, which goes through the
assumption, so that `0` has the refinement, and the evaluator of the proofs is stuck on it, since
the quantifier fails. So `RefsHeld` is about the predicates that are held. -/
theorem not_refsHeldAll {O : Oracle} (hO : O.Sound) (P : Program) :
    ¬ ∀ E y U p v, O.has_type P E v (.RefinementType y U p) = true → ∀ fuel w,
      eval O P fuel (env_bind E y v) p = .Ok w →
        feval noGraph O P fuel (env_bind E y v) p = .Ok w := by
  intro h
  let x : Id := "x"
  let q : Expr := .Forall [.Param x .IntegerType] (.BooleanLiteral false)
  let p : Expr := .PropAssume q (.BooleanLiteral true)
  let E : Env := .Env [] []
  have hev : eval O P 1 (env_bind E x (.IntV 0)) p = .Ok (.BoolV true) := by
    simp [p, eval]
  have hpw : ∀ env vs, O.WF (.params_have_types P env vs [.Param x .IntegerType]) := by
    intro env vs
    match vs with
    | [] => wf_leaf
    | v :: rest =>
      exact Oracle.WF.params_cons (by wf_leaf) (by cases rest <;> wf_leaf)
  have hhw : O.WF (.holds P (env_bind E x (.IntV 0)) p) :=
    Oracle.WF.intro fun qa _ => by
      simp only [Oracle.rhsWith]
      rw [decide_eq_decide]
      constructor <;> intro _ <;> exact ⟨1, .BoolV true, by simp [hev, value_holds_with]⟩
  have hiw : O.Det (.has_type P E (.IntV 0) .IntegerType) true := Oracle.Det.leaf fun _ _ => rfl
  have htw : O.WF (.has_type P E (.IntV 0) (.RefinementType x .IntegerType p)) :=
    wf_refinement hiw fun _ => hhw
  have ht : O.has_type P E (.IntV 0) (.RefinementType x .IntegerType p) = true := by
    rw [hO.has_type _ _ _ _ htw, Bool.and_eq_true]
    refine ⟨hO.det hiw, ?_⟩
    rw [hO.holds _ _ _ hhw]
    simp only [decide_eq_true_eq]
    exact ⟨1, .BoolV true, by simp [hev, value_holds]⟩
  have hf := h E x .IntegerType p (.IntV 0) ht 1 _ hev
  have hq : asmC noGraph O P (env_bind E x (.IntV 0)) [.Param x .IntegerType]
      (.BooleanLiteral false) = some false :=
    Inox.FLocal.asmC_false hO (hpw _) ⟨[.IntV 0], by
      rw [hO.params_have_types _ _ _ _ (hpw _ _)]
      simp (disch := wf_leaf) [hO.has_type, hO.params_have_types],
      1, by simp [E, env_bind, finstanceA, fevalA, bind_all, param_ids, capture]⟩
  rw [Inox.FMono.feval_assume_forall, hq] at hf
  cases hf

end Inox.Joined

