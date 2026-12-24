/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Held
public import Inox.Truth
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Held expressions on a graph

A held expression (`heldE B`, `Inox/Joined/HeldExpr.lean`) calls only the functions of `B` and applies
no function value, so it has the same value on every graph that answers none of these
(`held_graph`). The graph that the constraints of a program with quotients are read with answers the
functions that read representations: the invariants and the predicates of refinements that are held
without these have the values on it that they have in the semantics (`invsOn_of_heldOk`,
`refsOn_value`), and their truth on it is their truth in the semantics (`truth_held`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

theorem sub_of {α : Type} {r r' a a' : Result α} (h : r = a) (h' : r' = a') (hs : Sub a a') :
    Sub r r' := h ▸ h' ▸ hs

section
variable {A A' : Asm} {G G' : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  {B : List Id} {n : Int}

local notation "P" => Program.Program fs cs ss is eqs ft
local notation "F" => fevalA A' G' O P n

theorem bool_graph {env : Env} {e : Expr} (h : Sub (fevalA A G O P n env e) (F env e)) :
    Sub (feval_boolA A G O P n env e) (feval_boolA A' G' O P n env e) := by
  refine sub_of (by rw [feval_boolA]) (by rw [feval_boolA]) ?_; sub_step h; exact Sub.refl _

theorem set_graph {env : Env} {e : Expr} (h : Sub (fevalA A G O P n env e) (F env e)) :
    Sub (feval_setA A G O P n env e) (feval_setA A' G' O P n env e) := by
  refine sub_of (by rw [feval_setA]) (by rw [feval_setA]) ?_; sub_step h; exact Sub.refl _

theorem int_graph {env : Env} {e : Expr} (h : Sub (fevalA A G O P n env e) (F env e)) :
    Sub (feval_intA A G O P n env e) (feval_intA A' G' O P n env e) := by
  refine sub_of (by rw [feval_intA]) (by rw [feval_intA]) ?_; sub_step h; exact Sub.refl _

theorem rm_graph {env : Env} {e : Expr} (h : Sub (fevalA A G O P n env e) (F env e)) :
    Sub (feval_rmA A G O P n env e) (feval_rmA A' G' O P n env e) := by
  refine sub_of (by rw [feval_rmA]) (by rw [feval_rmA]) ?_; sub_step h; exact Sub.refl _

theorem string_graph {env : Env} {e : Expr} (h : Sub (fevalA A G O P n env e) (F env e)) :
    Sub (feval_stringA A G O P n env e) (feval_stringA A' G' O P n env e) := by
  refine sub_of (by rw [feval_stringA]) (by rw [feval_stringA]) ?_; sub_step h; exact Sub.refl _

theorem bag_graph {env : Env} {e : Expr} (h : Sub (fevalA A G O P n env e) (F env e)) :
    Sub (feval_bagA A G O P n env e) (feval_bagA A' G' O P n env e) := by
  refine sub_of (by rw [feval_bagA]) (by rw [feval_bagA]) ?_; sub_step h; exact Sub.refl _

theorem list_graph {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Sub (fevalA A G O P n env a) (F env a)) :
    Sub (feval_listA A G O P n env es) (feval_listA A' G' O P n env es) := by
  induction es with
  | nil => refine sub_of (by rw [feval_listA]) (by rw [feval_listA]) ?_; exact Sub.refl _
  | cons e rest ih =>
    refine sub_of (by rw [feval_listA]) (by rw [feval_listA]) ?_
    sub_step (h e List.mem_cons_self)
    sub_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sub.refl _

theorem and_graph {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (fevalA A G O P n env a) (F env a)) :
    Sub (feval_andA A G O P n env es) (feval_andA A' G' O P n env es) := by
  induction es with
  | nil => refine sub_of (by rw [feval_andA]) (by rw [feval_andA]) ?_; exact Sub.refl _
  | cons e rest ih =>
    refine sub_of (by rw [feval_andA]) (by rw [feval_andA]) ?_
    sub_step (bool_graph (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sub.refl _

theorem or_graph {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (fevalA A G O P n env a) (F env a)) :
    Sub (feval_orA A G O P n env es) (feval_orA A' G' O P n env es) := by
  induction es with
  | nil => refine sub_of (by rw [feval_orA]) (by rw [feval_orA]) ?_; exact Sub.refl _
  | cons e rest ih =>
    refine sub_of (by rw [feval_orA]) (by rw [feval_orA]) ?_
    sub_step (bool_graph (h e List.mem_cons_self))
    split
    · exact Sub.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem bag_entries_graph {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (fevalA A G O P n env k) (F env k) ∧ Sub (fevalA A G O P n env c) (F env c)) →
      Sub (feval_bag_entriesA A G O P n env acc es) (feval_bag_entriesA A' G' O P n env acc es)
  | [], acc, _ => by refine sub_of (by rw [feval_bag_entriesA]) (by rw [feval_bag_entriesA]) ?_; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    refine sub_of (by rw [feval_bag_entriesA]) (by rw [feval_bag_entriesA]) ?_
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step (int_graph h1.2)
    split <;> try first | exact Sub.stuck _ | exact Sub.oof _
    exact bag_entries_graph _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem map_entries_graph {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (fevalA A G O P n env k) (F env k) ∧ Sub (fevalA A G O P n env c) (F env c)) →
      Sub (feval_map_entriesA A G O P n env acc es) (feval_map_entriesA A' G' O P n env acc es)
  | [], acc, _ => by refine sub_of (by rw [feval_map_entriesA]) (by rw [feval_map_entriesA]) ?_; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    refine sub_of (by rw [feval_map_entriesA]) (by rw [feval_map_entriesA]) ?_
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step h1.2
    split <;> try first | exact Sub.stuck _ | exact Sub.oof _
    exact map_entries_graph _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem held_body (hB : heldFuns fs B = true) {f g : Id} {tps ps pts r} {body : Expr}
    (hf : B.contains f = true) (hl : lookup_fun fs f = .Ok (.FunDef g tps ps pts r body)) :
    heldE B body = true := by
  have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
  simpa [hl] using this

theorem call_graph_of (hB : heldFuns fs B = true) (hG : ∀ f, B.contains f = true → G f = none)
    (hG' : ∀ f, B.contains f = true → G' f = none)
    (hpred : 0 < n → ∀ e env, heldE B e = true →
      Sub (fevalA A G O P (n - 1) env e) (fevalA A' G' O P (n - 1) env e))
    (f : Id) (hf : B.contains f = true) (tps tenv vs) :
    Sub (fcallA A G O P n f tps tenv vs) (fcallA A' G' O P n f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [fcallA, dite_eq_left_of_eq_true (eq_true h0)]; exact Sub.oof _
  refine sub_of (by rw [fcallA, dite_eq_right_of_eq_false (eq_false h0), hG f hf])
    (by rw [fcallA, dite_eq_right_of_eq_false (eq_false h0), hG' f hf]) ?_
  dsimp only
  cases hl : lookup_fun fs f with
  | Ok fd =>
    obtain ⟨g, tparams, params, pts, rt, body⟩ := fd
    dsimp only
    cases hb : bind_all params vs with
    | Ok bs => exact hpred (by omega) _ _ (held_body hB hf hl)
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _
  | Stuck => exact Sub.stuck _
  | OutOfFuel => exact Sub.oof _

theorem construct_graph (hI : (invNames ss).all B.contains = true)
    (hcall : ∀ f, B.contains f = true → ∀ tps tenv vs,
      Sub (fcallA A G O P n f tps tenv vs) (fcallA A' G' O P n f tps tenv vs))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    Sub (fconstructA A G O P n env c tps vs) (fconstructA A' G' O P n env c tps vs) := by
  refine sub_of (by rw [fconstructA]) (by rw [fconstructA]) ?_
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
/-- One step of the proof of `held_graph`: the subexpressions are smaller than `s`. -/
macro "graph_auto" : tactic => `(tactic| repeat' (first
  | exact Sub.refl _
  | exact Sub.stuck _
  | exact Sub.oof _
  | exact ih _ (by omega) (by simp only [he]) _
  | exact hcall _ (by simp only [he]) _ _ _
  | exact and_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | exact or_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | sub_step (ih _ (by omega) (by simp only [he]) _)
  | sub_step (bool_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (int_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (set_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (bag_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (rm_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (string_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (list_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _)
  | sub_step (bag_entries_graph _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (map_entries_graph _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (hcall _ (by simp only [he]) _ _ _)
  | exact construct_graph hI hcall _ _ _ _
  | sub_step (construct_graph hI hcall _ _ _ _)
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
theorem held_graph_step (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hpred : 0 < n → ∀ e env, heldE B e = true →
      Sub (fevalA A G O P (n - 1) env e) (fevalA A' G' O P (n - 1) env e)) :
    ∀ e env, heldE B e = true → Sub (fevalA A G O P n env e) (F env e) := by
  have hcall := call_graph_of hB hG hG' hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → heldE B e = true → ∀ env,
      Sub (fevalA A G O P n env e) (F env e) from
    fun e env he => h _ e (Nat.lt_succ_self _) he env
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he env
    cases e <;> (simp at hs) <;> simp only [heldE, Bool.and_eq_true] at he <;>
      (try exact absurd he Bool.false_ne_true) <;> refine sub_of (by rw [fevalA]) (by rw [fevalA]) ?_ <;> graph_auto

end

theorem held_graph_k {A A' : Asm} {G G' : Graph} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env, heldE B e = true →
      Sub (fevalA A G O (.Program fs cs ss is eqs ft) n env e)
        (fevalA A' G' O (.Program fs cs ss is eqs ft) n env e)
  | 0 => fun _ hn => held_graph_step hB hI hG hG' fun h => absurd h (by omega)
  | k + 1 => fun _ hn => held_graph_step hB hI hG hG' fun _ => held_graph_k hB hI hG hG' k _ (by omega)

/-- A held expression has the same value on any two graphs that answer none of the functions that it
may call. -/
theorem held_graph {A A' : Asm} {G G' : Graph} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    {n : Int} {env : Env} {e : Expr} (he : heldE B e = true) {v : Value}
    (h : fevalA A G O (.Program fs cs ss is eqs ft) n env e = .Ok v) :
    fevalA A' G' O (.Program fs cs ss is eqs ft) n env e = .Ok v :=
  held_graph_k hB hI hG hG' _ n (Nat.le_refl _) e env he v h

/-- `heldOk` with functions that the graph `Gs` answers none of. -/
def HeldOn (Gs : Graph) (fs : List FunDef) : Prop :=
  ∀ f, (heldSet fs).contains f = true → Gs f = none

section
variable {Gs : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}

local notation "P" => Program.Program fs cs ss is eqs ft

/-- A held expression has the value without a graph that it has on the graph. -/
theorem value_held (h : heldOk fs ss = true) (hG : HeldOn Gs fs) {E : Env} {p : Expr}
    (hp : heldE (heldSet fs) p = true) {fuel : Int} {v : Value}
    (he : feval Gs O P fuel E p = .Ok v) : feval noGraph O P fuel E p = .Ok v := by
  simp only [heldOk, Bool.and_eq_true] at h
  exact held_graph h.1 h.2 hG (fun _ _ => rfl) hp he

end

end Inox.Joined
