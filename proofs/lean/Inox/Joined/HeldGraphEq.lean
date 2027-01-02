/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HeldGraph
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Held expressions have equal results on two graphs

`held_graph` (`Inox/Joined/HeldGraph.lean`) says that a held expression has on a graph each value that it
has on another, where neither answers the functions that it may call. Here its results are equal,
whether values or not (`held_graph_eq`): it gets stuck on one where it gets stuck on the other, which the
truth of a quantifier of a program whose functions are partial needs, where it skips the instances that
get stuck.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

macro "eq_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> rw [← $h, heq] <;> try dsimp only))

theorem sub_of_eq {α : Type} {r r' a a' : Result α} (h : r = a) (h' : r' = a') (hs : a = a') :
    r = r' := h ▸ h' ▸ hs

section
variable {A A' : Asm} {G G' : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  {Q : Id → Bool} {B : List Id} {n : Int}

local notation "P" => Program.Program fs cs ss is eqs ft
local notation "F" => fevalA A' G' O P n

theorem bool_graph_eq {env : Env} {e : Expr} (h : (fevalA A G O P n env e) = (F env e)) :
    (feval_boolA A G O P n env e) = (feval_boolA A' G' O P n env e) := by
  refine sub_of_eq (by rw [feval_boolA]) (by rw [feval_boolA]) ?_; eq_step h

theorem set_graph_eq {env : Env} {e : Expr} (h : (fevalA A G O P n env e) = (F env e)) :
    (feval_setA A G O P n env e) = (feval_setA A' G' O P n env e) := by
  refine sub_of_eq (by rw [feval_setA]) (by rw [feval_setA]) ?_; eq_step h

theorem int_graph_eq {env : Env} {e : Expr} (h : (fevalA A G O P n env e) = (F env e)) :
    (feval_intA A G O P n env e) = (feval_intA A' G' O P n env e) := by
  refine sub_of_eq (by rw [feval_intA]) (by rw [feval_intA]) ?_; eq_step h

theorem rm_graph_eq {env : Env} {e : Expr} (h : (fevalA A G O P n env e) = (F env e)) :
    (feval_rmA A G O P n env e) = (feval_rmA A' G' O P n env e) := by
  refine sub_of_eq (by rw [feval_rmA]) (by rw [feval_rmA]) ?_; eq_step h

theorem string_graph_eq {env : Env} {e : Expr} (h : (fevalA A G O P n env e) = (F env e)) :
    (feval_stringA A G O P n env e) = (feval_stringA A' G' O P n env e) := by
  refine sub_of_eq (by rw [feval_stringA]) (by rw [feval_stringA]) ?_; eq_step h

theorem bag_graph_eq {env : Env} {e : Expr} (h : (fevalA A G O P n env e) = (F env e)) :
    (feval_bagA A G O P n env e) = (feval_bagA A' G' O P n env e) := by
  refine sub_of_eq (by rw [feval_bagA]) (by rw [feval_bagA]) ?_; eq_step h

theorem list_graph_eq {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, (fevalA A G O P n env a) = (F env a)) :
    (feval_listA A G O P n env es) = (feval_listA A' G' O P n env es) := by
  induction es with
  | nil => refine sub_of_eq (by rw [feval_listA]) (by rw [feval_listA]) ?_; rfl
  | cons e rest ih =>
    refine sub_of_eq (by rw [feval_listA]) (by rw [feval_listA]) ?_
    eq_step (h e List.mem_cons_self)
    eq_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem and_graph_eq {env : Env} {es : List Expr} (h : ∀ a ∈ es, (fevalA A G O P n env a) = (F env a)) :
    (feval_andA A G O P n env es) = (feval_andA A' G' O P n env es) := by
  induction es with
  | nil => refine sub_of_eq (by rw [feval_andA]) (by rw [feval_andA]) ?_; rfl
  | cons e rest ih =>
    refine sub_of_eq (by rw [feval_andA]) (by rw [feval_andA]) ?_
    eq_step (bool_graph_eq (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · rfl

theorem or_graph_eq {env : Env} {es : List Expr} (h : ∀ a ∈ es, (fevalA A G O P n env a) = (F env a)) :
    (feval_orA A G O P n env es) = (feval_orA A' G' O P n env es) := by
  induction es with
  | nil => refine sub_of_eq (by rw [feval_orA]) (by rw [feval_orA]) ?_; rfl
  | cons e rest ih =>
    refine sub_of_eq (by rw [feval_orA]) (by rw [feval_orA]) ?_
    eq_step (bool_graph_eq (h e List.mem_cons_self))
    split
    · rfl
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem bag_entries_graph_eq {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        (fevalA A G O P n env k) = (F env k) ∧ (fevalA A G O P n env c) = (F env c)) →
      (feval_bag_entriesA A G O P n env acc es) = (feval_bag_entriesA A' G' O P n env acc es)
  | [], acc, _ => by refine sub_of_eq (by rw [feval_bag_entriesA]) (by rw [feval_bag_entriesA]) ?_; rfl
  | .ExprPair k c :: rest, acc, h => by
    refine sub_of_eq (by rw [feval_bag_entriesA]) (by rw [feval_bag_entriesA]) ?_
    have h1 := h k c List.mem_cons_self
    eq_step h1.1
    eq_step (int_graph_eq h1.2)
    split <;> try rfl
    exact bag_entries_graph_eq _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem map_entries_graph_eq {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        (fevalA A G O P n env k) = (F env k) ∧ (fevalA A G O P n env c) = (F env c)) →
      (feval_map_entriesA A G O P n env acc es) = (feval_map_entriesA A' G' O P n env acc es)
  | [], acc, _ => by refine sub_of_eq (by rw [feval_map_entriesA]) (by rw [feval_map_entriesA]) ?_; rfl
  | .ExprPair k c :: rest, acc, h => by
    refine sub_of_eq (by rw [feval_map_entriesA]) (by rw [feval_map_entriesA]) ?_
    have h1 := h k c List.mem_cons_self
    eq_step h1.1
    eq_step h1.2
    split <;> try rfl
    exact map_entries_graph_eq _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem call_graph_of_eq (hB : heldFuns Q fs B = true) (hG : ∀ f, B.contains f = true → G f = none)
    (hG' : ∀ f, B.contains f = true → G' f = none)
    (hpred : 0 < n → ∀ e env, heldE Q B e = true →
      (fevalA A G O P (n - 1) env e) = (fevalA A' G' O P (n - 1) env e))
    (f : Id) (hf : B.contains f = true) (tps tenv vs) :
    (fcallA A G O P n f tps tenv vs) = (fcallA A' G' O P n f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [fcallA, fcallA, dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h0)]
  refine sub_of_eq (by rw [fcallA, dite_eq_right_of_eq_false (eq_false h0), hG f hf])
    (by rw [fcallA, dite_eq_right_of_eq_false (eq_false h0), hG' f hf]) ?_
  dsimp only
  cases hl : lookup_fun fs f with
  | Ok fd =>
    obtain ⟨g, tparams, params, pts, rt, body⟩ := fd
    dsimp only
    cases hb : bind_all params vs with
    | Ok bs => exact hpred (by omega) _ _ (held_body hB hf hl)
    | Stuck => rfl
    | OutOfFuel => rfl
  | Stuck => rfl
  | OutOfFuel => rfl

theorem construct_graph_eq (hI : CtorsHeld Q B fs cs ss) (hG : ∀ f, B.contains f = true → G f = none)
    (hcall : ∀ f, B.contains f = true → ∀ tps tenv vs,
      (fcallA A G O P n f tps tenv vs) = (fcallA A' G' O P n f tps tenv vs))
    (env : Env) {c : Id} (hc : Q c = true) (tps : List Ty) (vs : List Value) :
    (fconstructA A G O P n env c tps vs) = (fconstructA A' G' O P n env c tps vs) := by
  refine sub_of_eq (by rw [fconstructA]) (by rw [fconstructA]) ?_
  dsimp only
  have hi := hI c hc
  unfold invIn at hi
  cases hk : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    dsimp only
    cases hs : lookup_sort ss s with
    | Ok srt =>
      obtain ⟨s0, tps0, inv, eq⟩ := srt
      cases inv with
      | none => rfl
      | some inv =>
        dsimp only
        have hm' : (B.contains inv = true ∧ boolInv fs inv = true) ∧ (boolSet fs inv).all B.contains = true := by
          simpa [hk, hs, Bool.and_eq_true] using hi
        have hm := And.intro hm'.1.1 (And.intro hm'.1.2 hm'.2)
        rw [← hcall inv hm.1 _ _ _]
        cases hc : fcallA A G O P n inv tps (env_types env) [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
        | Ok holds =>
          obtain ⟨b, rfl⟩ := boolInv_fcall (fun f hf => hG f (List.all_eq_true.mp hm.2.2 f
            (List.contains_iff_mem.mp hf))) hm.2.1 hc
          cases b <;> rfl
        | Stuck => rfl
        | OutOfFuel => rfl
    | Stuck => rfl
    | OutOfFuel => rfl
  | Stuck => rfl
  | OutOfFuel => rfl

set_option hygiene false in
/-- One step of the proof of `held_graph_eq`: the subexpressions are smaller than `s`. -/
macro "graph_auto_eq" : tactic => `(tactic| repeat' (first
  | rfl
  | rfl
  | rfl
  | exact ih _ (by omega) (by simp only [he]) _
  | exact hcall _ (by simp only [he]) _ _ _
  | exact and_graph_eq fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | exact or_graph_eq fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | eq_step (ih _ (by omega) (by simp only [he]) _)
  | eq_step (bool_graph_eq (ih _ (by omega) (by simp only [he]) _))
  | eq_step (int_graph_eq (ih _ (by omega) (by simp only [he]) _))
  | eq_step (set_graph_eq (ih _ (by omega) (by simp only [he]) _))
  | eq_step (bag_graph_eq (ih _ (by omega) (by simp only [he]) _))
  | eq_step (rm_graph_eq (ih _ (by omega) (by simp only [he]) _))
  | eq_step (string_graph_eq (ih _ (by omega) (by simp only [he]) _))
  | eq_step (list_graph_eq fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _)
  | eq_step (bag_entries_graph_eq _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (Q := Q) (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | eq_step (map_entries_graph_eq _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (Q := Q) (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | eq_step (hcall _ (by simp only [he]) _ _ _)
  | exact construct_graph_eq hI hG hcall _ (by simp only [he]) _ _
  | eq_step (construct_graph_eq hI hG hcall _ (by simp only [he]) _ _)
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
theorem held_graph_step_eq (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none)
    (hpred : 0 < n → ∀ e env, heldE Q B e = true →
      (fevalA A G O P (n - 1) env e) = (fevalA A' G' O P (n - 1) env e)) :
    ∀ e env, heldE Q B e = true → (fevalA A G O P n env e) = (F env e) := by
  have hcall := call_graph_of_eq hB hG hG' hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → heldE Q B e = true → ∀ env,
      (fevalA A G O P n env e) = (F env e) from
    fun e env he => h _ e (Nat.lt_succ_self _) he env
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he env
    cases e <;> (simp at hs) <;> simp only [heldE, Bool.and_eq_true] at he <;>
      (try exact absurd he Bool.false_ne_true) <;> refine sub_of_eq (by rw [fevalA]) (by rw [fevalA]) ?_ <;> (try simp only [(hS _ he.1).1, (hS _ he.1).2]) <;> graph_auto_eq

end

theorem held_graph_k_eq {A A' : Asm} {G G' : Graph} {O : Oracle} {fs cs ss is eqs ft} {Q : Id → Bool} {B : List Id}
    (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env, heldE Q B e = true →
      fevalA A G O (.Program fs cs ss is eqs ft) n env e =
        fevalA A' G' O (.Program fs cs ss is eqs ft) n env e
  | 0 => fun _ hn => held_graph_step_eq hB hI hG hG' hS fun h => absurd h (by omega)
  | k + 1 => fun _ hn => held_graph_step_eq hB hI hG hG' hS fun _ => held_graph_k_eq hB hI hG hG' hS k _ (by omega)

/-- **A held expression has equal results on any two graphs** that answer none of the functions that
it may call. -/
theorem held_graph_eq {A A' : Asm} {G G' : Graph} {O : Oracle} {fs cs ss is eqs ft} {Q : Id → Bool}
    {B : List Id} (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none)
    {n : Int} {env : Env} {e : Expr} (he : heldE Q B e = true) :
    fevalA A G O (.Program fs cs ss is eqs ft) n env e = fevalA A' G' O (.Program fs cs ss is eqs ft) n env e :=
  held_graph_k_eq hB hI hG hG' hS _ n (Nat.le_refl _) e env he

end Inox.Joined
