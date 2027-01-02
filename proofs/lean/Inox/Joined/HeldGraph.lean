/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Held
public import Inox.Truth
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Held expressions on a graph

A held expression (`heldE Q B`, `Inox/Joined/HeldExpr.lean`) calls only the functions of `B` and applies
no function value, so it has the same value on every graph that answers none of these
(`held_graph`). The graph that the constraints of a program with quotients are read with answers the
functions that read representations: the invariants and the predicates of refinements that are held
without these have the values on it that they have in the semantics (`call_heldOn`,
`refsOn_value`), and their truth on it is their truth in the semantics (`truth_held`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

theorem sub_of {α : Type} {r r' a a' : Result α} (h : r = a) (h' : r' = a') (hs : Sub a a') :
    Sub r r' := h ▸ h' ▸ hs

section
variable {A A' : Asm} {G G' : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  {Q : Id → Bool} {B : List Id} {n : Int}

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

theorem call_graph_of (hB : heldFuns Q fs B = true) (hG : ∀ f, B.contains f = true → G f = none)
    (hG' : ∀ f, B.contains f = true → G' f = none)
    (hpred : 0 < n → ∀ e env, heldE Q B e = true →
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

theorem construct_graph (hI : CtorsHeld Q B fs cs ss) (hG : ∀ f, B.contains f = true → G f = none)
    (hcall : ∀ f, B.contains f = true → ∀ tps tenv vs,
      Sub (fcallA A G O P n f tps tenv vs) (fcallA A' G' O P n f tps tenv vs))
    (env : Env) {c : Id} (hc : Q c = true) (tps : List Ty) (vs : List Value) :
    Sub (fconstructA A G O P n env c tps vs) (fconstructA A' G' O P n env c tps vs) := by
  refine sub_of (by rw [fconstructA]) (by rw [fconstructA]) ?_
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
      | none => exact Sub.refl _
      | some inv =>
        dsimp only
        have hm' : (B.contains inv = true ∧ boolInv fs inv = true) ∧ (boolSet fs inv).all B.contains = true := by
          simpa [hk, hs, Bool.and_eq_true] using hi
        have hm := And.intro hm'.1.1 (And.intro hm'.1.2 hm'.2)
        intro v hv
        split at hv
        · next holds hc =>
          obtain ⟨b, rfl⟩ := boolInv_fcall (fun f hf => hG f (List.all_eq_true.mp hm.2.2 f
            (List.contains_iff_mem.mp hf))) hm.2.1 hc
          rw [hcall inv hm.1 _ _ _ _ hc]
          cases b <;> exact hv
        · cases hv
        · cases hv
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
      have h2 := heldP_mem (Q := Q) (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (map_entries_graph _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (Q := Q) (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (hcall _ (by simp only [he]) _ _ _)
  | exact construct_graph hI hG hcall _ (by simp only [he]) _ _
  | sub_step (construct_graph hI hG hcall _ (by simp only [he]) _ _)
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
theorem held_graph_step (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none)
    (hpred : 0 < n → ∀ e env, heldE Q B e = true →
      Sub (fevalA A G O P (n - 1) env e) (fevalA A' G' O P (n - 1) env e)) :
    ∀ e env, heldE Q B e = true → Sub (fevalA A G O P n env e) (F env e) := by
  have hcall := call_graph_of hB hG hG' hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → heldE Q B e = true → ∀ env,
      Sub (fevalA A G O P n env e) (F env e) from
    fun e env he => h _ e (Nat.lt_succ_self _) he env
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he env
    cases e <;> (simp at hs) <;> simp only [heldE, Bool.and_eq_true] at he <;>
      (try exact absurd he Bool.false_ne_true) <;> refine sub_of (by rw [fevalA]) (by rw [fevalA]) ?_ <;> (try simp only [(hS _ he.1).1, (hS _ he.1).2]) <;> graph_auto

end

theorem held_graph_k {A A' : Asm} {G G' : Graph} {O : Oracle} {fs cs ss is eqs ft} {Q : Id → Bool} {B : List Id}
    (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env, heldE Q B e = true →
      Sub (fevalA A G O (.Program fs cs ss is eqs ft) n env e)
        (fevalA A' G' O (.Program fs cs ss is eqs ft) n env e)
  | 0 => fun _ hn => held_graph_step hB hI hG hG' hS fun h => absurd h (by omega)
  | k + 1 => fun _ hn => held_graph_step hB hI hG hG' hS fun _ => held_graph_k hB hI hG hG' hS k _ (by omega)

/-- A held expression has the same value on any two graphs that answer none of the functions that it
may call. -/
theorem held_graph {A A' : Asm} {G G' : Graph} {O : Oracle} {fs cs ss is eqs ft} {Q : Id → Bool} {B : List Id}
    (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none)
    {n : Int} {env : Env} {e : Expr} (he : heldE Q B e = true) {v : Value}
    (h : fevalA A G O (.Program fs cs ss is eqs ft) n env e = .Ok v) :
    fevalA A' G' O (.Program fs cs ss is eqs ft) n env e = .Ok v :=
  held_graph_k hB hI hG hG' hS _ n (Nat.le_refl _) e env he v h

/-- `heldOk` with functions that the graph `Gs` answers none of, and selections of fields that are no
representations that it answers none of. -/
def HeldOn (Gs : Graph) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Prop :=
  (∀ f, (heldSet fs cs ss).contains f = true → Gs f = none) ∧
    ∀ s, heldIds fs cs ss s = true → Gs.sel s = none

section
variable {Gs : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}

local notation "P" => Program.Program fs cs ss is eqs ft

/-- A held function has, on a graph that answers none of the held functions, the values that it has in
the semantics, whether guarded or not. -/
theorem call_heldOn {gd : Bool} (h : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss) {f : Id}
    (hf : (heldSet fs cs ss).contains f = true) {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    {v : Value} {n : Int} (hv : call O P gd n f tps tenv vs = .Ok v) : fcall Gs O P n f tps tenv vs = .Ok v :=
  call_graph_of h (fun _ _ => rfl) hG.1
    (fun _ _ _ he _ h' => held_graph h heldIds_ctors (fun _ _ => rfl) hG.1 (fun s hs => ⟨rfl, hG.2 s hs⟩) he h')
    f hf tps tenv vs v (call_held (A := asmC noGraph O P) h heldIds_ctors hf hv)

/-- So do the predicates of refinements that are held. -/
theorem refsOn_value (h : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss) {E : Env} {p : Expr}
    (hp : heldE (heldIds fs cs ss) (heldSet fs cs ss) p = true) {fuel : Int} {w : Value}
    (he : eval O P true fuel E p = .Ok w) : feval Gs O P fuel E p = .Ok w := by
  have h0 := refHeld_of_heldOk (cs := cs) (is := is) (eqs := eqs) (ft := ft) h hp he
  exact held_graph h heldIds_ctors (fun _ _ => rfl) hG.1 (fun s hs => ⟨rfl, hG.2 s hs⟩) hp h0


/-- A held expression has the value without a graph that it has on the graph. -/
theorem value_held (h : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss) {E : Env} {p : Expr}
    (hp : heldE (heldIds fs cs ss) (heldSet fs cs ss) p = true) {fuel : Int} {v : Value}
    (he : feval Gs O P fuel E p = .Ok v) : feval noGraph O P fuel E p = .Ok v := by
  exact held_graph h heldIds_ctors hG.1 (fun _ _ => rfl) (fun s hs => ⟨hG.2 s hs, rfl⟩) hp he

/-- The truth of a held Boolean on the graph is its truth in the semantics. -/
theorem truth_held (hO : O.Sound) {Q : Program} (hT : O.TypingWF Q) (h : heldOk fs cs ss = true) (hG : HeldOn Gs fs cs ss)
    {E : Env} {p : Expr} (hp : heldE (heldIds fs cs ss) (heldSet fs cs ss) p = true) {fuel : Int} {b : Bool}
    (he : feval Gs O P fuel E p = .Ok (.BoolV b)) :
    O.WFC (.holds P E p) ∧ O.holds P E p = b :=
  Inox.Truth.ftruth_holds hO hT (ftruth_of_bool (value_held h hG hp he))

end

end Inox.Joined
