/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HeldGraph
public import Inox.Quotient.Contract
import all Inox.Joined.HeldGraph
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Held expressions that apply variables

An expression that is held but for applications of the variables `X` (`heldA Q B X`) has the same value on any two graphs
that answer none of the functions that it may call and give the same results to the applications of the values of `X`
(`heldA_graph`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Quotient

mutual
/-- The expression is held (`heldE`), but for applications of the variables `X` to such expressions. -/
def heldA (Q : Id → Bool) (B X : List Id) : Expr → Bool
  | .Application (.Variable f) es => X.contains f && heldAs Q B X es
  | .Let z a b => heldA Q B X a && !X.contains z && heldA Q B X b
  | .FunctionInvocation f _ es => B.contains f && heldAs Q B X es
  | .IfExpr a b c => heldA Q B X a && heldA Q B X b && heldA Q B X c
  | .ADT c _ es => Q c && heldAs Q B X es
  | .IsConstructor a _ | .Not a | .UMinus a | .TupleSelect a _ => heldA Q B X a
  | .ADTSelector a s => Q s && heldA Q B X a
  | .And es | .Or es | .Tuple es => heldAs Q B X es
  | .Equals a b | .Implies a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b
  | .SubsetOf a b | .SetUnion a b | .SetIntersection a b | .SetDifference a b => heldA Q B X a && heldA Q B X b
  | e => heldE Q B e
/-- The expressions are held, but for applications of `X`. -/
def heldAs (Q : Id → Bool) (B X : List Id) : List Expr → Bool
  | [] => true
  | e :: es => heldA Q B X e && heldAs Q B X es
end

theorem heldAs_mem {Q : Id → Bool} {B X : List Id} : ∀ {es : List Expr} {a : Expr}, heldAs Q B X es = true → a ∈ es →
    heldA Q B X a = true
  | e :: es, a, h, hm => by
    simp only [heldAs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact heldAs_mem h.2 hm

section
variable {A A' : Asm} {G G' : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  {Q : Id → Bool} {B X : List Id} {n : Int}

local notation "P" => Program.Program fs cs ss is eqs ft

/-- The applications of the values of the variables `X` have the same results on the two graphs. -/
def AppsSub (A A' : Asm) (G G' : Graph) (O : Oracle) (prog : Program) (n : Int) (X : List Id) (env : Env) : Prop :=
  ∀ f ∈ X, ∀ v, lookup_var (env_vars env) f = .Ok v → ∀ vs, Sub (fapplyA A G O prog n v vs) (fapplyA A' G' O prog n v vs)

set_option hygiene false in
/-- One step of the proof of `heldA_graph`. -/
local macro "apps_auto" : tactic => `(tactic| repeat' (first
  | exact Sub.refl _
  | exact Sub.stuck _
  | exact Sub.oof _
  | exact ih _ (by omega) (by simp only [he]) _ hX
  | exact hcall _ (by simp only [he]) _ _ _
  | exact and_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldAs_mem (by simp only [he]) ha) _ hX
  | exact or_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldAs_mem (by simp only [he]) ha) _ hX
  | sub_step (ih _ (by omega) (by simp only [he]) _ hX)
  | sub_step (bool_graph (ih _ (by omega) (by simp only [he]) _ hX))
  | sub_step (int_graph (ih _ (by omega) (by simp only [he]) _ hX))
  | sub_step (set_graph (ih _ (by omega) (by simp only [he]) _ hX))
  | sub_step (list_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldAs_mem (by simp only [he]) ha) _ hX)
  | exact construct_graph hI hG hcall _ (by simp only [he]) _ _
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- **An expression that is held but for applications of `X` has the same value on any two graphs** that answer none of
the functions that it may call, and that give the same results to the applications of the values of `X`. -/
theorem heldA_graph (hB : heldFuns Q fs B = true) (hI : CtorsHeld Q B fs cs ss)
    (hG : ∀ f, B.contains f = true → G f = none) (hG' : ∀ f, B.contains f = true → G' f = none)
    (hS : ∀ s, Q s = true → G.sel s = none ∧ G'.sel s = none) :
    ∀ e env, heldA Q B X e = true → AppsSub A A' G G' O P n X env →
      Sub (fevalA A G O P n env e) (fevalA A' G' O P n env e) := by
  have held : ∀ n e env, heldE Q B e = true → Sub (fevalA A G O P n env e) (fevalA A' G' O P n env e) :=
    fun n => held_graph_k hB hI hG hG' hS _ n (Nat.le_refl _)
  have hcall := call_graph_of (A := A) (A' := A') (O := O) (is := is) (eqs := eqs) (ft := ft) (n := n) hB hG hG'
    fun _ => held (n - 1)
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → heldA Q B X e = true → ∀ env, AppsSub A A' G G' O P n X env →
      Sub (fevalA A G O P n env e) (fevalA A' G' O P n env e) from
    fun e env he => h _ e (Nat.lt_succ_self _) he env
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he env hX
    unfold heldA at he
    split at he
    · next f es =>
      simp only [Bool.and_eq_true] at he
      simp at hs
      refine sub_of (by rw [fevalA, fevalA]) (by rw [fevalA, fevalA]) ?_
      cases hv : lookup_var (env_vars env) f with
      | Ok v =>
        dsimp only
        sub_step (list_graph fun a ha =>
          ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldAs_mem he.2 ha) _ hX)
        exact hX f (List.contains_iff_mem.mp he.1) v hv _
      | Stuck => exact Sub.stuck _
      | OutOfFuel => exact Sub.oof _
    · next z a b =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
      simp at hs
      refine sub_of (by rw [fevalA]) (by rw [fevalA]) ?_
      sub_step (ih a (by omega) he.1.1 _ hX)
      refine ih b (by omega) he.2 _ fun f hf v hv => hX f hf v ?_
      have hzf : f ≠ z := fun h => by
        rw [← h, List.contains_iff_mem.mpr hf] at he
        cases he.1.2
      obtain ⟨tys, vars⟩ := env
      simpa [env_bind, env_vars, lookup_var, hzf] using hv
    all_goals first
      | exact held n _ env he
      | (simp at hs
         try simp only [Bool.and_eq_true] at he
         refine sub_of (by rw [fevalA]) (by rw [fevalA]) ?_
         try simp only [(hS _ he.1).1, (hS _ he.1).2]
         apps_auto)

end

/-- A function value that a graph answers with its results has these on it. -/
theorem resultApps_sub {O : Oracle} {P : Program} {F : Value → Prop} {G : Graph} (hO : O.Sound)
    (hG : G.app = resultApps O P F) {f : Value} (hF : F f) (n : Int) (vs : List Value) :
    Sub (fapply noGraph O P n f vs) (fapply G O P n f vs) := fun v h => by
  have hx : ∃ v n, fapply noGraph O P n f vs = .Ok v := ⟨v, n, h⟩
  have hn : ¬ n ≤ 0 := fun hn => by
    rw [fapplyA.eq_def] at h
    simp only [dite_eq_left hn] at h
    split at h <;> cases h
  have ha := resultApps_some (O := O) (P := P) hF
  rw [← hG] at ha
  unfold fapplyA
  simp only [ha, ite_eq_right hn]
  simp only [dite_eq_left hx]
  obtain ⟨k, hk⟩ := hx.choose_spec
  have h1 := (fapply_mono_all hO (show n ≤ max n k by omega) _ _).ok h
  rw [(fapply_mono_all hO (show k ≤ max n k by omega) _ _).ok hk] at h1
  exact h1

end Inox.Joined
