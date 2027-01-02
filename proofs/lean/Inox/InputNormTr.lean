/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormCalls
public import Inox.InputNormData
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormCtrl
import all Inox.InputNormCalls
import all Inox.InputNormData

@[expose] public section

/-!
# The simulation of an expression by its translation

`Tr` relates an expression to a translation of it that is built by steps each of which is
simulated: a construct whose simulation, at every fuel, follows from that of its operands
(`lift`, which covers the scalar operations, the control constructs, the data, the lambdas and the
propositions); applications, calls, constructions of datatypes (which call the invariants of their
sorts) and uninterpreted calls, which run good bodies with less fuel;
and refinements of the translation in the rewritten program (`ref`). Where every good body is
translated into its rewriting (`hG`), the translation is simulated at every fuel (`tr_sim`).
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)

inductive Tr : Expr → Expr → Prop where
  /-- A construct whose simulation at every fuel follows from that of its operands. -/
  | lift {as as' : List Expr} (C C' : List Expr → Expr)
      (hC : ∀ fuel, List.Forall₂ (SimAt f Good As As' O P fuel) as as' →
        SimAt f Good As As' O P fuel (C as) (C' as'))
      (hs : as.length = as'.length) (ht : ∀ p ∈ as.zip as', Tr p.1 p.2) : Tr (C as) (C' as')
  | app {g g' : Expr} {as as' : List Expr} (hg : Tr g g') (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', Tr p.1 p.2) : Tr (.Application g as) (.Application g' as')
  | call (g : Id) (tps : List Ty) {as as' : List Expr} (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', Tr p.1 p.2) :
      Tr (.FunctionInvocation g tps as) (.FunctionInvocation g tps as')
  | adt (k : Id) (tps : List Ty) {as as' : List Expr} (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', Tr p.1 p.2) : Tr (.ADT k tps as) (.ADT k tps as')
  | ucall (g : Id) (tps : List Ty) {as as' : List Expr} (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', Tr p.1 p.2) :
      Tr (.UninterpretedCall g tps as) (.UninterpretedCall g tps as')
  /-- A refinement of the translation, in the rewritten program with the target's assumptions. -/
  | ref {a a' a'' : Expr} (h : Tr a a')
      (hr : ∀ fuel env v, fevalA As' noGraph O (normP f P) fuel env a' = .Ok v →
        fevalA As' noGraph O (normP f P) fuel env a'' = .Ok v) : Tr a a''

end

theorem forall2_of_zip {R S : Expr → Expr → Prop} :
    ∀ {as as' : List Expr}, as.length = as'.length → (∀ p ∈ as.zip as', R p.1 p.2) →
      (∀ p ∈ as.zip as', R p.1 p.2 → S p.1 p.2) → List.Forall₂ S as as'
  | [], [], _, _, _ => .nil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: as, a' :: as', h, hr, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    refine .cons (hs (a, a') List.mem_cons_self (hr _ List.mem_cons_self)) ?_
    exact forall2_of_zip h (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      (fun p hp => hs p (List.mem_cons_of_mem _ hp))

theorem sims_of_forall2 {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle}
    {P : Program} {fuel : Int} : ∀ {as as' : List Expr},
    List.Forall₂ (SimAt f Good As As' O P fuel) as as' → SimsAt f Good As As' O P fuel as as'
  | _, _, .nil => sims_nil
  | _, _, .cons ha hs => sims_cons ha (sims_of_forall2 hs)

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}

theorem tr_sim_at {n : Int} (hP : GoodP Good P) (hI : InvsBoolP P) (hb : 0 < n → BodiesAt f Good As As' O P (n - 1))
    {a a' : Expr} (h : Tr f Good As As' O P a a') : SimAt f Good As As' O P n a a' := by
  induction h with
  | lift C C' hC hs _ ih => exact hC n (forall2_of_zip hs ih (fun _ _ h => h))
  | app _ hs _ ihg ih =>
    exact scong_Application ihg (sims_of_forall2 (forall2_of_zip hs ih (fun _ _ h => h)))
      (app_at hb)
  | call g tps hs _ ih =>
    exact scong_FunctionInvocation (sims_of_forall2 (forall2_of_zip hs ih (fun _ _ h => h)))
      (call_at hP hb)
  | adt k tps hs _ ih =>
    exact scong_ADT hI (call_at hP hb) k tps (sims_of_forall2 (forall2_of_zip hs ih (fun _ _ h => h)))
  | ucall g tps hs _ ih =>
    exact scong_UninterpretedCall hP hb (sims_of_forall2 (forall2_of_zip hs ih (fun _ _ h => h)))
  | ref _ hr ih =>
    intro env v he hv
    obtain ⟨w, e⟩ := ih env v he hv
    exact ⟨w, hr _ _ _ e⟩

/-- Where every good body is translated into its rewriting, every translation is simulated at
every fuel. -/
theorem tr_sim (hP : GoodP Good P) (hI : InvsBoolP P) (hG : ∀ b, Good b → Tr f Good As As' O P b (f b))
    {a a' : Expr} (h : Tr f Good As As' O P a a') (n : Int) : SimAt f Good As As' O P n a a' := by
  have hB : ∀ n, BodiesAt f Good As As' O P n :=
    bodies_all fun n hb b gb => tr_sim_at hP hI hb (hG b gb)
  exact tr_sim_at hP hI (fun _ => hB _) h

end
end Inox.InputNorm
