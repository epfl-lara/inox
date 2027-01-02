/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelData
public import Inox.InputNormTr
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelData

@[expose] public section

/-!
# The simulation up to the relation of an expression by its translation

`TrR` is `Tr` for `SimR`: a translation built of steps each of which is simulated up to the
relation of values, between related programs. Where related bodies are translated into each
other (`hG`), the translation is simulated at every fuel (`trR_sim`).
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable (R : Expr → Expr → Prop) (As As' : Asm) (O : Oracle) (P P' : Program)

inductive TrR : Expr → Expr → Prop where
  /-- A construct whose simulation at every fuel follows from that of its operands. -/
  | lift {as as' : List Expr} (C C' : List Expr → Expr)
      (hC : ∀ fuel, List.Forall₂ (SimR R As As' O P P' fuel) as as' →
        SimR R As As' O P P' fuel (C as) (C' as'))
      (hs : as.length = as'.length) (ht : ∀ p ∈ as.zip as', TrR p.1 p.2) : TrR (C as) (C' as')
  | app {g g' : Expr} {as as' : List Expr} (hg : TrR g g') (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', TrR p.1 p.2) : TrR (.Application g as) (.Application g' as')
  | call (g : Id) (tps : List Ty) {as as' : List Expr} (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', TrR p.1 p.2) :
      TrR (.FunctionInvocation g tps as) (.FunctionInvocation g tps as')
  | adt (k : Id) (tps : List Ty) {as as' : List Expr} (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', TrR p.1 p.2) : TrR (.ADT k tps as) (.ADT k tps as')
  | ucall (g : Id) (tps : List Ty) {as as' : List Expr} (hs : as.length = as'.length)
      (ht : ∀ p ∈ as.zip as', TrR p.1 p.2) :
      TrR (.UninterpretedCall g tps as) (.UninterpretedCall g tps as')
  /-- A refinement of the translation, in the target program with the target's assumptions. -/
  | ref {a a' a'' : Expr} (h : TrR a a')
      (hr : ∀ fuel env v, fevalA As' noGraph O P' fuel env a' = .Ok v →
        fevalA As' noGraph O P' fuel env a'' = .Ok v) : TrR a a''

end

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}

theorem trR_sim_at {n : Int} (hP : ProgR R P P') (hI : InvsBoolP P) (hb : 0 < n → BodiesR R As As' O P P' (n - 1))
    {a a' : Expr} (h : TrR R As As' O P P' a a') : SimR R As As' O P P' n a a' := by
  induction h with
  | lift C C' hC hs _ ih => exact hC n (forall2_of_zip hs ih (fun _ _ h => h))
  | app _ hs _ ihg ih =>
    exact rcong_Application ihg (simsR_of_forall₂ (forall2_of_zip hs ih (fun _ _ h => h)))
      (appR hb)
  | call g tps hs _ ih =>
    exact rcong_FunctionInvocation (simsR_of_forall₂ (forall2_of_zip hs ih (fun _ _ h => h)))
      (callR hP hb)
  | adt k tps hs _ ih =>
    exact rcong_ADT hP hI (callR hP hb) k tps
      (simsR_of_forall₂ (forall2_of_zip hs ih (fun _ _ h => h)))
  | ucall g tps hs _ ih =>
    exact rcong_UninterpretedCall hP hb (simsR_of_forall₂ (forall2_of_zip hs ih (fun _ _ h => h)))
  | ref _ hr ih =>
    intro env env' v he hv
    obtain ⟨w, e, r⟩ := ih env env' v he hv
    exact ⟨w, hr _ _ _ e, r⟩

/-- Where related bodies are translated into each other, every translation is simulated at every
fuel. -/
theorem trR_sim (hP : ProgR R P P') (hI : InvsBoolP P) (hG : ∀ b b', R b b' → TrR R As As' O P P' b b')
    {a a' : Expr} (h : TrR R As As' O P P' a a') (n : Int) : SimR R As As' O P P' n a a' := by
  have hB : ∀ n, BodiesR R As As' O P P' n :=
    bodiesR_all fun n hb b b' hr => trR_sim_at hP hI hb (hG b b' hr)
  exact trR_sim_at hP hI (fun _ => hB _) h

end
end Inox.InputNorm
