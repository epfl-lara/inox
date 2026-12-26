/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PrimOp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Operators on primitive values that get stuck

An operator on primitive values evaluates its operands in order, checks their shapes and then
applies a function of their values. So where the operands of `e'` are stuck only where those of
`e` are, and where they have values, those of `e` are stuck or have the same values, `e'` is stuck
only where `e` is (`primOp_stuck`).
-/

namespace Inox.Prim

open Inox.Semantics

section
variable {A A' : Asm} {G : Graph} {O : Oracle} {P P' : Program} {fuel : Int} {env env' : Env}

/-- The four ways in which a result `r'` is stuck only where `r` is and has a value only where
`r` is stuck or has the same value. -/
theorem back_cases {r r' : Result Value}
    (h : (r' = .Stuck → r = .Stuck) ∧ ∀ v, r' = .Ok v → r = .Stuck ∨ r = .Ok v) :
    (r' = .Stuck ∧ r = .Stuck) ∨ (∃ v, r' = .Ok v ∧ r = .Stuck) ∨
      (∃ v, r' = .Ok v ∧ r = .Ok v) ∨ r' = .OutOfFuel := by
  cases r' with
  | Ok v => rcases h.2 v rfl with h | h <;> simp [h]
  | Stuck => simp [h.1 rfl]
  | OutOfFuel => simp

/-- Two lists of terms of the same length, related term by term. -/
inductive Both (Q : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : Both Q [] []
  | cons {x x' : Expr} {es es' : List Expr} : Q x x' → Both Q es es' → Both Q (x :: es) (x' :: es')

theorem both_of_zip {Q : Expr → Expr → Prop} :
    ∀ {es es' : List Expr}, (∀ x x', (x, x') ∈ es.zip es' → Q x x') →
      es.length = es'.length → Both Q es es'
  | [], [], _, _ => .nil
  | x :: es, x' :: es', h, hl =>
    .cons (h x x' (by simp))
      (both_of_zip (fun y y' hy => h y y' (by simp [hy])) (by simpa using hl))
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

set_option maxHeartbeats 1000000 in
/-- An operator whose operands are stuck where those of another are, and are stuck or have their
values where they have values, is stuck where the other is. -/
theorem primOp_stuck {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    (hp : PrimOp e e' es es' ks k)
    (h : ∀ x x', (x, x') ∈ es.zip es' →
      (fevalA A' G O P' fuel env' x' = .Stuck → fevalA A G O P fuel env x = .Stuck) ∧
      ∀ v, fevalA A' G O P' fuel env' x' = .Ok v →
        fevalA A G O P fuel env x = .Stuck ∨ fevalA A G O P fuel env x = .Ok v) :
    fevalA A' G O P' fuel env' e' = .Stuck → fevalA A G O P fuel env e = .Stuck := by
  intro hs
  cases hp
  all_goals
    have hf := both_of_zip (fun x x' hx => back_cases (h x x' hx)) rfl
    clear h
    repeat' casesm Both _ _ _
    (repeat' casesm _ ∨ _, _ ∧ _, Exists _) <;>
      simp_all [fevalA, feval_rmA, feval_intA] <;> (split at hs <;> simp_all)

end

end Inox.Prim
