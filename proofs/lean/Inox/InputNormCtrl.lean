/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNormOps
public import Mathlib.Data.List.Forall2
public import Inox.Joined.BoolRes
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps

@[expose] public section

/-!
# The simulation of the control constructs

Conditionals, conjunctions, disjunctions, implications, assumptions and errors are simulated
when their operands are; assumptions on the oracle's side (`PropAssume`) when the two sides'
assumptions agree on the rewritten environment.
-/

namespace Inox.InputNorm
open Inox.Semantics

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program}
  {fuel : Int}

theorem sim_bool {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') {env : Env} {b : Bool}
    (he : WFEnv Good env) (h : feval_boolA As noGraph O P fuel env a = .Ok b) :
    feval_boolA As' noGraph O (normP f P) fuel (normEnv f env) a' = .Ok b := by
  rw [feval_boolA] at h ⊢
  rcases hv : fevalA As noGraph O P fuel env a with v | _ | _ <;> simp only [hv] at h <;>
    try cases h
  obtain ⟨-, e⟩ := ha env v he hv
  rw [e]
  cases v <;> first | (cases h; rfl) | cases h

theorem scong_IfExpr {c c' a a' b b' : Expr} (hc : SimAt f Good As As' O P fuel c c')
    (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.IfExpr c a b) (.IfExpr c' a' b') := by
  intro env v he h
  rw [fevalA] at h ⊢
  rcases hv : feval_boolA As noGraph O P fuel env c with x | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rw [sim_bool hc he hv]
  cases x
  · exact hb env v he h
  · exact ha env v he h

theorem scong_Assume {c c' a a' : Expr} (hc : SimAt f Good As As' O P fuel c c')
    (ha : SimAt f Good As As' O P fuel a a') :
    SimAt f Good As As' O P fuel (.Assume c a) (.Assume c' a') := by
  intro env v he h
  rw [fevalA] at h ⊢
  rcases hv : feval_boolA As noGraph O P fuel env c with x | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rw [sim_bool hc he hv]
  cases x
  · cases h
  · exact ha env v he h

theorem scong_Implies {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (.Implies a b) (.Implies a' b') := by
  intro env v he h
  rw [fevalA] at h ⊢
  rcases hv : feval_boolA As noGraph O P fuel env a with x | _ | _ <;> simp only [hv] at h <;>
    try cases h
  rw [sim_bool ha he hv]
  cases x
  · cases h; exact ⟨trivial, rfl⟩
  · simp only [↓reduceDIte] at h ⊢
    rcases hw : feval_boolA As noGraph O P fuel env b with y | _ | _ <;> simp only [hw] at h <;>
      cases h
    rw [sim_bool hb he hw]
    exact ⟨trivial, rfl⟩

theorem scong_Error : SimAt f Good As As' O P fuel .Error .Error := by
  intro env v he h
  rw [fevalA] at h
  cases h

theorem and_sim {es es' : List Expr} (hs : List.Forall₂ (SimAt f Good As As' O P fuel) es es')
    {env : Env} {v : Value} (he : WFEnv Good env)
    (h : feval_andA As noGraph O P fuel env es = .Ok v) :
    WFV Good v ∧ feval_andA As' noGraph O (normP f P) fuel (normEnv f env) es' = .Ok (normV f v) := by
  induction hs generalizing v with
  | nil => rw [feval_andA] at h ⊢; cases h; exact ⟨trivial, rfl⟩
  | @cons a a' _ _ ha _ ih =>
    rw [feval_andA] at h ⊢
    rcases hv : feval_boolA As noGraph O P fuel env a with x | _ | _ <;> simp only [hv] at h <;>
      try cases h
    rw [sim_bool ha he hv]
    cases x
    · cases h; exact ⟨trivial, rfl⟩
    · exact ih h

theorem or_sim {es es' : List Expr} (hs : List.Forall₂ (SimAt f Good As As' O P fuel) es es')
    {env : Env} {v : Value} (he : WFEnv Good env)
    (h : feval_orA As noGraph O P fuel env es = .Ok v) :
    WFV Good v ∧ feval_orA As' noGraph O (normP f P) fuel (normEnv f env) es' = .Ok (normV f v) := by
  induction hs generalizing v with
  | nil => rw [feval_orA] at h ⊢; cases h; exact ⟨trivial, rfl⟩
  | @cons a a' _ _ ha _ ih =>
    rw [feval_orA] at h ⊢
    rcases hv : feval_boolA As noGraph O P fuel env a with x | _ | _ <;> simp only [hv] at h <;>
      try cases h
    rw [sim_bool ha he hv]
    cases x
    · exact ih h
    · cases h; exact ⟨trivial, rfl⟩

theorem scong_And {es es' : List Expr} (hs : List.Forall₂ (SimAt f Good As As' O P fuel) es es') :
    SimAt f Good As As' O P fuel (.And es) (.And es') := by
  intro env v he h
  rw [fevalA] at h ⊢
  exact and_sim hs he h

theorem scong_Or {es es' : List Expr} (hs : List.Forall₂ (SimAt f Good As As' O P fuel) es es') :
    SimAt f Good As As' O P fuel (.Or es) (.Or es') := by
  intro env v he h
  rw [fevalA] at h ⊢
  exact or_sim hs he h

/-- Where the source's assumptions hold `p` in a good environment, the target's hold `p'` in the
rewritten one. -/
def AsHolds (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (p p' : Expr) : Prop :=
  ∀ env, WFEnv Good env → As.as env p = some true → As'.as (normEnv f env) p' = some true

theorem scong_PropAssume {p p' a a' : Expr} (hp : AsHolds f Good As As' p p')
    (ha : SimAt f Good As As' O P fuel a a') :
    SimAt f Good As As' O P fuel (.PropAssume p a) (.PropAssume p' a') := by
  intro env v he h
  rw [fevalA] at h ⊢
  rcases hv : As.as env p with _ | _ | _ <;> simp only [hv] at h <;> try cases h
  rw [hp env he hv]
  exact ha env v he h

/-- At the fuel `fuel`, a call of a function to good values is simulated. -/
def CallAt (f : Expr → Expr) (Good : Expr → Prop) (As As' : Asm) (O : Oracle) (P : Program)
    (fuel : Int) : Prop :=
  ∀ g tps tenv vs r, WFVs Good vs → fcallA As noGraph O P fuel g tps tenv vs = .Ok r →
    WFV Good r ∧ fcallA As' noGraph O (normP f P) fuel g tps tenv (normVs f vs) = .Ok (normV f r)

theorem scong_FunctionInvocation {g : Id} {tps : List Ty} {as as' : List Expr}
    (hs : SimsAt f Good As As' O P fuel as as') (hc : CallAt f Good As As' O P fuel) :
    SimAt f Good As As' O P fuel (.FunctionInvocation g tps as) (.FunctionInvocation g tps as') := by
  intro env v he h
  rw [fevalA] at h ⊢
  rcases hw : feval_listA As noGraph O P fuel env as with ws | _ | _ <;> simp only [hw] at h <;>
    try cases h
  obtain ⟨w, e⟩ := hs env ws he hw
  rw [e]
  have : env_types (normEnv f env) = env_types env := by cases env; rfl
  rw [this]
  exact hc _ _ _ _ _ w h

end
/-- The invariants of the sorts of a program give Booleans (`Inox.Joined.boolInv`). -/
def InvsBoolP : Program → Prop
  | .Program fs _ ss _ _ _ => Inox.Joined.invsBool fs ss = true

end Inox.InputNorm
