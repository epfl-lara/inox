/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.FRespectsGraph
import all Inox.Semantics

@[expose] public section

/-!
# Equalities of sorts that give Booleans

The functions that sorts are compared with give Booleans and no propositions, where their bodies are
built from connectives and comparisons (`boolBody`), so that the comparison of values asks nothing of
propositions (`Inox.Rules.EqvPropsWF`): `eqvsBool_sound`.
-/

namespace Inox.BoolEqvs
open Inox.Semantics

/-- The values of `e` are Booleans: it is a connective or a comparison, or such below bindings,
conditions and calls of the functions `fns`, `n` deep. -/
def boolBody (fns : List FunDef) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .Equals _ _ | .And _ | .Or _ | .Not _ | .Implies _ _ | .BooleanLiteral _ => true
    | .IfExpr _ a b => boolBody fns n a && boolBody fns n b
    | .Let _ _ b | .Assume _ b => boolBody fns n b
    | .FunctionInvocation f _ _ => match lookup_fun fns f with
      | .Ok (.FunDef _ _ _ _ _ b) => boolBody fns n b
      | _ => true
    | _ => false

theorem eval_or_bool {O : Oracle} {P : Program} {gd : Bool} {n : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value}, eval_or O P gd n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_or] at h; cases h; exact ⟨_, rfl⟩
  | e :: es, v, h => by
    rw [eval_or] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact eval_or_bool h
    · cases h
    · cases h

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {gd : Bool}

theorem call_bool {n : Nat}
    (ih : ∀ {e : Expr}, boolBody fns n e = true → ∀ {fuel : Int} {env : Env} {v : Value},
      eval O (.Program fns cs ss is eqm ft) gd fuel env e = .Ok v → ∃ b, v = .BoolV b)
    {f : Id} (hf : ∀ g tps ps pts r b, lookup_fun fns f = .Ok (.FunDef g tps ps pts r b) →
      boolBody fns n b = true) {fuel : Int} {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {v : Value}
    (h : call O (.Program fns cs ss is eqm ft) gd fuel f tps tenv vs = .Ok v) : ∃ b, v = .BoolV b := by
  rw [call] at h
  split at h
  · cases h
  · simp only at h
    split at h
    · next fd hl =>
      obtain ⟨g, tps', ps, pts, r, b⟩ := fd
      simp only at h
      split at h
      · exact ih (hf _ _ _ _ _ _ hl) h
      · cases h
      · cases h
    · cases h
    · cases h

theorem eval_boolBody : ∀ (n : Nat) {e : Expr}, boolBody fns n e = true →
    ∀ {fuel : Int} {env : Env} {v : Value},
      eval O (.Program fns cs ss is eqm ft) gd fuel env e = .Ok v → ∃ b, v = .BoolV b
  | 0, _, h => by simp [boolBody] at h
  | n + 1, e, he => by
    intro h
    have ih := @eval_boolBody n
    unfold boolBody at he
    split at he
    · exact Inox.Rules.eval_boolB (e := .Equals _ _) rfl h
    · exact Inox.Rules.eval_boolB (e := .And _) rfl h
    · simp only [eval] at h; exact eval_or_bool h
    · simp only [eval] at h
      repeat' split at h
      all_goals first
        | (cases h; exact ⟨_, rfl⟩)
        | cases h
    · simp only [eval] at h
      repeat' split at h
      all_goals first
        | (cases h; exact ⟨_, rfl⟩)
        | cases h
    · simp only [eval] at h; cases h; exact ⟨_, rfl⟩
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp he
      simp only [eval] at h
      split at h
      · split at h
        · exact ih h1 h
        · exact ih h2 h
      · cases h
      · cases h
    · simp only [eval] at h
      split at h
      · exact ih he h
      · cases h
      · cases h
    · simp only [eval] at h
      split at h
      · split at h
        · exact ih he h
        · cases h
      · cases h
      · cases h
    · simp only [eval] at h
      split at h
      · refine call_bool (n := n) ih (fun g tps ps pts r b hl => ?_) h
        simpa [hl] using he
      · cases h
      · cases h
    · cases he

end

/-- The functions that the sorts `ss` are compared with give Booleans. -/
def eqvsBool (fns : List FunDef) (ss : List ADTSort) : Bool :=
  ss.all fun | .Sort _ _ _ eq => eq.all fun f => match lookup_fun fns f with
    | .Ok (.FunDef _ _ _ _ _ b) => boolBody fns 100 b
    | _ => true

theorem lookup_sort_mem {s : Id} {d : ADTSort} : ∀ {ss : List ADTSort}, lookup_sort ss s = .Ok d → d ∈ ss
  | [], h => by simp [lookup_sort] at h
  | .Sort t tps inv eq :: ss, h => by
    simp only [lookup_sort] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_sort_mem h)

/-- The comparisons of values of a program of `eqvsBool` ask nothing of propositions. -/
theorem eqvsBool_sound {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (h : eqvsBool fns ss = true) : Inox.Rules.EqvPropsWF O (.Program fns cs ss is eqm ft) := by
  intro c f hse fuel tps vs t cenv hc
  exfalso
  have hf : ∀ g tps ps pts r b, lookup_fun fns f = .Ok (.FunDef g tps ps pts r b) →
      boolBody fns 100 b = true := by
    intro g tps ps pts r b hl
    unfold sort_equality at hse
    split at hse
    next hP =>
    cases hP
    split at hse
    · split at hse
      · next hs =>
        have := List.all_eq_true.mp h _ (lookup_sort_mem hs)
        subst hse
        simpa [hl] using this
      · cases hse
    · cases hse
  obtain ⟨_, e⟩ := call_bool (n := 100) (eval_boolBody 100) hf hc
  cases e

end Inox.BoolEqvs
