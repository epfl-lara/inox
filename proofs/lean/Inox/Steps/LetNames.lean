/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Lets up to the names of their variables

A step of `logic` renames the variables of lets, and puts the variables and the literals that lets
bind in the places of theirs. `letNames` does both at the lets at the root of an expression: the lets
of variables and literals go, and the variables of the others are numbered. It keeps every result
(`letNames_eval`), so two expressions that it makes the same have the same results
(`letNamesCheck_ok`, `letNamesCheck_stuck`).
-/

namespace Inox.Steps.LetNames

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- Whether the expression is a literal, or a variable of `B`, or any one where `B` is nothing. -/
def isAtom (B : Option (List Id)) : Expr → Bool
  | .Variable y => B.all (·.contains y)
  | .IntegerLiteral _ | .BooleanLiteral _ | .CharLiteral _ | .UnitLiteral => true
  | _ => false

/-- The expression without the lets at its root of the atoms of `B` (`isAtom`), where the variables
of its others are numbered from `k`. -/
def letNames : Nat → Option (List Id) → Nat → Expr → Expr
  | n + 1, B, k, .Let x v b =>
    let b' := letNames n (B.map (x :: ·)) (if isAtom B v then k else k + 1) b
    if isAtom B v then (substL x v 1000 b').getD (.Let x v b')
    else
      let y := s!"let@{k}"
      if occurs_free y b' then .Let x v b'
      else ((substL x (.Variable y) 1000 b').map (.Let y v ·)).getD (.Let x v b')
  | _, _, _, t => t

/-- Whether the two expressions are the same but for the names and the atoms of the lets at their
roots. The variables `B0` have values, and also `B`, unless `anyVar`: a variable that a let of `t`
binds then has a value wherever `t` does. -/
def letNamesCheck (anyVar : Bool) (B0 B : List Id) (t t' : Expr) : Bool :=
  exprEq 1000 (letNames 100 (if anyVar then none else some (B ++ B0)) 0 t) (letNames 100 (some B0) 0 t')

/-- The variables of `B` have values. -/
def Bound (env : Env) : Option (List Id) → Prop
  | some B => ∀ x ∈ B, ∃ v, lookup_var (env_vars env) x = .Ok v
  | none => False

theorem bound_bind {env : Env} {x : Id} {w : Value} :
    ∀ {B : Option (List Id)}, Bound env B → Bound (env_bind env x w) (B.map (x :: ·))
  | some B, h => fun y hy => by
    cases env with
    | Env tys vars =>
    simp only [env_bind, env_vars, lookup_var]
    by_cases hx : y = x
    · exact ⟨w, by simp [hx]⟩
    · obtain ⟨v, hv⟩ := h y ((List.mem_cons.mp hy).resolve_left hx)
      exact ⟨v, by simpa [hx, env_vars] using hv⟩

section
variable {A : Asm} {O : Oracle} {P : Program}

/-- An atom has a value, or it is a variable without one, which gets stuck. -/
theorem isAtom_eval {B : Option (List Id)} {v : Expr} (h : isAtom B v = true) (n : Int) (env : Env) :
    (∃ w, fevalA A noGraph O P n env v = .Ok w) ∨
      (fevalA A noGraph O P n env v = .Stuck ∧ ¬ Bound env B) := by
  unfold isAtom at h
  split at h
  · next y =>
    simp only [fevalA]
    cases hl : lookup_var (env_vars env) y with
    | Ok w => exact .inl ⟨w, rfl⟩
    | Stuck =>
      refine .inr ⟨rfl, fun hB => ?_⟩
      cases B with
      | none => exact hB
      | some B =>
        obtain ⟨w, hw⟩ := hB y (by simpa using h)
        rw [hl] at hw; cases hw
    | OutOfFuel => exact absurd hl (Inox.Equivalent.lookup_not_oof _ _)
  · exact .inl ⟨_, by rw [fevalA]⟩
  · exact .inl ⟨_, by rw [fevalA]⟩
  · exact .inl ⟨_, by rw [fevalA]⟩
  · exact .inl ⟨_, by rw [fevalA]⟩
  · cases h

/-- `letNames` keeps the results of an expression, or the expression gets stuck at a variable without a
value, which isn't one of `B` then. -/
theorem letNames_eval (hA : Inox.FLocal.ALocal A) (n : Int) :
    ∀ (m : Nat) (B : Option (List Id)) (k : Nat) (t : Expr) (env : Env),
      fevalA A noGraph O P n env (letNames m B k t) = fevalA A noGraph O P n env t ∨
        (fevalA A noGraph O P n env t = .Stuck ∧ ¬ Bound env B)
  | m, B, k, t, env => by
    unfold letNames
    split
    swap
    · exact .inl rfl
    next m x v b =>
    dsimp only
    generalize hb' : letNames m (B.map (x :: ·)) (if isAtom B v then k else k + 1) b = b'
    have ih : ∀ w, fevalA A noGraph O P n (env_bind env x w) b' = fevalA A noGraph O P n (env_bind env x w) b ∨
        (fevalA A noGraph O P n (env_bind env x w) b = .Stuck ∧ ¬ Bound env B) := fun w => by
      rw [← hb']
      exact (letNames_eval hA n m _ _ b (env_bind env x w)).imp id fun h => ⟨h.1, fun hB => h.2 (bound_bind hB)⟩
    have hlet : fevalA A noGraph O P n env (.Let x v b') = fevalA A noGraph O P n env (.Let x v b) ∨
        (fevalA A noGraph O P n env (.Let x v b) = .Stuck ∧ ¬ Bound env B) := by
      simp only [fevalA]
      cases hv : fevalA A noGraph O P n env v with
      | Ok w => exact ih w
      | Stuck => exact .inl rfl
      | OutOfFuel => exact .inl rfl
    split
    · next ha =>
      cases hs : substL x v 1000 b' with
      | none => exact hlet
      | some e =>
        simp only [Option.getD_some]
        rcases isAtom_eval (A := A) (O := O) (P := P) ha n env with ⟨w, hw⟩ | ⟨hv, hB⟩
        · rw [← substL_eval hA hw 1000 b' e hs]
          simpa only [fevalA, hw] using ih w
        · exact .inr ⟨by rw [fevalA, hv], hB⟩
    · split
      · exact hlet
      · next hy =>
        cases hs : substL x (.Variable s!"let@{k}") 1000 b' with
        | none => exact hlet
        | some e =>
          simp only [Option.map_some, Option.getD_some]
          revert hy hs
          generalize s!"let@{k}" = y
          intro hy hs
          rw [show fevalA A noGraph O P n env (.Let y v e) = fevalA A noGraph O P n env (.Let x v b') from ?_]
          · exact hlet
          simp only [fevalA]
          cases hv : fevalA A noGraph O P n env v with
          | Stuck => rfl
          | OutOfFuel => rfl
          | Ok w =>
            dsimp only
            have hw : fevalA A noGraph O P n (env_bind env y w) (.Variable y) = .Ok w := by
              cases env; simp [fevalA, env_bind, env_vars, lookup_var]
            rw [← substL_eval hA hw 1000 b' e hs]
            cases env with
            | Env tys vars =>
            refine (Inox.FLocal.flocal_all hA _).1 b' (Nat.lt_succ_self _) n tys _ _ fun z hz => ?_
            have hzy : z ≠ y := fun h => hy (h ▸ hz)
            simp only [lookup_var, hzy, dite_false]

theorem letNamesCheck_ok (hA : Inox.FLocal.ALocal A) {any : Bool} {B0 B : List Id} {t t' : Expr}
    (h : letNamesCheck any B0 B t t' = true) {n : Int} {env : Env} (hB : Bound env (some B0)) {v : Value}
    (hv : fevalA A noGraph O P n env t = .Ok v) : fevalA A noGraph O P n env t' = .Ok v := by
  have he := exprEq_eq _ _ _ h
  rcases letNames_eval (O := O) (P := P) hA n 100 (if any then none else some (B ++ B0)) 0 t env with h1 | h1
  · rcases letNames_eval (O := O) (P := P) hA n 100 (some B0) 0 t' env with h2 | h2
    · rw [← h2, ← he, h1, hv]
    · exact absurd hB h2.2
  · rw [h1.1] at hv; cases hv

theorem letNamesCheck_stuck (hA : Inox.FLocal.ALocal A) {B0 B : List Id} {t t' : Expr}
    (h : letNamesCheck false B0 B t t' = true) {n : Int} {env : Env} (hB : Bound env (some (B ++ B0)))
    (hv : fevalA A noGraph O P n env t = .Stuck) : fevalA A noGraph O P n env t' = .Stuck := by
  have he := exprEq_eq _ _ _ h
  rcases letNames_eval (O := O) (P := P) hA n 100 (some (B ++ B0)) 0 t env with h1 | h1
  · rcases letNames_eval (O := O) (P := P) hA n 100 (some B0) 0 t' env with h2 | h2
    · simp only [Bool.false_eq_true, ite_false] at he
      rw [← h2, ← he, h1, hv]
    · exact absurd (fun x hx => hB x (List.mem_append_right _ hx)) h2.2
  · exact absurd hB h1.2

end

end Inox.Steps.LetNames
