/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# What the value of a Boolean says of its operands

A conjunction that is `true` says that its operands are, and a disjunction that is `false` that they
are not (`boolFacts`): the checks that read an expression under the conditions around it take these
facts, which hold with the fuel and in the environment of the expression, for any truth `A` of the
quantifiers that it assumes (`facts_hold`).
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

mutual
/-- What the value `b` of the Boolean `e` says of `e` and of its operands: each of these expressions
evaluates to the Boolean with it, with the fuel and in the environment of `e` (`facts_hold`). -/
def boolFacts : Expr → Bool → List (Expr × Bool)
  | .Not a, b => (.Not a, b) :: boolFacts a !b
  | .And es, true => boolFactsL es true
  | .Or es, false => boolFactsL es false
  | .Implies a b, false => boolFacts a true ++ boolFacts b false
  | e, b => [(e, b)]

/-- What the same value of each of the expressions says. -/
def boolFactsL : List Expr → Bool → List (Expr × Bool)
  | [], _ => []
  | e :: es, b => boolFacts e b ++ boolFactsL es b
end

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

/-- The facts `Φ` hold: each of the expressions evaluates to the Boolean with it. -/
def FactsHoldA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) (Φ : List (Expr × Bool)) :
    Prop :=
  ∀ p ∈ Φ, fevalA A G O P n env p.1 = .Ok (.BoolV p.2)

theorem FactsHoldA.append {n : Int} {env : Env} {Φ Ψ : List (Expr × Bool)}
    (h1 : FactsHoldA A G O P n env Φ) (h2 : FactsHoldA A G O P n env Ψ) : FactsHoldA A G O P n env (Φ ++ Ψ) :=
  fun p hp => (List.mem_append.mp hp).elim (h1 p) (h2 p)

theorem bool_val {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : feval_boolA A G O P n env e = .Ok b) : fevalA A G O P n env e = .Ok (.BoolV b) := by
  rw [Semantics.feval_boolA] at h
  split at h
  · rename_i v hv
    split at h
    · cases h; exact hv
    · cases h
  · cases h
  · cases h

theorem and_ops {n : Int} {env : Env} : ∀ {es : List Expr},
    feval_andA A G O P n env es = .Ok (.BoolV true) → ∀ e ∈ es, fevalA A G O P n env e = .Ok (.BoolV true)
  | [], _, _, he => by cases he
  | a :: es, h, e, he => by
    rw [Semantics.feval_andA] at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hbt
        subst hbt
        rcases List.mem_cons.mp he with rfl | he
        · exact bool_val hb
        · exact and_ops h e he
      · simp at h
    · cases h
    · cases h

theorem or_ops {n : Int} {env : Env} : ∀ {es : List Expr},
    feval_orA A G O P n env es = .Ok (.BoolV false) → ∀ e ∈ es, fevalA A G O P n env e = .Ok (.BoolV false)
  | [], _, _, he => by cases he
  | a :: es, h, e, he => by
    rw [Semantics.feval_orA] at h
    split at h
    · rename_i b hb
      split at h
      · simp at h
      · rename_i hbt
        have hbf : b = false := by simpa using hbt
        subst hbf
        rcases List.mem_cons.mp he with rfl | he
        · exact bool_val hb
        · exact or_ops h e he
    · cases h
    · cases h

theorem holds_one {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : fevalA A G O P n env e = .Ok (.BoolV b)) : FactsHoldA A G O P n env [(e, b)] :=
  fun p hp => by rw [List.mem_singleton.mp hp]; exact h

mutual
/-- What the value of a Boolean says holds. -/
theorem facts_hold {n : Int} {env : Env} (e : Expr) (b : Bool)
    (h : fevalA A G O P n env e = .Ok (.BoolV b)) : FactsHoldA A G O P n env (boolFacts e b) := by
  cases e with
  | Not a =>
    rw [boolFacts]
    refine (holds_one h).append (Ψ := boolFacts a !b) ?_
    rw [fevalA] at h
    split at h
    · rename_i c hc
      have hcb : (!c) = b := by simpa using h
      have hbc : (!b) = c := by rw [← hcb, Bool.not_not]
      exact facts_hold a (!b) (by rw [hbc]; exact bool_val hc)
    · cases h
    · cases h
  | And es =>
    cases b with
    | false => rw [boolFacts]; exact holds_one h; all_goals nofun
    | true =>
      rw [fevalA] at h
      rw [boolFacts]
      exact factsL_hold es true (and_ops h)
  | Or es =>
    cases b with
    | true => rw [boolFacts]; exact holds_one h; all_goals nofun
    | false =>
      rw [fevalA] at h
      rw [boolFacts]
      exact factsL_hold es false (or_ops h)
  | Implies x y =>
    cases b with
    | true => rw [boolFacts]; exact holds_one h; all_goals nofun
    | false =>
      rw [fevalA] at h
      rw [boolFacts]
      split at h
      · rename_i c hc
        split at h
        · rename_i hct
          subst hct
          split at h
          · rename_i d hd
            have hdf : d = false := by simpa using h
            subst hdf
            exact (facts_hold x true (bool_val hc)).append (facts_hold y false (bool_val hd))
          · cases h
          · cases h
        · simp at h
      · cases h
      · cases h
  | _ => simp only [boolFacts]; exact holds_one h
termination_by sizeOf e

theorem factsL_hold {n : Int} {env : Env} (es : List Expr) (b : Bool)
    (h : ∀ e ∈ es, fevalA A G O P n env e = .Ok (.BoolV b)) : FactsHoldA A G O P n env (boolFactsL es b) := by
  cases es with
  | nil => intro p hp; simp [boolFactsL] at hp
  | cons e es =>
    rw [boolFactsL]
    exact (facts_hold e b (h e (.head _))).append (factsL_hold es b fun x hx => h x (.tail _ hx))
termination_by sizeOf es
end

end

end Inox.Bridge
