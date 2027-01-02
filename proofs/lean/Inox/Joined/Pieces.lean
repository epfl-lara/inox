/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Decide
import all Inox.Semantics

@[expose] public section

/-!
# The branches of a body

`branches` gives the expressions that the conditionals of a body choose between, each with the conditions of its
branch, under the bindings that they are in. The body has the value of the one whose conditions hold
(`branches_of_eval`, `eval_of_branch`). The conditions and the expressions are the `pieces` of the body, which have types
where the body has one (`infer_pieces`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- The expressions that the conditionals of an expression choose between, with the conditions of each and the values
that they have there. -/
def branches : Expr → List (List (Expr × Bool) × Expr)
  | .IfExpr c a b => (branches a).map (fun l => ((c, true) :: l.1, l.2)) ++
      (branches b).map fun l => ((c, false) :: l.1, l.2)
  | .Let x v b => (branches b).map fun l => (l.1.map fun p => (.Let x v p.1, p.2), .Let x v l.2)
  | .Error => []
  | e => [([], e)]

/-- The conditions of the branches of an expression, and the expressions in them. -/
def pieces (e : Expr) : List Expr := (branches e).flatMap fun l => l.2 :: l.1.map Prod.fst

/-- `p` is the body `e` of a function with results of the type `ret`, or, for `pc`, a piece of it where these are of a
datatype. -/
def PieceOf (pc : Bool) (ret : Ty) (e p : Expr) : Prop :=
  p = e ∨ pc = true ∧ p ∈ pieces e ∧ ∃ s tps, ret = .ADTType s tps

section
variable {G : Graph} {O : Oracle} {P : Program}

theorem feval_boolA_iff {A : Asm} {n : Int} {env : Env} {e : Expr} {b : Bool} :
    feval_boolA A G O P n env e = .Ok b ↔ fevalA A G O P n env e = .Ok (.BoolV b) := by
  rw [feval_boolA]
  constructor <;> intro h
  · split at h
    · split at h
      · cases h; assumption
      · cases h
    · cases h
    · cases h
  · simp [h]

/-- **An expression with a value has that of a branch** whose conditions have the values that they have there. -/
theorem branches_of_eval : ∀ (e : Expr) {n : Int} {env : Env} {v : Value}, feval G O P n env e = .Ok v →
    ∃ l ∈ branches e, (∀ p ∈ l.1, feval G O P n env p.1 = .Ok (.BoolV p.2)) ∧ feval G O P n env l.2 = .Ok v := by
  intro e
  fun_induction branches e with
  | case1 c a b iha ihb =>
    intro n env v h
    rw [fevalA] at h
    split at h <;> try cases h
    next c0 hc =>
    cases c0
    swap
    · obtain ⟨l, hl, h1, h2⟩ := iha h
      refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩), fun p hp => ?_, h2⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact feval_boolA_iff.mp hc
      · exact h1 p hp
    · obtain ⟨l, hl, h1, h2⟩ := ihb h
      refine ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), fun p hp => ?_, h2⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact feval_boolA_iff.mp hc
      · exact h1 p hp
  | case2 x u b ih =>
    intro n env v h
    obtain ⟨tys, bs⟩ := env
    rw [fevalA] at h
    split at h <;> try cases h
    next w hw =>
    obtain ⟨l, hl, h1, h2⟩ := ih h
    refine ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, fun p hp => ?_, ?_⟩
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      rw [fevalA]; simp only [hw]; exact h1 p0 hp0
    · rw [fevalA]; simp only [hw]; exact h2
  | case3 =>
    intro n env v h
    rw [fevalA] at h; cases h
  | case4 e _ _ _ =>
    intro n env v h
    exact ⟨_, List.mem_singleton_self _, fun p hp => (List.not_mem_nil hp).elim, h⟩

/-- **An expression has the value of a branch** whose conditions have the values that they have there. -/
theorem eval_of_branch : ∀ (e : Expr) {n : Int} {env : Env} {v : Value}, ∀ l ∈ branches e,
    (∀ p ∈ l.1, feval G O P n env p.1 = .Ok (.BoolV p.2)) → feval G O P n env l.2 = .Ok v →
      feval G O P n env e = .Ok v := by
  intro e
  fun_induction branches e with
  | case1 c a b iha ihb =>
    intro n env v l hl h1 h2
    rcases List.mem_append.mp hl with hl | hl <;> obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    · have hc := feval_boolA_iff.mpr (h1 _ (.head _))
      rw [fevalA]; simp only [hc]
      exact iha l0 hl0 (fun p hp => h1 p (.tail _ hp)) h2
    · have hc := feval_boolA_iff.mpr (h1 _ (.head _))
      rw [fevalA]; simp only [hc]
      exact ihb l0 hl0 (fun p hp => h1 p (.tail _ hp)) h2
  | case2 x u b ih =>
    intro n env v l hl h1 h2
    obtain ⟨tys, bs⟩ := env
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    simp only [fevalA] at h1 h2 ⊢
    split at h2 <;> try cases h2
    next w hw =>
    refine ih l0 hl0 (fun p hp => ?_) h2
    have h := h1 (.Let x u p.1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only at h
    rw [fevalA] at h
    simpa only [hw] using h
  | case3 => intro n env v l hl; cases hl
  | case4 e _ _ _ =>
    intro n env v l hl _ h2
    cases List.mem_singleton.mp hl
    exact h2

end

section
open Inox.Quotient
variable {K : Table} (hK : ∀ Γ e, K.exp Γ e = none)
include hK

/-- **The branches of an expression with a type have its type**, and their conditions are Booleans. -/
theorem infer_branches : ∀ (e : Expr) {Γ : List (Id × ST)} {w : Bool} {T : ST}, infer K Γ w e = some T →
    ∀ l ∈ branches e, (∀ p ∈ l.1, infer K Γ false p.1 = some .bool) ∧ infer K Γ w l.2 = some T := by
  intro e
  fun_induction branches e with
  | case1 c a b iha ihb =>
    intro Γ w T h l hl
    rw [infer, hK] at h
    dsimp only at h
    split at h
    swap
    · cases h
    next hc =>
    have hc := isT_eq hc
    have key : (isErr a = false → infer K Γ w a = some T) ∧ (isErr b = false → infer K Γ w b = some T) := by
      split at h
      · next he => exact ⟨fun h' => absurd he (by simp [h']), fun _ => h⟩
      split at h
      · next he => exact ⟨fun _ => h, fun h' => absurd he (by simp [h'])⟩
      split at h
      · split at h
        · next ha hb => cases h; exact ⟨fun _ => ha, fun _ => isT_eq hb⟩
        · cases h
      · cases h
    have herr : ∀ {e : Expr} {l : List (Expr × Bool) × Expr}, l ∈ branches e → isErr e = false := by
      intro e l h
      cases e <;> first | rfl | simp [branches] at h
    rcases List.mem_append.mp hl with hl | hl <;> obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    · obtain ⟨h1, h2⟩ := iha (key.1 (herr hl0)) l0 hl0
      exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hc) (h1 p), h2⟩
    · obtain ⟨h1, h2⟩ := ihb (key.2 (herr hl0)) l0 hl0
      exact ⟨fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hc) (h1 p), h2⟩
  | case2 x u b ih =>
    intro Γ w T h l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    rw [infer, hK] at h
    dsimp only at h
    split at h
    swap
    · cases h
    next U hU =>
    obtain ⟨h1, h2⟩ := ih h l0 hl0
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      rw [infer, hK]; simp only [hU]; exact h1 p0 hp0
    · rw [infer, hK]; simp only [hU]; exact h2
  | case3 => intro Γ w T _ l hl; cases hl
  | case4 e _ _ _ =>
    intro Γ w T h l hl
    cases List.mem_singleton.mp hl
    exact ⟨fun p hp => (List.not_mem_nil hp).elim, h⟩

/-- The pieces of an expression with a type of a shape have types of shapes. -/
theorem infer_pieces {e : Expr} {Γ : List (Id × ST)} {S : Shape} (h : infer K Γ false e = some (.sh S)) :
    ∀ p ∈ pieces e, ∃ S', infer K Γ false p = some (.sh S') := by
  intro p hp
  obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨h1, h2⟩ := infer_branches hK e h l hl
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨S, h2⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, h1 q hq⟩

end

end Inox.Joined
