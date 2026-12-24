/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FoEq
public import Inox.Joined.SimOpsN
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Any operation before and after a step
-/

namespace Inox.Joined.Follow

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

section
variable {O : Oracle} {P : Program} {S : Prop}

/-! ## The operands of an operation -/

theorem parts_sub {a : Expr} : ∀ {es : List ExprPair}, a ∈ partsOf es → sizeOf a < sizeOf es ∧
    ∀ x, occurs_free x a = true → occurs_free_entries x es = true
  | [], h => by simp [partsOf] at h
  | .ExprPair k v :: es, h => by
    simp only [partsOf, List.mem_cons] at h
    simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec, occurs_free_entries, Bool.or_eq_true]
    rcases h with rfl | rfl | h
    · exact ⟨by omega, fun x hx => .inl (.inl hx)⟩
    · exact ⟨by omega, fun x hx => .inl (.inr hx)⟩
    · have ih := parts_sub h
      exact ⟨by omega, fun x hx => .inr (ih.2 x hx)⟩

/-- The operands of an operation are smaller than it, and their free variables are free in it. -/
theorem view_sub {e : Expr} {op : List Expr → Expr} {es : List Expr} (h : view e = some (op, es))
    {a : Expr} (ha : a ∈ es) : sizeOf a < sizeOf e ∧ ∀ x, occurs_free x a = true → occurs_free x e = true := by
  have mem : ∀ {es : List Expr}, a ∈ es → sizeOf a < sizeOf es ∧
      ∀ x, occurs_free x a = true → occurs_free_exprs x es = true := fun h =>
    ⟨List.sizeOf_lt_of_mem h, fun _ hx => occurs_free_exprs_of_mem hx h⟩
  cases e <;> simp only [view, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h
  case FunctionInvocation | UninterpretedCall | ADT | Tuple | FiniteSet =>
    have := mem ha
    refine ⟨?_, fun x hx => ?_⟩
    · have := this.1; simp only [Expr.FunctionInvocation.sizeOf_spec, Expr.UninterpretedCall.sizeOf_spec,
        Expr.ADT.sizeOf_spec, Expr.Tuple.sizeOf_spec, Expr.FiniteSet.sizeOf_spec]; omega
    · simp [occurs_free, this.2 x hx]
  case Application =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨by simp only [Expr.Application.sizeOf_spec]; omega, fun x hx => by simp [occurs_free, hx]⟩
    · have := mem ha
      exact ⟨by simp only [Expr.Application.sizeOf_spec]; omega,
        fun x hx => by simp [occurs_free, this.2 x hx]⟩
  case FiniteBag =>
    have := parts_sub ha
    exact ⟨by simp only [Expr.FiniteBag.sizeOf_spec]; omega,
      fun x hx => by simp [occurs_free, this.2 x hx]⟩
  case FiniteMap =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨by simp only [Expr.FiniteMap.sizeOf_spec]; omega, fun x hx => by simp [occurs_free, hx]⟩
    · have := parts_sub ha
      exact ⟨by simp only [Expr.FiniteMap.sizeOf_spec]; omega,
        fun x hx => by simp [occurs_free, this.2 x hx]⟩
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    first
    | (subst ha
       exact ⟨by simp +arith, fun x hx => by simp [occurs_free, hx]⟩)
    | (rcases ha with rfl | rfl <;> exact ⟨by simp +arith, fun x hx => by simp [occurs_free, hx]⟩)
    | (rcases ha with rfl | rfl | rfl <;> exact ⟨by simp +arith, fun x hx => by simp [occurs_free, hx]⟩)
    | (rcases ha with rfl | rfl | rfl | rfl <;>
        exact ⟨by simp +arith, fun x hx => by simp [occurs_free, hx]⟩)

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}
  {σ Γ : List (Id × Ty)}

theorem parts_typed {K V : Ty} : ∀ {es : List ExprPair}, tcP cs ss GT σ Γ K V es = true → ∀ a ∈ partsOf es,
    ∃ U, tcE cs ss GT σ Γ a = some U
  | [], _, a, ha => by simp [partsOf] at ha
  | .ExprPair k v :: es, h, a, ha => by
    simp only [tcP, Bool.and_eq_true] at h
    simp only [partsOf, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · cases h1 : tcE cs ss GT σ Γ a
      · simp [h1] at h
      · exact ⟨_, rfl⟩
    · cases h1 : tcE cs ss GT σ Γ a
      · simp [h1] at h
      · exact ⟨_, rfl⟩
    · exact parts_typed h.2 a ha

/-- The operands of a type-checked operation type check. -/
theorem view_typed {e : Expr} {op : List Expr → Expr} {es : List Expr} (h : view e = some (op, es))
    {T : Ty} (ht : tcE cs ss GT σ Γ e = some T) : ∀ a ∈ es, ∃ U, tcE cs ss GT σ Γ a = some U := by
  intro a ha
  cases h1 : tcE cs ss GT σ Γ a with
  | some U => exact ⟨U, rfl⟩
  | none =>
    exfalso
    have lst : ∀ {es : List Expr}, a ∈ es → tcL cs ss GT σ Γ es = none := fun {es} ha => by
      cases h2 : tcL cs ss GT σ Γ es with
      | none => rfl
      | some Ts => obtain ⟨U, _, hU⟩ := tcL_mem h2 a ha; rw [h1] at hU; cases hU
    have prs : ∀ {K V : Ty} {es : List ExprPair}, a ∈ partsOf es → tcP cs ss GT σ Γ K V es = false :=
      fun {K V es} ha => by
        cases h2 : tcP cs ss GT σ Γ K V es with
        | false => rfl
        | true => obtain ⟨U, hU⟩ := parts_typed h2 a ha; rw [h1] at hU; cases hU
    cases e <;> simp only [view, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
      obtain ⟨-, rfl⟩ := h
    case FunctionInvocation | ADT | Tuple | FiniteSet =>
      simp only [tcE, lst ha] at ht
      (repeat' split at ht) <;> simp_all
    case UninterpretedCall => simp [tcE] at ht
    case Application =>
      rcases List.mem_cons.1 ha with rfl | ha
      · simp [tcE, h1] at ht
      · simp only [tcE, lst ha] at ht
        (repeat' split at ht) <;> simp_all
    case FiniteBag => simp [tcE, prs ha] at ht
    case FiniteMap =>
      rcases List.mem_cons.1 ha with rfl | ha
      · simp [tcE, h1] at ht
      · simp only [tcE, prs ha] at ht
        split at ht <;> simp at ht
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      first
      | (subst ha; simp [tcE, h1, sc1, isTy] at ht)
      | (rcases ha with rfl | rfl <;> simp [tcE, h1, sc1, sc2, isTy] at ht)
      | (rcases ha with rfl | rfl | rfl <;> simp [tcE, h1, sc2, isTy] at ht)
      | (rcases ha with rfl | rfl | rfl | rfl <;> simp [tcE, h1, sc2, isTy] at ht)

end

end

end Inox.Joined.Follow
