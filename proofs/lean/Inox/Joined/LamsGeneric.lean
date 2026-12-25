/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ProgramLams
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas of an instance are those of the generic body

Evaluating a body of the program at an instance of its function, with the types of `σ` for its
type parameters, comes to the lambdas that evaluating it generically comes to, in contexts whose
types are those of the generic ones with the type parameters replaced by the types of `σ`
(`lamIn_generic`), where the type check of the generic body and that of the instance give types
related so (the hypothesis `TysSubst`, which `tcE_subst` gives).

Along the way: the subexpressions that evaluation comes to type check when the expression does
(`tcE_kid`), unless they are `Error`.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
  {σ : List (Id × Ty)} {Γ : List (Id × Ty)}

theorem tcL_none_of_mem {a : Expr} (hA : tcE cs ss GT σ Γ a = none) :
    ∀ {es : List Expr}, a ∈ es → tcL cs ss GT σ Γ es = none := fun {es} hm => by
  cases h : tcL cs ss GT σ Γ es with
  | none => rfl
  | some As => obtain ⟨_, _, h⟩ := tcL_mem h a hm; rw [hA] at h; cases h

theorem tcP_mem_some {K V : Ty} : ∀ {es : List ExprPair}, tcP cs ss GT σ Γ K V es = true →
    ∀ {k c : Expr}, ExprPair.ExprPair k c ∈ es →
      (∃ U, tcE cs ss GT σ Γ k = some U) ∧ ∃ U, tcE cs ss GT σ Γ c = some U
  | [], _, _, _, hm => by cases hm
  | .ExprPair a d :: es, h, k, c, hm => by
    simp only [tcP, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      refine ⟨?_, ?_⟩
      · revert h1; cases tcE cs ss GT σ Γ a <;> simp
      · revert h2; cases tcE cs ss GT σ Γ d <;> simp
    · exact tcP_mem_some h3 hm

theorem tcP_false_of_mem {a : Expr} (hA : tcE cs ss GT σ Γ a = none) {K V : Ty} :
    ∀ {es : List ExprPair}, a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) →
      tcP cs ss GT σ Γ K V es = false := fun {es} hm => by
  cases h : tcP cs ss GT σ Γ K V es with
  | false => rfl
  | true =>
    obtain ⟨⟨k, c⟩, hp, hk⟩ := List.mem_flatMap.1 hm
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := tcP_mem_some h hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rw [hA] at h1; cases h1
    · rw [hA] at h2; cases h2

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- The subexpressions that evaluation comes to type check when the expression does, but `Error`,
which the type check skips in conditionals. -/
theorem tcE_kid {e a : Expr} {T : Ty} (h : tcE cs ss GT σ Γ e = some T) (ha : a ∈ valKids e)
    (hne : isError a = false) : ∃ U, tcE cs ss GT σ Γ a = some U := by
  cases hA : tcE cs ss GT σ Γ a with
  | some U => exact ⟨U, rfl⟩
  | none =>
    exfalso
    have hL := fun {es : List Expr} => tcL_none_of_mem (es := es) hA
    have hP := fun {K V : Ty} {es : List ExprPair} => tcP_false_of_mem (K := K) (V := V) (es := es) hA
    cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      (repeat' (obtain ha | ha := (ha : _ ∨ _))) <;> (try subst ha) <;>
      simp [tcE, tcL, hA, sc1, sc2, isTy, hne, hL, hP, *] at h <;>
      first | (simp [hP ha] at h; done) | (split at h <;> simp [hP ha] at h; done) |
        (split at h <;> simp at h; done)
end

/-- The types of `Γ` are those of `Γ0`, without refinements, with the type parameters replaced by
the types of `σ`. -/
def CtxSubst (σ : List (Id × Ty)) (Γ0 Γ : List (Id × Ty)) : Prop :=
  ∀ x, (ibVarTy Γ x).map erase = (ibVarTy Γ0 x).map fun T => erase (esubst (fun y => σ.lookup y) T)

theorem CtxSubst.cons {σ Γ0 Γ : List (Id × Ty)} (h : CtxSubst σ Γ0 Γ) {y : Id} {U0 U : Ty}
    (hU : erase U = erase (esubst (fun y => σ.lookup y) U0)) :
    CtxSubst σ ((y, U0) :: Γ0) ((y, U) :: Γ) := fun x => by
  simp only [ibVarTy]
  by_cases hx : x = y
  · simp [hx, hU]
  · simp only [hx, ↓reduceIte]; exact h x

/-- The type check of the instance at `σ`, with the instances `GT`, gives the types of the generic
one, with the instances `GT0`, with the type parameters replaced by the types of `σ`, for the expressions
that call functions of which `dF` and `dU` hold and select fields of which `dS` holds. -/
def TysSubst (P : Program) (dF dU dS : Id → Bool) (GT0 GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty)) :
    Prop :=
  ∀ (e : Expr) {Γ0 Γ : List (Id × Ty)} {T0 T : Ty}, opsE dF dU dS e = true → CtxSubst σ Γ0 Γ →
    tcE (pCs P) (pSs P) GT0 [] Γ0 e = some T0 → tcE (pCs P) (pSs P) GT σ Γ e = some T →
      erase T = erase (esubst (fun y => σ.lookup y) T0)

theorem lamIn_not_error {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr}
    (h : LamIn P GT σ Γ e Δ ps b) : isError e = false := by
  cases h with
  | lam => rfl
  | kid ha => cases e <;> first | rfl | simp [valKids] at ha
  | letV => rfl
  | letA => rfl

theorem opsP_mem {dF dU dS : Id → Bool} : ∀ {es : List ExprPair}, opsP dF dU dS es = true →
    ∀ {a : Expr}, a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) → opsE dF dU dS a = true
  | [], _, _, ha => by simp at ha
  | .ExprPair a b :: es, h, c, ha => by
    simp only [opsP, Bool.and_eq_true] at h
    rcases List.mem_append.1 (List.flatMap_cons ▸ ha) with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h.1.1
      · exact h.1.2
    · exact opsP_mem h.2 ha

theorem opsL_mem {dF dU dS : Id → Bool} : ∀ {es : List Expr}, opsL dF dU dS es = true →
    ∀ {a : Expr}, a ∈ es → opsE dF dU dS a = true
  | [], _, _, ha => by cases ha
  | e :: es, h, a, ha => by
    simp only [opsL, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact opsL_mem h.2 ha

theorem opsE_kid {dF dU dS : Id → Bool} {e a : Expr} (h : opsE dF dU dS e = true) (ha : a ∈ valKids e) :
    opsE dF dU dS a = true := by
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    simp only [opsE, Bool.and_eq_true] at h <;>
    (repeat' (obtain ha | ha := (ha : _ ∨ _))) <;> (try subst ha) <;>
    first
      | simp only [h]
      | exact opsL_mem h ha
      | exact opsL_mem h.2 ha
      | exact opsP_mem h ha
      | exact opsP_mem h.1 ha

/-- Evaluating an expression at an instance comes to the lambdas that evaluating it generically
comes to, in contexts related as the starting ones. -/
theorem lamIn_generic {P : Program} {GT0 GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} {dF dU dS : Id → Bool} (hs : TysSubst P dF dU dS GT0 GT σ) {Γ Δ : List (Id × Ty)} {e : Expr}
    {ps : List Param} {b : Expr} (h : LamIn P GT σ Γ e Δ ps b) :
    ∀ {Γ0 : List (Id × Ty)} {T0 : Ty}, opsE dF dU dS e = true → CtxSubst σ Γ0 Γ →
      tcE (pCs P) (pSs P) GT0 [] Γ0 e = some T0 →
        ∃ Δ0, LamIn P GT0 [] Γ0 e Δ0 ps b ∧ CtxSubst σ Δ0 Δ := by
  induction h with
  | lam => exact fun _ hC _ => ⟨_, .lam, hC⟩
  | kid ha hk ih =>
    intro Γ0 T0 ho hC hT
    obtain ⟨U0, hU0⟩ := tcE_kid hT ha (lamIn_not_error hk)
    obtain ⟨Δ0, h0, hr⟩ := ih (opsE_kid ho ha) hC hU0
    exact ⟨Δ0, .kid ha h0, hr⟩
  | letV ha _ ih =>
    intro Γ0 T0 ho hC hT
    simp only [opsE, Bool.and_eq_true] at ho
    simp only [tcE] at hT
    split at hT
    · rename_i U0 hU0
      obtain ⟨Δ0, h0, hr⟩ := ih ho.2 (hC.cons (hs _ ho.1 hC hU0 ha)) hT
      exact ⟨Δ0, .letV hU0 h0, hr⟩
    · cases hT
  | letA _ ih =>
    intro Γ0 T0 ho hC hT
    simp only [opsE, Bool.and_eq_true] at ho
    simp only [tcE] at hT
    split at hT
    · rename_i U0 hU0
      obtain ⟨Δ0, h0, hr⟩ := ih ho.1 hC hU0
      exact ⟨Δ0, .letA h0, hr⟩
    · cases hT

end Inox.Joined
