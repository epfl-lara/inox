/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
import all Inox.Semantics

@[expose] public section

/-!
# The calls of the same interpretations agree from evaluation below them

Two programs with the same interpretations, with oracles that resolve types alike, call them alike at each fuel where
evaluation agrees below it (`interpsAgreeAt_same`): a call evaluates the body of the interpretation with one less fuel,
so where the bodies type check at the instances of the tables, as `interpsTypedAt_of_bodies` asks, and come to the
assumptions of `Q`, the agreement of evaluation gives that of the calls. This is the step of `AgreeSteps.interps` for
programs that differ in their answers only, and for the interpretations that two programs share.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {A : Ask} {P P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}

/-- `g` is `r` from some fuel on, where `g` at each fuel is `h` at one less. -/
theorem EvIs.shift {α : Type} {g h : Int → Result α} {r : Result α} (hg : ∀ m, 0 < m → g m = h (m - 1))
    (hr : EvIs h r) : EvIs g r := by
  obtain ⟨N, hN⟩ := hr
  exact ⟨max N 0 + 1, fun m hm => by
    rw [hg m (by omega)]; exact hN _ (by omega)⟩

/-- A result that is the same at every positive fuel is eventually what it is. -/
theorem EvIs.const {α : Type} {g : Int → Result α} {r : Result α} (hg : ∀ m, 0 < m → g m = r) : EvIs g r :=
  ⟨1, fun m hm => hg m (by omega)⟩

/-- **The calls of the same interpretations agree at the fuel `n` where evaluation agrees below it**, where the
bodies of the interpretations type check at the instances of the tables that `P` accepts and come to the assumptions
of `Q`. -/
theorem interpsAgreeAt_same (hs : pIs P₂ = pIs P₁) (hr : O₁.resolve_all = O₂.resolve_all)
    (hB : ∀ GT, GTOk P GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ f' us ps pts r body, lookup_interpretation (pIs P₁) f tps =
        .Ok (.Interpretation f' us ps pts r body) →
      ∃ GT', GTOk P GT' ∧ ps.length = Ts.length ∧
        tcE (pCs P) (pSs P) GT' [] (ps.zip (erase_all Ts)) body = some (erase U) ∧
        LamsOk A P GT' [] (ps.zip (erase_all Ts)) body ∧ AsmsOk Q body)
    {n : Int} (hpred : 0 < n → EvAgree A P Q O₁ P₁ O₂ P₂ (n - 1)) :
    InterpsAgreeAt A P O₁ P₁ O₂ P₂ n := by
  intro GT hGT f tps Ts U hf tps0 tenv xs ht hx hne
  have hn : 0 < n := by
    by_contra h
    exact hne (by rw [callInterp]; simp only [show n ≤ 0 by omega, dite_true])
  have hc : ∀ (O : Oracle) (P' : Program) (m : Int), 0 < m → callInterp O P' true m f tps0 tenv xs =
      match lookup_interpretation (pIs P') f (erase_all (O.resolve_all tenv tps0)) with
      | .Ok (.Interpretation _ _ params _ _ body) =>
        match bind_all params xs with
        | .Ok bs => eval O P' true (m - 1) (.Env [] bs) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
    intro O P' m hm
    rw [callInterp]
    simp only [show ¬m ≤ 0 by omega, dite_false]
    cases P'; rfl
  have hc2 : ∀ m, 0 < m → callInterp O₂ P₂ true m f tps0 tenv xs =
      match lookup_interpretation (pIs P₁) f tps with
      | .Ok (.Interpretation _ _ params _ _ body) =>
        match bind_all params xs with
        | .Ok bs => eval O₂ P₂ true (m - 1) (.Env [] bs) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := fun m hm => by rw [hc O₂ P₂ m hm, hs, ← hr, ht]
  rw [hc O₁ P₁ n hn, ht] at hne ⊢
  rcases hl : lookup_interpretation (pIs P₁) f tps with ⟨⟨f', us, params, pts, r0, body⟩⟩ | _ | _
  · simp only [hl] at hne hc2 ⊢
    rcases hbs : bind_all params xs with bs | _ | _
    · simp only [hbs] at hne hc2 ⊢
      obtain ⟨GT', hGT', hlen, hok, hL, hQ⟩ := hB GT hGT f tps Ts U hf _ _ _ _ _ _ hl
      have hE := ctxV_bind (Ts := erase_all Ts) (ctxV_nil (vs := [])) (by rwa [erase_all_erase_all]) hbs
      have hBd := CtxBound.bind (Γ := []) (vs := []) (b := body) (Ts := erase_all Ts)
        (by rw [erase_all_len]; exact hlen) hbs
        fun x _ _ => by simp [ibVarTy, lookup_var]
      simp only [append_env_nil, List.append_nil] at hE hBd
      exact EvIs.shift hc2 (hpred hn GT' hGT' _ _ _ (erase U) _ _ [] _ hok (hL.root (.inr tysOk_nil))
        rooted_self hE hBd tyAgree_nil hQ hne)
    · simp only [hbs] at hc2 ⊢; exact EvIs.const hc2
    · simp [hbs] at hne
  · simp only [hl] at hc2 ⊢; exact EvIs.const hc2
  · simp [hl] at hne

end

end Inox.Joined
