/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehRel
import Inox.Equivalent

/-!
# Howe's closure is kept by evaluation

An expression, evaluated in two environments related by Howe's closure (`HE`), has related results
(`HV`), the second eventually: `ER2 HV`. Getting stuck counts as a result, so a stuck evaluation
is matched by one that gets stuck eventually.

The evaluator is written as chains of matches on the results of the sub-evaluations, which `bnd`
names, and `er2_bnd` composes.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

/-- Eventually related results: a result of the first evaluation, other than running out of fuel,
is related to the result of the second at every large enough fuel. -/
def ER2 {α β : Type} (R : α → β → Prop) (r : Result α) (G : Int → Result β) : Prop :=
  r ≠ .OutOfFuel → ∃ N r', RR R r r' ∧ ∀ m, N ≤ m → G m = r'

/-- A match on a result that passes on failures. -/
def bnd {α β : Type} (r : Result α) (k : α → Result β) : Result β :=
  match r with
  | .Ok x => k x
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

@[simp] theorem bnd_ok {α β : Type} (x : α) (k : α → Result β) : bnd (.Ok x) k = k x := rfl
@[simp] theorem bnd_stuck {α β : Type} (k : α → Result β) : bnd .Stuck k = .Stuck := rfl
@[simp] theorem bnd_oof {α β : Type} (k : α → Result β) : bnd .OutOfFuel k = .OutOfFuel := rfl

theorem er2_bnd {α β γ δ : Type} {R1 : α → β → Prop} {R : γ → δ → Prop} {r : Result α}
    {G : Int → Result β} {K : α → Result γ} {K' : Int → β → Result δ} (h : ER2 R1 r G)
    (k : ∀ x y, R1 x y → ER2 R (K x) (fun m => K' m y)) :
    ER2 R (bnd r K) (fun m => bnd (G m) (K' m)) := by
  intro hne
  cases r with
  | OutOfFuel => exact absurd rfl hne
  | Stuck =>
    obtain ⟨N, r', hr, hG⟩ := h (by simp)
    cases r' <;> simp only [RR] at hr
    exact ⟨N, .Stuck, trivial, fun m hm => by simp [hG m hm]⟩
  | Ok x =>
    obtain ⟨N, r', hr, hG⟩ := h (by simp)
    cases r' <;> simp only [RR] at hr
    rename_i y
    obtain ⟨N2, r2, hr2, hK⟩ := k x y hr hne
    exact ⟨max N N2, r2, hr2, fun m hm => by
      simp only [hG m (by omega)]
      exact hK m (by omega)⟩

theorem er2_const {α β : Type} {R : α → β → Prop} {r : Result α} {r' : Result β}
    (h : RR R r r') : ER2 R r (fun _ => r') :=
  fun _ => ⟨0, r', h, fun _ _ => rfl⟩

theorem er2_mono {α β : Type} {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b)
    {r : Result α} {G : Int → Result β} (h : ER2 R r G) : ER2 R' r G := by
  intro hne
  obtain ⟨N, r', hr, hG⟩ := h hne
  refine ⟨N, r', ?_, hG⟩
  cases r <;> cases r' <;> simp_all [RR]

/-- Eventually equal right sides. -/
theorem er2_tail {α β : Type} {R : α → β → Prop} {r : Result α} {G G' : Int → Result β}
    (N : Int) (hG : ∀ m, N ≤ m → G m = G' m) (h : ER2 R r G') : ER2 R r G := by
  intro hne
  obtain ⟨N2, r', hr, hG'⟩ := h hne
  exact ⟨max N N2, r', hr, fun m hm => by
    rw [hG m (by omega)]; exact hG' m (by omega)⟩

variable {O : Oracle} {P : Program}

/-! ## Inversions of Howe's closure -/

theorem hc_scalar {v u : Value} (h : HC O P v u) (hv : scalar v = true) : u = v := by
  cases h <;> simp_all [scalar]

theorem bisim_scalar {v w : Value} (h : Bisim O P v w) (hv : scalar v = true) : w = v := by
  have := bisim_step h
  cases v <;> cases w <;> simp_all [scalar, BStep]

/-- Related values are the same scalar, or neither is a scalar. -/
theorem hv_scalar_or {v w : Value} (h : HV O P v w) :
    v = w ∨ (scalar v = false ∧ scalar w = false) := by
  cases h with
  | mk hc hb =>
    rename_i u
    cases hv : scalar v
    · have hu : scalar u = false := by
        cases hc <;> simp_all [scalar]
      have hw : scalar w = false := by
        have := bisim_step hb
        cases u <;> simp [scalar] at hu <;> cases w <;> simp_all [scalar, BStep]

      exact .inr ⟨rfl, hw⟩
    · have := hc_scalar hc hv; subst this
      exact .inl (bisim_scalar hb hv).symm

theorem hv_strict1 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (g : Value → Result α)
    (hg : ∀ a, scalar a = false → g a = .Stuck) {a a' : Value} (ha : HV O P a a') :
    RR R (g a) (g a') := by
  rcases hv_scalar_or ha with rfl | ⟨h1, h2⟩
  · exact RR.refl hR _
  · rw [hg _ h1, hg _ h2]; exact trivial

theorem hv_strict2 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (g : Value → Value → Result α)
    (hl : ∀ a b, scalar a = false → g a b = .Stuck)
    (hr : ∀ a b, scalar b = false → g a b = .Stuck) {a a' b b' : Value} (ha : HV O P a a')
    (hb : HV O P b b') : RR R (g a b) (g a' b') := by
  rcases hv_scalar_or ha with rfl | ⟨h1, h2⟩
  · rcases hv_scalar_or hb with rfl | ⟨h3, h4⟩
    · exact RR.refl hR _
    · rw [hr _ _ h3, hr _ _ h4]; exact trivial
  · rw [hl _ _ h1, hl _ _ h2]; exact trivial

end Inox.Joined
