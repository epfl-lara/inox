/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehRel
public import Inox.Equivalent
import all Inox.Semantics

@[expose] public section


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

theorem hl_bisim : ∀ {xs us ys : List Value}, HL O P xs us → LRel (Bisim O P) us ys → HL O P xs ys
  | [], [], [], .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h t, ⟨hb, hbs⟩ => .cons (hv_bisim h hb) (hl_bisim t hbs)

theorem hb_bisim : ∀ {xs us ys : List BagEntry}, HB O P xs us → BagRel (Bisim O P) us ys →
    HB O P xs ys
  | [], [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .BagEntry _ _ :: _, .cons h t, ⟨hk, hb, hbs⟩ => by
    subst hk; exact .cons (hv_bisim h hb) (hb_bisim t hbs)
  | _ :: _, .BagEntry _ _ :: _, [], _, h => by simp [BagRel] at h

theorem hm_bisim : ∀ {xs us ys : List MapEntry}, HM O P xs us → MapRel (Bisim O P) us ys →
    HM O P xs ys
  | [], [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .MapEntry _ _ :: _, .cons h hv t, ⟨hb, hb2, hbs⟩ =>
    .cons (hv_bisim h hb) (hv_bisim hv hb2) (hm_bisim t hbs)
  | _ :: _, .MapEntry _ _ :: _, [], _, h => by simp [MapRel] at h

theorem he_bisim : ∀ {xs us ys : List Binding}, HE O P xs us → BindRel (Bisim O P) us ys →
    HE O P xs ys
  | [], [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .Binding _ _ :: _, .cons h t, ⟨hx, hb, hbs⟩ => by
    subst hx; exact .cons (hv_bisim h hb) (he_bisim t hbs)
  | _ :: _, .Binding _ _ :: _, [], _, h => by simp [BindRel] at h

theorem hv_tuple {xs : List Value} {w : Value} (h : HV O P (.TupleV xs) w) :
    ∃ ys, w = .TupleV ys ∧ HL O P xs ys := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | tuple hl =>
    have := bisim_step hb
    cases w <;> simp [BStep, scalarV] at this
    exact ⟨_, rfl, hl_bisim hl this⟩

theorem hv_adt {c : Id} {t : List Ty} {xs : List Value} {w : Value}
    (h : HV O P (.ADTV c t xs) w) : ∃ ys, w = .ADTV c t ys ∧ HL O P xs ys := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | adt hl =>
    have := bisim_step hb
    cases w <;> simp [BStep, scalarV] at this
    obtain ⟨rfl, rfl, h3⟩ := this
    exact ⟨_, rfl, hl_bisim hl h3⟩

theorem hv_set {t : Ty} {xs : List Value} {w : Value}
    (h : HV O P (.SetV t xs) w) : ∃ ys, w = .SetV t ys ∧ HL O P xs ys := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | set hl =>
    have := bisim_step hb
    cases w <;> simp [BStep, scalarV] at this
    obtain ⟨rfl, h3⟩ := this
    exact ⟨_, rfl, hl_bisim hl h3⟩

theorem hv_bag {t : Ty} {xs : List BagEntry} {w : Value}
    (h : HV O P (.BagV t xs) w) : ∃ ys, w = .BagV t ys ∧ HB O P xs ys := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | bag hl =>
    have := bisim_step hb
    cases w <;> simp [BStep, scalarV] at this
    obtain ⟨rfl, h3⟩ := this
    exact ⟨_, rfl, hb_bisim hl h3⟩

theorem hv_map {k t : Ty} {xs : List MapEntry} {d w : Value}
    (h : HV O P (.MapV k t xs d) w) : ∃ ys e, w = .MapV k t ys e ∧ HM O P xs ys ∧ HV O P d e := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | map hl hd =>
    have := bisim_step hb
    cases w <;> simp [BStep, scalarV] at this
    obtain ⟨rfl, rfl, h3, h4⟩ := this
    exact ⟨_, _, rfl, hm_bisim hl h3, hv_bisim hd h4⟩

theorem hv_prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} {w : Value}
    (h : HV O P (.PropV e (.Env tys vs)) w) : ∃ ws, w = .PropV e (.Env tys ws) ∧ HE O P vs ws := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | prop hl =>
    have := bisim_step hb
    cases w with
    | PropV e' env' =>
      cases env'
      simp only [BStep] at this
      obtain ⟨rfl, rfl, h3⟩ := this
      exact ⟨_, rfl, he_bisim hl h3⟩
    | _ => simp [BStep, scalarV] at this

/-- A value related to a closure is a closure, through one built alike. -/
theorem hv_clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding}
    {w : Value} (h : HV O P (.ClosureV ps b (.Env tys vs)) w) :
    ∃ ws, HE O P vs ws ∧ Bisim O P (.ClosureV ps b (.Env tys ws)) w ∧
      ∃ ps' b' env', w = .ClosureV ps' b' env' := by
  obtain ⟨hc, hb⟩ := h
  cases hc with
  | scalar h => simp [scalarV] at h
  | clo hl =>
    have := bisim_step hb
    cases w with
    | ClosureV ps' b' env' => exact ⟨_, hl, hb, _, _, _, rfl⟩
    | _ => simp [BStep, scalarV] at this

mutual
theorem hv_contains_function : ∀ (v : Value) {w : Value}, HV O P v w → contains_function w = contains_function v
  | .TupleV xs, _, h => by
    obtain ⟨ys, rfl, hl⟩ := hv_tuple h; simp only [contains_function]; exact hl_any_closure xs hl
  | .ADTV _ _ xs, _, h => by
    obtain ⟨ys, rfl, hl⟩ := hv_adt h; simp only [contains_function]; exact hl_any_closure xs hl
  | .ClosureV _ _ (.Env _ _), _, h => by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hv_clo h; simp [contains_function]
  | .SetV _ xs, _, h => by
    obtain ⟨_, rfl, hl⟩ := hv_set h; simp only [contains_function]; exact hl_any_closure xs hl
  | .BagV _ xs, _, h => by
    obtain ⟨_, rfl, hl⟩ := hv_bag h; simp only [contains_function]; exact hb_any_closure xs hl
  | .MapV _ _ xs d, _, h => by
    obtain ⟨_, _, rfl, hl, hd⟩ := hv_map h
    simp only [contains_function, hm_any_closure xs hl, hv_contains_function d hd]
  | .PropV _ (.Env _ _), _, h => by obtain ⟨_, rfl, _⟩ := hv_prop h; simp [contains_function]
  | .IntV _, _, h | .BoolV _, _, h | .UnitV, _, h | .CharV _, _, h | .RealV _ _, _, h
  | .StringV _, _, h | .BVV _ _ _, _, h | .FPV _ _ _, _, h | .RoundingModeV _, _, h
  | .GenericV _ _, _, h => by
    rcases hv_scalar_or h with rfl | ⟨h1, _⟩
    · rfl
    · simp [scalar] at h1

theorem hl_any_closure : ∀ (xs : List Value) {ys : List Value}, HL O P xs ys →
    any_contains_function ys = any_contains_function xs
  | [], _, .nil => rfl
  | x :: xs, _, .cons h t => by
    simp only [any_contains_function, hv_contains_function x h, hl_any_closure xs t]

theorem hb_any_closure : ∀ (xs : List BagEntry) {ys : List BagEntry}, HB O P xs ys →
    any_contains_function_bag ys = any_contains_function_bag xs
  | [], _, .nil => rfl
  | .BagEntry x _ :: xs, _, .cons h t => by
    simp only [any_contains_function_bag, hv_contains_function x h, hb_any_closure xs t]

theorem hm_any_closure : ∀ (xs : List MapEntry) {ys : List MapEntry}, HM O P xs ys →
    any_contains_function_map ys = any_contains_function_map xs
  | [], _, .nil => rfl
  | .MapEntry k v :: xs, _, .cons h hv t => by
    simp only [any_contains_function_map, hv_contains_function k h, hv_contains_function v hv, hm_any_closure xs t]
end

/-- The constructor of a value. -/
def vkind : Value → Nat
  | .IntV _ => 0 | .BoolV _ => 1 | .UnitV => 2 | .CharV _ => 3 | .RealV _ _ => 4
  | .StringV _ => 5 | .BVV _ _ _ => 6 | .FPV _ _ _ => 7 | .RoundingModeV _ => 8
  | .TupleV _ => 9 | .ClosureV _ _ _ => 10 | .SetV _ _ => 11 | .BagV _ _ => 12
  | .MapV _ _ _ _ => 13 | .ADTV _ _ _ => 14 | .PropV _ _ => 15 | .GenericV _ _ => 16

/-- Related values have the same constructor. -/
theorem hv_kind {v w : Value} (h : HV O P v w) : vkind w = vkind v := by
  cases v with
  | TupleV _ => obtain ⟨_, rfl, _⟩ := hv_tuple h; rfl
  | ADTV _ _ _ => obtain ⟨_, rfl, _⟩ := hv_adt h; rfl
  | SetV _ _ => obtain ⟨_, rfl, _⟩ := hv_set h; rfl
  | BagV _ _ => obtain ⟨_, rfl, _⟩ := hv_bag h; rfl
  | MapV _ _ _ _ => obtain ⟨_, _, rfl, _⟩ := hv_map h; rfl
  | PropV _ env => cases env; obtain ⟨_, rfl, _⟩ := hv_prop h; rfl
  | ClosureV _ _ env => cases env; obtain ⟨_, _, _, _, _, _, rfl⟩ := hv_clo h; rfl
  | _ => rcases hv_scalar_or h with rfl | ⟨h1, _⟩ <;> simp_all [scalar]

end Inox.Joined
