/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Accepts
import all Inox.Semantics

@[expose] public section

/-!
# The lowering is total on the well-formed propositions

`lower_accepts_prop` is `lower_accepts` (`Lowered/Accepts.lean`) of the propositions: the Booleans, and
what connectives and quantifiers over the types that Logos has make of them.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The types of variables, with those of the parameters `ps`. -/
def bindPs (Δ : Id → Option Ty) : List Param → Id → Option Ty
  | [] => Δ
  | .Param x T :: ps => bindTy (bindPs Δ ps) x T

/-- The kinds `ks` are those of the types of the parameters `ps`. -/
def ParamKinds (S : LSig) : List Param → List LK → Prop
  | [], [] => True
  | .Param _ T :: ps, k :: ks => S.kindAt T = some k ∧ ParamKinds S ps ks
  | _, _ => False

/-- The names `xs` aren't free in what the variables are lowered to. -/
def FreshIn (Γ : Id → Option (Expr × LK)) (xs : List Id) : Prop :=
  ∀ z a k, Γ z = some (a, k) → ∀ x ∈ xs, occurs_free x a = false

theorem ctxAt_foralls {S : LSig} {Δ : Id → Option Ty} {Γ : Id → Option (Expr × LK)} (hΓ : CtxAt S Δ Γ) :
    ∀ {ps : List Param} {xs : List Id} {ks : List LK}, xs.length = ps.length → xs.Nodup →
      FreshIn Γ xs → ParamKinds S ps ks →
      CtxAt S (bindPs Δ ps) (forallsCtx Γ (param_ids ps) xs ks) ∧
        ∀ x, x ∉ xs → FreshIn Γ [x] → FreshIn (forallsCtx Γ (param_ids ps) xs ks) [x]
  | [], [], [], _, _, _, _ => ⟨hΓ, fun _ _ h => h⟩
  | .Param x T :: ps, x' :: xs, k :: ks, hl, hn, hf, hk => by
    obtain ⟨hx', hn⟩ := List.nodup_cons.mp hn
    obtain ⟨ih, ihf⟩ := ctxAt_foralls hΓ (ps := ps) (xs := xs) (ks := ks) (by simpa using hl) hn
      (fun z a k h y hy => hf z a k h y (by simp [hy])) hk.2
    have hx := ihf x' hx' fun z a k h y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hf z a k h _ (by simp)
    refine ⟨fun z U hU => ?_, fun y hy hfy z a k0 hz w hw => ?_⟩
    · simp only [bindPs, bindTy] at hU
      simp only [param_ids, forallsCtx, forallCtx]
      split at hU
      · next hz => cases hU; exact ⟨(.Variable x', k), .Variable x', k, by simp [hz], bitsOf_kindAt hk.1, hk.1⟩
      · next hz =>
        obtain ⟨⟨a, ka⟩, a', k0, ha, hb, hk0⟩ := ih z U hU
        exact ⟨(a, ka), a', k0, by simp [hz, ha, hx z a ka ha x' (by simp)], hb, hk0⟩
    · simp only [List.mem_singleton] at hw; subst hw
      simp only [List.mem_cons, not_or] at hy
      simp only [param_ids, forallsCtx, forallCtx] at hz
      split at hz
      · cases hz; simpa [occurs_free] using hy.1
      · split at hz
        · next hz' => split at hz
                      · cases hz
                      · cases hz; exact ihf w hy.2 hfy z _ _ hz' w (by simp)
        · cases hz
  | [], _ :: _, _, hl, _, _, _ | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | [], [], _ :: _, _, _, _, hk | .Param _ _ :: _, _ :: _, [], _, _, _, hk => hk.elim

/-- The names of `Q` outside of `B` aren't free in what the variables are lowered to. -/
def FreshOut (Q : Id → Prop) (B : List Id) (Γ : Id → Option (Expr × LK)) : Prop :=
  ∀ z a k, Γ z = some (a, k) → ∀ x, Q x → x ∉ B → occurs_free x a = false

theorem freshOut_foralls {S : LSig} {Q : Id → Prop} {B : List Id} {Γ : Id → Option (Expr × LK)}
    {ps : List Param} {ks : List LK} {xs : List Id} (hl : xs.length = ps.length)
    (hk : ParamKinds S ps ks) {Δ : Id → Option Ty} (hΓ : CtxAt S Δ Γ)
    (hn : xs.Nodup) (hq : ∀ x ∈ xs, Q x ∧ x ∉ B) (hf : FreshOut Q B Γ) :
    CtxAt S (bindPs Δ ps) (forallsCtx Γ (param_ids ps) xs ks) ∧
      FreshOut Q (xs ++ B) (forallsCtx Γ (param_ids ps) xs ks) := by
  obtain ⟨h1, h2⟩ := ctxAt_foralls hΓ hl hn
    (fun z a k h x hx => hf z a k h x (hq x hx).1 (hq x hx).2) hk
  refine ⟨h1, fun z a k h x hx hxB => ?_⟩
  simp only [List.mem_append, not_or] at hxB
  exact h2 x hxB.1 (fun z a k h y hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact hf z a k h _ hx hxB.2) z a k h x (by simp)

/-- The expression `e` is a well-formed proposition, under quantifiers over the parameters `B`, where the
names of the parameters are of `Q`. -/
inductive WP (S : LSig) (lc : List Param → Expr → Option Id) (Q : Id → Prop) :
    (Id → Option Ty) → List Id → Expr → Prop
  | bool {Δ B e} (h : WT S lc Δ e .BooleanType) : WP S lc Q Δ B e
  /-- A quantifier over types that Logos has (`primKs`). -/
  | all {Δ B ps b ks gs} (gapL : S.loose = false)
      (gapTy : quantKs S ps (S.quantParams ps (param_ids ps)) = some (ks, gs))
      (sigK : ParamKinds S ps ks) (hr : param_ids (S.quantParams ps (param_ids ps)) = param_ids ps)
      (hn : (param_ids ps).Nodup) (hq : ∀ x ∈ param_ids ps, Q x ∧ x ∉ B)
      (hb : WP S lc Q (bindPs Δ ps) (param_ids ps ++ B) b) : WP S lc Q Δ B (.Forall ps b)
  | not {Δ B a} (ha : WP S lc Q Δ B a) : WP S lc Q Δ B (.PropNot a)
  | and {Δ B es} (h : ∀ e ∈ es, WP S lc Q Δ B e) : WP S lc Q Δ B (.PropAnd es)
  | or {Δ B es} (h : ∀ e ∈ es, WP S lc Q Δ B e) : WP S lc Q Δ B (.PropOr es)
  | implies {Δ B a b} (ha : WP S lc Q Δ B a) (hb : WP S lc Q Δ B b) : WP S lc Q Δ B (.PropImplies a b)
  | equals {Δ B a b} (ha : WP S lc Q Δ B a) (hb : WP S lc Q Δ B b) : WP S lc Q Δ B (.PropEquals a b)
  | ite {Δ B c a b} (hc : WP S lc Q Δ B c) (ha : WP S lc Q Δ B a) (hb : WP S lc Q Δ B b) :
      WP S lc Q Δ B (.PropIf c a b)

/-- `lower` gives `e` something at the kind of propositions. -/
def LwP (S : LSig) (lc : List Param → Expr → Option Id) (Q : Id → Prop) (Δ : Id → Option Ty) (B : List Id)
    (e : Expr) : Prop :=
  ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ n, N ≤ n → ∃ e', atK (lower S lc n Γ e) (propK e) = some e'

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {Q : Id → Prop} {Δ : Id → Option Ty} {B : List Id}

/-- What a step gives as any value is a proposition. -/
theorem LwP.step {e : Expr} (hp : Inox.FMono.propForm e = true) (N : Nat)
    (h : ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ m, N ≤ m → ∃ e',
      lowerStep S lc (lower S lc m) Γ e = some (e', .any)) : LwP S lc Q Δ B e :=
  ⟨N + 1, fun Γ hΓ hf n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨e', h⟩ := h Γ hΓ hf m (by omega)
    refine ⟨e', ?_⟩
    have : lower S lc (m + 1) Γ e = some (e', .any) := by
      exact lower_step (by rw [h]; exact out_self _ _ (by simp) (by simp))
    rw [this, propK, hp]; exact atK_self _ _⟩

theorem lowers_props {es : List Expr} (h : ∀ e ∈ es, LwP S lc Q Δ B e) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → FreshOut Q B Γ → ∀ m, N ≤ m → ∃ es', propAll (lower S lc m Γ) es = some es' := by
  induction es with
  | nil => exact ⟨0, fun _ _ _ _ _ => ⟨[], rfl⟩⟩
  | cons e es ih =>
    obtain ⟨N, hN⟩ := h e (by simp)
    obtain ⟨M, hM⟩ := ih fun e he => h e (by simp [he])
    refine ⟨N + M, fun Γ hΓ hf m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ hf m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ hf m (by omega)
    exact ⟨e' :: es', by simp [propAll, he, hes]⟩

theorem LwP.bin {o : Expr → Expr → Expr} {a b : Expr} (hp : Inox.FMono.propForm (o a b) = true)
    (ha : LwP S lc Q Δ B a) (hb : LwP S lc Q Δ B b)
    (h : ∀ m Γ, lowerStep S lc (lower S lc m) Γ (o a b) =
      bin2 (lower S lc m Γ a) (lower S lc m Γ b) (propK a) (propK b) o .any) : LwP S lc Q Δ B (o a b) := by
  obtain ⟨N, ha⟩ := ha
  obtain ⟨M, hb⟩ := hb
  refine .step hp (N + M) fun Γ hΓ hf m hm => ?_
  obtain ⟨a', ha⟩ := ha Γ hΓ hf m (by omega)
  obtain ⟨b', hb⟩ := hb Γ hΓ hf m (by omega)
  exact ⟨o a' b', by simp [h, bin2, ha, hb]⟩

end

/-- **The lowering accepts every well-formed proposition**, where the names of the parameters of its
quantifiers are new. -/
theorem lower_accepts_prop {S : LSig} {lc : List Param → Expr → Option Id} {Q : Id → Prop}
    {Δ : Id → Option Ty} {B : List Id} {e : Expr} (h : WP S lc Q Δ B e) : LwP S lc Q Δ B e := by
  induction h with
  | bool h =>
    obtain ⟨N, h⟩ := (lower_accepts (L := lower S lc) h _ rfl).1
    refine ⟨N, fun Γ hΓ _ n hn => ?_⟩
    obtain ⟨e', h⟩ := h Γ hΓ n hn
    refine ⟨e', ?_⟩
    rw [h]; unfold propK; split <;> simp [atK, Sub]
  | @all Δ B ps b ks gs hSL hks hK hr hn hq _ ih =>
    obtain ⟨N, h⟩ := ih
    refine .step rfl N fun Γ hΓ hf m hm => ?_
    obtain ⟨h1, h2⟩ := freshOut_foralls (by
      have : ∀ ps : List Param, (param_ids ps).length = ps.length := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih => cases p; simp [param_ids, ih]
      exact this ps) hK hΓ hn hq hf
    obtain ⟨b', h⟩ := h _ h1 h2 m hm
    exact ⟨.Forall (S.quantParams ps (param_ids ps)) (quantBody (Inox.FMono.propForm b)
      (guardsE (param_ids ps) gs) b'), by
      simp only [lowerStep, hSL, Bool.false_eq_true, ite_false, hks, hr, h, Option.map_some]⟩
  | not _ ih =>
    obtain ⟨N, h⟩ := ih
    refine .step rfl N fun Γ hΓ hf m hm => ?_
    obtain ⟨a', h⟩ := h Γ hΓ hf m hm
    exact ⟨.PropNot a', by simp [lowerStep, un1, h]⟩
  | and _ ih =>
    obtain ⟨N, h⟩ := lowers_props ih
    refine .step rfl N fun Γ hΓ hf m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ hf m hm
    exact ⟨.PropAnd es', by simp [lowerStep, h]⟩
  | or _ ih =>
    obtain ⟨N, h⟩ := lowers_props ih
    refine .step rfl N fun Γ hΓ hf m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ hf m hm
    exact ⟨.PropOr es', by simp [lowerStep, h]⟩
  | implies _ _ iha ihb => exact .bin rfl iha ihb fun _ _ => rfl
  | equals _ _ iha ihb => exact .bin rfl iha ihb fun _ _ => rfl
  | ite _ _ _ ihc iha ihb =>
    obtain ⟨N, hc⟩ := ihc
    obtain ⟨M, ha⟩ := iha
    obtain ⟨L, hb⟩ := ihb
    refine .step rfl (N + M + L) fun Γ hΓ hf m hm => ?_
    obtain ⟨c', hc⟩ := hc Γ hΓ hf m (by omega)
    obtain ⟨a', ha⟩ := ha Γ hΓ hf m (by omega)
    obtain ⟨b', hb⟩ := hb Γ hΓ hf m (by omega)
    exact ⟨.PropIf c' a' b', by simp [lowerStep, hc, ha, hb]⟩

end Inox.Lowered
