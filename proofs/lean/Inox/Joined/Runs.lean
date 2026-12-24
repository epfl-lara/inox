/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamHasType
public import Inox.Joined.ExtTy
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
# Classes with one oracle

The classes of values with the answers of one oracle (`SameO`), which needn't be sound: that its
evaluations are monotone and alike on equivalent values (`Runs`) is enough. Function values of one
class, applied to arguments of one class, have results of one class (`sameO_apply`), and a
predicate that type checks is true in all environments of one class or in none (`evals_cenv`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program} [ByResults]

/-- Values of one class at the type `T`, with the answers of the oracle `O` only. -/
abbrev SameO (O : Oracle) (P : Program) : Ty → Value → Value → Prop := SameW (· = O) P

theorem sameO_refl {T : Ty} {a : Value} (h : CVal O P T a) : SameO O P T a a :=
  .step (stepW_self (Ws := (· = O)) (O := O) rfl fun _ hW => hW ▸ h)

theorem sameO_self {T : Ty} {a b : Value} (h : SameO O P T a b) : CVal O P T a ∧ CVal O P T b :=
  ⟨(sameW_self h).1 O rfl, (sameW_self h).2 O rfl⟩

theorem sameO_tr {T : Ty} {a b : Value} (h : TR (· = O) P T a b) (h' : TR (· = O) P T b a) (ha : CVal O P T a)
    (hb : CVal O P T b) : SameO O P T a b :=
  .step ⟨fun _ hW => hW ▸ ha, fun _ hW => hW ▸ hb, .inl (.tr none leafOks_none h h')⟩

/-- Function values of one class, applied to arguments of one class position by position, have
results of one class. -/
theorem sameO_apply (hO : Runs O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SameO O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (SameO O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameO O P U a b :=
  sameW_apply (worlds_one hO) hf hx ha

/-! ## Environments of one class -/

/-- The environment binds the variables of `Γ` to values of type-checked closures of their types, the
same as themselves as functions where the classes go by results. -/
def EnvV (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (E : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → ∃ a, lookup_var E x = .Ok a ∧ CVal O P (erase T) a

theorem envV_nil (E : List Binding) : EnvV O P [] E := fun x T h => by simp [ibVarTy] at h

theorem envV_cons {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) (x : Id) {T : Ty}
    {a : Value} (ha : CVal O P (erase T) a) : EnvV O P ((x, T) :: Γ) (.Binding x a :: E) := by
  intro y U hy
  by_cases hxy : y = x
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hy
    subst hy
    exact ⟨a, by simp [lookup_var], ha⟩
  · have : ibVarTy Γ y = some U := by simpa [ibVarTy, hxy] using hy
    obtain ⟨b, hb, ht⟩ := h y U this
    exact ⟨b, by simpa [lookup_var, hxy] using hb, ht⟩

theorem EnvV.tenvq {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) {l : Leaf} [Syn l] :
    TEnvq (· = O) P l Γ E E :=
  ⟨fun _ _ _ _ ha => by simp [ha], fun x T a a' hx ha ha' => by
    obtain ⟨b, hb, ht⟩ := h x T hx
    cases ha.symm.trans hb; cases ha.symm.trans ha'
    exact tcv_tr ht.1, fun _ _ _ h => h⟩

theorem EnvV.val {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) :
    ∀ x T a, ibVarTy Γ x = some T → lookup_var E x = .Ok a → CVal O P (erase T) a :=
  fun x T a hx ha => by
    obtain ⟨b, hb, ht⟩ := h x T hx
    cases ha.symm.trans hb; exact ht

theorem EnvV.tcv {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) :
    ∀ x T a, ibVarTy Γ x = some T → lookup_var E x = .Ok a → TCV O P (erase T) a :=
  fun x T a hx ha => (h.val x T a hx ha).1

/-- The environments bind the variables of `Γ` to values that are the same as functions. -/
def PerEnv (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (E1 E2 : List Binding) : Prop :=
  ∀ x T a b, ibVarTy Γ x = some T → lookup_var E1 x = .Ok a → lookup_var E2 x = .Ok b →
    PerS O P (erase T) a b

theorem perEnv_self (on : ByResults.on) {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) :
    PerEnv O P Γ E E := fun x T a b hx ha hb => by
  cases ha.symm.trans hb; exact (h.val x T a hx ha).2 on

theorem perEnv_cons {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : PerEnv O P Γ E1 E2) (x : Id)
    {T : Ty} {a b : Value} (hab : PerS O P (erase T) a b) :
    PerEnv O P ((x, T) :: Γ) (.Binding x a :: E1) (.Binding x b :: E2) := by
  intro y U c d hy hc hd
  by_cases hxy : y = x
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hy
    subst hy
    simp only [lookup_var, dite_true, Result.Ok.injEq] at hc hd
    subst hc hd; exact hab
  · simp only [ibVarTy, hxy, ite_false, lookup_var, dite_false] at hy hc hd
    exact h y U c d hy hc hd

/-- Environments for the variables of `Γ` related both ways, with a leaf relation that applications
keep or none, or by results where the classes go by them. -/
inductive EBoth (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (E1 E2 : List Binding) : Prop where
  | tr (l : Leaf) (hl : LeafOk (· = O) P l) (h : TEnvq (· = O) P l Γ E1 E2)
      (h' : TEnvq (· = O) P l Γ E2 E1)
  | per (on : ByResults.on) (h : PerEnv O P Γ E1 E2)

/-- One step of a class of environments for the variables of `Γ`: both of values of type-checked
closures, and related both ways, or with equivalent values. -/
def EStep (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (E1 E2 : List Binding) : Prop :=
  EnvV O P Γ E1 ∧ EnvV O P Γ E2 ∧
    (EBoth O P Γ E1 E2 ∨ LookEV E1 E2)

/-- Environments of one class: a chain of steps. -/
abbrev CEnv (O : Oracle) (P : Program) (Γ : List (Id × Ty)) : List Binding → List Binding → Prop :=
  Inox.Classes.Gen (EStep O P Γ)

theorem cenv_self {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) :
    EnvV O P Γ E1 ∧ EnvV O P Γ E2 := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

theorem cenv_refl {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) :
    CEnv O P Γ E E := .step ⟨h, h, .inr (lookEV_refl _)⟩

theorem cenv_nil (E1 E2 : List Binding) : CEnv O P [] E1 E2 :=
  .step ⟨envV_nil _, envV_nil _, .inl (.tr none leafOk_none (tenv_nil _ _) (tenv_nil _ _))⟩

/-- Values of one class bound to one variable keep the class of environments. -/
theorem cenv_cons {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) (x : Id)
    {T : Ty} {a b : Value} (hab : SameO O P (erase T) a b) :
    CEnv O P ((x, T) :: Γ) (.Binding x a :: E1) (.Binding x b :: E2) := by
  have h1 := (cenv_self h).1
  have hb := (sameO_self hab).2
  refine .trans (b := .Binding x b :: E1) ?_ ?_
  · induction hab with
    | step h => exact .step ⟨envV_cons h1 x (h.1 O rfl), envV_cons h1 x (h.2.1 O rfl), h.2.2.imp
        (fun h => match h with
          | .tr l hl h h' =>
            have := hl.syn (O := O) (Ws := (· = O)) rfl
            .tr l (hl.ok (Ws := (· = O)) (O := O) rfl) (tenv_cons h1.tenvq x h) (tenv_cons h1.tenvq x h')
          | .per on h => .per on (perEnv_cons (perEnv_self on h1) x (h O rfl)))
        fun h => lookEV_cons (lookEV_refl _) x h⟩
    | symm h ih => exact .symm (ih (sameO_self h).2)
    | trans _ h ih1 ih2 => exact .trans (ih1 (sameO_self h).1) (ih2 hb)
  · induction h with
    | step h => exact .step ⟨envV_cons h.1 x hb, envV_cons h.2.1 x hb, h.2.2.imp
        (fun
          | .tr l hl h h' =>
            have := hl.syn; .tr l hl (tenv_cons h x (tcv_tr hb.1)) (tenv_cons h' x (tcv_tr hb.1))
          | .per on h => .per on (perEnv_cons h x (hb.2 on)))
        fun h => lookEV_cons h x (Inox.Equivalent.eqv_refl b)⟩
    | symm h ih => exact .symm (ih (cenv_self h).1)
    | trans _ h ih1 ih2 => exact .trans (ih1 h1) (ih2 (cenv_self h).1)

/-- The bindings of the variables of `Γ`. -/
def envOf (Γ : List (Id × Ty)) (E : List Binding) : List Binding :=
  E.filter fun | .Binding x _ => (ibVarTy Γ x).isSome

theorem lookup_envOf (Γ : List (Id × Ty)) (E : List Binding) (x : Id) :
    lookup_var (envOf Γ E) x = if (ibVarTy Γ x).isSome then lookup_var E x else .Stuck := by
  induction E with
  | nil => simp [envOf, lookup_var]
  | cons b E ih =>
    obtain ⟨y, v⟩ := b
    simp only [envOf, List.filter_cons] at ih ⊢
    by_cases hy : (ibVarTy Γ y).isSome = true
    · by_cases hxy : x = y
      · subst hxy; simp [hy, lookup_var]
      · simp only [hy, ite_true, lookup_var, hxy, dite_false]; exact ih
    · by_cases hxy : x = y
      · subst hxy; simp only [hy] at ih ⊢; simpa using ih
      · simp only [hy, lookup_var, hxy, dite_false]; exact ih

theorem tenvq_envOf {l : Leaf} {Γ : List (Id × Ty)} {E1 E2 : List Binding} (h : TEnvq (· = O) P l Γ E1 E2) :
    TEnvq (· = O) P l Γ (envOf Γ E1) (envOf Γ E2) := by
  have e : ∀ {E : List Binding} {x : Id} {T : Ty}, ibVarTy Γ x = some T →
      lookup_var (envOf Γ E) x = lookup_var E x := fun hx => by simp [lookup_envOf, hx]
  exact ⟨fun x T a hx h1 => by rw [e hx] at h1 ⊢; exact h.1 x T a hx h1,
    fun x T a a' hx h1 h2 => by rw [e hx] at h1 h2; exact h.2.1 x T a a' hx h1 h2,
    fun x T hx h1 => by rw [e hx] at h1 ⊢; exact h.2.2 x T hx h1⟩

theorem EnvV.ctxBound {Γ : List (Id × Ty)} {E : List Binding} (h : EnvV O P Γ E) (p : Expr) :
    CtxBound Γ (envOf Γ E) p := fun x _ => by
  rw [lookup_envOf]
  cases hx : ibVarTy Γ x with
  | none => simp
  | some T => obtain ⟨a, ha, -⟩ := h x T hx; simp [ha]

/-- The predicate `p` evaluates to `true` in the bindings `E`. -/
def Evals (O : Oracle) (P : Program) (E : List Binding) (p : Expr) : Prop :=
  ∃ n, eval O P true n (.Env [] E) p = .Ok (.BoolV true)

/-- A predicate that type checks evaluates to `true` in all environments of a class or in none, where
the classes don't go by results. -/
theorem evals_cenv (off : ¬ByResults.on) (hO : Runs O P) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {p : Expr} (hp : tcE (pCs P) (pSs P) GT [] Γ p = some .BooleanType)
    {E1 E2 : List Binding} (h : CEnv O P Γ E1 E2) : Evals O P E1 p ↔ Evals O P E2 p := by
  have tr : ∀ {l : Leaf}, LeafOk (· = O) P l → ∀ {E1 E2 : List Binding}, TEnvq (· = O) P l Γ E1 E2 →
      CtxBound Γ E1 p → CtxBound Γ E2 p → Evals O P E1 p → Evals O P E2 p := by
    rintro l hl E1 E2 h b1 b2 ⟨n, hn⟩
    obtain ⟨N, w, hw, hN⟩ := tr_congr_leaf (Ws := (· = O)) rfl hO.rest hO.mono hl n GT hGT [] _ p _ [] _ _ hp h
      tyAgree_nil ⟨fun _ _ => ⟨b1, b2⟩⟩ _ hn
    obtain ⟨rfl, -⟩ := tr_scalar hw (.inr (.inl rfl))
    exact ⟨N, hN N (Int.le_refl _)⟩
  have trN : ∀ {E1 E2 : List Binding}, TEnv (· = O) P Γ E1 E2 → Evals O P E1 p → Evals O P E2 p := by
    rintro E1 E2 h ⟨n, hn⟩
    obtain ⟨N, w, hw, hN⟩ := tr_congr (Ws := (· = O)) rfl hO.rest hO.mono n GT hGT [] _ p _ [] _ _ hp h tyAgree_nil _ hn
    obtain ⟨rfl, -⟩ := tr_scalar hw (.inr (.inl rfl))
    exact ⟨N, hN N (Int.le_refl _)⟩
  have ev : ∀ {E1 E2 : List Binding}, LookEV E1 E2 → Evals O P E1 p → Evals O P E2 p := by
    rintro E1 E2 h ⟨n, hn⟩
    obtain ⟨w, hw, he⟩ := (hO.eval_ev (n := n) (e := p) h).ok hn
    refine ⟨n, hw.trans ?_⟩
    cases w <;> simp_all [Inox.Equivalent.EV, equiv_value]
  induction h with
  | step h =>
    rcases h.2.2 with (⟨l, hl, h1, h2⟩ | ⟨on, -⟩) | h
    · have cut : ∀ {E : List Binding}, EnvV O P Γ E → (Evals O P E p ↔ Evals O P (envOf Γ E) p) :=
        fun {E} hE => by
          have hs : ∀ x, (ibVarTy Γ x).isSome = true →
              lookup_var (envOf Γ E) x = lookup_var E x := fun x hx => by
            rw [lookup_envOf, ite_eq_left hx]
          have hv := hE.tenvq (l := none)
          exact ⟨trN ⟨fun x T a hx => by rw [hs x (by simp [hx])]; exact hv.1 x T a hx,
              fun x T a a' hx => by rw [hs x (by simp [hx])]; exact hv.2.1 x T a a' hx,
              fun x T hx => by rw [hs x (by simp [hx])]; exact hv.2.2 x T hx⟩,
            trN ⟨fun x T a hx => by rw [hs x (by simp [hx])]; exact hv.1 x T a hx,
              fun x T a a' hx => by rw [hs x (by simp [hx])]; exact hv.2.1 x T a a' hx,
              fun x T hx => by rw [hs x (by simp [hx])]; exact hv.2.2 x T hx⟩⟩
      rw [cut h.1, cut h.2.1]
      exact ⟨tr hl (tenvq_envOf h1) (h.1.ctxBound p) (h.2.1.ctxBound p),
        tr hl (tenvq_envOf h2) (h.2.1.ctxBound p) (h.1.ctxBound p)⟩
    · exact (off on).elim
    · refine ⟨ev h, ev fun x => ?_⟩
      have := h x
      rw [Inox.Equivalent.lookup_eq] at this ⊢
      revert this
      cases lookup_var _ x <;> cases lookup_var _ x
      all_goals simp only [Inox.Equivalent.lk, imp_self, Bool.false_eq_true]
      exact Inox.Equivalent.eqv_symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Inox.Joined
