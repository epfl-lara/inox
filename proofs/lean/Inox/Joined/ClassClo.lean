/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassLower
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
# Closures of one lambda with captured values of one class

The closures of a lambda whose body type checks (`tcE`) are related at their type (`TR.clo`)
where their environments are related at the types of the variables (`TEnv`). Where the captured
values are only of one class (`CSame`) variable by variable, the closures are of one class at
their type: the environment of the first is changed into that of the second one variable at a
time, along the steps of the class of the value of that variable.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {br : ByResults}

/-- Each variable of `Γ` has values in both environments, related by `R` at its type without
refinements, or a value in neither, as the variables that a lambda doesn't read in the
environments that it captures. -/
def EnvRel (R : Ty → Value → Value → Prop) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T →
    (∃ a a', lookup_var vs1 x = .Ok a ∧ lookup_var vs2 x = .Ok a' ∧ R (erase T) a a') ∨
    lookup_var vs1 x = .Stuck ∧ lookup_var vs2 x = .Stuck

/-- Environments whose variables of `Γ` have values of one class at their types. -/
abbrev EnvSame [ByResults] (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  EnvRel (CSame O P) Γ vs1 vs2

/-- The closures of a lambda in environments of one class, which bind the types alike, are of one
class at their type. Where the classes don't go by results, this holds for every lambda whose body
type checks (`clo_csame`). -/
def LamSame [ByResults] (O : Oracle) (P : Program) (σ Γ : List (Id × Ty)) (tys : List TypeBinding)
    (ps : List Param) (b : Expr) (U : Ty) : Prop :=
  ∀ vs1 vs2, CtxBound Γ vs1 (.Lambda ps b) → CtxBound Γ vs2 (.Lambda ps b) → EnvSame O P Γ vs1 vs2 →
    CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2))

theorem EnvRel.mono {R S : Ty → Value → Value → Prop} (hRS : ∀ T a b, R T a b → S T a b)
    {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : EnvRel R Γ vs1 vs2) : EnvRel S Γ vs1 vs2 :=
  fun x T hx => (h x T hx).imp_left fun ⟨a, a', h1, h2, h3⟩ => ⟨a, a', h1, h2, hRS _ _ _ h3⟩

/-- The environments that a term captures keep `EnvRel`. -/
theorem EnvRel.trim {R : Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvRel R Γ vs1 vs2) (e : Expr) :
    EnvRel R Γ (sort_bindings (trim_vars e [] vs1)) (sort_bindings (trim_vars e [] vs2)) := by
  intro x T hx
  by_cases hfr : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hfr, Inox.Canon.lookup_sort_trim hfr]
    exact h x T hx
  · have hn : ∀ l, lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck := fun l =>
      Inox.Canon.lookup_not_mem fun v hm =>
        hfr ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    exact .inr ⟨hn _, hn _⟩

/-- Environments whose variables of `Γ` have related values are of `TEnvq`. -/
theorem tenv_of_vals {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    {l : Leaf} (h : EnvRel (TRq Ws P l) Γ vs1 vs2) : TEnvq Ws P l Γ vs1 vs2 := by
  refine ⟨fun x T a hx ha => ?_, fun x T a a' hx ha ha' => ?_, fun x T hx hs => ?_⟩
  · rcases h x T hx with ⟨_, _, -, h2, -⟩ | ⟨h1, -⟩
    · rw [h2]; exact fun h => by cases h
    · rw [h1] at ha; cases ha
  · rcases h x T hx with ⟨b, b', h1, h2, h3⟩ | ⟨h1, -⟩
    · rw [h1] at ha; rw [h2] at ha'
      cases ha; cases ha'; exact h3
    · rw [h1] at ha; cases ha
  · rcases h x T hx with ⟨_, _, h1, -, -⟩ | ⟨-, h2⟩
    · rw [h1] at hs; cases hs
    · exact h2

/-- Closures of one lambda in environments that bind the types alike and whose values of its free
variables are equivalent, or both missing, are equivalent. -/
theorem clo_ev {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (h : ∀ z, occurs_free z (.Lambda ps b) = true →
      Inox.Equivalent.RR Inox.Equivalent.EV (lookup_var vs1 z) (lookup_var vs2 z)) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  obtain ⟨xs, hx, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil (Expr.Lambda ps b)
  refine Inox.Equivalent.ev_closure (pairs := xs) (by have h := hx; unfold pair_expr at h; exact h) ?_
  rw [Inox.Equivalent.captures_iff]
  intro x y hm
  obtain rfl := hd x y hm
  obtain ⟨h1, -⟩ := Inox.Equivalent.fr_expr hx hm
  rw [Inox.Equivalent.lookup_eq]
  have := h x h1
  cases h1 : lookup_var vs1 x <;> cases h2 : lookup_var vs2 x <;> rw [h1, h2] at this
  case Ok.Ok => simpa [Inox.Equivalent.lk, Inox.Equivalent.RR] using this
  case Stuck.Stuck => simp [Inox.Equivalent.lk]
  case OutOfFuel.OutOfFuel => exact absurd h1 (Inox.Equivalent.lookup_not_oof _ _)
  all_goals exact this.elim

section
variable (GT : List (Callee × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
  (Γ : List (Id × Ty)) {U : Ty} {ps : List Param} {b : Expr} (tys : List TypeBinding)
  (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
    (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U) (htag : TyAgree σ tys)
  (hTys : TysOk P σ tys) (hL : LamsOk (.admitted O P) P GT σ Γ (.Lambda ps b))

include hGT hb htag hTys hL

omit hGT hb htag hTys hL in
/-- An environment that binds the free variables of the context binds them with another value of one
of them. -/
theorem CtxBound.rebind {l : List Binding} {e : Expr} (h : CtxBound Γ l e) {z : Id} {T : Ty}
    (hz : ibVarTy Γ z = some T) (c : Value) : CtxBound Γ (.Binding z c :: l) e := fun x hx => by
  by_cases hxz : x = z
  · subst hxz; simp [hz, lookup_var]
  · simpa [lookup_var, hxz] using h x hx

/-- The closure of an environment whose variables of `Γ` have values of type-checked closures is one
at its type. -/
theorem clo_self [EvalAdmits (.admitted O P) P] (hl : ByResults.on → LamSame O P σ Γ tys ps b U) {vs : List Binding} (hbd : CtxBound Γ vs (.Lambda ps b))
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → SelfT O P (erase T) a) :
    SelfT O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs)) :=
  have hv : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a :=
    fun x T a hx ha => (h x T a hx ha).1
  have h0 := hL.lams _ _ _ .lam _ hb _ _ htag hTys hbd hv
  have : Asked _ := ⟨h0⟩
  ⟨.clo GT hGT σ Γ hb hbd hv htag, fun on =>
    (csame_self (hl on vs vs hbd hbd fun x T hx => by
      rcases Inox.Canon.lookup_cases vs x with ⟨a, ha⟩ | ha
      · exact .inl ⟨a, a, ha, ha, .step (cstep_self (h x T a hx ha))⟩
      · exact .inr ⟨ha, ha⟩)).1.2 on⟩

/-- Closures of environments whose variables of `Γ` have values of type-checked closures, related
both ways with one leaf relation, are of one step of a class at their type, where the classes don't go
by results. -/
theorem clo_cstep [EvalAdmits (.admitted O P) P] (off : ¬ByResults.on) {vs1 vs2 : List Binding} (hbd1 : CtxBound Γ vs1 (.Lambda ps b))
    (hbd2 : CtxBound Γ vs2 (.Lambda ps b))
    (hs : EnvRel (fun T a b => SelfT O P T a ∧ SelfT O P T b) Γ vs1 vs2)
    (h : ∃ l, LeafOks (World O P) (.admitted O P) P l ∧
      EnvRel (fun T a b => TRq (World O P) P l T a b ∧ TRq (World O P) P l T b a) Γ vs1 vs2) :
    CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  have h1 : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → SelfT O P (erase T) a :=
    fun x T a hx ha => by
      rcases hs x T hx with ⟨_, _, h1, -, h2⟩ | ⟨h1, -⟩ <;> rw [h1] at ha <;> cases ha
      exact h2.1
  have h2 : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs2 x = .Ok a → SelfT O P (erase T) a :=
    fun x T a hx ha => by
      rcases hs x T hx with ⟨_, _, -, h1, h2⟩ | ⟨-, h1⟩ <;> rw [h1] at ha <;> cases ha
      exact h2.2
  have tr : ∀ {l : Leaf} {l1 l2 : List Binding}, LeafOks (World O P) (.admitted O P) P l →
      (∀ x T a, ibVarTy Γ x = some T → lookup_var l1 x = .Ok a → SelfT O P (erase T) a) →
      (∀ x T a, ibVarTy Γ x = some T → lookup_var l2 x = .Ok a → SelfT O P (erase T) a) →
      CtxBound Γ l1 (.Lambda ps b) →
      CtxBound Γ l2 (.Lambda ps b) → EnvRel (TRq (World O P) P l) Γ l1 l2 →
      TRq (World O P) P l (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) :=
    fun hl s1 s2 b1 b2 h => have h := tenv_of_vals h
      have t1 := fun x T a hx ha => (s1 x T a hx ha).1
      have t2 := fun x T a hx ha => (s2 x T a hx ha).1
      have c1 := (clo_self GT hGT σ Γ tys hb htag hTys hL (fun on => (off on).elim) b1 s1).1
      have c2 := (clo_self GT hGT σ Γ tys hb htag hTys hL (fun on => (off on).elim) b2 s2).1
      .clo (hsd := ⟨fun L h => ⟨hl.takes.syn L h, ⟨b1, b2⟩,
        ⟨fun x T a hx ha => hl.takes.asks (t1 x T a hx ha), fun x T a hx ha => hl.takes.asks (t2 x T a hx ha)⟩,
        ⟨hl.takes.asks c1, hl.takes.asks c2⟩,
        hl.takes.body hGT hb b1 b2 t1 t2 htag (hL.lams _ _ _ .lam _ hb _ _ htag hTys b1 t1)
          (hL.lams _ _ _ .lam _ hb _ _ htag hTys b2 t2),
        hl.takes.tysOk hTys⟩⟩) GT hGT σ Γ hb h.1 h.2.1 h.2.2 htag
  refine ⟨clo_self GT hGT σ Γ tys hb htag hTys hL (fun on => (off on).elim) hbd1 h1,
    clo_self GT hGT σ Γ tys hb htag hTys hL (fun on => (off on).elim) hbd2 h2, .inl ?_⟩
  · obtain ⟨l, hl, h⟩ := h
    exact .tr l hl (tr hl h1 h2 hbd1 hbd2 (h.mono fun _ _ _ h => h.1))
      (tr hl h2 h1 hbd2 hbd1 fun x T hx =>
        (h x T hx).imp (fun ⟨a, a', h1, h2, h3⟩ => ⟨a', a, h2, h1, h3.2⟩) And.symm)

/-- Closures of one lambda whose variables of `Γ` have values of one class in their
environments, variable by variable, are of one class at their type, where the classes don't go by
results. -/
theorem clo_csame [EvalAdmits (.admitted O P) P] (off : ¬ByResults.on) : LamSame O P σ Γ tys ps b U := by
  intro vs1 vs2 hbd1 hbd2 h
  -- values of one environment, both of them the same
  have self : ∀ {l1 l2 : List Binding}, CtxBound Γ l1 (.Lambda ps b) → CtxBound Γ l2 (.Lambda ps b) →
      EnvRel (fun T a b => a = b ∧ SelfT O P T a) Γ l1 l2 →
      CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) :=
    fun b1 b2 h => clo_cstep GT hGT σ Γ tys hb htag hTys hL off b1 b2
      (h.mono fun _ _ _ h => ⟨h.2, h.1 ▸ h.2⟩) ⟨_, leafOks_self,
        h.mono fun _ _ _ h => h.1 ▸ ⟨tcv_tr h.2.1, tcv_tr h.2.1⟩⟩
  -- the environment changed at the variables of `zs`
  suffices key : ∀ (zs : List Id) (l : List Binding), CtxBound Γ l (.Lambda ps b) →
      EnvSame O P Γ l vs2 →
      (∀ x T, ibVarTy Γ x = some T → x ∉ zs → lookup_var l x = lookup_var vs2 x) →
      CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l)) (.ClosureV ps b (.Env tys vs2)) from
    key (Γ.map Prod.fst) vs1 hbd1 h fun x T hx hn => absurd (List.mem_map.mpr (ibVarTy_mem hx)) hn
  intro zs
  induction zs with
  | nil =>
    intro l hbl hl hag
    refine .step (self hbl hbd2 fun x T hx => ?_)
    rcases h x T hx with ⟨_, a', -, h2, h3⟩ | ⟨-, h2⟩
    · exact .inl ⟨a', a', (hag x T hx (by simp)).trans h2, h2, rfl, (csame_self h3).2⟩
    · exact .inr ⟨(hag x T hx (by simp)).trans h2, h2⟩
  | cons z zs ih =>
    intro l hbl hl hag
    -- a variable that `Γ` doesn't have, or without values, needs no step
    have skip : (∀ T, ibVarTy Γ z = some T → lookup_var l z = lookup_var vs2 z) →
        CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
          (erase U)) (.ClosureV ps b (.Env tys l)) (.ClosureV ps b (.Env tys vs2)) := fun hz =>
      ih l hbl hl fun x T hx hn => by
        by_cases hxz : x = z
        · subst hxz; exact hz T hx
        · exact hag x T hx (by simp [hxz, hn])
    cases hz : ibVarTy Γ z with
    | none => exact skip fun T h => by rw [hz] at h; cases h
    | some Tz =>
      rcases hl z Tz hz with ⟨a, a', ha, ha', haa⟩ | ⟨h1, h2⟩
      rotate_left
      · exact skip fun _ _ => h1.trans h2.symm
      -- `l` with a value of `z`, against `l` with another
      have bind : ∀ {c c' : Value} {l1 l2 : List Binding}, CStep O P (erase Tz) c c' →
          CtxBound Γ l1 (.Lambda ps b) → CtxBound Γ l2 (.Lambda ps b) →
          lookup_var l1 z = .Ok c → lookup_var l2 z = .Ok c' →
          (∀ x, x ≠ z → lookup_var l1 x = lookup_var l x) →
          (∀ x, x ≠ z → lookup_var l2 x = lookup_var l x) →
          CSame O P (.FunctionType (erase_all ((param_types ps).map
            (esubst fun x => σ.lookup x))) (erase U))
            (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) := by
        intro c c' l1 l2 hc b1 b2 h1 h2 e1 e2
        have env : ∀ {S : Ty → Value → Value → Prop}, S (erase Tz) c c' →
            (∀ T a, SelfT O P T a → S T a a) → EnvRel S Γ l1 l2 := fun hs hd x T hx => by
          by_cases hxz : x = z
          · subst hxz
            rw [hz] at hx; cases hx
            exact .inl ⟨c, c', h1, h2, hs⟩
          · rw [e1 x hxz, e2 x hxz]
            exact (hl x T hx).imp (fun ⟨e, _, he, _, h3⟩ => ⟨e, e, he, he, hd _ _ (csame_self h3).1⟩)
              fun h => ⟨h.1, h.1⟩
        have hs := env (S := fun T a b => SelfT O P T a ∧ SelfT O P T b) ⟨hc.1, hc.2.1⟩
          fun _ _ h => ⟨h, h⟩
        obtain ⟨h11, h22, h12 | hev⟩ := hc
        · exact .step (clo_cstep GT hGT σ Γ tys hb htag hTys hL off b1 b2 hs (
            match h12 with
            | .tr l hl h h' =>
              have := hl.takes
              ⟨l, hl, env (S := fun T a b => TRq (World O P) P l T a b ∧ TRq (World O P) P l T b a) ⟨h, h'⟩
                fun _ _ h => ⟨tcv_tr h.1, tcv_tr h.1⟩⟩
            | .per on _ => (off on).elim))
        · refine .step ⟨clo_self GT hGT σ Γ tys hb htag hTys hL (fun on => (off on).elim) b1 fun x T a hx ha => ?_,
            clo_self GT hGT σ Γ tys hb htag hTys hL (fun on => (off on).elim) b2 fun x T a hx ha => ?_, .inr (clo_ev fun x _ => ?_)⟩
          · rcases hs x T hx with ⟨_, _, h1, -, h2⟩ | ⟨h1, -⟩ <;> rw [h1] at ha <;> cases ha
            exact h2.1
          · rcases hs x T hx with ⟨_, _, -, h1, h2⟩ | ⟨-, h1⟩ <;> rw [h1] at ha <;> cases ha
            exact h2.2
          by_cases hxz : x = z
          · subst hxz; rw [h1, h2]; exact hev
          · rw [e1 x hxz, e2 x hxz]; exact Inox.Equivalent.RR.refl_ev _
      have hb1 : ∀ c, lookup_var (.Binding z c :: l) z = .Ok c := fun c => by simp [lookup_var]
      have hb2 : ∀ c x, x ≠ z → lookup_var (.Binding z c :: l) x = lookup_var l x := fun c x hx => by
        simp [lookup_var, hx]
      -- `z` bound to the values of the class of its value, one step at a time
      have h1 : ∀ c c', CSame O P (erase Tz) c c' →
          CSame O P (.FunctionType (erase_all ((param_types ps).map
            (esubst fun x => σ.lookup x))) (erase U))
            (.ClosureV ps b (.Env tys (.Binding z c :: l)))
            (.ClosureV ps b (.Env tys (.Binding z c' :: l))) := by
        intro c c' hc
        induction hc with
        | step hs => exact bind hs (hbl.rebind Γ hz _) (hbl.rebind Γ hz _) (hb1 _) (hb1 _) (hb2 _) (hb2 _)
        | symm _ ih => exact .symm ih
        | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      refine .trans (bind (cstep_self (csame_self haa).1) hbl (hbl.rebind Γ hz _) ha (hb1 a) (fun _ _ => rfl) (hb2 a))
        (.trans (h1 _ _ haa) (ih _ (hbl.rebind Γ hz _) (fun x T hx => ?_) fun x T hx hn => ?_))
      · by_cases hxz : x = z
        · subst hxz
          rw [hz] at hx; cases hx
          exact .inl ⟨a', a', hb1 a', ha', .step (cstep_self (csame_self haa).2)⟩
        · rw [hb2 a' x hxz]; exact hl x T hx
      · by_cases hxz : x = z
        · subst hxz; rw [hb1, ha']
        · rw [hb2 a' x hxz]; exact hag x T hx (by simp [hxz, hn])

end

/-- The closures of a lambda have one code (`chainCodeT`) whatever the values of one class that it
captures. -/
theorem LamSame.code {σ Γ : List (Id × Ty)} {tys : List TypeBinding} {ps : List Param} {b : Expr}
    {U : Ty} (hl : LamSame O P σ Γ tys ps b U) {vs1 vs2 : List Binding}
    (hbd1 : CtxBound Γ vs1 (.Lambda ps b)) (hbd2 : CtxBound Γ vs2 (.Lambda ps b))
    (h : EnvSame O P Γ vs1 vs2) {T : Ty}
    (hT : T = .FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) :
    chainCodeT O P T (.ClosureV ps b (.Env tys vs1)) =
      chainCodeT O P T (.ClosureV ps b (.Env tys vs2)) :=
  hT ▸ chainCodeT_eq (hl vs1 vs2 hbd1 hbd2 h)

section

/-! ## Captured values and their codes -/

/-- The closures of a lambda, capturing values of the same classes from two environments, have one code:
the query passes a function that it lifts the lambda to the codes of the captured values only. -/
theorem LamSame.capture_code {σ Γ : List (Id × Ty)} {tys : List TypeBinding} {ps : List Param}
    {b : Expr} {U T : Ty} (hl : LamSame O P σ Γ tys ps b U) {vs1 vs2 : List Binding}
    (hbd1 : CtxBound Γ vs1 (.Lambda ps b)) (hbd2 : CtxBound Γ vs2 (.Lambda ps b))
    (h : EnvSame O P Γ vs1 vs2)
    (hT : T = .FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) :
    chainCodeT O P T (.ClosureV ps b (capture (.Env tys vs1) (.Lambda ps b))) =
      chainCodeT O P T (.ClosureV ps b (capture (.Env tys vs2) (.Lambda ps b))) :=
  hl.code hbd1.trim hbd2.trim (h.trim _) hT

/-- The closure of a lambda in an environment that binds types, equivalent to that in the same
environment without types, is of the class of the closure over values of the classes of its captured
values: the lambda reads its types only through its instance (`EV`), whose body type checks. -/
theorem lam_csame [EvalAdmits (.admitted O P) P] {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {U T : Ty} {ps : List Param} {b : Expr}
    (hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) ++ Γ) b = some U)
    (hL : LamsOk (.admitted O P) P GT [] Γ (.Lambda ps b))
    (hl : LamSame O P [] Γ [] ps b U) {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (hbd1 : CtxBound Γ vs1 (.Lambda ps b)) (hbd2 : CtxBound Γ vs2 (.Lambda ps b))
    (h : EnvSame O P Γ vs1 vs2)
    (hT : T = .FunctionType (erase_all ((param_types ps).map (esubst fun x => List.lookup x [])))
      (erase U)) {ps0 : List Param} {b0 : Expr}
    (hs : SelfT O P T (.ClosureV ps0 b0 (.Env tys vs1)))
    (he : Inox.Equivalent.EV (.ClosureV ps0 b0 (.Env tys vs1)) (.ClosureV ps b (.Env [] vs1))) :
    CSame O P T (.ClosureV ps0 b0 (.Env tys vs1)) (.ClosureV ps b (.Env [] vs2)) := by
  have h1 : SelfT O P T (.ClosureV ps b (.Env [] vs1)) := by
    subst hT
    refine clo_self GT hGT [] Γ [] hb tyAgree_nil tysOk_nil hL (fun _ => hl) hbd1 fun x T a hx ha => ?_
    rcases h x T hx with ⟨_, _, h1, _, h2⟩ | ⟨h1, _⟩ <;> rw [h1] at ha <;> cases ha
    exact (csame_self h2).1
  exact .trans (.step ⟨hs, h1, .inr he⟩) (hT ▸ hl vs1 vs2 hbd1 hbd2 h)

end
end Inox.Joined
