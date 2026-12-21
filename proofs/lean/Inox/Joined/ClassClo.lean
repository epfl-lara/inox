/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassLower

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

variable {O : Oracle} {P : Program}

/-- Environments whose variables of `Γ` have values in both, of one class at their types. -/
def EnvSame (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → ∃ a a', lookup_var vs1 x = .Ok a ∧ lookup_var vs2 x = .Ok a' ∧
    CSame O P (erase T) a a'

/-- Environments whose variables of `Γ` have related values in both are of `TEnv`. -/
theorem tenv_of_vals {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : ∀ x T, ibVarTy Γ x = some T → ∃ a a', lookup_var vs1 x = .Ok a ∧
      lookup_var vs2 x = .Ok a' ∧ TR O P (erase T) a a') : TEnv O P Γ vs1 vs2 := by
  refine ⟨fun x T a hx _ => ?_, fun x T a a' hx ha ha' => ?_, fun x T hx hs => ?_⟩
  · obtain ⟨_, _, -, h2, -⟩ := h x T hx
    rw [h2]; exact fun h => by cases h
  · obtain ⟨b, b', h1, h2, h3⟩ := h x T hx
    rw [h1] at ha; rw [h2] at ha'
    cases ha; cases ha'; exact h3
  · obtain ⟨_, _, h1, -, -⟩ := h x T hx
    rw [h1] at hs; cases hs

section
variable (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
  (Γ : List (Id × Ty)) {U : Ty} {ps : List Param} {b : Expr} (tys : List TypeBinding)
  (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
    (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U) (htag : TyAgree σ tys)

include hGT hb htag

/-- Closures of environments whose variables of `Γ` have values of one step of a class in both
are of one step of a class at their type. -/
theorem clo_cstep {vs1 vs2 : List Binding}
    (h : ∀ x T, ibVarTy Γ x = some T → ∃ a a', lookup_var vs1 x = .Ok a ∧
      lookup_var vs2 x = .Ok a' ∧ CStep O P (erase T) a a') :
    CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  have tr : ∀ {l1 l2 : List Binding}, TEnv O P Γ l1 l2 →
      TR O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) :=
    fun h => TR.clo GT hGT σ Γ hb h.1 h.2.1 h.2.2 htag
  refine ⟨tr (tenv_of_vals fun x T hx => ?_), tr (tenv_of_vals fun x T hx => ?_),
    tr (tenv_of_vals fun x T hx => ?_), tr (tenv_of_vals fun x T hx => ?_)⟩ <;>
    obtain ⟨a, a', h1, h2, h3⟩ := h x T hx
  · exact ⟨a, a', h1, h2, h3.1⟩
  · exact ⟨a', a, h2, h1, h3.2.1⟩
  · exact ⟨a, a, h1, h1, h3.2.2.1⟩
  · exact ⟨a', a', h2, h2, h3.2.2.2⟩

/-- Closures of one lambda whose variables of `Γ` have values of one class in their
environments, variable by variable, are of one class at their type. -/
theorem clo_csame {vs1 vs2 : List Binding} (h : EnvSame O P Γ vs1 vs2) :
    CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  -- the values of the second environment are related to themselves
  have self2 : ∀ x T, ibVarTy Γ x = some T → ∃ a', lookup_var vs2 x = .Ok a' ∧
      TR O P (erase T) a' a' := fun x T hx => by
    obtain ⟨a, a', -, h2, h3⟩ := h x T hx
    exact ⟨a', h2, (csame_self h3).2⟩
  -- the environment changed at the variables of `zs`
  suffices key : ∀ (zs : List Id) (l : List Binding), EnvSame O P Γ l vs2 →
      (∀ x T, ibVarTy Γ x = some T → x ∉ zs → lookup_var l x = lookup_var vs2 x) →
      CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l)) (.ClosureV ps b (.Env tys vs2)) from
    key (Γ.map Prod.fst) vs1 h fun x T hx hn => absurd (List.mem_map.mpr (ibVarTy_mem hx)) hn
  intro zs
  induction zs with
  | nil =>
    intro l hl hag
    refine .step (clo_cstep GT hGT σ Γ tys hb htag fun x T hx => ?_)
    obtain ⟨a', h2, h3⟩ := self2 x T hx
    exact ⟨a', a', (hag x T hx (by simp)).trans h2, h2, h3, h3, h3, h3⟩
  | cons z zs ih =>
    intro l hl hag
    cases hz : ibVarTy Γ z with
    | none =>
      refine ih l hl fun x T hx hn => hag x T hx ?_
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [hz] at hx; cases hx
      · exact hn hm
    | some Tz =>
      obtain ⟨a, a', ha, ha', haa⟩ := hl z Tz hz
      -- the values of `l` at the other variables are related to themselves
      have selfl : ∀ x T, ibVarTy Γ x = some T → ∃ c, lookup_var l x = .Ok c ∧
          TR O P (erase T) c c := fun x T hx => by
        obtain ⟨c, c', h1, -, h3⟩ := hl x T hx
        exact ⟨c, h1, (csame_self h3).1⟩
      -- `l` and `l` with `z` bound to its value
      have h0 : CSame O P (.FunctionType (erase_all ((param_types ps).map
          (esubst fun x => σ.lookup x))) (erase U)) (.ClosureV ps b (.Env tys l))
          (.ClosureV ps b (.Env tys (.Binding z a :: l))) := by
        refine .step (clo_cstep GT hGT σ Γ tys hb htag fun x T hx => ?_)
        obtain ⟨c, h1, h3⟩ := selfl x T hx
        refine ⟨c, c, h1, ?_, h3, h3, h3, h3⟩
        by_cases hxz : x = z
        · subst hxz; rw [h1] at ha; cases ha; simp [lookup_var]
        · simp only [lookup_var, hxz, dite_false]; exact h1
      -- `z` bound to the values of the class of its value, one step at a time
      have h1 : ∀ c c', CSame O P (erase Tz) c c' →
          CSame O P (.FunctionType (erase_all ((param_types ps).map
            (esubst fun x => σ.lookup x))) (erase U))
            (.ClosureV ps b (.Env tys (.Binding z c :: l)))
            (.ClosureV ps b (.Env tys (.Binding z c' :: l))) := by
        intro c c' hc
        induction hc with
        | step hs =>
          refine .step (clo_cstep GT hGT σ Γ tys hb htag fun x T hx => ?_)
          by_cases hxz : x = z
          · subst hxz
            rw [hz] at hx; cases hx
            exact ⟨_, _, by simp [lookup_var], by simp [lookup_var], hs⟩
          · obtain ⟨e, he, h3⟩ := selfl x T hx
            simp only [lookup_var, hxz, dite_false]
            exact ⟨e, e, he, he, h3, h3, h3, h3⟩
        | symm _ ih => exact .symm ih
        | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      have hl' : EnvSame O P Γ (.Binding z a' :: l) vs2 := by
        intro x T hx
        by_cases hxz : x = z
        · subst hxz
          rw [hz] at hx; cases hx
          exact ⟨a', a', by simp [lookup_var], ha', .step ⟨(csame_self haa).2,
            (csame_self haa).2, (csame_self haa).2, (csame_self haa).2⟩⟩
        · simp only [lookup_var, hxz, dite_false]
          exact hl x T hx
      have hag' : ∀ x T, ibVarTy Γ x = some T → x ∉ zs →
          lookup_var (.Binding z a' :: l) x = lookup_var vs2 x := by
        intro x T hx hn
        by_cases hxz : x = z
        · subst hxz; simp [lookup_var, ha']
        · simp only [lookup_var, hxz, dite_false]
          exact hag x T hx (by simp [hxz, hn])
      exact .trans h0 (.trans (h1 a a' haa) (ih _ hl' hag'))

end

end Inox.Joined
