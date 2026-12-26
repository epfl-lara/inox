/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ClosedTyping
import all Inox.Semantics

@[expose] public section


/-!
# Typing where type parameters stand for closed types

A type parameter is typed at the type that the environment binds it to, under the bindings of
that type. Where the bindings of an environment make the type parameters that `σ` binds stand for
their types (`ERs`), a typing at a type `T` whose type parameters stand for a closed type
`tsubst σ T` is the typing at that closed type, in any environment (`det_has_type_bound`): the
questions it consults are those of the closed type, with their types moved along `σ`, except at
type parameters, whose definition only asks the typing at the type they are bound to, one step
down the chain of bindings (`det_rel_st`). Back the other way, a typing at the closed type is the
typing at `T` under these bindings (`det_has_type_unbound`): the questions that the closed question
consults are read back as those of `T` (`det_rev_st`), where a key and a value of a map that ask
the same closed question are read back as the one of the two whose answer decides the conjunction.
-/

namespace Inox.Local
open Inox.Semantics Classical

/-! ## Substitutions of types for type parameters -/

/-- No type parameter bound. -/
def noS : Id → Option Ty := fun _ => none

mutual
/-- The type with the type parameters that `σ` binds replaced by their types, outside of
refinements and dependent types. -/
def tsubst (σ : Id → Option Ty) : Ty → Ty
  | .TypeParameter x => match σ x with
    | some u => u
    | none => .TypeParameter x
  | .TupleType ts => .TupleType (tsubsts σ ts)
  | .SetType u => .SetType (tsubst σ u)
  | .BagType u => .BagType (tsubst σ u)
  | .MapType u w => .MapType (tsubst σ u) (tsubst σ w)
  | .FunctionType ts u => .FunctionType (tsubsts σ ts) (tsubst σ u)
  | .ADTType s ts => .ADTType s (tsubsts σ ts)
  | t => t
/-- `tsubst` of each type. -/
def tsubsts (σ : Id → Option Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => tsubst σ t :: tsubsts σ ts
end

mutual
/-- The type has no type parameters outside of refinements and dependent types. -/
def tpFree : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType ts => tpFrees ts
  | .SetType u | .BagType u => tpFree u
  | .MapType u w => tpFree u && tpFree w
  | .FunctionType ts u => tpFrees ts && tpFree u
  | .ADTType _ ts => tpFrees ts
  | _ => true
/-- `tpFree` of each type. -/
def tpFrees : List Ty → Bool
  | [] => true
  | t :: ts => tpFree t && tpFrees ts
end

mutual
theorem tsubst_noS : ∀ t : Ty, tsubst noS t = t
  | .TypeParameter x => by simp [tsubst, noS]
  | .TupleType ts => by simp [tsubst, tsubsts_noS ts]
  | .SetType u => by simp [tsubst, tsubst_noS u]
  | .BagType u => by simp [tsubst, tsubst_noS u]
  | .MapType u w => by simp [tsubst, tsubst_noS u, tsubst_noS w]
  | .FunctionType ts u => by simp [tsubst, tsubsts_noS ts, tsubst_noS u]
  | .ADTType s ts => by simp [tsubst, tsubsts_noS ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .RefinementType _ _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [tsubst]
theorem tsubsts_noS : ∀ ts : List Ty, tsubsts noS ts = ts
  | [] => rfl
  | t :: ts => by simp [tsubsts, tsubst_noS t, tsubsts_noS ts]
end

mutual
theorem tsubst_free (σ : Id → Option Ty) : ∀ {t : Ty}, tpFree t = true → tsubst σ t = t
  | .TypeParameter x, h => by simp [tpFree] at h
  | .TupleType ts, h => by simp only [tpFree] at h; simp [tsubst, tsubsts_free σ h]
  | .SetType u, h => by simp only [tpFree] at h; simp [tsubst, tsubst_free σ h]
  | .BagType u, h => by simp only [tpFree] at h; simp [tsubst, tsubst_free σ h]
  | .MapType u w, h => by
    simp only [tpFree, Bool.and_eq_true] at h; simp [tsubst, tsubst_free σ h.1, tsubst_free σ h.2]
  | .FunctionType ts u, h => by
    simp only [tpFree, Bool.and_eq_true] at h
    simp [tsubst, tsubsts_free σ h.1, tsubst_free σ h.2]
  | .ADTType s ts, h => by simp only [tpFree] at h; simp [tsubst, tsubsts_free σ h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by
    simp [tsubst]
theorem tsubsts_free (σ : Id → Option Ty) : ∀ {ts : List Ty}, tpFrees ts = true →
    tsubsts σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tpFrees, Bool.and_eq_true] at h
    simp [tsubsts, tsubst_free σ h.1, tsubsts_free σ h.2]
end

mutual
theorem tpFree_ground : ∀ {t : Ty}, tyGround t = true → tpFree t = true
  | .TupleType ts, h => by simp only [tyGround] at h; simp [tpFree, tpFrees_ground h]
  | .SetType u, h => by simp only [tyGround] at h; simp [tpFree, tpFree_ground h]
  | .BagType u, h => by simp only [tyGround] at h; simp [tpFree, tpFree_ground h]
  | .MapType u w, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    simp [tpFree, tpFree_ground h.1, tpFree_ground h.2]
  | .FunctionType ts u, h => by
    simp only [tyGround, Bool.and_eq_true] at h
    simp [tpFree, tpFrees_ground h.1, tpFree_ground h.2]
  | .ADTType s ts, h => by simp only [tyGround] at h; simp [tpFree, tpFrees_ground h]
  | .TypeParameter _, h => by simp [tyGround] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by
    simp [tpFree]
theorem tpFrees_ground : ∀ {ts : List Ty}, tysGround ts = true → tpFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysGround, Bool.and_eq_true] at h
    simp [tpFrees, tpFree_ground h.1, tpFrees_ground h.2]
end

mutual
theorem ground_closed : ∀ {t : Ty}, tyClosed t = true → tyGround t = true
  | .TupleType ts, h => by simp only [tyClosed] at h; simp [tyGround, grounds_closed h]
  | .SetType u, h => by simp only [tyClosed] at h; simp [tyGround, ground_closed h]
  | .BagType u, h => by simp only [tyClosed] at h; simp [tyGround, ground_closed h]
  | .MapType u w, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [tyGround, ground_closed h.1, ground_closed h.2]
  | .FunctionType ts u, h => by
    simp only [tyClosed, Bool.and_eq_true] at h
    simp [tyGround, grounds_closed h.1, ground_closed h.2]
  | .ADTType s ts, h => by
    simp only [tyClosed, List.isEmpty_iff] at h; subst h; simp [tyGround, tysGround]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [tyGround]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [tyClosed] at h
theorem grounds_closed : ∀ {ts : List Ty}, tysClosed ts = true → tysGround ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysClosed, Bool.and_eq_true] at h
    simp [tysGround, ground_closed h.1, grounds_closed h.2]
end

theorem tsubsts_length (σ : Id → Option Ty) : ∀ ts : List Ty, (tsubsts σ ts).length = ts.length
  | [] => rfl
  | t :: ts => by simp [tsubsts, tsubsts_length σ ts]

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {x y : Id} {t : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y t uenv) →
    sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z t' uenv' :: rest, x, y, t, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h; simp; omega
    · have := lookup_type_size h; simp; omega

/-! ## Chains of bindings -/

mutual
/-- The type parameters that `σ` binds stand for their types, which are closed, in the types
`tenv`: they are bound there to types that stand for them under bindings of their own. -/
inductive ERs : (Id → Option Ty) → List TypeBinding → Prop where
  | mk {σ : Id → Option Ty} {tenv : List TypeBinding}
      (h : ∀ x u, σ x = some u → ERsb tenv x u) : ERs σ tenv
/-- The type parameter `x` is bound in `tenv` to a type that stands for `u`. -/
inductive ERsb : List TypeBinding → Id → Ty → Prop where
  | mk {tenv : List TypeBinding} {x : Id} {u : Ty} {y : Id} {t : Ty} {uenv : List TypeBinding}
      {σ' : Id → Option Ty} (hl : lookup_type tenv x = some (.TypeBinding y t uenv))
      (hE : ERs σ' uenv) (hs : tsubst σ' t = u) : ERsb tenv x u
end

section
variable {O : Oracle} (hO : O.Sound)
include hO

mutual
/-- Types that stand for closed types resolve to these types. -/
theorem resolve_ers : ∀ {tenv : List TypeBinding} {σ : Id → Option Ty} (_ : ERs σ tenv)
    {t : Ty}, tyClosed (tsubst σ t) = true → O.resolve tenv t = tsubst σ t
  | tenv, σ, hE, .TypeParameter x, h => by
    simp only [tsubst] at h ⊢
    split at h
    · next u hx =>
      obtain ⟨hb⟩ := hE
      match hb x u hx with
      | @ERsb.mk _ _ _ y t uenv σ' hl hE' hs =>
        have := lookup_type_size hl
        rw [hO.resolve]; simp only [hl]
        rw [resolve_ers hE' (by rw [hs]; exact h), hs]
    · simp [tyClosed] at h
  | tenv, σ, hE, .TupleType ts, h => by
    simp only [tsubst, tyClosed] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_ers hE h]
  | tenv, σ, hE, .SetType u, h => by
    simp only [tsubst, tyClosed] at h
    rw [hO.resolve]; simp [tsubst, resolve_ers hE h]
  | tenv, σ, hE, .BagType u, h => by
    simp only [tsubst, tyClosed] at h
    rw [hO.resolve]; simp [tsubst, resolve_ers hE h]
  | tenv, σ, hE, .MapType u w, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [tsubst, resolve_ers hE h.1, resolve_ers hE h.2]
  | tenv, σ, hE, .FunctionType ts u, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    rw [hO.resolve]; simp [tsubst, resolve_all_ers hE h.1, resolve_ers hE h.2]
  | tenv, σ, hE, .ADTType s ts, h => by
    simp only [tsubst, tyClosed, List.isEmpty_iff] at h
    have : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ ts, h]; rfl)
    subst this
    rw [hO.resolve]; simp [tsubst, tsubsts, hO.resolve_all]
  | _, _, _, .IntegerType, _ | _, _, _, .BooleanType, _ | _, _, _, .UnitType, _
  | _, _, _, .CharType, _ | _, _, _, .RealType, _ | _, _, _, .StringType, _
  | _, _, _, .BVType _ _, _ | _, _, _, .FPType _ _, _ | _, _, _, .RoundingModeType, _ => by
    rw [hO.resolve]; simp [tsubst]
  | _, _, _, .RefinementType _ _ _, h | _, _, _, .PropType, h | _, _, _, .PiType _ _, h
  | _, _, _, .SigmaType _ _, h => by simp [tsubst, tyClosed] at h
termination_by tenv _ _ t => (sizeOf tenv, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp; done)
    | (apply Prod.Lex.right; simp; omega)
/-- `resolve_ers` of each type. -/
theorem resolve_all_ers : ∀ {tenv : List TypeBinding} {σ : Id → Option Ty} (_ : ERs σ tenv)
    {ts : List Ty}, tysClosed (tsubsts σ ts) = true → O.resolve_all tenv ts = tsubsts σ ts
  | _, _, _, [], _ => by rw [hO.resolve_all]; rfl
  | _, _, hE, t :: ts, h => by
    simp only [tsubsts, tysClosed, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp [tsubsts, resolve_ers hE h.1, resolve_all_ers hE h.2]
termination_by tenv _ _ ts => (sizeOf tenv, sizeOf ts)
decreasing_by all_goals (apply Prod.Lex.right; simp; omega)
end

end

/-! ## Determination with stuttering -/

/-! ## Questions at types that stand for closed types -/

/-- The question with the types `t2` and the values `w2` in its environment, and its types
replaced along `σ`. -/
def substQ (σ : Id → Option Ty) (t2 : List TypeBinding) (w2 : List Binding) :
    Question → Question
  | .has_type P _ v t => .has_type P (.Env t2 w2) v (tsubst σ t)
  | .all_have_type P _ vs t => .all_have_type P (.Env t2 w2) vs (tsubst σ t)
  | .bag_has_type P _ xs t => .bag_has_type P (.Env t2 w2) xs (tsubst σ t)
  | .have_types P _ vs ts => .have_types P (.Env t2 w2) vs (tsubsts σ ts)
  | .function_terminates P _ f ts => .function_terminates P (.Env t2 w2) f (tsubsts σ ts)
  | .map_has_type P _ xs t u => .map_has_type P (.Env t2 w2) xs (tsubst σ t) (tsubst σ u)
  | .function_has_type P _ f ts u =>
    .function_has_type P (.Env t2 w2) f (tsubsts σ ts) (tsubst σ u)
  | .invariant_holds P f args _ v => .invariant_holds P f (tsubsts σ args) t2 v
  | q => q

/-- The questions in the types `tenv` that stand for closed types, moved. -/
noncomputable def gb (σ : Id → Option Ty) (tenv t2 : List TypeBinding) (w2 : List Binding)
    (r : Question) : Question :=
  if CQ (substQ σ t2 w2 r) = true ∧ tysOf r = some tenv then substQ σ t2 w2 r else r

theorem gb_of {σ : Id → Option Ty} {tenv t2 : List TypeBinding} {w2 : List Binding}
    {r : Question} (hc : CQ (substQ σ t2 w2 r) = true) (ht : tysOf r = some tenv) :
    gb σ tenv t2 w2 r = substQ σ t2 w2 r := by
  simp [gb, hc, ht]

set_option hygiene false in
/-- Moves a consulted question at types that stand for closed types. -/
macro "bmove" : tactic => `(tactic|
  (intros; apply gb_of <;> simp_all [CQ, tysOf, substQ, env_types, tsubst, tsubsts, tyClosed,
    tysClosed]))

/-- The question of the family `F` whose image by `G` is `r'`, and `k r'` outside the image. -/
noncomputable def hinv {α : Type} (G F : α → Question) (k : Question → Question) (r' : Question) :
    Question :=
  if h : ∃ x, G x = r' then F h.choose else k r'

mutual
/-- Erasing leaves a type that stands for a closed type: it has no refinements. -/
theorem erase_bound (σ : Id → Option Ty) :
    ∀ {t : Ty}, tyClosed (tsubst σ t) = true → erase t = t
  | .TypeParameter x, _ => by simp [erase]
  | .TupleType ts, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, erase_bounds σ h]
  | .SetType u, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, erase_bound σ h]
  | .BagType u, h => by
    simp only [tsubst, tyClosed] at h
    simp [erase, erase_bound σ h]
  | .MapType u w, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    simp [erase, erase_bound σ h.1, erase_bound σ h.2]
  | .FunctionType ts u, h => by
    simp only [tsubst, tyClosed, Bool.and_eq_true] at h
    simp [erase, erase_bounds σ h.1, erase_bound σ h.2]
  | .ADTType s ts, h => by
    simp only [tsubst, tyClosed, List.isEmpty_iff] at h
    have : ts = [] := List.eq_nil_of_length_eq_zero (by rw [← tsubsts_length σ ts, h]; rfl)
    subst this
    simp [erase, erase_all]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [erase]
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [tsubst, tyClosed] at h
/-- `erase_bound` of each type. -/
theorem erase_bounds (σ : Id → Option Ty) :
    ∀ {ts : List Ty}, tysClosed (tsubsts σ ts) = true → erase_all ts = ts
  | [], _ => by simp [erase_all]
  | t :: ts, h => by
    simp only [tsubsts, tysClosed, Bool.and_eq_true] at h
    simp [erase_all, erase_bound σ h.1, erase_bounds σ h.2]
end

/-! ## Back from closed types -/

/-- `r'` answered as `b` where it is `a`, and as `k r'` elsewhere. -/
noncomputable def hone (a b : Question) (k : Question → Question) (r' : Question) : Question :=
  if r' = a then b else k r'

macro "rrel" : tactic => `(tactic|
  (intros; exact .inr ⟨σ, t2, w2, tenv, rfl, hE,
    by simp_all [CQ, substQ, tsubst, tsubsts, tyClosed, tysClosed],
    by simp [substQ, tsubst, tsubsts]⟩))

/-- Injectivity of a family of questions. -/
macro "finj" : tactic => `(tactic| (intro a b e; simpa using e))

/-- Distinct questions. -/
macro "fne" : tactic => `(tactic| (intros; simp_all))

end Inox.Local
