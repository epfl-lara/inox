/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Scoped
public import Inox.TypeSubst
public import Inox.Classes
import all Inox.Semantics

@[expose] public section


/-!
## Closures that name no type are equivalent in any type environment

A body in scope of some variables names no type (`esubst_scoped`). Two closures of the same
lambda and the same captured values, whose parameters and body name no type parameter, are
equivalent whatever types their environments bind (`ev_tyfree_clo`), hence of one class.
-/

namespace Inox.TypeSubst

open Inox.Semantics Inox.Scoped Inox.Equivalent

/-- Two closures of a lambda whose parameters and body name no type parameter, with the same
captured values, are equivalent whatever types their environments bind. -/
theorem ev_tyfree_clo {ps : List Param} {b : Expr} (hpp : psubst unitS ps = ps)
    (hb : esubst unitS b = b) (tys tys' : List TypeBinding) (vars : List Binding) :
    equiv_value (.ClosureV ps b (.Env tys vars)) (.ClosureV ps b (.Env tys' vars)) = true := by
  rw [eqv_iff]
  simp only [Equivalent.Inv]
  obtain ⟨xs, hx, dx⟩ := refl_params (tys1 := tys) (tys2 := tys) ps [] Diag.nil
    fun x t _ rho hd => refl_type (TEq.self tys) hd t
  obtain ⟨ys, hy, dy⟩ := refl_expr (TEq.self tys) (Diag.bind Diag.nil ps) b
  refine ⟨ps, b, tys', vars, xs ++ ys, rfl, ?_, ?_⟩
  · rw [pair_free_params (tys2 := tys') hpp, pair_free (tys2 := tys') hb, hx, hy]
    simp
  · rw [captures_iff]
    intro x y hm
    have hxy : x = y := by
      rcases List.mem_append.1 hm with hm | hm
      · exact dx x y hm
      · exact dy x y hm
    subst hxy
    exact lookup_refl _ _ fun v _ => eqv_refl v

mutual
/-- The type names no type parameter and has no refinement or dependent subterm. -/
def plainTy : Ty → Bool
  | .TypeParameter _ | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType ts | .ADTType _ ts => plainTys ts
  | .SetType u | .BagType u => plainTy u
  | .MapType u w => plainTy u && plainTy w
  | .FunctionType ts u => plainTys ts && plainTy u
  | _ => true
/-- `plainTy` of each type. -/
def plainTys : List Ty → Bool
  | [] => true
  | t :: ts => plainTy t && plainTys ts
end

mutual
theorem dsubst_plain (σ : Id → Option Ty) : ∀ {t : Ty}, plainTy t = true → dsubst σ t = t
  | .TupleType ts, h => by simp only [plainTy] at h; simp [dsubst, dsubsts_plain σ h]
  | .ADTType s ts, h => by simp only [plainTy] at h; simp [dsubst, dsubsts_plain σ h]
  | .SetType u, h => by simp only [plainTy] at h; simp [dsubst, dsubst_plain σ h]
  | .BagType u, h => by simp only [plainTy] at h; simp [dsubst, dsubst_plain σ h]
  | .MapType u w, h => by
    simp only [plainTy, Bool.and_eq_true] at h; simp [dsubst, dsubst_plain σ h.1, dsubst_plain σ h.2]
  | .FunctionType ts u, h => by
    simp only [plainTy, Bool.and_eq_true] at h
    simp [dsubst, dsubsts_plain σ h.1, dsubst_plain σ h.2]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [plainTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [dsubst]
theorem dsubsts_plain (σ : Id → Option Ty) : ∀ {ts : List Ty}, plainTys ts = true →
    dsubsts σ ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    simp [dsubsts, dsubst_plain σ h.1, dsubsts_plain σ h.2]
end

end Inox.TypeSubst
