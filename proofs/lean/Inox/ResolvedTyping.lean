/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExtCoherent
public import Inox.TypeSubst
import all Inox.Semantics

@[expose] public section


/-!
# Typing at a resolved type

The values of a type in an environment are those of the type that the environment makes of it, in
the empty environment, where the latter has no refinements (`sq_resolved`): the two questions are
equivalent, so that an oracle that answers as determined answers them alike.
-/

namespace Inox.Semantics
open Inox.QEquiv Inox.Equivalent

variable {O : Oracle}

/-- A type without its refinements is no refinement. -/
theorem erase_ne : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr), erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, x, u, p => by simpa only [erase] using erase_ne t x u p
  | .TupleType _, _, _, _ | .ADTType _ _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .PiType _ _, _, _, _
  | .SigmaType _ _, _, _, _ | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _
  | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _
  | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _ | .TypeParameter _, _, _, _
  | .PropType, _, _, _ => by simp only [erase]; nofun

theorem lookup_type_size : ∀ {tenv : List TypeBinding} {a y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv a = some (.TypeBinding y u uenv) →
    sizeOf uenv + sizeOf u < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding y0 u0 e0 :: rest, a, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_type_size h
      simp only [List.cons.sizeOf_spec]
      omega

/-- A type without refinements at all, the types that `tenv` binds included, matches the type that
`tenv` makes of it. -/
theorem pair_resolve (hO : O.Sound) : ∀ (n : Nat) (tenv : List TypeBinding) (t : Ty),
    sizeOf tenv + sizeOf t < n → erase (O.resolve tenv t) = O.resolve tenv t →
    ∀ rho, pair_type tenv [] rho t (O.resolve tenv t) = some []
  | 0, _, _, h, _, _ => by omega
  | n + 1, tenv, t, hn, he, rho => by
    have ih := pair_resolve hO n
    have list : ∀ ts : List Ty, sizeOf tenv + sizeOf ts < n + 1 →
        erase_all (O.resolve_all tenv ts) = O.resolve_all tenv ts →
        pair_types tenv [] rho ts (O.resolve_all tenv ts) = some [] := by
      intro ts
      induction ts with
      | nil => intro _ _; rw [hO.resolve_all]; simp [pair_types]
      | cons a ts iht =>
        intro hs he
        rw [hO.resolve_all] at he ⊢
        simp only [erase_all, List.cons.injEq] at he
        simp only [List.cons.sizeOf_spec] at hs
        simp only [pair_types, ih tenv a (by omega) he.1 rho, iht (by omega) he.2, join_some_some,
          List.append_nil]
    have hb : ∀ u, bound [] u = false := fun u => by cases u <;> simp [bound, lookup_type]
    rw [hO.resolve] at he ⊢
    have shape : ∀ {t u : Ty}, bound tenv t = false →
        pair_shape tenv [] rho t u = some [] → pair_type tenv [] rho t u = some [] := by
      intro t u h h'
      rw [pair_type_unfold, ite_eq_right (by simp [h]), ite_eq_right (by simp [hb]), h']
    cases t with
    | TypeParameter a =>
      simp only at he ⊢
      split at he
      · next y u uenv hl =>
        rw [pair_type_unfold, ite_eq_left (bound_iff.2 ⟨_, _, _, hl⟩), ite_eq_right (by simp [hb]),
          unfold_left_eq, hl]
        have hs := lookup_type_size hl
        simp only [Ty.TypeParameter.sizeOf_spec] at hn
        simp only [ih uenv u (by omega) he [], closed_pairs]
      · next hl =>
        rw [pair_type_unbound _ hl (by simp [lookup_type])]
        simp [pairs_if]
    | RefinementType x u p => exact absurd he (erase_ne _ _ _ _)
    | PiType ps u | SigmaType ps u => simp [erase] at he
    | TupleType ts =>
      simp only [erase, Ty.TupleType.injEq, Ty.TupleType.sizeOf_spec] at he hn
      exact shape rfl (by simp only [pair_shape, list ts (by omega) he])
    | SetType u | BagType u =>
      simp only [erase, Ty.SetType.injEq, Ty.BagType.injEq, Ty.SetType.sizeOf_spec,
        Ty.BagType.sizeOf_spec] at he hn
      exact shape rfl (by simp only [pair_shape, ih tenv u (by omega) he rho])
    | MapType a b =>
      simp only [erase, Ty.MapType.injEq, Ty.MapType.sizeOf_spec] at he hn
      exact shape rfl (by simp only [pair_shape, ih tenv a (by omega) he.1 rho,
        ih tenv b (by omega) he.2 rho, join_some_some, List.append_nil])
    | FunctionType ts u =>
      simp only [erase, Ty.FunctionType.injEq, Ty.FunctionType.sizeOf_spec] at he hn
      exact shape rfl (by simp only [pair_shape, list ts (by omega) he.1,
        ih tenv u (by omega) he.2 rho, join_some_some, List.append_nil])
    | ADTType s ts =>
      simp only [erase, Ty.ADTType.injEq, true_and, Ty.ADTType.sizeOf_spec] at he hn
      exact shape rfl (by simp only [pair_shape, list ts (by omega) he, pairs_if, decide_true,
        dite_true, join_some_some, List.append_nil])
    | _ => exact shape rfl (by simp [pair_shape, pairs_if])

/-- A value has a type in an environment exactly when it has the type that the environment makes of
it in the empty environment, where that type has no refinements: the questions are equivalent. -/
theorem sq_resolved (hO : O.Sound) {tenv : List TypeBinding} {t : Ty}
    (he : erase (O.resolve tenv t) = O.resolve tenv t) (P : Program) (vars vars' : List Binding)
    (v : Value) :
    SQ (.has_type P (.Env tenv vars) v t) (.has_type P (.Env [] vars') v (O.resolve tenv t)) :=
  .inr (.step (.has_type (eqv_refl v) ⟨tenv, [], vars, vars', [], rfl, rfl, [],
    pair_resolve hO _ tenv t (Nat.lt_succ_self _) he [], fun x y qs hq hm => by
      simp only [pair_var, Option.some.injEq] at hq
      subst hq
      exact absurd (hm _ List.mem_cons_self) (by simp)⟩))

theorem Oracle.Answered.has_type_resolved (hT : O.Answered) (hO : O.Sound)
    {tenv : List TypeBinding} {t : Ty} (he : erase (O.resolve tenv t) = O.resolve tenv t)
    (P : Program) (vars vars' : List Binding) (v : Value) :
    O.has_type P (.Env tenv vars) v t = O.has_type P (.Env [] vars') v (O.resolve tenv t) :=
  hT.respecting _ _ (sq_resolved hO he P vars vars' v)

end Inox.Semantics
