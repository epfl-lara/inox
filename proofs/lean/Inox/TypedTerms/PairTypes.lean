/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamCheck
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
# The match of two types, computed

`pair_type` of the semantics decides whether two types, each read in its own type environment, are
the same up to the names of the variables that they bind. It recurses on the sizes of both and of
their environments, so that it doesn't run: `pairTy` computes it with fuel, for any types and
environments, and `pairTy_eq` says that a result that it gives is `pair_type`'s.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Rules Inox.Equivalent

/-- The type that `tys` binds the type `t` to, a type parameter, with the environment of it. -/
def boundTy (tys : List TypeBinding) : Ty → Option (Ty × List TypeBinding)
  | .TypeParameter x => tys.findSome? fun
    | .TypeBinding y t env => if x = y then some (t, env) else none
  | _ => none

/-- `closed_pairs`, computed. -/
def closedB : Option (List IdPair) → Option (List IdPair)
  | some [] => some []
  | _ => none

/-- `forget_pairs`, computed. -/
def forgetB : Option (List IdPair) → Option (List IdPair)
  | none => none
  | some _ => some []

mutual
/-- `pair_type` with fuel: `none` where it doesn't suffice. -/
def pairTy : Nat → List TypeBinding → List TypeBinding → List IdPair → Ty → Ty →
    Option (Option (List IdPair))
  | 0, _, _, _, _, _ => none
  | n + 1, tys1, tys2, rho, t, u => match boundTy tys1 t, boundTy tys2 u with
    | some (t', e1), some (u', e2) => (pairTy n e1 e2 [] t' u').map forgetB
    | some (t', e1), none => (pairTy n e1 tys2 [] t' u).map closedB
    | none, some (u', e2) => (pairTy n tys1 e2 [] t u').map closedB
    | none, none =>
      pairShapeStep (fun _ _ => none) (pairTy n tys1 tys2) (pairEx n tys1 tys2) rho t u

/-- `pair_expr` with fuel: `none` where it doesn't suffice. -/
def pairEx : Nat → List TypeBinding → List TypeBinding → List IdPair → Expr → Expr →
    Option (Option (List IdPair))
  | 0, _, _, _, _, _ => none
  | n + 1, tys1, tys2, rho, e, f =>
    pairExprStep (fun _ _ => none) (pairTy n tys1 tys2) (pairEx n tys1 tys2) rho e f
end

theorem closedB_eq (p : Option (List IdPair)) : closedB p = closed_pairs p := by
  rcases p with _ | _ | _ <;> rfl

theorem forgetB_eq (p : Option (List IdPair)) : forgetB p = forget_pairs p := by
  rcases p with _ | _ <;> rfl

theorem boundTy_none {tys : List TypeBinding} {t : Ty} (h : boundTy tys t = none) :
    bound tys t = false := by
  cases t <;> try rfl
  next x =>
    simp only [boundTy] at h
    simp only [bound]
    induction tys with
    | nil => rfl
    | cons b tys ih =>
      obtain ⟨y, t, env⟩ := b
      simp only [List.findSome?_cons] at h
      simp only [lookup_type]
      by_cases hxy : x = y
      · simp [hxy] at h
      · simp only [hxy, ite_false, dite_false] at h ⊢
        exact ih h

theorem boundTy_some {tys : List TypeBinding} {t t' : Ty} {env : List TypeBinding}
    (h : boundTy tys t = some (t', env)) : bound tys t = true ∧
      (∀ tys2 u, pair_unfold_left tys tys2 t u = closed_pairs (pair_type env tys2 [] t' u)) ∧
      (∀ tys1 u, pair_unfold_right tys1 tys u t = closed_pairs (pair_type tys1 env [] u t')) ∧
      (∀ tys2 u, pair_bound_left tys tys2 t u = pair_bound_right env t' tys2 u) ∧
      ∀ tenv u, pair_bound_right tenv u tys t = forget_pairs (pair_type tenv env [] u t') := by
  cases t <;> simp only [boundTy, reduceCtorEq] at h
  next x =>
  simp only [bound]
  induction tys with
  | nil => simp at h
  | cons b tys ih =>
    obtain ⟨y, t, env0⟩ := b
    simp only [List.findSome?_cons] at h
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [lookup_type], fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
      · rw [pair_unfold_left]; simp
      · rw [pair_unfold_right]; simp
      · rw [pair_bound_left]; simp
      · rw [pair_bound_right]; simp
    · simp only [hxy, ite_false] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
      have hyx : ¬ y = x := fun h => hxy h.symm
      refine ⟨by simpa [lookup_type, hxy] using h1, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
        fun _ _ => ?_⟩
      · rw [pair_unfold_left]; simpa [hyx] using h2 _ _
      · rw [pair_unfold_right]; simpa [hyx] using h3 _ _
      · rw [pair_bound_left]; simpa [hyx] using h4 _ _
      · rw [pair_bound_right]; simpa [hyx] using h5 _ _

private theorem pairFuel_eq : ∀ (n : Nat) (tys1 tys2 : List TypeBinding),
    (∀ rho t u res, pairTy n tys1 tys2 rho t u = some res → pair_type tys1 tys2 rho t u = res) ∧
    ∀ rho e f res, pairEx n tys1 tys2 rho e f = some res → pair_expr tys1 tys2 rho e f = res
  | 0, _, _ => ⟨fun _ _ _ _ h => by simp [pairTy] at h, fun _ _ _ _ h => by simp [pairEx] at h⟩
  | n + 1, tys1, tys2 => by
    refine ⟨fun rho t u res h => ?_, fun rho e f res h => ?_⟩
    · rw [pair_type_unfold]
      unfold pairTy at h
      split at h
      · next t' e1 u' e2 h1 h2 =>
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hb1, -, -, hl, -⟩ := boundTy_some h1
        obtain ⟨hb2, -, -, -, hr'⟩ := boundTy_some h2
        rw [ite_eq_left hb1, ite_eq_left hb2, hl, hr', (pairFuel_eq n _ _).1 _ _ _ _ hr, forgetB_eq]
      · next t' e1 h1 h2 =>
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hb1, hl, -⟩ := boundTy_some h1
        rw [ite_eq_left hb1, ite_eq_right (by simp [boundTy_none h2]), hl,
          (pairFuel_eq n _ _).1 _ _ _ _ hr, closedB_eq]
      · next u' e2 h1 h2 =>
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hb2, -, hl, -⟩ := boundTy_some h2
        rw [ite_eq_right (by simp [boundTy_none h1]), ite_eq_left hb2, hl,
          (pairFuel_eq n _ _).1 _ _ _ _ hr, closedB_eq]
      · next h1 h2 =>
        rw [ite_eq_right (by simp [boundTy_none h1]), ite_eq_right (by simp [boundTy_none h2])]
        exact pairShapeStep_eq (fun _ _ _ h => by cases h) (pairFuel_eq n _ _).1
          (pairFuel_eq n _ _).2 rho t u h
    · unfold pairEx at h
      exact pairExprStep_eq (fun _ _ _ h => by cases h) (pairFuel_eq n _ _).1
        (pairFuel_eq n _ _).2 rho e f h

/-- A result of `pairTy` is `pair_type`'s. -/
theorem pairTy_eq {n : Nat} {tys1 tys2 : List TypeBinding} {rho : List IdPair} {t u : Ty}
    {res : Option (List IdPair)} (h : pairTy n tys1 tys2 rho t u = some res) :
    pair_type tys1 tys2 rho t u = res :=
  (pairFuel_eq n tys1 tys2).1 rho t u res h

/-- A result of `pairEx` is `pair_expr`'s. -/
theorem pairEx_eq {n : Nat} {tys1 tys2 : List TypeBinding} {rho : List IdPair} {e f : Expr}
    {res : Option (List IdPair)} (h : pairEx n tys1 tys2 rho e f = some res) :
    pair_expr tys1 tys2 rho e f = res :=
  (pairFuel_eq n tys1 tys2).2 rho e f res h

/-- The depth of the types that `tys` binds, in the environments of each, which bounds the steps
that `pairTy` takes in them. -/
def tenvDepth : List TypeBinding → Nat
  | [] => 0
  | .TypeBinding _ t env :: tys => Inox.tyDepth t + tenvDepth env + tenvDepth tys

/-- `T`, in the type environment `tenv`, and `T'` are the same type, up to the names of bound
variables, that reads no variable. -/
def sameClosed (tenv : List TypeBinding) (T T' : Ty) : Bool :=
  match pairTy (Inox.tyDepth T + tenvDepth tenv + 1) tenv [] [] T T' with
  | some (some []) => true
  | _ => false

theorem sameClosed_pairs {tenv : List TypeBinding} {T T' : Ty} (h : sameClosed tenv T T' = true) :
    pair_type tenv [] [] T T' = some [] := by
  unfold sameClosed at h
  split at h
  · next heq => exact pairTy_eq heq
  · cases h

/-- `T`, in the type environment `tenv`, and `T'`, in the type environment `tenv'`, are the same type,
up to the names of bound variables, that reads no variable. -/
def sameIn (tenv tenv' : List TypeBinding) (T T' : Ty) : Bool :=
  match pairTy (Inox.tyDepth T + tenvDepth tenv + Inox.tyDepth T' + tenvDepth tenv' + 1) tenv tenv' []
      T T' with
  | some (some []) => true
  | _ => false

theorem sameIn_pairs {tenv tenv' : List TypeBinding} {T T' : Ty} (h : sameIn tenv tenv' T T' = true) :
    pair_type tenv tenv' [] T T' = some [] := by
  unfold sameIn at h
  split at h
  · next heq => exact pairTy_eq heq
  · cases h

end Inox.TypedTerms
