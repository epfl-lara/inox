/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ScopedSubst
public import Inox.BoundTyping
public import Inox.Joined.FreeVars
public import Inox.Joined.TypedClosures
public import Inox.Joined.LamTREval
public import Inox.Joined.TcvEquiv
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
# Lambdas that name no type parameter

An expression that names no type parameter (`NoTyParams`), in the types of its lambdas and calls
too, type checks alike whatever types its context binds (`tcE_noTyParams`), and the closures of a lambda
that names none over the same values are equivalent (`ev_lam_tys`), whatever types their
environments bind. `lamClosedIn` checks that a lambda only captures some variables
(`free_lam_closedIn`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.TypeSubst (unitS)

variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}

/-- The expression names no type parameter: replacing them all by a type changes nothing. -/
def NoTyParams (e : Expr) : Prop := Inox.TypeSubst.esubst unitS e = e

mutual
/-- A type that names no type parameter names none without its refinements. -/
theorem tpFree_erase : ∀ {T : Ty}, Inox.TypeSubst.dsubst unitS T = T →
    Inox.Local.tpFree (erase T) = true
  | .TypeParameter _, h => by simp [Inox.TypeSubst.dsubst, unitS] at h
  | .TupleType ts, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.TupleType.injEq] at h
    simpa only [erase, Inox.Local.tpFree] using tpFrees_erase_all h
  | .ADTType s ts, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.ADTType.injEq, true_and] at h
    simpa only [erase, Inox.Local.tpFree] using tpFrees_erase_all h
  | .SetType u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SetType.injEq] at h
    simpa only [erase, Inox.Local.tpFree] using tpFree_erase h
  | .BagType u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.BagType.injEq] at h
    simpa only [erase, Inox.Local.tpFree] using tpFree_erase h
  | .MapType u w, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.MapType.injEq] at h
    simp only [erase, Inox.Local.tpFree, tpFree_erase h.1, tpFree_erase h.2, Bool.and_self]
  | .FunctionType ts u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.FunctionType.injEq] at h
    simp only [erase, Inox.Local.tpFree, tpFrees_erase_all h.1, tpFree_erase h.2, Bool.and_self]
  | .RefinementType x u p, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.RefinementType.injEq, true_and] at h
    simpa only [erase] using tpFree_erase h.1
  | .PiType ps u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.PiType.injEq] at h
    simp only [erase, Inox.Local.tpFree, tpFrees_erase_params h.1, tpFree_erase h.2, Bool.and_self]
  | .SigmaType ps u, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SigmaType.injEq] at h
    simp only [erase, Inox.Local.tpFree]
    exact tpFrees_append (tpFrees_erase_params h.1) (by
      simp only [Inox.Local.tpFrees, tpFree_erase h.2, Bool.and_self])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [erase, Inox.Local.tpFree]
/-- `tpFree_erase` of each type. -/
theorem tpFrees_erase_all : ∀ {Ts : List Ty}, Inox.TypeSubst.dsubsts unitS Ts = Ts →
    Inox.Local.tpFrees (erase_all Ts) = true
  | [], _ => by simp [erase_all, Inox.Local.tpFrees]
  | T :: Ts, h => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq] at h
    simp only [erase_all, Inox.Local.tpFrees, tpFree_erase h.1, tpFrees_erase_all h.2,
      Bool.and_self]
/-- `tpFree_erase` of the type of each parameter. -/
theorem tpFrees_erase_params : ∀ {ps : List Param}, Inox.TypeSubst.psubst unitS ps = ps →
    Inox.Local.tpFrees (erase_params ps) = true
  | [], _ => by simp [erase_params, Inox.Local.tpFrees]
  | .Param x T :: ps, h => by
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at h
    simp only [erase_params, Inox.Local.tpFrees, tpFree_erase h.1, tpFrees_erase_params h.2,
      Bool.and_self]
theorem tpFrees_append : ∀ {Ts Us : List Ty}, Inox.Local.tpFrees Ts = true →
    Inox.Local.tpFrees Us = true → Inox.Local.tpFrees (append_types Ts Us) = true
  | [], _, _, hU => by simpa only [append_types] using hU
  | T :: Ts, _, h, hU => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h
    simp only [append_types, Inox.Local.tpFrees, h.1, tpFrees_append h.2 hU, Bool.and_self]
end

/-- Where no type is bound, `esubst` only removes refinements. -/
theorem esubst_nil (T : Ty) : esubst (fun x => List.lookup x []) T = erase T :=
  Inox.Local.tsubst_noS _

theorem erase_all_map_erase (Ts : List Ty) : erase_all (Ts.map erase) = erase_all Ts := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, erase_all, erase_erase, ih]

theorem esubsts_nil (Ts : List Ty) :
    erase_all (Ts.map (esubst fun x => List.lookup x [])) = erase_all Ts := by
  rw [← erase_all_map_erase Ts]
  congr 2
  exact funext esubst_nil

theorem esubst_noTy (σ : Id → Option Ty) {T : Ty} (h : Inox.TypeSubst.dsubst unitS T = T) :
    esubst σ T = erase T := Inox.Local.tsubst_free σ (tpFree_erase h)

theorem esubsts_noTy (σ : Id → Option Ty) : ∀ {Ts : List Ty},
    Inox.TypeSubst.dsubsts unitS Ts = Ts → Ts.map (esubst σ) = Ts.map erase
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq] at h
    simp only [List.map_cons, esubst_noTy σ h.1, esubsts_noTy σ h.2]

theorem dsubsts_param_types : ∀ {ps : List Param}, Inox.TypeSubst.psubst unitS ps = ps →
    Inox.TypeSubst.dsubsts unitS (param_types ps) = param_types ps
  | [], _ => rfl
  | .Param x T :: ps, h => by
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and] at h
    simp only [param_types, Inox.TypeSubst.dsubsts, h.1, dsubsts_param_types h.2]

/-- **An expression that names no type parameter type checks under every substitution that some type
environment agrees with**, at instances that extend those of the type check: those of what the expression assumes
of function values with the other substitution. -/
theorem tcE_noTyParams {O : Oracle} (hO : O.SoundRest) {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ σ' : List (Id × Ty)} {tys tys' : List TypeBinding} (hag : TyAgree σ tys)
    (hag' : TyAgree σ' tys') {e : Expr} (h : NoTyParams e) {Γ : List (Id × Ty)} {T : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) :
    ∃ GT', GTOk P GT' ∧ InstAgree GT GT' ∧ tcE (pCs P) (pSs P) GT' σ' Γ e = some T := by
  have hGs := hGT.shape
  rw [← instL_surj hGs] at hGT hT ⊢
  generalize GT.map tupInst = gt at hGT hT ⊢
  have hσ : SubstAgree σ (ctxL (env_subst O tys)) := fun T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  have hσ' : SubstAgree (ctxL (env_subst O tys')) σ' := fun T =>
    (tyAgree_erase hag' T).symm.trans (tyAgree_erase (tyAgree_env_subst hO tys') T)
  obtain ⟨gt', hg, hA, H⟩ := exists_variants (instances_ok_of_gtOk hGT)
    (Inox.QEquiv.subPair_env hO tys tys') e e
  obtain ⟨ps, hp, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil e
  have H := H [] ps (pCtx Γ) (pCtx Γ) ((Inox.TypeSubst.pair_free h []).trans hp) fun x y qs hq hm => by
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    rw [hd x y (hm _ List.mem_cons_self)]
  refine ⟨instL gt', gtOk_of_instances_ok hg, hA, ?_⟩
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  have hT' : tcE cs ss (instL gt') (ctxL (env_subst O tys)) Γ e = some T := tcE_mono_of hA hσ e (ctxAgree_refl Γ) T hT
  rw [type_of_eq fs cs ss is eqs fx gt' _ e (Nat.lt_succ_self _),
    type_of_eq fs cs ss is eqs fx gt' _ e (Nat.lt_succ_self _), ctxL_pCtx, hT'] at H
  exact tcE_mono_of (instAgree_refl _) hσ' e (ctxAgree_refl Γ) T H.symm

/-- The types that a type environment binds, resolved. -/
def tysOf : List TypeBinding → List (Id × Ty)
  | [] => []
  | .TypeBinding y u uenv :: tys => (y, Intended.resolveT uenv u) :: tysOf tys

theorem tyAgree_tysOf : ∀ tys : List TypeBinding, TyAgree (tysOf tys) tys
  | [] => tyAgree_nil
  | .TypeBinding y u uenv :: tys => fun x => by
    rw [esubst_tp]
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := u) (uenv := uenv) (by simp [lookup_type])]
      simp [tysOf]
    · have h := tyAgree_tysOf tys x
      rw [esubst_tp] at h
      have hl : (tysOf (.TypeBinding y u uenv :: tys)).lookup x = (tysOf tys).lookup x := by
        have : (x == y) = false := by simpa using hx
        simp [tysOf, List.lookup_cons, this]
      rw [hl, ← h]
      have ht : lookup_type (.TypeBinding y u uenv :: tys) x = lookup_type tys x := by
        simp [lookup_type, hx]
      cases hr : lookup_type tys x with
      | none => rw [resolveT_tp_none hr, resolveT_tp_none (ht.trans hr)]
      | some b =>
        obtain ⟨z, w, wenv⟩ := b
        rw [resolveT_tp_some hr, resolveT_tp_some (ht.trans hr)]

variable {A : Ask} {P : Program}

/-- The lambda captures only variables of `X`. -/
def lamClosedIn (X : List Id) (ps : List Param) (b : Expr) : Bool :=
  (fvE (.Lambda ps b)).all X.contains

/-- The free variables of a lambda of `lamClosedIn`. -/
theorem free_lam_closedIn {X : List Id} {ps : List Param} {b : Expr} {z : Id}
    (h : lamClosedIn X ps b = true) (hz : occurs_free z (.Lambda ps b) = true) : z ∈ X := by
  simp only [lamClosedIn, List.all_eq_true] at h
  exact List.contains_iff_mem.mp (h z (fvE_sound _ hz))

/-- The closures of a lambda that names no type parameter over the same values are equivalent,
whatever types their environments bind. -/
theorem ev_lam_tys {ps : List Param} {b : Expr} (h : NoTyParams (.Lambda ps b))
    (tys tys' : List TypeBinding) (vs : List Binding) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env tys vs)) (.ClosureV ps b (.Env tys' vs)) := by
  simp only [NoTyParams, Inox.TypeSubst.esubst, Expr.Lambda.injEq] at h
  exact Inox.TypeSubst.ev_tyfree_clo h.1 h.2 tys tys' vs

/-! ## Types of substituted type parameters, without their refinements -/

mutual
/-- The substitution that erases gives a type with the erasure of the type where the type
parameters are replaced everywhere (`dsubst`), by types of the same erasures. -/
theorem erase_tsubst_dsubst {σ1 σ2 : Id → Option Ty}
    (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ t : Ty, erase (Inox.Local.tsubst σ1 (erase t)) = erase (Inox.TypeSubst.dsubst σ2 t)
  | .TypeParameter x => by
    have hx := h x
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst]
    cases h1 : σ1 x <;> cases h2 : σ2 x <;> simp_all [erase]
  | .TupleType ts | .ADTType _ ts => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubsts_dsubsts h ts]
  | .SetType u | .BagType u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubst_dsubst h u]
  | .MapType u w => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubst_dsubst h u,
      erase_tsubst_dsubst h w]
  | .FunctionType ts u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubsts_dsubsts h ts,
      erase_tsubst_dsubst h u]
  | .RefinementType x b p => by
    simp only [erase, Inox.TypeSubst.dsubst, erase_tsubst_dsubst h b]
  | .PiType ps u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubsts_psubst h ps,
      erase_tsubst_dsubst h u]
  | .SigmaType ps u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_all_tsubsts_append,
      erase_tsubsts_psubst h ps, Inox.Local.tsubsts, erase_all,
      erase_tsubst_dsubst h u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem erase_tsubsts_dsubsts {σ1 σ2 : Id → Option Ty}
    (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ ts : List Ty, erase_all (Inox.Local.tsubsts σ1 (erase_all ts)) =
      erase_all (Inox.TypeSubst.dsubsts σ2 ts)
  | [] => rfl
  | t :: ts => by
    simp only [erase_all, Inox.Local.tsubsts, Inox.TypeSubst.dsubsts, erase_tsubst_dsubst h t,
      erase_tsubsts_dsubsts h ts]
theorem erase_tsubsts_psubst {σ1 σ2 : Id → Option Ty}
    (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ ps : List Param, erase_all (Inox.Local.tsubsts σ1 (erase_params ps)) =
      erase_params (Inox.TypeSubst.psubst σ2 ps)
  | [] => rfl
  | .Param x t :: ps => by
    simp only [erase_params, erase_all, Inox.Local.tsubsts, Inox.TypeSubst.psubst,
      erase_tsubst_dsubst h t, erase_tsubsts_psubst h ps]
end

end Inox.Joined
