/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InstSubst
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.LetVals
public import Inox.Joined.TcvEquiv
public import Inox.Joined.LamsMono
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The lambdas of functions with type parameters

An expression type checks, with types for its type parameters, at the type at which the expression
with these types in their place does without any (`tcE_inst`), with more instances of assumptions: those of the
proposition that names the type parameters are other ones than those of the proposition with their types. So a lambda of a function with type
parameters has, in the environments of an instance, function values of the same codes as the lambda
of the instance has (`let_val_inst`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.TypeSubst

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
  {σ : List (Id × Ty)}

theorem esubst_inst (T : Ty) : erase (esubst (fun x => σ.lookup x) T) =
    erase (esubst (fun x => List.lookup x []) (dsubst (instS σ) T)) := by
  rw [esubst_nil, erase_erase]
  exact erase_tsubst_dsubst (fun _ => rfl) T

theorem esubsts_inst : ∀ Ts : List Ty, erase_all (Ts.map (esubst fun x => σ.lookup x)) =
    erase_all ((dsubsts (instS σ) Ts).map (esubst fun x => List.lookup x []))
  | [] => rfl
  | T :: Ts => by simp only [dsubsts, List.map_cons, erase_all, esubst_inst T, esubsts_inst Ts]

theorem param_types_psubst (σ : Id → Option Ty) : ∀ ps : List Param,
    param_types (psubst σ ps) = dsubsts σ (param_types ps)
  | [] => rfl
  | .Param x t :: ps => by simp only [psubst, param_types, dsubsts, param_types_psubst σ ps]

theorem isError_inst (σ : Id → Option Ty) (e : Expr) :
    isError (Inox.TypeSubst.esubst σ e) = isError e := by
  cases e <;> simp only [Inox.TypeSubst.esubst] <;> rfl

end

section
variable {O : Oracle} {P : Program}

/-- The types that a type environment binds, resolved and without their refinements. -/
def tysE (tys : List TypeBinding) : List (Id × Ty) := (tysOf tys).map fun p => (p.1, erase p.2)

theorem lookup_tysE (tys : List TypeBinding) (x : Id) :
    (tysE tys).lookup x = ((tysOf tys).lookup x).map erase := by
  unfold tysE
  induction tysOf tys with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, u⟩ := p
    cases h : x == y <;> simp [List.lookup_cons, h, ih]

theorem tyAgree_tysE (tys : List TypeBinding) : TyAgree (tysE tys) tys := fun x => by
  rw [tyAgree_tysOf tys x, esubst_tp, esubst_tp, lookup_tysE]
  cases (tysOf tys).lookup x <;> simp [erase_erase]

theorem tysE_erased (tys : List TypeBinding) (x : Id) (u : Ty)
    (h : (tysE tys).lookup x = some u) : erase u = u := by
  rw [lookup_tysE] at h
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact erase_erase w

/-- An expression matches the one with the types that the type environment binds in the places of its type
parameters, variable by variable. -/
theorem pair_inst {Θ : List (Id × Ty)} {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → Intended.resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {e : Expr}
    (hX : Inox.TypeSubst.esubst (outS (domS Θ)) e = e) :
    ∃ ps, pair_expr tys [] [] e (Inox.TypeSubst.esubst (instS Θ) e) = some ps ∧ Inox.Equivalent.Diag ps := by
  obtain ⟨ys, hy, dy⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil e
  exact ⟨ys, by rw [(inst_all (tsubOn_of hr he) _).1 e (Nat.lt_succ_self _) hX, hy], dy⟩

/-- An expression type checks, with the types that the type environment binds for its type parameters, where
it does with them in their place, with instances that extend the others. -/
theorem tcE_inst (hO : O.SoundRest) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Θ : List (Id × Ty)} {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → Intended.resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hX : Inox.TypeSubst.esubst (outS (domS Θ)) e = e)
    (hT : tcE (pCs P) (pSs P) GT [] Γ (Inox.TypeSubst.esubst (instS Θ) e) = some U) :
    ∃ GT', GTOk P GT' ∧ InstAgree GT GT' ∧ tcE (pCs P) (pSs P) GT' (tysE tys) Γ e = some U := by
  obtain ⟨gt, hg, hA, -⟩ := gtOk_merge hGT hGT
  obtain ⟨ps, hp, hd⟩ := pair_inst hr he hX
  obtain ⟨gt', hg', hA', H⟩ := exists_variants hg (Inox.QEquiv.subPair_env hO tys []) e
    (Inox.TypeSubst.esubst (instS Θ) e)
  have hc : Inox.QEquiv.CRel [] ps (pCtx Γ) (pCtx Γ) := fun x y qs hq hm => by
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    rw [hd x y (hm _ List.mem_cons_self)]
  have e1 := H [] ps _ _ hp hc
  refine ⟨instL gt', gtOk_of_instances_ok hg', instAgree_trans hA hA', ?_⟩
  have hσ : SubstAgree (ctxL (env_subst O tys)) (tysE tys) := fun T =>
    (tyAgree_erase (tyAgree_tysE tys) T).symm.trans (tyAgree_erase (tyAgree_env_subst hO tys) T)
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  simp only [pCs, pSs] at hT ⊢
  rw [type_of_eq fs cs ss is eqs fx gt' _ e (Nat.lt_succ_self _),
    type_of_eq fs cs ss is eqs fx gt' _ _ (Nat.lt_succ_self _), ctxL_pCtx,
    show ctxL (env_subst O []) = [] by simp [env_subst, ctxL], tcE_mono (instAgree_trans hA hA') _ _ _ hT] at e1
  exact tcE_mono_of (instAgree_refl _) hσ e (ctxAgree_refl _) U e1

/-- `LamsOk.up` for a lambda whose body type checks, whether what it captures is of declared types or not. -/
theorem LamsOk.up_lambda {A : Ask} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {T : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some T)
    (h : LamsOk A P GT σ Γ (.Lambda ps b)) : LamsOk A P GT' σ Γ (.Lambda ps b) := by
  refine ⟨fun Δ ps' b' hm U hU => ?_, fun Δ p hp => h.asms Δ p ?_⟩
  · cases hm with
    | lam =>
      cases (tcE_mono hA _ _ _ hT).symm.trans hU
      exact h.lams _ _ _ .lam _ hT
    | kid ha _ => simp [valKids] at ha
  · cases hp with
    | lam h => exact .lam (h.back hA hT)
    | kid ha _ => simp [valKids] at ha

/-- `let_val` where the first environment binds the type parameters of `Θ`, which the expression
may name, to the types of `Θ`, and the expression of the second has these types in their place. -/
theorem let_val_inst [ByResults] [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Θ : List (Id × Ty)}
    {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → Intended.resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hX : Inox.TypeSubst.esubst (outS (domS Θ)) e = e)
    (hT : tcE (pCs P) (pSs P) GT [] Γ (Inox.TypeSubst.esubst (instS Θ) e) = some U)
    (hL : LamsOk (.admitted O P) P GT [] Γ (.Lambda [] (Inox.TypeSubst.esubst (instS Θ) e)))
    (hl : ByResults.on → EvalSame O P Γ (Inox.TypeSubst.esubst (instS Θ) e) U) {vs1 vs2 : List Binding}
    (hbd : CtxBound Γ vs1 (.Lambda [] (Inox.TypeSubst.esubst (instS Θ) e)))
    (hbd2 : CtxBound Γ vs2 (.Lambda [] (Inox.TypeSubst.esubst (instS Θ) e)))
    (h : EnvSame O P Γ vs1 vs2)
    {n : Int} {v : Value} (hv : eval O P true n (.Env tys vs1) e = .Ok v) :
    SelfT O P (erase U) v ∧ ∃ m v',
      eval O P true m (.Env [] vs2) (Inox.TypeSubst.esubst (instS Θ) e) = .Ok v' ∧
        chainCodeT O P (erase U) v = chainCodeT O P (erase U) v' := by
  obtain ⟨GT', hGT', hA, hT1⟩ := tcE_inst hO.toSoundRest hGT hr he hX hT
  exact (let_val hO hTW hGT' (tyAgree_tysE tys) hT1 (tcE_mono hA _ _ _ hT) (LamsOk.up_lambda hA (ps := []) hT hL) hl (ev_inst_clo hr he (ps := []) rfl hX vs1)
    (fun x hx => (by simpa only [occurs_free, occ_inst (σ := instS Θ) he] using hx))
    hbd hbd2 h).1 hv

end

end Inox.Joined
