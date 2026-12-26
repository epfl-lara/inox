/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InstSubst
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.LetVals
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
with these types in their place does without any (`tcE_inst`). So a lambda of a function with type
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

/-- An expression with types without refinements for its type parameters has its free variables. -/
theorem fvE_all_inst (hσ : ∀ x u, σ.lookup x = some u → erase u = u) (p : Id → Bool) (e : Expr) :
    (fvE (Inox.TypeSubst.esubst (instS σ) e)).all p = (fvE e).all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have h := fun z => occ_inst (σ := instS σ) hσ z e
  exact ⟨fun H z hz => H z (fvE_sound _ ((h z).trans (fvE_complete e hz))),
    fun H z hz => H z (fvE_sound _ ((h z).symm.trans (fvE_complete _ hz)))⟩

theorem tcL_inst {n : Nat} (ih : ∀ e : Expr, sizeOf e < n → ∀ Γ,
      tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e)) :
    ∀ (es : List Expr), sizeOf es < n → ∀ Γ,
      tcL cs ss GT σ Γ es = tcL cs ss GT [] Γ (esubsts (instS σ) es)
  | [], _, _ => by simp only [esubsts, tcL]
  | e :: es, hs, Γ => by
    simp only [List.cons.sizeOf_spec] at hs
    simp only [esubsts, tcL, ih e (by omega) Γ, tcL_inst ih es (by omega) Γ]

theorem tcP_inst {n : Nat} (ih : ∀ e : Expr, sizeOf e < n → ∀ Γ,
      tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e)) :
    ∀ (es : List ExprPair), sizeOf es < n → ∀ Γ K V,
      tcP cs ss GT σ Γ K V es = tcP cs ss GT [] Γ K V (epsubst (instS σ) es)
  | [], _, _, _, _ => by simp only [epsubst, tcP]
  | .ExprPair a b :: es, hs, Γ, K, V => by
    simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
    simp only [epsubst, tcP, ih a (by omega) Γ, ih b (by omega) Γ, tcP_inst ih es (by omega) Γ]

/-- `tcE_inst`, by induction on a bound on the size of the expression. -/
theorem tcE_inst_s (hσ : ∀ x u, σ.lookup x = some u → erase u = u) : ∀ (n : Nat) (e : Expr),
    sizeOf e < n → ∀ Γ,
      tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e)
  | 0, _, h, _ => absurd h (by omega)
  | n + 1, e, hs, Γ => by
    have hX : ∀ a : Expr, sizeOf a < sizeOf e → ∀ Γ,
        tcE cs ss GT σ Γ a = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) a) :=
      fun a ha => tcE_inst_s hσ n a (by omega)
    have hL : ∀ es : List Expr, sizeOf es < sizeOf e → ∀ Γ,
        tcL cs ss GT σ Γ es = tcL cs ss GT [] Γ (esubsts (instS σ) es) := fun es he =>
      tcL_inst (n := n) (tcE_inst_s hσ n) es (by omega)
    have hP : ∀ es : List ExprPair, sizeOf es < sizeOf e → ∀ Γ K V,
        tcP cs ss GT σ Γ K V es = tcP cs ss GT [] Γ K V (epsubst (instS σ) es) := fun es he =>
      tcP_inst (n := n) (tcE_inst_s hσ n) es (by omega)
    have hC : ctxVars Γ (Inox.TypeSubst.esubst (instS σ) e) = ctxVars Γ e := fvE_all_inst hσ _ e
    have hV : ∀ a Γ, eqVars cs ss Γ (Inox.TypeSubst.esubst (instS σ) a) = eqVars cs ss Γ a :=
      fun a _ => fvE_all_inst hσ _ a
    have hT := esubst_inst (σ := σ)
    have hTs := esubsts_inst (σ := σ)
    cases e <;> simp only [Inox.TypeSubst.esubst] at hC ⊢ <;> simp only [tcE] <;>
      simp (disch := first | (simp; done) | (simp; omega)) only [hX, hL, hP, hC, hT, hTs,
        param_ids_psubst, param_types_psubst, isError_inst, hV]

/-- An expression type checks, with the types of `σ` for its type parameters, as it does with them
in their place. -/
theorem tcE_inst (hσ : ∀ x u, σ.lookup x = some u → erase u = u) (e : Expr) (Γ : List (Id × Ty)) :
    tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e) :=
  tcE_inst_s hσ _ e (Nat.lt_succ_self _) Γ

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

/-- The types of the parameters of `Θ`, in place of these parameters, are those that the type
environment binds them to. -/
theorem esubst_tysE {Θ : List (Id × Ty)} {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → Intended.resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {e : Expr}
    (hX : Inox.TypeSubst.esubst (outS (domS Θ)) e = e) :
    Inox.TypeSubst.esubst (instS (tysE tys)) e = Inox.TypeSubst.esubst (instS Θ) e := by
  refine (congr_all (X := domS Θ) (fun x hx => ?_) _).1 e (Nat.lt_succ_self _) hX
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hx
  have h := tyAgree_tysE tys x
  rw [hr x u hu, esubst_tp, he x u hu] at h
  simp only [instS, hu, Option.getD_some]
  cases hl : (tysE tys).lookup x with
  | none => rw [hl] at h; simpa [erase] using h.symm
  | some w => rw [hl] at h; simpa [tysE_erased tys x w hl] using h.symm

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
  have hT1 : tcE (pCs P) (pSs P) GT (tysE tys) Γ e = some U := by
    rw [tcE_inst (tysE_erased tys), esubst_tysE hr he hX]; exact hT
  exact (let_val hO hTW hGT (tyAgree_tysE tys) hT1 hT hL hl (ev_inst_clo hr he (ps := []) rfl hX vs1)
    (fun x hx => (by simpa only [occurs_free, occ_inst (σ := instS Θ) he] using hx))
    hbd hbd2 h).1 hv

end

end Inox.Joined
