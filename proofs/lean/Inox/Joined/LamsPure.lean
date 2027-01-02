/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.ExprEq
public import Inox.Joined.LamsMono
public import Inox.Joined.ScopedTyping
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
# The semantics admits the closures of pure lambdas

The semantics admits the closures that the evaluation of an expression makes (`LamsOk`), where the
bodies of its lambdas are pure expressions, name no type parameters, and capture variables of
declared types (`lamsPure`), if the oracle admits each closure that type checks.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.TypeSubst (unitS)

/-- The lambda names no type parameter. -/
def noTyLam (ps : List Param) (b : Expr) : Bool :=
  Inox.Input.exprEq (Inox.TypeSubst.esubst unitS (.Lambda ps b)) (.Lambda ps b)

theorem noTyLam_noTy {ps : List Param} {b : Expr} (h : noTyLam ps b = true) :
    Inox.TypeSubst.psubst unitS ps = ps ∧ Inox.TypeSubst.esubst unitS b = b := by
  have := Inox.Input.exprEq_eq h
  simpa only [Inox.TypeSubst.esubst, Expr.Lambda.injEq] using this

/-- The lambdas with a pure body and declared types of the variables that they capture and of the
parameters that the body reads, which name no type parameters, and the assumptions about values that evaluation
tells apart. -/
def pureParts (cs : List Constructor) (ss : List ADTSort) (nt : Bool) : Parts where
  call _ := true
  ctor _ := true
  prop := true
  asm := eqVars cs ss
  unint := true
  lam Γ ps b := pure_expr ss b && reads_declared ss ps b && (nt || noTyLam ps b) &&
    Γ.all fun p => !occurs_free p.1 (.Lambda ps b) || declared_type ss (erase p.2)

/-- The lambdas that the evaluation of `e` comes to are of `pureParts`. -/
def lamsPure (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (pureParts cs ss σ.isEmpty) (tcE cs ss GT σ) Γ e

/-- The lambdas of `pureParts` have pure bodies. -/
theorem pureParts_lam {cs : List Constructor} {ss : List ADTSort} {nt : Bool} {Γ : List (Id × Ty)} {ps : List Param}
    {b : Expr} (h : (pureParts cs ss nt).lam Γ ps b = true) : pure_expr ss b = true := by
  simp only [pureParts, Bool.and_eq_true] at h
  exact h.1.1.1

/-- An expression that type checks is of `lamsPure` with any instances that extend those of the type check. -/
theorem lamsPure_mono {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (hA : InstAgree GT GT') {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (h : lamsPure (pCs P) (pSs P) GT σ Γ e = true) :
    lamsPure (pCs P) (pSs P) GT' σ Γ e = true :=
  partsOk_of_lams_asms (fun _ => rfl) (fun _ => rfl) rfl rfl _ e (Nat.lt_succ_self _) Γ
    (fun _ _ _ hm => partsOk_lam (hm.back hA hT).1 h) fun Δ p hp => by
      rcases partsOk_asm (hp.back hA hT) h with h | ⟨Θ, ps, b, h, hb⟩
      · exact h
      · exact absurd (pureParts_lam h) (by simp [not_assumed_of_pure hb.assumed])

theorem mem_of_ibVarTy {x : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)}, ibVarTy Γ x = some T → (x, T) ∈ Γ
  | [], h => by simp [ibVarTy] at h
  | (y, U) :: Γ, h => by
    simp only [ibVarTy] at h
    split at h
    · next e => cases h; subst e; exact .head _
    · exact .tail _ (mem_of_ibVarTy h)

/-- The semantics admits the closures that the evaluation of an expression of `lamsPure` makes. -/
theorem lamsOk_of_pure {O : Oracle} {P : Program} (hO : O.SoundRest) (hR : DistinctEv O P)
    (hAd : AdmitsPure O P) (hE : AskEv (.admitted O P))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (h : lamsPure (pCs P) (pSs P) GT σ Γ e = true) : LamsOk (.admitted O P) P GT σ Γ e := by
  refine ⟨?_, fun Δ p hp _ => .inl ?_⟩
  rotate_left
  · rcases partsOk_asm hp h with h | ⟨Θ, ps, b, h, hb⟩
    · exact eqVarsE_of h
    · exact absurd (pureParts_lam h) (by simp [not_assumed_of_pure hb.assumed])
  obtain ⟨GT', hGT, hA⟩ := hGT
  intro Δ ps b hm U hb tys vs hag hT hbd hval
  replace hb := tcE_mono hA _ _ _ hb
  have hl := partsOk_lam hm h
  simp only [pureParts, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.isEmpty_iff] at hl
  obtain ⟨⟨⟨hp, hrd⟩, hcl⟩, hd⟩ := hl
  have hdecl : ∀ x T, ibVarTy Δ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true :=
    fun x T hT hx => (hd _ (mem_of_ibVarTy hT)).resolve_left (by simp [hx])
  rcases hcl with rfl | hcl
  · cases hT.1 rfl
    exact hAd.cloAsk hp
      (admissible_of_clo hR hO hGT hb tyAgree_nil hp hrd hbd hdecl hval)
  obtain ⟨hn1, hn2⟩ := noTyLam_noTy hcl
  have hps : ∀ σ : List (Id × Ty), erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) =
      erase_all (param_types ps) := fun σ => by
    rw [esubsts_noTy _ (dsubsts_param_types hn1), erase_all_map_erase]
  obtain ⟨GT2, hGT, -, hb⟩ := tcE_noTyParams hO hGT hag tyAgree_nil hn2 hb
  rw [hps σ, ← hps []] at hb
  rw [hps σ, ← hps []]
  refine (hAd.cloAsk hp ?_).imp (hE _ _ _ (Inox.TypeSubst.ev_tyfree_clo hn1 hn2 tys [] vs))
    (hE _ _ _ (Inox.TypeSubst.ev_tyfree_clo hn1 hn2 tys [] vs))
  exact admissible_of_clo hR hO hGT hb tyAgree_nil hp hrd hbd hdecl hval

/-- `lamsOk_of_pure`, where the oracle admits each closure that type checks. -/
theorem KeepsAdmitted.lamsOk_sub {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (h : lamsPure (pCs P) (pSs P) GT σ Γ e = true) : LamsOk (.admitted O P) P GT σ Γ e :=
  lamsOk_of_pure hO.toSoundRest KeepsAdmitted.distinct KeepsAdmitted.pure KeepsAdmitted.ev hGT h

theorem KeepsAdmitted.lamsOk {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (h : lamsPure (pCs P) (pSs P) GT σ Γ e = true) : LamsOk (.admitted O P) P GT σ Γ e :=
  lamsOk_sub hO hGT.sub h

end Inox.Joined
