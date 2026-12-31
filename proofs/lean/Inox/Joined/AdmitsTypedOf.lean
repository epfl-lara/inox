/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.EvalAdmitsOf
public import Inox.Joined.ProgLamsCheck
public import Inox.Joined.AdmitsLams
public import Inox.TypeOfSubst
public import Inox.DeclaredErase
import all Inox.Semantics

@[expose] public section

/-!
# The closures of listed or pure lambdas whose captured values are admissible are admitted

`admitsTyped_of`: an oracle that admits every closure that checks and lists the lambdas of the
program (`LamsListed`) admits the closures of lambdas that it lists, or whose bodies are pure
(`pure-expr`) with declared contexts, where the captured values are admissible at their types
and the bodies type check (`Oracle.AdmitsTyped`). The listed closures are admissible by
`admissible_of_listed`, the pure ones by `admissible_of_clo`, in the context of the free variables
of the lambda.
-/

namespace Inox.Joined

open Inox.Semantics

theorem free_of_body {ps : List Param} {b : Expr} {x : Id} (hx : occurs_free x b = true)
    (hn : ibVarTy ((param_ids ps).zip (erase_all (param_types ps))) x = none) :
    occurs_free x (.Lambda ps b) = true := by
  have := mem_id_of_zip_none (by rw [erase_all_len]; exact ids_len_param_types ps) hn
  simp only [occurs_free, this, Bool.not_false, hx, Bool.and_self, Bool.or_true]

/-- **An oracle that admits every closure that checks admits those of lambdas that it lists, or whose
bodies are pure, where they capture admissible values of their types.** -/
theorem admitsTyped_of {O : Oracle} {P : Program} {S : USig} (hO : O.SoundRest) (hTW : O.Answered)
    (hCh : O.AdmitsChecked P) (hOp : O.NoOpaque P)
    (hLL : LamsListed O P S) (hG : GenericWith P S) {lams : List (List Param × Expr × List Param)}
    (h : ∀ l ∈ lams, (∃ Δ, l.2.2 = lamFrees Δ l.1 l.2.1 ∧ (Δ, l.1, l.2.1) ∈ listedLams P S) ∨
      (pure_expr (pSs P) l.2.1 = true ∧ reads_declared (pSs P) l.1 l.2.1 = true ∧
        declared_params (pSs P) l.2.2 = true)) :
    O.AdmitsTyped P lams := by
  intro ps b ctx hm vs U hct hca hbt
  obtain ⟨GT, hGT, hb0⟩ := hbt
  have hD : DistinctEv O P := distinctEv_of_respecting hO hTW.respecting
  have hAdm := admitted_of_checked hCh
  have hAd := askChecked_of_admits hD hAdm
  have hE := askEv_of_admits hD hAdm hOp.ev
  let L : Expr := .Lambda ps b
  let Γ := ctxL (freeCtx L ctx)
  have hΓ : ∀ x, ibVarTy Γ x = if occurs_free x L then ctx_type ctx x else none := fun x => by
    rw [← ctx_type_eq, freeCtx_type]
  have hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) ++ Γ) b =
      some (erase U) := by
    rw [esubsts_nil, ← hb0, lamCtx]
    refine tcE_free_congr hO fun x hx => ?_
    rw [ibVarTy_append, ibVarTy_append]
    cases hp : ibVarTy ((param_ids ps).zip (erase_all (param_types ps))) x with
    | some T => rfl
    | none =>
      simp only [Option.none_or]
      rw [hΓ, ctx_type_eq]; simp only [free_of_body hx hp, ↓reduceIte, L]
  have hbd : CtxBound Γ vs L := fun x hx => by
    obtain ⟨T, w, h1, h2, -⟩ := hct x hx
    rw [hΓ]; simp only [hx, ↓reduceIte, h1]
    exact ⟨fun _ => ⟨w, h2⟩, fun _ => rfl⟩
  have hval : CtxVA (.admitted O P) P Γ vs := fun x T a hT ha => by
    rw [hΓ] at hT
    split at hT
    · rename_i hx
      obtain ⟨T', w, h1, h2, h3⟩ := hca x hx
      rw [h1] at hT; cases hT
      rw [h2] at ha; cases ha
      have := (admissible_iff_tcad hD hO hAd hE).1 h3
      rwa [erase_erase] at this
    · cases hT
  have hty : erase (Ty.FunctionType (param_types ps) U) = erase (Ty.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) (erase (erase U))) := by
    simp only [erase, esubsts_nil, erase_all_erase_all, erase_erase]
  refine hAdm _ _ _ _ ?_
  rw [Inox.QEquiv.admissible_erase hty]
  rcases h _ hm with ⟨Δ, hctx, hl⟩ | ⟨hp, hps, hcd⟩
  · dsimp only at hctx hl
    refine admissible_of_listed hO hD hGT hb tyAgree_nil hbd hval ((hLL ps b ctx).2 ⟨Δ, hctx, hl⟩)
      (by rw [hctx]; exact progLams_declared hG hl) rfl fun x => ?_
    rw [ctx_type_subst_ctx, hΓ]
    by_cases hx : occurs_free x L = true
    · simp only [hx, ↓reduceIte]
      rw [show (fun t => erase (subst_type (env_subst O []) t)) = erase from funext fun t => by
        simp only [env_subst, subst_type_esubst, ctxL, List.map_nil, esubst_nil, erase_erase]]
      simp only [show occurs_free x (.Lambda ps b) = true from hx, ↓reduceIte]
    · have hx' : occurs_free x (.Lambda ps b) = false := by simpa [L] using hx
      rw [hctx, lamFrees, freeCtx_type]
      simp only [hx', Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · dsimp only at hp hps hcd
    refine admissible_of_clo hD hO hGT hb tyAgree_nil hp hps hbd (fun x T hT _ => ?_) hval
    rw [hΓ] at hT
    by_cases hx : occurs_free x L = true
    · simp only [hx, ↓reduceIte] at hT
      exact declared_erase _ T (TypeOfSubst.declared_ctx_type hcd x T hT)
    · simp [hx] at hT

/-- Whether each lambda is one of those of the input, or has a pure body that reads declared
parameters, with a declared context. -/
def admitsTypedB (R : InputRead) (lams : List (List Param × Expr × List Param)) : Bool :=
  bodiesGeneric R && lams.all fun l =>
    entryIn l.1 l.2.1 l.2.2 ((progLamsC R).map lamEntry) ||
      (pure_expr (pSs R.program) l.2.1 && reads_declared (pSs R.program) l.1 l.2.1 &&
        declared_params (pSs R.program) l.2.2)

/-- **`admitsTyped_of`, checked.** -/
theorem admitsTyped_of_check {O : Oracle} {R : InputRead} {S : USig} (hO : O.SoundRest)
    (hTW : O.Answered) (hCh : O.AdmitsChecked R.program) (hOp : O.NoOpaque R.program) (hLL : LamsListed O R.program S) (hG : GenericWith R.program S)
    (hS : R.SigAgree S)
    {lams : List (List Param × Expr × List Param)} (h : admitsTypedB R lams = true) :
    O.AdmitsTyped R.program lams := by
  simp only [admitsTypedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hg, h⟩ := h
  refine admitsTyped_of hO hTW hCh hOp hLL hG fun l hl => ?_
  rcases h l hl with h | ⟨⟨h1, h2⟩, h3⟩
  · left
    obtain ⟨⟨Δ, qs, c⟩, hm, he⟩ := List.mem_map.1 (entryIn_mem h)
    simp only [lamEntry, LambdaEntry.LambdaEntry.injEq] at he
    obtain ⟨rfl, rfl, he⟩ := he
    exact ⟨Δ, he.symm, List.mem_append_left _ (progLamsC_eq hS hg ▸ hm)⟩
  · exact .inr ⟨h1, h2, h3⟩

end Inox.Joined
