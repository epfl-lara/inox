/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Theorem

/-!
# Lambda site extraction and extra intended-model rule recognizers

Extracts `LamSite` entries directly from `lamsOf r`, bridges `LamCodes`/`LamEnvOk`/`CodesFresh` to
`LamSites`/`SiteEnvOk`/`SiteTysOk`/`SiteVarsOk`/`KeepsConst` under `FunCodes.classes`, proves the
combined theorems `no_agreeing_model_of_rulesLLam` / `no_agreeing_model_of_rulesLEqLam`, and
provides computable intended-model recognizers and soundness theorems for uncovered `Dispatched`,
`SameLambda`, and `Witness` fact shapes (`dispatchedB`, `sameLambdaB`, `sameLambdaSitesB`,
`witnessB`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

section SiteExtraction

/-- Extracts `LamSite` records with `guard := .Boolean true` from `lamEnvs Γ env Lc`. -/
def sitesOfEqs (Γ : List (Id × Ty)) (env : Env) (Lc : List Equation) : List LamSite :=
  (lamEnvs Γ env Lc).map fun q => ⟨.Boolean true, q.2.1, q.2.2, q.1⟩

/-- Extracts `LamSite` records for the certificate's lambdas `lamsOf r`. -/
def sitesOfLams (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) : List LamSite :=
  sitesOfEqs Γ env (lamsOf r)

/-- Computable environment-free site list used for syntactic certificate checking (`lamI` is
invariant in `site.env`). -/
def sitesOfLams0 (Γ : List (Id × Ty)) (r : TermSteps) : List LamSite :=
  sitesOfLams Γ (.Env [] []) r

/-- Computable syntactic well-formedness check for lambda sites extracted from `lamsOf r`. -/
def lamSiteCheck (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Bool :=
  lamsCheck r D S Γ (lamsOf r) &&
  (sitesOfLams0 Γ r).all fun q =>
    decide (q.guard = .Boolean true) && (lamSigSplit q.eq).isSome

private theorem lamSigSplit_isSome_of_lamClosB {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {e : Equation} (h : lamClosB D S Γ e = true) :
    (lamSigSplit e).isSome = true := by
  unfold lamClosB at h
  unfold lamSigSplit
  split at h
  · next c C xs hp => rw [hp]; rfl
  · cases h

private theorem sitesOfEqs_ctx_ok (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (env : Env) :
    ∀ (Λ : List (Id × Ty)) (acc : List Binding) (Lc : List Equation),
      (lamCtxsFrom Γ Λ Lc).all (fun q => lamClosB D S q.2 q.1) = true →
      ((lamEnvsFrom Γ env Λ acc Lc).map (fun q => (⟨.Boolean true, q.2.1, q.2.2, q.1⟩ : LamSite))).all
        (fun q => decide (q.guard = .Boolean true) && (lamSigSplit q.eq).isSome) = true
  | _, _, [], _ => rfl
  | Λ, acc, e :: es, h => by
    simp only [lamCtxsFrom, List.all_cons, Bool.and_eq_true] at h
    simp only [lamEnvsFrom, List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, lamSigSplit_isSome_of_lamClosB h.1⟩, sitesOfEqs_ctx_ok D S Γ env _ _ es h.2⟩

theorem lamSiteCheck_self (r : TermSteps) :
    lamSiteCheck r (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = true := by
  have hall := lamsOf_all r
  have hcheck := hall
  simp only [lamsCheck, Bool.and_eq_true] at hall
  unfold lamSiteCheck
  rw [hcheck, Bool.true_and]
  exact sitesOfEqs_ctx_ok _ _ _ (.Env [] []) [] [] _ hall.1

private theorem list_any_congr₂ {α : Type _} {f g : α → Bool} :
    ∀ {xs ys : List α},
      List.Forall₂ (fun a b => f a = g b) xs ys → xs.any f = ys.any g
  | [], [], .nil => rfl
  | x :: xs, y :: ys, .cons hxy htl => by
    simp only [List.any_cons, hxy, list_any_congr₂ htl]

private theorem capTerm_nil (q : LamSite) (D : List Data) (z : Id) (T : Ty) :
    capTerm ⟨q, []⟩ D z T = .UConst (nm z) (trT D T) := rfl

private theorem sites_skeleton_for₂ {Γ : List (Id × Ty)} {env1 env2 : Env} :
    ∀ {Λ : List (Id × Ty)} {acc1 acc2 : List Binding} {Lc : List Equation},
      List.Forall₂ (fun a b : LamSite => a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq)
        ((lamEnvsFrom Γ env1 Λ acc1 Lc).map fun q => ⟨.Boolean true, q.2.1, q.2.2, q.1⟩)
        ((lamEnvsFrom Γ env2 Λ acc2 Lc).map fun q => ⟨.Boolean true, q.2.1, q.2.2, q.1⟩)
  | _, _, _, [] => .nil
  | _, _, _, _ :: _ => .cons ⟨rfl, rfl, rfl⟩ sites_skeleton_for₂

theorem lamI_sitesOfEqs_eq (r : TermSteps) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env1 env2 : Env) (Lc : List Equation) (t : Term) :
    lamI r D S (sitesOfEqs Γ env1 Lc) t = lamI r D S (sitesOfEqs Γ env2 Lc) t := by
  have hrel :
      List.Forall₂ (fun a b : LamSite => a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq)
        (sitesOfEqs Γ env1 Lc) (sitesOfEqs Γ env2 Lc) :=
    sites_skeleton_for₂
  have hunfold : lamUnfoldB r D S (sitesOfEqs Γ env1 Lc) t =
      lamUnfoldB r D S (sitesOfEqs Γ env2 Lc) t := by
    unfold lamUnfoldB lamUnfoldBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg, hc, heq⟩ => by
      simp [lamUnfoldSiteB, hg, hc, heq])
  have hfails : lamFailsB r D S (sitesOfEqs Γ env1 Lc) t =
      lamFailsB r D S (sitesOfEqs Γ env2 Lc) t := by
    unfold lamFailsB lamFailsBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg, hc, heq⟩ => by
      simp [lamFailsSiteB, hg, hc, heq])
  have hne : lamNeIntB r D (sitesOfEqs Γ env1 Lc) t =
      lamNeIntB r D (sitesOfEqs Γ env2 Lc) t := by
    unfold lamNeIntB lamNeIntBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    congr 1
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg1, _, heq1⟩ =>
      list_any_congr₂ (hrel.imp fun {c d} ⟨hg2, _, heq2⟩ => by
        simp [lamNeIntSiteB, hg1, hg2, heq1, heq2]))
  have heqExt : lamEqExtB r D (sitesOfEqs Γ env1 Lc) t =
      lamEqExtB r D (sitesOfEqs Γ env2 Lc) t := by
    unfold lamEqExtB lamEqExtCapB lamEqExtCapBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    simp only [List.any_map]
    exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg1, hc1, heq1⟩ =>
      list_any_congr₂ (hrel.imp fun {c d} ⟨hg2, hc2, heq2⟩ => by
        simp [lamEqExtCapSiteB, fvsAgreeIn, capTerm_nil, hg1, hg2, hc1, hc2, heq1, heq2]))
  have heqInt : lamEqIntB r D (sitesOfEqs Γ env1 Lc) t =
      lamEqIntB r D (sitesOfEqs Γ env2 Lc) t := by
    have hany : ∀ u1 u2 u3 u4,
        ((sitesOfEqs Γ env1 Lc).map (fun q => CapSite.mk q [])).any
          (fun c1 => ((sitesOfEqs Γ env1 Lc).map (fun q => CapSite.mk q [])).any fun c2 =>
            lamEqIntCapSiteB (pathsI r) D u1 u2 u3 u4 c1 c2) =
        ((sitesOfEqs Γ env2 Lc).map (fun q => CapSite.mk q [])).any
          (fun c1 => ((sitesOfEqs Γ env2 Lc).map (fun q => CapSite.mk q [])).any fun c2 =>
            lamEqIntCapSiteB (pathsI r) D u1 u2 u3 u4 c1 c2) := by
      intro u1 u2 u3 u4
      simp only [List.any_map]
      exact list_any_congr₂ (hrel.imp fun {a b} ⟨hg1, hc1, heq1⟩ =>
        list_any_congr₂ (hrel.imp fun {c d} ⟨hg2, hc2, heq2⟩ => by
          simp [lamEqIntCapSiteB, fvsAgreeIn, eqsFromCapturesIn, capTerm_nil,
            hg1, hg2, hc1, hc2, heq1, heq2]))
    unfold lamEqIntB lamEqIntCapB lamEqIntCapBP
    dsimp only
    simp only [hany]
  simp [lamI, hunfold, hfails, heqExt, heqInt, hne]

theorem lamI_sitesOfLams_eq (r : TermSteps) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (t : Term) :
    lamI r D S (sitesOfLams Γ env r) t = lamI r D S (sitesOfLams0 Γ r) t :=
  lamI_sitesOfEqs_eq r D S Γ env (.Env [] []) (lamsOf r) t

end SiteExtraction

section SiteBridges

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem lamSites_of_lamCodes {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} {M : SmtModel}
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    (hV : VarsOk D Γ env M) (hk : LamCodes D Γ env Lc M) :
    LamSites D S (sitesOfEqs Γ env Lc) M := by
  intro qs hqs _
  simp only [sitesOfEqs, List.mem_map] at hqs
  obtain ⟨q, hq, rfl⟩ := hqs
  exact (lamClos_of hq (hLc q hq) hV hk).1

theorem siteEnvOk_of_lamEnvOk {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation}
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1) :
    SiteEnvOk D (sitesOfEqs Γ env Lc) := by
  intro qs hqs
  simp only [sitesOfEqs, List.mem_map] at hqs
  obtain ⟨q, hq, rfl⟩ := hqs
  exact (hLc q hq).ty

theorem siteTysOk_of_lamEnvOk {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation}
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1) :
    SiteTysOk (sitesOfEqs Γ env Lc) := by
  intro qs1 hqs1 qs2 hqs2
  simp only [sitesOfEqs, List.mem_map] at hqs1 hqs2
  obtain ⟨q1, hq1, rfl⟩ := hqs1
  obtain ⟨q2, hq2, rfl⟩ := hqs2
  obtain ⟨tys1, vars1, vars1', henv1, hq1e⟩ := (hLc q1 hq1).tys
  obtain ⟨tys2, vars2, vars2', henv2, hq2e⟩ := (hLc q2 hq2).tys
  rw [henv1] at henv2
  cases henv2
  simp [hq1e, hq2e, env_types]

theorem siteVarsOk_of_lamCodes {Γ : List (Id × Ty)} {env : Env} {Lc : List Equation} {M : SmtModel}
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1)
    (hV : VarsOk D Γ env M) (hk : LamCodes D Γ env Lc M) :
    SiteVarsOk D (sitesOfEqs Γ env Lc) M := by
  intro qs hqs _
  simp only [sitesOfEqs, List.mem_map] at hqs
  obtain ⟨q, hq, rfl⟩ := hqs
  exact varsOk_lamEnv (hLc q hq) hV hk

theorem keepsConst_lamCodes {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (hcodes : CodesFresh D S Γ r (lamsOf r)) :
    ∀ st ∈ r.fresh, KeepsConst (LamCodes D Γ env (lamsOf r)) st.const :=
  keeps_codes hcodes

private theorem apart_var_ne {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps}
    (hapart : apart D S Γ r = true) {st : Step} (hst : st ∈ r.fresh)
    {s : native_String} {T : SmtType} (hc : __eo_to_smt st.const = .UConst s T)
    {x : Id} {X : Ty} (hx : Γ.lookup x = some X) :
    ¬ (nm x = s ∧ trT D X = T) := by
  have h := List.all_eq_true.mp hapart st hst
  simp only [hc, asConst, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨l₁, l₂, heq, _⟩ := List.lookup_eq_some_iff.mp hx
  exact h.2 (x, X) (by rw [heq]; simp)

private theorem codesFresh_var_ne {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {r : TermSteps} {Lc : List Equation} (hcodes : CodesFresh D S Γ r Lc)
    {st : Step} (hst : st ∈ r.fresh) {s : native_String} {T : SmtType}
    (hc : __eo_to_smt st.const = .UConst s T)
    {x : Id} {X : Ty} (hx : (codesOf Γ Lc).lookup x = some X) :
    ¬ (nm x = s ∧ trT D X = T) := by
  obtain ⟨l₁, l₂, heq, _⟩ := List.lookup_eq_some_iff.mp hx
  exact hcodes.apart (x, X) (by rw [heq]; simp) st hst s T hc

theorem keepsConst_lamSites {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {Lc : List Equation} (hapart : apart D S Γ r = true) (hcodes : CodesFresh D S Γ r Lc)
    (hLc : ∀ q ∈ lamEnvs Γ env Lc, LamEnvOk D S Γ env Lc q.2.1 q.2.2 q.1) :
    ∀ st ∈ r.fresh, KeepsConst (fun M =>
      LamSites D S (sitesOfEqs Γ env Lc) M ∧ SiteVarsOk D (sitesOfEqs Γ env Lc) M) st.const := by
  intro st hst s T hc M v ⟨hLS, hSV⟩
  refine ⟨?_, ?_⟩
  · intro qs hqs hguard
    have hguardM : __smtx_model_eval M qs.guard = SmtValue.Boolean true := by
      simp only [sitesOfEqs, List.mem_map] at hqs
      obtain ⟨q, _, rfl⟩ := hqs
      simp [__smtx_model_eval]
    have hL := hLS qs hqs hguardM
    simp only [sitesOfEqs, List.mem_map] at hqs
    obtain ⟨q, hq, rfl⟩ := hqs
    obtain ⟨c, C, xs, sig, hps, hs, happ, hsn, hsp, hsr, hnd, hfr, hty, hpe, hterm, hvals, hclo,
      hcM, hcΓ⟩ := hL
    have hne : ¬ (nm c = s ∧ trT D C = T) := by
      cases hΓ : Γ.lookup c with
      | some C' =>
        have h1 := (hLc q hq).sub c C' hΓ
        obtain ⟨rfl, _⟩ := hcΓ C' h1
        exact apart_var_ne hapart hst hc hΓ
      | none =>
        have hcode : codeOf Γ q.1 = some (c, C) := by
          unfold codeOf; rw [hps]; simp [hΓ]
        exact codesFresh_var_ne hcodes hst hc ((hLc q hq).own c C hcode).1
    refine ⟨c, C, xs, sig, hps, hs, happ, hsn, hsp, hsr, hnd, hfr, hty, hpe, hterm, hvals, hclo,
      ?_, hcΓ⟩
    rw [eval_uconst_setConst M v hne]
    exact hcM
  · intro qs hqs hguard
    have hguardM : __smtx_model_eval M qs.guard = SmtValue.Boolean true := by
      simp only [sitesOfEqs, List.mem_map] at hqs
      obtain ⟨q, _, rfl⟩ := hqs
      simp [__smtx_model_eval]
    have hV := hSV qs hqs hguardM
    simp only [sitesOfEqs, List.mem_map] at hqs
    obtain ⟨q, hq, rfl⟩ := hqs
    intro x X hx w hw
    have hne : ¬ (nm x = s ∧ trT D X = T) := by
      cases hΓ : Γ.lookup x with
      | some X' =>
        have h1 := (hLc q hq).sub x X' hΓ
        rw [hx] at h1
        cases h1
        exact apart_var_ne hapart hst hc hΓ
      | none =>
        exact codesFresh_var_ne hcodes hst hc ((hLc q hq).codes x X hx hΓ).1
    rw [eval_uconst_setConst M v hne]
    exact hV x X hx w hw

end SiteBridges

/-! ## General helper lemmas for extra intended-model rules -/

section ExtraHelpers

private theorem factsHoldExcept_of_cov' {Good1 Good2 : SmtModel → Prop}
    (himpl : ∀ M, Good1 M → Good2 M)
    {cov1 cov2 : Term → Bool} {base : List Term}
    (hcov : ∀ t assums, base ⊆ assums → cov2 t = true → cov1 t = true ∨ Holds Good1 assums t) :
    ∀ {assums facts : List Term}, base ⊆ assums →
      FactsHoldExcept Good2 cov2 assums facts →
      FactsHoldExcept Good1 cov1 assums facts
  | _, [], _, _ => trivial
  | assums, t :: ts, hsub, h => by
    obtain ⟨ht, hts⟩ := h
    refine ⟨?_, factsHoldExcept_of_cov' himpl hcov (List.Subset.trans hsub (fun _ h => List.mem_append_left _ h)) hts⟩
    rcases ht with h2 | hhold
    · exact hcov t assums hsub h2
    · exact .inr fun M hM hsat => hhold M (himpl M hM) hsat

/-- Flattens a disjunction `.or` (with `.Boolean false` empty) into its disjuncts. -/
def disjuncts : SmtTerm → List SmtTerm
  | .or a b => disjuncts a ++ disjuncts b
  | .Boolean false => []
  | t => [t]

private theorem disjuncts_ne {t : SmtTerm}
    (hor : ∀ a b, t ≠ .or a b) (hfalse : t ≠ .Boolean false) :
    disjuncts t = [t] := by
  unfold disjuncts
  split
  · exact absurd rfl (hor _ _)
  · exact absurd rfl hfalse
  · rfl

private theorem typeof_or_bool {a b : SmtTerm}
    (ht : __smtx_typeof (.or a b) = SmtType.Bool) :
    __smtx_typeof a = SmtType.Bool ∧ __smtx_typeof b = SmtType.Bool := by
  by_cases ha : __smtx_typeof a = SmtType.Bool <;>
    by_cases hb : __smtx_typeof b = SmtType.Bool <;>
    simp [__smtx_typeof, ha, hb, native_Teq, native_ite] at ht ⊢

theorem typeof_disjuncts : ∀ {t : SmtTerm}, __smtx_typeof t = SmtType.Bool →
    ∀ d ∈ disjuncts t, __smtx_typeof d = SmtType.Bool := by
  intro t ht d hd
  by_cases hor : ∃ a b, t = .or a b
  · obtain ⟨a, b, rfl⟩ := hor
    simp only [disjuncts, List.mem_append] at hd
    obtain ⟨ha, hb⟩ := typeof_or_bool ht
    rcases hd with hd | hd
    · exact typeof_disjuncts ha d hd
    · exact typeof_disjuncts hb d hd
  · by_cases hfalse : t = .Boolean false
    · subst hfalse
      simp [disjuncts] at hd
    · rw [disjuncts_ne (fun a b h => hor ⟨a, b, h⟩) hfalse] at hd
      simp only [List.mem_singleton] at hd
      subst hd
      exact ht
termination_by t => sizeOf t

theorem eval_of_disjuncts {M : SmtModel} : ∀ {t : SmtTerm},
    __smtx_model_eval M t = SmtValue.Boolean true →
    ∃ d ∈ disjuncts t, __smtx_model_eval M d = SmtValue.Boolean true := by
  intro t h
  by_cases hor : ∃ a b, t = .or a b
  · obtain ⟨a, b, rfl⟩ := hor
    simp only [__smtx_model_eval, __smtx_model_eval_or] at h
    cases ha : __smtx_model_eval M a <;> rw [ha] at h <;>
      cases hb : __smtx_model_eval M b <;> rw [hb] at h <;>
      simp at h
    rename_i ba bb
    cases ba <;> cases bb <;> simp [native_or] at h
    · obtain ⟨d, hd, hde⟩ := eval_of_disjuncts hb
      exact ⟨d, by simp [disjuncts, hd], hde⟩
    · obtain ⟨d, hd, hde⟩ := eval_of_disjuncts ha
      exact ⟨d, by simp [disjuncts, hd], hde⟩
    · obtain ⟨d, hd, hde⟩ := eval_of_disjuncts ha
      exact ⟨d, by simp [disjuncts, hd], hde⟩
  · by_cases hfalse : t = .Boolean false
    · subst hfalse
      simp [__smtx_model_eval] at h
    · exact ⟨t, by rw [disjuncts_ne (fun a b h => hor ⟨a, b, h⟩) hfalse]; simp, h⟩
termination_by t => sizeOf t

theorem disjuncts_eval (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) :
    ∀ {t : SmtTerm}, __smtx_typeof t = SmtType.Bool →
      (∃ d ∈ disjuncts t, __smtx_model_eval M d = SmtValue.Boolean true) →
      __smtx_model_eval M t = SmtValue.Boolean true := by
  intro t ht ⟨d, hd, hde⟩
  by_cases hor : ∃ a b, t = .or a b
  · obtain ⟨a, b, rfl⟩ := hor
    simp only [disjuncts, List.mem_append] at hd
    obtain ⟨ha, hb⟩ := typeof_or_bool ht
    obtain ⟨va, hva⟩ := eval_bool hty hwf ha
    obtain ⟨vb, hvb⟩ := eval_bool hty hwf hb
    rcases hd with hda | hdb
    · have iha := disjuncts_eval hty hwf ha ⟨d, hda, hde⟩
      rw [hva] at iha
      cases iha
      cases vb <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_or, native_or]
    · have ihb := disjuncts_eval hty hwf hb ⟨d, hdb, hde⟩
      rw [hvb] at ihb
      cases ihb
      cases va <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_or, native_or]
  · by_cases hfalse : t = .Boolean false
    · subst hfalse
      simp [disjuncts] at hd
    · rw [disjuncts_ne (fun a b h => hor ⟨a, b, h⟩) hfalse] at hd
      simp only [List.mem_singleton] at hd
      subst hd
      exact hde
termination_by t => sizeOf t

private theorem eval_ne_regLan (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm} (hn : __smtx_typeof t ≠ SmtType.None) (hr : __smtx_typeof t ≠ SmtType.RegLan) :
    ∀ r, __smtx_model_eval M t ≠ .RegLan r := by
  intro r h
  have ht := (hty.1 M t hwf hn).1
  rw [h] at ht
  exact hr (by simpa [__smtx_typeof_value] using ht.symm)

private theorem eval_imp_of' (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hbool : __smtx_typeof (.imp p q) = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  have ⟨hp, hq⟩ := typeof_imp_bool hbool
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
  cases bp
  · obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bq <;> simp [__smtx_model_eval, hbp, hbq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, SmtEval.native_not, SmtEval.native_or]
  · rw [__smtx_model_eval, hpq hbp]
    exact eval_imp_true hty hwf hp

section ExtraHelpersK
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

private theorem kSound_under_prem' (hty : LogosTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {p : Paths}
    {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {q : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true) :
    KSound M (p.under q) :=
  kSound_under hty hctx.wf
    (kSound_append (kSound_closeK hctx.close (p.defs.length + p.ones.length) (lits_sound q true hq))
      hctx.known)

end ExtraHelpersK

private theorem eval_eq_of_termEqIn_left' {M : SmtModel} {K : List (SmtTerm × Bool)}
    (hK : KSound M K) {a b : SmtTerm} (h : termEqIn K a b = true)
    (hne : ∀ r, __smtx_model_eval M b ≠ .RegLan r) :
    __smtx_model_eval M a = __smtx_model_eval M b := by
  simp only [termEqIn, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (rfl | hmem) | hmem
  · rfl
  · exact eval_eq_true_eq (hK _ hmem) hne
  · exact (eval_eq_true_eq (hK _ hmem) (fun r hr => by
      have heq : __smtx_model_eval M (.eq b a) = SmtValue.Boolean true := hK _ hmem
      simp only [__smtx_model_eval, hr] at heq
      cases hb : __smtx_model_eval M b <;> simp [hb, __smtx_model_eval_eq] at heq
      all_goals first
        | exact hne _ hb
        | (unfold native_veq at heq; simp at heq))).symm

private theorem eval_not_true_iff {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M (.not a) = SmtValue.Boolean true) :
    __smtx_model_eval M a = SmtValue.Boolean false := by
  change __smtx_model_eval_not (__smtx_model_eval M a) = SmtValue.Boolean true at h
  cases ha : __smtx_model_eval M a <;> simp [ha, __smtx_model_eval_not, native_not] at h ⊢
  rename_i b
  cases b <;> simp at h ⊢

private theorem eval_not_of_false {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M a = SmtValue.Boolean false) :
    __smtx_model_eval M (.not a) = SmtValue.Boolean true := by
  change __smtx_model_eval_not (__smtx_model_eval M a) = SmtValue.Boolean true
  rw [h]
  rfl

private theorem eval_eq_of_not_eq {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.not (.eq a b)) = SmtValue.Boolean true) :
    __smtx_model_eval M (.eq a b) = SmtValue.Boolean false :=
  eval_not_true_iff h

private theorem eval_eq_comm (u v : SmtValue) :
    __smtx_model_eval_eq u v = __smtx_model_eval_eq v u := by
  by_cases hr : ∃ r1 r2, u = .RegLan r1 ∧ v = .RegLan r2
  · obtain ⟨r1, r2, rfl, rfl⟩ := hr
    simp only [__smtx_model_eval_eq]
    split <;> split
    · rfl
    · next h1 h2 => exact False.elim (h2 fun s hs => (h1 s hs).symm)
    · next h1 h2 => exact False.elim (h1 fun s hs => (h2 s hs).symm)
    · rfl
  · cases u <;> cases v
    all_goals first
      | exact False.elim (hr ⟨_, _, rfl, rfl⟩)
      | (unfold __smtx_model_eval_eq; simp only [native_veq, eq_comm])

private theorem eval_eq_symm_false {M : SmtModel} {a b a' b' : SmtTerm}
    (h : __smtx_model_eval M (.not (.eq a b)) = SmtValue.Boolean true)
    (ha : __smtx_model_eval M a' = __smtx_model_eval M a)
    (hb : __smtx_model_eval M b' = __smtx_model_eval M b) :
    __smtx_model_eval M (.not (.eq a' b')) = SmtValue.Boolean true := by
  have hf := eval_eq_of_not_eq h
  apply eval_not_of_false
  change __smtx_model_eval_eq (__smtx_model_eval M a') (__smtx_model_eval M b') = SmtValue.Boolean false
  rw [ha, hb]
  exact hf

private theorem eval_eq_swap_false {M : SmtModel} {a b a' b' : SmtTerm}
    (h : __smtx_model_eval M (.not (.eq a b)) = SmtValue.Boolean true)
    (ha : __smtx_model_eval M a' = __smtx_model_eval M b)
    (hb : __smtx_model_eval M b' = __smtx_model_eval M a) :
    __smtx_model_eval M (.not (.eq a' b')) = SmtValue.Boolean true := by
  have hf := eval_eq_of_not_eq h
  apply eval_not_of_false
  change __smtx_model_eval_eq (__smtx_model_eval M a') (__smtx_model_eval M b') = SmtValue.Boolean false
  rw [ha, hb, eval_eq_comm]
  exact hf

end ExtraHelpers

/-! ## Computable intended-model recognizers for Dispatched, SameLambda, and Witness -/

section ExtraRecognizers

/-- Checks that `t` has a known, non-`RegLan` SMT sort. -/
def nonRegTerm (t : SmtTerm) : Bool :=
  !decide (__smtx_typeof t = SmtType.None) && !decide (__smtx_typeof t = SmtType.RegLan)

mutual
/-- Propagates Boolean truth under `(r, K, prem)` across Boolean connectives, `r.base`,
and step definitions/roots/guards (`Only` of `defineGuarded`), with fuel `n`. -/
def dispatchedTrueIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    decide (__smtx_typeof u = SmtType.Bool) &&
    (termTrueIn K prem u ||
      r.base.any (fun b => decide (__eo_to_smt b = u)) ||
      (match u with
       | .not a => dispatchedFalseIn r K prem n a
       | .or a b => dispatchedTrueIn r K prem n a || dispatchedTrueIn r K prem n b
       | .and a b => dispatchedTrueIn r K prem n a && dispatchedTrueIn r K prem n b
       | .imp a b => dispatchedFalseIn r K prem n a || dispatchedTrueIn r K prem n b
       | .eq a b => sameTermVia r K prem [] [] n a b
       | _ => false) ||
      r.fresh.any fun st =>
        match st with
        | .root c => decide (__eo_to_smt c = u)
        | .define c rhs =>
          decide (__eo_to_smt c = u) && dispatchedTrueIn r K prem n (__eo_to_smt rhs)
        | .defineGuarded c g rhs =>
          let g' := __eo_to_smt g
          let rhs' := __eo_to_smt rhs
          decide (__eo_to_smt c = u) &&
            decide (__smtx_typeof g' = SmtType.Bool) &&
            (dispatchedFalseIn r K prem n g' ||
              dispatchedTrueIn r K prem n rhs' ||
              dispatchedTrueIn r ((g', true) :: K) prem n rhs')
        | .defineGuardedR c g rhs =>
          decide (__eo_to_smt c = u) &&
            dispatchedTrueIn r K prem n (__eo_to_smt g) &&
            dispatchedTrueIn r K prem n (__eo_to_smt rhs)
        | .enables c bs =>
          decide (__eo_to_smt c = u) &&
            bs.any fun b => dispatchedTrueIn r K prem n (__eo_to_smt b)
        | _ => false)

/-- Propagates Boolean falsehood under `(r, K, prem)`, with fuel `n`. -/
def dispatchedFalseIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) :
    Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, u =>
    decide (__smtx_typeof u = SmtType.Bool) &&
    (decide (u = .Boolean false) ||
      K.contains (u, false) ||
      termTrueIn K prem (.not u) ||
      (match u with
       | .not a => dispatchedTrueIn r K prem n a
       | .and a b => dispatchedFalseIn r K prem n a || dispatchedFalseIn r K prem n b
       | .or a b => dispatchedFalseIn r K prem n a && dispatchedFalseIn r K prem n b
       | .imp a b => dispatchedTrueIn r K prem n a && dispatchedFalseIn r K prem n b
       | _ => false) ||
      r.fresh.any fun st =>
        match st with
        | .define c rhs =>
          decide (__eo_to_smt c = u) && dispatchedFalseIn r K prem n (__eo_to_smt rhs)
        | .defineGuarded c g rhs =>
          decide (__eo_to_smt c = u) &&
            dispatchedTrueIn r K prem n (__eo_to_smt g) &&
            dispatchedFalseIn r K prem n (__eo_to_smt rhs)
        | .defineGuardedR c g rhs =>
          decide (__eo_to_smt c = u) &&
            dispatchedTrueIn r K prem n (__eo_to_smt g) &&
            dispatchedFalseIn r K prem n (__eo_to_smt rhs)
        | _ => false)

/-- Checks equality of non-`RegLan` terms `a` and `b` via `K`, `r.base`, and `r.fresh`
definitions (`define`, `defineGuarded`, `defineGuardedR`), with fuel `n`. The search rewrites `a`
and `b` by the definitions, and never back to the terms it rewrote them from (`sa`, `sb`): without
this, it goes back and forth along a definition until it runs out of fuel, and the searches that
fail take time exponential in the fuel. The guard of a guarded definition is only checked where the
definition rewrites `a` or `b`. -/
def sameTermVia (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm)
    (sa sb : List SmtTerm) : Nat → SmtTerm → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    nonRegTerm a && nonRegTerm b && decide (__smtx_typeof a = __smtx_typeof b) &&
    (termEqIn K a b ||
      r.base.any (fun t => match __eo_to_smt t with
        | .eq x y => decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
        | _ => false) ||
      r.fresh.any fun st =>
        match st with
        | .define c rhs =>
          let c' := __eo_to_smt c
          let rhs' := __eo_to_smt rhs
          nonRegTerm c' && nonRegTerm rhs' &&
          ((decide (c' = a) && !sa.contains rhs' && sameTermVia r K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && !sa.contains c' && sameTermVia r K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && !sb.contains rhs' && sameTermVia r K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && !sb.contains c' && sameTermVia r K prem sa (b :: sb) n a c'))
        | .defineGuarded c g rhs =>
          let c' := __eo_to_smt c
          let rhs' := __eo_to_smt rhs
          nonRegTerm c' && nonRegTerm rhs' &&
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          dispatchedTrueIn r K prem n (__eo_to_smt g) &&
          ((decide (c' = a) && !sa.contains rhs' && sameTermVia r K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && !sa.contains c' && sameTermVia r K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && !sb.contains rhs' && sameTermVia r K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && !sb.contains c' && sameTermVia r K prem sa (b :: sb) n a c'))
        | .defineGuardedR c g rhs =>
          let c' := __eo_to_smt c
          let rhs' := __eo_to_smt rhs
          nonRegTerm c' && nonRegTerm rhs' &&
          (decide (c' = a) || decide (rhs' = a) || decide (c' = b) || decide (rhs' = b)) &&
          dispatchedTrueIn r K prem n (__eo_to_smt g) &&
          ((decide (c' = a) && !sa.contains rhs' && sameTermVia r K prem (a :: sa) sb n rhs' b) ||
           (decide (rhs' = a) && !sa.contains c' && sameTermVia r K prem (a :: sa) sb n c' b) ||
           (decide (c' = b) && !sb.contains rhs' && sameTermVia r K prem sa (b :: sb) n a rhs') ||
           (decide (rhs' = b) && !sb.contains c' && sameTermVia r K prem sa (b :: sb) n a c'))
        | _ => false)
end

/-- `sameTermVia` from `a` and `b`, which it has not rewritten yet. -/
def sameTermIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (n : Nat)
    (a b : SmtTerm) : Bool :=
  sameTermVia r K prem [] [] n a b

/-- Extracts `(a, b)` when a literal entry encodes `a ≠ b` (either `(.not (.eq a b), true)` or `(.eq a b, false)`). -/
def asNeqLit? : SmtTerm × Bool → Option (SmtTerm × SmtTerm)
  | (t, true) => match asNot t with | some e => asEq e | none => none
  | (t, false) => asEq t

/-- Checks that `K`, `prem`, and `r` entail a contradiction (`False`). -/
def contraIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat) : Bool :=
  termTrueIn K prem (.Boolean false) ||
  dispatchedFalseIn r K prem fuel prem ||
  K.any (fun p =>
    (p.2 && dispatchedFalseIn r K prem fuel p.1) ||
    (!p.2 && dispatchedTrueIn r K prem fuel p.1) ||
    match asNeqLit? p with
    | some (x, y) => sameTermIn r K prem fuel x y
    | none => false) ||
  r.base.any (fun b => dispatchedFalseIn r K prem fuel (__eo_to_smt b))

/-- Recognizes `Dispatched` facts `(=> (not rest) (not b))` whose `rest` holds or `b` fails under
`(pathsI r).under (.not rest)` and `r`'s steps/roots. -/
def dispatchedB (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asNot prem, asNot conc with
    | some rest, some b =>
      let K := (pathsI r).under prem
      let fuel := r.fresh.length + 4
      dispatchedTrueIn r K prem fuel rest ||
      dispatchedFalseIn r K prem fuel b ||
      contraIn r K prem fuel
    | _, _ => false
  | none => false

/-- Recognizes `SameLambda` facts `(=> prem (= lhs rhs))` (or `(= lhs rhs)`) where `lhs = rhs`
follows from `(pathsI r).under prem` and `r`'s `define`/`defineGuarded`/`defineGuardedR` steps. -/
def sameLambdaB (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      let K := (pathsI r).under prem
      let fuel := r.fresh.length + 4
      contraIn r K prem fuel || sameTermIn r K prem fuel lhs rhs
    | none => false
  | none =>
    match asEq φ with
    | some (lhs, rhs) =>
      let prem := SmtTerm.Boolean true
      let K := (pathsI r).under prem
      let fuel := r.fresh.length + 4
      contraIn r K prem fuel || sameTermIn r K prem fuel lhs rhs
    | none => false

/-- Equates `u1` and `u2` either by `sameTermIn` or extensional `LambdaEquality` at `sites`. -/
def sameTermOrLamIn (r : TermSteps) (D : List Data) (sites : List LamSite)
    (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat) (u1 u2 : SmtTerm) : Bool :=
  sameTermIn r K prem fuel u1 u2 ||
  sites.any fun q1 => sites.any fun q2 =>
    let c1 : CapSite := ⟨q1, []⟩
    let c2 : CapSite := ⟨q2, []⟩
    lamEqExtCapSiteB (pathsI r) D prem u1 u2 c1 c2 ||
    lamEqExtCapSiteB (pathsI r) D prem u2 u1 c1 c2

/-- Core check for `sameLambdaSitesB` on equality `(= lhs rhs)` under `(r, D, sites, prem)`. -/
def sameLambdaSitesCore (r : TermSteps) (D : List Data) (sites : List LamSite)
    (prem lhs rhs : SmtTerm) : Bool :=
  let K := (pathsI r).under prem
  let fuel := r.fresh.length + 4
  contraIn r K prem fuel ||
  (nonRegTerm lhs && nonRegTerm rhs &&
    (sameTermOrLamIn r D sites K prem fuel lhs rhs ||
     r.fresh.any fun st =>
      let checkRep (c rhs0 : Term) (g0 : Option Term) : Bool :=
        let gOk := match g0 with
          | some g => dispatchedTrueIn r K prem fuel (__eo_to_smt g)
          | none => true
        let c' := __eo_to_smt c
        let r' := __eo_to_smt rhs0
        nonRegTerm c' && nonRegTerm r' && gOk &&
        ((sameTermIn r K prem fuel rhs c' && sameTermOrLamIn r D sites K prem fuel lhs r') ||
         (sameTermIn r K prem fuel lhs c' && sameTermOrLamIn r D sites K prem fuel rhs r'))
      match st with
      | .define c rhs0 => checkRep c rhs0 none
      | .defineGuarded c g rhs0 => checkRep c rhs0 (some g)
      | .defineGuardedR c g rhs0 => checkRep c rhs0 (some g)
      | _ => false))

/-- Recognizes `SameLambda` facts `(=> prem (= lhs rhs))` (or `(= lhs rhs)`) including when two
lambdas at `sites` with the same body and captured variables are equated via a shared
`SameLambda` representative (`defineGuardedR`). -/
def sameLambdaSitesB (r : TermSteps) (D : List Data) (sites : List LamSite) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) => sameLambdaSitesCore r D sites prem lhs rhs
    | none => false
  | none =>
    match asEq φ with
    | some (lhs, rhs) => sameLambdaSitesCore r D sites (.Boolean true) lhs rhs
    | none => false

/-- Checks `(not (= x y))` against `K`, `prem`, and `r`, modulo equality symmetry and `sameTermIn`. -/
def sameNeqIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (x y : SmtTerm) : Bool :=
  dispatchedTrueIn r K prem fuel (.not (.eq x y)) ||
  dispatchedTrueIn r K prem fuel (.not (.eq y x)) ||
  (K.any (fun p => match asNeqLit? p with
    | some (a, b) =>
      (sameTermIn r K prem fuel x a && sameTermIn r K prem fuel y b) ||
      (sameTermIn r K prem fuel x b && sameTermIn r K prem fuel y a)
    | none => false)) ||
  (conjuncts prem).any fun q => match asNeqLit? (q, true) with
    | some (a, b) =>
      (sameTermIn r K prem fuel x a && sameTermIn r K prem fuel y b) ||
      (sameTermIn r K prem fuel x b && sameTermIn r K prem fuel y a)
    | none => false

/-- Checks a Boolean literal/term `q` under `(r, K, prem)`, including normalized `=` and `≠`. -/
def boolFromTermIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (q : SmtTerm) : Bool :=
  dispatchedTrueIn r K prem fuel q ||
  (match asEq q with
   | some (x, y) => sameTermIn r K prem fuel x y
   | none => false) ||
  (match asNeqLit? (q, true) with
   | some (x, y) => decide (__smtx_typeof q = SmtType.Bool) && sameNeqIn r K prem fuel x y
   | none => false)

/-- Checks that every disjunct of `wcConc` entails `concl` (modulo `or`/`and`/equality symmetry)
under `(r, K, prem)`. -/
def witConcEntailsIn (r : TermSteps) (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat)
    (wcConc concl : SmtTerm) : Bool :=
  decide (__smtx_typeof concl = SmtType.Bool) &&
  (disjuncts wcConc).all fun d1 =>
    let Kd := (conjuncts d1).map (·, true) ++ K
    dispatchedTrueIn r Kd prem fuel concl ||
    contraIn r Kd prem fuel ||
    (disjuncts concl).any fun d2 =>
      (conjuncts d2).all fun c2 => boolFromTermIn r Kd prem fuel c2

/-- Recognizes `Witness` facts implied by `witClausesV r (dataOf r) (sigsR r) Γ true` under
`(pathsI r)` and `r.fresh` (allowing normalized `or`/`and`, swapped equalities, and
step-defined symbols). -/
def witnessB (r : TermSteps) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  let (prem, concl) := match asImp φ with
    | some pc => pc
    | none => (SmtTerm.Boolean true, φ)
  let K := (pathsI r).under prem
  let fuel := r.fresh.length + 4
  contraIn r K prem fuel ||
  dispatchedTrueIn r K prem fuel concl ||
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  (witClausesV r D S Γ true).any fun wc =>
    match asImp wc with
    | some (wcPrem, wcConc) =>
      decide (__smtx_typeof wcPrem = SmtType.Bool) &&
      (conjuncts wcPrem).all (boolFromTermIn r K prem fuel) &&
      witConcEntailsIn r K prem fuel wcConc concl
    | none => witConcEntailsIn r K prem fuel wc concl

/-- Combined computable recognizer for the extra intended-model rules (`Dispatched`, `SameLambda`,
`Witness`) without requiring `sites`. -/
def extraRulesB (r : TermSteps) (t : Term) : Bool :=
  dispatchedB r t || sameLambdaB r t || witnessB r t

/-- Combined computable recognizer for extra intended-model rules plus site-aware `SameLambda`. -/
def extraRulesSitesB (r : TermSteps) (D : List Data) (sites : List LamSite) (t : Term) : Bool :=
  dispatchedB r t || sameLambdaSitesB r D sites t || witnessB r t

end ExtraRecognizers

/-! ## Soundness of the extra intended-model recognizers -/

section ExtraSoundness

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem eval_ne_regLan' (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm} (h : nonRegTerm t = true) :
    ∀ r, __smtx_model_eval M t ≠ .RegLan r := by
  simp only [nonRegTerm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact eval_ne_regLan hty hwf h.1 h.2

private theorem eval_ne_regLan'' (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {t : SmtTerm}
    (h : (!decide (__smtx_typeof t = SmtType.None)) = true ∧
      (!decide (__smtx_typeof t = SmtType.RegLan)) = true) :
    ∀ r, __smtx_model_eval M t ≠ .RegLan r := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact eval_ne_regLan hty hwf h.1 h.2

private theorem asNeqLit?_eq {M : SmtModel} {p : SmtTerm × Bool} {a b : SmtTerm}
    (h : asNeqLit? p = some (a, b))
    (hp : __smtx_model_eval M p.1 = SmtValue.Boolean p.2) :
    __smtx_model_eval M (.not (.eq a b)) = SmtValue.Boolean true := by
  rcases p with ⟨t, bk⟩
  cases bk
  · simp only [asNeqLit?] at h
    rw [← asEq_eq h]
    exact eval_not_of_false hp
  · simp only [asNeqLit?] at h
    cases hn : asNot t with
    | none => simp [hn] at h
    | some e =>
      simp only [hn] at h
      rw [← asEq_eq h, ← asNot_eq hn]
      exact hp

private theorem step_define_eval {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {c rhs : Term} (hst : Step.define c rhs ∈ r.fresh) :
    __smtx_model_eval M (.eq (__eo_to_smt c) (__eo_to_smt rhs)) = SmtValue.Boolean true :=
  hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))

private theorem step_defineGuarded_eval {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {c g rhs : Term} (hst : Step.defineGuarded c g rhs ∈ r.fresh) :
    __smtx_model_eval M (.imp (__eo_to_smt g) (.eq (__eo_to_smt c) (__eo_to_smt rhs))) =
      SmtValue.Boolean true :=
  hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))

private theorem step_defineGuardedR_eval {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {c g rhs : Term} (hst : Step.defineGuardedR c g rhs ∈ r.fresh) :
    __smtx_model_eval M (.imp (__eo_to_smt g) (.eq (__eo_to_smt rhs) (__eo_to_smt c))) =
      SmtValue.Boolean true :=
  hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))

private theorem step_enables_eval {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {c : Term} {bs : List Term} (hst : Step.enables c bs ∈ r.fresh)
    {b : Term} (hb : b ∈ bs) :
    __smtx_model_eval M (.imp (__eo_to_smt b) (__eo_to_smt c)) = SmtValue.Boolean true :=
  hsat.2 _ (hsub (clause_mem_extend hst (List.mem_map_of_mem hb)))

private theorem step_root_eval {r : TermSteps} {M : SmtModel} {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {c : Term} (hst : Step.root c ∈ r.fresh) :
    __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true :=
  hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))

private theorem step_defineGuarded_only {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {c g rhs : Term} (hst : Step.defineGuarded c g rhs ∈ r.fresh)
    (hc : __smtx_typeof (__eo_to_smt c) = SmtType.Bool)
    (hg : __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean false) :
    __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true := by
  have ho := hM.2 _ hst
  simp only [SemOnly, Step.Only] at ho
  exact ho hc hg

private theorem dispatched_same_mutual_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true) :
    ∀ n K, KSound M K →
      (∀ u, dispatchedTrueIn r K prem n u = true → __smtx_model_eval M u = SmtValue.Boolean true) ∧
      (∀ u, dispatchedFalseIn r K prem n u = true → __smtx_model_eval M u = SmtValue.Boolean false) ∧
      (∀ sa sb a b, sameTermVia r K prem sa sb n a b = true →
        __smtx_model_eval M a = __smtx_model_eval M b ∧
        (∀ reg, __smtx_model_eval M a ≠ .RegLan reg) ∧
        (∀ reg, __smtx_model_eval M b ≠ .RegLan reg))
  | 0, K, _ =>
    ⟨fun _ h => by simp [dispatchedTrueIn] at h,
     fun _ h => by simp [dispatchedFalseIn] at h,
     fun _ _ _ _ h => by simp [sameTermVia] at h⟩
  | n + 1, K, hK => by
    have ih := fun K' hK' => dispatched_same_mutual_sound hty hM hsub hsat hprem n K' hK'
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [dispatchedTrueIn, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨hBool, hu⟩ := hu
      simp only [Bool.or_eq_true] at hu
      rcases hu with ((h | h) | h) | h
      · exact eval_of_termTrueIn hK hprem h
      · obtain ⟨b, hb, hbe⟩ := List.any_eq_true.mp h
        have hbm := of_decide_eq_true hbe
        rw [← hbm]
        exact hsat.2 b (hsub (mem_extend hb))
      · split at h
        · next a =>
          have hna := (ih K hK).2.1 a h
          simp [__smtx_model_eval, hna, __smtx_model_eval_not, native_not]
        · next a b =>
          simp only [Bool.or_eq_true] at h
          have ⟨ha, hb⟩ := typeof_or_bool hBool
          obtain ⟨va, hva⟩ := eval_bool hty hsat.1 ha
          obtain ⟨vb, hvb⟩ := eval_bool hty hsat.1 hb
          rcases h with h | h
          · have ha1 := (ih K hK).1 a h
            rw [hva] at ha1; cases ha1
            cases vb <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_or, native_or]
          · have hb1 := (ih K hK).1 b h
            rw [hvb] at hb1; cases hb1
            cases va <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_or, native_or]
        · next a b =>
          simp only [Bool.and_eq_true] at h
          have ha1 := (ih K hK).1 a h.1
          have hb1 := (ih K hK).1 b h.2
          simp [__smtx_model_eval, ha1, hb1, __smtx_model_eval_and, native_and]
        · next a b =>
          simp only [Bool.or_eq_true] at h
          have ⟨ha, hb⟩ := typeof_imp_bool hBool
          obtain ⟨va, hva⟩ := eval_bool hty hsat.1 ha
          obtain ⟨vb, hvb⟩ := eval_bool hty hsat.1 hb
          rcases h with h | h
          · have ha0 := (ih K hK).2.1 a h
            rw [hva] at ha0; cases ha0
            cases vb <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_imp,
              __smtx_model_eval_or, __smtx_model_eval_not, native_not, native_or]
          · have hb1 := (ih K hK).1 b h
            rw [hvb] at hb1; cases hb1
            cases va <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_imp,
              __smtx_model_eval_or, __smtx_model_eval_not, native_not, native_or]
        · next a b =>
          obtain ⟨heq, _, _⟩ := (ih K hK).2.2 [] [] a b h
          simp only [__smtx_model_eval, heq]
          exact eval_eq_refl _
        · cases h
      · obtain ⟨st, hst, hstB⟩ := List.any_eq_true.mp h
        cases st <;> simp only [Bool.false_eq_true] at hstB
        · next c rhs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨rfl, hrhs⟩ := hstB
          have hr1 := (ih K hK).1 _ hrhs
          have hcl := step_define_eval hsub hsat hst
          have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg := by
            rw [hr1]; exact fun _ h => by cases h
          rw [eval_eq_true_eq hcl hne, hr1]
        · next c g rhs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hstB
          obtain ⟨⟨rfl, hgB⟩, hr⟩ := hstB
          obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hgB
          cases bg
          · exact step_defineGuarded_only hM hst hBool hbg
          · have hcl := step_defineGuarded_eval hsub hsat hst
            rcases imp_true (by simpa only [__smtx_model_eval, hbg] using hcl) with h' | h'
            · cases h'
            · rcases hr with (hgf | hrt) | hrt
              · have := (ih K hK).2.1 _ hgf
                rw [hbg] at this; cases this
              · have hr1 := (ih K hK).1 _ hrt
                have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg := by
                  rw [hr1]; exact fun _ h => by cases h
                rw [eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hne, hr1]
              · have hKg : KSound M ((__eo_to_smt g, true) :: K) := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact hbg
                  · exact hK x hx
                have hr1 := (ih ((__eo_to_smt g, true) :: K) hKg).1 _ hrt
                have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg := by
                  rw [hr1]; exact fun _ h => by cases h
                rw [eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hne, hr1]
        · next c g rhs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨⟨rfl, hg⟩, hrhs⟩ := hstB
          have hg1 := (ih K hK).1 _ hg
          have hr1 := (ih K hK).1 _ hrhs
          have hcl := step_defineGuardedR_eval hsub hsat hst
          rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
          · cases h'
          · have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt c) ≠ .RegLan reg :=
              eval_ne_regLan hty hsat.1 (by rw [hBool]; simp) (by rw [hBool]; simp)
            rw [← eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hne, hr1]
        · next c =>
          have heq := of_decide_eq_true hstB
          rw [← heq]
          exact step_root_eval hsub hsat hst
        · next c bs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hstB
          obtain ⟨rfl, b, hb, hbt⟩ := hstB
          have hb1 := (ih K hK).1 _ hbt
          have hcl := step_enables_eval hsub hsat hst hb
          rcases imp_true (by simpa only [__smtx_model_eval, hb1] using hcl) with h' | h'
          · cases h'
          · exact h'
    · intro u hu
      simp only [dispatchedFalseIn, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨hBool, hu⟩ := hu
      simp only [Bool.or_eq_true] at hu
      rcases hu with (((h | h) | h) | h) | h
      · rcases of_decide_eq_true h with rfl; simp [__smtx_model_eval]
      · have he := hK _ (List.contains_iff_mem.mp h)
        cases hu0 : __smtx_model_eval M u <;> rw [hu0] at he <;> simp at he
        · rename_i b0; cases b0 <;> simp at he ⊢
      · exact eval_not_true_iff (eval_of_termTrueIn hK hprem h)
      · split at h
        · next a =>
          have ha1 := (ih K hK).1 a h
          simp [__smtx_model_eval, ha1, __smtx_model_eval_not, native_not]
        · next a b =>
          simp only [Bool.or_eq_true] at h
          have ⟨ha, hb⟩ := typeof_and_bool hBool
          obtain ⟨va, hva⟩ := eval_bool hty hsat.1 ha
          obtain ⟨vb, hvb⟩ := eval_bool hty hsat.1 hb
          rcases h with h | h
          · have ha0 := (ih K hK).2.1 a h
            rw [hva] at ha0; cases ha0
            cases vb <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_and, native_and]
          · have hb0 := (ih K hK).2.1 b h
            rw [hvb] at hb0; cases hb0
            cases va <;> simp [__smtx_model_eval, hva, hvb, __smtx_model_eval_and, native_and]
        · next a b =>
          simp only [Bool.and_eq_true] at h
          have ha0 := (ih K hK).2.1 a h.1
          have hb0 := (ih K hK).2.1 b h.2
          simp [__smtx_model_eval, ha0, hb0, __smtx_model_eval_or, native_or]
        · next a b =>
          simp only [Bool.and_eq_true] at h
          have ha1 := (ih K hK).1 a h.1
          have hb0 := (ih K hK).2.1 b h.2
          simp [__smtx_model_eval, ha1, hb0, __smtx_model_eval_imp, __smtx_model_eval_or,
            __smtx_model_eval_not, native_not, native_or]
        · cases h
      · obtain ⟨st, hst, hstB⟩ := List.any_eq_true.mp h
        cases st <;> simp only [Bool.false_eq_true] at hstB
        · next c rhs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨rfl, hrhs⟩ := hstB
          have hr0 := (ih K hK).2.1 _ hrhs
          have hcl := step_define_eval hsub hsat hst
          have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg := by
            rw [hr0]; exact fun _ h => by cases h
          rw [eval_eq_true_eq hcl hne, hr0]
        · next c g rhs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨⟨rfl, hg⟩, hrhs⟩ := hstB
          have hg1 := (ih K hK).1 _ hg
          have hr0 := (ih K hK).2.1 _ hrhs
          have hcl := step_defineGuarded_eval hsub hsat hst
          rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
          · cases h'
          · have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg := by
              rw [hr0]; exact fun _ h => by cases h
            rw [eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hne, hr0]
        · next c g rhs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨⟨rfl, hg⟩, hrhs⟩ := hstB
          have hg1 := (ih K hK).1 _ hg
          have hr0 := (ih K hK).2.1 _ hrhs
          have hcl := step_defineGuardedR_eval hsub hsat hst
          rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
          · cases h'
          · have hne : ∀ reg, __smtx_model_eval M (__eo_to_smt c) ≠ .RegLan reg :=
              eval_ne_regLan hty hsat.1 (by rw [hBool]; simp) (by rw [hBool]; simp)
            rw [← eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hne, hr0]
    · intro sa sb a b hab
      simp only [sameTermVia, Bool.and_eq_true, decide_eq_true_eq, nonRegTerm, Bool.not_eq_true',
        decide_eq_false_iff_not] at hab
      obtain ⟨⟨⟨⟨haN, haR⟩, ⟨hbN, hbR⟩⟩, hTyEq⟩, hab⟩ := hab
      have hneA : ∀ reg, __smtx_model_eval M a ≠ .RegLan reg := eval_ne_regLan hty hsat.1 haN haR
      have hneB : ∀ reg, __smtx_model_eval M b ≠ .RegLan reg := eval_ne_regLan hty hsat.1 hbN hbR
      refine ⟨?_, hneA, hneB⟩
      simp only [Bool.or_eq_true] at hab
      rcases hab with (h | h) | h
      · exact eval_eq_of_termEqIn_left' hK h hneB
      · obtain ⟨t, ht, hteq⟩ := List.any_eq_true.mp h
        have hcl := hsat.2 t (hsub (mem_extend ht))
        cases hm : __eo_to_smt t <;> simp only [hm, Bool.false_eq_true, decide_eq_true_eq] at hteq
        next x y =>
        rw [hm] at hcl
        rcases hteq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact eval_eq_true_eq hcl hneB
        · exact (eval_eq_true_eq hcl hneA).symm
      · obtain ⟨st, hst, hstB⟩ := List.any_eq_true.mp h
        cases st <;> simp only [Bool.false_eq_true] at hstB
        · next c rhs =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨⟨hcNR, hrNR⟩, hr⟩ := hstB
          have hneC : ∀ reg, __smtx_model_eval M (__eo_to_smt c) ≠ .RegLan reg :=
            eval_ne_regLan'' hty hsat.1 hcNR
          have hneR : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg :=
            eval_ne_regLan'' hty hsat.1 hrNR
          have heqStep := eval_eq_true_eq (step_define_eval hsub hsat hst) hneR
          rcases hr with ((⟨⟨rfl, -⟩, h1⟩ | ⟨⟨rfl, -⟩, h1⟩) | ⟨⟨rfl, -⟩, h1⟩) | ⟨⟨rfl, -⟩, h1⟩
          · exact heqStep.trans ((ih K hK).2.2 _ _ _ _ h1).1
          · exact heqStep.symm.trans ((ih K hK).2.2 _ _ _ _ h1).1
          · exact ((ih K hK).2.2 _ _ _ _ h1).1.trans heqStep.symm
          · exact ((ih K hK).2.2 _ _ _ _ h1).1.trans heqStep
        · next c g rhs =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨⟨⟨⟨hcNR, hrNR⟩, -⟩, hg⟩, hr⟩ := hstB
          have hg1 := (ih K hK).1 _ hg
          have hneC : ∀ reg, __smtx_model_eval M (__eo_to_smt c) ≠ .RegLan reg :=
            eval_ne_regLan'' hty hsat.1 hcNR
          have hneR : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg :=
            eval_ne_regLan'' hty hsat.1 hrNR
          have hcl := step_defineGuarded_eval hsub hsat hst
          rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
          · cases h'
          · have heqStep := eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hneR
            rcases hr with ((⟨⟨rfl, -⟩, h1⟩ | ⟨⟨rfl, -⟩, h1⟩) | ⟨⟨rfl, -⟩, h1⟩) | ⟨⟨rfl, -⟩, h1⟩
            · exact heqStep.trans ((ih K hK).2.2 _ _ _ _ h1).1
            · exact heqStep.symm.trans ((ih K hK).2.2 _ _ _ _ h1).1
            · exact ((ih K hK).2.2 _ _ _ _ h1).1.trans heqStep.symm
            · exact ((ih K hK).2.2 _ _ _ _ h1).1.trans heqStep
        · next c g rhs =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstB
          obtain ⟨⟨⟨⟨hcNR, hrNR⟩, -⟩, hg⟩, hr⟩ := hstB
          have hg1 := (ih K hK).1 _ hg
          have hneC : ∀ reg, __smtx_model_eval M (__eo_to_smt c) ≠ .RegLan reg :=
            eval_ne_regLan'' hty hsat.1 hcNR
          have hneR : ∀ reg, __smtx_model_eval M (__eo_to_smt rhs) ≠ .RegLan reg :=
            eval_ne_regLan'' hty hsat.1 hrNR
          have hcl := step_defineGuardedR_eval hsub hsat hst
          rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
          · cases h'
          · have heqStep := eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hneC
            rcases hr with ((⟨⟨rfl, -⟩, h1⟩ | ⟨⟨rfl, -⟩, h1⟩) | ⟨⟨rfl, -⟩, h1⟩) | ⟨⟨rfl, -⟩, h1⟩
            · exact heqStep.symm.trans ((ih K hK).2.2 _ _ _ _ h1).1
            · exact heqStep.trans ((ih K hK).2.2 _ _ _ _ h1).1
            · exact ((ih K hK).2.2 _ _ _ _ h1).1.trans heqStep
            · exact ((ih K hK).2.2 _ _ _ _ h1).1.trans heqStep.symm

private theorem dispatchedTrueIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {n : Nat} {u : SmtTerm} (h : dispatchedTrueIn r K prem n u = true) :
    __smtx_model_eval M u = SmtValue.Boolean true :=
  (dispatched_same_mutual_sound hty hM hsub hsat hprem n K hK).1 u h

private theorem dispatchedFalseIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {n : Nat} {u : SmtTerm} (h : dispatchedFalseIn r K prem n u = true) :
    __smtx_model_eval M u = SmtValue.Boolean false :=
  (dispatched_same_mutual_sound hty hM hsub hsat hprem n K hK).2.1 u h

private theorem sameTermIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {n : Nat} {a b : SmtTerm} (h : sameTermIn r K prem n a b = true) :
    __smtx_model_eval M a = __smtx_model_eval M b :=
  ((dispatched_same_mutual_sound hty hM hsub hsat hprem n K hK).2.2 [] [] a b h).1

private theorem contraIn_false (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {fuel : Nat} (h : contraIn r K prem fuel = true) : False := by
  simp only [contraIn, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have hf := eval_of_termTrueIn hK hprem h
    simp [__smtx_model_eval] at hf
  · have hf := dispatchedFalseIn_sound hty hM hsub hsat hK hprem h
    rw [hprem] at hf; cases hf
  · obtain ⟨p, hp, hpc⟩ := List.any_eq_true.mp h
    rcases p with ⟨x, b⟩
    have hpx := hK _ hp
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hpc
    rcases hpc with (⟨hb, hf⟩ | ⟨hb, ht⟩) | hneq
    · subst hb
      have hf' := dispatchedFalseIn_sound hty hM hsub hsat hK hprem hf
      simp only at hpx
      rw [hpx] at hf'; cases hf'
    · cases b <;> simp at hb
      have ht' := dispatchedTrueIn_sound hty hM hsub hsat hK hprem ht
      simp only at hpx
      rw [hpx] at ht'; cases ht'
    · cases hm : asNeqLit? (x, b) with
      | none => simp [hm] at hneq
      | some ab =>
        rcases ab with ⟨u, v⟩
        simp only [hm] at hneq
        have hnot := asNeqLit?_eq hm hpx
        have hne := eval_eq_of_not_eq hnot
        have heq := sameTermIn_sound hty hM hsub hsat hK hprem hneq
        simp only [__smtx_model_eval, heq, eval_eq_refl] at hne
        cases hne
  · obtain ⟨b, hb, hbf⟩ := List.any_eq_true.mp h
    have hf := dispatchedFalseIn_sound hty hM hsub hsat hK hprem hbf
    have ht := hsat.2 b (hsub (mem_extend hb))
    rw [ht] at hf; cases hf

theorem holds_dispatchedB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {t : Term} (h : dispatchedB r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  unfold dispatchedB at h
  dsimp only at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some pc =>
    rcases pc with ⟨prem, conc⟩
    simp only [himp] at h
    cases hn1 : asNot prem with
    | none => simp [hn1] at h
    | some rest =>
      cases hn2 : asNot conc with
      | none => simp [hn1, hn2] at h
      | some b =>
        simp only [hn1, hn2, Bool.or_eq_true] at h
        rw [asImp_eq himp] at hbool ⊢
        rw [asNot_eq hn1] at hbool ⊢
        rw [asNot_eq hn2] at hbool ⊢
        refine eval_imp_of' hty hsat.1 hbool fun hprem => ?_
        have hctx := ctx_intended hM hnd hsub hsat hbase hE halls
        have hK := kSound_under_prem' hty hctx hprem
        rw [← asNot_eq hn1] at hK hprem
        rcases h with (h | h) | h
        · have hrt := dispatchedTrueIn_sound hty hM hsub hsat hK hprem h
          rw [asNot_eq hn1] at hprem
          have hrf := eval_not_true_iff hprem
          rw [hrt] at hrf; cases hrf
        · have hbf := dispatchedFalseIn_sound hty hM hsub hsat hK hprem h
          exact eval_not_of_false hbf
        · exact False.elim (contraIn_false hty hM hsub hsat hK hprem h)

theorem holds_sameLambdaB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {t : Term} (h : sameLambdaB r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  unfold sameLambdaB at h
  dsimp only at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  have hctx := ctx_intended hM hnd hsub hsat hbase hE halls
  cases himp : asImp (__eo_to_smt t) with
  | some pc =>
    rcases pc with ⟨prem, conc⟩
    simp only [himp] at h
    cases heq : asEq conc with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq, Bool.or_eq_true] at h
      rw [asImp_eq himp, asEq_eq heq] at hbool ⊢
      refine eval_imp_of' hty hsat.1 hbool fun hprem => ?_
      have hK := kSound_under_prem' hty hctx hprem
      rcases h with h | h
      · exact False.elim (contraIn_false hty hM hsub hsat hK hprem h)
      · have heqs := sameTermIn_sound hty hM hsub hsat hK hprem h
        simp only [__smtx_model_eval, heqs]
        exact eval_eq_refl _
  | none =>
    simp only [himp] at h
    cases heq : asEq (__eo_to_smt t) with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq, Bool.or_eq_true] at h
      have hprem : __smtx_model_eval M (.Boolean true) = SmtValue.Boolean true := rfl
      have hK := kSound_under_prem' hty hctx hprem
      rw [asEq_eq heq]
      rcases h with h | h
      · exact False.elim (contraIn_false hty hM hsub hsat hK hprem h)
      · have heqs := sameTermIn_sound hty hM hsub hsat hK hprem h
        simp only [__smtx_model_eval, heqs]
        exact eval_eq_refl _

private theorem sameNeqIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {fuel : Nat} {x y : SmtTerm} (h : sameNeqIn r K prem fuel x y = true) :
    __smtx_model_eval M (.not (.eq x y)) = SmtValue.Boolean true := by
  simp only [sameNeqIn, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact dispatchedTrueIn_sound hty hM hsub hsat hK hprem h
  · have hyx := dispatchedTrueIn_sound hty hM hsub hsat hK hprem h
    exact eval_eq_swap_false hyx rfl rfl
  · obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h
    have hpk := hK _ hp
    cases hm : asNeqLit? p with
    | none => simp [hm] at hpeq
    | some ab =>
      rcases ab with ⟨a, b⟩
      simp only [hm, Bool.or_eq_true, Bool.and_eq_true] at hpeq
      have hnot := asNeqLit?_eq hm hpk
      rcases hpeq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact eval_eq_symm_false hnot
          (sameTermIn_sound hty hM hsub hsat hK hprem hx)
          (sameTermIn_sound hty hM hsub hsat hK hprem hy)
      · exact eval_eq_swap_false hnot
          (sameTermIn_sound hty hM hsub hsat hK hprem hx)
          (sameTermIn_sound hty hM hsub hsat hK hprem hy)
  · obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp h
    have hqeval := eval_of_conjuncts hprem q hq
    cases hm : asNeqLit? (q, true) with
    | none => simp [hm] at hqe
    | some ab =>
      rcases ab with ⟨a, b⟩
      simp only [hm, Bool.or_eq_true, Bool.and_eq_true] at hqe
      have hnot := asNeqLit?_eq hm hqeval
      rcases hqe with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact eval_eq_symm_false hnot
          (sameTermIn_sound hty hM hsub hsat hK hprem hx)
          (sameTermIn_sound hty hM hsub hsat hK hprem hy)
      · exact eval_eq_swap_false hnot
          (sameTermIn_sound hty hM hsub hsat hK hprem hx)
          (sameTermIn_sound hty hM hsub hsat hK hprem hy)

private theorem boolFromTermIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {fuel : Nat} {q : SmtTerm} (h : boolFromTermIn r K prem fuel q = true) :
    __smtx_model_eval M q = SmtValue.Boolean true := by
  simp only [boolFromTermIn, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact dispatchedTrueIn_sound hty hM hsub hsat hK hprem h
  · cases heq : asEq q with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨x, y⟩
      simp only [heq] at h
      have heqs := sameTermIn_sound hty hM hsub hsat hK hprem h
      rw [asEq_eq heq]
      simp only [__smtx_model_eval, heqs]
      exact eval_eq_refl _
  · cases hm : asNeqLit? (q, true) with
    | none => simp [hm] at h
    | some lr =>
      rcases lr with ⟨x, y⟩
      simp only [hm, Bool.and_eq_true, decide_eq_true_eq] at h
      have hnot : q = .not (.eq x y) := by
        cases hn : asNot q with
        | none => simp [asNeqLit?, hn] at hm
        | some e =>
          simp only [asNeqLit?, hn] at hm
          rw [asNot_eq hn, asEq_eq hm]
      rw [hnot]
      exact sameNeqIn_sound hty hM hsub hsat hK hprem h.2

private theorem witConcEntailsIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {fuel : Nat} {wcConc concl : SmtTerm}
    (hwc : __smtx_model_eval M wcConc = SmtValue.Boolean true)
    (h : witConcEntailsIn r K prem fuel wcConc concl = true) :
    __smtx_model_eval M concl = SmtValue.Boolean true := by
  simp only [witConcEntailsIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hConclBool, hall⟩ := h
  obtain ⟨d1, hd1, hd1e⟩ := eval_of_disjuncts hwc
  have hKd : KSound M ((conjuncts d1).map (·, true) ++ K) := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨c, hc, hcq⟩ := List.mem_map.mp hq
      cases hcq
      exact eval_of_conjuncts hd1e c hc
    · exact hK q hq
  have hd1h := hall d1 hd1
  simp only [Bool.or_eq_true] at hd1h
  rcases hd1h with (h1 | h2) | hd2'
  · exact dispatchedTrueIn_sound hty hM hsub hsat hKd hprem h1
  · exact False.elim (contraIn_false hty hM hsub hsat hKd hprem h2)
  · obtain ⟨d2, hd2, hd2all⟩ := List.any_eq_true.mp hd2'
    have hd2Bool := typeof_disjuncts hConclBool d2 hd2
    have hd2Eval : __smtx_model_eval M d2 = SmtValue.Boolean true :=
      conjuncts_eval hty hsat.1 hd2Bool fun c2 hc2 =>
        boolFromTermIn_sound hty hM hsub hsat hKd hprem (List.all_eq_true.mp hd2all c2 hc2)
    exact disjuncts_eval hty hsat.1 hConclBool ⟨d2, hd2, hd2Eval⟩

theorem holds_witnessB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hWv : WitsV G O P D S Γ env r)
    {t : Term} (h : witnessB r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  unfold witnessB at h
  dsimp only at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  have hctx := ctx_intended hM hnd hsub hsat hbase hE halls
  have core : ∀ {prem concl : SmtTerm},
      __smtx_model_eval M prem = SmtValue.Boolean true →
      (contraIn r ((pathsI r).under prem) prem (r.fresh.length + 4) ||
       dispatchedTrueIn r ((pathsI r).under prem) prem (r.fresh.length + 4) concl ||
       (witClausesV r (dataOf r) (sigsR r)
           (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) true).any fun wc =>
         match asImp wc with
         | some (wcPrem, wcConc) =>
           decide (__smtx_typeof wcPrem = SmtType.Bool) &&
           (conjuncts wcPrem).all (boolFromTermIn r ((pathsI r).under prem) prem (r.fresh.length + 4)) &&
           witConcEntailsIn r ((pathsI r).under prem) prem (r.fresh.length + 4) wcConc concl
         | none =>
           witConcEntailsIn r ((pathsI r).under prem) prem (r.fresh.length + 4) wc concl) = true →
      __smtx_model_eval M concl = SmtValue.Boolean true := by
    intro prem concl hprem hc
    have hK := kSound_under_prem' hty hctx hprem
    simp only [Bool.or_eq_true] at hc
    rcases hc with (hct | hdt) | hwc
    · exact False.elim (contraIn_false hty hM hsub hsat hK hprem hct)
    · exact dispatchedTrueIn_sound hty hM hsub hsat hK hprem hdt
    · obtain ⟨wc, hwcm, hwch⟩ := List.any_eq_true.mp hwc
      have hwcEval : __smtx_model_eval M wc = SmtValue.Boolean true := by
        subst hDr hSr hΓr
        exact witClausesV_sound hS hP hty hEnv hM.1 hsat.1 (fun _ => hWv) wc hwcm
      cases himpwc : asImp wc with
      | some pc =>
        rcases pc with ⟨wcPrem, wcConc⟩
        simp only [himpwc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwch
        obtain ⟨⟨hwcBool, hwcPremAll⟩, hconc⟩ := hwch
        have hwcPremEval : __smtx_model_eval M wcPrem = SmtValue.Boolean true :=
          conjuncts_eval hty hsat.1 hwcBool fun q hq =>
            boolFromTermIn_sound hty hM hsub hsat hK hprem (hwcPremAll q hq)
        rw [asImp_eq himpwc] at hwcEval
        rcases imp_true (by simpa only [__smtx_model_eval, hwcPremEval] using hwcEval) with h' | h'
        · cases h'
        · exact witConcEntailsIn_sound hty hM hsub hsat hK hprem h' hconc
      | none =>
        simp only [himpwc] at hwch
        exact witConcEntailsIn_sound hty hM hsub hsat hK hprem hwcEval hwch
  cases himp : asImp (__eo_to_smt t) with
  | some pc =>
    rcases pc with ⟨prem, conc⟩
    simp only [himp] at h
    rw [asImp_eq himp] at hbool ⊢
    exact eval_imp_of' hty hsat.1 hbool fun hprem => core hprem h
  | none =>
    simp only [himp] at h
    exact core rfl h

theorem holds_extraRulesB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hWv : WitsV G O P D S Γ env r)
    {t : Term} (h : extraRulesB r t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  simp only [extraRulesB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact holds_dispatchedB hO hTW hty hS hP hEnv hnd hbase hE halls h hsub
  · exact holds_sameLambdaB hO hTW hty hS hP hEnv hnd hbase hE halls h hsub
  · exact holds_witnessB hO hTW hty hS hP hEnv hDr hSr hΓr hnd hbase hE halls hWv h hsub

end ExtraSoundness

section SiteExtraSoundness

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem holds_lamEqExtCapSiteB_eval' (hty : LogosTyping) {sites : List LamSite}
    (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    {M : SmtModel} {q1 q2 : LamSite} (hq1 : q1 ∈ sites) (hq2 : q2 ∈ sites)
    (hL : (letI := FunCodes.classes; LamSites D S sites M)) (hSV : SiteVarsOk D sites M)
    (hwf : model_wf M) {r : TermSteps} {prem lhs rhs : SmtTerm}
    (hK : KSound M ((pathsI r).under prem))
    (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (hsiteB : lamEqExtCapSiteB (pathsI r) D prem lhs rhs ⟨q1, []⟩ ⟨q2, []⟩ = true) :
    __smtx_model_eval M (.eq lhs rhs) = SmtValue.Boolean true := by
  letI := FunCodes.classes
  let cs := sites.map fun q => CapSite.mk q []
  have hc1 : CapSite.mk q1 [] ∈ cs := List.mem_map_of_mem hq1
  have hc2 : CapSite.mk q2 [] ∈ cs := List.mem_map_of_mem hq2
  have hCap := capVarsOk_of_sites hL hSiteEnv hSV
  have hL' : LamSites D S (cs.map (·.site)) M := by simpa [cs, Function.comp_def] using hL
  have hTys' : SiteTysOk (cs.map (·.site)) := by simpa [cs, Function.comp_def] using hSiteTys
  unfold lamEqExtCapSiteB at hsiteB
  dsimp only at hsiteB
  simp only [Bool.and_eq_true] at hsiteB
  obtain ⟨⟨hg1, hg2⟩, hrest⟩ := hsiteB
  cases hs1 : lamSigSplit q1.eq with
  | none => simp [hs1] at hrest
  | some s1 =>
    rcases s1 with ⟨id1, C1, xs⟩
    cases hs2 : lamSigSplit q2.eq with
    | none => simp [hs1, hs2] at hrest
    | some s2 =>
      rcases s2 with ⟨id2, C2, ys⟩
      simp only [hs1, hs2, Bool.and_eq_true] at hrest
      obtain ⟨⟨⟨⟨⟨hC, hxy⟩, hbd⟩, hlhs⟩, hrhs⟩, hfvs⟩ := hrest
      have hCeq := tyBeq_eq _ _ hC
      have hxyeq := paramsTyBeq_eq _ _ hxy
      have hbdEq := exprBeq_eq _ _ hbd
      subst hCeq hxyeq
      have hps1 := lamSigSplit_eq hs1
      have hps2 := lamSigSplit_eq hs2
      have hguard1 := eval_of_conjunctsTrueIn hty hwf hK hprem hg1
      have hguard2 := eval_of_conjunctsTrueIn hty hwf hK hprem hg2
      have hL1 := hL' (CapSite.mk q1 []).site (List.mem_map_of_mem hc1) hguard1
      have hL2 := hL' (CapSite.mk q2 []).site (List.mem_map_of_mem hc2) hguard2
      obtain ⟨hE1, hC1⟩ := hCap ⟨q1, []⟩ hc1 hguard1
      obtain ⟨hE2, hC2⟩ := hCap ⟨q2, []⟩ hc2 hguard2
      have htys := hTys' q1 (by simp [cs, hq1]) q2 (by simp [cs, hq2])
      rcases h1 : q1.env with ⟨tys1, vars1⟩
      rcases h2 : q2.env with ⟨tys2, vars2⟩
      simp only [h1, h2, env_types] at htys
      subst htys
      rw [h1] at hL1 hE1 hC1
      rw [h2] at hL2 hE2 hC2
      have hag : ∀ z, occurs_free z (.Lambda (lamParams xs) (bodyOf q1.eq)) = true →
          lookup_var vars1 z = lookup_var vars2 z := by
        intro z hz
        have hzmem := mem_lamFVs_of_occurs_free hz
        unfold fvsAgreeIn at hfvs
        have hfz := List.all_eq_true.mp hfvs z hzmem
        cases hl1 : q1.ctx.lookup z <;> cases hl2 : q2.ctx.lookup z <;>
          simp [hl1, hl2] at hfz
        next T1 T2 =>
        obtain ⟨⟨hT12, hbT⟩, hteq⟩ := hfz
        have hT := tyBeq_eq _ _ hT12
        subst hT
        obtain ⟨v1, hv1, hm1⟩ := hC1 z T1 hl1
        obtain ⟨v2, hv2, hm2⟩ := hC2 z T1 hl2
        have htr : trV D v1 = trV D v2 := by
          rw [← hm1, ← hm2]
          exact eval_eq_of_termEqIn_left' hK hteq (by rw [hm2]; exact trV_ne_regLanV D v2)
        have hv : v1 = v2 :=
          eq_of_trV_base (argTy_of_baseArgTyB hbT) (baseTy_of_baseArgTyB hbT)
            (hE1 z T1 hl1 v1 hv1) (hE2 z T1 hl2 v2 hv2) htr
        simp only [env_vars] at hv1 hv2
        rw [hv1, hv2, hv]
      have hcEq := lam_eq_ext hL1 hL2 hps1 hps2 hbdEq hag
      obtain ⟨_, _, _, _, hps1', _, _, _, _, _, _, _, _, _, _, _, _, hcM1, _⟩ := hL1
      obtain ⟨_, _, _, _, hps2', _, _, _, _, _, _, _, _, _, _, _, _, hcM2, _⟩ := hL2
      rw [hps1] at hps1'; rw [hps2] at hps2'
      simp only [List.cons.injEq, Prod.mk.injEq] at hps1' hps2'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps1'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps2'
      have hu1 := eval_eq_of_termEqIn_left' hK hlhs (by rw [hcM1]; exact trV_ne_regLanV D _)
      have hu2 := eval_eq_of_termEqIn_left' hK hrhs (by rw [hcM2]; exact trV_ne_regLanV D _)
      change __smtx_model_eval_eq (__smtx_model_eval M lhs) (__smtx_model_eval M rhs) =
        SmtValue.Boolean true
      rw [hu1, hu2, hcEq]
      exact eval_eq_refl _

private theorem sameTermOrLamIn_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites)
    (hSiteTys : SiteTysOk sites) {M : SmtModel}
    (hI : (letI := FunCodes.classes; IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M))
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) (hKp : KSound M ((pathsI r).under prem))
    (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    {fuel : Nat} {u1 u2 : SmtTerm}
    (h : sameTermOrLamIn r D sites K prem fuel u1 u2 = true)
    (hne1 : ∀ reg, __smtx_model_eval M u1 ≠ .RegLan reg)
    (hne2 : ∀ reg, __smtx_model_eval M u2 ≠ .RegLan reg) :
    __smtx_model_eval M u1 = __smtx_model_eval M u2 := by
  letI := FunCodes.classes
  simp only [sameTermOrLamIn, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨q1, hq1, q2, hq2, hl⟩
  · exact sameTermIn_sound hty hI.1.1 hsub hsat hK hprem h
  · rcases hl with hl | hl
    · have heq := holds_lamEqExtCapSiteB_eval' hty hSiteEnv hSiteTys hq1 hq2 hI.1.2 hI.2 hsat.1
        hKp hprem hl
      exact eval_eq_true_eq heq hne2
    · have heq := holds_lamEqExtCapSiteB_eval' hty hSiteEnv hSiteTys hq1 hq2 hI.1.2 hI.2 hsat.1
        hKp hprem hl
      exact (eval_eq_true_eq heq hne1).symm

theorem holds_sameLambdaSitesB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {t : Term} (h : sameLambdaSitesB r D sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t) := by
  letI := FunCodes.classes
  intro M hM hsat
  unfold sameLambdaSitesB at h
  dsimp only at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  have hctx := ctx_intended hM.1.1 hnd hsub hsat hbase hE halls
  have core : ∀ {prem conc lhs rhs : SmtTerm},
      asEq conc = some (lhs, rhs) →
      __smtx_model_eval M prem = SmtValue.Boolean true →
      sameLambdaSitesCore r D sites prem lhs rhs = true →
      __smtx_model_eval M conc = SmtValue.Boolean true := by
    intro prem conc lhs rhs heq hprem hc
    rw [asEq_eq heq]
    have hK := kSound_under_prem' hty hctx hprem
    unfold sameLambdaSitesCore at hc
    dsimp only at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hct | ⟨⟨⟨hlN, hrN⟩, hc⟩⟩
    · exact False.elim (contraIn_false hty hM.1.1 hsub hsat hK hprem hct)
    · have hneL : ∀ reg, __smtx_model_eval M lhs ≠ .RegLan reg :=
        eval_ne_regLan' hty hsat.1 hlN
      have hneR : ∀ reg, __smtx_model_eval M rhs ≠ .RegLan reg :=
        eval_ne_regLan' hty hsat.1 hrN
      rcases hc with hlam | hstL
      · have heqs := sameTermOrLamIn_sound hty hSiteEnv hSiteTys hM hsub hsat hK hK hprem hlam
          hneL hneR
        simp only [__smtx_model_eval, heqs]
        exact eval_eq_refl _
      · obtain ⟨st, hst, hstB⟩ := List.any_eq_true.mp hstL
        have solveStep : ∀ {c rhs0 : Term} (g0 : Option Term),
            (match g0 with
             | some g => dispatchedTrueIn r ((pathsI r).under prem) prem (r.fresh.length + 4) (__eo_to_smt g)
             | none => true) = true →
            (∀ reg, __smtx_model_eval M (__eo_to_smt rhs0) ≠ .RegLan reg) →
            ((∀ g, g0 = some g → __smtx_model_eval M (__eo_to_smt g) = SmtValue.Boolean true) →
              __smtx_model_eval M (__eo_to_smt c) = __smtx_model_eval M (__eo_to_smt rhs0)) →
            ((sameTermIn r ((pathsI r).under prem) prem (r.fresh.length + 4) rhs (__eo_to_smt c) &&
              sameTermOrLamIn r D sites ((pathsI r).under prem) prem (r.fresh.length + 4) lhs (__eo_to_smt rhs0)) ||
             (sameTermIn r ((pathsI r).under prem) prem (r.fresh.length + 4) lhs (__eo_to_smt c) &&
              sameTermOrLamIn r D sites ((pathsI r).under prem) prem (r.fresh.length + 4) rhs (__eo_to_smt rhs0))) = true →
            __smtx_model_eval M (.eq lhs rhs) = SmtValue.Boolean true := by
          intro c rhs0 g0 hg hneR' hEqC hr
          have heqStep : __smtx_model_eval M (__eo_to_smt c) = __smtx_model_eval M (__eo_to_smt rhs0) :=
            hEqC fun g hg0 => by
              subst hg0
              exact dispatchedTrueIn_sound hty hM.1.1 hsub hsat hK hprem hg
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hr
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 := sameTermIn_sound hty hM.1.1 hsub hsat hK hprem h1
            have e2 := sameTermOrLamIn_sound hty hSiteEnv hSiteTys hM hsub hsat hK hK hprem h2 hneL hneR'
            have heqLR : __smtx_model_eval M lhs = __smtx_model_eval M rhs := by
              rw [e2, ← heqStep, ← e1]
            simp only [__smtx_model_eval, heqLR]
            exact eval_eq_refl _
          · have e1 := sameTermIn_sound hty hM.1.1 hsub hsat hK hprem h1
            have e2 := sameTermOrLamIn_sound hty hSiteEnv hSiteTys hM hsub hsat hK hK hprem h2 hneR hneR'
            have heqLR : __smtx_model_eval M lhs = __smtx_model_eval M rhs := by
              rw [e1, heqStep, ← e2]
            simp only [__smtx_model_eval, heqLR]
            exact eval_eq_refl _
        cases st <;> simp only [Bool.false_eq_true] at hstB
        · next c rhs0 =>
          simp only [Bool.and_eq_true] at hstB
          obtain ⟨⟨⟨_, hrNR⟩, _⟩, hr⟩ := hstB
          have hneR' := eval_ne_regLan' hty hsat.1 hrNR
          exact solveStep none rfl hneR'
            (fun _ => eval_eq_true_eq (step_define_eval hsub hsat hst) hneR') hr
        · next c g rhs0 =>
          simp only [Bool.and_eq_true] at hstB
          obtain ⟨⟨⟨_, hrNR⟩, hg⟩, hr⟩ := hstB
          have hneR' := eval_ne_regLan' hty hsat.1 hrNR
          exact solveStep (some g) hg hneR'
            (fun hfg => by
              have hg1 := hfg g rfl
              have hcl := step_defineGuarded_eval hsub hsat hst
              rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
              · cases h'
              · exact eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hneR') hr
        · next c g rhs0 =>
          simp only [Bool.and_eq_true] at hstB
          obtain ⟨⟨⟨hcNR, hrNR⟩, hg⟩, hr⟩ := hstB
          have hneC := eval_ne_regLan' hty hsat.1 hcNR
          have hneR' := eval_ne_regLan' hty hsat.1 hrNR
          exact solveStep (some g) hg hneR'
            (fun hfg => by
              have hg1 := hfg g rfl
              have hcl := step_defineGuardedR_eval hsub hsat hst
              rcases imp_true (by simpa only [__smtx_model_eval, hg1] using hcl) with h' | h'
              · cases h'
              · exact (eval_eq_true_eq (by simpa only [__smtx_model_eval] using h') hneC).symm) hr
  cases himp : asImp (__eo_to_smt t) with
  | some pc =>
    rcases pc with ⟨prem, conc⟩
    simp only [himp] at h
    cases heq : asEq conc with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq] at h
      rw [asImp_eq himp] at hbool ⊢
      exact eval_imp_of' hty hsat.1 hbool fun hprem => core heq hprem h
  | none =>
    simp only [himp] at h
    cases heq : asEq (__eo_to_smt t) with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq] at h
      exact core heq rfl h

theorem holds_extraRulesSitesB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {t : Term} (h : extraRulesSitesB r D sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t) := by
  letI := FunCodes.classes
  intro M hM hsat
  simp only [extraRulesSitesB, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact holds_dispatchedB hO hTW hty hS hP hEnv hnd hbase hE halls h hsub M hM.1.1 hsat
  · exact holds_sameLambdaSitesB hO hTW hty hS hP hEnv hnd hbase hE hSiteEnv hSiteTys halls h hsub M hM hsat
  · exact holds_witnessB hO hTW hty hS hP hEnv hDr hSr hΓr hnd hbase hE halls hWv h hsub M hM.1.1 hsat

end SiteExtraSoundness

/-! ## Top-level soundness theorems composing site extraction and extra rules -/

section TopRulesK

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- `no_agreeing_model_of_rulesK` extended with `extra : Term → Bool` proved sound in
`Intended`. -/
theorem no_agreeing_model_of_rulesKWith (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    {extCov : Term → Bool}
    (hext : ∀ t assums, extend r.base r.fresh ⊆ assums → extCov t = true →
      Holds (Intended G O P D S Γ env r) assums t)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || extCov t) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hK hX
    (factsHoldExcept_of_cov' (fun _ h => h) (fun t assums hsub hc => by
      simp only [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact .inl hc
      · exact .inr fun M hMK hsat => hext t assums hsub hc M hMK.1 hsat)
      (fun _ hx => hx) hfacts)

/-- Intended-model soundness with `dispatchedB` (`Dispatched` facts). -/
theorem no_agreeing_model_of_rulesDispatched (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r)
      (fun t => coveredI r t || dispatchedB r t) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := fun M hA =>
  no_agreeing_model_of_rulesKWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs (K := fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (X := []) (fun _ _ _ _ c hc => by simp at hc)
    (fun _ _ hsub hc =>
      holds_dispatchedB hO hTW hty hS hP hEnv
        (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
        hbase hE halls hc hsub)
    (factsHoldExcept_mono (fun M hM => hM.1) (fun _ h => h) hfacts) M hA trivial

/-- Intended-model soundness with `sameLambdaB` (`SameLambda` facts). -/
theorem no_agreeing_model_of_rulesSameLambda (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r)
      (fun t => coveredI r t || sameLambdaB r t) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := fun M hA =>
  no_agreeing_model_of_rulesKWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs (K := fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (X := []) (fun _ _ _ _ c hc => by simp at hc)
    (fun _ _ hsub hc =>
      holds_sameLambdaB hO hTW hty hS hP hEnv
        (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
        hbase hE halls hc hsub)
    (factsHoldExcept_mono (fun M hM => hM.1) (fun _ h => h) hfacts) M hA trivial

/-- Intended-model soundness with `witnessB` (`Witness` facts). -/
theorem no_agreeing_model_of_rulesWitness (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r)
      (fun t => coveredI r t || witnessB r t) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := fun M hA =>
  no_agreeing_model_of_rulesKWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs (K := fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (X := []) (fun _ _ _ _ c hc => by simp at hc)
    (fun _ _ hsub hc =>
      holds_witnessB hO hTW hty hS hP hEnv hDr hSr hΓr
        (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
        hbase hE halls hWv hc hsub)
    (factsHoldExcept_mono (fun M hM => hM.1) (fun _ h => h) hfacts) M hA trivial

/-- `no_agreeing_model_of_rulesK` extended with `extraRulesB` (`Dispatched`, `SameLambda`, `Witness`). -/
theorem no_agreeing_model_of_rulesKExt (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (fun t => coveredIX r X t || extraRulesB r t) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesKWith sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hK hX
    (fun _ _ hsub hc =>
      holds_extraRulesB hO hTW hty hS hP hEnv hDr hSr hΓr
        (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
        hbase hE halls hWv hc hsub)
    hfacts

end TopRulesK

section TopRulesClasses

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false

variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem lamClausesI_sound_classes (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1)) :
    (letI := FunCodes.classes;
     ∀ M, Intended G O P D S Γ env r M → LamCodes D Γ env (lamsOf r) M →
       Satisfies M (extend r.base r.fresh) →
       ∀ c ∈ lamClausesI r, __smtx_model_eval M c = SmtValue.Boolean true) := by
  letI := FunCodes.classes
  intro M hM hk hsat c hc
  have hL : ∀ q ∈ lamEnvs Γ env (lamsOf r), LamClos D S Γ env M q.2.1 q.2.2 q.1 :=
    fun q hq => lamClos_of hq (hLc q hq) hM.1.2.1 hk
  simp only [lamClausesI, List.mem_append] at hc
  subst hDr hSr hΓr
  rcases hc with (hc | hc) | hc
  · exact closValClauses_sound hO hty hS hP hEnv hM.1 hsat.1 hEB hL hLc hk c hc
  · exact closFailClauses_sound hO hty hS hP hEnv hM.1 hsat.1 hEB hL hLc hk c hc
  · exact ordClauses_sound hP hEnv hM.1 hL c hc

/-- Combined rules theorem under `FunCodes.classes`, extracting `LamSite`s directly from
`lamsOf r` (`sitesOfLams Γ env r`) and covering both `coveredIL r` and `lamI r D S sites`. -/
theorem no_agreeing_model_of_rulesLLam (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : (letI := FunCodes.classes; CodesFresh D S Γ r (lamsOf r)))
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept
        (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M)
        (fun t => coveredIL r t || lamI r D S (sitesOfLams Γ env r) t)
        (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  refine no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs (keeps_codes hcodes) (X := lamClausesI r)
    (lamClausesI_sound_classes hO hty hS hP hEnv hDr hSr hΓr hEB hLc)
    (factsHoldExcept_of_cov' (fun _ h => h) (fun t assums hsub hc => by
      simp only [Bool.or_eq_true] at hc
      rcases hc with hl | hlam
      · exact .inl hl
      · exact .inr fun M hMK hsat => by
          have hLS := lamSites_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          have hSV := siteVarsOk_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          exact holds_lamI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls (siteEnvOk_of_lamEnvOk hLc) (siteTysOk_of_lamEnvOk hLc)
            hlam hsub M ⟨⟨hMK.1, hLS⟩, hSV⟩ hsat)
      (fun _ hx => hx) hfacts)

/-- Variant of `no_agreeing_model_of_rulesLLam` using the computable environment-free site list
`sitesOfLams0 Γ r`. -/
theorem no_agreeing_model_of_rulesLLam0 (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : (letI := FunCodes.classes; CodesFresh D S Γ r (lamsOf r)))
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept
        (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M)
        (fun t => coveredIL r t || lamI r D S (sitesOfLams0 Γ r) t)
        (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  refine no_agreeing_model_of_rulesLLam sound hO hTW hty hS hP hF hEnv hAccept hr hcheck htrust
    hapart hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hcodes hLc ?_
  refine factsHoldExcept_mono (fun _ h => h) (fun t ht => ?_) hfacts
  simpa only [lamI_sitesOfLams_eq] using ht

/-- Combined equality + closure + extracted-lambda rules theorem under `FunCodes.classes`. -/
theorem no_agreeing_model_of_rulesLEqLam (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : (letI := FunCodes.classes; CodesFresh D S Γ r (lamsOf r)))
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1))
    {eqIds : List Id} (heq : (letI := FunCodes.classes; EqLaws G O P D S eqIds))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept
        (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M)
        (fun t => coveredILEq r eqIds t || lamI r D S (sitesOfLams Γ env r) t)
        (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  refine no_agreeing_model_of_rulesKEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs heq (keeps_codes hcodes) (X := lamClausesI r)
    (lamClausesI_sound_classes hO hty hS hP hEnv hDr hSr hΓr hEB hLc)
    (factsHoldExcept_of_cov' (fun _ h => h) (fun t assums hsub hc => by
      simp only [Bool.or_eq_true] at hc
      rcases hc with hl | hlam
      · exact .inl hl
      · exact .inr fun M hMK hsat => by
          have hLS := lamSites_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          have hSV := siteVarsOk_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          exact holds_lamI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls (siteEnvOk_of_lamEnvOk hLc) (siteTysOk_of_lamEnvOk hLc)
            hlam hsub M ⟨⟨hMK.1, hLS⟩, hSV⟩ hsat)
      (fun _ hx => hx) hfacts)

/-- Variant of `no_agreeing_model_of_rulesLEqLam` using `sitesOfLams0 Γ r`. -/
theorem no_agreeing_model_of_rulesLEqLam0 (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : (letI := FunCodes.classes; CodesFresh D S Γ r (lamsOf r)))
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1))
    {eqIds : List Id} (heq : (letI := FunCodes.classes; EqLaws G O P D S eqIds))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept
        (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M)
        (fun t => coveredILEq r eqIds t || lamI r D S (sitesOfLams0 Γ r) t)
        (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  refine no_agreeing_model_of_rulesLEqLam sound hO hTW hty hS hP hF hEnv hAccept hr hcheck htrust
    hapart hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hcodes hLc heq ?_
  refine factsHoldExcept_mono (fun _ h => h) (fun t ht => ?_) hfacts
  simpa only [lamI_sitesOfLams_eq] using ht

/-- Combined rules theorem under `FunCodes.classes`, unifying `coveredIL`, `lamI` over extracted
lambda sites, `dispatchedB`, `sameLambdaSitesB`, and `witnessB`. -/
theorem no_agreeing_model_of_rulesLLamExt (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : (letI := FunCodes.classes; CodesFresh D S Γ r (lamsOf r)))
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept
        (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M)
        (fun t => coveredIL r t || lamI r D S (sitesOfLams Γ env r) t ||
          extraRulesSitesB r D (sitesOfLams Γ env r) t)
        (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  refine no_agreeing_model_of_rulesK sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs (keeps_codes hcodes) (X := lamClausesI r)
    (lamClausesI_sound_classes hO hty hS hP hEnv hDr hSr hΓr hEB hLc)
    (factsHoldExcept_of_cov' (fun _ h => h) (fun t assums hsub hc => by
      simp only [Bool.or_eq_true] at hc
      rcases hc with (hl | hlam) | hextra
      · exact .inl hl
      · exact .inr fun M hMK hsat => by
          have hLS := lamSites_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          have hSV := siteVarsOk_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          exact holds_lamI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls (siteEnvOk_of_lamEnvOk hLc) (siteTysOk_of_lamEnvOk hLc)
            hlam hsub M ⟨⟨hMK.1, hLS⟩, hSV⟩ hsat
      · exact .inr fun M hMK hsat => by
          have hLS := lamSites_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          have hSV := siteVarsOk_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          exact holds_extraRulesSitesB hO hTW hty hS hP hEnv hDr hSr hΓr
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE (siteEnvOk_of_lamEnvOk hLc) (siteTysOk_of_lamEnvOk hLc)
            halls hWv hextra hsub M ⟨⟨hMK.1, hLS⟩, hSV⟩ hsat)
      (fun _ hx => hx) hfacts)

/-- Combined equality + closure + extracted-lambda + extra-rules theorem under `FunCodes.classes`. -/
theorem no_agreeing_model_of_rulesLEqLamExt (sound : LogosSound) (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hF : Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, (letI := FunCodes.classes; Intended G O P D S Γ env r M) →
      model_wf M → Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : (letI := FunCodes.classes; WitsV G O P D S Γ env r))
    {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D [] eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    (hcodes : (letI := FunCodes.classes; CodesFresh D S Γ r (lamsOf r)))
    (hLc : (letI := FunCodes.classes;
      ∀ q ∈ lamEnvs Γ env (lamsOf r), LamEnvOk D S Γ env (lamsOf r) q.2.1 q.2.2 q.1))
    {eqIds : List Id} (heq : (letI := FunCodes.classes; EqLaws G O P D S eqIds))
    (hfacts : (letI := FunCodes.classes;
      FactsHoldExcept
        (fun M => Intended G O P D S Γ env r M ∧ LamCodes D Γ env (lamsOf r) M)
        (fun t => coveredILEq r eqIds t || lamI r D S (sitesOfLams Γ env r) t ||
          extraRulesSitesB r D (sitesOfLams Γ env r) t)
        (extend r.base r.fresh) r.facts)) :
    (letI := FunCodes.classes;
     ∀ M, Agrees G O P D S Γ env M → LamCodes D Γ env (lamsOf r) M → ¬ Satisfies M r.base) := by
  letI := FunCodes.classes
  refine no_agreeing_model_of_rulesKEq sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs heq (keeps_codes hcodes) (X := lamClausesI r)
    (lamClausesI_sound_classes hO hty hS hP hEnv hDr hSr hΓr hEB hLc)
    (factsHoldExcept_of_cov' (fun _ h => h) (fun t assums hsub hc => by
      simp only [Bool.or_eq_true] at hc
      rcases hc with (hl | hlam) | hextra
      · exact .inl hl
      · exact .inr fun M hMK hsat => by
          have hLS := lamSites_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          have hSV := siteVarsOk_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          exact holds_lamI hO hTW hty hS hP hF hEnv
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE hEB halls (siteEnvOk_of_lamEnvOk hLc) (siteTysOk_of_lamEnvOk hLc)
            hlam hsub M ⟨⟨hMK.1, hLS⟩, hSV⟩ hsat
      · exact .inr fun M hMK hsat => by
          have hLS := lamSites_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          have hSV := siteVarsOk_of_lamCodes hLc hMK.1.1.2.1 hMK.2
          exact holds_extraRulesSitesB hO hTW hty hS hP hEnv hDr hSr hΓr
            (by simp only [intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin; exact hin.1)
            hbase hE (siteEnvOk_of_lamEnvOk hLc) (siteTysOk_of_lamEnvOk hLc)
            halls hWv hextra hsub M ⟨⟨hMK.1, hLS⟩, hSV⟩ hsat)
      (fun _ hx => hx) hfacts)

end TopRulesClasses

end Inox.Rules

