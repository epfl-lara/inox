/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.Sound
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
# The lemmas of the kinds that read the paths, in the intended model

The lemmas of `Inox/Reached/Sound.lean` (`unreach_sound`, `guardedEq_sound`, `assumed_sound`, …)
are about any model where the paths `p` have their meanings (`Ctx`) and the activation literals
`J` imply that their calls give values (`Inv`). In the intended model, a target of an `Enables`
step means that the calls of the instances that it starts give values, or that one of its blockers
holds (`StartMeans`).

The paths of that model are those of `Inox/Rules/Enables.lean` for these meanings (`pathsI`,
`ctx_sem`): the definitions of the steps, the calls of the query, and the blockers of the targets
that mean them, and, as `J`, the calls that the starts of the others and the paths give values to (`callsI`). With them, these lemmas hold in the
intended models as they are (`ctx_intended`, `inv_callsI`), and so do the clauses of the kinds
that they decide.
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

set_option linter.unusedSectionVars false

section Sound
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem eval_and_sides {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.and x y) = SmtValue.Boolean true) :
    __smtx_model_eval M x = SmtValue.Boolean true ∧ __smtx_model_eval M y = SmtValue.Boolean true := by
  simp only [__smtx_model_eval] at h
  cases hx : __smtx_model_eval M x <;> cases hy : __smtx_model_eval M y <;>
    simp_all [__smtx_model_eval_and, SmtEval.native_and]

/-- What `upsOf` finds holds where the literal does. -/
theorem upsOf_true {M : SmtModel} {E : List (SmtTerm × List SmtTerm)}
    (hE : ∀ q ∈ E, q.2 ≠ [] → __smtx_model_eval M q.1 = SmtValue.Boolean true →
      ∃ b ∈ q.2, __smtx_model_eval M b = SmtValue.Boolean true) (n : Nat) (b : SmtTerm) :
    __smtx_model_eval M b = SmtValue.Boolean true →
      ∀ u ∈ upsOf E n b, __smtx_model_eval M u = SmtValue.Boolean true := by
  induction n generalizing b with
  | zero =>
    intro hb u hu
    simp only [upsOf, List.mem_singleton] at hu
    exact hu ▸ hb
  | succ n ih =>
    intro hb u hu
    unfold upsOf at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hb
    split at hu
    · obtain ⟨hx, hy⟩ := eval_and_sides hb
      exact (List.mem_append.mp hu).elim (ih _ hx u) (ih _ hy u)
    · split at hu
      · next hf =>
        have hq := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [decide_eq_true_eq] at he
        obtain ⟨c', hc', hv⟩ := hE _ hq (by simp) (he ▸ hb)
        rw [List.mem_singleton.mp hc'] at hv
        exact ih _ hv u hu
      · cases hu

/-- The literals of `commonEnab` hold only where what it gives them does. -/
theorem commonEnab_true {M : SmtModel} {E : List (SmtTerm × List SmtTerm)}
    (hE : ∀ q ∈ E, q.2 ≠ [] → __smtx_model_eval M q.1 = SmtValue.Boolean true →
      ∃ b ∈ q.2, __smtx_model_eval M b = SmtValue.Boolean true) :
    ∀ q ∈ commonEnab E, __smtx_model_eval M q.1 = SmtValue.Boolean true →
      ∃ b ∈ q.2, __smtx_model_eval M b = SmtValue.Boolean true := by
  intro q hq hv
  obtain ⟨⟨t, l⟩, hq0, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  · next b b' bs =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hq
    refine ⟨u, List.mem_singleton_self _, ?_⟩
    obtain ⟨c, hc, hcv⟩ := hE _ hq0 (by simp) hv
    rcases List.mem_cons.mp hc with rfl | hc
    · exact upsOf_true hE _ _ hcv u (List.mem_of_find?_eq_some hu)
    · have h := List.find?_some hu
      have h := List.all_eq_true.mp h _ (List.mem_map_of_mem hc)
      exact upsOf_true hE _ _ hcv u (List.contains_iff_mem.mp h)
  · cases hq

/-- The paths of the intended model have their meanings in the intended models of the clauses of
the steps. -/
theorem ctx_intended (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hM : Intended G O P D S Γ env r M) (hnd : (targetsOf r.fresh).Nodup) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls) :
    Ctx G O P D S Γ env (pathsI r) M :=
  let hC := ctx_sem (all := r.fresh) (cands := startCands r) hM.1
    (fun _st hst _t ht => hsub (clause_mem_extend hst ht)) hsat hnd (fun _ h => h)
    hM.2 hbase hE halls
  { hC with
    enab := fun q hq hne hv => (List.mem_append.mp hq).elim (fun h => hC.enab q h hne hv) fun h =>
      commonEnab_true hC.enab q h hv
    known := kSound_baseLits hty hsat.1 fun t ht => hsat.2 t (hsub ht) }

/-- The guards of `callsI` imply that their calls give values, in the intended models. -/
theorem inv_callsI [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e) {M : SmtModel} (hM : Intended G O P D S Γ env r M)
    (hC : Ctx G O P D S Γ env (pathsI r) M) : Inv G O P D S M (callsI r) :=
  inv_guardedCallsOn hO hTW hty hS hP hEnv hDr hSr hEB hC (inv_startsI hM)

end Sound

end Inox.Rules
