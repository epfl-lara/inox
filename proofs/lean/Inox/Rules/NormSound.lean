/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Steps
public import Inox.Rules.Norm
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Terms with the definitions of the certificate in place mean the same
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
set_option linter.concreteInstances false

section Sound
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env}

theorem ne_regLan_of_valueSortB (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t : SmtTerm}
    (h : valueSortB t = true) (r : SmtRegLan) : __smtx_model_eval M t ≠ .RegLan r := by
  simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  intro he
  have ht := (hty.1 M t hw h.1).1
  rw [he] at ht
  exact h.2 (by simpa [__smtx_typeof_value] using ht.symm)

/-- A call stays one with arguments of the same values. -/
theorem Called.congr_args {M : SmtModel} {a : native_String} {A : SmtType} {us us' : List SmtTerm}
    (h : Called G O P D S M (spine (.UConst a A) us))
    (he : us.map (__smtx_model_eval M) = us'.map (__smtx_model_eval M)) :
    Called G O P D S M (spine (.UConst a A) us') := by
  obtain ⟨s, hs, us0, vs, hc, hus, hvs, hres⟩ := h
  have hh := congrArg smtHead hc
  have ha := congrArg smtArgs hc
  rw [smtHead_uconst_spine, smtHead_uconst_spine] at hh
  rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at ha
  subst ha
  exact ⟨s, hs, us', vs, by rw [hh], he ▸ hus, hvs, hres⟩

/-- A call stays one with a function value of the same value. -/
theorem Called.congr_head {M : SmtModel} {a : native_String} {A : SmtType} {u u' : SmtTerm}
    {us : List SmtTerm} (h : Called G O P D S M (spine (.UConst a A) (u :: us)))
    (he : __smtx_model_eval M u = __smtx_model_eval M u') :
    Called G O P D S M (spine (.UConst a A) (u' :: us)) :=
  Called.congr_args h (by simp only [List.map_cons, he])

/-- The definitions of `p` have the values of their constants. -/
theorem binds_sound {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hty : LogosTyping) : ∀ e ∈ p.binds, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
  intro e he
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp he
  split at he
  · next s T hs =>
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have h := hctx.defs d hd
      rw [hs] at h
      exact ⟨⟨hc.1.1.1, hc.1.2⟩, eval_eq_true_eq h (ne_regLan_of_valueSortB hty hctx.wf hc.2)⟩
    · cases he
  · cases he

theorem eval_normT {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), __smtx_model_eval M (normT σ n t) = __smtx_model_eval M t
  | 0, _ => rfl
  | n + 1, t => by
    unfold normT
    split
    · next hnb =>
      dsimp only
      split
      · rfl
      · rw [eval_normT hσ n, eval_subst (fun e he => (hσ e he).1) M _ hnb]
        rw [setConsts_self]
        intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact (hσ e' he').2
    · rfl

theorem eval_norm {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    (t : SmtTerm) : __smtx_model_eval M (p.norm t) = __smtx_model_eval M t :=
  (eval_flatT M _).trans (eval_normT (binds_sound hctx hty) 8 t)

/-- Terms that `Paths.same` relates have the same value where `K` holds. -/
theorem eval_same {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t u : SmtTerm} (h : p.same K t u = true) :
    __smtx_model_eval M t = __smtx_model_eval M u := by
  simp only [Paths.same, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [← eval_norm hctx hty t, h, eval_norm hctx hty]
  · rw [← eval_norm hctx hty t, ← eval_red hty hctx.wf hK, h, eval_red hty hctx.wf hK,
      eval_norm hctx hty]

/-- A call stays one with arguments of the same values, and only then is one. -/
theorem called_map {M : SmtModel} {f : SmtTerm → SmtTerm}
    (hf : ∀ t, __smtx_model_eval M (f t) = __smtx_model_eval M t) {c : SmtTerm} :
    Called G O P D S M (spine (smtHead c) ((smtArgs c).map f)) ↔ Called G O P D S M c := by
  have he : (smtArgs c).map (__smtx_model_eval M) =
      ((smtArgs c).map f).map (__smtx_model_eval M) := by
    rw [List.map_map]
    exact List.map_congr_left fun t _ => (hf t).symm
  constructor
  · intro h
    obtain ⟨s, -, us, -, hc, -⟩ := id h
    have hh : smtHead c = .UConst (nm s.name) (s.toDef D).ty := by
      have := congrArg smtHead hc
      rw [smtHead_spine, smtHead_uconst_spine] at this
      rw [← this, smtHead_smtHead]
    rw [hh] at h
    have := Called.congr_args h he.symm
    rwa [← hh, spine_smtHead_smtArgs] at this
  · intro h
    obtain ⟨s, -, us, -, hc, -⟩ := id h
    have hh : smtHead c = .UConst (nm s.name) (s.toDef D).ty := by rw [hc, smtHead_uconst_spine]
    rw [← spine_smtHead_smtArgs c, hh] at h
    rw [hh]
    exact Called.congr_args h he

/-- The definitions in the arguments of a call don't change whether it gives a value. -/
theorem called_normCall {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hty : LogosTyping) {c : SmtTerm} :
    Called G O P D S M (p.normCall c) ↔ Called G O P D S M c :=
  called_map (eval_norm hctx hty)

/-- The literals of `K` hold with the definitions of constants in place. -/
theorem kSound_withNorm {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (p.withNorm K) := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · exact hK k hk
  · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
    exact (eval_norm hctx hty k.1).trans (hK k hk')

/-- The calls of `J` give values under their guards with the definitions of constants in place. -/
theorem inv_normCalls {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) :
    Inv G O P D S M (J ++ J.map fun j => (j.1, p.normCall j.2)) := by
  intro j hj hv
  rcases List.mem_append.mp hj with hj | hj
  · exact hJ j hj hv
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
    exact (called_normCall hctx hty).mpr (hJ j' hj' hv)

end Sound

end Inox.Rules
