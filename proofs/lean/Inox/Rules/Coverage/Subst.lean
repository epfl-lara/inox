/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Horn
public import Inox.Reached.Steps
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Chains of clauses, with the definitions of the steps in place

A fact `(=> g φ)` may name by symbols of the steps what the clauses state of their definitions:
the failures of two applications that a `Witness` fact compares, `fails!0`, are the applications
of the function of failures that a clause of the intended model compares, and the symbol `differ`
of the witness is defined under the blocker `g` of the fact. `hornSubst` puts in `φ` the
definitions of the steps without a guard (`plainBindings`) and those that `g` guards
(`guardedBindings`), and asks `hornFact` of what results. `hornSubst_sound` proves it as
`guardedSubst_sound` proves `guardedSubst`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge

set_option linter.internalConstructors false

/-- The definitions that hold where `g` does: those of the steps without a guard, and those that
`g` guards. -/
def substBindings (fresh : List Step) (g : Term) : List (native_String × SmtType × SmtTerm) :=
  guardedBindings fresh g ++ plainBindings fresh

/-- The fact `(=> g φ)` follows along the chains of `C` from `g` once the definitions that hold
where `g` does are in place in `φ`. -/
def hornSubst (fresh : List Step) (C : List SmtTerm) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let σ := substBindings fresh g
    !σ.isEmpty && decide (__smtx_typeof (__eo_to_smt φ) = .Bool) &&
      substNB σ (σ.length + 1) (__eo_to_smt φ) &&
      hornFact C (.imp (__eo_to_smt g) (substN σ (σ.length + 1) (__eo_to_smt φ)))
  | _ => false

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

/-- What `hornSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem hornSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true) {t : Term}
    (h : hornSubst r.fresh C t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold hornSubst at h
  split at h
  · next g φ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, hφ⟩, hnb⟩, hh⟩ := h
    have he := hornFact_sound hty hsat.1 hC hh
    have hg : __smtx_typeof (__eo_to_smt g) = SmtType.Bool := by
      simp only [hornFact, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hh.1.1
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hg
    obtain ⟨bφ, hbφ⟩ := eval_bool hty hsat.1 hφ
    show __smtx_model_eval M (__eo_to_smt (mkImp g φ)) = _
    rw [eo_to_smt_mkImp]
    cases bg
    · simp only [__smtx_model_eval, hbg, hbφ]
      cases bφ <;> rfl
    · have hσ : ∀ e ∈ substBindings r.fresh g, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
          M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
        intro e he'
        rcases List.mem_append.mp he' with he' | he'
        · obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he'
          cases st <;> simp only [reduceCtorEq] at hb
          rename_i c g' u
          split at hb
          · next hgg =>
            have hgg : g' = g := beq_iff_eq.mp hgg
            subst hgg
            have hcl := hsat.2 _ (hsub (clause_mem_extend
              (t := Extend.mkImp g' (Extend.mkEq c u)) hst (List.mem_singleton.mpr rfl)))
            rw [eo_to_smt_mkImp] at hcl
            simp only [__smtx_model_eval, hbg] at hcl
            rcases imp_true hcl with h' | h'
            · cases h'
            · exact defBinding_sound hty hsat.1 hb (by rw [eo_to_smt_mkEq]; exact h')
          · cases hb
        · obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he'
          cases st <;> simp only [reduceCtorEq] at hb
          rename_i c u
          exact defBinding_sound hty hsat.1 hb
            (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c u) hst
              (List.mem_singleton.mpr rfl))))
      have hs := eval_substN hσ _ _ hnb
      simp only [__smtx_model_eval, hbg, hs, hbφ] at he ⊢
      exact he
  · cases h

end Inox.Rules.Coverage
