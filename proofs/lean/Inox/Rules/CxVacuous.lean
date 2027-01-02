/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Justified
public import Inox.ClassCodes
public import Inox.QuantSubst
public import Inox.Bridge.Binders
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
# Counterexamples whose quantifiers the base clauses make true or whose instances they make false

A counterexample of a quantifier `q` of the query, at the symbol `k`, with the instance `ψ`, is one
(`Justified.CxOk`) where `ψ` is true only where `q` is. Whatever `k` is, that holds where the base
clauses make `ψ` false, and where `q` is `(forall s (=> A B))` with an antecedent `A` that has no
variable, it holds where the base clauses make `A` or `ψ` false: where `A` is false, `q` is true.
So where the base clauses entail `(not ψ)`, or `(or (not A) (not ψ))` (`cxVacB`), the
counterexample is one in each model of the base clauses (`cx_of_vac`).
-/

namespace Inox.Justified

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

/-- The base clauses `base` make the instance `ψs` false, or make false `ψs` or the antecedent,
without variables, of the quantifier `qs`, `(forall s (=> A B))`. -/
def vacForm : SmtTerm → Option (native_String × SmtType × SmtTerm × SmtTerm)
  | .not (.exists s T (.not (.imp A B))) => some (s, T, A, B)
  | _ => none

theorem vacForm_eq {qs : SmtTerm} {s : native_String} {T : SmtType} {A B : SmtTerm}
    (h : vacForm qs = some (s, T, A, B)) : qs = .not (.exists s T (.not (.imp A B))) := by
  unfold vacForm at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  · cases h

def vacSkolemB (base : List SmtTerm) (qs ψs : SmtTerm) : Bool :=
  entailedBy [] base [] (.not ψs) ||
  match vacForm qs with
  | some (_, _, A, B) =>
    noVarB A && decide (__smtx_typeof B = .Bool) &&
      entailedBy [] base [] (.or (.not A) (.not ψs))
  | none => false

/-- Each counterexample instance is one that `vacSkolemB` accepts. -/
def cxVacB (r : TermSteps) : Term × Term × Term × Term → Bool :=
  fun (_, _, q, ψ) => vacSkolemB (r.base.map __eo_to_smt) (__eo_to_smt q) (__eo_to_smt ψ)

/-- Where the base clauses hold, the instance that `vacSkolemB` accepts is true only where the
quantifier is. -/
theorem vacSkolemB_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {base : List SmtTerm} {qs ψs : SmtTerm}
    (hB : ∀ c ∈ base, __smtx_model_eval M c = SmtValue.Boolean true)
    (h : vacSkolemB base qs ψs = true)
    (hψ : __smtx_model_eval M ψs = SmtValue.Boolean true) :
    __smtx_model_eval M qs = SmtValue.Boolean true := by
  have hgood : Good [] M := fun _ he => absurd he List.not_mem_nil
  have hK : KSound M [] := fun _ hp => absurd hp List.not_mem_nil
  unfold vacSkolemB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hn := entailedBy_sound hty hgood hwf hB hK h
    simp only [__smtx_model_eval, hψ] at hn
    cases hn
  · cases hf : vacForm qs with
    | none => simp [hf] at h
    | some f =>
      obtain ⟨s, T, A, B⟩ := f
      rw [vacForm_eq hf]
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hA, hBt⟩, hent⟩ := h
      have hn := entailedBy_sound hty hgood hwf hB hK hent
      have hAf : __smtx_model_eval M A = SmtValue.Boolean false := by
        simp only [__smtx_model_eval, hψ] at hn
        revert hn
        generalize __smtx_model_eval M A = a
        cases a <;> simp [__smtx_model_eval_or, __smtx_model_eval_not, native_not, native_or]
      have hno : ¬ ∃ w : SmtValue, __smtx_typeof_value w = T ∧
          __smtx_value_canonical M.usortDom w = true ∧
          __smtx_model_eval (native_model_push M s T w) (.not (.imp A B)) =
            SmtValue.Boolean true := by
        rintro ⟨w, hwT, hwc, hw⟩
        obtain ⟨b, hb⟩ := eval_bool hty (wf_push hwf s hwT hwc) hBt
        simp only [__smtx_model_eval, eval_push_noVar s T w M A hA, hAf, hb] at hw
        cases b <;> simp [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
          native_not, native_or] at hw
      have he : __smtx_model_eval M (.exists s T (.not (.imp A B))) = SmtValue.Boolean false := by
        classical
        show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
            __smtx_value_canonical M.usortDom w = true ∧
            __smtx_model_eval (native_model_push M s T w) (.not (.imp A B)) = .Boolean true)
          then SmtValue.Boolean true else SmtValue.Boolean false) = _
        rw [dite_eq_right_of_eq_false (eq_false hno)]
      show __smtx_model_eval_not (__smtx_model_eval M (.exists s T (.not (.imp A B)))) = _
      rw [he]
      rfl

/-- Where the base clauses hold, a counterexample of `cxVacB` is one. -/
theorem cx_of_vac (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hwf : model_wf M)
    {c k q ψ : Term} (h : cxVacB r (c, k, q, ψ) = true)
    (hB : ∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true)
    (hψ : __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true) :
    __smtx_model_eval M (__eo_to_smt q) = SmtValue.Boolean true :=
  vacSkolemB_sound hty hwf (fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hB a ha) h hψ

end Inox.Justified
