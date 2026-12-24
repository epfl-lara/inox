/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Cpc.Proofs.RuleSupport.InstantiateSupport
import all Cpc.Proofs.RuleSupport.InstantiateSupport
public import Inox.Instantiate
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder

/-!
# Counterexamples of universal quantifiers

A counterexample of a quantifier `(forall ((x T)) F)` is a symbol `c` whose instance `F[c/x]`
holds only if the quantifier does: where the quantifier is false, `c` is a value at which `F` is
false, and any value otherwise. Such a value exists (`forall_counterexample`), and the instance at
it has the value of `F` at it (`instance_eval`), so that a model can always interpret a fresh `c`
as a counterexample (see `Inox/Justified.lean`).

It is a module, as `Inox/Instantiate.lean` is, to use the evaluation of a substitution of Logos.
-/

public section

namespace Inox.Skolem

open Eo
open SmtEval
open Smtm
open SubstituteTranslatabilitySupport

set_option linter.internalConstructors false

/-- The quantifier `(forall ((s T)) F)` of one variable. -/
@[expose] def forall1 (s : native_String) (T F : Term) : Term :=
  .Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons (.Var (.String s) T))
    .__eo_List_nil)) F

/-- Where a quantifier of one variable is not true, its body is not true at some value of the
sort of its variable. -/
theorem forall_counterexample {M : SmtModel} {s : native_String} {T F : Term}
    (h : __smtx_model_eval M (__eo_to_smt (forall1 s T F)) ≠ .Boolean true) :
    ∃ v, __smtx_typeof_value v = __eo_to_smt_type T ∧
      __smtx_value_canonical M.usortDom v = true ∧
      __smtx_model_eval (native_model_push M s (__eo_to_smt_type T) v) (__eo_to_smt F) ≠
        .Boolean true := by
  classical
  by_contra hno
  apply h
  have key : ¬ ∃ v, __smtx_typeof_value v = __eo_to_smt_type T ∧
      __smtx_value_canonical M.usortDom v = true ∧
      __smtx_model_eval (native_model_push M s (__eo_to_smt_type T) v)
        (SmtTerm.not (__eo_to_smt F)) = .Boolean true := by
    rintro ⟨v, hv, hc, hn⟩
    refine hno ⟨v, hv, hc, fun hF => ?_⟩
    rw [show __smtx_model_eval (native_model_push M s (__eo_to_smt_type T) v)
        (SmtTerm.not (__eo_to_smt F)) = __smtx_model_eval_not (__smtx_model_eval
          (native_model_push M s (__eo_to_smt_type T) v) (__eo_to_smt F)) from rfl, hF] at hn
    simp [__smtx_model_eval_not, native_not] at hn
  have hex : __smtx_model_eval M (SmtTerm.exists s (__eo_to_smt_type T)
      (SmtTerm.not (__eo_to_smt F))) = .Boolean false := by
    rw [__smtx_model_eval]
    exact dite_eq_right key
  show __smtx_model_eval_not (__smtx_model_eval M (SmtTerm.exists s (__eo_to_smt_type T)
      (SmtTerm.not (__eo_to_smt F)))) = .Boolean true
  rw [hex]
  rfl

end Inox.Skolem

end
