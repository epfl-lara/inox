/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SubstVar
public import Inox.Extend
public import Inox.Fresh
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
# A quantifier that implies another one by their instances

Two universal quantifiers of one variable of the same sort, `(forall ((s1 T)) b1)` and
`(forall ((s2 T)) b2)`, may name their variables differently and state their bodies differently,
such as the counterexample of a quantifier of a certificate and the refinement of the result of a
function. Where the instance of the first at a constant `k` that neither mentions implies the
instance of the second at `k` in every model, the first implies the second (`forall_imp_inst`):
a value at which the second fails is a value of `k` at which the first fails.
-/

namespace Inox.Fresh

open SmtEval
open Smtm
open Inox.Extend

theorem eval_not_def' (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (.not t) = __smtx_model_eval_not (__smtx_model_eval M t) := by
  simp only [__smtx_model_eval]

theorem eval_exists_true' {M : SmtModel} {s : native_String} {T : SmtType} {body : SmtTerm}
    (w : SmtValue) (hT : __smtx_typeof_value w = T)
    (hc : __smtx_value_canonical M.usortDom w = true)
    (hv : __smtx_model_eval (native_model_push M s T w) body = .Boolean true) :
    __smtx_model_eval M (.exists s T body) = .Boolean true := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) body = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  rw [dite_eq_left ⟨w, hT, hc, hv⟩]

theorem eval_exists_false' {M : SmtModel} {s : native_String} {T : SmtType} {body : SmtTerm}
    (h : ∀ w, __smtx_typeof_value w = T → __smtx_value_canonical M.usortDom w = true →
      __smtx_model_eval (native_model_push M s T w) body ≠ .Boolean true) :
    __smtx_model_eval M (.exists s T body) = .Boolean false := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) body = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  rw [dite_eq_right (fun ⟨w, hT, hc, hv⟩ => h w hT hc hv)]

/-- The value of the body of a quantifier at a value `w` of its variable is that of its instance
at a constant `k` that it doesn't mention, where `k` has the value `w`. -/
theorem eval_inst_setConst {kn : native_String} {T : SmtType} (hkn : Unreserved kn)
    (M : SmtModel) (w : SmtValue) {s : native_String} {b : SmtTerm} (hb : noBinder b = true)
    (hm : mentions kn T b = false) :
    __smtx_model_eval (setConst kn T M w) (substVar s T (.UConst kn T) b) =
      __smtx_model_eval (native_model_push M s T w) b := by
  rw [eval_substVar s T (k := .UConst kn T) rfl rfl _ b hb, eval_setConst_self, push_setConst,
    eval_setConst hkn _ w b hm]

/-- A universal quantifier holds at a term of the sort of its variable that mentions no
variable. -/
theorem forall_inst_term (hty : LogosTyping) {k : SmtTerm} {T : SmtType}
    {s : native_String} {b : SmtTerm} (hk : noVarB k = true) (hkp : plainHead k = true)
    (hkT : __smtx_typeof k = T) (hTn : T ≠ .None) (hb : noBinder b = true)
    (hty1 : __smtx_typeof (substVar s T k b) = .Bool)
    {M : SmtModel} (hwf : model_wf M)
    (h : __smtx_model_eval M (.not (.exists s T (.not b))) = .Boolean true) :
    __smtx_model_eval M (substVar s T k b) = .Boolean true := by
  obtain ⟨x, hx⟩ := eval_bool hty hwf hty1
  cases x
  · exfalso
    have hx' := hx
    rw [eval_substVar s T hk hkp M b hb] at hx'
    obtain ⟨hkT', hkc⟩ := hty.1 M k hwf (by rw [hkT]; exact hTn)
    rw [hkT] at hkT'
    have he : __smtx_model_eval M (.exists s T (.not b)) = .Boolean true :=
      eval_exists_true' _ hkT' hkc (by
        simp [__smtx_model_eval, hx', __smtx_model_eval_not, native_not])
    rw [eval_not_def', he] at h
    cases h
  · exact hx

/-- A quantifier of one variable implies another of the same sort where, in every model, the
instance of the first at a constant that neither mentions implies the instance of the second at
it. -/
theorem forall_imp_inst (hty : LogosTyping) {kn : native_String} {T : SmtType}
    (hkn : Unreserved kn) {s1 s2 : native_String} {b1 b2 : SmtTerm}
    (hb1 : noBinder b1 = true) (hb2 : noBinder b2 = true)
    (hm1 : mentions kn T b1 = false) (hm2 : mentions kn T b2 = false)
    (hty1 : __smtx_typeof (substVar s1 T (.UConst kn T) b1) = .Bool)
    (hent : ∀ M, model_wf M →
      __smtx_model_eval M (substVar s1 T (.UConst kn T) b1) = .Boolean true →
      __smtx_model_eval M (substVar s2 T (.UConst kn T) b2) = .Boolean true)
    {M : SmtModel} (hwf : model_wf M)
    (h : __smtx_model_eval M (.not (.exists s1 T (.not b1))) = .Boolean true) :
    __smtx_model_eval M (.not (.exists s2 T (.not b2))) = .Boolean true := by
  classical
  -- no value of the variable makes the body of the first false
  have h1 : ∀ w, __smtx_typeof_value w = T → __smtx_value_canonical M.usortDom w = true →
      __smtx_model_eval (native_model_push M s1 T w) (.not b1) ≠ .Boolean true := by
    intro w hwT hwc hn
    have he : __smtx_model_eval M (.exists s1 T (.not b1)) = .Boolean true :=
      eval_exists_true' w hwT hwc hn
    rw [eval_not_def', he] at h
    cases h
  have hex : __smtx_model_eval M (.exists s2 T (.not b2)) = .Boolean false := by
    refine eval_exists_false' fun w hwT hwc hn => ?_
    have hwf' := wf_setConst (s := kn) hwf hwT hwc
    -- the instance of the first at `k`, with the value `w`, holds
    obtain ⟨x, hx⟩ := eval_bool hty hwf' hty1
    have hx' := hx
    rw [eval_inst_setConst hkn M w hb1 hm1] at hx'
    cases x
    · apply h1 w hwT hwc
      simp only [__smtx_model_eval, hx']
      rfl
    · have h2 := hent _ hwf' hx
      rw [eval_inst_setConst hkn M w hb2 hm2] at h2
      simp only [__smtx_model_eval, h2] at hn
      cases hn
  rw [eval_not_def', hex]
  rfl

end Inox.Fresh
