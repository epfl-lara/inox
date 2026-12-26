/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QuantSubst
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
# Instances of quantifiers at constants

`substVar s T k b` puts the term `k` in place of the variable `s` of sort `T` in `b`. Where `b` has
no binder and `k` no variable, the value of the instance is that of `b` with the variable bound to
the value of `k` (`eval_substVar`), so the instance of a universal quantifier that holds, at a
constant of the sort of its variable in a model, holds (`forall_inst`).
-/

namespace Inox.Fresh

open SmtEval
open Smtm

theorem var_push_self (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    native_model_var_lookup (native_model_push M s T w) s T = w := by
  simp [native_model_var_lookup, native_model_push]

theorem var_push_other (M : SmtModel) {s x : native_String} {T X : SmtType} (w : SmtValue)
    (h : ¬(x = s ∧ X = T)) :
    native_model_var_lookup (native_model_push M s T w) x X = native_model_var_lookup M x X := by
  simp only [native_model_var_lookup, native_model_push, SmtModelKey.mk.injEq, true_and]
  rw [ite_eq_right h]

/-- The value of an instance of a term without binders at a term without variables is that of the
term with its variable bound to the value of that term. -/
theorem eval_substVar (s : native_String) (T : SmtType) {k : SmtTerm} (hk : noVarB k = true)
    (hkp : plainHead k = true) (M : SmtModel) (t : SmtTerm) (hb : noBinder t = true) :
    __smtx_model_eval M (substVar s T k t) =
      __smtx_model_eval (native_model_push M s T (__smtx_model_eval M k)) t := by
  cases t
  case UConst a A => simp only [substVar, __smtx_model_eval, lookup_push]
  case Var x X =>
    simp only [substVar]
    by_cases h : x = s ∧ X = T
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ↓reduceIte, __smtx_model_eval, var_push_self]
    · simp only [h, ↓reduceIte, __smtx_model_eval, var_push_other M _ h]
  case Apply f x =>
    simp only [noBinder, Bool.and_eq_true] at hb
    have ihf := eval_substVar s T hk hkp M f hb.1
    have ihx := eval_substVar s T hk hkp M x hb.2
    cases f
    case Var y Y =>
      simp only [substVar] at ihf ⊢
      rw [eval_apply_plain M (f := if y = s ∧ Y = T then k else .Var y Y)
        (by split <;> simp_all [plainHead]), ihf, ihx]
      simp only [__smtx_model_eval, model_eval_apply_push]
    all_goals
      simp only [substVar] at ihf ⊢
      (try simp only [__smtx_model_eval, model_eval_apply_push] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, model_eval_apply_push, dt_sel_push]
  case «forall» => simp [noBinder] at hb
  case «exists» => simp [noBinder] at hb
  case choice => simp [noBinder] at hb
  case bind => simp [noBinder] at hb
  all_goals
    simp only [noBinder, Bool.and_eq_true] at hb
    simp only [substVar, __smtx_model_eval, lookup_push, model_eval_apply_push, map_diff_push,
      seq_nth_push, eval_substVar s T hk hkp M, hb]
termination_by structural t

/-- The instance of a universal quantifier that holds, at a constant of the sort of its variable
in a model, holds. -/
theorem forall_inst {M : SmtModel} (hwf : model_wf M) {s : native_String} {T : SmtType}
    {b : SmtTerm} (hb : noBinder b = true) {kn : native_String}
    (hT : __smtx_type_wf T = true)
    (hbool : ∀ w, __smtx_typeof_value w = T → __smtx_value_canonical M.usortDom w = true →
      ∃ x, __smtx_model_eval (native_model_push M s T w) b = SmtValue.Boolean x)
    (h : __smtx_model_eval M (.not (.exists s T (.not b))) = SmtValue.Boolean true) :
    __smtx_model_eval M (substVar s T (.UConst kn T) b) = SmtValue.Boolean true := by
  rw [eval_substVar s T (k := .UConst kn T) rfl rfl M b hb]
  have hkT := hwf.1 false kn T hT
  have hkc := hwf.2.1 false kn T hT
  simp only [__smtx_model_eval] at hkT hkc ⊢
  set w := native_model_lookup M kn T
  obtain ⟨x, hx⟩ := hbool w hkT hkc
  rw [hx]
  cases x
  · exfalso
    have he : __smtx_model_eval M (.exists s T (.not b)) = .Boolean true := by
      classical
      show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
          __smtx_value_canonical M.usortDom w = true ∧
          __smtx_model_eval (native_model_push M s T w) (.not b) = .Boolean true)
        then SmtValue.Boolean true else SmtValue.Boolean false) = _
      rw [dite_eq_left ⟨w, hkT, hkc, by simp only [__smtx_model_eval, hx]; rfl⟩]
    rw [show __smtx_model_eval M (.not (.exists s T (.not b))) =
      __smtx_model_eval_not (__smtx_model_eval M (.exists s T (.not b))) from rfl, he] at h
    cases h
  · rfl

/-- Putting a term without binders in place of a variable of a term without binders leaves no
binders. -/
theorem noBinder_substVar (s : native_String) (T : SmtType) {k : SmtTerm}
    (hk : noBinder k = true) (t : SmtTerm) (h : noBinder t = true) :
    noBinder (substVar s T k t) = true := by
  cases t
  case Var x X =>
    simp only [substVar]
    split
    · exact hk
    · rfl
  all_goals
    simp_all [noBinder, substVar, noBinder_substVar s T hk]
termination_by structural t

/-- The instance of a universal quantifier of two variables that holds, at constants of the sorts
of its variables in a model, holds. -/
theorem forall2_inst {M : SmtModel} (hwf : model_wf M) {s1 s2 : native_String} {T1 T2 : SmtType}
    {b : SmtTerm} (hb : noBinder b = true) {k1 k2 : native_String}
    (hT1 : __smtx_type_wf T1 = true) (hT2 : __smtx_type_wf T2 = true)
    (hbool : ∀ w1 w2, __smtx_typeof_value w1 = T1 →
      __smtx_value_canonical M.usortDom w1 = true → __smtx_typeof_value w2 = T2 →
      __smtx_value_canonical M.usortDom w2 = true →
      ∃ x, __smtx_model_eval (native_model_push (native_model_push M s1 T1 w1) s2 T2 w2) b =
        SmtValue.Boolean x)
    (h : __smtx_model_eval M (.not (.exists s1 T1 (.exists s2 T2 (.not b)))) =
      SmtValue.Boolean true) :
    __smtx_model_eval M (substVar s1 T1 (.UConst k1 T1) (substVar s2 T2 (.UConst k2 T2) b)) =
      SmtValue.Boolean true := by
  rw [eval_substVar s1 T1 (k := .UConst k1 T1) rfl rfl M _
    (noBinder_substVar s2 T2 rfl b hb)]
  rw [eval_substVar s2 T2 (k := .UConst k2 T2) rfl rfl _ b hb]
  have hk1T := hwf.1 false k1 T1 hT1
  have hk1c := hwf.2.1 false k1 T1 hT1
  have hk2T := hwf.1 false k2 T2 hT2
  have hk2c := hwf.2.1 false k2 T2 hT2
  simp only [__smtx_model_eval, lookup_push] at hk1T hk1c hk2T hk2c ⊢
  set w1 := native_model_lookup M k1 T1
  set w2 := native_model_lookup M k2 T2
  obtain ⟨x, hx⟩ := hbool w1 w2 hk1T hk1c hk2T hk2c
  rw [hx]
  cases x
  · exfalso
    have he2 : __smtx_model_eval (native_model_push M s1 T1 w1) (.exists s2 T2 (.not b)) =
        .Boolean true := by
      classical
      show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T2 ∧
          __smtx_value_canonical (native_model_push M s1 T1 w1).usortDom w = true ∧
          __smtx_model_eval (native_model_push (native_model_push M s1 T1 w1) s2 T2 w)
            (.not b) = .Boolean true)
        then SmtValue.Boolean true else SmtValue.Boolean false) = _
      rw [dite_eq_left ⟨w2, hk2T, by rw [show (native_model_push M s1 T1 w1).usortDom = M.usortDom from rfl]; exact hk2c,
        by simp only [__smtx_model_eval, hx]; rfl⟩]
    have he : __smtx_model_eval M (.exists s1 T1 (.exists s2 T2 (.not b))) = .Boolean true := by
      classical
      show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T1 ∧
          __smtx_value_canonical M.usortDom w = true ∧
          __smtx_model_eval (native_model_push M s1 T1 w) (.exists s2 T2 (.not b)) =
            .Boolean true)
        then SmtValue.Boolean true else SmtValue.Boolean false) = _
      rw [dite_eq_left ⟨w1, hk1T, hk1c, he2⟩]
    rw [show __smtx_model_eval M (.not (.exists s1 T1 (.exists s2 T2 (.not b)))) =
      __smtx_model_eval_not (__smtx_model_eval M (.exists s1 T1 (.exists s2 T2 (.not b))))
        from rfl, he] at h
    cases h
  · rfl

end Inox.Fresh
