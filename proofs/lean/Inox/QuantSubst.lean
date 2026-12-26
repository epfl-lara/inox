/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Unfold
public import Inox.BodyInst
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
# Substitution under quantifiers

`eval_subst` (`Inox/Unfold.lean`) substitutes terms for constants in terms without binders. This
module extends it to terms whose binders are quantifiers (`quantOnly`), where the substituted
terms have no variables (`noVarB`): the variables that a quantifier binds are variables of the
model (`native_model_push`), which the substitution doesn't interpret (`push_setConsts`), and the
values of terms without variables don't depend on them (`eval_push_noVar`), so evaluation under
a quantifier commutes with the substitution as it does outside (`eval_substQ`).
-/

namespace Inox.Fresh

open SmtEval
open Smtm

/-! ## Variables and constants -/

theorem push_setConsts (M : SmtModel) (σ : List (native_String × SmtType × SmtValue))
    (s : native_String) (T : SmtType) (w : SmtValue) :
    native_model_push (setConsts M σ) s T w = setConsts (native_model_push M s T w) σ := by
  simp only [native_model_push, setConsts]
  congr 1
  funext k
  by_cases hk : k = { isVar := true, name := s, ty := T }
  · subst hk; simp
  · by_cases hv : k.isVar <;> simp [hv, hk]

theorem lookup_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)
    (a : native_String) (A : SmtType) :
    native_model_lookup (native_model_push M s T w) a A = native_model_lookup M a A := by
  simp [native_model_lookup, native_model_push, model_key]

theorem model_eval_apply_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    __smtx_model_eval_apply (native_model_push M s T w) = __smtx_model_eval_apply M := rfl

theorem map_diff_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    __smtx_map_diff (native_model_push M s T w) = __smtx_map_diff M := rfl

theorem seq_nth_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    __smtx_seq_nth (native_model_push M s T w) = __smtx_seq_nth M := by
  funext a b
  unfold __smtx_seq_nth __smtx_seq_nth_wrong
  simp only [lookup_push]

theorem dt_sel_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    __smtx_model_eval_dt_sel (native_model_push M s T w) = __smtx_model_eval_dt_sel M := by
  funext c dd n m a
  simp only [__smtx_model_eval_dt_sel, lookup_push, model_eval_apply_push]

/-- The value of a term without variables doesn't depend on the values of the variables. -/
theorem eval_push_noVar (s : native_String) (T : SmtType) (w : SmtValue) (M : SmtModel)
    (u : SmtTerm) (h : noVarB u = true) :
    __smtx_model_eval (native_model_push M s T w) u = __smtx_model_eval M u := by
  cases u
  case UConst a A => simp only [__smtx_model_eval, lookup_push]
  case Apply f x =>
    simp only [noVarB, Bool.and_eq_true] at h
    have ihf := eval_push_noVar s T w M f h.1
    have ihx := eval_push_noVar s T w M x h.2
    cases f
    all_goals
      (try simp only [__smtx_model_eval, model_eval_apply_push] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, model_eval_apply_push, dt_sel_push]
  case Var => simp [noVarB] at h
  case «forall» => simp [noVarB] at h
  case «exists» => simp [noVarB] at h
  case choice => simp [noVarB] at h
  case bind => simp [noVarB] at h
  all_goals
    simp only [noVarB, Bool.and_eq_true] at h
    simp only [__smtx_model_eval, lookup_push, model_eval_apply_push, map_diff_push, seq_nth_push,
      eval_push_noVar s T w M, h]
termination_by structural u

theorem bindingValues_push (s : native_String) (T : SmtType) (w : SmtValue) (M : SmtModel)
    {σ : List (native_String × SmtType × SmtTerm)} (hσ : ∀ e ∈ σ, noVarB e.2.2 = true) :
    bindingValues (native_model_push M s T w) σ = bindingValues M σ := by
  simp only [bindingValues]
  exact List.map_congr_left fun e he => by rw [eval_push_noVar s T w M _ (hσ e he)]

/-! ## Substitution -/

/-- Substituting terms without variables for constants, in a term whose binders are
quantifiers, gives the value of the term where those constants are interpreted as the values of
their terms, as `eval_subst`. -/
theorem eval_substQ {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true)
    (M : SmtModel) (t : SmtTerm) (hb : quantOnly t = true) :
    __smtx_model_eval M (substSmt σ t) =
      __smtx_model_eval (setConsts M (bindingValues M σ)) t := by
  have hu : ∀ e ∈ bindingValues M σ, Unreserved e.1 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (hσ e' he').1
  have hnv : ∀ e ∈ σ, noVarB e.2.2 = true := fun e he => (hσ e he).2.2
  cases t
  case UConst s T =>
    simp only [substSmt, __smtx_model_eval, lookup_setConsts, bindingOf_bindingValues]
    simp only [substConst, bindingOf]
    cases h : List.find? (fun e => e.1 == s && e.2.1 == T) σ <;>
      simp [__smtx_model_eval, native_model_lookup]
  case Apply f x =>
    simp only [quantOnly, Bool.and_eq_true] at hb
    have ihf := eval_substQ hσ M f hb.1
    have ihx := eval_substQ hσ M x hb.2
    cases f
    case UConst s T =>
      simp only [substSmt] at ihf ⊢
      rw [eval_apply_plain M (plainHead_substConst (fun e he => (hσ e he).2.1) s T), ihf, ihx]
      simp only [__smtx_model_eval, model_eval_apply_setConsts]
    all_goals
      simp only [substSmt] at ihf ⊢
      (try simp only [__smtx_model_eval, model_eval_apply_setConsts] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, model_eval_apply_setConsts, dt_sel_setConsts hu]
  case «forall» s T b =>
    simp only [quantOnly] at hb
    have key : ∀ w, __smtx_model_eval (native_model_push M s T w) (substSmt σ b) =
        __smtx_model_eval (native_model_push (setConsts M (bindingValues M σ)) s T w) b := by
      intro w
      rw [eval_substQ hσ _ b hb, bindingValues_push s T w M hnv, push_setConsts]
    simp only [substSmt, __smtx_model_eval]
    have hiff : (∀ v : SmtValue, __smtx_typeof_value v = T →
        __smtx_value_canonical M.usortDom v = true →
          __smtx_model_eval (native_model_push M s T v) (substSmt σ b) = .Boolean true) ↔
        (∀ v : SmtValue, __smtx_typeof_value v = T →
          __smtx_value_canonical (setConsts M (bindingValues M σ)).usortDom v = true →
            __smtx_model_eval (native_model_push (setConsts M (bindingValues M σ)) s T v) b =
              .Boolean true) :=
      ⟨fun h v a c => by rw [← key]; exact h v a c, fun h v a c => by rw [key]; exact h v a c⟩
    by_cases hc : ∀ v : SmtValue, __smtx_typeof_value v = T →
        __smtx_value_canonical M.usortDom v = true →
          __smtx_model_eval (native_model_push M s T v) (substSmt σ b) = .Boolean true
    · split
      · split
        · rfl
        · rename_i h; exact absurd (hiff.mp hc) h
      · rename_i h; exact absurd hc h
    · split
      · rename_i h; exact absurd h hc
      · split
        · rename_i h; exact absurd (hiff.mpr h) hc
        · rfl
  case «exists» s T b =>
    simp only [quantOnly] at hb
    have key : ∀ w, __smtx_model_eval (native_model_push M s T w) (substSmt σ b) =
        __smtx_model_eval (native_model_push (setConsts M (bindingValues M σ)) s T w) b := by
      intro w
      rw [eval_substQ hσ _ b hb, bindingValues_push s T w M hnv, push_setConsts]
    simp only [substSmt, __smtx_model_eval]
    have hiff : (∃ v : SmtValue, __smtx_typeof_value v = T ∧
        __smtx_value_canonical M.usortDom v = true ∧
          __smtx_model_eval (native_model_push M s T v) (substSmt σ b) = .Boolean true) ↔
        (∃ v : SmtValue, __smtx_typeof_value v = T ∧
          __smtx_value_canonical (setConsts M (bindingValues M σ)).usortDom v = true ∧
            __smtx_model_eval (native_model_push (setConsts M (bindingValues M σ)) s T v) b =
              .Boolean true) :=
      ⟨fun ⟨v, a, c, d⟩ => ⟨v, a, c, by rw [← key]; exact d⟩,
        fun ⟨v, a, c, d⟩ => ⟨v, a, c, by rw [key]; exact d⟩⟩
    by_cases hc : ∃ v : SmtValue, __smtx_typeof_value v = T ∧
        __smtx_value_canonical M.usortDom v = true ∧
          __smtx_model_eval (native_model_push M s T v) (substSmt σ b) = .Boolean true
    · split
      · split
        · rfl
        · rename_i h; exact absurd (hiff.mp hc) h
      · rename_i h; exact absurd hc h
    · split
      · rename_i h; exact absurd h hc
      · split
        · rename_i h; exact absurd (hiff.mpr h) hc
        · rfl
  case choice => simp [quantOnly] at hb
  case bind => simp [quantOnly] at hb
  all_goals
    simp only [quantOnly, Bool.and_eq_true] at hb
    simp only [substSmt, __smtx_model_eval, native_model_var_lookup, setConsts_var,
      model_eval_apply_setConsts, map_diff_setConsts, seq_nth_setConsts hu,
      lookup_setConsts_reserved hu head_div,
      lookup_setConsts_reserved hu head_mod, lookup_setConsts_reserved hu head_qdiv,
      eval_substQ hσ M, hb]
termination_by structural t

end Inox.Fresh
