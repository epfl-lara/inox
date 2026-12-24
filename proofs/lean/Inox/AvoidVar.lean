/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QuantSubst
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Terms that don't read a variable

`eval_push_noVar` (`Inox/QuantSubst.lean`) says that the value of a term without variables doesn't
depend on those of the variables. A term of a quantifier has the variables that it binds: `avoidK k`
says that a term reads the variable `k` nowhere but under a binder of `k`, and then its value
doesn't depend on that of `k` (`eval_push_avoid`). This is what instantiating a quantifier at a
term that has quantifiers of other variables needs.
-/

namespace Inox.Fresh

open SmtEval
open Smtm

set_option linter.internalConstructors false

/-- Whether the term reads the variable `k` nowhere but under a binder of `k`. -/
def avoidK (k : native_String × SmtType) : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => avoidK k x1 && avoidK k x2
  | .Var s T => decide ((s, T) ≠ k)
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst _ _ => true
  | .ite x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .not x1 => avoidK k x1
  | .or x1 x2 => avoidK k x1 && avoidK k x2
  | .and x1 x2 => avoidK k x1 && avoidK k x2
  | .imp x1 x2 => avoidK k x1 && avoidK k x2
  | .xor x1 x2 => avoidK k x1 && avoidK k x2
  | .eq x1 x2 => avoidK k x1 && avoidK k x2
  | ._at_purify x1 => avoidK k x1
  | .plus x1 x2 => avoidK k x1 && avoidK k x2
  | .neg x1 x2 => avoidK k x1 && avoidK k x2
  | .mult x1 x2 => avoidK k x1 && avoidK k x2
  | .lt x1 x2 => avoidK k x1 && avoidK k x2
  | .leq x1 x2 => avoidK k x1 && avoidK k x2
  | .gt x1 x2 => avoidK k x1 && avoidK k x2
  | .geq x1 x2 => avoidK k x1 && avoidK k x2
  | .to_real x1 => avoidK k x1
  | .to_int x1 => avoidK k x1
  | .is_int x1 => avoidK k x1
  | .abs x1 => avoidK k x1
  | .uneg x1 => avoidK k x1
  | .div x1 x2 => avoidK k x1 && avoidK k x2
  | .mod x1 x2 => avoidK k x1 && avoidK k x2
  | .divisible x1 x2 => avoidK k x1 && avoidK k x2
  | .int_pow2 x1 => avoidK k x1
  | .int_log2 x1 => avoidK k x1
  | .div_total x1 x2 => avoidK k x1 && avoidK k x2
  | .mod_total x1 x2 => avoidK k x1 && avoidK k x2
  | .select x1 x2 => avoidK k x1 && avoidK k x2
  | .store x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .map_diff x1 x2 => avoidK k x1 && avoidK k x2
  | .concat x1 x2 => avoidK k x1 && avoidK k x2
  | .extract x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .repeat x1 x2 => avoidK k x1 && avoidK k x2
  | .bvnot x1 => avoidK k x1
  | .bvand x1 x2 => avoidK k x1 && avoidK k x2
  | .bvor x1 x2 => avoidK k x1 && avoidK k x2
  | .bvnand x1 x2 => avoidK k x1 && avoidK k x2
  | .bvnor x1 x2 => avoidK k x1 && avoidK k x2
  | .bvxor x1 x2 => avoidK k x1 && avoidK k x2
  | .bvxnor x1 x2 => avoidK k x1 && avoidK k x2
  | .bvcomp x1 x2 => avoidK k x1 && avoidK k x2
  | .bvneg x1 => avoidK k x1
  | .bvadd x1 x2 => avoidK k x1 && avoidK k x2
  | .bvmul x1 x2 => avoidK k x1 && avoidK k x2
  | .bvudiv x1 x2 => avoidK k x1 && avoidK k x2
  | .bvurem x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsub x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsdiv x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsrem x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsmod x1 x2 => avoidK k x1 && avoidK k x2
  | .bvult x1 x2 => avoidK k x1 && avoidK k x2
  | .bvule x1 x2 => avoidK k x1 && avoidK k x2
  | .bvugt x1 x2 => avoidK k x1 && avoidK k x2
  | .bvuge x1 x2 => avoidK k x1 && avoidK k x2
  | .bvslt x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsle x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsgt x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsge x1 x2 => avoidK k x1 && avoidK k x2
  | .bvshl x1 x2 => avoidK k x1 && avoidK k x2
  | .bvlshr x1 x2 => avoidK k x1 && avoidK k x2
  | .bvashr x1 x2 => avoidK k x1 && avoidK k x2
  | .zero_extend x1 x2 => avoidK k x1 && avoidK k x2
  | .sign_extend x1 x2 => avoidK k x1 && avoidK k x2
  | .rotate_left x1 x2 => avoidK k x1 && avoidK k x2
  | .rotate_right x1 x2 => avoidK k x1 && avoidK k x2
  | .bvuaddo x1 x2 => avoidK k x1 && avoidK k x2
  | .bvnego x1 => avoidK k x1
  | .bvsaddo x1 x2 => avoidK k x1 && avoidK k x2
  | .bvumulo x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsmulo x1 x2 => avoidK k x1 && avoidK k x2
  | .bvusubo x1 x2 => avoidK k x1 && avoidK k x2
  | .bvssubo x1 x2 => avoidK k x1 && avoidK k x2
  | .bvsdivo x1 x2 => avoidK k x1 && avoidK k x2
  | .seq_empty _ => true
  | .str_len x1 => avoidK k x1
  | .str_concat x1 x2 => avoidK k x1 && avoidK k x2
  | .str_substr x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_contains x1 x2 => avoidK k x1 && avoidK k x2
  | .str_replace x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_indexof x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_at x1 x2 => avoidK k x1 && avoidK k x2
  | .str_prefixof x1 x2 => avoidK k x1 && avoidK k x2
  | .str_suffixof x1 x2 => avoidK k x1 && avoidK k x2
  | .str_rev x1 => avoidK k x1
  | .str_update x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_to_lower x1 => avoidK k x1
  | .str_to_upper x1 => avoidK k x1
  | .str_to_code x1 => avoidK k x1
  | .str_from_code x1 => avoidK k x1
  | .str_is_digit x1 => avoidK k x1
  | .str_to_int x1 => avoidK k x1
  | .str_from_int x1 => avoidK k x1
  | .str_lt x1 x2 => avoidK k x1 && avoidK k x2
  | .str_leq x1 x2 => avoidK k x1 && avoidK k x2
  | .str_replace_all x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_replace_re x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_replace_re_all x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_indexof_re x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => avoidK k x1
  | .re_mult x1 => avoidK k x1
  | .re_plus x1 => avoidK k x1
  | .re_exp x1 x2 => avoidK k x1 && avoidK k x2
  | .re_opt x1 => avoidK k x1
  | .re_comp x1 => avoidK k x1
  | .re_range x1 x2 => avoidK k x1 && avoidK k x2
  | .re_concat x1 x2 => avoidK k x1 && avoidK k x2
  | .re_inter x1 x2 => avoidK k x1 && avoidK k x2
  | .re_union x1 x2 => avoidK k x1 && avoidK k x2
  | .re_diff x1 x2 => avoidK k x1 && avoidK k x2
  | .re_loop x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .str_in_re x1 x2 => avoidK k x1 && avoidK k x2
  | .seq_unit x1 => avoidK k x1
  | .seq_nth x1 x2 => avoidK k x1 && avoidK k x2
  | .str_indexof_re_split x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .seq_diff x1 x2 => avoidK k x1 && avoidK k x2
  | ._at_strings_occur_index x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | ._at_strings_occur_index_re x1 x2 x3 => avoidK k x1 && avoidK k x2 && avoidK k x3
  | .choice _ _ _ => false
  | .set_empty _ => true
  | .set_singleton x1 => avoidK k x1
  | .set_union x1 x2 => avoidK k x1 && avoidK k x2
  | .set_inter x1 x2 => avoidK k x1 && avoidK k x2
  | .set_minus x1 x2 => avoidK k x1 && avoidK k x2
  | .set_member x1 x2 => avoidK k x1 && avoidK k x2
  | .set_subset x1 x2 => avoidK k x1 && avoidK k x2
  | .qdiv x1 x2 => avoidK k x1 && avoidK k x2
  | .qdiv_total x1 x2 => avoidK k x1 && avoidK k x2
  | .«forall» s T b => decide ((s, T) = k) || avoidK k b
  | .«exists» s T b => decide ((s, T) = k) || avoidK k b
  | .bind _ _ _ _ => false
  | .int_to_bv x1 x2 => avoidK k x1 && avoidK k x2
  | .ubv_to_int x1 => avoidK k x1
  | .sbv_to_int x1 => avoidK k x1

set_option linter.unusedTactic false in
theorem avoidK_of_noVar (k : native_String × SmtType) (u : SmtTerm) (h : noVarB u = true) :
    avoidK k u = true := by
  cases u
  all_goals
    (try simp only [noVarB, Bool.and_eq_true] at h)
    (try simp only [avoidK, avoidK_of_noVar k, h, Bool.and_self])
    (try simp at h)
termination_by structural u

theorem push_push_self (M : SmtModel) (s : native_String) (T : SmtType) (w v : SmtValue) :
    native_model_push (native_model_push M s T w) s T v = native_model_push M s T v := by
  simp only [native_model_push]
  congr 1
  funext k'
  by_cases hk : k' = { isVar := true, name := s, ty := T } <;> simp [hk]

theorem push_push_comm (M : SmtModel) {s s' : native_String} {T T' : SmtType} (w v : SmtValue)
    (h : (s', T') ≠ (s, T)) :
    native_model_push (native_model_push M s T w) s' T' v =
      native_model_push (native_model_push M s' T' v) s T w := by
  simp only [native_model_push]
  congr 1
  funext k'
  by_cases hk : k' = { isVar := true, name := s', ty := T' }
  · subst hk
    have : ¬ ({ isVar := true, name := s', ty := T' } : SmtModelKey) =
        { isVar := true, name := s, ty := T } := by
      intro e
      injection e with _ h1 h2
      exact h (by rw [h1, h2])
    simp [this]
  · simp [hk]

/-- The value of a term that reads the variable `k` nowhere but under a binder of `k` doesn't depend
on that of `k`. -/
theorem eval_push_avoid (s : native_String) (T : SmtType) (w : SmtValue) :
    ∀ (M : SmtModel) (u : SmtTerm), avoidK (s, T) u = true →
      __smtx_model_eval (native_model_push M s T w) u = __smtx_model_eval M u := by
  intro M u h
  cases u
  case UConst a A => simp only [__smtx_model_eval, lookup_push]
  case Apply f x =>
    simp only [avoidK, Bool.and_eq_true] at h
    have ihf := eval_push_avoid s T w M f h.1
    have ihx := eval_push_avoid s T w M x h.2
    cases f
    all_goals
      (try simp only [__smtx_model_eval, model_eval_apply_push] at ihf)
      simp only [__smtx_model_eval, ihf, ihx, model_eval_apply_push, dt_sel_push]
  case Var a A =>
    simp only [avoidK, decide_eq_true_eq] at h
    have hk : ¬ ({ isVar := true, name := a, ty := A } : SmtModelKey) =
        { isVar := true, name := s, ty := T } := fun e => by
      injection e with _ h1 h2
      exact h (by rw [h1, h2])
    simp [__smtx_model_eval, native_model_push, native_model_var_lookup, hk]
  case «forall» a A b =>
    have key : ∀ v, __smtx_model_eval (native_model_push (native_model_push M s T w) a A v) b =
        __smtx_model_eval (native_model_push M a A v) b := by
      intro v
      simp only [avoidK, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases he : (a, A) = (s, T)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [push_push_self]
      · rw [push_push_comm M w v he, eval_push_avoid s T w _ b (h.resolve_left he)]
    simp only [__smtx_model_eval]
    split
    · rename_i h1
      split
      · rfl
      · rename_i h2
        exact absurd (fun v hv hc => (key v).symm.trans (h1 v hv hc)) h2
    · rename_i h1
      split
      · rename_i h2
        exact absurd (fun v hv hc => (key v).trans (h2 v hv hc)) h1
      · rfl
  case «exists» a A b =>
    have key : ∀ v, __smtx_model_eval (native_model_push (native_model_push M s T w) a A v) b =
        __smtx_model_eval (native_model_push M a A v) b := by
      intro v
      simp only [avoidK, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases he : (a, A) = (s, T)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [push_push_self]
      · rw [push_push_comm M w v he, eval_push_avoid s T w _ b (h.resolve_left he)]
    simp only [__smtx_model_eval]
    split
    · rename_i h1
      split
      · rfl
      · rename_i h2
        obtain ⟨v, a1, a2, a3⟩ := h1
        exact absurd ⟨v, a1, a2, (key v).symm.trans a3⟩ h2
    · rename_i h1
      split
      · rename_i h2
        obtain ⟨v, a1, a2, a3⟩ := h2
        exact absurd ⟨v, a1, a2, (key v).trans a3⟩ h1
      · rfl
  case choice => simp [avoidK] at h
  case bind => simp [avoidK] at h
  all_goals
    simp only [avoidK, Bool.and_eq_true] at h
    simp only [__smtx_model_eval, lookup_push, model_eval_apply_push, map_diff_push, seq_nth_push,
      eval_push_avoid s T w M, h]
termination_by structural _ u => u

end Inox.Fresh
