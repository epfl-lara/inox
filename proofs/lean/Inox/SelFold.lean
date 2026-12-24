/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Instances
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
# Selections of the fields of constructions

A definition that is put in place of its name (`substN`) can put a construction under a selection,
where the clauses of the query state the field. `selAll` puts the fields in place of such selections
everywhere in a term but under its binders. It also writes the insertion into the empty set, which the
clauses write as a singleton, as one (`unionR`).
-/

namespace Inox

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-- The union of `a` and `b`: `a` where it is a singleton and `b` the empty set of its elements' type. -/
def unionR (a b : SmtTerm) : SmtTerm :=
  match a, b with
  | .set_singleton x, .set_empty T =>
    if __smtx_typeof x = T ∧ T ≠ SmtType.None then .set_singleton x else .set_union a b
  | _, _ => .set_union a b

theorem eval_unionR (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) (a b : SmtTerm) :
    __smtx_model_eval M (unionR a b) = __smtx_model_eval M (.set_union a b) := by
  unfold unionR
  split
  · next x T =>
    split
    · next h =>
      have hT : __smtx_typeof_value (__smtx_model_eval M x) = T := by
        rw [(hty.1 M _ hwf (h.1 ▸ h.2)).1, h.1]
      simp [__smtx_model_eval, __smtx_model_eval_set_singleton, __smtx_model_eval_set_union,
        __smtx_set_union, __smtx_set_op_rec, __smtx_map_lookup, __smtx_map_get_default,
        __smtx_map_update_aux, __smtx_map_update_aux_no_default, native_iff, native_ite, native_veq, hT]
    · rfl
  · rfl

/-- `t` with the selections of fields of applications of constructors (`selR`) in place as the fields,
and the singletons in place of the insertions into empty sets (`unionR`), outside of its binders. -/
def selAll : SmtTerm → SmtTerm
  | .None => .None
  | .Boolean x1 => .Boolean x1
  | .Numeral x1 => .Numeral x1
  | .Rational x1 => .Rational x1
  | .String x1 => .String x1
  | .Binary x1 x2 => .Binary x1 x2
  | .Apply x1 x2 =>
    selR (.Apply (if plainHead (selAll x1) then selAll x1 else x1) (selAll x2))
  | .Var x1 x2 => .Var x1 x2
  | .DtCons x1 x2 x3 => .DtCons x1 x2 x3
  | .DtSel x1 x2 x3 x4 => .DtSel x1 x2 x3 x4
  | .DtTester x1 x2 x3 => .DtTester x1 x2 x3
  | .UConst s T => .UConst s T
  | .ite x1 x2 x3 => .ite (selAll x1) (selAll x2) (selAll x3)
  | .not x1 => .not (selAll x1)
  | .or x1 x2 => .or (selAll x1) (selAll x2)
  | .and x1 x2 => .and (selAll x1) (selAll x2)
  | .imp x1 x2 => .imp (selAll x1) (selAll x2)
  | .xor x1 x2 => .xor (selAll x1) (selAll x2)
  | .eq x1 x2 => .eq (selAll x1) (selAll x2)
  | ._at_purify x1 => ._at_purify (selAll x1)
  | .plus x1 x2 => .plus (selAll x1) (selAll x2)
  | .neg x1 x2 => .neg (selAll x1) (selAll x2)
  | .mult x1 x2 => .mult (selAll x1) (selAll x2)
  | .lt x1 x2 => .lt (selAll x1) (selAll x2)
  | .leq x1 x2 => .leq (selAll x1) (selAll x2)
  | .gt x1 x2 => .gt (selAll x1) (selAll x2)
  | .geq x1 x2 => .geq (selAll x1) (selAll x2)
  | .to_real x1 => .to_real (selAll x1)
  | .to_int x1 => .to_int (selAll x1)
  | .is_int x1 => .is_int (selAll x1)
  | .abs x1 => .abs (selAll x1)
  | .uneg x1 => .uneg (selAll x1)
  | .div x1 x2 => .div (selAll x1) (selAll x2)
  | .mod x1 x2 => .mod (selAll x1) (selAll x2)
  | .divisible x1 x2 => .divisible (selAll x1) (selAll x2)
  | .int_pow2 x1 => .int_pow2 (selAll x1)
  | .int_log2 x1 => .int_log2 (selAll x1)
  | .div_total x1 x2 => .div_total (selAll x1) (selAll x2)
  | .mod_total x1 x2 => .mod_total (selAll x1) (selAll x2)
  | .select x1 x2 => .select (selAll x1) (selAll x2)
  | .store x1 x2 x3 => .store (selAll x1) (selAll x2) (selAll x3)
  | .map_diff x1 x2 => .map_diff (selAll x1) (selAll x2)
  | .concat x1 x2 => .concat (selAll x1) (selAll x2)
  | .extract x1 x2 x3 => .extract (selAll x1) (selAll x2) (selAll x3)
  | .repeat x1 x2 => .repeat (selAll x1) (selAll x2)
  | .bvnot x1 => .bvnot (selAll x1)
  | .bvand x1 x2 => .bvand (selAll x1) (selAll x2)
  | .bvor x1 x2 => .bvor (selAll x1) (selAll x2)
  | .bvnand x1 x2 => .bvnand (selAll x1) (selAll x2)
  | .bvnor x1 x2 => .bvnor (selAll x1) (selAll x2)
  | .bvxor x1 x2 => .bvxor (selAll x1) (selAll x2)
  | .bvxnor x1 x2 => .bvxnor (selAll x1) (selAll x2)
  | .bvcomp x1 x2 => .bvcomp (selAll x1) (selAll x2)
  | .bvneg x1 => .bvneg (selAll x1)
  | .bvadd x1 x2 => .bvadd (selAll x1) (selAll x2)
  | .bvmul x1 x2 => .bvmul (selAll x1) (selAll x2)
  | .bvudiv x1 x2 => .bvudiv (selAll x1) (selAll x2)
  | .bvurem x1 x2 => .bvurem (selAll x1) (selAll x2)
  | .bvsub x1 x2 => .bvsub (selAll x1) (selAll x2)
  | .bvsdiv x1 x2 => .bvsdiv (selAll x1) (selAll x2)
  | .bvsrem x1 x2 => .bvsrem (selAll x1) (selAll x2)
  | .bvsmod x1 x2 => .bvsmod (selAll x1) (selAll x2)
  | .bvult x1 x2 => .bvult (selAll x1) (selAll x2)
  | .bvule x1 x2 => .bvule (selAll x1) (selAll x2)
  | .bvugt x1 x2 => .bvugt (selAll x1) (selAll x2)
  | .bvuge x1 x2 => .bvuge (selAll x1) (selAll x2)
  | .bvslt x1 x2 => .bvslt (selAll x1) (selAll x2)
  | .bvsle x1 x2 => .bvsle (selAll x1) (selAll x2)
  | .bvsgt x1 x2 => .bvsgt (selAll x1) (selAll x2)
  | .bvsge x1 x2 => .bvsge (selAll x1) (selAll x2)
  | .bvshl x1 x2 => .bvshl (selAll x1) (selAll x2)
  | .bvlshr x1 x2 => .bvlshr (selAll x1) (selAll x2)
  | .bvashr x1 x2 => .bvashr (selAll x1) (selAll x2)
  | .zero_extend x1 x2 => .zero_extend (selAll x1) (selAll x2)
  | .sign_extend x1 x2 => .sign_extend (selAll x1) (selAll x2)
  | .rotate_left x1 x2 => .rotate_left (selAll x1) (selAll x2)
  | .rotate_right x1 x2 => .rotate_right (selAll x1) (selAll x2)
  | .bvuaddo x1 x2 => .bvuaddo (selAll x1) (selAll x2)
  | .bvnego x1 => .bvnego (selAll x1)
  | .bvsaddo x1 x2 => .bvsaddo (selAll x1) (selAll x2)
  | .bvumulo x1 x2 => .bvumulo (selAll x1) (selAll x2)
  | .bvsmulo x1 x2 => .bvsmulo (selAll x1) (selAll x2)
  | .bvusubo x1 x2 => .bvusubo (selAll x1) (selAll x2)
  | .bvssubo x1 x2 => .bvssubo (selAll x1) (selAll x2)
  | .bvsdivo x1 x2 => .bvsdivo (selAll x1) (selAll x2)
  | .seq_empty x1 => .seq_empty x1
  | .str_len x1 => .str_len (selAll x1)
  | .str_concat x1 x2 => .str_concat (selAll x1) (selAll x2)
  | .str_substr x1 x2 x3 => .str_substr (selAll x1) (selAll x2) (selAll x3)
  | .str_contains x1 x2 => .str_contains (selAll x1) (selAll x2)
  | .str_replace x1 x2 x3 => .str_replace (selAll x1) (selAll x2) (selAll x3)
  | .str_indexof x1 x2 x3 => .str_indexof (selAll x1) (selAll x2) (selAll x3)
  | .str_at x1 x2 => .str_at (selAll x1) (selAll x2)
  | .str_prefixof x1 x2 => .str_prefixof (selAll x1) (selAll x2)
  | .str_suffixof x1 x2 => .str_suffixof (selAll x1) (selAll x2)
  | .str_rev x1 => .str_rev (selAll x1)
  | .str_update x1 x2 x3 => .str_update (selAll x1) (selAll x2) (selAll x3)
  | .str_to_lower x1 => .str_to_lower (selAll x1)
  | .str_to_upper x1 => .str_to_upper (selAll x1)
  | .str_to_code x1 => .str_to_code (selAll x1)
  | .str_from_code x1 => .str_from_code (selAll x1)
  | .str_is_digit x1 => .str_is_digit (selAll x1)
  | .str_to_int x1 => .str_to_int (selAll x1)
  | .str_from_int x1 => .str_from_int (selAll x1)
  | .str_lt x1 x2 => .str_lt (selAll x1) (selAll x2)
  | .str_leq x1 x2 => .str_leq (selAll x1) (selAll x2)
  | .str_replace_all x1 x2 x3 => .str_replace_all (selAll x1) (selAll x2) (selAll x3)
  | .str_replace_re x1 x2 x3 => .str_replace_re (selAll x1) (selAll x2) (selAll x3)
  | .str_replace_re_all x1 x2 x3 =>
    .str_replace_re_all (selAll x1) (selAll x2) (selAll x3)
  | .str_indexof_re x1 x2 x3 => .str_indexof_re (selAll x1) (selAll x2) (selAll x3)
  | .re_allchar => .re_allchar
  | .re_none => .re_none
  | .re_all => .re_all
  | .str_to_re x1 => .str_to_re (selAll x1)
  | .re_mult x1 => .re_mult (selAll x1)
  | .re_plus x1 => .re_plus (selAll x1)
  | .re_exp x1 x2 => .re_exp (selAll x1) (selAll x2)
  | .re_opt x1 => .re_opt (selAll x1)
  | .re_comp x1 => .re_comp (selAll x1)
  | .re_range x1 x2 => .re_range (selAll x1) (selAll x2)
  | .re_concat x1 x2 => .re_concat (selAll x1) (selAll x2)
  | .re_inter x1 x2 => .re_inter (selAll x1) (selAll x2)
  | .re_union x1 x2 => .re_union (selAll x1) (selAll x2)
  | .re_diff x1 x2 => .re_diff (selAll x1) (selAll x2)
  | .re_loop x1 x2 x3 => .re_loop (selAll x1) (selAll x2) (selAll x3)
  | .str_in_re x1 x2 => .str_in_re (selAll x1) (selAll x2)
  | .seq_unit x1 => .seq_unit (selAll x1)
  | .seq_nth x1 x2 => .seq_nth (selAll x1) (selAll x2)
  | .str_indexof_re_split x1 x2 x3 =>
    .str_indexof_re_split (selAll x1) (selAll x2) (selAll x3)
  | .seq_diff x1 x2 => .seq_diff (selAll x1) (selAll x2)
  | ._at_strings_occur_index x1 x2 x3 =>
    ._at_strings_occur_index (selAll x1) (selAll x2) (selAll x3)
  | ._at_strings_occur_index_re x1 x2 x3 =>
    ._at_strings_occur_index_re (selAll x1) (selAll x2) (selAll x3)
  | .choice x1 x2 x3 => .choice x1 x2 x3
  | .set_empty x1 => .set_empty x1
  | .set_singleton x1 => .set_singleton (selAll x1)
  | .set_union x1 x2 => unionR (selAll x1) (selAll x2)
  | .set_inter x1 x2 => .set_inter (selAll x1) (selAll x2)
  | .set_minus x1 x2 => .set_minus (selAll x1) (selAll x2)
  | .set_member x1 x2 => .set_member (selAll x1) (selAll x2)
  | .set_subset x1 x2 => .set_subset (selAll x1) (selAll x2)
  | .qdiv x1 x2 => .qdiv (selAll x1) (selAll x2)
  | .qdiv_total x1 x2 => .qdiv_total (selAll x1) (selAll x2)
  | .«forall» x1 x2 x3 => .«forall» x1 x2 x3
  | .«exists» x1 x2 x3 => .«exists» x1 x2 x3
  | .bind x1 x2 x3 x4 => .bind x1 x2 x3 x4
  | .int_to_bv x1 x2 => .int_to_bv (selAll x1) (selAll x2)
  | .ubv_to_int x1 => .ubv_to_int (selAll x1)
  | .sbv_to_int x1 => .sbv_to_int (selAll x1)

/-- Putting the fields in place of their selections keeps the value of a term. -/
theorem eval_selAll (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) (t : SmtTerm) :
    __smtx_model_eval M (selAll t) = __smtx_model_eval M t := by
  cases t
  case Apply f x =>
    have ihf := eval_selAll hty hwf f
    have ihx := eval_selAll hty hwf x
    simp only [selAll]
    rw [eval_selR hty hwf]
    split
    · next hp =>
      rw [eval_apply_plain M hp, ihf, ihx]
      cases f <;> first | rfl | cases hp
    · cases f <;> simp only [__smtx_model_eval, ihx]
  case set_union x1 x2 =>
    simp only [selAll, eval_unionR hty hwf, __smtx_model_eval, eval_selAll hty hwf]
  all_goals simp only [selAll, __smtx_model_eval, eval_selAll hty hwf]
termination_by structural t

/-- The clauses `X`, with those that the fields in place of their selections change (`selAll`): some
clauses state a condition on a component of a construction with the selection, and others with the
field. -/
def withSel (X : List SmtTerm) : List SmtTerm :=
  X ++ X.filterMap fun c => let c' := selAll c; if c' = c then none else some c'

theorem withSel_hold (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {X : List SmtTerm}
    (h : ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ withSel X, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact h c hc
  · obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
    simp only at hc
    split at hc
    · cases hc
    · cases hc
      rw [eval_selAll hty hwf]
      exact h u hu

end Inox
