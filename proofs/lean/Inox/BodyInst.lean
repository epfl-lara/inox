/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Terms

/-!
# Instances of a quantifier at a term

`substVar s T k t` puts the term `k` in place of the variable `s` of sort `T` in `t`. The
instance of a universal quantifier that a body assumes, `(not (exists s T (not b)))` with the
arguments of a call for the parameters, at `k`, is `substVar s T k b`; `substVar_subst` shows
that it is the body of the quantifier with `k` and the arguments for its variable and the
parameters, which `eval_subst` evaluates.
-/

namespace Inox.Fresh

open SmtEval
open Smtm

/-- `t` with the term `k` in place of the variable `s` of sort `T`, binders included. -/
def substVar (s : native_String) (T : SmtType) (k : SmtTerm) : SmtTerm → SmtTerm
  | .None => .None
  | .Boolean x1 => .Boolean x1
  | .Numeral x1 => .Numeral x1
  | .Rational x1 => .Rational x1
  | .String x1 => .String x1
  | .Binary x1 x2 => .Binary x1 x2
  | .Apply x1 x2 => .Apply (substVar s T k x1) (substVar s T k x2)
  | .Var x1 x2 => if x1 = s ∧ x2 = T then k else .Var x1 x2
  | .DtCons x1 x2 x3 => .DtCons x1 x2 x3
  | .DtSel x1 x2 x3 x4 => .DtSel x1 x2 x3 x4
  | .DtTester x1 x2 x3 => .DtTester x1 x2 x3
  | .UConst x1 x2 => .UConst x1 x2
  | .ite x1 x2 x3 => .ite (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .not x1 => .not (substVar s T k x1)
  | .or x1 x2 => .or (substVar s T k x1) (substVar s T k x2)
  | .and x1 x2 => .and (substVar s T k x1) (substVar s T k x2)
  | .imp x1 x2 => .imp (substVar s T k x1) (substVar s T k x2)
  | .xor x1 x2 => .xor (substVar s T k x1) (substVar s T k x2)
  | .eq x1 x2 => .eq (substVar s T k x1) (substVar s T k x2)
  | ._at_purify x1 => ._at_purify (substVar s T k x1)
  | .plus x1 x2 => .plus (substVar s T k x1) (substVar s T k x2)
  | .neg x1 x2 => .neg (substVar s T k x1) (substVar s T k x2)
  | .mult x1 x2 => .mult (substVar s T k x1) (substVar s T k x2)
  | .lt x1 x2 => .lt (substVar s T k x1) (substVar s T k x2)
  | .leq x1 x2 => .leq (substVar s T k x1) (substVar s T k x2)
  | .gt x1 x2 => .gt (substVar s T k x1) (substVar s T k x2)
  | .geq x1 x2 => .geq (substVar s T k x1) (substVar s T k x2)
  | .to_real x1 => .to_real (substVar s T k x1)
  | .to_int x1 => .to_int (substVar s T k x1)
  | .is_int x1 => .is_int (substVar s T k x1)
  | .abs x1 => .abs (substVar s T k x1)
  | .uneg x1 => .uneg (substVar s T k x1)
  | .div x1 x2 => .div (substVar s T k x1) (substVar s T k x2)
  | .mod x1 x2 => .mod (substVar s T k x1) (substVar s T k x2)
  | .divisible x1 x2 => .divisible (substVar s T k x1) (substVar s T k x2)
  | .int_pow2 x1 => .int_pow2 (substVar s T k x1)
  | .int_log2 x1 => .int_log2 (substVar s T k x1)
  | .div_total x1 x2 => .div_total (substVar s T k x1) (substVar s T k x2)
  | .mod_total x1 x2 => .mod_total (substVar s T k x1) (substVar s T k x2)
  | .select x1 x2 => .select (substVar s T k x1) (substVar s T k x2)
  | .store x1 x2 x3 => .store (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .map_diff x1 x2 => .map_diff (substVar s T k x1) (substVar s T k x2)
  | .concat x1 x2 => .concat (substVar s T k x1) (substVar s T k x2)
  | .extract x1 x2 x3 => .extract (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .repeat x1 x2 => .repeat (substVar s T k x1) (substVar s T k x2)
  | .bvnot x1 => .bvnot (substVar s T k x1)
  | .bvand x1 x2 => .bvand (substVar s T k x1) (substVar s T k x2)
  | .bvor x1 x2 => .bvor (substVar s T k x1) (substVar s T k x2)
  | .bvnand x1 x2 => .bvnand (substVar s T k x1) (substVar s T k x2)
  | .bvnor x1 x2 => .bvnor (substVar s T k x1) (substVar s T k x2)
  | .bvxor x1 x2 => .bvxor (substVar s T k x1) (substVar s T k x2)
  | .bvxnor x1 x2 => .bvxnor (substVar s T k x1) (substVar s T k x2)
  | .bvcomp x1 x2 => .bvcomp (substVar s T k x1) (substVar s T k x2)
  | .bvneg x1 => .bvneg (substVar s T k x1)
  | .bvadd x1 x2 => .bvadd (substVar s T k x1) (substVar s T k x2)
  | .bvmul x1 x2 => .bvmul (substVar s T k x1) (substVar s T k x2)
  | .bvudiv x1 x2 => .bvudiv (substVar s T k x1) (substVar s T k x2)
  | .bvurem x1 x2 => .bvurem (substVar s T k x1) (substVar s T k x2)
  | .bvsub x1 x2 => .bvsub (substVar s T k x1) (substVar s T k x2)
  | .bvsdiv x1 x2 => .bvsdiv (substVar s T k x1) (substVar s T k x2)
  | .bvsrem x1 x2 => .bvsrem (substVar s T k x1) (substVar s T k x2)
  | .bvsmod x1 x2 => .bvsmod (substVar s T k x1) (substVar s T k x2)
  | .bvult x1 x2 => .bvult (substVar s T k x1) (substVar s T k x2)
  | .bvule x1 x2 => .bvule (substVar s T k x1) (substVar s T k x2)
  | .bvugt x1 x2 => .bvugt (substVar s T k x1) (substVar s T k x2)
  | .bvuge x1 x2 => .bvuge (substVar s T k x1) (substVar s T k x2)
  | .bvslt x1 x2 => .bvslt (substVar s T k x1) (substVar s T k x2)
  | .bvsle x1 x2 => .bvsle (substVar s T k x1) (substVar s T k x2)
  | .bvsgt x1 x2 => .bvsgt (substVar s T k x1) (substVar s T k x2)
  | .bvsge x1 x2 => .bvsge (substVar s T k x1) (substVar s T k x2)
  | .bvshl x1 x2 => .bvshl (substVar s T k x1) (substVar s T k x2)
  | .bvlshr x1 x2 => .bvlshr (substVar s T k x1) (substVar s T k x2)
  | .bvashr x1 x2 => .bvashr (substVar s T k x1) (substVar s T k x2)
  | .zero_extend x1 x2 => .zero_extend (substVar s T k x1) (substVar s T k x2)
  | .sign_extend x1 x2 => .sign_extend (substVar s T k x1) (substVar s T k x2)
  | .rotate_left x1 x2 => .rotate_left (substVar s T k x1) (substVar s T k x2)
  | .rotate_right x1 x2 => .rotate_right (substVar s T k x1) (substVar s T k x2)
  | .bvuaddo x1 x2 => .bvuaddo (substVar s T k x1) (substVar s T k x2)
  | .bvnego x1 => .bvnego (substVar s T k x1)
  | .bvsaddo x1 x2 => .bvsaddo (substVar s T k x1) (substVar s T k x2)
  | .bvumulo x1 x2 => .bvumulo (substVar s T k x1) (substVar s T k x2)
  | .bvsmulo x1 x2 => .bvsmulo (substVar s T k x1) (substVar s T k x2)
  | .bvusubo x1 x2 => .bvusubo (substVar s T k x1) (substVar s T k x2)
  | .bvssubo x1 x2 => .bvssubo (substVar s T k x1) (substVar s T k x2)
  | .bvsdivo x1 x2 => .bvsdivo (substVar s T k x1) (substVar s T k x2)
  | .seq_empty x1 => .seq_empty x1
  | .str_len x1 => .str_len (substVar s T k x1)
  | .str_concat x1 x2 => .str_concat (substVar s T k x1) (substVar s T k x2)
  | .str_substr x1 x2 x3 => .str_substr (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_contains x1 x2 => .str_contains (substVar s T k x1) (substVar s T k x2)
  | .str_replace x1 x2 x3 => .str_replace (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_indexof x1 x2 x3 => .str_indexof (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_at x1 x2 => .str_at (substVar s T k x1) (substVar s T k x2)
  | .str_prefixof x1 x2 => .str_prefixof (substVar s T k x1) (substVar s T k x2)
  | .str_suffixof x1 x2 => .str_suffixof (substVar s T k x1) (substVar s T k x2)
  | .str_rev x1 => .str_rev (substVar s T k x1)
  | .str_update x1 x2 x3 => .str_update (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_to_lower x1 => .str_to_lower (substVar s T k x1)
  | .str_to_upper x1 => .str_to_upper (substVar s T k x1)
  | .str_to_code x1 => .str_to_code (substVar s T k x1)
  | .str_from_code x1 => .str_from_code (substVar s T k x1)
  | .str_is_digit x1 => .str_is_digit (substVar s T k x1)
  | .str_to_int x1 => .str_to_int (substVar s T k x1)
  | .str_from_int x1 => .str_from_int (substVar s T k x1)
  | .str_lt x1 x2 => .str_lt (substVar s T k x1) (substVar s T k x2)
  | .str_leq x1 x2 => .str_leq (substVar s T k x1) (substVar s T k x2)
  | .str_replace_all x1 x2 x3 => .str_replace_all (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_replace_re x1 x2 x3 => .str_replace_re (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_replace_re_all x1 x2 x3 =>
    .str_replace_re_all (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_indexof_re x1 x2 x3 => .str_indexof_re (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .re_allchar => .re_allchar
  | .re_none => .re_none
  | .re_all => .re_all
  | .str_to_re x1 => .str_to_re (substVar s T k x1)
  | .re_mult x1 => .re_mult (substVar s T k x1)
  | .re_plus x1 => .re_plus (substVar s T k x1)
  | .re_exp x1 x2 => .re_exp (substVar s T k x1) (substVar s T k x2)
  | .re_opt x1 => .re_opt (substVar s T k x1)
  | .re_comp x1 => .re_comp (substVar s T k x1)
  | .re_range x1 x2 => .re_range (substVar s T k x1) (substVar s T k x2)
  | .re_concat x1 x2 => .re_concat (substVar s T k x1) (substVar s T k x2)
  | .re_inter x1 x2 => .re_inter (substVar s T k x1) (substVar s T k x2)
  | .re_union x1 x2 => .re_union (substVar s T k x1) (substVar s T k x2)
  | .re_diff x1 x2 => .re_diff (substVar s T k x1) (substVar s T k x2)
  | .re_loop x1 x2 x3 => .re_loop (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .str_in_re x1 x2 => .str_in_re (substVar s T k x1) (substVar s T k x2)
  | .seq_unit x1 => .seq_unit (substVar s T k x1)
  | .seq_nth x1 x2 => .seq_nth (substVar s T k x1) (substVar s T k x2)
  | .str_indexof_re_split x1 x2 x3 =>
    .str_indexof_re_split (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .seq_diff x1 x2 => .seq_diff (substVar s T k x1) (substVar s T k x2)
  | ._at_strings_occur_index x1 x2 x3 =>
    ._at_strings_occur_index (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | ._at_strings_occur_index_re x1 x2 x3 =>
    ._at_strings_occur_index_re (substVar s T k x1) (substVar s T k x2) (substVar s T k x3)
  | .choice x1 x2 x3 => .choice x1 x2 (substVar s T k x3)
  | .set_empty x1 => .set_empty x1
  | .set_singleton x1 => .set_singleton (substVar s T k x1)
  | .set_union x1 x2 => .set_union (substVar s T k x1) (substVar s T k x2)
  | .set_inter x1 x2 => .set_inter (substVar s T k x1) (substVar s T k x2)
  | .set_minus x1 x2 => .set_minus (substVar s T k x1) (substVar s T k x2)
  | .set_member x1 x2 => .set_member (substVar s T k x1) (substVar s T k x2)
  | .set_subset x1 x2 => .set_subset (substVar s T k x1) (substVar s T k x2)
  | .qdiv x1 x2 => .qdiv (substVar s T k x1) (substVar s T k x2)
  | .qdiv_total x1 x2 => .qdiv_total (substVar s T k x1) (substVar s T k x2)
  | .«forall» x1 x2 x3 => .«forall» x1 x2 (substVar s T k x3)
  | .«exists» x1 x2 x3 => .«exists» x1 x2 (substVar s T k x3)
  | .bind x1 x2 x3 x4 => .bind x1 x2 (substVar s T k x3) (substVar s T k x4)
  | .int_to_bv x1 x2 => .int_to_bv (substVar s T k x1) (substVar s T k x2)
  | .ubv_to_int x1 => .ubv_to_int (substVar s T k x1)
  | .sbv_to_int x1 => .sbv_to_int (substVar s T k x1)

/-- Whether a term has no variable and no binder. -/
def noVarB : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => noVarB x1 && noVarB x2
  | .Var _ _ => false
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst _ _ => true
  | .ite x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .not x1 => noVarB x1
  | .or x1 x2 => noVarB x1 && noVarB x2
  | .and x1 x2 => noVarB x1 && noVarB x2
  | .imp x1 x2 => noVarB x1 && noVarB x2
  | .xor x1 x2 => noVarB x1 && noVarB x2
  | .eq x1 x2 => noVarB x1 && noVarB x2
  | ._at_purify x1 => noVarB x1
  | .plus x1 x2 => noVarB x1 && noVarB x2
  | .neg x1 x2 => noVarB x1 && noVarB x2
  | .mult x1 x2 => noVarB x1 && noVarB x2
  | .lt x1 x2 => noVarB x1 && noVarB x2
  | .leq x1 x2 => noVarB x1 && noVarB x2
  | .gt x1 x2 => noVarB x1 && noVarB x2
  | .geq x1 x2 => noVarB x1 && noVarB x2
  | .to_real x1 => noVarB x1
  | .to_int x1 => noVarB x1
  | .is_int x1 => noVarB x1
  | .abs x1 => noVarB x1
  | .uneg x1 => noVarB x1
  | .div x1 x2 => noVarB x1 && noVarB x2
  | .mod x1 x2 => noVarB x1 && noVarB x2
  | .divisible x1 x2 => noVarB x1 && noVarB x2
  | .int_pow2 x1 => noVarB x1
  | .int_log2 x1 => noVarB x1
  | .div_total x1 x2 => noVarB x1 && noVarB x2
  | .mod_total x1 x2 => noVarB x1 && noVarB x2
  | .select x1 x2 => noVarB x1 && noVarB x2
  | .store x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .map_diff x1 x2 => noVarB x1 && noVarB x2
  | .concat x1 x2 => noVarB x1 && noVarB x2
  | .extract x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .repeat x1 x2 => noVarB x1 && noVarB x2
  | .bvnot x1 => noVarB x1
  | .bvand x1 x2 => noVarB x1 && noVarB x2
  | .bvor x1 x2 => noVarB x1 && noVarB x2
  | .bvnand x1 x2 => noVarB x1 && noVarB x2
  | .bvnor x1 x2 => noVarB x1 && noVarB x2
  | .bvxor x1 x2 => noVarB x1 && noVarB x2
  | .bvxnor x1 x2 => noVarB x1 && noVarB x2
  | .bvcomp x1 x2 => noVarB x1 && noVarB x2
  | .bvneg x1 => noVarB x1
  | .bvadd x1 x2 => noVarB x1 && noVarB x2
  | .bvmul x1 x2 => noVarB x1 && noVarB x2
  | .bvudiv x1 x2 => noVarB x1 && noVarB x2
  | .bvurem x1 x2 => noVarB x1 && noVarB x2
  | .bvsub x1 x2 => noVarB x1 && noVarB x2
  | .bvsdiv x1 x2 => noVarB x1 && noVarB x2
  | .bvsrem x1 x2 => noVarB x1 && noVarB x2
  | .bvsmod x1 x2 => noVarB x1 && noVarB x2
  | .bvult x1 x2 => noVarB x1 && noVarB x2
  | .bvule x1 x2 => noVarB x1 && noVarB x2
  | .bvugt x1 x2 => noVarB x1 && noVarB x2
  | .bvuge x1 x2 => noVarB x1 && noVarB x2
  | .bvslt x1 x2 => noVarB x1 && noVarB x2
  | .bvsle x1 x2 => noVarB x1 && noVarB x2
  | .bvsgt x1 x2 => noVarB x1 && noVarB x2
  | .bvsge x1 x2 => noVarB x1 && noVarB x2
  | .bvshl x1 x2 => noVarB x1 && noVarB x2
  | .bvlshr x1 x2 => noVarB x1 && noVarB x2
  | .bvashr x1 x2 => noVarB x1 && noVarB x2
  | .zero_extend x1 x2 => noVarB x1 && noVarB x2
  | .sign_extend x1 x2 => noVarB x1 && noVarB x2
  | .rotate_left x1 x2 => noVarB x1 && noVarB x2
  | .rotate_right x1 x2 => noVarB x1 && noVarB x2
  | .bvuaddo x1 x2 => noVarB x1 && noVarB x2
  | .bvnego x1 => noVarB x1
  | .bvsaddo x1 x2 => noVarB x1 && noVarB x2
  | .bvumulo x1 x2 => noVarB x1 && noVarB x2
  | .bvsmulo x1 x2 => noVarB x1 && noVarB x2
  | .bvusubo x1 x2 => noVarB x1 && noVarB x2
  | .bvssubo x1 x2 => noVarB x1 && noVarB x2
  | .bvsdivo x1 x2 => noVarB x1 && noVarB x2
  | .seq_empty _ => true
  | .str_len x1 => noVarB x1
  | .str_concat x1 x2 => noVarB x1 && noVarB x2
  | .str_substr x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_contains x1 x2 => noVarB x1 && noVarB x2
  | .str_replace x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_indexof x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_at x1 x2 => noVarB x1 && noVarB x2
  | .str_prefixof x1 x2 => noVarB x1 && noVarB x2
  | .str_suffixof x1 x2 => noVarB x1 && noVarB x2
  | .str_rev x1 => noVarB x1
  | .str_update x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_to_lower x1 => noVarB x1
  | .str_to_upper x1 => noVarB x1
  | .str_to_code x1 => noVarB x1
  | .str_from_code x1 => noVarB x1
  | .str_is_digit x1 => noVarB x1
  | .str_to_int x1 => noVarB x1
  | .str_from_int x1 => noVarB x1
  | .str_lt x1 x2 => noVarB x1 && noVarB x2
  | .str_leq x1 x2 => noVarB x1 && noVarB x2
  | .str_replace_all x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_replace_re x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_replace_re_all x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_indexof_re x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => noVarB x1
  | .re_mult x1 => noVarB x1
  | .re_plus x1 => noVarB x1
  | .re_exp x1 x2 => noVarB x1 && noVarB x2
  | .re_opt x1 => noVarB x1
  | .re_comp x1 => noVarB x1
  | .re_range x1 x2 => noVarB x1 && noVarB x2
  | .re_concat x1 x2 => noVarB x1 && noVarB x2
  | .re_inter x1 x2 => noVarB x1 && noVarB x2
  | .re_union x1 x2 => noVarB x1 && noVarB x2
  | .re_diff x1 x2 => noVarB x1 && noVarB x2
  | .re_loop x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .str_in_re x1 x2 => noVarB x1 && noVarB x2
  | .seq_unit x1 => noVarB x1
  | .seq_nth x1 x2 => noVarB x1 && noVarB x2
  | .str_indexof_re_split x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .seq_diff x1 x2 => noVarB x1 && noVarB x2
  | ._at_strings_occur_index x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | ._at_strings_occur_index_re x1 x2 x3 => noVarB x1 && noVarB x2 && noVarB x3
  | .choice _ _ _ => false
  | .set_empty _ => true
  | .set_singleton x1 => noVarB x1
  | .set_union x1 x2 => noVarB x1 && noVarB x2
  | .set_inter x1 x2 => noVarB x1 && noVarB x2
  | .set_minus x1 x2 => noVarB x1 && noVarB x2
  | .set_member x1 x2 => noVarB x1 && noVarB x2
  | .set_subset x1 x2 => noVarB x1 && noVarB x2
  | .qdiv x1 x2 => noVarB x1 && noVarB x2
  | .qdiv_total x1 x2 => noVarB x1 && noVarB x2
  | .«forall» _ _ _ => false
  | .«exists» _ _ _ => false
  | .bind _ _ _ _ => false
  | .int_to_bv x1 x2 => noVarB x1 && noVarB x2
  | .ubv_to_int x1 => noVarB x1
  | .sbv_to_int x1 => noVarB x1

theorem substVar_noVar (s : native_String) (T : SmtType) (k : SmtTerm) (t : SmtTerm)
    (h : noVarB t = true) : substVar s T k t = t := by
  cases t
  all_goals
    (try simp only [noVarB, Bool.and_eq_true] at h)
    (try simp only [substVar, substVar_noVar s T k, h])
    (try simp_all [noVarB])
termination_by structural t

theorem substVar_subst (s : native_String) (T : SmtType) (k : SmtTerm)
    {σ : List (native_String × SmtType × SmtTerm)} (hσ : ∀ e ∈ σ, noVarB e.2.2 = true)
    (t : SmtTerm) (h : noVarB t = true) :
    substVar s T k (substSmt σ (substSmt [(s, T, .Var s T)] t)) = substSmt ((s, T, k) :: σ) t := by
  cases t
  case UConst c U =>
    by_cases hc : c = s ∧ U = T
    · obtain ⟨rfl, rfl⟩ := hc
      simp [substSmt, substConst, substVar]
    · have hf : (s == c && T == U) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : c = s
        · exact .inr fun h2 => hc ⟨h1, h2.symm⟩
        · exact .inl fun h2 => h1 h2.symm
      simp only [substSmt, substConst, List.find?_cons, hf, List.find?_nil]
      cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
      | none => simp [substVar]
      | some e => exact substVar_noVar s T k _ (hσ e (List.mem_of_find?_eq_some he))
  all_goals
    (try simp only [noVarB, Bool.and_eq_true] at h)
    (try simp only [substSmt, substVar])
    (try simp only [substVar_subst s T k hσ, h])
    (try simp_all [noVarB])
termination_by structural t

/-- Whether a term has no binder other than quantifiers (`forall`, `exists`). -/
def quantOnly : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => quantOnly x1 && quantOnly x2
  | .Var _ _ => true
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst _ _ => true
  | .ite x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .not x1 => quantOnly x1
  | .or x1 x2 => quantOnly x1 && quantOnly x2
  | .and x1 x2 => quantOnly x1 && quantOnly x2
  | .imp x1 x2 => quantOnly x1 && quantOnly x2
  | .xor x1 x2 => quantOnly x1 && quantOnly x2
  | .eq x1 x2 => quantOnly x1 && quantOnly x2
  | ._at_purify x1 => quantOnly x1
  | .plus x1 x2 => quantOnly x1 && quantOnly x2
  | .neg x1 x2 => quantOnly x1 && quantOnly x2
  | .mult x1 x2 => quantOnly x1 && quantOnly x2
  | .lt x1 x2 => quantOnly x1 && quantOnly x2
  | .leq x1 x2 => quantOnly x1 && quantOnly x2
  | .gt x1 x2 => quantOnly x1 && quantOnly x2
  | .geq x1 x2 => quantOnly x1 && quantOnly x2
  | .to_real x1 => quantOnly x1
  | .to_int x1 => quantOnly x1
  | .is_int x1 => quantOnly x1
  | .abs x1 => quantOnly x1
  | .uneg x1 => quantOnly x1
  | .div x1 x2 => quantOnly x1 && quantOnly x2
  | .mod x1 x2 => quantOnly x1 && quantOnly x2
  | .divisible x1 x2 => quantOnly x1 && quantOnly x2
  | .int_pow2 x1 => quantOnly x1
  | .int_log2 x1 => quantOnly x1
  | .div_total x1 x2 => quantOnly x1 && quantOnly x2
  | .mod_total x1 x2 => quantOnly x1 && quantOnly x2
  | .select x1 x2 => quantOnly x1 && quantOnly x2
  | .store x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .map_diff x1 x2 => quantOnly x1 && quantOnly x2
  | .concat x1 x2 => quantOnly x1 && quantOnly x2
  | .extract x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .repeat x1 x2 => quantOnly x1 && quantOnly x2
  | .bvnot x1 => quantOnly x1
  | .bvand x1 x2 => quantOnly x1 && quantOnly x2
  | .bvor x1 x2 => quantOnly x1 && quantOnly x2
  | .bvnand x1 x2 => quantOnly x1 && quantOnly x2
  | .bvnor x1 x2 => quantOnly x1 && quantOnly x2
  | .bvxor x1 x2 => quantOnly x1 && quantOnly x2
  | .bvxnor x1 x2 => quantOnly x1 && quantOnly x2
  | .bvcomp x1 x2 => quantOnly x1 && quantOnly x2
  | .bvneg x1 => quantOnly x1
  | .bvadd x1 x2 => quantOnly x1 && quantOnly x2
  | .bvmul x1 x2 => quantOnly x1 && quantOnly x2
  | .bvudiv x1 x2 => quantOnly x1 && quantOnly x2
  | .bvurem x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsub x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsdiv x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsrem x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsmod x1 x2 => quantOnly x1 && quantOnly x2
  | .bvult x1 x2 => quantOnly x1 && quantOnly x2
  | .bvule x1 x2 => quantOnly x1 && quantOnly x2
  | .bvugt x1 x2 => quantOnly x1 && quantOnly x2
  | .bvuge x1 x2 => quantOnly x1 && quantOnly x2
  | .bvslt x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsle x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsgt x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsge x1 x2 => quantOnly x1 && quantOnly x2
  | .bvshl x1 x2 => quantOnly x1 && quantOnly x2
  | .bvlshr x1 x2 => quantOnly x1 && quantOnly x2
  | .bvashr x1 x2 => quantOnly x1 && quantOnly x2
  | .zero_extend x1 x2 => quantOnly x1 && quantOnly x2
  | .sign_extend x1 x2 => quantOnly x1 && quantOnly x2
  | .rotate_left x1 x2 => quantOnly x1 && quantOnly x2
  | .rotate_right x1 x2 => quantOnly x1 && quantOnly x2
  | .bvuaddo x1 x2 => quantOnly x1 && quantOnly x2
  | .bvnego x1 => quantOnly x1
  | .bvsaddo x1 x2 => quantOnly x1 && quantOnly x2
  | .bvumulo x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsmulo x1 x2 => quantOnly x1 && quantOnly x2
  | .bvusubo x1 x2 => quantOnly x1 && quantOnly x2
  | .bvssubo x1 x2 => quantOnly x1 && quantOnly x2
  | .bvsdivo x1 x2 => quantOnly x1 && quantOnly x2
  | .seq_empty _ => true
  | .str_len x1 => quantOnly x1
  | .str_concat x1 x2 => quantOnly x1 && quantOnly x2
  | .str_substr x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_contains x1 x2 => quantOnly x1 && quantOnly x2
  | .str_replace x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_indexof x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_at x1 x2 => quantOnly x1 && quantOnly x2
  | .str_prefixof x1 x2 => quantOnly x1 && quantOnly x2
  | .str_suffixof x1 x2 => quantOnly x1 && quantOnly x2
  | .str_rev x1 => quantOnly x1
  | .str_update x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_to_lower x1 => quantOnly x1
  | .str_to_upper x1 => quantOnly x1
  | .str_to_code x1 => quantOnly x1
  | .str_from_code x1 => quantOnly x1
  | .str_is_digit x1 => quantOnly x1
  | .str_to_int x1 => quantOnly x1
  | .str_from_int x1 => quantOnly x1
  | .str_lt x1 x2 => quantOnly x1 && quantOnly x2
  | .str_leq x1 x2 => quantOnly x1 && quantOnly x2
  | .str_replace_all x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_replace_re x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_replace_re_all x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_indexof_re x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => quantOnly x1
  | .re_mult x1 => quantOnly x1
  | .re_plus x1 => quantOnly x1
  | .re_exp x1 x2 => quantOnly x1 && quantOnly x2
  | .re_opt x1 => quantOnly x1
  | .re_comp x1 => quantOnly x1
  | .re_range x1 x2 => quantOnly x1 && quantOnly x2
  | .re_concat x1 x2 => quantOnly x1 && quantOnly x2
  | .re_inter x1 x2 => quantOnly x1 && quantOnly x2
  | .re_union x1 x2 => quantOnly x1 && quantOnly x2
  | .re_diff x1 x2 => quantOnly x1 && quantOnly x2
  | .re_loop x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .str_in_re x1 x2 => quantOnly x1 && quantOnly x2
  | .seq_unit x1 => quantOnly x1
  | .seq_nth x1 x2 => quantOnly x1 && quantOnly x2
  | .str_indexof_re_split x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .seq_diff x1 x2 => quantOnly x1 && quantOnly x2
  | ._at_strings_occur_index x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | ._at_strings_occur_index_re x1 x2 x3 => quantOnly x1 && quantOnly x2 && quantOnly x3
  | .choice _ _ _ => false
  | .set_empty _ => true
  | .set_singleton x1 => quantOnly x1
  | .set_union x1 x2 => quantOnly x1 && quantOnly x2
  | .set_inter x1 x2 => quantOnly x1 && quantOnly x2
  | .set_minus x1 x2 => quantOnly x1 && quantOnly x2
  | .set_member x1 x2 => quantOnly x1 && quantOnly x2
  | .set_subset x1 x2 => quantOnly x1 && quantOnly x2
  | .qdiv x1 x2 => quantOnly x1 && quantOnly x2
  | .qdiv_total x1 x2 => quantOnly x1 && quantOnly x2
  | .«forall» _ _ x3 => quantOnly x3
  | .«exists» _ _ x3 => quantOnly x3
  | .bind _ _ _ _ => false
  | .int_to_bv x1 x2 => quantOnly x1 && quantOnly x2
  | .ubv_to_int x1 => quantOnly x1
  | .sbv_to_int x1 => quantOnly x1

theorem noBinder_of_noVarB (t : SmtTerm) (h : noVarB t = true) : noBinder t = true := by
  cases t
  all_goals
    (try simp only [noVarB, Bool.and_eq_true] at h)
    (try simp only [noBinder, Bool.and_eq_true, noBinder_of_noVarB _ h])
    (try simp_all [noBinder, noVarB, noBinder_of_noVarB])
termination_by structural t

/-- A term without binders has no binders other than quantifiers. -/
theorem quantOnly_of_noBinder (t : SmtTerm) (h : noBinder t = true) : quantOnly t = true := by
  cases t
  all_goals
    (try simp only [noBinder, Bool.and_eq_true] at h)
    (try simp only [quantOnly, Bool.and_eq_true, quantOnly_of_noBinder _ h])
    (try simp_all [noBinder, quantOnly, quantOnly_of_noBinder])
termination_by structural t

/-- Substituting terms whose binders are quantifiers keeps the binders quantifiers. -/
theorem quantOnly_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, quantOnly e.2.2 = true) (t : SmtTerm) (h : quantOnly t = true) :
    quantOnly (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    (try simp only [quantOnly, Bool.and_eq_true] at h)
    (try simp only [substSmt, quantOnly, Bool.and_eq_true, quantOnly_substSmt hσ _ h])
    (try simp_all [quantOnly, substSmt, quantOnly_substSmt hσ])
termination_by structural t

theorem noBinder_substSmt {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, noBinder e.2.2 = true) (t : SmtTerm) (h : noBinder t = true) :
    noBinder (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    (try simp only [noBinder, Bool.and_eq_true] at h)
    (try simp only [substSmt, noBinder, Bool.and_eq_true, noBinder_substSmt hσ _ h])
    (try simp_all [noBinder, substSmt, noBinder_substSmt hσ])
termination_by structural t

end Inox.Fresh
