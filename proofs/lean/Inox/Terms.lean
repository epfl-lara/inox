/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Accept
import Inox.InstArgs
import Inox.TypingFold
import Cpc.SmtTranslate

/-!
# The rules of a certificate, as the terms that Logos reads

The definitions that `Inox/Fresh.lean`, `Inox/Extend.lean` and `Inox/RuleSteps.lean` are about,
which `inox-check --terms` computes: whether a term mentions a constant, the steps that extend a
set of clauses, and the steps of the rules of a certificate. `Inox/RuleSteps.lean` explains them.
-/

namespace Inox.Fresh

open SmtEval
open Smtm

/-- Whether the constant `s` of sort `T` occurs in a term. -/
def mentions (s : native_String) (T : SmtType) : SmtTerm → Bool
  | .None => false
  | .Boolean _ => false
  | .Numeral _ => false
  | .Rational _ => false
  | .String _ => false
  | .Binary _ _ => false
  | .Apply x1 x2 => mentions s T x1 || mentions s T x2
  | .Var _ _ => false
  | .DtCons _ _ _ => false
  | .DtSel _ _ _ _ => false
  | .DtTester _ _ _ => false
  | .UConst s' T' => s' == s && T' == T
  | .ite x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .not x1 => mentions s T x1
  | .or x1 x2 => mentions s T x1 || mentions s T x2
  | .and x1 x2 => mentions s T x1 || mentions s T x2
  | .imp x1 x2 => mentions s T x1 || mentions s T x2
  | .xor x1 x2 => mentions s T x1 || mentions s T x2
  | .eq x1 x2 => mentions s T x1 || mentions s T x2
  | ._at_purify x1 => mentions s T x1
  | .plus x1 x2 => mentions s T x1 || mentions s T x2
  | .neg x1 x2 => mentions s T x1 || mentions s T x2
  | .mult x1 x2 => mentions s T x1 || mentions s T x2
  | .lt x1 x2 => mentions s T x1 || mentions s T x2
  | .leq x1 x2 => mentions s T x1 || mentions s T x2
  | .gt x1 x2 => mentions s T x1 || mentions s T x2
  | .geq x1 x2 => mentions s T x1 || mentions s T x2
  | .to_real x1 => mentions s T x1
  | .to_int x1 => mentions s T x1
  | .is_int x1 => mentions s T x1
  | .abs x1 => mentions s T x1
  | .uneg x1 => mentions s T x1
  | .div x1 x2 => mentions s T x1 || mentions s T x2
  | .mod x1 x2 => mentions s T x1 || mentions s T x2
  | .divisible x1 x2 => mentions s T x1 || mentions s T x2
  | .int_pow2 x1 => mentions s T x1
  | .int_log2 x1 => mentions s T x1
  | .div_total x1 x2 => mentions s T x1 || mentions s T x2
  | .mod_total x1 x2 => mentions s T x1 || mentions s T x2
  | .select x1 x2 => mentions s T x1 || mentions s T x2
  | .store x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .map_diff x1 x2 => mentions s T x1 || mentions s T x2
  | .concat x1 x2 => mentions s T x1 || mentions s T x2
  | .extract x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .repeat x1 x2 => mentions s T x1 || mentions s T x2
  | .bvnot x1 => mentions s T x1
  | .bvand x1 x2 => mentions s T x1 || mentions s T x2
  | .bvor x1 x2 => mentions s T x1 || mentions s T x2
  | .bvnand x1 x2 => mentions s T x1 || mentions s T x2
  | .bvnor x1 x2 => mentions s T x1 || mentions s T x2
  | .bvxor x1 x2 => mentions s T x1 || mentions s T x2
  | .bvxnor x1 x2 => mentions s T x1 || mentions s T x2
  | .bvcomp x1 x2 => mentions s T x1 || mentions s T x2
  | .bvneg x1 => mentions s T x1
  | .bvadd x1 x2 => mentions s T x1 || mentions s T x2
  | .bvmul x1 x2 => mentions s T x1 || mentions s T x2
  | .bvudiv x1 x2 => mentions s T x1 || mentions s T x2
  | .bvurem x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsub x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsdiv x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsrem x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsmod x1 x2 => mentions s T x1 || mentions s T x2
  | .bvult x1 x2 => mentions s T x1 || mentions s T x2
  | .bvule x1 x2 => mentions s T x1 || mentions s T x2
  | .bvugt x1 x2 => mentions s T x1 || mentions s T x2
  | .bvuge x1 x2 => mentions s T x1 || mentions s T x2
  | .bvslt x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsle x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsgt x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsge x1 x2 => mentions s T x1 || mentions s T x2
  | .bvshl x1 x2 => mentions s T x1 || mentions s T x2
  | .bvlshr x1 x2 => mentions s T x1 || mentions s T x2
  | .bvashr x1 x2 => mentions s T x1 || mentions s T x2
  | .zero_extend x1 x2 => mentions s T x1 || mentions s T x2
  | .sign_extend x1 x2 => mentions s T x1 || mentions s T x2
  | .rotate_left x1 x2 => mentions s T x1 || mentions s T x2
  | .rotate_right x1 x2 => mentions s T x1 || mentions s T x2
  | .bvuaddo x1 x2 => mentions s T x1 || mentions s T x2
  | .bvnego x1 => mentions s T x1
  | .bvsaddo x1 x2 => mentions s T x1 || mentions s T x2
  | .bvumulo x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsmulo x1 x2 => mentions s T x1 || mentions s T x2
  | .bvusubo x1 x2 => mentions s T x1 || mentions s T x2
  | .bvssubo x1 x2 => mentions s T x1 || mentions s T x2
  | .bvsdivo x1 x2 => mentions s T x1 || mentions s T x2
  | .seq_empty _ => false
  | .str_len x1 => mentions s T x1
  | .str_concat x1 x2 => mentions s T x1 || mentions s T x2
  | .str_substr x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_contains x1 x2 => mentions s T x1 || mentions s T x2
  | .str_replace x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_indexof x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_at x1 x2 => mentions s T x1 || mentions s T x2
  | .str_prefixof x1 x2 => mentions s T x1 || mentions s T x2
  | .str_suffixof x1 x2 => mentions s T x1 || mentions s T x2
  | .str_rev x1 => mentions s T x1
  | .str_update x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_to_lower x1 => mentions s T x1
  | .str_to_upper x1 => mentions s T x1
  | .str_to_code x1 => mentions s T x1
  | .str_from_code x1 => mentions s T x1
  | .str_is_digit x1 => mentions s T x1
  | .str_to_int x1 => mentions s T x1
  | .str_from_int x1 => mentions s T x1
  | .str_lt x1 x2 => mentions s T x1 || mentions s T x2
  | .str_leq x1 x2 => mentions s T x1 || mentions s T x2
  | .str_replace_all x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_replace_re x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_replace_re_all x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_indexof_re x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .re_allchar => false
  | .re_none => false
  | .re_all => false
  | .str_to_re x1 => mentions s T x1
  | .re_mult x1 => mentions s T x1
  | .re_plus x1 => mentions s T x1
  | .re_exp x1 x2 => mentions s T x1 || mentions s T x2
  | .re_opt x1 => mentions s T x1
  | .re_comp x1 => mentions s T x1
  | .re_range x1 x2 => mentions s T x1 || mentions s T x2
  | .re_concat x1 x2 => mentions s T x1 || mentions s T x2
  | .re_inter x1 x2 => mentions s T x1 || mentions s T x2
  | .re_union x1 x2 => mentions s T x1 || mentions s T x2
  | .re_diff x1 x2 => mentions s T x1 || mentions s T x2
  | .re_loop x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .str_in_re x1 x2 => mentions s T x1 || mentions s T x2
  | .seq_unit x1 => mentions s T x1
  | .seq_nth x1 x2 => mentions s T x1 || mentions s T x2
  | .str_indexof_re_split x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .seq_diff x1 x2 => mentions s T x1 || mentions s T x2
  | ._at_strings_occur_index x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | ._at_strings_occur_index_re x1 x2 x3 => mentions s T x1 || mentions s T x2 || mentions s T x3
  | .choice _ _ x3 => mentions s T x3
  | .set_empty _ => false
  | .set_singleton x1 => mentions s T x1
  | .set_union x1 x2 => mentions s T x1 || mentions s T x2
  | .set_inter x1 x2 => mentions s T x1 || mentions s T x2
  | .set_minus x1 x2 => mentions s T x1 || mentions s T x2
  | .set_member x1 x2 => mentions s T x1 || mentions s T x2
  | .set_subset x1 x2 => mentions s T x1 || mentions s T x2
  | .qdiv x1 x2 => mentions s T x1 || mentions s T x2
  | .qdiv_total x1 x2 => mentions s T x1 || mentions s T x2
  | .forall _ _ x3 => mentions s T x3
  | .exists _ _ x3 => mentions s T x3
  | .bind _ _ x3 x4 => mentions s T x3 || mentions s T x4
  | .int_to_bv x1 x2 => mentions s T x1 || mentions s T x2
  | .ubv_to_int x1 => mentions s T x1
  | .sbv_to_int x1 => mentions s T x1

/-- Adds the names of the constants that a term mentions to `acc`. -/
def addNames (acc : Std.HashSet native_String) : SmtTerm → Std.HashSet native_String
  | .None => acc
  | .Boolean _ => acc
  | .Numeral _ => acc
  | .Rational _ => acc
  | .String _ => acc
  | .Binary _ _ => acc
  | .Apply x1 x2 => addNames (addNames acc x1) x2
  | .Var _ _ => acc
  | .DtCons _ _ _ => acc
  | .DtSel _ _ _ _ => acc
  | .DtTester _ _ _ => acc
  | .UConst s' _ => acc.insert s'
  | .ite x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .not x1 => addNames acc x1
  | .or x1 x2 => addNames (addNames acc x1) x2
  | .and x1 x2 => addNames (addNames acc x1) x2
  | .imp x1 x2 => addNames (addNames acc x1) x2
  | .xor x1 x2 => addNames (addNames acc x1) x2
  | .eq x1 x2 => addNames (addNames acc x1) x2
  | ._at_purify x1 => addNames acc x1
  | .plus x1 x2 => addNames (addNames acc x1) x2
  | .neg x1 x2 => addNames (addNames acc x1) x2
  | .mult x1 x2 => addNames (addNames acc x1) x2
  | .lt x1 x2 => addNames (addNames acc x1) x2
  | .leq x1 x2 => addNames (addNames acc x1) x2
  | .gt x1 x2 => addNames (addNames acc x1) x2
  | .geq x1 x2 => addNames (addNames acc x1) x2
  | .to_real x1 => addNames acc x1
  | .to_int x1 => addNames acc x1
  | .is_int x1 => addNames acc x1
  | .abs x1 => addNames acc x1
  | .uneg x1 => addNames acc x1
  | .div x1 x2 => addNames (addNames acc x1) x2
  | .mod x1 x2 => addNames (addNames acc x1) x2
  | .divisible x1 x2 => addNames (addNames acc x1) x2
  | .int_pow2 x1 => addNames acc x1
  | .int_log2 x1 => addNames acc x1
  | .div_total x1 x2 => addNames (addNames acc x1) x2
  | .mod_total x1 x2 => addNames (addNames acc x1) x2
  | .select x1 x2 => addNames (addNames acc x1) x2
  | .store x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .map_diff x1 x2 => addNames (addNames acc x1) x2
  | .concat x1 x2 => addNames (addNames acc x1) x2
  | .extract x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .repeat x1 x2 => addNames (addNames acc x1) x2
  | .bvnot x1 => addNames acc x1
  | .bvand x1 x2 => addNames (addNames acc x1) x2
  | .bvor x1 x2 => addNames (addNames acc x1) x2
  | .bvnand x1 x2 => addNames (addNames acc x1) x2
  | .bvnor x1 x2 => addNames (addNames acc x1) x2
  | .bvxor x1 x2 => addNames (addNames acc x1) x2
  | .bvxnor x1 x2 => addNames (addNames acc x1) x2
  | .bvcomp x1 x2 => addNames (addNames acc x1) x2
  | .bvneg x1 => addNames acc x1
  | .bvadd x1 x2 => addNames (addNames acc x1) x2
  | .bvmul x1 x2 => addNames (addNames acc x1) x2
  | .bvudiv x1 x2 => addNames (addNames acc x1) x2
  | .bvurem x1 x2 => addNames (addNames acc x1) x2
  | .bvsub x1 x2 => addNames (addNames acc x1) x2
  | .bvsdiv x1 x2 => addNames (addNames acc x1) x2
  | .bvsrem x1 x2 => addNames (addNames acc x1) x2
  | .bvsmod x1 x2 => addNames (addNames acc x1) x2
  | .bvult x1 x2 => addNames (addNames acc x1) x2
  | .bvule x1 x2 => addNames (addNames acc x1) x2
  | .bvugt x1 x2 => addNames (addNames acc x1) x2
  | .bvuge x1 x2 => addNames (addNames acc x1) x2
  | .bvslt x1 x2 => addNames (addNames acc x1) x2
  | .bvsle x1 x2 => addNames (addNames acc x1) x2
  | .bvsgt x1 x2 => addNames (addNames acc x1) x2
  | .bvsge x1 x2 => addNames (addNames acc x1) x2
  | .bvshl x1 x2 => addNames (addNames acc x1) x2
  | .bvlshr x1 x2 => addNames (addNames acc x1) x2
  | .bvashr x1 x2 => addNames (addNames acc x1) x2
  | .zero_extend x1 x2 => addNames (addNames acc x1) x2
  | .sign_extend x1 x2 => addNames (addNames acc x1) x2
  | .rotate_left x1 x2 => addNames (addNames acc x1) x2
  | .rotate_right x1 x2 => addNames (addNames acc x1) x2
  | .bvuaddo x1 x2 => addNames (addNames acc x1) x2
  | .bvnego x1 => addNames acc x1
  | .bvsaddo x1 x2 => addNames (addNames acc x1) x2
  | .bvumulo x1 x2 => addNames (addNames acc x1) x2
  | .bvsmulo x1 x2 => addNames (addNames acc x1) x2
  | .bvusubo x1 x2 => addNames (addNames acc x1) x2
  | .bvssubo x1 x2 => addNames (addNames acc x1) x2
  | .bvsdivo x1 x2 => addNames (addNames acc x1) x2
  | .seq_empty _ => acc
  | .str_len x1 => addNames acc x1
  | .str_concat x1 x2 => addNames (addNames acc x1) x2
  | .str_substr x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_contains x1 x2 => addNames (addNames acc x1) x2
  | .str_replace x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_indexof x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_at x1 x2 => addNames (addNames acc x1) x2
  | .str_prefixof x1 x2 => addNames (addNames acc x1) x2
  | .str_suffixof x1 x2 => addNames (addNames acc x1) x2
  | .str_rev x1 => addNames acc x1
  | .str_update x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_to_lower x1 => addNames acc x1
  | .str_to_upper x1 => addNames acc x1
  | .str_to_code x1 => addNames acc x1
  | .str_from_code x1 => addNames acc x1
  | .str_is_digit x1 => addNames acc x1
  | .str_to_int x1 => addNames acc x1
  | .str_from_int x1 => addNames acc x1
  | .str_lt x1 x2 => addNames (addNames acc x1) x2
  | .str_leq x1 x2 => addNames (addNames acc x1) x2
  | .str_replace_all x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_replace_re x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_replace_re_all x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_indexof_re x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .re_allchar => acc
  | .re_none => acc
  | .re_all => acc
  | .str_to_re x1 => addNames acc x1
  | .re_mult x1 => addNames acc x1
  | .re_plus x1 => addNames acc x1
  | .re_exp x1 x2 => addNames (addNames acc x1) x2
  | .re_opt x1 => addNames acc x1
  | .re_comp x1 => addNames acc x1
  | .re_range x1 x2 => addNames (addNames acc x1) x2
  | .re_concat x1 x2 => addNames (addNames acc x1) x2
  | .re_inter x1 x2 => addNames (addNames acc x1) x2
  | .re_union x1 x2 => addNames (addNames acc x1) x2
  | .re_diff x1 x2 => addNames (addNames acc x1) x2
  | .re_loop x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .str_in_re x1 x2 => addNames (addNames acc x1) x2
  | .seq_unit x1 => addNames acc x1
  | .seq_nth x1 x2 => addNames (addNames acc x1) x2
  | .str_indexof_re_split x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .seq_diff x1 x2 => addNames (addNames acc x1) x2
  | ._at_strings_occur_index x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | ._at_strings_occur_index_re x1 x2 x3 => addNames (addNames (addNames acc x1) x2) x3
  | .choice _ _ x3 => addNames acc x3
  | .set_empty _ => acc
  | .set_singleton x1 => addNames acc x1
  | .set_union x1 x2 => addNames (addNames acc x1) x2
  | .set_inter x1 x2 => addNames (addNames acc x1) x2
  | .set_minus x1 x2 => addNames (addNames acc x1) x2
  | .set_member x1 x2 => addNames (addNames acc x1) x2
  | .set_subset x1 x2 => addNames (addNames acc x1) x2
  | .qdiv x1 x2 => addNames (addNames acc x1) x2
  | .qdiv_total x1 x2 => addNames (addNames acc x1) x2
  | .forall _ _ x3 => addNames acc x3
  | .exists _ _ x3 => addNames acc x3
  | .bind _ _ x3 x4 => addNames (addNames acc x3) x4
  | .int_to_bv x1 x2 => addNames (addNames acc x1) x2
  | .ubv_to_int x1 => addNames acc x1
  | .sbv_to_int x1 => addNames acc x1

/-- The first two characters of the names Logos reserves for the interpretation of partial
operators. -/
def reservedPrefixes : List native_String :=
  ["@d", "@m", "@q", "@o", "@w"].map native_string_lit

/-- `s` does not start like a name Logos reserves for the interpretation of partial operators. -/
def Unreserved (s : native_String) : Prop := s.take 2 ∉ reservedPrefixes

instance : DecidablePred Unreserved := fun s =>
  inferInstanceAs (Decidable (s.take 2 ∉ reservedPrefixes))

/-! ## Substituting terms for constants -/

/-- The term that `σ` substitutes for the constant `s` of sort `T`: its first binding of it, if
it has one. -/
def substConst (σ : List (native_String × SmtType × SmtTerm)) (s : native_String) (T : SmtType) :
    SmtTerm :=
  match σ.find? (fun e => e.1 == s && e.2.1 == T) with
  | some e => e.2.2
  | none => .UConst s T

/-- `t` with the constants that `σ` binds replaced by their terms, binders included: the results
of `Inox/Unfold.lean` are about terms without binders, where no capture can happen. -/
def substSmt (σ : List (native_String × SmtType × SmtTerm)) : SmtTerm → SmtTerm
  | .None => .None
  | .Boolean x1 => .Boolean x1
  | .Numeral x1 => .Numeral x1
  | .Rational x1 => .Rational x1
  | .String x1 => .String x1
  | .Binary x1 x2 => .Binary x1 x2
  | .Apply x1 x2 => .Apply (substSmt σ x1) (substSmt σ x2)
  | .Var x1 x2 => .Var x1 x2
  | .DtCons x1 x2 x3 => .DtCons x1 x2 x3
  | .DtSel x1 x2 x3 x4 => .DtSel x1 x2 x3 x4
  | .DtTester x1 x2 x3 => .DtTester x1 x2 x3
  | .UConst s T => substConst σ s T
  | .ite x1 x2 x3 => .ite (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .not x1 => .not (substSmt σ x1)
  | .or x1 x2 => .or (substSmt σ x1) (substSmt σ x2)
  | .and x1 x2 => .and (substSmt σ x1) (substSmt σ x2)
  | .imp x1 x2 => .imp (substSmt σ x1) (substSmt σ x2)
  | .xor x1 x2 => .xor (substSmt σ x1) (substSmt σ x2)
  | .eq x1 x2 => .eq (substSmt σ x1) (substSmt σ x2)
  | ._at_purify x1 => ._at_purify (substSmt σ x1)
  | .plus x1 x2 => .plus (substSmt σ x1) (substSmt σ x2)
  | .neg x1 x2 => .neg (substSmt σ x1) (substSmt σ x2)
  | .mult x1 x2 => .mult (substSmt σ x1) (substSmt σ x2)
  | .lt x1 x2 => .lt (substSmt σ x1) (substSmt σ x2)
  | .leq x1 x2 => .leq (substSmt σ x1) (substSmt σ x2)
  | .gt x1 x2 => .gt (substSmt σ x1) (substSmt σ x2)
  | .geq x1 x2 => .geq (substSmt σ x1) (substSmt σ x2)
  | .to_real x1 => .to_real (substSmt σ x1)
  | .to_int x1 => .to_int (substSmt σ x1)
  | .is_int x1 => .is_int (substSmt σ x1)
  | .abs x1 => .abs (substSmt σ x1)
  | .uneg x1 => .uneg (substSmt σ x1)
  | .div x1 x2 => .div (substSmt σ x1) (substSmt σ x2)
  | .mod x1 x2 => .mod (substSmt σ x1) (substSmt σ x2)
  | .divisible x1 x2 => .divisible (substSmt σ x1) (substSmt σ x2)
  | .int_pow2 x1 => .int_pow2 (substSmt σ x1)
  | .int_log2 x1 => .int_log2 (substSmt σ x1)
  | .div_total x1 x2 => .div_total (substSmt σ x1) (substSmt σ x2)
  | .mod_total x1 x2 => .mod_total (substSmt σ x1) (substSmt σ x2)
  | .select x1 x2 => .select (substSmt σ x1) (substSmt σ x2)
  | .store x1 x2 x3 => .store (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .map_diff x1 x2 => .map_diff (substSmt σ x1) (substSmt σ x2)
  | .concat x1 x2 => .concat (substSmt σ x1) (substSmt σ x2)
  | .extract x1 x2 x3 => .extract (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .repeat x1 x2 => .repeat (substSmt σ x1) (substSmt σ x2)
  | .bvnot x1 => .bvnot (substSmt σ x1)
  | .bvand x1 x2 => .bvand (substSmt σ x1) (substSmt σ x2)
  | .bvor x1 x2 => .bvor (substSmt σ x1) (substSmt σ x2)
  | .bvnand x1 x2 => .bvnand (substSmt σ x1) (substSmt σ x2)
  | .bvnor x1 x2 => .bvnor (substSmt σ x1) (substSmt σ x2)
  | .bvxor x1 x2 => .bvxor (substSmt σ x1) (substSmt σ x2)
  | .bvxnor x1 x2 => .bvxnor (substSmt σ x1) (substSmt σ x2)
  | .bvcomp x1 x2 => .bvcomp (substSmt σ x1) (substSmt σ x2)
  | .bvneg x1 => .bvneg (substSmt σ x1)
  | .bvadd x1 x2 => .bvadd (substSmt σ x1) (substSmt σ x2)
  | .bvmul x1 x2 => .bvmul (substSmt σ x1) (substSmt σ x2)
  | .bvudiv x1 x2 => .bvudiv (substSmt σ x1) (substSmt σ x2)
  | .bvurem x1 x2 => .bvurem (substSmt σ x1) (substSmt σ x2)
  | .bvsub x1 x2 => .bvsub (substSmt σ x1) (substSmt σ x2)
  | .bvsdiv x1 x2 => .bvsdiv (substSmt σ x1) (substSmt σ x2)
  | .bvsrem x1 x2 => .bvsrem (substSmt σ x1) (substSmt σ x2)
  | .bvsmod x1 x2 => .bvsmod (substSmt σ x1) (substSmt σ x2)
  | .bvult x1 x2 => .bvult (substSmt σ x1) (substSmt σ x2)
  | .bvule x1 x2 => .bvule (substSmt σ x1) (substSmt σ x2)
  | .bvugt x1 x2 => .bvugt (substSmt σ x1) (substSmt σ x2)
  | .bvuge x1 x2 => .bvuge (substSmt σ x1) (substSmt σ x2)
  | .bvslt x1 x2 => .bvslt (substSmt σ x1) (substSmt σ x2)
  | .bvsle x1 x2 => .bvsle (substSmt σ x1) (substSmt σ x2)
  | .bvsgt x1 x2 => .bvsgt (substSmt σ x1) (substSmt σ x2)
  | .bvsge x1 x2 => .bvsge (substSmt σ x1) (substSmt σ x2)
  | .bvshl x1 x2 => .bvshl (substSmt σ x1) (substSmt σ x2)
  | .bvlshr x1 x2 => .bvlshr (substSmt σ x1) (substSmt σ x2)
  | .bvashr x1 x2 => .bvashr (substSmt σ x1) (substSmt σ x2)
  | .zero_extend x1 x2 => .zero_extend (substSmt σ x1) (substSmt σ x2)
  | .sign_extend x1 x2 => .sign_extend (substSmt σ x1) (substSmt σ x2)
  | .rotate_left x1 x2 => .rotate_left (substSmt σ x1) (substSmt σ x2)
  | .rotate_right x1 x2 => .rotate_right (substSmt σ x1) (substSmt σ x2)
  | .bvuaddo x1 x2 => .bvuaddo (substSmt σ x1) (substSmt σ x2)
  | .bvnego x1 => .bvnego (substSmt σ x1)
  | .bvsaddo x1 x2 => .bvsaddo (substSmt σ x1) (substSmt σ x2)
  | .bvumulo x1 x2 => .bvumulo (substSmt σ x1) (substSmt σ x2)
  | .bvsmulo x1 x2 => .bvsmulo (substSmt σ x1) (substSmt σ x2)
  | .bvusubo x1 x2 => .bvusubo (substSmt σ x1) (substSmt σ x2)
  | .bvssubo x1 x2 => .bvssubo (substSmt σ x1) (substSmt σ x2)
  | .bvsdivo x1 x2 => .bvsdivo (substSmt σ x1) (substSmt σ x2)
  | .seq_empty x1 => .seq_empty x1
  | .str_len x1 => .str_len (substSmt σ x1)
  | .str_concat x1 x2 => .str_concat (substSmt σ x1) (substSmt σ x2)
  | .str_substr x1 x2 x3 => .str_substr (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_contains x1 x2 => .str_contains (substSmt σ x1) (substSmt σ x2)
  | .str_replace x1 x2 x3 => .str_replace (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_indexof x1 x2 x3 => .str_indexof (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_at x1 x2 => .str_at (substSmt σ x1) (substSmt σ x2)
  | .str_prefixof x1 x2 => .str_prefixof (substSmt σ x1) (substSmt σ x2)
  | .str_suffixof x1 x2 => .str_suffixof (substSmt σ x1) (substSmt σ x2)
  | .str_rev x1 => .str_rev (substSmt σ x1)
  | .str_update x1 x2 x3 => .str_update (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_to_lower x1 => .str_to_lower (substSmt σ x1)
  | .str_to_upper x1 => .str_to_upper (substSmt σ x1)
  | .str_to_code x1 => .str_to_code (substSmt σ x1)
  | .str_from_code x1 => .str_from_code (substSmt σ x1)
  | .str_is_digit x1 => .str_is_digit (substSmt σ x1)
  | .str_to_int x1 => .str_to_int (substSmt σ x1)
  | .str_from_int x1 => .str_from_int (substSmt σ x1)
  | .str_lt x1 x2 => .str_lt (substSmt σ x1) (substSmt σ x2)
  | .str_leq x1 x2 => .str_leq (substSmt σ x1) (substSmt σ x2)
  | .str_replace_all x1 x2 x3 => .str_replace_all (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_replace_re x1 x2 x3 => .str_replace_re (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_replace_re_all x1 x2 x3 =>
    .str_replace_re_all (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_indexof_re x1 x2 x3 => .str_indexof_re (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .re_allchar => .re_allchar
  | .re_none => .re_none
  | .re_all => .re_all
  | .str_to_re x1 => .str_to_re (substSmt σ x1)
  | .re_mult x1 => .re_mult (substSmt σ x1)
  | .re_plus x1 => .re_plus (substSmt σ x1)
  | .re_exp x1 x2 => .re_exp (substSmt σ x1) (substSmt σ x2)
  | .re_opt x1 => .re_opt (substSmt σ x1)
  | .re_comp x1 => .re_comp (substSmt σ x1)
  | .re_range x1 x2 => .re_range (substSmt σ x1) (substSmt σ x2)
  | .re_concat x1 x2 => .re_concat (substSmt σ x1) (substSmt σ x2)
  | .re_inter x1 x2 => .re_inter (substSmt σ x1) (substSmt σ x2)
  | .re_union x1 x2 => .re_union (substSmt σ x1) (substSmt σ x2)
  | .re_diff x1 x2 => .re_diff (substSmt σ x1) (substSmt σ x2)
  | .re_loop x1 x2 x3 => .re_loop (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .str_in_re x1 x2 => .str_in_re (substSmt σ x1) (substSmt σ x2)
  | .seq_unit x1 => .seq_unit (substSmt σ x1)
  | .seq_nth x1 x2 => .seq_nth (substSmt σ x1) (substSmt σ x2)
  | .str_indexof_re_split x1 x2 x3 =>
    .str_indexof_re_split (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .seq_diff x1 x2 => .seq_diff (substSmt σ x1) (substSmt σ x2)
  | ._at_strings_occur_index x1 x2 x3 =>
    ._at_strings_occur_index (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | ._at_strings_occur_index_re x1 x2 x3 =>
    ._at_strings_occur_index_re (substSmt σ x1) (substSmt σ x2) (substSmt σ x3)
  | .choice x1 x2 x3 => .choice x1 x2 (substSmt σ x3)
  | .set_empty x1 => .set_empty x1
  | .set_singleton x1 => .set_singleton (substSmt σ x1)
  | .set_union x1 x2 => .set_union (substSmt σ x1) (substSmt σ x2)
  | .set_inter x1 x2 => .set_inter (substSmt σ x1) (substSmt σ x2)
  | .set_minus x1 x2 => .set_minus (substSmt σ x1) (substSmt σ x2)
  | .set_member x1 x2 => .set_member (substSmt σ x1) (substSmt σ x2)
  | .set_subset x1 x2 => .set_subset (substSmt σ x1) (substSmt σ x2)
  | .qdiv x1 x2 => .qdiv (substSmt σ x1) (substSmt σ x2)
  | .qdiv_total x1 x2 => .qdiv_total (substSmt σ x1) (substSmt σ x2)
  | .«forall» x1 x2 x3 => .«forall» x1 x2 (substSmt σ x3)
  | .«exists» x1 x2 x3 => .«exists» x1 x2 (substSmt σ x3)
  | .bind x1 x2 x3 x4 => .bind x1 x2 (substSmt σ x3) (substSmt σ x4)
  | .int_to_bv x1 x2 => .int_to_bv (substSmt σ x1) (substSmt σ x2)
  | .ubv_to_int x1 => .ubv_to_int (substSmt σ x1)
  | .sbv_to_int x1 => .sbv_to_int (substSmt σ x1)

/-- Whether a term has no binder (`forall`, `exists`, `choice`, `bind`). -/
def noBinder : SmtTerm → Bool
  | .None => true
  | .Boolean _ => true
  | .Numeral _ => true
  | .Rational _ => true
  | .String _ => true
  | .Binary _ _ => true
  | .Apply x1 x2 => noBinder x1 && noBinder x2
  | .Var _ _ => true
  | .DtCons _ _ _ => true
  | .DtSel _ _ _ _ => true
  | .DtTester _ _ _ => true
  | .UConst _ _ => true
  | .ite x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .not x1 => noBinder x1
  | .or x1 x2 => noBinder x1 && noBinder x2
  | .and x1 x2 => noBinder x1 && noBinder x2
  | .imp x1 x2 => noBinder x1 && noBinder x2
  | .xor x1 x2 => noBinder x1 && noBinder x2
  | .eq x1 x2 => noBinder x1 && noBinder x2
  | ._at_purify x1 => noBinder x1
  | .plus x1 x2 => noBinder x1 && noBinder x2
  | .neg x1 x2 => noBinder x1 && noBinder x2
  | .mult x1 x2 => noBinder x1 && noBinder x2
  | .lt x1 x2 => noBinder x1 && noBinder x2
  | .leq x1 x2 => noBinder x1 && noBinder x2
  | .gt x1 x2 => noBinder x1 && noBinder x2
  | .geq x1 x2 => noBinder x1 && noBinder x2
  | .to_real x1 => noBinder x1
  | .to_int x1 => noBinder x1
  | .is_int x1 => noBinder x1
  | .abs x1 => noBinder x1
  | .uneg x1 => noBinder x1
  | .div x1 x2 => noBinder x1 && noBinder x2
  | .mod x1 x2 => noBinder x1 && noBinder x2
  | .divisible x1 x2 => noBinder x1 && noBinder x2
  | .int_pow2 x1 => noBinder x1
  | .int_log2 x1 => noBinder x1
  | .div_total x1 x2 => noBinder x1 && noBinder x2
  | .mod_total x1 x2 => noBinder x1 && noBinder x2
  | .select x1 x2 => noBinder x1 && noBinder x2
  | .store x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .map_diff x1 x2 => noBinder x1 && noBinder x2
  | .concat x1 x2 => noBinder x1 && noBinder x2
  | .extract x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .repeat x1 x2 => noBinder x1 && noBinder x2
  | .bvnot x1 => noBinder x1
  | .bvand x1 x2 => noBinder x1 && noBinder x2
  | .bvor x1 x2 => noBinder x1 && noBinder x2
  | .bvnand x1 x2 => noBinder x1 && noBinder x2
  | .bvnor x1 x2 => noBinder x1 && noBinder x2
  | .bvxor x1 x2 => noBinder x1 && noBinder x2
  | .bvxnor x1 x2 => noBinder x1 && noBinder x2
  | .bvcomp x1 x2 => noBinder x1 && noBinder x2
  | .bvneg x1 => noBinder x1
  | .bvadd x1 x2 => noBinder x1 && noBinder x2
  | .bvmul x1 x2 => noBinder x1 && noBinder x2
  | .bvudiv x1 x2 => noBinder x1 && noBinder x2
  | .bvurem x1 x2 => noBinder x1 && noBinder x2
  | .bvsub x1 x2 => noBinder x1 && noBinder x2
  | .bvsdiv x1 x2 => noBinder x1 && noBinder x2
  | .bvsrem x1 x2 => noBinder x1 && noBinder x2
  | .bvsmod x1 x2 => noBinder x1 && noBinder x2
  | .bvult x1 x2 => noBinder x1 && noBinder x2
  | .bvule x1 x2 => noBinder x1 && noBinder x2
  | .bvugt x1 x2 => noBinder x1 && noBinder x2
  | .bvuge x1 x2 => noBinder x1 && noBinder x2
  | .bvslt x1 x2 => noBinder x1 && noBinder x2
  | .bvsle x1 x2 => noBinder x1 && noBinder x2
  | .bvsgt x1 x2 => noBinder x1 && noBinder x2
  | .bvsge x1 x2 => noBinder x1 && noBinder x2
  | .bvshl x1 x2 => noBinder x1 && noBinder x2
  | .bvlshr x1 x2 => noBinder x1 && noBinder x2
  | .bvashr x1 x2 => noBinder x1 && noBinder x2
  | .zero_extend x1 x2 => noBinder x1 && noBinder x2
  | .sign_extend x1 x2 => noBinder x1 && noBinder x2
  | .rotate_left x1 x2 => noBinder x1 && noBinder x2
  | .rotate_right x1 x2 => noBinder x1 && noBinder x2
  | .bvuaddo x1 x2 => noBinder x1 && noBinder x2
  | .bvnego x1 => noBinder x1
  | .bvsaddo x1 x2 => noBinder x1 && noBinder x2
  | .bvumulo x1 x2 => noBinder x1 && noBinder x2
  | .bvsmulo x1 x2 => noBinder x1 && noBinder x2
  | .bvusubo x1 x2 => noBinder x1 && noBinder x2
  | .bvssubo x1 x2 => noBinder x1 && noBinder x2
  | .bvsdivo x1 x2 => noBinder x1 && noBinder x2
  | .seq_empty _ => true
  | .str_len x1 => noBinder x1
  | .str_concat x1 x2 => noBinder x1 && noBinder x2
  | .str_substr x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_contains x1 x2 => noBinder x1 && noBinder x2
  | .str_replace x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_indexof x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_at x1 x2 => noBinder x1 && noBinder x2
  | .str_prefixof x1 x2 => noBinder x1 && noBinder x2
  | .str_suffixof x1 x2 => noBinder x1 && noBinder x2
  | .str_rev x1 => noBinder x1
  | .str_update x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_to_lower x1 => noBinder x1
  | .str_to_upper x1 => noBinder x1
  | .str_to_code x1 => noBinder x1
  | .str_from_code x1 => noBinder x1
  | .str_is_digit x1 => noBinder x1
  | .str_to_int x1 => noBinder x1
  | .str_from_int x1 => noBinder x1
  | .str_lt x1 x2 => noBinder x1 && noBinder x2
  | .str_leq x1 x2 => noBinder x1 && noBinder x2
  | .str_replace_all x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_replace_re x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_replace_re_all x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_indexof_re x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .re_allchar => true
  | .re_none => true
  | .re_all => true
  | .str_to_re x1 => noBinder x1
  | .re_mult x1 => noBinder x1
  | .re_plus x1 => noBinder x1
  | .re_exp x1 x2 => noBinder x1 && noBinder x2
  | .re_opt x1 => noBinder x1
  | .re_comp x1 => noBinder x1
  | .re_range x1 x2 => noBinder x1 && noBinder x2
  | .re_concat x1 x2 => noBinder x1 && noBinder x2
  | .re_inter x1 x2 => noBinder x1 && noBinder x2
  | .re_union x1 x2 => noBinder x1 && noBinder x2
  | .re_diff x1 x2 => noBinder x1 && noBinder x2
  | .re_loop x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .str_in_re x1 x2 => noBinder x1 && noBinder x2
  | .seq_unit x1 => noBinder x1
  | .seq_nth x1 x2 => noBinder x1 && noBinder x2
  | .str_indexof_re_split x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .seq_diff x1 x2 => noBinder x1 && noBinder x2
  | ._at_strings_occur_index x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | ._at_strings_occur_index_re x1 x2 x3 => noBinder x1 && noBinder x2 && noBinder x3
  | .choice _ _ _ => false
  | .set_empty _ => true
  | .set_singleton x1 => noBinder x1
  | .set_union x1 x2 => noBinder x1 && noBinder x2
  | .set_inter x1 x2 => noBinder x1 && noBinder x2
  | .set_minus x1 x2 => noBinder x1 && noBinder x2
  | .set_member x1 x2 => noBinder x1 && noBinder x2
  | .set_subset x1 x2 => noBinder x1 && noBinder x2
  | .qdiv x1 x2 => noBinder x1 && noBinder x2
  | .qdiv_total x1 x2 => noBinder x1 && noBinder x2
  | .«forall» _ _ _ => false
  | .«exists» _ _ _ => false
  | .bind _ _ _ _ => false
  | .int_to_bv x1 x2 => noBinder x1 && noBinder x2
  | .ubv_to_int x1 => noBinder x1
  | .sbv_to_int x1 => noBinder x1

/-- Whether a term is not a selector or a tester, which Logos evaluates apart when they are
applied. -/
def plainHead : SmtTerm → Bool
  | .DtSel _ _ _ _ => false
  | .DtTester _ _ _ => false
  | _ => true

end Inox.Fresh

namespace Inox.Extend

open Eo
open SmtEval
open Smtm

/-! ## The clauses, as Logos reads them -/

/-- `(= a b)` -/
def mkEq (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b
/-- `(=> a b)` -/
def mkImp (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp UserOp.imp) a) b
/-- `(not (set.member c S))` -/
def mkNotMember (c S : Term) : Term :=
  Term.Apply (Term.UOp UserOp.not) (Term.Apply (Term.Apply (Term.UOp UserOp.set_member) c) S)

/-- `(and a b)` -/
def mkAnd (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp UserOp.and) a) b

/-! ## Sequences of steps -/

/-- A rule: one that introduces a fresh constant, with the terms its clauses are built from, or a
fact about the semantics. -/
inductive Step where
  /-- `(= c rhs)` -/
  | define (c rhs : Term)
  /-- `(=> g (= c rhs))` -/
  | defineGuarded (c g rhs : Term)
  /-- `(=> g (= rhs c))` -/
  | defineGuardedR (c g rhs : Term)
  /-- `c` -/
  | root (c : Term)
  /-- `(=> (and c a) f)` -/
  | hypothesis (c a f : Term)
  /-- `(=> b c)` for each `b` of `bs` -/
  | enables (c : Term) (bs : List Term)
  /-- `t`, a fact about the semantics -/
  | fact (t : Term)
  /-- `(=> ψ q)`, for a counterexample `c` of the quantifier `q` of one variable, of which `ψ` is
  the instance at `c` (`skolemB`) -/
  | skolem (c q ψ : Term)
  /-- `(=> g (not (set.member c S)))` for each set `S` of `sets`, for a constant `c` of an infinite
  sort that is none of their members (`outsideB`) -/
  | outside (c g : Term) (sets : List Term)

namespace Step

/-- Whether the step is a fact. -/
def isFact : Step → Bool
  | fact _ => true
  | _ => false

/-- The fresh constant (the fact itself, for a fact). -/
def const : Step → Term
  | define c _ | defineGuarded c _ _ | defineGuardedR c _ _ | root c | hypothesis c _ _
  | enables c _ | fact c | skolem c _ _ | outside c _ _ => c

/-- The terms besides the fresh constant that the clauses are built from. -/
def parts : Step → List Term
  | define _ rhs => [rhs]
  | defineGuarded _ g rhs => [g, rhs]
  | defineGuardedR _ g rhs => [g, rhs]
  | root _ => []
  | hypothesis _ a f => [a, f]
  | enables _ bs => bs
  | fact _ => []
  | skolem _ q _ => [q]
  | outside _ g sets => g :: sets

/-- The clauses of the step. -/
def clauses : Step → List Term
  | define c rhs => [mkEq c rhs]
  | defineGuarded c g rhs => [mkImp g (mkEq c rhs)]
  | defineGuardedR c g rhs => [mkImp g (mkEq rhs c)]
  | root c => [c]
  | hypothesis c a f => [mkImp (mkAnd c a) f]
  | enables c bs => bs.map fun b => mkImp b c
  | fact t => [t]
  | skolem _ q ψ => [mkImp ψ q]
  | outside c g sets => sets.map fun S => mkImp g (mkNotMember c S)

end Step

/-- `c` is a constant of the integers, the reals or the strings, which are infinitely many, so that
it can be none of the members of finitely many sets. -/
def outsideB (c : Term) : Bool :=
  match __eo_to_smt c with
  | .UConst _ T => decide (T = SmtType.Int ∨ T = SmtType.Real ∨ T = SmtType.Seq SmtType.Char)
  | _ => false

/-- `q` is a quantifier `(forall ((x T)) F)` of one variable, and `ψ` its instance at the constant
`c` of sort `T`. -/
def skolemB (c q ψ : Term) : Bool :=
  match q with
  | .Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons (.Var (.String _) T))
      .__eo_List_nil)) _ =>
    Instantiate.instanceOf q ψ && decide (Instantiate.instTerm q ψ = some c) &&
      decide (ψ = Instantiate.unguard ψ) &&
      match __eo_to_smt c with
      | .UConst _ T' => decide (T' = __eo_to_smt_type T)
      | _ => false
  | _ => false

namespace Step

/-- What a step requires of its terms besides the freshness of its constant: that of a
counterexample, `skolemB`. -/
def wf : Step → Bool
  | skolem c q ψ => skolemB c q ψ
  | outside c _ _ => outsideB c
  | _ => true

end Step

/-- The assumptions `assums` followed by the clauses of the steps `sts`. -/
def extend (assums : List Term) (sts : List Step) : List Term :=
  sts.foldl (fun acc st => acc ++ st.clauses) assums

/-- `extend`, appending the clauses of the steps to each other first: the appends of `extend`
copy what is before each step. -/
def extendFast (assums : List Term) (sts : List Step) : List Term :=
  assums ++ sts.flatMap Step.clauses

@[csimp] theorem extend_eq_fast : @extend = @extendFast := by
  funext assums sts
  induction sts generalizing assums with
  | nil => simp [extend, extendFast]
  | cons st sts ih =>
    have := ih (assums ++ st.clauses)
    simp only [extend, extendFast, List.foldl_cons, List.flatMap_cons, List.append_assoc] at this ⊢
    exact this

end Inox.Extend

namespace Inox

open Logos (Sexp)
open Eo
open Smtm
open Inox.Fresh
open Inox.Extend

/-! ## The text of the clauses -/

private def declarationHeads : List String :=
  ["declare-const", "declare-fun", "declare-sort", "declare-datatype", "declare-datatypes",
    "define"]

/-- The names that a declaration declares, if it is one. -/
def declaredNames : Sexp → Option (List String)
  | .expr (.atom head :: rest) =>
    if !declarationHeads.contains head then none
    else match head, rest with
      | "declare-datatypes", .expr sorts :: _ =>
        some (sorts.filterMap fun s => match s with
          | .expr (.atom n :: _) => some n
          | _ => none)
      | _, .atom n :: _ => some [n]
      | _, _ => none
  | _ => none

/-- The proof's declarations, followed by the script's that declare names the proof doesn't. -/
def declarations (checked : Checked) : List Sexp :=
  let ofProof := checked.cpc.filter fun c => (declaredNames c).isSome
  let names : Std.HashSet String :=
    Std.HashSet.ofList (ofProof.flatMap fun c => (declaredNames c).getD [])
  let ofScript := checked.script.filter fun c => match declaredNames c with
    | some ns => !ns.isEmpty && ns.all (!names.contains ·)
    | none => false
  ofProof ++ ofScript

/-- `e` without its assumptions: each `(assume c b)` is `b`. -/
def dropAssumes : Sexp → Sexp
  | .expr [.atom "assume", _, b] => dropAssumes b
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => dropAssumes e)
  | a => a

/-- `e` with its assumptions marked in a form that Logos reads: each `(assume c b)` is
`(ite (xor c false) b b)`, which has the value of `b`, and which no other expression is read
as. -/
def markAssumes : Sexp → Sexp
  | .expr [.atom "assume", c, b] =>
    .expr [.atom "ite", .expr [.atom "xor", markAssumes c, .atom "false"], markAssumes b,
      markAssumes b]
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => markAssumes e)
  | a => a

/-- `e` with the call of its typing symbol (`Inox.typingSymbol`) in place of each typing of a
value, `((as typing!k T) mode x)`, and `true` in place of each inhabitedness of a type,
`(as inhabited!k T)`, which Logos can't read. The source expressions have none left
(`Lowering.Tables.statement`): this is for those that a later change of the lowering would leave. -/
def typingsTrue : Sexp → Sexp
  | .expr [.atom "as", .atom a, T] =>
    if a.startsWith "inhabited!" then .atom "true" else .expr [.atom "as", .atom a, T]
  | .expr (.expr [.atom "as", .atom a, T] :: mode :: x :: rest) =>
    if a.startsWith "typing!" then
      if mode != .atom "\"capture\"" then .expr [.atom (typingSymbolName mode T), typingsTrue x]
      else .atom "true"
    else .expr (.expr [.atom "as", .atom a, T] :: typingsTrue mode :: typingsTrue x ::
      rest.attach.map fun ⟨e, _⟩ => typingsTrue e)
  | .expr (.expr [.atom "as", .atom a, T] :: args) =>
    if a.startsWith "typing!" then .atom "true"
    else .expr (.expr [.atom "as", .atom a, T] :: args.attach.map fun ⟨e, _⟩ => typingsTrue e)
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => typingsTrue e)
  | a => a

/-- The expression has a `lambda`, whose binder Logos doesn't read. -/
def hasLambda : Sexp → Bool
  | .expr (.atom "lambda" :: _) => true
  | .expr es => es.attach.any fun ⟨e, _⟩ => hasLambda e
  | _ => false

/-- `e` has an assumption. -/
def hasAssume : Sexp → Bool
  | .expr [.atom "assume", _, _] => true
  | .expr es => es.attach.any fun ⟨e, _⟩ => hasAssume e
  | _ => false

/-- The clauses: those of the query's assumptions, of each rule, and of the completeness
assumptions, the definitions of the local symbols of the instances, and the source expressions
of the instances of `expression` kind, whose assumptions `f` reads: without them (`dropAssumes`),
or marked (`markAssumes`). -/
def allClauses (checked : Checked) (f : Sexp → Sexp := dropAssumes) : List Sexp :=
  checked.query ++ checked.applied.flatMap (·.2) ++ checked.complete ++
    checked.defined.flatMap (·.map fun (v, m) => app "=" [v, m]) ++ checked.expressions.map f

/-- The declarations and one `assume` per clause. -/
def clauseText (checked : Checked) (f : Sexp → Sexp := dropAssumes) : String :=
  let assumes := (allClauses checked f).zipIdx.map fun (c, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.clause.{i}", c]
  "\n".intercalate ((declarations checked ++ assumes).map text) ++ "\n"

/-- The starts of the `Unfold` instances of templates whose source is a call, with these calls
(`Checked.starts`), as Logos reads them: `(=> start (= call call))` each, after the declarations,
which number the constants as `clauseText` does. A start that Logos can't read is left out. -/
def startTerms (checked : Checked) : List (Term × Term) :=
  let decls := (declarations checked).map text
  let assume (i : Nat) (st c : Sexp) :=
    text (Sexp.expr [.atom "assume", .atom s!"inox.start.{i}", app "=>" [st, app "=" [c, c]]])
  let pick (terms : List Term) := terms.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) st) (.Apply (.Apply (.UOp .eq) c) _) => some (st, c)
    | _ => none
  let parse (cmds : List String) := parseProof ("\n".intercalate (decls ++ cmds) ++ "\n")
  let all := checked.starts.zipIdx.map fun ((st, c), i) => assume i st c
  match parse all with
  | .ok (terms, _) => pick terms
  -- A start whose call doesn't parse (such as a lambda application left unlowered) drops only
  -- itself: the others are parsed one by one.
  | .error _ => checked.starts.zipIdx.flatMap fun ((st, c), i) =>
    match parse [assume i st c] with
    | .ok (terms, _) => pick terms
    | .error _ => []

/-! ## Steps -/

/-- The fresh-symbol step of a clause of a rule of kind `kind`. -/
def freshStep (kind : String) (t : Term) : Except String Step :=
  match kind, t with
  | "Define", .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c) rhs) =>
    .ok (.defineGuarded c g rhs)
  | "Define", .Apply (.Apply (.UOp .eq) c) rhs => .ok (.define c rhs)
  | "Hypothesis", .Apply (.Apply (.UOp .imp) (.Apply (.Apply (.UOp .and) c) a)) f =>
    .ok (.hypothesis c a f)
  | "Root", c => .ok (.root c)
  | _, _ => .error s!"a clause of a {kind} rule doesn't have the shape of its kind"

/-- The constants that a term mentions, by their number. -/
def uconsts (acc : Std.HashSet Nat) : Term → Std.HashSet Nat
  | .UConst i _ => acc.insert i
  | .UOp1 _ a => uconsts acc a
  | .UOp2 _ a b => uconsts (uconsts acc a) b
  | .UOp3 _ a b c => uconsts (uconsts (uconsts acc a) b) c
  | .Apply f a => uconsts (uconsts acc f) a
  | _ => acc

deriving instance Inhabited for Step

/-- The number of a constant. -/
def constNumber : Term → Option Nat
  | .UConst i _ => some i
  | _ => none

/-- Whether the step is an `Enables` step. -/
def isEnablesStep : Step → Bool
  | .enables _ _ => true
  | _ => false

/-- The steps in an order where each step whose constant another step's clauses mention comes
before it, where there is one; the others keep their order. An `Enables` step is placed only when
no other step can be: so the definitions that don't depend on the target of any `Enables` step,
such as those of the values that the instances name, come before every target, whose meaning is
about these values (`Inox/Rules/Means.lean`). -/
def orderStepsPlaced (sts : List Step) : List Step × Nat := Id.run do
  let arr := sts.toArray
  let mut byConst : Std.HashMap Nat Nat := {}
  for h : j in [0:arr.size] do
    if let some i := constNumber arr[j].const then byConst := byConst.insert i j
  -- the steps that each step must follow
  let mut indeg : Array Nat := Array.replicate arr.size 0
  let mut dependents : Array (List Nat) := Array.replicate arr.size []
  for h : j in [0:arr.size] do
    let own := constNumber arr[j].const
    let mentioned := arr[j].clauses.foldl uconsts {}
    for i in mentioned do
      if some i != own then
        if let some k := byConst.get? i then
          indeg := indeg.set! j (indeg[j]! + 1)
          dependents := dependents.set! k (j :: dependents[k]!)
  -- the steps that can be placed, the `Enables` steps apart
  let mut ready : Array Nat := #[]
  let mut readyE : Array Nat := #[]
  for j in [0:arr.size] do
    if indeg[j]! == 0 then
      if isEnablesStep arr[j]! then readyE := readyE.push j else ready := ready.push j
  let mut placed : Array Bool := Array.replicate arr.size false
  let mut order : Array Step := #[]
  let mut next := 0
  let mut nextE := 0
  -- `ready` and `readyE` grow as the steps are placed; each step is placed once, so this
  -- terminates
  for _ in [0:arr.size] do
    let pick : Option Nat :=
      if h : next < ready.size then some ready[next]
      else if h : nextE < readyE.size then some readyE[nextE]
      else none
    if let some j := pick then
      if next < ready.size then next := next + 1 else nextE := nextE + 1
      placed := placed.set! j true
      order := order.push arr[j]!
      for k in (dependents[j]!).reverse do
        indeg := indeg.set! k (indeg[k]! - 1)
        if indeg[k]! == 0 then
          if isEnablesStep arr[k]! then readyE := readyE.push k else ready := ready.push k
  -- the steps of a cycle, as they are: the check refuses them
  let n := order.size
  for j in [0:arr.size] do
    if !placed[j]! then order := order.push arr[j]!
  return (order.toList, n)

/-- `orderStepsPlaced`, without the number of the steps that follow their dependencies. -/
def orderSteps (sts : List Step) : List Step := (orderStepsPlaced sts).1

/-- Whether `m` is a conjunct of a term: an operand of an `and` along its right spine, or the term
itself. -/
def inConj (m : Term) : Term → Bool
  | .Apply (.Apply (.UOp .and) a) rest => a == m || inConj m rest
  | t => t == m

/-- An `Enables` clause `(=> blocker target)` that follows from the definition
`(= blocker rhs)`, where `target` is a conjunct of `rhs`. -/
structure Derived where
  blocker : Term
  rhs : Term
  target : Term

/-- The clause `(=> blocker target)`. -/
def Derived.clause (d : Derived) : Term := Extend.mkImp d.blocker d.target

/-! ## The defining equations of the functions -/

/-- The type of a symbol that the hints of a reading name as a function value or as a set of
function values: a sort of the script, the functions from types to a type, or the sets of a
type. -/
inductive FnTy where
  | base (T : SmtType)
  | fn (as : List FnTy) (b : FnTy)
  | set (a : FnTy)

/-- The function values that a certificate names, a hint of the reading of its terms. -/
structure FnHints where
  /-- the constants of the script that are function values, with their types -/
  vars : List (SmtEval.native_String × FnTy) := []
  /-- the functions of the script that apply the function values of a type, with the type -/
  apps : List (SmtEval.native_String × FnTy) := []
  /-- the functions of the script that say where the applications of the function values of a
  type fail, with the type -/
  fails : List (SmtEval.native_String × FnTy) := []
  /-- the functions of the script that order the function values of a type, which lambdas capture,
  with the type -/
  ords : List (SmtEval.native_String × FnTy) := []
  /-- the fields of the datatypes of the script that are function values, by the name of the
  datatype and the indices of the constructor and of the field, with their types -/
  fields : List ((SmtEval.native_String × Nat × Nat) × FnTy) := []
  /-- whether the typings of the counterexamples are closed through their unrolling
  (`TypingFold.closeTyping`) -/
  fold : Bool := false
  /-- whether the conclusions of the negated instances at counterexamples whose guards stay local
  symbols are source expressions too (`termStepsOf`): the census may not link them -/
  negs : Bool := true

/-- The defining equation `(= (f x1 … xn) body)` of a function, as Logos reads it: the term,
the parameters `x1 … xn` as Logos reads them, and their constants, which the equation holds for
all the values of. -/
structure Equation where
  term : Term
  args : List Term
  params : List (SmtEval.native_String × SmtType)
  /-- the equation with its assumptions marked (`markAssumes`), if its body has some -/
  source : Option Term := none
  /-- the datatypes that the certificate has for the tuples (`TermSteps.tuples`) -/
  tuples : List SmtEval.native_String := []
  /-- the function values that the certificate names (`TermSteps.fns`) -/
  fns : FnHints := {}
  /-- the names of the constants of the body that are variables and not functions of no
  parameters: the variables of the query that the body of a lambda captures -/
  locals : List String := []

/-- The arguments of a call, if it is one. -/
def callArgs : Term → Option (List Term)
  | .Apply f a => (callArgs f).map (· ++ [a])
  | .UConst _ _ => some []
  | _ => none

/-- The defining equation that `t` is, if it is `(= (f x1 … xn) body)`, where `f` and each
`xi` are constants. -/
def equationOf (t : Term) : Option Equation :=
  match t with
  | .Apply (.Apply (.UOp .eq) call) _ => do
    let args ← callArgs call
    let params ← args.mapM fun a => match __eo_to_smt a with
      | .UConst s T => some (s, T)
      | _ => none
    some { term := t, args, params }
  | _ => none

/-- Binds the pattern variables `ps` of `p` to the subterms of `t` at their places, extending `σ`,
if `t` is `p` with terms for them. -/
def matchTerm (ps : List Term) (σ : List (Term × Term)) :
    Term → Term → Option (List (Term × Term))
  | p, t =>
    if ps.contains p then
      match σ.lookup p with
      | some u => if u == t then some σ else none
      | none => some ((p, t) :: σ)
    else
      match p, t with
      | .Apply f a, .Apply g b => (matchTerm ps σ f g).bind fun σ => matchTerm ps σ a b
      | .UOp1 o a, .UOp1 o' b => if o == o' then matchTerm ps σ a b else none
      | .UOp2 o a1 a2, .UOp2 o' b1 b2 =>
        if o == o' then (matchTerm ps σ a1 b1).bind fun σ => matchTerm ps σ a2 b2 else none
      | .UOp3 o a1 a2 a3, .UOp3 o' b1 b2 b3 =>
        if o == o' then
          ((matchTerm ps σ a1 b1).bind fun σ => matchTerm ps σ a2 b2).bind fun σ =>
            matchTerm ps σ a3 b3
        else none
      | p, t => if p == t then some σ else none

/-- The terms that `t` has for the parameters of `e`, if `t` is `e` with terms for them. -/
def images (e : Equation) (t : Term) : Option (List SmtTerm) := do
  let σ ← matchTerm e.args [] e.term t
  e.args.mapM fun a => (σ.lookup a).map __eo_to_smt

/-- The bindings of the parameters `ps` to the terms `us`. -/
def bindParams (ps : List (SmtEval.native_String × SmtType)) (us : List SmtTerm) :
    List (SmtEval.native_String × SmtType × SmtTerm) :=
  List.zipWith (fun p u => (p.1, p.2, u)) ps us

/-- The terms `us` can replace the parameters `ps`: as many, of their sorts, none a selector or a
tester, and the names of the parameters are not reserved by Logos. -/
def paramsB : List (SmtEval.native_String × SmtType) → List SmtTerm → Bool
  | [], [] => true
  | p :: ps, u :: us =>
    decide (Unreserved p.1) && decide (p.2 ≠ SmtType.None) && decide (__smtx_typeof u = p.2) &&
      plainHead u && paramsB ps us
  | _, _ => false

/-- `(=> g s)` is an instance of the defining equation `e`: `s` is the equation with the terms
`us` for its parameters, and `g` is a Boolean. -/
def instB (e : Equation) (g s : SmtTerm) (us : List SmtTerm) : Bool :=
  paramsB e.params us && noBinder (__eo_to_smt e.term) &&
    decide (__smtx_typeof g = SmtType.Bool) &&
    decide (substSmt (bindParams e.params us) (__eo_to_smt e.term) = s)

/-- The clause `c` is `(=> g s)`, where `s` is an instance of one of the defining equations `eqs`:
the clause of an `Unfold` rule of a function without branches. -/
def unfoldB (eqs : List Equation) (c : Term) : Bool :=
  match c, __eo_to_smt c with
  | .Apply (.Apply (.UOp .imp) _) s', .imp g s =>
    eqs.any fun e => match images e s' with
      | some us => instB e g s us
      | none => false
  | _, _ => false

/-- Reinterpreting the constant `s` of sort `T` keeps the defining equations `eqs`: they do not
mention it, and it is none of their parameters. -/
def keepsB (eqs : List Equation) (s : SmtEval.native_String) (T : SmtType) : Bool :=
  decide (Unreserved s) &&
    eqs.all fun e => !mentions s T (__eo_to_smt e.term) && !e.params.contains (s, T)

/-- The declarations of the clauses, followed by those of the templates' script that declare names
they don't, and one `assume` per defining equation. -/
def equationText (checked : Checked) : String :=
  let decls := declarations checked
  let names : Std.HashSet String :=
    Std.HashSet.ofList (decls.flatMap fun c => (declaredNames c).getD [])
  let ofTemplates := checked.templateScript.filter fun c => match declaredNames c with
    | some ns => !ns.isEmpty && ns.all (!names.contains ·)
    | none => false
  let assumes := checked.sources.zipIdx.map fun (c, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.source.{i}", c]
  "\n".intercalate ((decls ++ ofTemplates ++ assumes).map text) ++ "\n"

/-- The function `f` that the defining equation `(= (f x…) body)` or `(= f body)` is that of. -/
def sourceHead : Sexp → Option String
  | .expr [.atom "=", .expr (.atom f :: _), _] => some f
  | .expr [.atom "=", .atom f, _] => some f
  | _ => none

/-- `e` has the atom `a`. -/
def mentionsAtomS (a : String) : Sexp → Bool
  | .atom b => a == b
  | .expr es => es.attach.any fun ⟨e, _⟩ => mentionsAtomS a e

/-- The body of the defining equation `c` has a quantifier: Logos reads it as a proposition, and
its function as a predicate. -/
def quantifies (c : Sexp) : Bool := match c with
  | .expr [.atom "=", _, b] => mentionsAtomS "forall" b || mentionsAtomS "exists" b
  | _ => false

/-- The equations `kept` without those that mention the function of one of `dropped`, and these
added to `dropped`, until none does (`fuel` rounds, the number of equations). -/
def dropMentioning : Nat → List Sexp → List Sexp → List Sexp × List Sexp
  | 0, kept, dropped => (kept, dropped)
  | n + 1, kept, dropped =>
    let heads := dropped.filterMap sourceHead
    let (out, keep) := kept.partition fun c => heads.any (mentionsAtomS · c)
    if out.isEmpty then (kept, dropped) else dropMentioning n keep (dropped ++ out)

/-- The defining equations of the functions of a certificate, as Logos reads them, if it can,
without their assumptions, which Logos doesn't read in a term: each `(assume c b)` is `b`. Where
the call has a value, its evaluation went through each assumption it met, which held, so the call
equals the body without them: the equation holds on the calls that have values, which is what the
intended model gives (`GoodOn`). When a body has assumptions, each equation also has its `source`,
read with the assumptions marked, which says where the body assumes what. -/
def equations (checked : Checked) : List Equation :=
  let readFrom (srcs : List Sexp) (f : Sexp → Sexp) : Option (List Equation) :=
    match parseProof (equationText { checked with sources := srcs.map f }) with
    | .ok (terms, _) => some (terms.filterMap equationOf)
    | .error _ => none
  -- Logos doesn't read the binder of a `lambda`: where a body has one, the text of all the
  -- equations doesn't parse, and the equations are those of the other functions, without those
  -- whose text mentions the function of a dropped equation, and without those whose body
  -- quantifies: these define predicates, whose calls the query's assumptions, read as Booleans,
  -- don't type, while a function without its equation is a Boolean one; where the query mentions
  -- a dropped function, its typing needs that function's signature, and there are no equations
  let (readable, plain) := match readFrom checked.sources dropAssumes with
    | some es => (checked.sources, es)
    | none =>
      let (_, dropped) := dropMentioning checked.sources.length
        (checked.sources.filter fun c => !hasLambda c && !quantifies c)
        (checked.sources.filter fun c => hasLambda c || quantifies c)
      let heads := dropped.filterMap sourceHead
      let srcs := checked.sources.filter fun c => !dropped.contains c
      if checked.query.any fun q => heads.any (mentionsAtomS · q) then ([], [])
      else (srcs, (readFrom srcs dropAssumes).getD [])
  let read (f : Sexp → Sexp) : List Equation := (readFrom readable f).getD []
  if checked.sources.any hasAssume then
    let marked := read markAssumes
    if marked.length = plain.length then
      List.zipWith (fun e m => { e with source := some m.term }) plain marked
    else plain
  else plain

/-- The equations of the applications of the lambdas of a certificate to their parameters, which
their dispatch function states, read as `equations` reads those of the functions. -/
def lambdaEquations (checked : Checked) : List Equation :=
  equations { checked with sources := checked.lambdaSources }

/-- What the second parse gives: the proof's assumptions as Logos reads them, the base clauses
(the query's assumptions), the fresh-symbol steps and the facts. -/
structure TermSteps where
  assums : List Term
  base : List Term
  fresh : List Step
  facts : List Term
  derived : List Derived
  /-- the defining equations of the functions -/
  equations : List Equation := []
  /-- the equations of the applications of the lambdas, by their dispatch function -/
  lambdas : List Equation := []
  /-- the instances of templates: the definitions of their local symbols, and their clauses -/
  instances : List (List Term × List Term) := []
  /-- the definitions of local symbols of the instances as calls of typing functions, which the
  unfoldings of these calls in other instances mention -/
  typingCalls : List Term := []
  /-- the definitions of the symbols that the clauses of every instance may mention -/
  shared : List Term := []
  /-- the base clauses with the assumptions of the source expressions marked (`markAssumes`) -/
  query : List Term := []
  /-- how many of the defining equations are the reflexivity of an equality -/
  axioms : Nat := 0
  /-- how many base clauses are source expressions, and completeness assumptions -/
  expressions : Nat := 0
  completeBase : Nat := 0
  /-- the kind of each fact, with its clause as the certificate states it -/
  kinds : List (String × Sexp) := []
  /-- the local symbols that the counterexamples of quantifiers define, with their definitions,
  which the source expressions have in their place -/
  cx : List (Term × Term) := []
  /-- whether a source expression still has a local symbol with the definitions of the
  counterexamples and of the symbols that name values in place, where closing the typings
  through their unrolling (`FnHints.fold`) may change it -/
  foldable : Bool := false
  /-- the instances `(=> g u)` that the counterexamples `(=> g (= c u))` state of the
  quantifiers -/
  cxInst : List Term := []
  /-- the datatypes that the certificate has for the tuples: the sorts that its table of the
  symbols of the solver gives a type of tuples, which the script reads back as tuples -/
  tuples : List SmtEval.native_String := []
  /-- the function values of the script and the functions that apply them, as the certificate
  has them in its table of the symbols of the solver -/
  fns : FnHints := {}
  /-- what the trusted steps of the proof conclude, which it assumes (`Checked.trusted`) -/
  trusted : List Term := []
  /-- the tag of each fact, as `kinds`: that of the template clause it is an instance of -/
  tags : List ClauseTag := []
  /-- the counterexamples of the quantifiers of the counterexample instances: for the local
  symbol `c` of each, the constant `k` of the instance `ψ` of the quantifier `q` at it, where there
  is one (`statedCounterexample`), as `(c, k, q, ψ)` -/
  skolems : List (Term × Term × Term × Term) := []
  /-- how many of the source expressions are conclusions of negated instances (`FnHints.negs`) -/
  negs : Nat := 0
  /-- the start of each `Unfold` instance of a template whose source is a call, with that call at
  the instance's values (`Checked.starts`, `Inox/Rules/Model.lean`) -/
  starts : List (Term × Term) := []
  /-- the symbols whose calls guard the quantifiers that the query assumes over the types that
  they are the typings of, which the check takes the bodies of (`allBodies`): the typing symbols
  that the link answers by the typings of their types -/
  guards : List String := []

/-- The steps of the clauses `terms` of the rules `applied`, the terms of the completeness
assumptions following them, and the `Enables` clauses that follow from a definition: those whose
blocker has a plain `Define` of which the target is a conjunct. -/
def ruleSteps (applied : List (String × Nat)) (terms : List Term)
    (made : List (Std.HashSet Nat)) :
    Except String (List Step × List Term × List Derived × List Term) := do
  -- the plain definitions, by the number of their constant, and the constants that the `Define`,
  -- `Root` and `Enables` rules define
  let mut defs : Std.HashMap Nat Term := {}
  let mut defined : Std.HashSet Nat := {}
  let mut rest := terms
  for (kind, n) in applied do
    if kind == "Define" then
      for t in rest.take n do
        match t with
        | .Apply (.Apply (.UOp .eq) c) rhs =>
          if let some i := constNumber c then
            defs := defs.insert i rhs
            defined := defined.insert i
        | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c) _) =>
          if let some i := constNumber c then defined := defined.insert i
        | _ => pure ()
    else if kind == "Root" then
      for t in rest.take n do
        if let some i := constNumber t then defined := defined.insert i
    else if kind == "Enables" then
      for t in rest.take n do
        if let .Apply (.Apply (.UOp .imp) _) c := t then
          if let some i := constNumber c then defined := defined.insert i
    rest := rest.drop n
  let mut terms := terms
  let mut fresh : Array Step := #[]
  let mut facts : Array Term := #[]
  let mut derived : Array Derived := #[]
  let mut targets : Std.HashMap Nat (Term × Array Term) := {}
  let mut targetOrder : Array Nat := #[]
  for ((kind, n), r) in applied.zipIdx do
    let ts := terms.take n
    terms := terms.drop n
    -- whether the instance of the rule makes the constant `c`
    let makes (c : Term) : Bool := match constNumber c with
      | some i => (made.getD r {}).contains i
      | none => false
    if ts.length != n then throw "the parse has fewer assumptions than there are clauses"
    match kind with
    | "Define" | "Hypothesis" | "Root" =>
      for t in ts do fresh := fresh.push (← freshStep kind t)
    | "Enables" =>
      for t in ts do
        match t with
        | .Apply (.Apply (.UOp .imp) b) c =>
          let some i := constNumber c | throw "the target of an Enables rule is not a constant"
          match (constNumber b).bind defs.get? with
          | some rhs =>
            if inConj c rhs then
              derived := derived.push ⟨b, rhs, c⟩
              continue
          | none => pure ()
          match targets.get? i with
          | some (c', bs) => targets := targets.insert i (c', bs.push b)
          | none =>
            targets := targets.insert i (c, #[b])
            targetOrder := targetOrder.push i
        | _ => throw "a clause of an Enables rule doesn't have the shape of its kind"
    | "Counterexample" =>
      for t in ts do
        -- a clause that defines no constant, as the definition of a path that is stated with
        -- its literal on the right, `(= (and b c) p)`, is a fact
        match freshStep "Define" t with
        | .ok st =>
          match constNumber st.const with
          | some i =>
            -- nor is one of a constant that a rule or an earlier clause defines: the equation of
            -- a path that is its blocker, `(= start b)`, or the second case of a definition by
            -- cases; nor one of a constant that the instance doesn't make
            if defined.contains i || fresh.any (·.const == st.const) || !makes st.const then
              facts := facts.push t
            else fresh := fresh.push st
          | none => facts := facts.push t
        | .error _ => facts := facts.push t
    | "Outside" =>
      -- the element outside the sets is a fresh constant that the rule introduces, when its
      -- clauses are those of a step; otherwise they are facts
      let parsed := ts.map fun t => match t with
        | .Apply (.Apply (.UOp .imp) g)
            (.Apply (.UOp .not) (.Apply (.Apply (.UOp .set_member) c) S)) => some (c, g, S)
        | _ => none
      match parsed with
      | some (c, g, _) :: _ =>
        if parsed.all (fun p => match p with
            | some (c', g', _) => c' == c && g' == g
            | none => false) && !fresh.any (·.const == c) then
          fresh := fresh.push (.outside c g (parsed.filterMap (·.map (·.2.2))))
        else facts := facts ++ ts.toArray
      | _ => facts := facts ++ ts.toArray
    | "SameLambda" =>
      -- the representative of a lambda is a fresh constant that the lambda defines, unless an
      -- earlier step has it
      for t in ts do
        match t with
        | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) l) c@(.UConst _ _)) =>
          if fresh.any (·.const == c) then facts := facts.push t
          else fresh := fresh.push (.defineGuardedR c g l)
        | _ => facts := facts.push t
    | _ => facts := facts ++ ts.toArray
  -- The rules are in the order in which the solver applied them: the first `Enables` rule of a
  -- target introduces it, and the others add the blockers of paths that reach it afterwards, whose
  -- clauses are facts (`cyclic`), which hold where each target holds only if one of its blockers
  -- does.
  let mut cyclic : Array Term := #[]
  for i in targetOrder do
    if let some (c, bs) := targets.get? i then
      cyclic := cyclic ++ (bs.toList.drop 1).toArray.map (Extend.mkImp · c)
      fresh := fresh.push (.enables c (bs.toList.take 1))
  return (fresh.toList, facts.toList ++ terms, derived.toList, cyclic.toList)

/-! ## The check -/

/-- The term is a conjunction of constants and Booleans, as the unrolling of a typing is, whose
conjuncts are the results of the typings of the fields: `(and tp1 (and tp2 true))`. -/
def symbolsOnly : Term → Bool
  | .Apply (.Apply (.UOp .and) a) rest => symbolsOnly a && symbolsOnly rest
  | .Boolean _ | .UConst _ _ => true
  | _ => false

/-- The conjunction has a constant, as the unrolling of a typing of fields has, whose results
they are; one of only Booleans, `(and true (and true true))`, has none. -/
def hasConstConj : Term → Bool
  | .Apply (.Apply (.UOp .and) a) rest => hasConstConj a || hasConstConj rest
  | .UConst _ _ => true
  | _ => false

/-- The conjunction has a conjunct `(ite g e false)`, as the refinement of the result of a call
under its precondition, of which a fact unfolds the call rather than the definition. -/
def guardedCallConj : Term → Bool
  | .Apply (.Apply (.UOp .and) a) rest => guardedCallConj a || guardedCallConj rest
  | .Apply (.Apply (.Apply (.UOp .ite) _) _) (.Boolean false) => true
  | _ => false

/-- The constant a term is, if it is one. -/
def asConst : SmtTerm → Option (SmtEval.native_String × SmtType)
  | .UConst s T => some (s, T)
  | _ => none

/-- Adds the names of the constants that the translation of each term mentions to `acc`. -/
def addClauseNames (acc : Std.HashSet SmtEval.native_String) (ts : List Term) :
    Std.HashSet SmtEval.native_String :=
  ts.foldl (fun acc t => Fresh.addNames acc (__eo_to_smt t)) acc

/-- Decides `Step.Fresh`, given a set that contains the name of each constant that the
assumptions mention. -/
def freshB (st : Step) (names : Std.HashSet SmtEval.native_String) : Bool :=
  match asConst (__eo_to_smt st.const) with
  | some (s, T) =>
    !st.isFact && decide (Unreserved s) && !names.contains s &&
      st.parts.all (fun t => !mentions s T (__eo_to_smt t)) &&
      st.clauses.all (fun t => decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool)) && st.wf
  | none => false

/-- Decides `StepsFresh`, given a set that contains the name of each constant that the
assumptions mention. -/
def stepsFreshB : Std.HashSet SmtEval.native_String → List Step → Bool
  | _, [] => true
  | names, st :: sts => freshB st names && stepsFreshB (addClauseNames names st.clauses) sts

/-- The definitions of the local symbols of the instances that are fresh-symbol steps, added to
`fresh` in the order of what their clauses mention: those of the values that the instances make,
but those of the symbols that the base clauses mention, such as a lambda of the query, of those
that have two definitions, such as the result of a typing that a fact also defines, and of those
whose symbol the defining equations `eqs` mention. Nothing relies on this: the check decides
it. -/
def addDefinitions (eqs : List Equation) (base : List Term) (fresh : List Step) (defs : List Term) :
    List Step :=
  let defSteps := defs.filterMap fun t => match freshStep "Define" t with
    | .ok st => some st
    | .error _ => none
  let keeps (st : Step) : Bool := match asConst (__eo_to_smt st.const) with
    | some (s, T) => keepsB eqs s T
    | none => true
  let names := addClauseNames {} base
  let unnamed (st : Step) : Bool := match asConst (__eo_to_smt st.const) with
    | some (s, _) => !names.contains s
    | none => false
  let once (st : Step) : Bool := (defSteps.filter (·.const == st.const)).length == 1
  orderSteps (fresh ++ defSteps.filter fun st => keeps st && unnamed st && once st &&
    !fresh.any (·.const == st.const))

/-- The source expressions and the definitions of the local symbols of the instances, as Logos
reads them, without the definitions of the symbols that nothing declares, which no clause
mentions, if it can read them with the other clauses; failing that, the definitions alone, or the
source expressions alone; and failing that, neither. -/
def usableDefinitions (checked : Checked) : Checked :=
  let names : Std.HashSet String := Std.HashSet.ofList
    ((declarations checked).flatMap fun c => (declaredNames c).getD [])
  let checked := { checked with defined := checked.defined.map (·.filter fun (v, _) =>
    match v with
    | .atom n => names.contains n
    | _ => true) }
  match parseProof (clauseText checked) with
  | .ok _ => checked
  | .error _ =>
    let defs := { checked with expressions := [] }
    match parseProof (clauseText defs) with
    | .ok _ => defs
    | .error _ =>
      let exprs := { checked with defined := [] }
      match parseProof (clauseText exprs) with
      | .ok _ => exprs
      | .error _ => { defs with defined := [] }

/-- The kind of each fact of the rules, with its clause as the certificate states it and its tag
(`Checked.tags`): the kinds of the rules that state facts, in the order of `applied`, but for the
clauses of counterexamples that are definitions in `steps`, and the clauses of lambdas that define
their representatives in `steps`, which are steps. -/
def factEntries (checked : Checked) (counts : List (String × Nat)) (terms : List Term)
    (steps : List Step) : List (String × Sexp × ClauseTag) :=
  let tags := checked.tags ++ List.replicate (checked.applied.length - checked.tags.length) []
  let entries := ((checked.applied.zip tags).zip counts).flatMap fun (((k, cs), ts), (k', _)) =>
    (cs.zip (ts ++ List.replicate (cs.length - ts.length) none)).map fun (c, tag) => (k, k', c, tag)
  (entries.zip terms).filterMap fun ((k, k', c, tag), t) =>
    if ["Define", "Hypothesis", "Root", "Enables"].contains k then none
    else if k' == "Counterexample" && steps.any (fun st => st.clauses == [t]) then none
    else if k == "Outside" && steps.any (fun st => match st with
      | .outside .. => st.clauses.contains t
      | _ => false) then none
    else if k == "SameLambda" && steps.any (fun st => match st, t with
      | .defineGuardedR c g l,
        .Apply (.Apply (.UOp .imp) g') (.Apply (.Apply (.UOp .eq) l') c') =>
        c == c' && g == g' && l == l'
      | _, _ => false) then none
    else some (k, c, tag)

/-- The kind of each fact of the rules, with its clause (`factEntries`). -/
def factKinds (checked : Checked) (counts : List (String × Nat)) (terms : List Term)
    (steps : List Step) : List (String × Sexp) :=
  (factEntries checked counts terms steps).map fun (k, c, _) => (k, c)

/-- The tag of each fact of the rules (`factEntries`). -/
def factTags (checked : Checked) (counts : List (String × Nat)) (terms : List Term)
    (steps : List Step) : List ClauseTag :=
  (factEntries checked counts terms steps).map (·.2.2)

/-- The terms `ts`, each with the kind of the rule of `counts` that it is a clause of. -/
def withKinds : List (String × Nat) → List Term → List (String × Term)
  | [], _ => []
  | (k, n) :: cs, ts => (ts.take n).map (k, ·) ++ withKinds cs (ts.drop n)

/-- The term `t` mentions none of the constants of the steps `sts`. -/
def mentionsNone (sts : List Step) (t : Term) : Bool :=
  let names := addClauseNames {} [t]
  sts.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, _) => !names.contains s
    | none => true

/-- `t` is a constant whose name Logos does not reserve. -/
def unreservedConst (t : Term) : Bool :=
  match asConst (__eo_to_smt t) with
  | some (s, _) => decide (Unreserved s)
  | none => false

/-- `t` is such a constant applied to such constants. -/
def constApp : Term → Bool
  | .Apply f x => constApp f && unreservedConst x
  | t => unreservedConst t

/-- The reflexivity of the equality `h` of the clause `c` of a `Reflexivity` rule of the
certificate, `(=> (= a b) (h a b))`, as a defining equation `(=> (= x y) (h x y))`, for the
constants `x` and `y` numbered `n` and `n + 1`, of the type of `a`, when `h` is made of constants
of the query whose names Logos does not reserve (`constApp`), such as
`(dynLambda!2 |eqBag[BigInt]!0|)`: not the equality of SMT, nor another built-in relation, which
would leave no `Good` model. -/
def reflexivity (n : Nat) (c : Term) : Option Equation :=
  match c with
  | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply h a) _) =>
    if !constApp h then none else
    let T := __eo_typeof a
    let x := Term.UConst n T
    let y := Term.UConst (n + 1) T
    match __eo_to_smt x, __eo_to_smt y with
    | .UConst s T', .UConst s' T'' =>
      some { term := Extend.mkImp (Extend.mkEq x y) (Term.Apply (Term.Apply h x) y),
             args := [x, y], params := [(s, T'), (s', T'')] }
    | _, _ => none
  | _ => none

/-- The reflexivity of the equalities of the `Reflexivity` rules, once each, as defining
equations, for constants numbered after those of `terms`, when they mention none of the constants
of the steps `fresh`. -/
def reflexivities (terms : List Term) (fresh : List Step) (kinds : List (String × Term)) :
    List Equation :=
  let n := (terms.foldl uconsts {}).fold (fun m i => max m i) 0 + 1
  let all := kinds.filterMap fun (k, t) => if k == "Reflexivity" then reflexivity n t else none
  let terms := (all.map (·.term)).eraseDups
  terms.filterMap fun t => (all.find? (·.term == t)).filter fun e => mentionsNone fresh e.term

/-- The constants among the conjuncts of `t`. -/
def conjConsts : Term → List Term
  | .Apply (.Apply (.UOp .and) a) b => conjConsts a ++ conjConsts b
  | t@(.UConst _ _) => [t]
  | _ => []

/-- The constants among the conjuncts of the branches of the conditionals of `t`, as the typings of
the fields of a constructor in the unrolling of a typing: `(ite (is C x) (and tp … true) true)`. -/
def typingConsts : Term → List Term
  | .Apply (.Apply (.Apply (.UOp .ite) _) a) b => conjConsts a ++ typingConsts b
  | _ => []

/-- A root step for each symbol that the certificate lists as left open (`leftOpen`), and for each
constant that is the typing of a term in the unrolling of a typing (`typingConsts`) of a
definition, or that a fact `(=> b (= tp e))` unfolds, which the definitions may mention, unless
`skip` takes it, and that neither the base clauses nor the equations mention and that is not the
constant of a step: such a constant may be true. A root comes before the steps that mention it.
Nothing relies on this: the check decides that the steps are fresh. -/
def unconstrained (eqs : List Equation) (base : List Term) (fresh : List Step) (defs : List Term)
    (facts : List Term) (skip : Term → Bool := fun _ => false) (leftOpen : List Term := []) :
    List Step :=
  let namesB := addClauseNames {} (base ++ eqs.map (·.term))
  let consts := addClauseNames {} (fresh.map (·.const))
  let typings := defs.flatMap (fun d => match d with
    | .Apply (.Apply (.UOp .eq) _) rhs => typingConsts rhs
    | _ => []) ++ facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c@(.UConst _ _)) _) =>
      if skip c then none else some c
    | _ => none
  let ok (c : Term) : Bool :=
    match asConst (__eo_to_smt c) with
    | some (s, T) => T == SmtType.Bool && decide (Unreserved s) && !namesB.contains s &&
        !consts.contains s && eqs.all fun e => !e.params.contains (s, T)
    | none => false
  ((leftOpen.filter fun c => !skip c && ok c) ++ typings.filter ok).eraseDups.map Step.root

/-- The symbols that the certificate lists as left open (`Checked.unconstrained`), as Logos reads
them after the declarations: those that the declarations declare. -/
def unconstrainedTerms (checked : Checked) : List Term :=
  let symbols := checked.unconstrained
  let names : Std.HashSet String :=
    Std.HashSet.ofList ((declarations checked).flatMap fun c => (declaredNames c).getD [])
  let declared := symbols.filter fun
    | .atom n => names.contains n
    | _ => false
  let assumes := declared.zipIdx.map fun (c, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.unconstrained.{i}", c]
  match parseProof ("\n".intercalate ((declarations checked ++ assumes).map text) ++ "\n") with
  | .ok (terms, _) => terms
  | .error _ => []

/-- The source expressions among the clauses `terms` of the second parse, which come last. -/
def expressionTerms (checked : Checked) (terms : List Term) : List Term :=
  terms.drop (checked.query.length + ((checked.applied.map fun (_, cs) => cs.length).sum) +
    checked.complete.length + (checked.defined.map List.length).sum)

/-- The term `t` with `u` in the place of each `c` of the pairs `(c, u)` of `σ`. -/
def replaceAll (σ : List (Term × Term)) (t : Term) : Term :=
  match σ.lookup t with
  | some u => u
  | none => match t with
    | .Apply f a => .Apply (replaceAll σ f) (replaceAll σ a)
    | t => t

/-- The definitions `(c, u, g)` of the local symbols `c` of the counterexamples, each `u` with the
definitions of the same guard `g` in place of the symbols that they define, as often as there are
definitions: the instance of a quantifier over a refined type, `(=> (> lt 0) (> x 0))`, where the
local symbol `lt` of its refinement is `x` on the same path, is then `(=> (> x 0) (> x 0))`. A
definition under another guard, such as that of a symbol of the body of the quantifier on the
path where its premise holds, stays a symbol. -/
def closeAll (σ : List (Term × Term × Term)) : List (Term × Term) :=
  ((List.range σ.length).foldl (fun ρ _ => ρ.map fun (c, u, g) =>
    (c, replaceAll ((ρ.filter (·.2.2 == g)).map fun (c', u', _) => (c', u')) u, g)) σ).map
    fun (c, u, _) => (c, u)

/-- `t` with the definitions `(= v m)` of `defs` of constants `v` in place, `n` times: in what
they put too. -/
def closeDefs (defs : List Term) (n : Nat) (t : Term) : Term :=
  let σ := defs.filterMap fun d => match d with
    | .Apply (.Apply (.UOp .eq) v) m => if (asConst (__eo_to_smt v)).isSome then some (v, m) else none
    | _ => none
  (List.range n).foldl (fun t _ => replaceAll σ t) t

/-- The local symbols that the clauses `(=> g (= c u))` of the counterexamples of quantifiers
define, with their definitions, each with the place of its rule among the counterexample rules. -/
def cxDefsAt (applied : List (String × Nat)) (terms : List Term) :
    List (Nat × Term × Term × Term) :=
  let rec go : Nat → List (String × Nat) → List Term → List (Nat × Term × Term × Term)
    | _, [], _ => []
    | i, (k, n) :: rest, ts =>
      if k == "Counterexample" then
        ((ts.take n).filterMap fun t => match t with
          | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c) u) =>
            if (asConst (__eo_to_smt c)).isSome then some (i, c, u, g) else none
          | _ => none) ++ go (i + 1) rest (ts.drop n)
      else go i rest (ts.drop n)
  go 0 applied terms

/-- The local symbols that the clauses `(=> g (= c u))` of the counterexamples of quantifiers
define, with their definitions. -/
def cxDefs (applied : List (String × Nat)) (terms : List Term) : List (Term × Term × Term) :=
  (cxDefsAt applied terms).map (·.2)

/-- The constants that a term mentions. -/
def constTerms (acc : List Term) : Term → List Term
  | t@(.UConst _ _) => if acc.contains t then acc else acc ++ [t]
  | .Apply f a => constTerms (constTerms acc f) a
  | _ => acc

/-- The constants that a term mentions as values, not applied to arguments. -/
def valueConsts (acc : List Term) : Term → List Term
  | t@(.UConst _ _) => if acc.contains t then acc else acc ++ [t]
  | .Apply f a =>
    let acc := match f with
      | .Apply _ _ => valueConsts acc f
      | _ => acc
    valueConsts acc a
  | _ => acc

/-- The quantifier of one variable of which `ψ` is the instance at its constant `k`: `ψ` with a
variable of the sort of `k` in its place. -/
def abstractConst (k ψ : Term) : Term :=
  match k with
  | .UConst _ T =>
    let x := Term.Var (.String (SmtEval.native_string_lit "skolem!x")) T
    Term.Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons x) .__eo_List_nil))
      (replaceAll [(k, x)] ψ)
  | _ => ψ

/-- Steps that make the constants `ks` values at which the facts `φs` hold, where some values do:
for each constant `k`, from the first, the counterexample (`Step.skolem`) of the quantifier over
`k` of the negation of the conjunction of the facts with the constants after `k` bound, by a
variable of their own. The clause of the step of `k` states that the conjunction, with the
constants after `k` bound, holds at `k` where it holds at some value of `k`: together, the
clauses state that the facts hold where some values of the constants make them hold. -/
def witnessSteps (ks φs : List Term) : List Step :=
  match φs with
  | [] => []
  | φ :: rest =>
    (ks.zipIdx.foldr (fun (k, i) (acc, g) => match k with
      | .UConst _ T =>
        let x := Term.Var (.String (SmtEval.native_string_lit s!"witness!x{i}")) T
        let ψ := Term.Apply (.UOp .not) g
        let q := Term.Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons x)
          .__eo_List_nil)) (replaceAll [(k, x)] ψ)
        (Step.skolem k q ψ :: acc, Term.Apply (.UOp .not) q)
      | _ => (acc, g)) ([], rest.foldl Extend.mkAnd φ)).1

/-- The counterexample `k` of the instance `(=> true ψ)` of a quantifier of one variable, with the
quantifier, where the certificate states that `k` is the constant numbered `n`: if `ψ` mentions
it, every other constant of `ψ` is one that a clause of `names` mentions or a step of `fresh`
defines, and the quantifier of which `ψ` is the instance at `k` is one (`skolemB`). -/
def statedCounterexample (names : Std.HashSet SmtEval.native_String) (fresh : List Step) (n : Nat)
    (u : Term) : Option (Term × Term) :=
  let ψ := Instantiate.unguard u
  let cs := valueConsts [] ψ
  match cs.find? (constNumber · == some n) with
  | some k =>
    let others := cs.all fun k' => k' == k || match asConst (__eo_to_smt k') with
      | some (s, _) => names.contains s || fresh.any (·.const == k')
      | none => true
    if others && skolemB k (abstractConst k ψ) ψ then some (k, abstractConst k ψ) else none
  | none => none

/-- The steps `fresh` with, before each definition `(=> g (= c u))` of a local symbol `c` of the
counterexamples `cs` of quantifiers, a step that makes the constant `k` of `u` a counterexample of
the quantifier of which `u` is the instance at `k` (`statedCounterexample`), if it can be fresh there.
Nothing relies on this: the check decides it. -/
def withSkolems (base : List Term) (cs : List (Term × Term × Term)) (fresh : List Step) :
    List Step := Id.run do
  let mut names := addClauseNames {} base
  let mut out : Array Step := #[]
  for st in fresh do
    if let .defineGuarded c _ u := st then
      if let some (_, k, q) := cs.find? (·.1 == c) then
        let sk := Step.skolem k q (Instantiate.unguard u)
        if freshB sk names then
          out := out.push sk
          names := addClauseNames names sk.clauses
    out := out.push st
    names := addClauseNames names st.clauses
  return out.toList

/-- The definitions `(= c l)` of the variables `c` of the lambdas of the equations `lams` that the
base clauses don't mention, as the variable `l` of another lambda that they mention and whose
equation is that of `c` with `l` for `c`: a comparison of two function values goes through fresh
copies of their lambdas, which the certificate declares and doesn't define. Nothing relies on
this: a definition is a step only where its symbol is fresh (`addDefinitions`). -/
def lambdaCopies (base : List Term) (lams : List Equation) : List Term :=
  let names := addClauseNames {} base
  let named (c : Term) : Bool := match asConst (__eo_to_smt c) with
    | some (s, _) => names.contains s
    | none => true
  lams.filterMap fun e => match e.args with
    | c :: _ =>
      if named c then none
      else lams.findSome? fun e' => match e'.args with
        | l :: _ =>
          if named l && replaceAll [(c, l)] e.term == e'.term then
            some (.Apply (.Apply (.UOp .eq) c) l)
          else none
        | [] => none
    | [] => none

/-- The constants of `t`. -/
def constsOf : Term → List Term
  | .Apply f a => constsOf f ++ constsOf a
  | c@(.UConst _ _) => [c]
  | _ => []

/-- The Boolean symbols that the facts say are false, `(not c)` or `(=> g (not c))`. -/
def falseSyms (facts : List Term) : List Term :=
  (facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.UOp .not) c@(.UConst _ _)) => some c
    | .Apply (.UOp .not) c@(.UConst _ _) => some c
    | _ => none).eraseDups.filter fun c =>
      decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool)

/-- The Boolean symbols that the facts `facts` of the rules of kind `Unreachable` say are false,
and those that they are defined from under a guard, through the guarded definitions of `fresh`:
the failures of the calls that cannot fail, and of the calls of their bodies. -/
def unreachedSyms (fresh : List Step) (facts : List Term) : List Term := Id.run do
  let isBool (c : Term) : Bool := decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool)
  let mut seen : List Term := falseSyms facts
  let mut todo := seen
  for _ in [0:fresh.length + 1] do
    if todo.isEmpty then break
    let next := (todo.flatMap fun c => fresh.flatMap fun st => match st with
      | .defineGuarded c' _ rhs => if c' == c then (constsOf rhs).filter isBool else []
      | _ => []).eraseDups.filter fun c =>
        !seen.contains c && fresh.all fun st => match st with
          | .defineGuarded _ _ _ => true
          | st => st.const != c
    seen := seen ++ next
    todo := next
  return seen

/-- The steps `fresh` where the guarded definition `(=> g (= c rhs))` of a symbol `c` of
`unreachedSyms` is the definition `(= c (and g rhs))`, which makes `c` false where the guard is,
and the clauses of these guarded definitions, which are then facts. -/
def strictDefs (fresh : List Step) (facts : List Term) : List Step × List Term :=
  let syms := unreachedSyms fresh facts
  (fresh.map fun st => match st with
    | .defineGuarded c g rhs => if syms.contains c then .define c (Extend.mkAnd g rhs) else st
    | st => st,
   fresh.flatMap fun st => match st with
    | .defineGuarded c _ _ => if syms.contains c then st.clauses else []
    | _ => [])

/-- The definitions `(= c false)` of the symbols `c` of `syms` that are the symbol of no step of
`fresh` or definition of `defs`: the failure of a call that cannot fail is a symbol that the
certificate declares and only says is unreachable, or that only the definition of another
mentions, where the solver didn't unfold the call. Nothing relies on this: a definition is a
step only where its symbol is fresh (`addDefinitions`). -/
def unreachedDefs (fresh : List Step) (defs syms : List Term) : List Term :=
  let taken (c : Term) : Bool := fresh.any (·.const == c) || defs.any fun d => match d with
    | .Apply (.Apply (.UOp .eq) v) _ => v == c
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v) _) => v == c
    | _ => false
  syms.filterMap fun c =>
    if taken c then none else some (.Apply (.Apply (.UOp .eq) c) (.Boolean false))

/-- The names of the typing functions, as Logos reads them (`typingFunNames`). -/
structure TypingCalls where
  names : Std.HashSet SmtEval.native_String

/-- The typing functions named `ns`. -/
def TypingCalls.ofNames (ns : List String) : TypingCalls :=
  ⟨Std.HashSet.ofList (ns.map fun n => n.toList.map Char.toNat)⟩

/-- `t` is a call of a typing function. -/
def TypingCalls.is (c : TypingCalls) (t : Term) : Bool :=
  match __eo_to_smt t with
  | .Apply (.UConst n _) _ => c.names.contains n
  | _ => false

/-- `t` mentions a typing function. -/
def TypingCalls.mentions (c : TypingCalls) (t : Term) : Bool :=
  (addClauseNames {} [t]).toList.any c.names.contains

/-- The names that Logos reads the typing functions of the checker (`Inox.typingFnName`) with,
as `constFunNames`. -/
def typingFunNames (checked : Checked) : List String := Id.run do
  let mut i := 0
  let mut out : List String := []
  for c in declarations checked do
    match c with
    | .expr (.atom "declare-const" :: .atom n :: _) | .expr (.atom "declare-fun" :: .atom n :: _) =>
      i := i + 1
      if n.startsWith "typing." then out := s!"@u.{i}" :: out
    | _ => pure ()
  return out

/-- The typing functions and symbols of the checker (`typingFunNames`), each with the name that
Logos reads it with and its own name. -/
def typingSymbolNames (checked : Checked) : List (String × String) := Id.run do
  let mut i := 0
  let mut out : List (String × String) := []
  for c in declarations checked do
    match c with
    | .expr (.atom "declare-const" :: .atom n :: _) | .expr (.atom "declare-fun" :: .atom n :: _) =>
      i := i + 1
      if n.startsWith "typing." then out := (s!"@u.{i}", n) :: out
    | _ => pure ()
  return out

/-- The steps of the clauses `terms` of the second parse: the base clauses are the query's
assumptions, the source expressions of the instances of `expression` kind and the completeness
assumptions, those of the latter two that mention none of the constants of the steps of the
rules; the other completeness assumptions are facts, and the other source expressions are left
out. The fresh-symbol steps are those of the rules, a root step for each constant that only ends
disjunctions of facts (`unconstrained`), and the definitions of the local symbols of the instances
that can be steps (`addDefinitions`). -/
def termStepsOfW (checked : Checked) (terms : List Term)
    (tups : List SmtEval.native_String) (fns : FnHints) (equations0 : List Equation)
    (marked0 : Thunk (Except String (List Term × CCmdList))) (given0 : List Term)
    (lambdas0 : List Equation) :
    Except String TermSteps :=
  let typingCall := TypingCalls.ofNames (typingFunNames checked)
  let nq := checked.query.length
  let counts := checked.applied.zipIdx.map fun ((k, cs), i) =>
    (if checked.counterexamples.contains i then "Counterexample" else k, cs.length)
  let ndefs := checked.defined.map List.length
  let nrules := (counts.map (·.2)).sum
  let nc := checked.complete.length
  let rest := terms.drop nq
  let ruleTerms := rest.take nrules
  let completeTerms := (rest.drop nrules).take nc
  let defs := (rest.drop (nrules + nc)).take ndefs.sum
  let cxs := cxDefs counts ruleTerms
  -- the constants that the instances make, by their number, which is their place among the
  -- declarations
  let numbers : Std.HashMap String Nat := Std.HashMap.ofList
    (((declarations checked).filterMap fun d => match d with
      | .expr (.atom "declare-fun" :: .atom n :: _) | .expr (.atom "declare-const" :: .atom n :: _) => some n
      | _ => none).zipIdx.map fun (n, i) => (n, i + 1))
  let made := checked.made.map fun ms =>
    Std.HashSet.ofList (ms.filterMap fun m => numbers.get? (text m))
  match ruleSteps counts ruleTerms made with
  | .error e => .error e
  | .ok (fresh0, facts, derived, cyclic) =>
    -- the failures that the facts say are false are false where their guards are
    let unreachable := ((facts.zip (factKinds checked counts ruleTerms fresh0)).filter
      (·.2.1 == "Unreachable")).map (·.1)
    let (fresh, strict) := strictDefs fresh0 unreachable
    let unreached := (falseSyms facts ++ unreachedSyms fresh0 unreachable).eraseDups
    -- the counterexamples of the quantifiers that the certificate states (`Checked.skolems`): that
    -- of a quantifier of one variable, and none for one of several; the source expressions have
    -- the instances at them in the place of the local symbols, so that a counterexample is only
    -- fresh where the source expressions are not base clauses
    let queryNames := addClauseNames {}
      (terms.take nq ++ completeTerms ++ rest.drop (nrules + nc + ndefs.sum))
    let statedSkolems := checked.skolems.map (·.filterMap fun k => numbers.get? (text k))
    let sks := (cxDefsAt counts ruleTerms).filterMap fun (i, c, u, _) =>
      (match statedSkolems[i]? with
        | some [n] => statedCounterexample queryNames fresh n u
        | _ => none).map fun (k, q) => (c, k, q)
    -- the instance at a counterexample where the evaluation of its body may fail holds unless it
    -- fails, `(=> tp (or body f))`, with a failure literal `f` that a definition `(=> g (= f m))`
    -- under the guard `g` of the instance defines: the source expressions have `m`, with `g` true,
    -- in its place, as they have the instance in the place of the local symbol
    let failLits : List (Term × Term) := cxs.filterMap fun (_, u, g) => match u with
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .or) _)
          (.Apply (.Apply (.UOp .or) f) (.Boolean false))) => some (f, g)
      | _ => none
    let failDefs : List (Term × Term) := fresh.filterMap fun st => match st with
      | .defineGuarded f g m =>
        if failLits.contains (f, g) then some (f, replaceAll [(g, .Boolean true)] m) else none
      | _ => none
    let cx := (closeAll cxs).map fun (c, u) => (c, replaceAll failDefs u)
    -- a source expression that the definitions of the counterexamples leave with a local symbol
    -- of another guard, such as the typing of the counterexample, has the definitions of the
    -- symbols that name values in place too (`closeDefs`)
    let cxD := cx.map fun (c, u) => (c, closeDefs defs 8 u)
    -- a typing that the solver unrolls, such as that of a function with a refined codomain, has
    -- its definitions through the unrolling in place (`TypingFold.closeTyping`), where those of the
    -- symbols that name values leave a local symbol
    -- only computed for the folded reading: it is costly on large certificates
    let cxT := if !fns.fold then [] else cxD.map fun (c, u) => (c, TypingFold.closeTyping
      (TypingFold.typingSubst defs (ruleTerms ++ facts) (TypingFold.enablesClauses counts ruleTerms)
        given0) 16 u)
    let exprTerms := (rest.drop (nrules + nc + ndefs.sum)).map fun e =>
      let e1 := replaceAll cx e
      if mentionsNone fresh e1 then e1 else
      let e2 := replaceAll cxD e
      if mentionsNone fresh e2 then e2 else
      if fns.fold then replaceAll cxT e else e2
    -- a source expression that is the negation of an instance at a counterexample whose guard
    -- stays a local symbol, such as the typing of the function value that the counterexample
    -- codes, has its conclusion false where it holds: a source expression too
    let negConcl (e : Term) : Option Term := match e with
      | .Apply (.UOp .not) (.Apply (.Apply (.UOp .imp) _) b) =>
        if mentionsNone fresh b then some (.Apply (.UOp .not) b) else none
      | _ => none
    let negs := if fns.negs then (exprTerms.filter (!mentionsNone fresh ·)).filterMap negConcl
      else []
    let exprs := exprTerms.filter (mentionsNone fresh) ++ negs
    let (completeBase, completeFacts) :=
      (completeTerms.zip checked.complete).partition fun (t, _) => mentionsNone fresh t
    let base := terms.take nq ++ exprs ++ completeBase.map (·.1)
    let axioms := reflexivities terms fresh (withKinds counts ruleTerms)
    let eqs := (equations0 ++ axioms).map ({ · with tuples := tups, fns := fns })
    -- the definitions of the symbols that name values over the symbols of the query only, such
    -- as the typing of a set, which is true, or a constructor with an invariant: the clauses
    -- of another instance than theirs may mention them
    let defined : Std.HashSet SmtEval.native_String := Std.HashSet.ofList (defs.filterMap fun d =>
      match d with
      | .Apply (.Apply (.UOp .eq) v) _ => (asConst (__eo_to_smt v)).map (·.1)
      | _ => none)
    let ground (rhs : Term) : Bool :=
      (addClauseNames {} [rhs]).all fun n => !defined.contains n
    let trues := defs.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) _) (.Boolean true) => true
      | .Apply (.Apply (.UOp .eq) _) rhs =>
        decide (__smtx_typeof (__eo_to_smt rhs) ≠ .Bool) && ground rhs
      | _ => false
    -- the definitions and the clauses of each instance
    let instances := (counts.zip ndefs).foldl
      (fun (acc : List (List Term × List Term) × List Term × List Term) ((k, n), nd) =>
        let (out, cs, ds) := acc
        let out :=
          if k == "Unfold" || k == "Instance" || k == "Counterexample" then
            out ++ [(ds.take nd ++ trues, cs.take n)]
          else out
        (out, cs.drop n, ds.drop nd)) ([], ruleTerms, defs)
    let facts := facts ++ completeFacts.map (·.1)
    -- the facts that the template generator makes as the definition of a local symbol, the
    -- negation of a quantifier as its instance, or as the definition of the result of a typing,
    -- `(=> b (= result e))`, which is whether the value is of the type and may be false, as that
    -- of an argument outside of the domain of a function: they are definitions where they can be
    -- steps
    -- a typing that an instance defines as the call of a typing function (`typingSymbolCalls`)
    -- is that call, of which the fact is an unfolding
    let called (c : Term) : Bool := defs.any fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) rhs => v == c && typingCall.is rhs
      | _ => false
    let tagDefs := (facts.zip (factTags checked counts ruleTerms fresh)).filterMap fun (t, tag) =>
      match tag, t with
      | some ("forall", "negated-instance"), .Apply (.Apply (.UOp .eq) _) _ => some t
      | some ("typing", "result"),
        .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c@(.UConst _ _)) _) =>
        if called c then none else some t
      | _, _ => none
    -- the element and the rest that the typing of a set splits a set that is not empty into,
    -- `(=> b (= s (set.union (set.insert e empty) r)))`, are the element that Logos chooses of it
    -- and the others, where they can be steps
    let splitDefs := facts.flatMap fun t => match t with
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) s)
          (.Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) e) _)) r)) =>
        let ch := Term.Apply (.UOp .set_choose) s
        [Extend.mkEq e ch,
          Extend.mkEq r (.Apply (.Apply (.UOp .set_minus) s) (.Apply (.UOp .set_singleton) ch))]
      | _ => []
    -- unless the definitions already define them, or the marked readings of the source
    -- expressions (`termSteps`) mention them: a symbol defined twice is no step, and neither is
    -- a variable of the query
    let markedNames : Std.HashSet SmtEval.native_String :=
      if checked.expressions.any hasAssume then
        match marked0.get with
        | .ok (ms, _) => addClauseNames {} (expressionTerms checked ms)
        | .error _ => {}
      else {}
    let splitDefs := splitDefs.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) _ =>
        !((asConst (__eo_to_smt v)).map (fun (n, _) => defined.contains n || markedNames.contains n)
          |>.getD false)
      | _ => true
    -- a typing whose result a fact defines, such as that of the rest of a set, is that
    -- definition rather than true, which Logos reads its source expression as, unless the
    -- clauses of the typing of a set mention it: they hold with the definitions of their symbols
    let tagged := tagDefs.filterMap fun t => match t with
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c) _) => some c
      | _ => none
    let clauseTags := (checked.applied.zip (checked.tags ++
        List.replicate (checked.applied.length - checked.tags.length) [])).flatMap
      fun ((_, cs), ts) => (ts ++ List.replicate (cs.length - ts.length) none).take cs.length
    let instClauses := instances.1.flatMap (·.2)
    let setNames := addClauseNames {} ((ruleTerms.zip clauseTags).filterMap fun (t, tag) =>
      if tag.map (·.1) == some "type-set-type" && instClauses.contains t && !tagDefs.contains t
      then some t else none)
    let defs := defs.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) c) (.Boolean true) =>
        !tagged.contains c ||
          ((asConst (__eo_to_smt c)).map (setNames.contains ·.1) |>.getD false)
      | _ => true
    let defs := defs ++ tagDefs ++ splitDefs
    -- a constant that a fact `(=> b (= c e))` unfolds and that has a definition other than the
    -- unrolling of a typing, `(ite (is C x) (and tp …) true)`, is that definition, where it can
    -- be a step, and may be true otherwise; a then-branch of only `true` conjuncts is no such
    -- unrolling, and one with a conjunct `(ite g e false)`, the refinement of a call under its
    -- precondition, is the call's, which a fact unfolds rather than the definition, as is one
    -- that is an implication `(=> w e)`, a refinement under a choice, as in the typing of a pi
    let defd (c : Term) : Bool := defs.any fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) rhs@(.Apply (.Apply (.Apply (.UOp .ite) _) th) (.Boolean true)) =>
        v == c && (typingCall.mentions rhs ||
          (!(symbolsOnly th && hasConstConj th) && !guardedCallConj th &&
            !(match th with | .Apply (.Apply (.UOp .imp) _) _ => true | _ => false)))
      | .Apply (.Apply (.UOp .eq) v) _ => v == c
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v) _) => v == c
      | _ => false
    let given := given0
    let lams := lambdas0.map ({ · with tuples := tups, fns := fns })
    let copies := lambdaCopies base lams
    let tried :=
      let fresh' := unconstrained eqs base fresh defs facts defd given ++ fresh
      addDefinitions eqs base fresh' (defs ++ copies ++ unreachedDefs fresh' defs unreached)
    let placed (c : Term) : Bool := defd c && tried.any fun st => match st with
      | .define c' _ => c' == c
      | .defineGuarded c' _ _ => c' == c
      | _ => false
    let fresh := unconstrained eqs base fresh defs facts placed given ++ fresh
    let falses := unreachedDefs fresh defs unreached
    let facts := facts ++ cyclic ++ strict
    .ok { assums := [], base,
          fresh := withSkolems base sks
            (addDefinitions eqs base fresh (defs ++ copies ++ falses)),
          facts, derived, equations := eqs, tuples := tups,
          lambdas := lams,
          instances := instances.1, shared := trues, axioms := axioms.length,
          typingCalls := defs.filter fun d => match d with
            | .Apply (.Apply (.UOp .eq) _) rhs => typingCall.is rhs
            | _ => false,
          expressions := exprs.length, negs := negs.length,
          foldable := exprTerms.any fun e => !mentionsNone fresh e,
          completeBase := completeBase.length,
          kinds := factKinds checked counts ruleTerms (fresh ++ fresh0) ++
            (completeFacts.map fun (_, c) => ("complete", c)) ++
            (cyclic.map fun _ => ("Enables", .atom "cycle")) ++
            strict.map fun _ => ("Define", .atom "guarded"), cx,
          tags := factTags checked counts ruleTerms (fresh ++ fresh0) ++
            (completeFacts.map fun _ => none) ++ (cyclic.map fun _ => none) ++
            strict.map fun _ => none,
          cxInst := cxs.map fun (_, u, g) => .Apply (.Apply (.UOp .imp) g) u,
          skolems := sks.filterMap fun (c, k, q) => (cxs.find? (·.1 == c)).map fun (_, u, _) =>
            (c, k, q, Instantiate.unguard u) }

/-- `termStepsOfW` with what it reads of the certificate (its equations, the marked reading of its
clauses, its unconstrained symbols and the equations of its lambdas) read from `checked`. -/
def termStepsOf (checked : Checked) (terms : List Term)
    (tups : List SmtEval.native_String := []) (fns : FnHints := {}) :
    Except String TermSteps :=
  termStepsOfW checked terms tups fns (equations checked)
    (Thunk.mk fun _ => parseProof (clauseText checked (markAssumes ∘ typingsTrue)))
    (unconstrainedTerms checked) (lambdaEquations checked)

/-- The marked assumption `(ite (xor c false) b b)` (`markAssumes`) is in `t`. -/
def hasMark : Term → Bool
  | .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) _) (.Boolean false))) _) _ =>
    true
  | .Apply f a => hasMark f || hasMark a
  | _ => false

/-- The conditions of the marked assumptions of `t` (`markAssumes`) that hold where `t` is true:
those around it and those of its conjuncts. -/
def condTerms : Term → List Term
  | .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) c) (.Boolean false))) b) _ =>
    c :: condTerms b
  | .Apply (.Apply (.UOp .and) a) b => condTerms a ++ condTerms b
  | _ => []

/-- The names that Logos reads the symbols that the checker declares for what it doesn't read
(`Inox/Opaque.lean`), whose names start with `inox.`, with: Logos names the `i`-th constant or
function that the declarations declare `@u.i`; those whose names start with `pre`. -/
def opaqueNames (checked : Checked) (pre : String := "inox.") :
    Std.HashSet SmtEval.native_String := Id.run do
  let mut i := 0
  let mut out : Std.HashSet SmtEval.native_String := {}
  for c in declarations checked do
    match c with
    | .expr (.atom "declare-const" :: .atom n :: _) | .expr (.atom "declare-fun" :: .atom n :: _) =>
      i := i + 1
      if n.startsWith pre then out := out.insert (s!"@u.{i}".toList.map Char.toNat)
    | _ => pure ()
  return out

/-- The names that Logos reads the functions `inox.const` that the checker declares for the
constant arrays (`Inox/Opaque.lean`) with, as `opaqueNames`. -/
def constFunNames (checked : Checked) : List String := Id.run do
  let mut i := 0
  let mut out : List String := []
  for c in declarations checked do
    match c with
    | .expr (.atom "declare-const" :: .atom n :: _) | .expr (.atom "declare-fun" :: .atom n :: _) =>
      i := i + 1
      if n == "inox.const" then out := s!"@u.{i}" :: out
    | _ => pure ()
  return out

/-- The names that Logos reads the functions that the checker declares for the operations on
floating-point numbers (`Inox/Opaque.lean`) with, as `opaqueNames`, with their names. -/
def fpFunNames (checked : Checked) : List (String × String) := Id.run do
  let mut i := 0
  let mut out : List (String × String) := []
  for c in declarations checked do
    match c with
    | .expr (.atom "declare-const" :: .atom n :: _) | .expr (.atom "declare-fun" :: .atom n :: _) =>
      i := i + 1
      if n.startsWith "inox.fp." || n.startsWith "inox.to_fp" then out := (s!"@u.{i}", n) :: out
    | _ => pure ()
  return out

/-- Whether the term `t` mentions one of the symbols `names`. -/
def mentionsAny (names : Std.HashSet SmtEval.native_String) (t : Term) : Bool :=
  (addClauseNames {} [t]).toList.any names.contains

/-- What the trusted steps of the proof conclude (`Checked.trusted`), as Logos reads them after the
declarations; none if Logos can't read them, which only makes the check fail. -/
def trustedTerms (checked : Checked) : List Term :=
  if checked.trusted.isEmpty then [] else
  let assumes := checked.trusted.zipIdx.map fun (c, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.trusted.{i}", c]
  match parseProof ("\n".intercalate ((declarations checked ++ assumes).map text) ++ "\n") with
  | .ok (terms, _) => terms
  | .error _ => []



/-- Parses the proof and the clauses, and makes the steps of the rules. The datatypes of the names
`tups` are read back as tuples (`TermSteps.tuples`), and the constants and the functions of `fns`
as function values and as their applications (`TermSteps.fns`): both are hints, which the reading
is checked with and that nothing relies on. -/
def termSteps (checked : Checked) (tups : List SmtEval.native_String := [])
    (fns : FnHints := {}) (gs : List String := []) : Except String TermSteps :=
  match parseProof checked.proof with
  | .error e => .error s!"Logos can't read the proof: {e}"
  | .ok (assums, _) =>
    let checked := usableDefinitions checked
    match parseProof (clauseText checked) with
    | .error e => .error s!"Logos can't read the clauses: {e}"
    | .ok (terms, _) => (termStepsOf checked terms tups fns).map fun r =>
      -- the source expressions that have assumptions, each with its marked reading
      let marked :=
        if checked.expressions.any hasAssume then
          match parseProof (clauseText checked (markAssumes ∘ typingsTrue)) with
          | .ok (ms, _) => ((expressionTerms checked terms).map (replaceAll r.cx)).zip
              ((expressionTerms checked ms).map (replaceAll r.cx))
          | .error _ => []
        else []
      let query := r.base.map fun t => ((marked.find? (·.1 == t)).map (·.2)).getD t
      -- the conditions of the assumptions that hold where the query does, which have no
      -- assumption or binder and mention no constant of the steps, are base clauses too
      let conds := ((query.flatMap condTerms).filter fun c =>
        !hasMark c && noBinder (__eo_to_smt c) && mentionsNone r.fresh c &&
          !r.base.contains c).eraseDups
      -- what a trusted step concludes of the symbols that stand for what Logos doesn't read
      -- holds where they mean what SMT-LIB says, not in every model: it is a fact
      let names := opaqueNames checked
      let (opq, trusted) := (trustedTerms checked).zip checked.trusted |>.partition
        fun (t, _) => !names.isEmpty && mentionsAny names t
      -- the skolems of floating-point numbers that cvc5 prints without their terms are
      -- constants of their own (`Inox/Opaque.lean`), of which what it concludes holds at their
      -- values: values at which it holds, where some are (`witnessSteps`)
      let sks := opaqueNames checked "inox.fpsk!"
      let skFacts := if sks.isEmpty then [] else (opq.map (·.1)).filter (mentionsAny sks)
      let ks := (skFacts.foldl constTerms []).filter fun k => match asConst (__eo_to_smt k) with
        | some (s, _) => sks.contains s
        | none => false
      -- the counterexamples of quantifiers that the base clauses don't mention, such as the code
      -- of a function value that only the facts apply, are variables of the query, which the
      -- link with the input chooses, as their reflexive equalities
      let baseNames := addClauseNames {} r.base
      let cxEqs := ((r.skolems.map fun (_, k, _, _) => k).eraseDups.filter fun k =>
        match asConst (__eo_to_smt k) with
        | some (s, .Int) => !baseNames.contains s && mentionsNone r.fresh k
        | _ => false).map fun k => Term.Apply (.Apply (.UOp .eq) k) k
      { r with assums, query := query ++ cxEqs, base := r.base ++ conds ++ cxEqs,
               trusted := trusted.map (·.1), fns,
               fresh := r.fresh ++ witnessSteps ks skFacts,
               facts := r.facts ++ opq.map (·.1),
               kinds := r.kinds ++ opq.map fun (_, c) => ("Trusted", c),
               tags := r.tags ++ opq.map fun _ => none,
               starts := startTerms checked, guards := gs }

/-- What `termSteps` reads of a certificate whatever the hints: the parses of its proof and of its
clauses, and what it reads of these, each computed where it is first needed. A certificate is read
with several hints (`termSteps`'s `tups` and `fns`), each of which `termStepsP` reads with the same
`Parsed`, which parses the certificate once. -/
structure Parsed where
  proof : Thunk (Except String (List Term × CCmdList))
  usable : Thunk Checked
  clauses : Thunk (Except String (List Term × CCmdList))
  marked : Thunk (Except String (List Term × CCmdList))
  eqs : Thunk (List Equation)
  given : Thunk (List Term)
  lams : Thunk (List Equation)
  names : Thunk (Std.HashSet SmtEval.native_String)
  sks : Thunk (Std.HashSet SmtEval.native_String)
  trusted : Thunk (List Term)
  starts : Thunk (List (Term × Term))

/-- What `termSteps` reads of `checked` whatever the hints. -/
def parsed (checked : Checked) : Parsed :=
  let u : Thunk Checked := Thunk.mk fun _ => usableDefinitions checked
  { proof := Thunk.mk fun _ => parseProof checked.proof
    usable := u
    clauses := Thunk.mk fun _ => parseProof (clauseText u.get)
    marked := Thunk.mk fun _ => parseProof (clauseText u.get (markAssumes ∘ typingsTrue))
    eqs := Thunk.mk fun _ => equations u.get
    given := Thunk.mk fun _ => unconstrainedTerms u.get
    lams := Thunk.mk fun _ => lambdaEquations u.get
    names := Thunk.mk fun _ => opaqueNames u.get
    sks := Thunk.mk fun _ => opaqueNames u.get "inox.fpsk!"
    trusted := Thunk.mk fun _ => trustedTerms u.get
    starts := Thunk.mk fun _ => startTerms u.get }

/-- `termSteps`, with what it reads of the certificate whatever the hints from `p`. -/
def termStepsP (p : Parsed) (tups : List SmtEval.native_String := [])
    (fns : FnHints := {}) (gs : List String := []) : Except String TermSteps :=
  match p.proof.get with
  | .error e => .error s!"Logos can't read the proof: {e}"
  | .ok (assums, _) =>
    let checked := p.usable.get
    match p.clauses.get with
    | .error e => .error s!"Logos can't read the clauses: {e}"
    | .ok (terms, _) => (termStepsOfW checked terms tups fns p.eqs.get p.marked p.given.get p.lams.get).map fun r =>
      -- the source expressions that have assumptions, each with its marked reading
      let marked :=
        if checked.expressions.any hasAssume then
          match p.marked.get with
          | .ok (ms, _) => ((expressionTerms checked terms).map (replaceAll r.cx)).zip
              ((expressionTerms checked ms).map (replaceAll r.cx))
          | .error _ => []
        else []
      let query := r.base.map fun t => ((marked.find? (·.1 == t)).map (·.2)).getD t
      -- the conditions of the assumptions that hold where the query does, which have no
      -- assumption or binder and mention no constant of the steps, are base clauses too
      let conds := ((query.flatMap condTerms).filter fun c =>
        !hasMark c && noBinder (__eo_to_smt c) && mentionsNone r.fresh c &&
          !r.base.contains c).eraseDups
      -- what a trusted step concludes of the symbols that stand for what Logos doesn't read
      -- holds where they mean what SMT-LIB says, not in every model: it is a fact
      let names := p.names.get
      let (opq, trusted) := p.trusted.get.zip checked.trusted |>.partition
        fun (t, _) => !names.isEmpty && mentionsAny names t
      -- the skolems of floating-point numbers that cvc5 prints without their terms are
      -- constants of their own (`Inox/Opaque.lean`), of which what it concludes holds at their
      -- values: values at which it holds, where some are (`witnessSteps`)
      let sks := p.sks.get
      let skFacts := if sks.isEmpty then [] else (opq.map (·.1)).filter (mentionsAny sks)
      let ks := (skFacts.foldl constTerms []).filter fun k => match asConst (__eo_to_smt k) with
        | some (s, _) => sks.contains s
        | none => false
      -- the counterexamples of quantifiers that the base clauses don't mention, such as the code
      -- of a function value that only the facts apply, are variables of the query, which the
      -- link with the input chooses, as their reflexive equalities
      let baseNames := addClauseNames {} r.base
      let cxEqs := ((r.skolems.map fun (_, k, _, _) => k).eraseDups.filter fun k =>
        match asConst (__eo_to_smt k) with
        | some (s, .Int) => !baseNames.contains s && mentionsNone r.fresh k
        | _ => false).map fun k => Term.Apply (.Apply (.UOp .eq) k) k
      { r with assums, query := query ++ cxEqs, base := r.base ++ conds ++ cxEqs,
               trusted := trusted.map (·.1), fns,
               fresh := r.fresh ++ witnessSteps ks skFacts,
               facts := r.facts ++ opq.map (·.1),
               kinds := r.kinds ++ opq.map fun (_, c) => ("Trusted", c),
               tags := r.tags ++ opq.map fun _ => none,
               starts := p.starts.get, guards := gs }

/-- `termStepsP` with the parses of `checked` is `termSteps`. -/
theorem termSteps_eq_P (checked : Checked) (tups : List SmtEval.native_String) (fns : FnHints)
    (gs : List String) : termStepsP (parsed checked) tups fns gs = termSteps checked tups fns gs :=
  rfl

/-- A hash of a term, for the set of the clauses: equal terms have equal hashes, which is all
`Std.HashSet` needs of it. -/
def termHash : Term → UInt64
  | .UOp op => mixHash 1 (hash op.ctorIdx)
  | .UOp1 op a => mixHash (mixHash 2 (hash op.ctorIdx)) (termHash a)
  | .UOp2 op a b => mixHash (mixHash (mixHash 3 (hash op.ctorIdx)) (termHash a)) (termHash b)
  | .UOp3 op a b c =>
    mixHash (mixHash (mixHash (mixHash 4 (hash op.ctorIdx)) (termHash a)) (termHash b))
      (termHash c)
  | .Boolean b => mixHash 5 (hash b)
  | .Numeral n => mixHash 6 (hash n)
  | .String s => mixHash 7 (hash s)
  | .Apply f a => mixHash (mixHash 8 (termHash f)) (termHash a)
  | .Var a b => mixHash (mixHash 9 (termHash a)) (termHash b)
  | .UConst i T => mixHash (mixHash 10 (hash i)) (termHash T)
  | t => hash t.ctorIdx

instance : Hashable Term := ⟨termHash⟩

/-- Decides that a derived clause follows from a clause of `defs`. -/
def derivedB (defs : Std.HashSet Term) (d : Derived) : Bool :=
  defs.contains (Extend.mkEq d.blocker d.rhs) && inConj d.target d.rhs &&
    decide (__smtx_typeof (__eo_to_smt d.clause) = SmtType.Bool)

/-- All the steps: the fresh-symbol steps, then the facts, then the derived clauses, as facts. -/
def TermSteps.steps (r : TermSteps) : List Step :=
  r.fresh ++ r.facts.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)

/-- Each fresh-symbol step can follow the base clauses and those of the steps before it, each
derived clause follows from a definition among them, and every assumption of the proof is a
clause or what a trusted step concludes. -/
def TermSteps.check (r : TermSteps) : Bool :=
  stepsFreshB (addClauseNames {} r.base) r.fresh &&
    (let defs := Std.HashSet.ofList (extend r.base r.fresh)
     r.derived.all (derivedB defs)) &&
    let all := Std.HashSet.ofList (extend r.base r.steps ++ r.trusted)
    r.assums.all all.contains

/-- Reinterpreting each fresh symbol keeps the defining equations of the functions. -/
def TermSteps.keeps (r : TermSteps) : Bool :=
  r.fresh.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, T) => keepsB r.equations s T
    | none => true

/-- The facts that are not unfoldings of a defining equation. -/
def TermSteps.otherFacts (r : TermSteps) : List Term :=
  r.facts.filter (!unfoldB r.equations ·)

/-- Why `check` fails. -/
def TermSteps.why (r : TermSteps) : String := Id.run do
  let mut names := addClauseNames {} r.base
  let mut n := 0
  for st in r.fresh do
    if !freshB st names then
      let i := (constNumber st.const).getD 0
      let earlier := (r.fresh.take n).zipIdx.find? fun (st', _) =>
        (st'.clauses.foldl uconsts {}).contains i
      let by_ := match earlier with
        | some (st', j) =>
          s!", which step {j}, {repr st'.const} ({st'.isFact}), " ++
            s!"mentions: {st'.clauses.map repr}"
        | none =>
          if (r.base.foldl uconsts {}).contains i then ", which a base clause mentions" else ""
      return s!"fresh-symbol step {n} of {r.fresh.length}, {repr st.const} ({st.isFact}), " ++
        s!"is not fresh{by_}"
    names := addClauseNames names st.clauses
    n := n + 1
  let defs := Std.HashSet.ofList (extend r.base r.fresh)
  if let some d := r.derived.find? (!derivedB defs ·) then
    return s!"the clause {repr d.clause} doesn't follow from the definition of its blocker"
  let all := Std.HashSet.ofList (extend r.base r.steps)
  match r.assums.find? (!all.contains ·) with
  | some a => return s!"the proof assumes {repr a}, which is no clause"
  | none => return "the check holds"

/-! ## The instances of templates

The clauses of an instance of a template hold once its local symbols are interpreted as their
meanings, which the definitions of the instance state (`Inox/Meanings.lean`). `instanceFacts`
substitutes the meanings for the symbols in each clause and decides that the result holds in each
model of the defining equations: by evaluating it under the literals that its guards make known
(`verify`), or as an instance of a defining equation (`eqInst`). `Inox/Instances.lean` proves it.
-/

/-- The value that `K` gives `t`, if it gives one. -/
def known : List (SmtTerm × Bool) → SmtTerm → Option Bool
  | [], _ => none
  | p :: K, t => if p.1 = t then some p.2 else known K t

/-- The literals that `t` having the value `b` makes known: `t` itself, the operands of a true
conjunction or of a false disjunction, the operand of a negation, and the opposite comparison of a
comparison, which Inox states the negated conditions of branches with. -/
def lits (t : SmtTerm) (b : Bool) : List (SmtTerm × Bool) :=
  (t, b) :: match t, b with
    | .and x y, true => lits x true ++ lits y true
    | .or x y, false => lits x false ++ lits y false
    | .not x, b => lits x (!b)
    | .ite c x y, b =>
      if c = .Boolean true then lits x b else if c = .Boolean false then lits y b else []
    | .imp a q, b =>
      if a = .Boolean true then lits q b else if b then [] else lits a true ++ lits q false
    | .lt x y, b => [(.geq x y, !b)]
    | .geq x y, b => [(.lt x y, !b)]
    | .leq x y, b => [(.gt x y, !b)]
    | .gt x y, b => [(.leq x y, !b)]
    | _, _ => []

/-- `(or x y)`, where a Boolean operand that is a literal decides it. -/
def orR (x y : SmtTerm) : SmtTerm :=
  if x = .Boolean true ∧ __smtx_typeof y = .Bool then .Boolean true
  else if y = .Boolean true ∧ __smtx_typeof x = .Bool then .Boolean true
  else if x = .Boolean false ∧ __smtx_typeof y = .Bool then y
  else if y = .Boolean false ∧ __smtx_typeof x = .Bool then x
  else .or x y

/-- `(and x y)`, where a Boolean operand that is a literal decides it. -/
def andR (x y : SmtTerm) : SmtTerm :=
  if x = .Boolean false ∧ __smtx_typeof y = .Bool then .Boolean false
  else if y = .Boolean false ∧ __smtx_typeof x = .Bool then .Boolean false
  else if x = .Boolean true ∧ __smtx_typeof y = .Bool then y
  else if y = .Boolean true ∧ __smtx_typeof x = .Bool then x
  else .and x y

/-- `(=> x y)`, where a Boolean operand that is a literal decides it. -/
def impR (x y : SmtTerm) : SmtTerm :=
  if x = .Boolean false ∧ __smtx_typeof y = .Bool then .Boolean true
  else if y = .Boolean true ∧ __smtx_typeof x = .Bool then .Boolean true
  else if x = .Boolean true ∧ __smtx_typeof y = .Bool then y
  else .imp x y

/-- `r`, unless `K` gives `t` a value. -/
def lookupOr (K : List (SmtTerm × Bool)) (t r : SmtTerm) : SmtTerm :=
  match known K t with
  | some b => .Boolean b
  | none => r

/-- The constructor at the head of the application `t` of a constructor, if it is one. -/
def ctorHead : SmtTerm → Option (SmtEval.native_String × SmtDatatypeDecl × SmtEval.native_Nat)
  | .DtCons s d j => some (s, d, j)
  | .Apply f _ => ctorHead f
  | _ => none

/-- The literals `K` make the tester of another constructor of the sort true of `x`, so that the
tester of the constructor `i` is false of it. -/
def otherTester (K : List (SmtTerm × Bool)) (s : SmtEval.native_String) (d : SmtDatatypeDecl)
    (i : SmtEval.native_Nat) (x : SmtTerm) : Bool :=
  K.any fun p => p.2 && match p.1 with
    | .Apply (.DtTester s' d' j) x' => decide (s' = s ∧ d' = d ∧ j ≠ i ∧ x' = x)
    | _ => false

/-- The constructor that `x` applies and its arguments, if `x` is an application of a
constructor. -/
def ctorSpine : SmtTerm →
    Option ((SmtEval.native_String × SmtDatatypeDecl × SmtEval.native_Nat) × List SmtTerm)
  | .DtCons s d j => some ((s, d, j), [])
  | .Apply f a => match ctorSpine f with
    | some (h, as) => some (h, as ++ [a])
    | none => none
  | _ => none

/-- The field `j` of `x`, an application of the constructor `i` of `s` to all of its fields, each
of a sort. -/
def selArg (s : SmtEval.native_String) (d : SmtDatatypeDecl) (i j : SmtEval.native_Nat)
    (x : SmtTerm) : Option SmtTerm :=
  match ctorSpine x with
  | some ((s', d', i'), args) =>
    if decide (SmtTerm.DtCons s' d' i' = .DtCons s d i) &&
        decide (args.length = __smtx_dt_num_sels (__smtx_dd_lookup s d) i) &&
        args.all (fun a => decide (__smtx_typeof a ≠ .None)) then args[j]?
    else none
  | none => none

/-- `x` with its selectors of fields of applications of constructors (`selArg`) in place as the
fields, from the inside out. -/
def selR : SmtTerm → SmtTerm
  | .Apply (.DtSel s d i j) y => match selArg s d i j (selR y) with
    | some t => t
    | none => .Apply (.DtSel s d i j) y
  | t => t

/-- The tester `(is C x)` of the constructor `i` of `s`, decided when `x` is a term of a sort that
applies a constructor, or a field of one (`selR`). -/
def testerR (s : SmtEval.native_String) (d : SmtDatatypeDecl) (i : SmtEval.native_Nat)
    (x : SmtTerm) : SmtTerm :=
  match ctorHead (selR x) with
  | some (s', d', j) =>
    if __smtx_typeof (selR x) ≠ .None then .Boolean (decide (SmtTerm.DtCons s' d' j = .DtCons s d i))
    else .Apply (.DtTester s d i) x
  | none => .Apply (.DtTester s d i) x

/-- The equality of `x` and `y`, decided where they are the same term or two integers. -/
def eqR (x y : SmtTerm) : SmtTerm :=
  if x = y then .Boolean true
  else match x, y with
    | .Numeral _, .Numeral _ => .Boolean false
    | _, _ => .eq x y

/-- The integer that a term of integers, sums and differences is, or a field of an application of
a constructor that is an integer (`selArg`). -/
def numR : SmtTerm → Option Int
  | .Numeral i => some i
  | .Apply (.DtSel s d i j) x => match selR (.Apply (.DtSel s d i j) x) with
    | .Numeral k => some k
    | _ => none
  | .plus x y => match numR x, numR y with
    | some i, some j => some (i + j)
    | _, _ => none
  | .neg x y => match numR x, numR y with
    | some i, some j => some (i + -j)
    | _, _ => none
  | _ => none

/-- A comparison of two terms that are integers (`numR`), decided; another term is left. -/
def cmpR (t : SmtTerm) : SmtTerm :=
  match t with
  | .lt x y => match numR x, numR y with
    | some i, some j => .Boolean (decide (i < j))
    | _, _ => t
  | .leq x y => match numR x, numR y with
    | some i, some j => .Boolean (decide (i ≤ j))
    | _, _ => t
  | .gt x y => match numR x, numR y with
    | some i, some j => .Boolean (decide (j < i))
    | _, _ => t
  | .geq x y => match numR x, numR y with
    | some i, some j => .Boolean (decide (j ≤ i))
    | _, _ => t
  | _ => t

/-- `t` reduced under the literals `K`: the subterms that `K` gives a value are that value, an
`ite` whose condition reduces to a literal is its branch, Boolean operators of literals are
reduced, an equality of two terms that reduce to the same term is true and one of two
integers is decided, and the tester of a
constructor applied to a constructor is decided, as is one of `x` where that of another
constructor is known true of it, and a comparison of two integers is decided (`cmpR`). The
arguments of an application are reduced. -/
def red (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm
  | .ite c a b => lookupOr K (.ite c a b) (match red K c with
    | .Boolean true => red K a
    | .Boolean false => red K b
    | c' =>
      -- a Boolean condition doesn't matter where both branches are the same
      if red K a = red K b && __smtx_typeof c = .Bool then red K a
      else .ite c' (red K a) (red K b))
  | .not x => lookupOr K (.not x) (match red K x with
    | .Boolean b => .Boolean (SmtEval.native_not b)
    | x' => .not x')
  | .or x y => lookupOr K (.or x y) (orR (red K x) (red K y))
  | .and x y => lookupOr K (.and x y) (andR (red K x) (red K y))
  | .imp x y => lookupOr K (.imp x y) (impR (red K x) (red K y))
  | .eq x y =>
    lookupOr K (.eq x y) (eqR (red K x) (red K y))
  | .Apply (.DtTester s d i) x => lookupOr K (.Apply (.DtTester s d i) x)
    (if otherTester K s d i x then .Boolean false else testerR s d i x)
  | .Apply (.Apply g y) x => lookupOr K (.Apply (.Apply g y) x) (match red K (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (red K x)
    | _ => .Apply (.Apply g y) (red K x))
  | .Apply f x => lookupOr K (.Apply f x) (.Apply f (red K x))
  | t => lookupOr K t (cmpR t)

/-- The literals that the true disjunctions of `K` with an operand that reduces to false under `K`
make known: those of their other operand. -/
def unitLits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K.flatMap fun p => match p with
    | (.or x y, true) =>
      (if red K x = .Boolean false then lits (red K y) true ++ lits y true else []) ++
        (if red K y = .Boolean false then lits (red K x) true ++ lits x true else [])
    | _ => []

/-! ## The reduction, with the literals in a table

`red K` looks each subterm up in the list `K`. `redM` looks it up in a hash table of `K`
instead, and the functions that reduce many terms under the same literals are compiled with it
(`unitLits` here, `verifyD` in `Inox/Entailed.lean`), building the table once
for each set of literals. -/

/-- A hash of the top `n` levels of a term, for the table of the literals: equal terms have equal
hashes, which is all `Std.HashMap` needs of it. Hashing the whole term at each of its subterms, as
the reduction looks each of them up, would cost the square of its size. -/
def smtHashD : Nat → SmtTerm → UInt64
  | 0, t => hash t.ctorIdx
  | _ + 1, .Boolean b => mixHash 1 (hash b)
  | _ + 1, .Numeral n => mixHash 2 (hash n)
  | _ + 1, .String s => mixHash 3 (hash s)
  | n + 1, .Apply f a => mixHash (mixHash 4 (smtHashD n f)) (smtHashD n a)
  | _ + 1, .UConst s _ => mixHash 5 (hash s)
  | _ + 1, .Var s _ => mixHash 6 (hash s)
  | _ + 1, .DtCons s _ i => mixHash (mixHash 7 (hash s)) (hash i)
  | _ + 1, .DtSel s _ i j => mixHash (mixHash (mixHash 8 (hash s)) (hash i)) (hash j)
  | _ + 1, .DtTester s _ i => mixHash (mixHash 9 (hash s)) (hash i)
  | n + 1, .ite c a b => mixHash (mixHash (mixHash 10 (smtHashD n c)) (smtHashD n a)) (smtHashD n b)
  | n + 1, .not x => mixHash 11 (smtHashD n x)
  | n + 1, .or x y => mixHash (mixHash 12 (smtHashD n x)) (smtHashD n y)
  | n + 1, .and x y => mixHash (mixHash 13 (smtHashD n x)) (smtHashD n y)
  | n + 1, .imp x y => mixHash (mixHash 14 (smtHashD n x)) (smtHashD n y)
  | n + 1, .eq x y => mixHash (mixHash 15 (smtHashD n x)) (smtHashD n y)
  | n + 1, .plus x y => mixHash (mixHash 16 (smtHashD n x)) (smtHashD n y)
  | n + 1, .neg x y => mixHash (mixHash 17 (smtHashD n x)) (smtHashD n y)
  | n + 1, .mult x y => mixHash (mixHash 18 (smtHashD n x)) (smtHashD n y)
  | n + 1, .lt x y => mixHash (mixHash 19 (smtHashD n x)) (smtHashD n y)
  | n + 1, .leq x y => mixHash (mixHash 20 (smtHashD n x)) (smtHashD n y)
  | n + 1, .gt x y => mixHash (mixHash 21 (smtHashD n x)) (smtHashD n y)
  | n + 1, .geq x y => mixHash (mixHash 22 (smtHashD n x)) (smtHashD n y)
  | n + 1, .select x y => mixHash (mixHash 23 (smtHashD n x)) (smtHashD n y)
  | _ + 1, t => hash t.ctorIdx

/-- `smtHashD`, of the top 32 levels. -/
def smtHash (t : SmtTerm) : UInt64 := smtHashD 32 t

instance : Hashable SmtTerm := ⟨smtHash⟩

/-- Equality of terms that compares their pointers first: the literals and the subterms that the
reduction looks up are mostly the same objects, which the derived equality would compare node by
node, names and datatype declarations included. -/
@[instance_reducible] def smtBEq : BEq SmtTerm := ⟨fun a b => @decide (a = b) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance)⟩

theorem smtBEq_iff (a b : SmtTerm) : (@BEq.beq _ smtBEq a b) = true ↔ a = b :=
  @decide_eq_true_iff (a = b) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance)

theorem smtBEq_lawful : @LawfulBEq SmtTerm smtBEq := by
  letI := smtBEq
  exact { eq_of_beq := fun h => (smtBEq_iff _ _).mp h, rfl := (smtBEq_iff _ _).mpr rfl }

/-- A table of the values of literals, with `smtBEq`. -/
abbrev LitMap := @Std.HashMap SmtTerm Bool smtBEq _

/-- The table of the values that the literals `K` give. -/
def litMap (K : List (SmtTerm × Bool)) : LitMap :=
  K.foldr (fun p m => m.insert p.1 p.2) ∅

theorem litMap_get (t : SmtTerm) : ∀ K : List (SmtTerm × Bool), (litMap K)[t]? = known K t
  | [] => by simp [litMap, known]
  | p :: K => by
    show ((litMap K).insert p.1 p.2)[t]? = _
    rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful) (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful), litMap_get t K]
    simp only [known, smtBEq_iff]

/-- `lookupOr`, with the literals in a table. -/
def lookupOrM (m : LitMap) (t r : SmtTerm) : SmtTerm :=
  match m[t]? with
  | some b => .Boolean b
  | none => r

theorem lookupOrM_eq (K : List (SmtTerm × Bool)) (t r : SmtTerm) :
    lookupOrM (litMap K) t r = lookupOr K t r := by
  simp only [lookupOrM, lookupOr, litMap_get]

/-- `lookupOrM`, computing `r` only where the table has no value for `t`. -/
@[inline] def lookupOrL (m : LitMap) (t : SmtTerm) (r : Unit → SmtTerm) :
    SmtTerm :=
  match m[t]? with
  | some b => .Boolean b
  | none => r ()

theorem lookupOrL_eq (K : List (SmtTerm × Bool)) (t : SmtTerm) (r : Unit → SmtTerm) :
    lookupOrL (litMap K) t r = lookupOr K t (r ()) := by
  simp only [lookupOrL, lookupOr, litMap_get]

/-- `otherTester`, comparing the cheap parts of a tester first. -/
def otherTesterM (K : List (SmtTerm × Bool)) (s : SmtEval.native_String) (d : SmtDatatypeDecl)
    (i : SmtEval.native_Nat) (x : SmtTerm) : Bool :=
  K.any fun p => p.2 && match p.1 with
    | .Apply (.DtTester s' d' j) x' =>
      decide (j ≠ i) && (@BEq.beq _ smtBEq x' x) && decide (s' = s) &&
        @decide (d' = d) (withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d' d fun _ => inferInstance)
    | _ => false

theorem otherTesterM_eq (K : List (SmtTerm × Bool)) (s : SmtEval.native_String)
    (d : SmtDatatypeDecl) (i : SmtEval.native_Nat) (x : SmtTerm) :
    otherTesterM K s d i x = otherTester K s d i x := by
  unfold otherTesterM otherTester
  congr 1
  funext p
  congr 1
  split
  · next s' d' j x' _ =>
    by_cases h1 : s' = s <;> by_cases h2 : d' = d <;> by_cases h3 : j = i <;>
      by_cases h4 : x' = x <;>
      simp [h1, h2, h3, h4, Bool.eq_false_iff]
  · rfl

/-- `red`, with the literals in a table. -/
def redM (m : LitMap) (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm
  | .ite c a b => lookupOrL m (.ite c a b) fun _ => (match redM m K c with
    | .Boolean true => redM m K a
    | .Boolean false => redM m K b
    | c' =>
      let ra := redM m K a
      let rb := redM m K b
      if ra = rb && __smtx_typeof c = .Bool then ra
      else .ite c' ra rb)
  | .not x => lookupOrL m (.not x) fun _ => (match redM m K x with
    | .Boolean b => .Boolean (SmtEval.native_not b)
    | x' => .not x')
  | .or x y => lookupOrL m (.or x y) fun _ => (orR (redM m K x) (redM m K y))
  | .and x y => lookupOrL m (.and x y) fun _ => (andR (redM m K x) (redM m K y))
  | .imp x y => lookupOrL m (.imp x y) fun _ => (impR (redM m K x) (redM m K y))
  | .eq x y =>
    lookupOrL m (.eq x y) fun _ =>
      (eqR (redM m K x) (redM m K y))
  | .Apply (.DtTester s d i) x => lookupOrL m (.Apply (.DtTester s d i) x) fun _ =>
    (if otherTesterM K s d i x then .Boolean false else testerR s d i x)
  | .Apply (.Apply g y) x => lookupOrL m (.Apply (.Apply g y) x) fun _ =>
    (match redM m K (.Apply g y) with
    | .Apply g' y' => .Apply (.Apply g' y') (redM m K x)
    | _ => .Apply (.Apply g y) (redM m K x))
  | .Apply f x => lookupOrL m (.Apply f x) fun _ => (.Apply f (redM m K x))
  | t => lookupOrL m t fun _ => (cmpR t)

theorem redM_eq (K : List (SmtTerm × Bool)) (t : SmtTerm) : redM (litMap K) K t = red K t := by
  fun_induction red K t <;> simp only [redM, lookupOrL_eq, otherTesterM_eq, *] <;> rfl

theorem redM_fun (K : List (SmtTerm × Bool)) : redM (litMap K) K = red K :=
  funext (redM_eq K)

/-- `unitLits`, with the reduction `r`. -/
def unitLitsW (r : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K.flatMap fun p => match p with
    | (.or x y, true) =>
      (if r x = .Boolean false then lits (r y) true ++ lits y true else []) ++
        (if r y = .Boolean false then lits (r x) true ++ lits x true else [])
    | _ => []

theorem unitLitsW_red (K : List (SmtTerm × Bool)) : unitLitsW (red K) K = unitLits K := rfl

/-- `unitLits`, with the literals in a table. -/
def unitLitsFast (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  unitLitsW (redM (litMap K) K) K

@[csimp] theorem unitLits_eq_fast : @unitLits = @unitLitsFast := by
  funext K
  rw [unitLitsFast, redM_fun, unitLitsW_red]

/-- The literals `K`, with those that their true disjunctions make known. -/
def withUnits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) := unitLits K ++ K

/-- The arguments of an application. -/
def smtArgs : SmtTerm → List SmtTerm
  | .Apply f a => smtArgs f ++ [a]
  | _ => []

/-- `φ` is the defining equation `e` with the terms `us` for its parameters. -/
def eqInstB (e : Equation) (φ : SmtTerm) (us : List SmtTerm) : Bool :=
  paramsB e.params us && noBinder (__eo_to_smt e.term) &&
    decide (substSmt (bindParams e.params us) (__eo_to_smt e.term) = φ)

/-- `φ` is an instance of one of the defining equations `eqs`, with the arguments of its left
side for the parameters. -/
def eqInst (eqs : List Equation) (φ : SmtTerm) : Bool :=
  match φ with
  | .eq lhs _ => eqs.any fun e => eqInstB e φ (smtArgs lhs)
  | _ => false

/-- `φ` is the conclusion `q` of a defining equation `(=> A q)` with the terms `us` for its
parameters, whose premise `A` reduces to true under the literals `K`. -/
def mpInstB (e : Equation) (K : List (SmtTerm × Bool)) (φ : SmtTerm) (us : List SmtTerm) : Bool :=
  paramsB e.params us && noBinder (__eo_to_smt e.term) &&
    match substSmt (bindParams e.params us) (__eo_to_smt e.term) with
    | .imp a q => decide (q = φ) && decide (red K a = .Boolean true)
    | _ => false

/-- `φ` follows by modus ponens from an instance of one of the defining equations `eqs`, with the
last arguments of `φ` for the parameters, under the literals `K`. -/
def mpInst (eqs : List Equation) (K : List (SmtTerm × Bool)) (φ : SmtTerm) : Bool :=
  eqs.any fun e => mpInstB e K φ ((smtArgs φ).drop ((smtArgs φ).length - e.params.length))

/-- `K` makes the equality of `x` and `y` known, and `x` is of a sort that has values and is not
that of regular languages, whose equality is not that of their values. -/
def eqKnown (K : List (SmtTerm × Bool)) (x y : SmtTerm) : Bool :=
  (known K (.eq x y) == some true || known K (.eq y x) == some true) &&
    decide (__smtx_typeof x ≠ .None) && decide (__smtx_typeof x ≠ .RegLan)

/-- `x` and `y` have the same value in each model where the literals `K` have their values: they
are the same term, or `K` makes their equality known, or they are applications of the same
function, or of functions that have the same value and are not selectors or testers, to arguments
that have the same value. -/
def congB (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Bool
  | .Apply f a, y =>
    decide (SmtTerm.Apply f a = y) || eqKnown K (.Apply f a) y ||
      match y with
      | .Apply g b => (decide (f = g) || (plainHead f && plainHead g && congB K f g)) && congB K a b
      | _ => false
  | x, y => decide (x = y) || eqKnown K x y

/-- `φ` is an equality of terms that have the same value under the literals `K`, by congruence. -/
def congEq (K : List (SmtTerm × Bool)) : SmtTerm → Bool
  | .eq x y => congB K x y
  | _ => false

/-- `k` holds of the literals that `p` being true makes known, as it is and reduced under `K`, with
`K`, or `p` is false under `K`: for each operand of `p` if it is a disjunction. -/
def verifyUnder (k : List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) :
    SmtTerm → Bool
  | .or p1 p2 => verifyUnder k K p1 && verifyUnder k K p2
  | p => red K p = .Boolean false || k (withUnits (lits (red K p) true ++ lits p true ++ K))

/-- `φ` states that the set `s`, which `K` makes known not to be empty, is the element that Logos
chooses of it (`set.choose`) with the others: what the typing of a set states of it, with that
element and those others for the element and the rest that it names, or with terms that have
their values (`congB`), as the constants that name them. -/
def setSplit (K : List (SmtTerm × Bool)) : SmtTerm → Bool
  | .eq s (.set_union (.set_union (.set_singleton c) (.set_empty T)) r) =>
    congB K c (.map_diff s (.set_empty T)) &&
      congB K r (.set_minus s (.set_singleton (.map_diff s (.set_empty T)))) &&
      decide (__smtx_typeof s = .Set T) && known K (.eq s (.set_empty T)) == some false
  | _ => false

/-- The literals `K` can't all have their values: one of them reduces to the other value. -/
def clash (K : List (SmtTerm × Bool)) : Bool :=
  K.any fun (t, b) => decide (red [] t = .Boolean !b)

/-- `φ` holds in the models of the defining equations `eqs` where the literals `K` have their
values: an implication whose premise makes its conclusion hold, or a term that reduces to true, or
an instance of a defining equation, or the conclusion of one whose premise holds, or an equality
by congruence, or the split of a set that is not empty, or any term if the literals clash. -/
def verify (eqs : List Equation) (K : List (SmtTerm × Bool)) : SmtTerm → Bool
  | .imp p q => decide (__smtx_typeof p = .Bool) && decide (__smtx_typeof q = .Bool) &&
      verifyUnder (fun K' => verify eqs K' q) K p
  | φ => red K φ = .Boolean true || eqInst eqs φ || mpInst eqs K φ || congEq K φ ||
      setSplit K φ || clash K

/-- The binding of the constant that a definition `(= v D)` defines to `D`, if `v` is a constant
whose name Logos doesn't reserve, of a sort that has values and is not that of regular languages,
and `D` is not a selector or a tester. -/
def defBinding : Term → Option (SmtEval.native_String × SmtType × SmtTerm)
  | .Apply (.Apply (.UOp .eq) v) d =>
    match __eo_to_smt v with
    | .UConst s T =>
      if decide (Unreserved s) && decide (__smtx_typeof (.UConst s T) ≠ .None) &&
          decide (__smtx_typeof (.UConst s T) ≠ .RegLan) && plainHead (__eo_to_smt d) then
        some (s, T, __eo_to_smt d)
      else none
    | _ => none
  | _ => none

/-- `t` with the definitions `σ` in place, and then in place in what they put: a definition of
an instance may mention a symbol that another instance defines. -/
def subst2 (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (t : SmtTerm) : SmtTerm :=
  substSmt σ (substSmt σ t)

/-- `t` has no binder, before and after the definitions `σ` are put in place. -/
def substB (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (t : SmtTerm) : Bool :=
  noBinder t && noBinder (substSmt σ t)

/-- The clause `c` holds, under the literals `K`, once the definitions `σ` are substituted in
it. -/
def instClauseB (eqs : List Equation) (K : List (SmtTerm × Bool))
    (σ : List (SmtEval.native_String × SmtType × SmtTerm)) (c : Term) : Bool :=
  substB σ (__eo_to_smt c) && verify eqs K (subst2 σ (__eo_to_smt c))

/-- The constants of the root steps: the clauses that state them are among those of the
fresh-symbol steps. -/
def TermSteps.roots (r : TermSteps) : List Term :=
  r.fresh.filterMap fun st => match st with
    | .root c => some c
    | _ => none

/-- The literals that the base clauses and the root steps make known. -/
def TermSteps.baseLits (r : TermSteps) : List (SmtTerm × Bool) :=
  withUnits ((r.base ++ r.roots).flatMap fun t => lits (__eo_to_smt t) true)

/-- The clauses of the instances that hold, given the base clauses and the definitions of their
local symbols that are clauses of the fresh-symbol steps. -/
def TermSteps.instanceFacts (r : TermSteps) : List Term :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  let K := r.baseLits
  -- the definitions of the typings as calls of typing functions, which the unfoldings of these
  -- calls in other instances mention
  r.instances.flatMap fun (defs, cs) =>
    let σ := ((defs ++ r.typingCalls).filter ctx.contains).filterMap defBinding
    cs.filter (instClauseB r.equations K σ)

/-- The fact `t` holds given the base clauses, as it is. -/
def TermSteps.verified (r : TermSteps) (t : Term) : Bool :=
  noBinder (__eo_to_smt t) && verify r.equations r.baseLits (__eo_to_smt t)

/-- The facts that the unfoldings of the equations, the instances of templates, or the base
clauses account for. -/
def TermSteps.covered (r : TermSteps) : Term → Bool :=
  let inst := Std.HashSet.ofList r.instanceFacts
  fun t => unfoldB r.equations t || inst.contains t || r.verified t

/-- The atom `a` is a symbol that `unrolling` names `pre!…`. -/
def namedAs (pre : String) : Sexp → Bool
  | .atom a => a.startsWith (pre ++ "!")
  | _ => false

/-- What a fact that remains states, by the kind of its rule and the shape of its clause: the
completeness of an open conjunction or disjunction, a clause with a binder, a decreases clause, the
typing of a value (`tp`), the definition of a call whose function has no source (`(= (f …) e)`),
a clause of an assertion's template (`Instance`), another clause of a function's template (the
contracts: postconditions of calls, refinements of results, `assume`s, preconditions), or the kind
of another rule. -/
def factCategory (kind : String) (c : Sexp) (t : Term) : String :=
  let concl := match c with
    | .expr [.atom "=>", _, q] => q
    | q => q
  if kind == "complete" then "completeness"
  else if !noBinder (__eo_to_smt t) then "binder"
  else if (Meanings.atoms c).any (·.startsWith "diverges!") then "decreases"
  else if namedAs "tp" concl then "typing"
  else if kind == "Unfold" && (match concl with
      | .expr [.atom "=", .expr _, v] => namedAs "e" v
      | _ => false) then "definition without source"
  else if kind == "Instance" then "assertion"
  else if kind == "Unfold" then "contract"
  else kind

/-- How many facts of `r` each argument discharges and how many remain, by kind. -/
def TermSteps.coverage (r : TermSteps) (checked : Checked) : String := Id.run do
  let inst := Std.HashSet.ofList r.instanceFacts
  let mut unf := 0
  let mut byInst := 0
  let mut direct := 0
  let mut done : Std.HashMap String Nat := {}
  let mut remain : Std.HashMap String Nat := {}
  for (t, (k, c)) in r.facts.zip r.kinds do
    let cat := factCategory k c t
    if unfoldB r.equations t then unf := unf + 1
    else if inst.contains t then byInst := byInst + 1
    else if r.verified t then
      direct := direct + 1
      done := done.insert cat (done.getD cat 0 + 1)
    else remain := remain.insert cat (remain.getD cat 0 + 1)
  let fmt (m : Std.HashMap String Nat) :=
    ", ".intercalate ((m.toList.mergeSort (fun a b => a.1 ≤ b.1)).map fun (k, n) => s!"{k} {n}")
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  let ndefs := ((r.instances.flatMap (·.1)).eraseDups.filter ctx.contains).length
  let nprop := (checked.defined.map List.length).sum
  let left := r.facts.length - unf - byInst - direct
  let query := r.base.length - r.expressions - r.completeBase
  return s!"{r.facts.length} facts: {unf} by unfolding, {byInst} by instances, " ++
    s!"{direct} directly [{fmt done}], {left} remain [{fmt remain}]; " ++
    s!"{ndefs} of {nprop} definitions of local symbols kept; " ++
    s!"base: {query} of the query, {r.expressions} of {checked.expressions.length} " ++
    s!"source expressions, {r.completeBase} of {checked.complete.length} completeness " ++
    s!"assumptions; {r.axioms} reflexivity axioms"

/-- The facts of `r` that remain, with their kinds and clauses. -/
def TermSteps.remaining (r : TermSteps) : List (String × Sexp) :=
  let inst := Std.HashSet.ofList r.instanceFacts
  ((r.facts.zip r.kinds).filter fun (t, _) =>
    !unfoldB r.equations t && !inst.contains t && !r.verified t).map (·.2)

/-- The steps are read with the hints that they are asked with. -/
theorem termSteps_fns {checked : Checked} {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} {r : TermSteps} (h : termSteps checked tups fns gs = .ok r) : r.fns = fns := by
  unfold termSteps at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases hq : termStepsOf (usableDefinitions checked) ‹_› tups fns with
      | error e => rw [hq] at h; cases h
      | ok r0 =>
        rw [hq] at h
        simp only [Except.map, Except.ok.injEq] at h
        rw [← h]

/-- The steps keep the guard symbols that they are asked with. -/
theorem termSteps_guards {checked : Checked} {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} {r : TermSteps} (h : termSteps checked tups fns gs = .ok r) :
    r.guards = gs := by
  unfold termSteps at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases hq : termStepsOf (usableDefinitions checked) ‹_› tups fns with
      | error e => rw [hq] at h; cases h
      | ok r0 =>
        rw [hq] at h
        simp only [Except.map, Except.ok.injEq] at h
        rw [← h]

/-- The steps asked with the guard symbols `gs` are those asked without, with `gs`. -/
theorem termSteps_withGuards {checked : Checked} {tups : List SmtEval.native_String}
    {fns : FnHints} {r : TermSteps} (h : termSteps checked tups fns = .ok r) (gs : List String) :
    termSteps checked tups fns gs = .ok { r with guards := gs } := by
  unfold termSteps at h ⊢
  split at h
  · cases h
  · dsimp only at h ⊢
    split at h
    · cases h
    · cases hs : termStepsOf (usableDefinitions checked) ‹_› tups fns with
      | error e => rw [hs] at h; cases h
      | ok r0 =>
        rw [hs] at h
        simp only [Except.map, Except.ok.injEq] at h ⊢
        rw [← h]

end Inox
