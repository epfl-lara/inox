/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Accept
public import Inox.NoReal
public import Inox.InstArgs
public import Inox.TypeOf
public import Inox.TypingFold
public import Cpc.SmtTranslate
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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

/-- The arguments of an operator, other than those of a binder. -/
def argsOf : SmtTerm → List SmtTerm
  | .Apply a b | .or a b | .and a b | .imp a b | .xor a b | .eq a b | .plus a b | .neg a b
  | .mult a b | .lt a b | .leq a b | .gt a b | .geq a b | .div a b | .mod a b | .divisible a b
  | .div_total a b | .mod_total a b | .select a b | .map_diff a b | .concat a b | .repeat a b
  | .bvand a b | .bvor a b | .bvnand a b | .bvnor a b | .bvxor a b | .bvxnor a b | .bvcomp a b
  | .bvadd a b | .bvmul a b | .bvudiv a b | .bvurem a b | .bvsub a b | .bvsdiv a b | .bvsrem a b
  | .bvsmod a b | .bvult a b | .bvule a b | .bvugt a b | .bvuge a b | .bvslt a b | .bvsle a b
  | .bvsgt a b | .bvsge a b | .bvshl a b | .bvlshr a b | .bvashr a b | .zero_extend a b
  | .sign_extend a b | .str_concat a b | .str_contains a b | .str_at a b | .str_prefixof a b
  | .str_suffixof a b | .str_lt a b | .str_leq a b | .seq_nth a b | .set_union a b
  | .set_inter a b | .set_minus a b | .set_member a b | .set_subset a b | .qdiv a b
  | .qdiv_total a b | .int_to_bv a b => [a, b]
  | .not a | ._at_purify a | .to_real a | .to_int a | .is_int a | .abs a | .uneg a | .int_pow2 a
  | .int_log2 a | .bvnot a | .bvneg a | .str_len a | .str_rev a | .set_singleton a
  | .ubv_to_int a | .sbv_to_int a => [a]
  | .ite a b c | .store a b c | .extract a b c | .str_substr a b c | .str_replace a b c
  | .str_indexof a b c | .str_update a b c => [a, b, c]
  | _ => []

theorem argsOf_lt {t a : SmtTerm} (h : a ∈ argsOf t) : sizeOf a < sizeOf t := by
  unfold argsOf at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl <;> simp <;> omega

/-- The subterms of `t` that are not under a binder. -/
def subterms (t : SmtTerm) : List SmtTerm :=
  t :: (argsOf t).attach.flatMap fun ⟨a, _⟩ => subterms a
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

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

def declarationHeads : List String :=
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

/-- The string literal of the name `x`, with its quotes doubled as SMT-LIB has them. -/
def nameLit (x : String) : Sexp := .atom ("\"" ++ x.replace "\"" "\"\"" ++ "\"")

/-- The value `v` of the variable `x` of a `let`, marked with its name: `(ite (xor (= "x" "x")
true) v v)`, which has the value of `v`. Logos replaces the variable by its value, and the mark
says where it was. -/
def markVar (x : String) (v : Sexp) : Sexp :=
  .expr [.atom "ite", .expr [.atom "xor", .expr [.atom "=", nameLit x, nameLit x], .atom "true"],
    v, v]

/-- The body `b` of a `let` of the variables `xs`, marked with them: `(ite (xor (= x x) true) b
b)`, or a conjunction of the equalities for several variables. With the variables replaced by
their marked values, it says which variables are bound there, and to which values. -/
def markBody (xs : List String) (b : Sexp) : Sexp :=
  let eqs := xs.map fun x => Sexp.expr [.atom "=", .atom x, .atom x]
  match eqs with
  | [] => b
  | [eq] => .expr [.atom "ite", .expr [.atom "xor", eq, .atom "true"], b, b]
  | eqs => .expr [.atom "ite", .expr [.atom "xor", .expr (.atom "and" :: eqs), .atom "true"], b, b]

/-- Whether the lets of the source expression `e` name the values that an assumption is about, as
the arguments of an uninterpreted function and its refined result, or those of a constructor with
an invariant: `e` is an assumption under lets. -/
def letsAssumption : Sexp → Bool
  | .expr [.atom "let", _, b] => letsAssumption b
  | .expr [.atom "assume", _, _] => true
  | _ => false

/-- `e` with its assumptions marked in a form that Logos reads: each `(assume c b)` is
`(ite (xor c false) b b)`, which has the value of `b`, and which no other expression is read
as. The variables of some lets are marked too (`markVar`, `markBody`), since Logos replaces them
by their values: where `all`, every let whose bindings are named, and otherwise those that a source
expression introduces for an assumption. -/
def markAssumesWith (all : Bool) : Sexp → Sexp
  | .expr [.atom "assume", c, b] =>
    .expr [.atom "ite", .expr [.atom "xor", markAssumesWith all c, .atom "false"],
      markAssumesWith all b, markAssumesWith all b]
  | .expr [.atom "let", .expr bs, body] =>
    let xs := bs.filterMap fun
      | .expr [.atom x, _] => some x
      | _ => none
    -- the lets of the source expressions (`src.let`) around an assumption are kept, which Logos
    -- reads by substitution: the others, of the input, are inlined by the lowering, and those of the
    -- elements of sets and the entries of maps name what the input has in their place; where `all`,
    -- every let is kept, for the template rules, whose marks say where the generator's template has
    -- a symbol of its own for the value (`lt`, see `Let` in `rec`)
    let keep := !xs.isEmpty && xs.length == bs.length &&
      (all || xs.all (·.startsWith "src.let") && letsAssumption body)
    .expr [.atom "let", .expr (bs.attach.map fun ⟨bnd, _hb⟩ =>
        match _hm : bnd with
        | .expr [.atom x, v] =>
          .expr [.atom x, if keep then markVar x (markAssumesWith all v) else markAssumesWith all v]
        | other => markAssumesWith all other),
      if keep then markBody xs (markAssumesWith all body) else markAssumesWith all body]
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => markAssumesWith all e)
  | a => a
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem _hb; subst _hm; simp_all; omega)
    | (rename_i h; have := List.sizeOf_lt_of_mem h; omega)

/-- `e` with its assumptions marked (`markAssumesWith`), and the lets that a source expression
introduces for an assumption: the reading of the sources that the link reads. -/
def markAssumes : Sexp → Sexp := markAssumesWith false

/-- `e` with its assumptions and every let whose bindings are named marked (`markAssumesWith`): the
reading of the sources that only the template rules read, where the generator names a let's value. -/
def markLets : Sexp → Sexp := markAssumesWith true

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

/-- The names that the quantifiers, lambdas and lets of `e` bind. -/
def boundAtoms : Sexp → List String
  | .expr (.atom h :: .expr bs :: rest) =>
    (if h == "forall" || h == "exists" || h == "lambda" || h == "let" then
      bs.filterMap fun | .expr (.atom x :: _) => some x | _ => none
    else []) ++ (Sexp.expr bs :: rest).attach.flatMap fun ⟨e, _⟩ => boundAtoms e
  | .expr es => es.attach.flatMap fun ⟨e, _⟩ => boundAtoms e
  | _ => []

/-- `e` without its assumptions of the typing of a variable that `known` doesn't have, each of which
is what it assumes the typing for: a variable of the input that only a lambda captures is a symbol
of the source expressions that no command declares. -/
def dropUndeclared (known : String → Bool) : Sexp → Sexp
  | .expr [.atom "assume", .expr [.atom t, .atom x], b] =>
    if known x then .expr [.atom "assume", .expr [.atom t, .atom x], dropUndeclared known b]
    else dropUndeclared known b
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => dropUndeclared known e)
  | a => a

/-- The clause `e` with its assumptions marked (`markAssumes`), but for those of the typings of the
variables that no command declares (`dropUndeclared`), which Logos can't read. -/
def markClause (checked : Checked) : Sexp → Sexp :=
  let names : Std.HashSet String := Std.HashSet.ofList
    ((declarations checked ++ checked.lambdaDecls).flatMap fun c => (declaredNames c).getD [])
  fun e =>
    let bound := boundAtoms e
    markAssumes (dropUndeclared (fun x => !x.contains '!' || names.contains x || bound.contains x)
      (typingsTrue e))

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
  "\n".intercalate ((declarations checked ++ checked.lambdaDecls ++ assumes).map text) ++ "\n"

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

/-- The datatypes without parameters that the certificate declares, as Logos reads them: the sort of
a constant of each. -/
def sortTerms (checked : Checked) : List SmtType :=
  let decls := declarations checked
  let names := (decls.flatMap fun
    | .expr [.atom "declare-datatypes", .expr ss, _] => ss.filterMap fun
      | .expr [.atom n, .atom "0"] => some n
      | _ => none
    | _ => []).eraseDups
  if names.isEmpty then [] else
  let cmds := names.zipIdx.flatMap fun (s, i) =>
    let c := Sexp.atom s!"inox.sort.{i}"
    [Sexp.expr [.atom "declare-const", c, .atom s],
      .expr [.atom "assume", .atom s!"inox.sorts.{i}", app "=" [c, c]]]
  match parseProof ("\n".intercalate ((decls ++ cmds).map text) ++ "\n") with
  | .ok (terms, _) => terms.filterMap fun t => match __eo_to_smt t with
    | .eq (.UConst _ T) _ => some T
    | _ => none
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

/-- The places of the steps in an order where each step whose constant another step's clauses mention
comes before it, where there is one, and how many of them follow their dependencies; the others keep
their order. `orderStepsPlaced` checks the order. An `Enables` step is placed only when
no other step can be: so the definitions that don't depend on the target of any `Enables` step,
such as those of the values that the instances name, come before every target, whose meaning is
about these values (`Inox/Rules/Means.lean`). -/
def orderTried (sts : List Step) : List Nat × Nat := Id.run do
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
  let mut order : Array Nat := #[]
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
      order := order.push j
      for k in (dependents[j]!).reverse do
        indeg := indeg.set! k (indeg[k]! - 1)
        if indeg[k]! == 0 then
          if isEnablesStep arr[k]! then readyE := readyE.push k else ready := ready.push k
  -- the steps of a cycle, as they are: the check refuses them
  let n := order.size
  for j in [0:arr.size] do
    if !placed[j]! then order := order.push j
  return (order.toList, n)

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
function values: a sort of the script, the functions from types to a type, the sets of a type, the
tuples of types, or the maps from a type to a type. -/
inductive FnTy where
  | base (T : SmtType)
  | fn (as : List FnTy) (b : FnTy)
  | set (a : FnTy)
  | tup (as : List FnTy)
  | map (a b : FnTy)

mutual
/-- Whether two types of the hints are the same. -/
def beqFnTy : FnTy → FnTy → Bool
  | .base t1, .base t2 => decide (t1 = t2)
  | .fn a1 b1, .fn a2 b2 => beqFnTyList a1 a2 && beqFnTy b1 b2
  | .set a1, .set a2 => beqFnTy a1 a2
  | .tup a1, .tup a2 => beqFnTyList a1 a2
  | .map a1 b1, .map a2 b2 => beqFnTy a1 a2 && beqFnTy b1 b2
  | _, _ => false

/-- Whether two lists of types of the hints are the same. -/
def beqFnTyList : List FnTy → List FnTy → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqFnTy x y && beqFnTyList xs ys
  | _, _ => false
end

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
  /-- the symbols of the script that stand for the variables of the input, which are variables of
  the query even where its clauses don't mention them (`namedVars`) -/
  named : List String := []
  /-- the constants of the script that give the codes of the interpretations of the uninterpreted
  functions of the input: functions of no parameters where the query mentions them, as they are
  where the bodies do -/
  codes : List String := []
  /-- the functions of the script that say where the applications of codes of function values fail,
  each with the function that applies these codes -/
  codeFails : List (SmtEval.native_String × SmtEval.native_String) := []
  /-- functions of the input that the certificate doesn't have, but the bodies of its functions
  call, with names that the script has no function of and their sorts (`Link.withCalls`) -/
  calls : List (SmtEval.native_String × SmtType) := []
  /-- the symbols of the script that stand for the lambdas in the bodies of lambdas of the input that
  the certificate doesn't have the bodies of, as nothing applies them: variables of the query too
  (`madeClauses`) -/
  inner : List String := []
  /-- the functions of the script that give the constant maps, as Logos reads them (`constFunNames`):
  functions of the query also where only the steps have such maps -/
  consts : List String := []
  /-- functions of their own names that say where the calls of functions that the equations define have
  no value, each with the one of these: where the bodies of lambdas call them, whether an application has
  a value depends on it (`noValSigs`) -/
  noVals : List (String × String) := []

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
  /-- the checks of the refinements of the result of the function, innermost first: the variable
  of the result and the predicate, a term of the parameters and of that variable. A call of the
  function checks that its result satisfies them (`Inox.Bridge.wrapRefs`). -/
  refs : List (SmtEval.native_String × Term) := []
  /-- whether the calls of the function never get stuck (`Inox.Bridge.safeB` of its body, which
  the checker checks) -/
  safe : Bool := false
  /-- whether the function of the program of the query has the body without the checks of its
  result (`Inox.Bridge.refsOf`), where functions are total: its contract then gives what the checks
  would, at the calls of the query that are lowered from calls of the input -/
  bare : Bool := false
  /-- whether the calls of the function may be answered with the results of the input rather than
  unfolded, where they have a value: then the rules use its equation only from a call that has a
  value to its body, never from a body that has a value to its call. The certificates of inputs
  without quotients have none (`Inox.Bridge.BodyOk`). -/
  answered : Bool := false
  /-- the functions of the equations that are predicates, whose calls the body reads as propositions:
  a hint that nothing relies on -/
  props : List String := []

/-- The equation checks no result of its function, whose calls are unfolded (`Equation.answered`):
the rules that go from a body that has a value to its call ask this. -/
def Equation.unfolds (e : Equation) : Bool := e.refs.isEmpty && !e.answered

/-- The arguments of a call, if it is one. -/
def callArgs : Term → Option (List Term)
  | .Apply f a => (callArgs f).map (· ++ [a])
  | .UConst _ _ => some []
  | _ => none

/-- The function of a call, if it is one. -/
def headOf : SmtTerm → Option SmtEval.native_String
  | .Apply f _ => headOf f
  | .UConst f _ => some f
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
def equationDecls (checked : Checked) (extra : List Sexp := []) : List Sexp :=
  -- the functions that lift the lambdas of bodies, which those of the bodies of lambdas mention
  -- (where `extra` are the first of those of all lambdas, the names of the symbols after them are those of the other
  -- texts, in which these declarations are all there)
  let extra := if checked.lambdaDecls.take extra.length == extra then checked.lambdaDecls else extra
  let decls := declarations checked ++ extra
  let names : Std.HashSet String :=
    Std.HashSet.ofList (decls.flatMap fun c => (declaredNames c).getD [])
  let ofTemplates := checked.templateScript.filter fun c => match declaredNames c with
    | some ns => !ns.isEmpty && ns.all (!names.contains ·)
    | none => false
  decls ++ ofTemplates

def equationText (checked : Checked) (extra : List Sexp := []) : String :=
  let assumes := checked.sources.zipIdx.map fun (c, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.source.{i}", c]
  "\n".intercalate ((equationDecls checked extra ++ assumes).map text) ++ "\n"

/-- The name that Logos reads the symbol `f` declared by `decls` with: `@u.i` for the `i`-th
declared one. -/
def logosName (decls : List Sexp) (f : String) : String := Id.run do
  let mut i := 0
  let mut out := f
  for c in decls do
    match c with
    | .expr (.atom "declare-const" :: .atom n :: _)
    | .expr (.atom "declare-fun" :: .atom n :: _) =>
      i := i + 1
      if n == f then out := s!"@u.{i}"
    | _ => pure ()
  return out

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

/-- The names that the binders `bs` of a `let`, a `lambda` or a quantifier bind. -/
def binderNames (bs : List Sexp) : List String :=
  bs.filterMap fun | .expr (.atom x :: _) => some x | _ => none

/-- The lambdas `l` and `m` are the same up to the names of their parameters: one function lifts both
(`liftLambdas`), as a body may have a lambda at several places, each with its own names. -/
def sameLambda (l m : Sexp) : Bool :=
  l == m || match l, m with
    | .expr [.atom "lambda", .expr bs, b], .expr [.atom "lambda", .expr cs, c] =>
      let sorts := List.map fun d : Sexp => match d with
        | .expr (.atom _ :: ss) => ss
        | d => [d]
      let xs := binderNames bs
      let ys := binderNames cs
      sorts bs == sorts cs && xs.length == bs.length && ys.length == cs.length &&
        ys.all (fun y => xs.contains y || !mentionsAtomS y b) &&
        substitute (Std.HashMap.ofList (xs.zip (ys.map .atom))) [] b == c
    | _, _ => false

/-- `e` with each of its lambdas in place of the call `(inox.lam.i x…)` of a function of its
captures `x…`, which a defining equation declares (`liftSources`): the parameters `ps` of the
equation, with their sorts, that it mentions. The variables of `scope` are those that the enclosing
binders bind, the innermost first: a lambda that mentions one that a `let` defines has this `let`
around its body, as the lowering of the input has it. The state is the lambdas lifted so far, with
the sorts of their captures: the same lambda of the same captures is the same function, whatever the
names of its parameters (`sameLambda`). There is no
result where a lambda mentions another variable of `scope`, or the value of a `let` around its body
one of its parameters, or where it is under a `match`. -/
def liftLambdas (ps : List (String × Sexp)) (scope : List (String × Option Sexp)) :
    Sexp → StateT (List (Sexp × List (String × Sexp))) Option Sexp
  | .expr (.atom "lambda" :: .expr bs :: body) => do
    let own := binderNames bs
    let mentions (body : List Sexp) (v : String) : Bool :=
      !own.contains v && mentionsAtomS v (.expr (.expr bs :: body))
    let body ← scope.foldlM (init := body) fun body (v, d) =>
      if !mentions body v then pure body else match d, body with
        | some d, [b] =>
          if own.any (mentionsAtomS · d) then failure
          else pure [.expr [.atom "let", .expr [.expr [.atom v, d]], b]]
        | _, _ => failure
    let e := Sexp.expr (.atom "lambda" :: .expr bs :: body)
    let bound := scope.map Prod.fst
    let caps := ps.filter fun (p, _) => !own.contains p && !bound.contains p && mentionsAtomS p e
    let lams ← get
    let i ← match lams.findIdx? (fun l => l.2 == caps && sameLambda l.1 e) with
      | some i => pure i
      | none => do set (lams ++ [(e, caps)]); pure lams.length
    let c := Sexp.atom s!"inox.lam.{i}"
    pure (if caps.isEmpty then c else .expr (c :: caps.map (.atom ·.1)))
  | .expr es => do
    let bound : List (String × Option Sexp) := match es with
      | [.atom "let", .expr [.expr [.atom x, d]], _] => [(x, some d)]
      | .atom "let" :: .expr bs :: _ => (binderNames bs).map (·, none)
      | _ => []
    -- the variables of a quantifier are captured as the parameters are
    let own : List (String × Sexp) := match es with
      | .atom h :: .expr bs :: _ => if h == "forall" || h == "exists" then bs.filterMap fun
          | .expr [.atom x, s] => some (x, s)
          | _ => none
        else []
      | _ => []
    let (ps, scope) := if own.isEmpty then (ps, scope) else
      (ps.filter (fun p => !own.any (·.1 == p.1)) ++ own, scope.filter fun d => !own.any (·.1 == d.1))
    if (match es with | .atom "match" :: _ => true | _ => false) && hasLambda (.expr es) then
      failure
    let es' ← es.attach.mapM fun ⟨e, _⟩ => liftLambdas ps (bound ++ scope) e
    pure (.expr es')
  | a => pure a

/-- Whether `e` is the lambda `l`, with lets around its body or not (`liftLambdas`). -/
def isLambdaUnder (l : Sexp) : Nat → Sexp → Bool
  | 0, _ => false
  | n + 1, e => e == l || match e with
    | .expr [.atom "lambda", bs, .expr [.atom "let", _, b]] =>
      isLambdaUnder l n (.expr [.atom "lambda", bs, b])
    | _ => false

/-- The sorts of the parameters of the function `f` that `decls` declare, as a function or as a
constant of a sort of functions. -/
def paramSorts (decls : List Sexp) (f : String) : Option (List Sexp) :=
  decls.findSome? fun
    | .expr [.atom "declare-fun", .atom g, .expr ss, _] => if g == f then some ss else none
    | .expr [.atom "declare-const", .atom g, .expr (.atom "->" :: ss)] =>
      if g == f then some ss.dropLast else none
    | _ => none

/-- The lambdas `lams` from the `i`-th on, `n` of them, followed by those of their bodies, whose
captures are among those of the lambda and its parameters (`liftLambdas`). The bodies whose lambdas
don't lift stay as they are. -/
def liftNested : Nat → Nat → List (Sexp × List (String × Sexp)) → List (Sexp × List (String × Sexp))
  | 0, _, lams => lams
  | n + 1, i, lams => match lams[i]? with
    | some (.expr [.atom "lambda", .expr bs, b], caps) =>
      let own := bs.filterMap fun | .expr [.atom x, s] => some (x, s) | _ => none
      if !hasLambda b || own.length != bs.length then liftNested n (i + 1) lams
      else match (liftLambdas (caps.filter (fun p => !own.any (·.1 == p.1)) ++ own) [] b).run lams with
        | some (_, lams') => liftNested n (i + 1) lams'
        | none => liftNested n (i + 1) lams
    | some _ => liftNested n (i + 1) lams
    | none => lams

/-- The defining equations `srcs` with their lambdas lifted (`liftLambdas`), and the declarations
of the functions that they are calls of, each of the sorts of its captures to `Int`, the sort of
the function values, with the lambdas and their captures, those of the bodies of lambdas too
(`liftNested`): the equations whose lambdas don't lift stay as they are. The lambdas of `qls`, those
of the constraints, are lifted too, with the captures that they are given with, and so are those of
the quantifiers of the expressions `exprs`, with the captures that these are given with. -/
def liftSourcesL (decls srcs : List Sexp) (qls : List (Sexp × List (String × Sexp)) := [])
    (exprs : List (Sexp × List (String × Sexp)) := []) :
    List Sexp × List Sexp × List (Sexp × List (String × Sexp)) × List Sexp :=
  let (out, lams) := srcs.foldl (init := ([], [])) fun (out, lams) c =>
    match c with
    | .expr [.atom "=", .expr (.atom f :: xs), b] =>
      let ps := xs.filterMap fun | .atom x => some x | _ => none
      match paramSorts decls f with
      | some ss =>
        if !hasLambda b || ps.length != xs.length || ss.length != ps.length then (out ++ [c], lams)
        else match (liftLambdas (ps.zip ss) [] b).run lams with
          | some (b', lams') => (out ++ [.expr [.atom "=", .expr (.atom f :: xs), b']], lams')
          | none => (out ++ [c], lams)
      | none => (out ++ [c], lams)
    | _ => (out ++ [c], lams)
  let lams := qls.foldl (init := lams) fun lams (l, ps) => match (liftLambdas ps [] l).run lams with
    | some (_, lams') => lams'
    | none => lams
  let (es, lams) := exprs.foldl (init := ([], lams)) fun (es, lams) (e, ps) =>
    if !hasLambda e then (es ++ [e], lams) else match (liftLambdas ps [] e).run lams with
      | some (e, lams) => (es ++ [e], lams)
      | none => (es ++ [e], lams)
  let lams := liftNested 1000 0 lams
  (out, lams.zipIdx.map fun ((_, caps), i) =>
    Sexp.expr [.atom "declare-fun", .atom s!"inox.lam.{i}", .expr (caps.map (·.2)), .atom "Int"],
    lams, es)

/-- The equations with their lambdas lifted, and the declarations of the functions that they are
calls of (`liftSourcesL`). -/
def liftSources (decls srcs : List Sexp) : List Sexp × List Sexp :=
  let (out, ds, _, _) := liftSourcesL decls srcs
  (out, ds)

/-- The equations of the sources `srcs` of a certificate, as Logos reads them, with `f` applied to
each source, if their text parses. -/
def readEquations (checked : Checked) (srcs : List Sexp) (f : Sexp → Sexp) : Option (List Equation) :=
  let (lifted, decls) := liftSources (equationDecls checked) srcs
  match parseProof (equationText { checked with sources := lifted.map f } decls) with
  | .ok (terms, _) => some (terms.filterMap equationOf)
  | .error _ => none

/-- The sources of the functions of a certificate whose equations Logos reads, with these equations
read without their assumptions (`dropAssumes`). -/
def readableSources (checked : Checked) : List Sexp × List Equation :=
  -- Logos doesn't read the binder of a `lambda`, which the equations have as calls of functions
  -- of its captures (`liftSources`): where a body has one that doesn't lift, the text of all the
  -- equations doesn't parse, and the equations are those of the other functions, without those
  -- whose text mentions the function of a dropped equation, and without those whose body
  -- quantifies: these define predicates, whose calls the query's assumptions, read as Booleans,
  -- don't type, while a function without its equation is a Boolean one; where the query mentions
  -- a dropped function, its typing needs that function's signature, and there are no equations
  match readEquations checked checked.sources dropAssumes with
  | some es => (checked.sources, es)
  | none =>
    let (_, dropped) := dropMentioning checked.sources.length
      (checked.sources.filter fun c => !hasLambda c && !quantifies c)
      (checked.sources.filter fun c => hasLambda c || quantifies c)
    let heads := dropped.filterMap sourceHead
    let srcs := checked.sources.filter fun c => !dropped.contains c
    if checked.query.any fun q => heads.any (mentionsAtomS · q) then ([], [])
    else (srcs, (readEquations checked srcs dropAssumes).getD [])

/-- The defining equations of the functions of a certificate, as Logos reads them, if it can,
without their assumptions, which Logos doesn't read in a term: each `(assume c b)` is `b`. Where
the call has a value, its evaluation went through each assumption it met, which held, so the call
equals the body without them: the equation holds on the calls that have values, which is what the
intended model gives (`GoodOn`). When a body has assumptions, each equation also has its `source`,
read with the assumptions marked, which says where the body assumes what. -/
def equations (checked : Checked) : List Equation :=
  let (readable, plain) := readableSources checked
  let read (f : Sexp → Sexp) : List Equation := (readEquations checked readable f).getD []
  let eqs := if checked.sources.any hasAssume then
    let marked := read markAssumes
    if marked.length = plain.length then
      List.zipWith (fun e m => { e with source := some m.term }) plain marked
    else plain
  else plain
  -- the checks of the refined results (`Checked.resultChecks`), read with the declarations of the
  -- variables of the results; a function whose checks don't read checks nothing
  let checks : List (SmtEval.native_String × List (SmtEval.native_String × Term)) :=
    let (_, decls) := liftSources (equationDecls checked) readable
    checked.resultChecks.filterMap fun (f, sort, cs) =>
      -- the variables of the result are declared last, so that the other symbols have the names
      -- that they have in the equations
      let ck := { checked with
        sources := cs.map (·.2)
        templateScript := checked.templateScript ++
          cs.map fun (y, _) => Sexp.expr [.atom "declare-fun", .atom y, .expr [], sort] }
      let all := equationDecls ck decls
      match parseProof (equationText ck decls) with
      | .ok (terms, _) =>
        if terms.length == cs.length then
          some ((logosName all f).toList.map Char.toNat,
            List.zipWith (fun (y, _) t => ((logosName all y).toList.map Char.toNat, t)) cs terms)
        else none
      | .error _ => none
  if checks.isEmpty then eqs
  else eqs.map fun e => match e.term with
    | .Apply (.Apply (.UOp .eq) call) _ => match headOf (__eo_to_smt call) with
      | some f => { e with refs := (checks.lookup f).getD [] }
      | none => e
    | _ => e

/-- The defining equations of the functions of a certificate, of the sources that `equations` reads,
with their assumptions and every let whose bindings are named marked (`markLets`): the reading of
the template rules, where the generator names the value of each let. The link reads the bodies with
only the lets around assumptions marked (`Equation.source`); this reading is made only where the
template rules ask for it. -/
def letEquations (checked : Checked) : List Term :=
  ((readEquations checked (readableSources checked).1 markLets).getD []).map (·.term)

/-- The equations of the applications of the lambdas of a certificate to their parameters, which
their dispatch function states, read as `equations` reads those of the functions. -/
def lambdaEquations (checked : Checked) : List Equation :=
  equations { checked with sources := checked.lambdaSources }

/-- The equations of the lambdas of a certificate that functions lift, for any values of what they
capture (`liftEquations`), read as `equations` reads those of the functions. -/
def liftedEquations (checked : Checked) : List Equation :=
  if checked.liftSources.isEmpty then [] else equations { checked with sources := checked.liftSources }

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
  /-- the equations of the lambdas that functions lift, for any values of what they capture: that of
  the function at the captures with the lambda, and that of the application of the lambda -/
  lifts : List Equation := []
  /-- the instances of templates: the definitions of their local symbols, and their clauses -/
  instances : List (List Term × List Term) := []
  /-- the definitions of local symbols of the instances as calls of typing functions, which the
  unfoldings of these calls in other instances mention -/
  typingCalls : List Term := []
  /-- the definitions of the symbols that the clauses of every instance may mention -/
  shared : List Term := []
  /-- the base clauses with the assumptions of the source expressions marked (`markAssumes`) -/
  query : List Term := []
  /-- how many base clauses are source expressions, and completeness assumptions -/
  expressions : Nat := 0
  completeBase : Nat := 0
  /-- the kind of each fact, with its clause as the certificate states it -/
  kinds : List (String × Sexp) := []
  /-- the local symbols that the counterexamples of quantifiers define, with their definitions, which
  each source expression has in their place, where one of them has an assumption -/
  cx : List (List (Term × Term)) := []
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
  /-- the functions that no equation defines whose calls never get stuck: those that have bodies in
  the input that can't (`Inox.Bridge.safeB`), which the check of the link shows -/
  safe : List String := []
  /-- the datatypes that the certificate declares, where the script has function values, whose types
  may mention datatypes that no term of the certificate has (`dataOf`), or compares lambdas, which may capture
  values of other datatypes -/
  sorts : List SmtType := []
  /-- what the query assumes of `true` of the sets that their typings take elements out of
  (`assumeSplit`) -/
  splits : List Term := []
  /-- for each rule, the template of its instance and the values that the instance gives the template's
  symbols (`Checked.unfolds`), and the parameters and clauses of the templates (`Checked.templateClauses`),
  as the certificate prints them: an instance's clauses are those of its template at these values -/
  unfolds : List (Option (Nat × List (Sexp × Sexp))) := []
  templateClauses : List (List Sexp × List Sexp) := []

/-- The constant `d` of a clause of a `Witness` rule, `(=> s d)`, or with failures `(=> s (or (not
(= e1 e2)) (or (and (not e1) (and (not e2) (and d true))) false)))`: whether the applications
differ where neither fails. -/
def witFailDiffer : Term → Option Nat
  | .Apply (.Apply (.UOp .imp) _) d@(.UConst _ _) => constNumber d
  | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .or)
      (.Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) e1) e2)))
      (.Apply (.Apply (.UOp .or) (.Apply (.Apply (.UOp .and) (.Apply (.UOp .not) e1'))
        (.Apply (.Apply (.UOp .and) (.Apply (.UOp .not) e2'))
          (.Apply (.Apply (.UOp .and) d) (.Boolean true))))) (.Boolean false))) =>
    if e1 == e1' && e2 == e2' then constNumber d else none
  | _ => none

/-- The arguments of an application `(f a1 … an)`. -/
def appArgs : Term → List Term
  | .Apply f a => appArgs f ++ [a]
  | _ => []

/-- The constants `d` of the `Witness` rules among the rules `applied` of the
clauses `terms` (`witFailDiffer`). -/
def witFailDiffers (applied : List (String × Nat)) (terms : List Term) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut rest := terms
  for (kind, n) in applied do
    if kind == "Witness" then
      for t in rest.take n do
        if let some i := witFailDiffer t then out := out.insert i
    rest := rest.drop n
  return out

/-- The constants that a term mentions. -/
def constTerms (acc : List Term) : Term → List Term
  | t@(.UConst _ _) => if acc.contains t then acc else acc ++ [t]
  | .Apply f a => constTerms (constTerms acc f) a
  | _ => acc

/-- The constants that the source expressions `es` define, `(= c rhs)`, that nothing else mentions: they
are none of the variables `named` of the input, and neither `rhs` nor another source expression nor one of
the assumptions `others` has them. The solver defines such constants of its own, as that of whether
two function values have one result at some arguments: any solution of the input has values of
them. -/
def ownDefs (named : Std.HashSet Nat) (es others : List Term) : Std.HashSet Nat :=
  let count (acc : Std.HashMap Nat Nat) (t : Term) : Std.HashMap Nat Nat :=
    (constTerms [] t).foldl (fun acc c => match constNumber c with
      | some i => acc.insert i (acc.getD i 0 + 1)
      | none => acc) acc
  let counts := (es ++ others).foldl count {}
  Std.HashSet.ofList (es.filterMap fun e => match e with
    | .Apply (.Apply (.UOp .eq) c@(.UConst _ _)) rhs => (constNumber c).filter fun i =>
      counts.getD i 0 == 1 && !named.contains i && !(constTerms [] rhs).contains c
    | _ => none)

/-- The constant `d` of an instance `(=> s (= d (= (A a ws) (B b ws))))` that compares the
applications of two function values at a point. -/
def probeConst : Term → Option Nat
  | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) d@(.UConst _ _))
      (.Apply (.Apply (.UOp .eq) (.Apply _ _)) (.Apply _ _))) => constNumber d
  | _ => none

/-- The constants `d` of the instances that compare two function values at a point (`probeConst`),
which no other clause of `terms` mentions: the solver looks for the applications there, and asks
nothing of `d`. -/
def probes (applied : List (String × Nat)) (terms : List Term) : Std.HashSet Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  let mut rest := terms
  for (kind, n) in applied do
    if kind == "Instance" then
      for t in rest.take n do
        if let some i := probeConst t then
          if (terms.filter fun t => (uconsts {} t).contains i).length == 1 then out := out.insert i
    rest := rest.drop n
  return out

/-- The clauses `terms` of the rules `applied`, by rule. -/
def ruleGroups : List (String × Nat) → List Term → List (String × List Term)
  | [], _ => []
  | (kind, n) :: applied, terms => (kind, terms.take n) :: ruleGroups applied (terms.drop n)

/-- The number of the constant that a clause of a rule of kind `kind` introduces, for the kinds
that introduce one. -/
def introNumber (kind : String) (t : Term) : Option Nat :=
  match kind, t with
  | "Define", .Apply (.Apply (.UOp .eq) c) _
  | "Define", .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c) _)
  | "Hypothesis", .Apply (.Apply (.UOp .imp) (.Apply (.Apply (.UOp .and) c) _)) _
  | "Root", c
  | "Enables", .Apply (.Apply (.UOp .imp) _) c
  | "Outside", .Apply (.Apply (.UOp .imp) _)
      (.Apply (.UOp .not) (.Apply (.Apply (.UOp .set_member) c) _)) => constNumber c
  | _, _ => none

/-- The representatives of lambdas that rules state under different conditions: a lambda of one branch may be that of
another, and none of the conditions need hold in both. -/
def sharedReps (applied : List (String × Nat)) (terms : List Term) : List Term := Id.run do
  let mut seen : List (Term × Term) := []
  let mut rest := terms
  for (kind, n) in applied do
    if kind == "SameLambda" then
      for t in rest.take n do
        match t with
        | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) _) c@(.UConst _ _)) => seen := (c, g) :: seen
        | _ => pure ()
    rest := rest.drop n
  return (seen.filter fun (c, g) => seen.any fun (c', g') => c' == c && g' != g).map (·.1)

/-- What the clauses of the rules are read with, besides the steps before them. -/
structure RuleEnv where
  /-- the plain definitions of the `Define` rules, by the number of their constant -/
  defs : Std.HashMap Nat Term
  /-- the constants that the rules introduce (`introNumber`) -/
  defined : Std.HashSet Nat
  /-- the constants of whether the applications of a witness differ, which the instance of its
  expression defines, those of whether two function values agree at a point, and those that the
  instances of the source expressions define: their definitions are steps rather than facts of the
  source expression, which fails where an application fails -/
  own : Nat → Bool
  /-- the constants that the source expressions mention -/
  free : List Nat
  /-- the constants that the instance of each rule makes -/
  made : List (Std.HashSet Nat)
  /-- the representatives of lambdas that rules state under different conditions (`sharedReps`) -/
  shared : List Term := []

/-- The steps and the facts of the clauses that are read, the clauses that follow from a definition,
and the targets of the `Enables` rules by the number of their constant, with their blockers, and in
the order of the first rule of each. -/
structure RuleAcc where
  fresh : Array Step := #[]
  facts : Array Term := #[]
  derived : Array Derived := #[]
  targets : Std.HashMap Nat (Term × Array Term) := {}
  targetOrder : Array Nat := #[]

namespace RuleAcc

/-- One more fact. -/
def fact (a : RuleAcc) (t : Term) : RuleAcc := { a with facts := a.facts.push t }

/-- One more step. -/
def step (a : RuleAcc) (st : Step) : RuleAcc := { a with fresh := a.fresh.push st }

/-- Whether a step introduces the constant `c`. -/
def has (a : RuleAcc) (c : Term) : Bool := a.fresh.any (constNumber ·.const == constNumber c)

/-- The clause `t` of an `Enables` rule: it follows from the definition of its blocker, or is one
more blocker of its target. -/
def enables (E : RuleEnv) (a : RuleAcc) (t : Term) : Except String RuleAcc :=
  match t with
  | .Apply (.Apply (.UOp .imp) b) c => match constNumber c with
    | none => .error "the target of an Enables rule is not a constant"
    | some i =>
      match (constNumber b).bind E.defs.get? with
      | some rhs =>
        if inConj c rhs then .ok { a with derived := a.derived.push ⟨b, rhs, c⟩ } else blocker i b c
      | none => blocker i b c
  | _ => .error "a clause of an Enables rule doesn't have the shape of its kind"
where
  blocker (i : Nat) (b c : Term) : Except String RuleAcc :=
    match a.targets.get? i with
    | some (c', bs) =>
      if c' == c then .ok { a with targets := a.targets.insert i (c', bs.push b) } else .ok (a.fact t)
    | none => .ok { a with
        targets := a.targets.insert i (c, #[b])
        targetOrder := a.targetOrder.push i }

/-- The clause `t` of the instance of a counterexample, of the `r`-th rule. One that defines no
constant, as the definition of a path that is stated with its literal on the right,
`(= (and b c) p)`, is a fact; and so is one of a constant that a rule or an earlier clause defines:
the equation of a path that is its blocker, `(= start b)`, or the second case of a definition by
cases; and one of a constant that the instance doesn't make. -/
def counterexample (E : RuleEnv) (r : Nat) (a : RuleAcc) (t : Term) : RuleAcc :=
  match freshStep "Define" t with
  | .ok st => match constNumber st.const with
    | some i =>
      if E.defined.contains i || E.free.contains i || a.has st.const ||
          !(E.made.getD r {}).contains i then a.fact t
      else a.step st
    | none => a.fact t
  | .error _ => a.fact t

/-- The clause `t` of another instance: a step where it defines a constant of `RuleEnv.own`. -/
def inst (E : RuleEnv) (a : RuleAcc) (t : Term) : RuleAcc :=
  match t with
  | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c@(.UConst i _)) rhs) =>
    if E.own i && !E.defined.contains i && !a.has c then a.step (.defineGuarded c g rhs) else a.fact t
  | _ => a.fact t

/-- The clause `t` of a `SameLambda` rule: the representative of a lambda is a fresh constant that
the lambda defines, unless a rule or an earlier step has it, whatever the condition where others have it
under another one (`RuleEnv.shared`). -/
def sameLambda (E : RuleEnv) (a : RuleAcc) (t : Term) : RuleAcc :=
  match t with
  | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) l) c@(.UConst i _)) =>
    if E.defined.contains i || a.has c then a.fact t
    else if E.shared.contains c && decide (__smtx_typeof (__eo_to_smt (Extend.mkEq c l)) = SmtType.Bool) then
      (a.step (.define c l)).fact t
    else a.step (.defineGuardedR c g l)
  | _ => a.fact t

/-- The clause `t` of a `Typed` rule, `(=> g (= c true))`: the result `c` of a deferred typing, which
Inox leaves open, is a constant that the rule defines under its blocker, unless a rule or an earlier
step has it. -/
def typed (E : RuleEnv) (a : RuleAcc) (t : Term) : RuleAcc :=
  match t with
  | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c@(.UConst i _)) (.Boolean true)) =>
    if E.defined.contains i || a.has c then a.fact t else a.step (.defineGuarded c g (.Boolean true))
  | _ => a.fact t

/-- The last disjunct of a disjunction, as Eunoia lists them, `(or x1 (or ... (or xn false)))`. -/
def lastDisjunct : Term → Term
  | .Apply (.Apply (.UOp .or) x) (.Boolean false) => x
  | .Apply (.Apply (.UOp .or) _) y => lastDisjunct y
  | t => t

/-- The last `rest` of an open disjunction whose `rest` is `r`: the plain definitions of the `Define`
rules that extend it define each `rest` as the new operands and the next `rest`. -/
def lastRest (E : RuleEnv) : Nat → Term → Term
  | 0, r => r
  | n + 1, r => match (constNumber r).bind E.defs.get? with
    | some v => lastRest E n (lastDisjunct v)
    | none => r

/-- One more blocker `b` of the target `c`, of number `i`, that no clause of the rules states. -/
def dispatchTo (a : RuleAcc) (i : Nat) (b c : Term) : RuleAcc :=
  match a.targets.get? i with
  | some (c', bs) => if c' == c then { a with targets := a.targets.insert i (c', bs.push b) } else a
  | none => { a with targets := a.targets.insert i (c, #[b]), targetOrder := a.targetOrder.push i }

/-- The clause `t` of a `Dispatched` rule, `(=> (not rest) (not b))`, is a fact; and the blocker `b`
of the application enables the last `rest` of its dispatch, which Inox leaves open: it is one more
blocker of that target (`enables`), where it is a Boolean constant that no rule introduces. -/
def dispatched (E : RuleEnv) (a : RuleAcc) (t : Term) : RuleAcc :=
  let a' := a.fact t
  match t with
  | .Apply (.Apply (.UOp .imp) (.Apply (.UOp .not) r)) (.Apply (.UOp .not) b) =>
    let c := lastRest E (E.defs.size + 1) r
    match constNumber c with
    | some i =>
      if E.defined.contains i ||
          !decide (__smtx_typeof (__eo_to_smt (Extend.mkImp b c)) = SmtType.Bool) then a'
      else a'.dispatchTo i b c
    | none => a'
  | _ => a'

/-- The constant, the guard and the set of a clause of an `Outside` rule. -/
def outsideParts : Term → Option (Term × Term × Term)
  | .Apply (.Apply (.UOp .imp) g)
      (.Apply (.UOp .not) (.Apply (.Apply (.UOp .set_member) c) S)) => some (c, g, S)
  | _ => none

/-- The clauses `ts` of an `Outside` rule: the element outside the sets is a fresh constant that
the rule introduces, when its clauses are those of a step; otherwise they are facts. -/
def outside (a : RuleAcc) (ts : List Term) : RuleAcc :=
  match ts.map outsideParts with
  | some (c, g, _) :: _ =>
    if (ts.map outsideParts).all (fun p => match p with
        | some (c', g', _) => c' == c && g' == g
        | none => false) && !a.has c then
      a.step (.outside c g ((ts.filterMap outsideParts).map (·.2.2)))
    else { a with facts := a.facts ++ ts.toArray }
  | _ => { a with facts := a.facts ++ ts.toArray }

/-- The clause `t` of the `r`-th rule, of kind `kind`, but for the `Outside` rules. -/
def clause (E : RuleEnv) (r : Nat) (kind : String) (a : RuleAcc) (t : Term) :
    Except String RuleAcc :=
  match kind with
  | "Define" | "Hypothesis" | "Root" => (freshStep kind t).map a.step
  | "Enables" => a.enables E t
  | "Counterexample" => .ok (a.counterexample E r t)
  | "Instance" => .ok (a.inst E t)
  | "SameLambda" => .ok (a.sameLambda E t)
  | "Typed" => .ok (a.typed E t)
  | "Dispatched" => .ok (a.dispatched E t)
  | _ => .ok (a.fact t)

/-- The clauses `ts` of the `r`-th rule, of kind `kind`. -/
def rule (E : RuleEnv) (a : RuleAcc) : (String × List Term) × Nat → Except String RuleAcc
  | (("Outside", ts), _) => .ok (a.outside ts)
  | ((kind, ts), r) => ts.foldlM (clause E r kind) a

/-- The targets of the `Enables` rules with their blockers, in the order of their first rules, and
whether a step introduces the constant of each. -/
def blockers (a : RuleAcc) : List (Term × List Term × Bool) :=
  let steps : Std.HashSet Nat := a.fresh.foldl (fun acc st => match constNumber st.const with
    | some i => acc.insert i
    | none => acc) {}
  a.targetOrder.toList.filterMap fun i =>
    (a.targets.get? i).map fun (c, bs) => (c, bs.toList, steps.contains i)

/-- The constants that the parts of the steps of each constant mention, those of the facts that define a
constant, as the instances do their local symbols, which can become steps (`addDefinitions`), and those that all the
blockers of each target that no step introduces mention: with all of them, a blocker that doesn't
depend on its target can join its step without making a cycle with the others that do (`joined`). -/
def deps (a : RuleAcc) : Std.HashMap Nat (Std.HashSet Nat) :=
  let add (m : Std.HashMap Nat (Std.HashSet Nat)) (st : Step) := match constNumber st.const with
    | some j => m.insert j (st.parts.foldl uconsts (m.getD j {}))
    | none => m
  let D := a.fresh.foldl add {}
  let D := a.facts.foldl (fun m t => match freshStep "Define" t with
    | .ok st => add m st
    | .error _ => m) D
  a.blockers.foldl (fun m (c, bs, taken) => if taken then m else match constNumber c with
    | some j => m.insert j (bs.foldl uconsts (m.getD j {}))
    | none => m) D

/-- Whether one of the constants `js` is `i`, or has a step whose parts mention one that is, and so
on, within `fuel` constants; `true` when the fuel runs out. -/
def reaches (D : Std.HashMap Nat (Std.HashSet Nat)) (i : Nat) :
    Nat → List Nat → Std.HashSet Nat → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | n + 1, j :: js, seen =>
    if j == i then true
    else if seen.contains j then reaches D i n js seen
    else reaches D i n ((D.getD j {}).toList ++ js) (seen.insert j)

/-- Whether the blocker `b` depends on the target `c` through the steps: whether it mentions `c`,
or a constant whose step mentions `c`, and so on. -/
def dependsOn (D : Std.HashMap Nat (Std.HashSet Nat)) (c b : Term) : Bool :=
  match constNumber c with
  | some i =>
    let start := (uconsts {} b).toList
    reaches D i (D.fold (fun n _ s => n + s.size + 1) (start.length + 1)) start {}
  | none => true

/-- The blockers of the step of the target `c`: the first one, and the later ones that don't depend
on `c`, which are new paths that reach it. Since `D` has the blockers of all the targets, a cycle
of the steps through a later blocker would be a path from that blocker to its target in `D`: the
steps that join keep the order of the others. -/
def joined (D : Std.HashMap Nat (Std.HashSet Nat)) (c : Term) (bs : List Term) : List Term :=
  bs.take 1 ++ (bs.drop 1).filter (!dependsOn D c ·)

/-- The later blockers of the target `c` that depend on it, as the paths of a recursion do. -/
def dependent (D : Std.HashMap Nat (Std.HashSet Nat)) (c : Term) (bs : List Term) : List Term :=
  (bs.drop 1).filter (dependsOn D c ·)

/-- The steps: the rules are in the order in which the solver applied them, and the `Enables` rules
of a target introduce it, unless a step of another rule does: the first one, and the later ones
whose blockers don't depend on the target (`joined`). -/
def steps (a : RuleAcc) : List Step :=
  let D := a.deps
  a.fresh.toList ++ a.blockers.filterMap fun (c, bs, taken) =>
    if taken then none else some (.enables c (joined D c bs))

/-- The clauses of the other `Enables` rules, which add the blockers of the paths that reach a
target afterwards and depend on it, or of a target that another step introduces: they are facts,
which hold where each target holds only if one of its blockers does. -/
def cyclic (a : RuleAcc) : List Term :=
  let D := a.deps
  a.blockers.flatMap fun (c, bs, taken) =>
    (if taken then bs else dependent D c bs).map (Extend.mkImp · c)

end RuleAcc

/-- The steps of the clauses `terms` of the rules `applied`, the terms of the completeness
assumptions following them, and the `Enables` clauses that follow from a definition: those whose
blocker has a plain `Define` of which the target is a conjunct. The clauses that define the
constants `free`, which the source expressions mention, are facts, and the instances of the source
expressions that define the constants `own` (`ownDefs`) are steps. -/
def ruleSteps (applied : List (String × Nat)) (terms : List Term)
    (made : List (Std.HashSet Nat)) (free : List Nat := []) (own : Std.HashSet Nat := {}) :
    Except String (List Step × List Term × List Derived × List Term) :=
  let n := (applied.map (·.2)).sum
  if terms.length < n then .error "the parse has fewer assumptions than there are clauses" else
  let groups := ruleGroups applied terms
  let differs := witFailDiffers applied terms
  let probes := probes applied terms
  let E : RuleEnv := {
    defs := groups.foldl (fun defs (kind, ts) => if kind != "Define" then defs else
      ts.foldl (fun defs t => match t with
        | .Apply (.Apply (.UOp .eq) c) rhs => match constNumber c with
          | some i => defs.insert i rhs
          | none => defs
        | _ => defs) defs) {}
    defined := groups.foldl (fun acc (kind, ts) => ts.foldl (fun acc t => match introNumber kind t with
      | some i => acc.insert i
      | none => acc) acc) {}
    own := fun i => differs.contains i || own.contains i || probes.contains i
    free, made, shared := sharedReps applied terms }
  (groups.zipIdx.foldlM (RuleAcc.rule E) {}).map fun a =>
    (a.steps, a.facts.toList ++ terms.drop n, a.derived.toList, a.cyclic)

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

/-- The head of the application `t` is a constant, a variable, or a constructor or selector. -/
def plainSpine : Term → Bool
  | .Apply f _ => plainSpine f
  | .UConst _ _ | .Var _ _ | .DtCons _ _ _ | .DtSel _ _ _ _ => true
  | _ => false

/-- `t` is a list of variables, as a quantifier binds. -/
def varList : Term → Bool
  | .__eo_List_nil => true
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) _)) vs => varList vs
  | _ => false

/-- A set of names of constants: those of the numbers `nums` (`native_uconst_id`), which take long
to write, and `strs`. -/
structure ConstNames where
  nums : Std.HashSet Nat := {}
  strs : Std.HashSet SmtEval.native_String := {}

/-- Adds the names of the constants that `t` mentions. -/
def ConstNames.addSmt (N : ConstNames) (t : SmtTerm) : ConstNames :=
  { N with strs := Fresh.addNames N.strs t }

/-- Adds the names of the constants that the translation of a term mentions, without the
translation of the terms that the clauses are mostly made of. -/
def ConstNames.addTerm (N : ConstNames) : Term → ConstNames
  | .Apply (.Apply (.Apply (.UOp .ite) c) a) b => ((N.addTerm c).addTerm a).addTerm b
  | .Apply (.Apply (.UOp .and) a) b | .Apply (.Apply (.UOp .or) a) b
  | .Apply (.Apply (.UOp .imp) a) b | .Apply (.Apply (.UOp .eq) a) b
  | .Apply (.Apply (.UOp .plus) a) b | .Apply (.Apply (.UOp .neg) a) b
  | .Apply (.Apply (.UOp .leq) a) b | .Apply (.Apply (.UOp .lt) a) b
  | .Apply (.Apply (.UOp .geq) a) b | .Apply (.Apply (.UOp .gt) a) b =>
    (N.addTerm a).addTerm b
  | .Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons v) vs)) a =>
    if varList (.Apply (.Apply .__eo_List_cons v) vs) then N.addTerm a
    else N.addSmt (__eo_to_smt (.Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons v) vs)) a))
  | .Apply (.UOp .not) a | .Apply (.UOp1 .is (.DtCons _ _ _)) a => N.addTerm a
  | .Apply f a =>
    if plainSpine f then (N.addTerm f).addTerm a
    else N.addSmt (__eo_to_smt (.Apply f a))
  | .UConst i _ => { N with nums := N.nums.insert i }
  | .DtCons _ _ _ | .DtSel _ _ _ _ | .Boolean _ | .Numeral _ => N
  | t => N.addSmt (__eo_to_smt t)

/-- Adds the names of the constants that the translations of the terms mention. -/
def ConstNames.addTerms (N : ConstNames) (ts : List Term) : ConstNames := ts.foldl ConstNames.addTerm N

/-- The name of the constant that a step introduces. -/
def symName (st : Step) : Option SmtEval.native_String :=
  (asConst (__eo_to_smt st.const)).map (·.1)

/-- The names of the constants that the steps introduce. -/
def introducedNames (sts : List Step) : Std.HashSet SmtEval.native_String :=
  sts.foldl (fun acc st => match symName st with
    | some s => acc.insert s
    | none => acc) {}

/-- The clauses of the step mention no constant of `names` but its own. -/
def readyB (names : Std.HashSet SmtEval.native_String) (st : Step) : Bool :=
  (addClauseNames {} st.clauses).toList.all fun s => symName st == some s || !names.contains s

/-- The steps in rounds, each of those that mention the constants of no other step that is left,
and the steps that are left when there is no such step, or after `n` rounds. -/
def placeRounds : Nat → List Step → List Step × List Step
  | 0, sts => ([], sts)
  | n + 1, sts =>
    let names := introducedNames sts
    let now := sts.filter (readyB names)
    if now.isEmpty then ([], sts) else
      let (ord, left) := placeRounds n (sts.filter (!readyB names ·))
      (now ++ ord, left)

/-- `N` has the name of the constant that the step introduces. -/
def ConstNames.has (N : ConstNames) (st : Step) : Bool :=
  match st.const with
  | .UConst i _ => N.nums.contains i || N.strs.contains (native_uconst_id i)
  | _ => match symName st with
    | some s => N.nums.toList.any (native_uconst_id · == s) || N.strs.contains s
    | none => false

/-- The clauses of no step mention the constant of a later one, nor does `N` have it. -/
def orderedB : ConstNames → List Step → Bool
  | _, [] => true
  | N, st :: sts => !N.has st && orderedB (N.addTerms st.clauses) sts

/-- The steps in an order where each step whose constant another step's clauses mention comes
before it, where there is one, and how many of them follow their dependencies: the order of
`orderTried`, as far as it is one, and then `placeRounds`, which `Introduced.orderSteps_fresh`
(`Inox/Rules/Coverage/Introduced.lean`) proves to place all the steps where there is an order. The
steps of a cycle and those after them come last. -/
def orderStepsPlaced (sts : List Step) : List Step × Nat :=
  let (places, n) := orderTried sts
  let arr := sts.toArray
  let ord := places.filterMap (arr[·]?)
  let (done, left) := (ord.take n, ord.drop n)
  if places.mergeSort == List.range sts.length && orderedB {} done && (left.isEmpty ||
      orderedB (.addTerms {} (done.flatMap Step.clauses)) (left.map fun st => .root st.const)) then
    let (more, cyclic) := placeRounds left.length left
    (done ++ more ++ cyclic, done.length + more.length)
  else
    let (more, cyclic) := placeRounds sts.length sts
    (more ++ cyclic, more.length)

/-- `orderStepsPlaced`, without the number of the steps that follow their dependencies. -/
def orderSteps (sts : List Step) : List Step := (orderStepsPlaced sts).1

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

/-- The call of the function that lifts the `i`-th lambda of `lams`, at the values that `σ` gives
what it captures. -/
def liftedCall (lams : List (Sexp × List (String × Sexp))) (σ : String → Option Sexp) (l : Sexp) :
    Option Sexp := do
  let i ← ((lams.findIdx? (·.1 == l)).or (lams.findIdx? (sameLambda ·.1 l))).or
    (lams.findIdx? (isLambdaUnder l 100 ·.1))
  let (_, caps) ← lams[i]?
  let as ← caps.mapM fun (x, _) => σ x
  let f := Sexp.atom s!"inox.lam.{i}"
  pure (if as.isEmpty then f else .expr (f :: as))

/-- The symbols of `e` in the places of the lambdas of `b`, with the calls that the lambdas are
(`liftedCall`), to the depth `n`: none where they are applications of other functions. The lets
around `b` that `e` doesn't have are left out. A symbol of no lambda, such as a variable of the input that `b` applies the
lambda to a call of, is none of these. -/
def nestedCalls (lams : List (Sexp × List (String × Sexp))) (σ : String → Option Sexp) :
    Nat → Sexp → Sexp → List (String × Sexp)
  | 0, _, _ => []
  -- a lambda that only applies a function is this function for the solver, whose symbol is not one of the lambda
  | _ + 1, l@(.expr (.atom "lambda" :: _)), .atom v =>
    if !"lambda!".isPrefixOf v && !"lc!".isPrefixOf v then [] else
      (((liftedCall lams σ l).filter (!mentionsAtomS v ·)).map (v, ·)).toList
  | n + 1, a@(.expr as), b@(.expr bs) =>
    -- the names of the operations, those with the indices or the sorts of an identifier too
    let same : Bool := match as, bs with
      | .expr (.atom i :: f :: _) :: _, .expr (.atom j :: g :: _) :: _ => i == j && f == g
      | f :: _, g :: _ => f == g
      | [], _ | _, [] => true
    let ds := if as.length != bs.length || !same then [] else
      (as.zip bs).flatMap fun (a, b) => nestedCalls lams σ n a b
    match ds, a, b with
    | [], .expr [.atom "let", _, a], _ => nestedCalls lams σ n a b
    | ds, _, _ => ds
  | n + 1, .expr [.atom "let", _, a], b => nestedCalls lams σ n a b
  | _, _, _ => []

/-- The symbols of the lambdas of the body `e` of a lambda applied in `call`, with the calls that
they are (`nestedCalls`), where `defs` defines the lambda as the call of the function that lifts
it. -/
def nestedDefs (lams : List (Sexp × List (String × Sexp))) (defs : List (Sexp × Sexp)) :
    Sexp → Sexp → List (String × Sexp)
  | .expr (_ :: c :: args), e =>
    let f : Option (String × List Sexp) := match (defs.lookup c).getD c with
      | .atom g => some (g, [])
      | .expr (.atom g :: us) => some (g, us)
      | _ => none
    let l : Option ((Sexp × List (String × Sexp)) × List Sexp) := f.bind fun (g, us) => (lams.zipIdx.find? fun (_, i) => s!"inox.lam.{i}" == g).map
        fun (l, _) => (l, us)
    match l with
    | some ((.expr [_, .expr bs, b], caps), us) =>
      let σ := (binderNames bs).zip args ++ (caps.map (·.1)).zip us
      nestedCalls lams (σ.lookup ·) 1000 b e
    | _ => []
  | _, _ => []

/-- The equations of the lambda that the call `c` applies, which `defs` defines as the call of the
function that lifts the lambda (`liftSourcesL`), for any values of what it captures: the call of
this function at the captures is the lambda, and the application is the body of the lambda, whose
own lambdas are calls of the functions that lift them. -/
def liftEquations (lams : List (Sexp × List (String × Sexp))) (defs : List (Sexp × Sexp)) :
    Sexp → List Sexp
  | .expr (d :: v :: args) => Option.getD (dflt := []) do
    let g ← match defs.lookup v with
      | some (.expr (.atom g :: _)) | some (.atom g) => some g
      | _ => none
    let ((l, caps), _) ← lams.zipIdx.find? fun (_, i) => s!"inox.lam.{i}" == g
    let .expr [_, .expr bs, b] := l | none
    let own := bs.filterMap fun | .expr [.atom x, s] => some (x, s) | _ => none
    let (b, _) ← (liftLambdas (caps.filter (fun p => !own.any (·.1 == p.1)) ++ own) [] b).run lams
    let b := substitute (Std.HashMap.ofList ((own.map (·.1)).zip args)) [] b
    let lam := if caps.isEmpty then .atom g else .expr (.atom g :: caps.map (.atom ·.1))
    some [.expr [.atom "=", lam, v],
      .expr [.atom "=", .expr (d :: v :: args), b]]
  | _ => []

/-- Whether `e` is `b` with symbols in the place of its lambdas, to the depth `n`, up to the lets
around `b` and with the names `σ` of its variables. The bodies of the applications of these symbols
that `apps` has are those of the lambdas. -/
def fitsLambdas (apps : List (Sexp × Sexp)) : Nat → (String → Option Sexp) → Sexp → Sexp → Bool
  | 0, _, _, _ => false
  | n + 1, σ, .expr (.atom "lambda" :: rest), .atom v => match rest with
    | [.expr bs, b] => apps.all fun (c, e) => match c with
      | .expr (_ :: .atom w :: args) => w != v || (args.length == bs.length &&
          fitsLambdas apps n (fun x => (((binderNames bs).zip args).lookup x).or (σ x)) b e)
      | _ => true
    | _ => true
  | _ + 1, σ, a@(.atom x), e => (σ x).getD a == e
  | n + 1, σ, .expr as, e =>
    (match e with
      | .expr es => as.length == es.length && (as.zip es).all fun (a, e) => fitsLambdas apps n σ a e
      | _ => false) ||
    match as with
    | [.atom "let", _, a] => fitsLambdas apps n σ a e
    | _ => false

/-- The lambda of a constraint whose application `call` is, with the body `e`, as the call of the
function that lifts it, where its body has lambdas: of those of `lams`, one whose body `e` is, with
the applications `apps` of the lambdas of the body if one has these, and otherwise one whose body has
lambdas in the places of symbols of `e`. `insts` are the other applications of the lambda, at the
arguments of instances, with their bodies: the lambdas of these are the ones that `apps` may apply, as
two lambdas may differ only in the bodies of the lambdas that they return. The lambda of the number `first` goes
before the others, as several may have such a body, after the one that Inox simplifies it to, which has its
parameters: `stepped` says which lambdas are simplified, whose own lambdas capture what they read after that. Only the lambdas of its body use this (`nestedDefs`). -/
def queryCall (lams : List (Sexp × List (String × Sexp))) (apps : List (Sexp × Sexp))
    (insts : List (List Sexp × Sexp) := []) (first : Option Nat := none) (stepped : Sexp → Bool := fun _ => false) : Sexp → Sexp → Option Sexp
  | .expr (_ :: _ :: args), e =>
    let σ (bs : List Sexp) (x : String) : Option Sexp := ((binderNames bs).zip args).lookup x
    let cands := lams.zipIdx.filter fun ((l, _), _) => match l with
      | .expr [_, .expr bs, b] =>
        bs.length == args.length && !(nestedCalls lams (fun x => some ((σ bs x).getD (.atom x))) 1000 b e).isEmpty
      | _ => false
    let binders : Sexp → Option Sexp := fun | .expr [_, bs, _] => some bs | _ => none
    let own := (first.bind (lams[·]?)).bind (binders ·.1)
    let simplified := cands.filter (stepped ·.1.1)
    let cands := simplified.filter (fun c => own.isSome && binders c.1.1 == own) ++
      cands.filter (first == some ·.2) ++ simplified ++ cands
    let fits (apps : List (Sexp × Sexp)) := cands.find? fun ((l, _), _) => match l with
      | .expr [_, .expr bs, b] => fitsLambdas apps 1000 (σ bs) b e && insts.all fun (as, e) =>
          fitsLambdas apps 1000 (((binderNames bs).zip as).lookup ·) b e
      | _ => false
    (((fits apps).or (fits [])).or cands.head?).map fun ((_, caps), i) =>
        let f := Sexp.atom s!"inox.lam.{i}"
        if caps.isEmpty then f else .expr (f :: caps.map (.atom ·.1))
  | _, _ => none

/-- `known` with the definitions that `more` gives from it of other symbols, and from these, `n`
times at most. -/
def definedCalls (more : List (Sexp × Sexp) → List (Sexp × Sexp)) :
    Nat → List (Sexp × Sexp) → List (Sexp × Sexp)
  | 0, known => known
  | n + 1, known =>
    let ds := (more known).foldl (init := []) fun ds (v, d) =>
      if known.any (·.1 == v) || ds.any (·.1 == v) then ds else ds ++ [(v, d)]
    if ds.isEmpty then known else definedCalls more n (known ++ ds)

/-- `b` with the application of a lambda in the place of each operation that `e` has as the
application of a symbol: Inox makes such an operation, which may fail, a lambda of its own, with the
operands that have a variable of the lambda around it as arguments. `apps` are the equations of the
applications of the lambdas, and `sorts` the sorts of the symbols. `σ` are the variables that `b`
binds with those of `e`. There is no result where `e` isn't `b` with such applications, and with
symbols in the place of its lambdas. Nothing relies on this: the lowering of the input decides it. -/
def withApplied (apps : List (Sexp × Sexp)) (sorts : String → Option Sexp) :
    Nat → List (String × Sexp) → Sexp → Sexp → Option Sexp
  | 0, _, _, _ => none
  | _ + 1, _, l@(.expr (.atom "lambda" :: _)), .atom _ => some l
  | _ + 1, σ, a@(.atom x), e => if (σ.lookup x).all (· == e) then some a else none
  | n + 1, σ, .expr [.atom "let", .expr [.expr [.atom x, d]], b], e =>
    match e with
    | .expr [.atom "let", .expr [.expr [y, d']], e] => do
      let d ← withApplied apps sorts n σ d d'
      let b ← withApplied apps sorts n ((x, y) :: σ) b e
      some (.expr [.atom "let", .expr [.expr [.atom x, d]], b])
    | e => do
      let b ← withApplied apps sorts n (σ.filter (·.1 != x)) b e
      some (.expr [.atom "let", .expr [.expr [.atom x, d]], b])
  | n + 1, σ, .expr as, e =>
    let same : Option Sexp := match e with
      | .expr es => if as.length != es.length then none else
        if as.head? != es.head? && (as.head? matches some (.atom _)) then none else
        ((as.zip es).mapM fun (a, e) => withApplied apps sorts n σ a e).map .expr
      | _ => none
    same.or do
      let .expr (d :: v :: us) := e | none
      let (c, e') ← apps.find? fun (c, _) => match c with
        | .expr (d' :: v' :: _) => d' == d && v' == v
        | _ => false
      let .expr (_ :: _ :: ps) := c | none
      let .expr es := e' | none
      if ps.length != us.length || as.length != es.length || as.head? != es.head? then failure
      let ops ← (as.zip es).mapM fun (a, e) => match ps.idxOf? e with
        | some i => do
          let u ← us[i]?
          let a' ← withApplied apps sorts n σ a u
          some (e, some (e, a'))
        | none => some (a, none)
      let args := ops.filterMap Prod.snd
      let args ← ps.mapM fun p => (args.find? (·.1 == p)).map (·.2)
      let bs ← ps.mapM fun
        | .atom p => (sorts p).map fun s => Sexp.expr [.atom p, s]
        | _ => none
      some (.expr (d :: .expr [.atom "lambda", .expr bs, .expr (ops.map Prod.fst)] :: args))

/-- `e` with the body of each lambda as the equations of its application have it
(`withApplied`). -/
def lambdasApplied (apps : List (Sexp × Sexp)) (sorts : String → Option Sexp) : Nat → Sexp → Sexp
  | 0, e => e
  | n + 1, .expr [.atom "lambda", .expr bs, b] =>
    let xs := binderNames bs
    let b' := (apps.findSome? fun (c, e) => match c with
      | .expr (_ :: _ :: ps) => if ps.length != xs.length then none else
        (withApplied apps sorts 1000 (xs.zip ps) b e).bind fun b' => if b' == b then none else some b'
      | _ => none).getD b
    .expr [.atom "lambda", .expr bs, lambdasApplied apps sorts n b']
  | n + 1, .expr es => .expr (es.map (lambdasApplied apps sorts n))
  | _, a => a

/-- The literal, an integer or a Boolean, that `e` is where `σ` gives the values of its symbols, `n`
deep, if it is one: that of the operations on integers and Booleans. -/
def literalOf (σ : String → Option Sexp) : Nat → Sexp → Option Sexp
  | 0, _ => none
  | n + 1, e =>
    let int (e : Sexp) : Option Int := (literalOf σ n e).bind fun
      | .atom k => k.toInt?
      | .expr [.atom "-", .atom k] => k.toInt?.map (- ·)
      | _ => none
    let bool (e : Sexp) : Option Bool := (literalOf σ n e).bind fun
      | .atom "true" => some true
      | .atom "false" => some false
      | _ => none
    let ofInt (k : Int) : Sexp := if k < 0 then .expr [.atom "-", .atom (toString (-k))] else .atom
        (toString k)
    let ofBool (b : Bool) : Sexp := .atom (if b then "true" else "false")
    match e with
    | .atom x => (σ x).or (if x == "true" || x == "false" || x.toNat?.isSome then some e else none)
    | .expr [.atom "-", a] => (int a).map fun k => ofInt (-k)
    | .expr [.atom "+", a, b] => do pure (ofInt ((← int a) + (← int b)))
    | .expr [.atom "-", a, b] => do pure (ofInt ((← int a) - (← int b)))
    | .expr [.atom "*", a, b] => do pure (ofInt ((← int a) * (← int b)))
    | .expr [.atom "<", a, b] => do pure (ofBool ((← int a) < (← int b)))
    | .expr [.atom "<=", a, b] => do pure (ofBool ((← int a) ≤ (← int b)))
    | .expr [.atom ">", a, b] => do pure (ofBool ((← int a) > (← int b)))
    | .expr [.atom ">=", a, b] => do pure (ofBool ((← int a) ≥ (← int b)))
    | .expr [.atom "=", a, b] => do pure (ofBool ((← literalOf σ n a) == (← literalOf σ n b)))
    | .expr [.atom "not", a] => do pure (ofBool !(← bool a))
    | .expr [.atom "ite", c, a, b] => do if ← bool c then literalOf σ n a else literalOf σ n b
    | _ => none

/-- The integers and the Booleans that `e` mentions. -/
def literalsIn : Sexp → List Sexp
  | e@(.atom x) => if x == "true" || x == "false" || x.toNat?.isSome then [e] else []
  | .expr es => es.attach.flatMap fun ⟨e, _⟩ => literalsIn e

/-- The equation `(= (d v x …) e)` of the applications of a lambda whose body compares its parameters
with lambdas of `applied`, `(= x c)`, with the comparison of the results of `x` in the place of
that of `x`: at literals where the results of `c` are a literal, and those of the others another one.
The solver builds such functions of function values, which no function of the input is: as they compare
function values. `sorts` are the sorts of the symbols. There is no result where the body compares none.
Nothing relies on this: the function that applies `v` may be any that the facts hold of. -/
def separated (applied : List (Sexp × Sexp)) (sorts : String → Option Sexp) (c e : Sexp) : Option
    Sexp :=
  -- the applications of the lambda `l`, of literals
  let body (l : Sexp) : Option (Sexp × List Sexp × Sexp) := applied.findSome? fun (c, e) => match c with
    | .expr (d :: v :: xs) => if v == l then some (d, xs, e) else none
    | _ => none
  let ls := (applied.filterMap fun (c, _) => match c with
    | .expr (_ :: v :: _) => some v
    | _ => none).eraseDups
  let points (xs : List Sexp) (es : List Sexp) : List (List Sexp) :=
    xs.foldr (init := [[]]) fun x acc =>
      let ks : List Sexp := match (match x with | .atom x => sorts x | _ => none) with
        | some (.atom "Int") => (es.flatMap literalsIn |>.filter (fun k => !(k == .atom "true" || k
            == .atom "false")))
            ++ ["0", "1", "2"].map Sexp.atom
        | some (.atom "Bool") => [.atom "true", .atom "false"]
        | _ => []
      (ks.eraseDups.flatMap fun k => acc.map (k :: ·)).take 1000
  let at_ (l : Sexp) (ks : List Sexp) : Option Sexp := (body l).bind fun (_, xs, e) =>
    let σ : List (String × Sexp) := (xs.zip ks).filterMap fun | (.atom x, k) => some (x, k) | _ => none
    literalOf (σ.lookup ·) 1000 e
  let differs (x l : Sexp) : Option Sexp := do
    let (d, xs, e) ← body l
    let others := ls.filter fun l' => !(l' == l) && (body l').any fun (d', _, e') => d' == d &&
        !(e' == e)
    let ks := others.filterMap fun l' => (points xs (e :: ((body l').map (·.2.2)).toList)).find?
        fun ks =>
      match at_ l ks, at_ l' ks with
      | some a, some b => !(a == b)
      | _, _ => false
    let eqs := ks.eraseDups.filterMap fun ks => (at_ l ks).map fun a =>
      Sexp.expr [.atom "=", .expr (d :: x :: ks), a]
    match eqs with
    | [] => none
    | [q] => some q
    | qs => some (.expr (.atom "and" :: qs))
  match c with
  | .expr (_ :: _ :: params) =>
    let rec go : Nat → Sexp → Sexp
      | 0, e => e
      | n + 1, e =>
        let sub := match e with
          | .expr es => .expr (es.map (go n))
          | a => a
        match e with
        | .expr [.atom "=", a, b] =>
          if params.contains a then (differs a b).getD sub
          else if params.contains b then (differs b a).getD sub else sub
        | _ => sub
    let e' := go 1000 e
    if e' == e then none else some (.expr [.atom "=", c, e'])
  | _ => none

/-- `liftDefined` with the lambdas `qls` of the constraints, if Logos reads the equations then. -/
def liftDefinedWith (checked : Checked) (qls : List Sexp) : Option Checked :=
  let applied : List (Sexp × Sexp) := checked.lambdaSources.filterMap fun
    | .expr [.atom "=", c, e] => some (c, e)
    | _ => none
  let sorts (x : String) : Option Sexp := checked.templateScript.findSome? fun
    | .expr [.atom "declare-fun", .atom y, .expr [], s] => if y == x then some s else none
    | _ => none
  -- where the body of a lambda is an application, the lambdas may have those of operations
  let apps := applied.filter fun (_, e) => applied.any fun (c, _) => match c with
    | .expr (_ :: .atom v :: _) => mentionsAtomS v e
    | _ => false
  let inBodies : Sexp → Sexp := if apps.isEmpty then id else lambdasApplied applied sorts 100
  -- the constants that a lambda of a constraint may capture: values, which functions of the script are
  -- not, as the script has the codes of function values
  let quantified := checked.expressions.any hasLambda
  let consts : List (String × Sexp) := if qls.isEmpty && !quantified then [] else (declarations checked).filterMap fun
    | .expr [.atom "declare-fun", .atom x, .expr [], s] | .expr [.atom "declare-const", .atom x, s] =>
      if s matches .expr (.atom "->" :: _) then none else some (x, s)
    | _ => none
  let (out, decls, lams, exprs) := liftSourcesL (equationDecls checked) (checked.sources.map inBodies)
    (qls.map fun l => (inBodies l, consts.filter (mentionsAtomS ·.1 l)))
    (checked.expressions.map fun e =>
      (inBodies e, if quantified then consts.filter (mentionsAtomS ·.1 e) else []))
  -- the equations are read with these functions only where all of them are (`equations`)
  if (parseProof (equationText { checked with sources := out.map dropAssumes } decls)).toOption.isNone
  then none else
  let call (l : Sexp) (args : List Sexp) : Option Sexp := liftedCall lams (fun x => (args.findSome? fun
      | .expr [.atom y, a] => if y == x then some a else none
      | _ => none).or (if consts.any (·.1 == x) then some (.atom x) else none)) l
  let defined := checked.defined.map (·.filterMap fun (v, m) => match m with
    | .expr [.atom h, l, .expr args] => if h == lambdaIn then (call (inBodies l) args).map (v, ·) else some (v, m)
    | _ => some (v, m))
  let calls : List (Sexp × Sexp) := defined.flatMap (·.filter fun (_, m) => match m with
      | .expr (.atom f :: _) | .atom f => "inox.lam.".isPrefixOf f
      | _ => false)
  -- the lambdas that applications give, whose applications may give others: those that an instance
  -- makes, and those of the bodies of the lambdas, which don't mention their parameters
  let nested : List (Sexp × Sexp × Sexp) := defined.flatMap (·.filterMap fun (v, m) => match m with
    | .expr [.atom h, c, e] => if h == nestedIn then some (v, c, e) else none
    | _ => none)
  -- the lambdas of the query, which are constants of it, with the lambdas of the constraints
  -- the symbols of the lambdas of the constraints are in the order of these lambdas
  let symbols := ((checked.expressions.flatMap atomsS).filter ("lambda!".isPrefixOf ·)).eraseDups
  let ordered : List (Sexp × Nat) := (symbols.zip qls).filterMap fun (v, l) =>
    (lams.findIdx? (sameLambda ·.1 (inBodies l))).map (.atom v, ·)
  let stepped := if qls.isEmpty then [] else checked.steppedLambdas.map inBodies
  let ofQuery : List (Sexp × Sexp) := if qls.isEmpty then [] else applied.filterMap fun (c, e) =>
    match c with
    | .expr (_ :: v :: _) =>
      let insts := nested.filterMap fun (_, c, e) => match c with
        | .expr (_ :: v' :: as) => if v' == v then some (as, e) else none
        | _ => none
      if calls.any (·.1 == v) || nested.any (·.1 == v) then none else
        (queryCall lams applied insts (ordered.lookup v) (fun l => stepped.any (sameLambda · l)) c e).map (v, ·)
    | _ => none
  let known := definedCalls (fun known => (nested.flatMap fun (v, c, e) => match v with
      | .atom a => ((nestedDefs lams known c e).lookup a).toList.map (v, ·)
      | _ => []) ++
    if ofQuery.isEmpty then [] else applied.flatMap fun (c, e) =>
      ((nestedDefs lams known c e).map fun (a, d) => (Sexp.atom a, d)).filter fun (v, _) =>
        !nested.any (·.1 == v)) (nested.length + applied.length) (calls ++ ofQuery)
  let added := known.filter fun (v, _) =>
    !nested.any (·.1 == v) && !calls.any (·.1 == v) && !ofQuery.any (·.1 == v)
  let known' := known.filter fun (v, _) => !ofQuery.any (·.1 == v)
  let defined := defined.map (·.filterMap fun (v, m) => match m with
      | .expr [.atom h, _, _] => if h == nestedIn then (known.lookup v).map (v, ·) else some (v, m)
      | _ => some (v, m))
  -- the lambdas capture parameters of the lambdas around them, which nothing else may declare
  let names : Std.HashSet String := Std.HashSet.ofList
    ((declarations checked ++ checked.templateScript).flatMap fun c => (declaredNames c).getD [])
  let params := (lams.flatMap (·.2)).foldl (init := []) fun acc (x, s) =>
    if names.contains x || acc.any (·.1 == x) then acc else acc ++ [(x, s)]
  -- the lambdas that nothing applies, applied to symbols of their own by the function that applies
  -- those of the same type (`Checked.appliers`), or of the same parameters
  let unapplied : List (Sexp × List (String × Sexp)) := known'.filterMap fun (v, c) => do
    if applied.any fun (c, _) => match c with | .expr (_ :: v' :: _) => v' == v | _ => false then failure
    let call : List Sexp := match c with | .expr es => es | c => [c]
    let .atom g :: us := call | none
    let ((l, caps), _) ← lams.zipIdx.find? fun (_, i) => s!"inox.lam.{i}" == g
    let .expr [_, .expr bs, b] := l | none
    let own : List (String × Sexp) := bs.filterMap fun | .expr [.atom x, s] => some (x, s) | _ => none
    let ds : List Sexp := (applied.filterMap fun (c, _) => match c with
      | .expr (d :: _ :: args) => if args.map (match · with | .atom x => sorts x | _ => none) ==
          own.map (some ·.2) then some d else none
      | _ => none).eraseDups
    -- the function of the type of the lambda, where the certificate has it, as sorts are of several types
    let d ← match (match v with | .atom x => checked.appliers.lookup x | _ => none) with
      | some d => if names.contains d then some (.atom d) else none
      | none => match ds with | [d] => some d | _ => none
    let args : List (String × Sexp) := own.zipIdx.map fun (p, i) => (s!"inox.arg.{text v}.{i}", p.2)
    let (b, _) ← (liftLambdas (caps.filter (fun p => !own.any (·.1 == p.1)) ++ own) [] b).run lams
    let σ : List (String × Sexp) := (caps.map (·.1)).zip us ++ (own.map (·.1)).zip (args.map (Sexp.atom ·.1))
    let e : Sexp := substitute (Std.HashMap.ofList σ) [] b
    pure (Sexp.expr [.atom "=", .expr (d :: v :: args.map (Sexp.atom ·.1)), e], args)
  let checked : Checked := { checked with lambdaSources := checked.lambdaSources ++ unapplied.map Prod.fst }
  -- the equations of the lambdas with the lambdas of their bodies as these calls, and those whose
  -- bodies have lambdas that are constants of the query with these constants too
  let lifted : Sexp → Sexp := fun
    | .expr [.atom "=", c, e] =>
      .expr [.atom "=", c, substitute (Std.HashMap.ofList (nestedDefs lams known c e)) [] e]
    | s => s
  some { checked with
    lambdaDecls := decls
    expressions := exprs
    templateScript := checked.templateScript ++
      (params ++ unapplied.flatMap Prod.snd).map fun (x, s) =>
        Sexp.expr [.atom "declare-fun", .atom x, .expr [], s]
    liftSources := checked.lambdaSources.flatMap fun
      | .expr [.atom "=", c, _] => liftEquations lams known' c
      | _ => []
    lambdaSources := (checked.lambdaSources.filterMap fun
      | .expr [.atom "=", c, e] => (separated applied sorts c e)
      | _ => none) ++ checked.lambdaSources.map lifted ++ checked.lambdaSources.filter fun
      | s@(.expr [.atom "=", c, e]) => !(lifted s == s) && (nestedDefs lams known c e).all fun (a, _) =>
        !nested.any (·.1 == .atom a) && !calls.any (·.1 == .atom a)
      | _ => false
    defined := match defined with
      | d :: ds => (added ++ d) :: ds
      | [] => [] }

/-- The constant of the script that a fact says to equal `d`, as the solver has one for the value of a let. -/
def constOf (script : List Sexp) (d : Sexp) : Option Sexp :=
  script.findSome? fun
    | .expr [.atom "assert", .expr [.atom "=>", _, .expr [.atom "=", .atom c, e]]] =>
      if e == d then some (.atom c) else none
    | _ => none

/-- The lambda `l` of a constraint under its lets, with the constants of the script (`constOf`) in the places of the
variables of these, as the bodies of the certificate have them where the solver has these constants. -/
def letsConsts (script : List Sexp) : Nat → Sexp → Sexp
  | n + 1, .expr [.atom "let", .expr [.expr [.atom x, d]], l] => match constOf script d with
    | some c => letsConsts script n (substitute (Std.HashMap.ofList [(x, c)]) [] l)
    | none => .expr [.atom "let", .expr [.expr [.atom x, d]], letsConsts script n l]
  | _, l => l

/-- The definitions of the values of the lambdas that the instances of the bodies of functions make
(`Inox.lambdaIn`), and of those that their applications give (`Inox.nestedIn`), each the call of the
function that lifts the lambda in the defining equations (`liftSourcesL`), at the values of what it
captures, with the declarations of these functions. The lambdas of the query have no definition, but
those that their applications give have one. A lambda that the equations don't lift has no
definition. -/
def liftDefined (checked : Checked) : Checked :=
  let special : Sexp × Sexp → Bool := fun (_, m) => match m with
    | .expr (.atom h :: _) => h == lambdaIn || h == nestedIn
    | _ => false
  -- the lambdas of the constraints are only of interest where an application has one, or is one
  let inner := checked.lambdaSources.any fun
    | .expr [.atom "=", _, e] => (atomsS e).any ("lambda!".isPrefixOf ·)
    | _ => false
  let qls := if checked.lambdaSources.length ≤ 1 && !inner then [] else checked.queryLambdas
  let qls := qls ++ (qls.map (letsConsts checked.script 1000)).filter fun l => !qls.contains l
  -- a constraint without lambdas may have some once Inox evaluates its calls
  let stepped := if checked.lambdaSources.length ≤ 1 then [] else checked.steppedLambdas
  if qls.isEmpty && stepped.isEmpty && !checked.defined.any (·.any special) &&
      !checked.expressions.any hasLambda then
    checked else
  let lift (qls : List Sexp) := if qls.isEmpty then none else liftDefinedWith checked qls
  let read := qls ++ stepped
  let qls := read ++ if read.isEmpty then [] else checked.reducedLambdas
  -- a lambda of a constraint that Inox simplifies may mention symbols that the script doesn't have
  let known (_ : Unit) := qls.filter fun l => (liftDefinedWith checked [l]).isSome
  match (((lift qls).orElse fun _ => if checked.reducedLambdas.isEmpty then none else lift read).orElse fun _ =>
      lift (known ())).orElse fun _ => liftDefinedWith checked [] with
  | some c => c
  | none => { checked with defined := checked.defined.map (·.filter (!special ·)) }

/-- The points where `e` compares the applications of two function values `f` and `g`, in equalities
`(= (d f xs) (d g xs))`, each with the function `d` that applies them. -/
partial def comparedPoints : Sexp → List (Sexp × Sexp × Sexp × List Sexp)
  | .expr [.atom "=", .expr (.atom d :: f :: xs), .expr (.atom d' :: g :: ys)] =>
    if d == d' && xs == ys && !xs.isEmpty then [(.atom d, f, g, xs)] else []
  | .expr es => es.flatMap comparedPoints
  | _ => []

/-- The symbols that the script declares, each with its position, from 1. -/
def scriptOrder (checked : Checked) : List (String × Nat) :=
  (checked.script.filterMap fun
    | .expr (.atom "declare-fun" :: .atom x :: _) | .expr (.atom "declare-const" :: .atom x :: _) => some x
    | _ => none).zipIdx 1

/-- The position of the last of the symbols of `order` that the point `xs` mentions, 0 if it has none. -/
def pointOrder (order : List (String × Nat)) (xs : List Sexp) : Nat :=
  order.foldl (fun n (x, i) => if xs.any (mentionsAtomS x) then max n i else n) 0

/-- The points of `ps`, each of the two function values that are compared there with its position
(`pointOrder`), at which a lambda that the script declares at the position `n` compares a function value with
`l`, where it compares its parameters with `ls`: the points where two of `ls` are compared, or, where `l` is
compared with none of the others, those where it is with any. For each two function values, these are the points
without symbols, which the solver takes from a model where the two differ, or, where there are none, those of
the symbols declared before the lambda, such as the argument where the two differ. -/
def pointsBefore {α β : Type} [BEq α] [BEq β] (ps : List (α × α × β × Nat)) (n : Nat) (ls : List α) (l : α) :
    List β :=
  let ps := ps.filter fun (f, g, _, i) => (f == l || g == l) && i ≤ n
  let qs := ps.filter fun (f, g, _, _) => ls.contains f && ls.contains g
  let ps := if qs.isEmpty then ps else qs
  (ps.filterMap fun (f, g, xs, i) =>
    if i != 0 && ps.any (fun (f', g', _, j) => j == 0 && (f == f' && g == g' || f == g' && g == f')) then none else
    some xs).eraseDups

/-- What `e` compares the parameters `ps` with. -/
def comparedWith (ps : List Sexp) : Nat → Sexp → List Sexp
  | 0, _ => []
  | n + 1, .expr es => (match es with
    | [.atom "=", a, b] => if ps.contains a then [b] else if ps.contains b then [a] else []
    | _ => []) ++ es.flatMap (comparedWith ps n)
  | _, _ => []

/-- The equalities of the parameters `ps` with lambdas in `e`, each as `at?` has it. -/
def withPoints (at? : Sexp → Sexp → Option Sexp) (ps : List Sexp) : Nat → Sexp → Sexp
  | 0, e => e
  | _ + 1, e@(.expr [.atom "=", a, b]) =>
    if ps.contains a then (at? a b).getD e else if ps.contains b then (at? b a).getD e else e
  | n + 1, .expr es => .expr (es.map (withPoints at? ps n))
  | _, e => e

/-- The equations of the applications of the lambdas, where the lambdas that the solver makes to tell
functions that take functions apart compare the applications of their parameters rather than these. The body
of a lambda can't compare functions by their values, and the solver's compares its parameters with other
function values `l`: here it compares the applications of the two, at the points of `pointsBefore` where the
instances compare the applications of `l`. Where there are none, a parameter is equal to any lambda. The input
has the same lambdas (`Inox.Joined.madeLams`), and nothing relies on this: the link compares the two. -/
def pointCompares (checked : Checked) : Checked :=
  if !checked.applied.any (·.1 == "Witness") then checked else
  let lams : List Sexp := checked.applied.flatMap fun (k, cs) => if k != "SameLambda" then [] else
    cs.filterMap fun
      | .expr [_, _, .expr [.atom "=", l, _]] => some l
      | _ => none
  let order := scriptOrder checked
  let pts := (checked.expressions.flatMap comparedPoints).eraseDups.map fun (d, f, g, as) =>
    (f, g, (d, as), pointOrder order as)
  let at? (n : Nat) (ls : List Sexp) (x l : Sexp) : Option Sexp :=
    let es := (pointsBefore pts n ls l).filterMap fun (d, as) =>
      if !lams.contains l then some (.expr [.atom "=", .expr (d :: x :: as), .expr (d :: l :: as)]) else
      checked.lambdaSources.findSome? fun
        | .expr [.atom "=", .expr (d' :: l' :: ys), b] =>
          if d' == d && l' == l && ys.length == as.length then
            let σ := (ys.zip as).filterMap fun | (.atom y, a) => some (y, a) | _ => none
            some (.expr [.atom "=", .expr (d :: x :: as), substitute (Std.HashMap.ofList σ) [] b])
          else none
        | _ => none
    match es with
    | [] => if lams.contains l then some (.atom "true") else none
    | [e] => some e
    | es => some (.expr (.atom "and" :: es))
  { checked with lambdaSources := checked.lambdaSources.map fun
      | .expr [.atom "=", .expr (d :: l :: ys), b] =>
        let n := ((order.find? fun (x, _) => l == .atom x).map (·.2)).getD 0
        .expr [.atom "=", .expr (d :: l :: ys), withPoints (at? n (comparedWith ys 1000 b)) ys 1000 b]
      | e => e }

/-- The source expressions and the definitions of the local symbols of the instances, as Logos
reads them, without the definitions of the symbols that nothing declares, which no clause
mentions, if it can read them with the other clauses; failing that, the definitions alone, or the
source expressions alone; and failing that, neither. -/
def usableDefinitions (checked : Checked) : Checked :=
  let names : Std.HashSet String := Std.HashSet.ofList
    ((declarations checked).flatMap fun c => (declaredNames c).getD [])
  let checked := liftDefined (pointCompares checked)
  let checked := { checked with defined := checked.defined.map (·.filter fun (v, _) =>
    match v with
    | .atom n => names.contains n
    | _ => true) }
  match parseProof (clauseText checked) with
  | .ok _ => checked
  | .error _ =>
  -- a constant that only lambdas capture, as that of an instance of a quantifier, is declared by the templates' script alone,
  -- but not the variable of a let of a function, which stands for a symbol of its instances
  let lets := (checked.sources ++ checked.lambdaSources).flatMap letNames
  let own : Std.HashSet String := Std.HashSet.ofList (checked.lambdaDecls.flatMap fun c => (declaredNames c).getD [])
  let captured := checked.templateScript.filter fun c => match declaredNames c with
    | some [x] => !names.contains x && !own.contains x && !lets.contains x && checked.defined.any (·.any fun (_, m) => mentionsAtomS x m)
    | _ => false
  let more := { checked with lambdaDecls := checked.lambdaDecls ++ captured }
  match if captured.isEmpty then none else some (parseProof (clauseText more)) with
  | some (.ok _) => more
  | _ =>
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
    else if k == "Instance" && steps.any (fun st => match st with
      | .defineGuarded .. => st.clauses == [t]
      | _ => false) then none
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

/-- The term `t` mentions none of the constants of the steps `sts`. -/
def mentionsNone (sts : List Step) (t : Term) : Bool :=
  let names := addClauseNames {} [t]
  sts.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, _) => !names.contains s
    | none => true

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

/-- The declarations of the clauses, then those of the templates' script that declare other
names, as the equations are read (`equationText`). -/
def allDeclarations (checked : Checked) : List Sexp :=
  let decls := declarations checked
  let names : Std.HashSet String :=
    Std.HashSet.ofList (decls.flatMap fun c => (declaredNames c).getD [])
  decls ++ checked.templateScript.filter fun c => match declaredNames c with
    | some ns => !ns.isEmpty && ns.all (!names.contains ·)
    | none => false

/-- The equalities with themselves of the symbols `ss` of the session, as Logos reads them after
the declarations of the certificate, each with its symbol; none where Logos doesn't read one. -/
def namedTerms (checked : Checked) (ss : List String) : List (String × Term) :=
  let probes := ss.zipIdx.map fun (x, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.witness.{i}", .expr [.atom "=", .atom x, .atom x]]
  match parseProof ("\n".intercalate ((allDeclarations checked ++ probes).map text) ++ "\n") with
  | .ok (terms, _) => if terms.length != ss.length then [] else ss.zip terms
  | .error _ => []

/-- The equalities with themselves of the constants that are variables of the query although no
clause of `r` mentions them, which the link with the input chooses: the counterexamples of
quantifiers, such as the code of a function value that only the facts apply, and the variables of
the input (`FnHints.named`), such as one that only a lambda captures. They hold in every model, so
nothing relies on this choice. The constants that the steps of `r` define are none of them, nor are
those of types that may have function values, which the bridge doesn't compare. -/
def namedVars (checked : Checked) (fns : FnHints) (r : TermSteps) : List Term :=
  let baseNames := addClauseNames {} r.base
  let eqs := (r.skolems.map fun (_, k, _, _) => Term.Apply (.Apply (.UOp .eq) k) k) ++
    (if fns.named.isEmpty then [] else (namedTerms checked fns.named).map (·.2))
  eqs.eraseDups.filter fun
    | .Apply (.Apply (.UOp .eq) k) _ => match asConst (__eo_to_smt k) with
      | some (s, T) => !baseNames.contains s && mentionsNone r.fresh k &&
        match fns.vars.lookup s with
        | some A => fns.apps.any fun p => beqFnTy A p.2
        | none => match T with
          | .Int | .Bool | .Real | .BitVec _ | .Seq .Char => true
          | .Datatype _ _ | .Set _ | .Map _ _ => fns.fields.isEmpty
          | _ => false
      | none => false
    | _ => false

/-- The constants that the steps `sts` define as another constant, where a guard holds or always, each with
the other: the solver names a lambda without variables from outside it so, by its representative. -/
def constDefs (sts : List Step) : List (Term × Term) :=
  sts.filterMap fun
    | .define c x | .defineGuarded c _ x | .defineGuardedR c _ x =>
      if (asConst (__eo_to_smt x)).isSome then some (c, x) else none
    | _ => none

/-- The clauses `(or true (= l l))` of the variables `l` of the lambdas of `r` that no base clause mentions
and no step defines: those of the lambdas that the solver makes, which the link gives the values of
their bodies where the input has them (`Inox.Joined.InputRead.addMade`), and those in the bodies of
lambdas (`FnHints.inner`), or the constants that the steps define these as (`constDefs`). A lambda without
captures that the steps define as a function without parameters, which lifts it (`TermSteps.lifts`), has the
clause of this function: the solver may apply a part of the body of a lambda of the input as a lambda of its
own, which the input doesn't have. So does one that captures constants alone, for the call of the function at these.
They hold in every model. -/
def madeClauses (checked : Checked) (fns : FnHints) (r : TermSteps) : List Term :=
  let baseNames := addClauseNames {} r.base
  let defs := constDefs r.fresh
  let inner := if fns.inner.isEmpty then [] else (namedTerms checked fns.inner).filterMap fun
    | (_, .Apply (.Apply (.UOp .eq) l) _) => some ((defs.lookup l).getD l)
    | _ => none
  let vars := (r.lambdas.filterMap (·.args.head?) ++ inner).filter fun l => match asConst (__eo_to_smt l) with
    | some (s, _) => !baseNames.contains s && mentionsNone r.fresh l
    | none => false
  -- the functions without parameters that the steps define lambdas that the solver applies as
  let closed := (r.lambdas.filterMap (·.args.head?)).filterMap fun l => (defs.lookup l).filter fun c =>
    match asConst (__eo_to_smt c) with
    | some (s, _) => !baseNames.contains s && mentionsNone r.fresh c && !r.lambdas.any (·.args.head? == some c)
    | none => false
  let closed := if closed.isEmpty then [] else
    let fs := (liftedEquations checked).filterMap fun e => match e.term with
      | .Apply (.Apply (.UOp .eq) c) _ => some c
      | _ => none
    closed.filter fs.contains
  -- the calls of such functions at constants that no step defines
  let applied := r.lambdas.filterMap (·.args.head?)
  let calls := if applied.isEmpty then [] else r.fresh.filterMap fun
    | .define c t | .defineGuarded c _ t | .defineGuardedR c _ t => match t with
      | .Apply _ _ => if applied.contains c && ((callArgs t).any fun as => as.all fun a =>
          (asConst (__eo_to_smt a)).isSome && mentionsNone r.fresh a) then some t else none
      | _ => none
    | _ => none
  (vars ++ closed ++ calls).eraseDups.map fun l =>
    .Apply (.Apply (.UOp .or) (.Boolean true))
      (.Apply (.Apply (.UOp .or) (Extend.mkEq l l)) (.Boolean false))

/-- Whether the bridge compares the constant `w` with itself: it is no function value of `fns`, or
one of a type whose function values a function of the script applies. -/
def compared (fns : FnHints) (w : Term) : Bool :=
  match (asConst (__eo_to_smt w)).bind fun (n, _) => fns.vars.lookup n with
  | some A => fns.apps.any fun p => beqFnTy A p.2
  | none => true

/-- `t`, where `c` holds, marked as `markAssumes` marks assumptions. -/
def markWith (c t : Term) : Term :=
  .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) c) (.Boolean false))) t) t

/-- The clause `c`, or, where it is the call of a function of one parameter on a constant that isn't
`compared`, such as the typing of an argument of a witness, `true` where `c` holds, marked as
`markAssumes` marks assumptions. -/
def assumeTyping (fns : FnHints) (c : Term) : Term :=
  match c with
  | .Apply (.UConst _ _) w@(.UConst _ _) =>
    if compared fns w then c else markWith c (.Boolean true)
  | _ => c

/-- The call in the term of a function of one parameter on `w`, such as that of the typing symbol of
the type of `w`. -/
def typingOf (w : Term) : Term → Option Term
  | .Apply f a =>
    if a == w && (asConst (__eo_to_smt f)).isSome then some (.Apply f a)
    else (typingOf w f).or (typingOf w a)
  | _ => none

/-- The element `e` and the rest `r` that a fact `(=> b (= s (set.union (set.insert e empty) r)))`
of the typing of the set `s` takes out of it, with `s` and the empty set. -/
def splitOf : Term → Option (Term × Term × Term × Term)
  | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) s)
      (.Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) e) empty)) r)) =>
    some (e, r, s, empty)
  | _ => none

/-- `true` where the set `s` is empty or made of the element `e` and the rest `r`: the unfolded typing
of a set, as the source expressions assume it, but for the typings of the element and of the rest. -/
def assumeSplit : Term × Term × Term × Term → Term := fun (e, r, s, empty) =>
  let union := .Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) e) empty)) r
  markWith (.Apply (.Apply (.Apply (.UOp .ite) (Extend.mkEq s empty)) (.Boolean true))
    (markWith (Extend.mkEq s union) (.Boolean true))) (.Boolean true)

/-- The source expressions among the clauses `terms` of the second parse, which come last. -/
def expressionTerms (checked : Checked) (terms : List Term) : List Term :=
  terms.drop (checked.query.length + ((checked.applied.map fun (_, cs) => cs.length).sum) +
    checked.complete.length + (checked.defined.map List.length).sum)

/-- The typing `T` that the term `t` calls on the rest of the set `s` without one of its elements:
the one that Logos chooses of it, `(T (set.minus s (set.singleton (set.choose s))))`, or the
rest `r` of a split `(s, r)` of `rs` that the facts state (`splitsOf`), if it calls one. -/
def restTyping (rs : List (Term × Term)) (s : Term) : Term → Option Term
  | .Apply T@(.UConst _ _) a =>
    let isRest : Bool := rs.contains (s, a) || match a with
      | .Apply (.Apply (.UOp .set_minus) s') (.Apply (.UOp .set_singleton) (.Apply (.UOp .set_choose) s'')) =>
        s' == s && s'' == s
      | _ => false
    if isRest then some T else restTyping rs s a
  | .Apply f a => restTyping rs s f <|> restTyping rs s a
  | _ => none

/-- `t` with each typing of a set `s` that is unfolded at the element that Logos chooses of it and
at the others, `(ite (= s empty) true b)` where `b` calls a typing `T` on the rest
(`restTyping`, with the splits `rs`), folded back into the call `(T s)`: the source has no expression for the choice of
an element, and the typing of a set holds of it where it holds of its rest. Nothing relies on the
folded typing being that of the set: the base clauses are whatever the link with the input reads
(`Joined.linkCheck`), and the facts hold of the steps that define the element and the rest
(`setSplit`), where the checks cover them. -/
def foldSetTypings (rs : List (Term × Term)) : Term → Term
  | .Apply f a =>
    let folded : Option Term := match f with
      | .Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .eq) s) _)) (.Boolean true) =>
        (restTyping rs s a).map (.Apply · s)
      | _ => none
    folded.getD (.Apply (foldSetTypings rs f) (foldSetTypings rs a))
  | t => t

/-- The literals that the steps define as what the typing of the reads of a set asks, at the elements that
the certificate reads from it: `(and (=> read typed) rest)`, where `read` says that the element is a member. -/
def readTypings (fresh : List Step) : List Term :=
  let rec reads : Term → Bool
    | .UOp .set_member => true
    | .Apply f a => reads f || reads a
    | _ => false
  fresh.filterMap fun
    | .defineGuarded c _ (.Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .imp) read) _)) _) =>
      if reads read then some c else none
    | _ => none

/-- `t` without the literals `rs` (`readTypings`) next to the call of a typing symbol: a set of the type
has elements of their type, so that they say no more than the call, which the source has. Nothing relies
on this, as in `foldSetTypings`. -/
def dropReads (rs : List Term) : Term → Term
  | .Apply (.Apply (.UOp .and) c) b =>
    let c' := dropReads rs c
    let b' := dropReads rs b
    match c', b' with
    | .Apply (.UConst _ _) _, .Apply (.Apply (.UOp .and) r) b'' =>
      if rs.contains r then .Apply (.Apply (.UOp .and) c') b'' else .Apply (.Apply (.UOp .and) c') b'
    | _, _ => .Apply (.Apply (.UOp .and) c') b'
  | .Apply f a => .Apply (dropReads rs f) (dropReads rs a)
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

/-- The definitions `(= v m)` of `defs` of constants `v`, by the numbers of these. -/
def defTable (defs : List Term) : Std.HashMap Nat (List (Term × Term)) :=
  defs.foldr (init := {}) fun d m => match d with
    | .Apply (.Apply (.UOp .eq) v@(.UConst i _)) u => m.insert i ((v, u) :: m.getD i [])
    | _ => m

/-- `t` with the definitions of `m` in place of the constants that they define. -/
def replaceDefs (m : Std.HashMap Nat (List (Term × Term))) (t : Term) : Term :=
  match t with
  | .UConst i _ => (((m[i]?).getD []).lookup t).getD t
  | .Apply f a => .Apply (replaceDefs m f) (replaceDefs m a)
  | t => t

/-- `t` with the definitions of `defs` (`defTable`) in place, `n` times: in what they put too. -/
def closeDefs (defs : Std.HashMap Nat (List (Term × Term))) (n : Nat) (t : Term) : Term :=
  (List.range n).foldl (fun t _ => replaceDefs defs t) t

/-- The local symbols that the clauses `(=> g (= c u))` of the counterexamples of quantifiers
define, with their definitions, each with the place of its rule among the counterexample rules. -/
def cxDefsAt (applied : List (String × Nat)) (terms : List Term) :
    List (Nat × Term × Term × Term) :=
  let rec go : Nat → List (String × Nat) → List Term → List (Nat × Term × Term × Term)
    | _, [], _ => []
    | i, (k, n) :: rest, ts =>
      if k == "Counterexample" then
        ((ts.take n).filterMap fun t => match t with
          -- the split of a set that the typing of the counterexample unfolds, `(=> g (= c
          -- (set.union (set.insert e empty) r)))`, says what its element and its rest are where it
          -- is not empty, not what `c` is: `c` stays the counterexample
          | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) _)
              (.Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) _) _)) _)) => none
          | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c) u) =>
            if (asConst (__eo_to_smt c)).isSome then some (i, c, u, g) else none
          | _ => none) ++ go (i + 1) rest (ts.drop n)
      else go i rest (ts.drop n)
  go 0 applied terms

/-- The local symbols that the clauses `(=> g (= c u))` of the counterexamples of quantifiers
define, with their definitions. -/
def cxDefs (applied : List (String × Nat)) (terms : List Term) : List (Term × Term × Term) :=
  (cxDefsAt applied terms).map (·.2)

/-- The constants that a term mentions as values, not applied to arguments. -/
def valueConsts (acc : List Term) : Term → List Term
  | t@(.UConst _ _) => if acc.contains t then acc else acc ++ [t]
  | .Apply f a =>
    let acc := match f with
      | .Apply _ _ => valueConsts acc f
      | _ => acc
    valueConsts acc a
  | _ => acc

/-- How deep the quantifiers of `t` are nested. -/
def skolemDepth : Term → Nat
  | .Apply (.Apply (.UOp .forall) _) b => skolemDepth b + 1
  | .Apply (.Apply (.UOp .exists) _) b => skolemDepth b + 1
  | .Apply f a => max (skolemDepth f) (skolemDepth a)
  | _ => 0

/-- The quantifier of one variable of which `ψ` is the instance at its constant `k`: `ψ` with a
variable of the sort of `k` in its place. -/
def abstractConst (k ψ : Term) : Term :=
  match k with
  | .UConst _ T =>
    -- a name for each depth of the quantifiers: those of other counterexamples may be in `ψ`, and
    -- the quantifiers of two counterexamples whose instances are the same but for them are the same
    let x := Term.Var (.String (SmtEval.native_string_lit s!"skolem!x{skolemDepth ψ}")) T
    Term.Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons x) .__eo_List_nil))
      (replaceAll [(k, x)] ψ)
  | _ => ψ

/-- The term of the reals whose values are the rational numbers (`Inox.Rules.ratAt`), at `t`. -/
def ratTerm (t : Term) : Term :=
  let floor (t : Term) : Term := .Apply (.UOp .to_real) (.Apply (.UOp .to_int) t)
  let div (a b : Term) : Term := .Apply (.Apply (.UOp .qdiv_total) a) b
  div (floor t) (floor (div (.Rational (SmtEval.native_mk_rational 1 1)) (.Apply (.Apply (.UOp .neg) t) (floor t))))

/-- The term of the sort `T` whose values are those that Inox has (`Inox.Rules.valAt`), at `t`. -/
def valTerm (T t : Term) : Term :=
  .Apply (.Var (.String Inox.Rules.valName) (.Apply (.Apply .FunType T) T)) t

/-- The term of the values of Inox of the sort `T`, at `t`, where the sort has others: `ratTerm` for the reals, and
`valTerm` for the sorts with reals inside. -/
def inoxTerm (T t : Term) : Option Term :=
  let S := __eo_to_smt_type T
  if S = .Real then some (ratTerm t) else if Inox.Bridge.smtNoReal S then none else some (valTerm T t)

/-- `t` with its quantifiers of one variable as ones over the values of Inox: at `inoxTerm` of their variable. -/
def ratQuants (t : Term) : Term :=
  match t with
  | .Apply (.Apply (.UOp .forall) xs@(.Apply (.Apply .__eo_List_cons x@(.Var _ T)) .__eo_List_nil)) b =>
    let b := ratQuants b
    .Apply (.Apply (.UOp .forall) xs) (match inoxTerm T x with
      | some u => replaceAll [(x, u)] b
      | none => b)
  | .Apply f a => .Apply (ratQuants f) (ratQuants a)
  | t => t

/-- For each counterexample `k` of a quantifier `q` with the instance `ψ`, of `cs`, the steps that choose it as
a value of Inox: a counterexample that a sort with reals has may have irrational numbers, where Inox has rational
numbers only. So the steps choose a value `y` at whose value of Inox (`inoxTerm`) the instance fails, and define `k`
as this one. The quantifiers of the others, which `ψ` may have and which may mention `k`, are read so too. -/
def rationalSteps (cs : List (Term × Term × Term × Term)) : List (Term × List Step) :=
  -- the constant that is chosen for `k`, and the term that `k` is then
  let pick (k : Term) : Term × Option Term := match k with
    | .UConst i T =>
      let y := Term.UConst (1000000000 + i) T
      match inoxTerm T y with
      | some u => (y, some u)
      | none => (k, none)
    | k => (k, none)
  let σ := cs.filterMap fun (_, k, _, _) => (pick k).2.map (k, ·)
  if σ.isEmpty then [] else
  cs.map fun (_, k, _, ψ) =>
    let ψ := ratQuants (replaceAll σ ψ)
    let (y, u) := pick k
    (k, .skolem y (abstractConst y ψ) ψ :: (u.map (Step.define k ·)).toList)

/-- The steps `sts` with those of `cs` (`rationalSteps`) in the places of the counterexamples. -/
def withRationals (cs : List (Term × List Step)) (sts : List Step) : List Step :=
  if cs.isEmpty then sts else sts.flatMap fun
    | st@(.skolem k _ _) => (cs.lookup k).getD [st]
    | st => [st]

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
defines, or one whose number is `known`, and the quantifier of which `ψ` is the instance at `k` is one (`skolemB`). -/
def statedCounterexample (names : Std.HashSet SmtEval.native_String) (fresh : List Step) (n : Nat)
    (u : Term) (known : Nat → Bool := fun _ => false) : Option (Term × Term) :=
  let ψ := Instantiate.unguard u
  let cs := valueConsts [] ψ
  match cs.find? (constNumber · == some n) with
  | some k =>
    let others := cs.all fun k' => k' == k || match asConst (__eo_to_smt k') with
      | some (s, _) => names.contains s || fresh.any (·.const == k') ||
          (constNumber k').any known
      | none => true
    if others && skolemB k (abstractConst k ψ) ψ then some (k, abstractConst k ψ) else none
  | none => none

/-- The numbers that the edges of `m` lead to from those of `todo`, with these, in at most `fuel`
steps. -/
def reachable (m : Std.HashMap Nat (List Nat)) :
    Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, i :: todo, seen =>
    if seen.contains i then reachable m fuel todo seen
    else reachable m fuel (m.getD i [] ++ todo) (seen.insert i)

/-- A step that makes a constant a counterexample, which waits for its place: the symbol `c` that is
defined as the instance at the counterexample, the step, and the names of its clauses. -/
structure PendingSkolem where
  c : Term
  step : Step
  names : ConstNames

/-- For each constant, by its number, one more than the place of the last of the steps that
introduces it. -/
def lastPlaces (sts : List Step) : Std.HashMap Nat Nat :=
  sts.zipIdx.foldl (fun m (st, n) => match constNumber st.const with
    | some i => m.insert i (n + 1)
    | none => m) {}

/-- The clauses of `p` mention no constant that one of the steps `sts` introduces, which are those
from the place `n` on, where `last` is `lastPlaces`. -/
def PendingSkolem.ready (p : PendingSkolem) (last : Std.HashMap Nat Nat) (n : Nat)
    (sts : List Step) : Bool :=
  p.names.nums.toList.all (last.getD · 0 ≤ n) && (p.names.strs.isEmpty || sts.all fun st =>
    match symName st with
    | some s => !p.names.strs.contains s
    | none => true)

/-- The steps of `ps` that `ready` says can be placed, and that are fresh where `N` has the names of
what comes before, in turn, with these names and theirs, and the others. -/
def placeSkolems (ready : PendingSkolem → Bool) :
    ConstNames → List PendingSkolem → List Step × ConstNames × List PendingSkolem
  | N, [] => ([], N, [])
  | N, p :: ps =>
    if ready p && !N.has p.step && freshB p.step {} then
      let (placed, N, rest) := placeSkolems ready (N.addTerms p.step.clauses) ps
      (p.step :: placed, N, rest)
    else
      let (placed, N, rest) := placeSkolems ready N ps
      (placed, N, p :: rest)

/-- The steps `sts` with those of `ps`, where `N` has the names of what comes before them, and `n`
steps do: each as early as the steps before it introduce every symbol that its clause mentions, and
before the definition of `c` and the first step that mentions its constant. -/
def insertSkolems (last : Std.HashMap Nat Nat) :
    ConstNames → Nat → List PendingSkolem → List Step → List Step
  | N, _, ps, [] => (placeSkolems (fun _ => true) N ps).1
  | N, n, ps, st :: sts =>
    if ps.isEmpty then st :: sts else
    let (placed, N, rest) := placeSkolems (·.ready last n (st :: sts)) N ps
    let own := ConstNames.addTerms {} st.clauses
    placed ++ st :: insertSkolems last (N.addTerms st.clauses) (n + 1)
      (rest.filter fun p => !(st.const == p.c || own.has p.step)) sts

/-- The steps `fresh` with, for each counterexample `(c, k, q, ψ)` of a quantifier, a step that
makes the constant `k` a counterexample of the quantifier `q` of which `ψ` is the instance at `k`
(`statedCounterexample`), where it can be fresh (`insertSkolems`). Where the order of `fresh` has no
place for one, all the steps are ordered anew (`orderSteps`), which finds an order if there is one
(`Introduced.withSkolems_mem`). Nothing relies on this: the check decides it. -/
def withSkolems (base : List Term) (cs : List (Term × Term × Term × Term)) (fresh : List Step) :
    List Step :=
  if cs.isEmpty then fresh else
  let N := ConstNames.addTerms {} base
  let placed := insertSkolems (lastPlaces fresh) N 0 (cs.map fun (c, k, q, ψ) =>
    ⟨c, .skolem k q ψ, .addTerms {} (Step.skolem k q ψ).clauses⟩) fresh
  let left := (cs.map fun (_, k, q, ψ) => Step.skolem k q ψ).filter fun sk =>
    !placed.any (·.const == sk.const) && !N.has sk && freshB sk {}
  if left.isEmpty then placed else
  let all := orderSteps (placed ++ left)
  if orderedB N all then all else placed

/-- The variables of lambdas of the equations `lams` that the bodies of the lambdas of the variables
`cs` mention, other than `cs`, with those that the bodies of these mention, `n` deep. -/
def innerNamed (lams : List Equation) : Nat → List Term → List Term
  | 0, _ => []
  | n + 1, cs =>
    let more := (lams.flatMap fun e => match e.args.head?, e.term with
      | some c, .Apply (.Apply (.UOp .eq) _) rhs =>
        if cs.contains c then (constTerms [] rhs).filter fun d =>
          !cs.contains d && lams.any (·.args.head? == some d)
        else []
      | _, _ => []).eraseDups
    if more.isEmpty then [] else more ++ innerNamed lams n (cs ++ more)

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
  (lams.filterMap fun e => match e.args with
    | c :: _ =>
      if named c then none
      else lams.findSome? fun e' => match e'.args with
        | l :: _ =>
          if named l && replaceAll [(c, l)] e.term == e'.term then
            some (.Apply (.Apply (.UOp .eq) c) l)
          else none
        | [] => none
    | [] => none).eraseDups

/-- The definitions of the variables `c` of lambdas that neither the base clauses nor the equations
mention, and of what they capture: a fact `(=> (and b (= x y) …) (= c l))` compares `c` with the variable
`l` of a lambda that the base clauses mention, the same where what they capture is. An instance of a
quantifier at an arbitrary value has such a lambda, which the certificate declares and doesn't
define: `c` is `l` and `x` is `y`, where nothing mentions `x` either. As for `lambdaCopies`, nothing
relies on this. -/
def instanceCopies (base : List Term) (eqs lams : List Equation) (fresh : List Step)
    (facts : List Term) : List Term :=
  let names := addClauseNames {} base
  let taken := addClauseNames (addClauseNames names (eqs ++ lams |>.map (·.term))) (fresh.map (·.const))
  let isIn (names : Std.HashSet SmtEval.native_String) (c : Term) : Bool := match asConst (__eo_to_smt c) with
    | some (s, _) => names.contains s
    | none => true
  let rec conjs : Term → List Term
    | .Apply (.Apply (.UOp .and) a) b => conjs a ++ conjs b
    | t => [t]
  let mkEq (a b : Term) : Term := .Apply (.Apply (.UOp .eq) a) b
  (facts.foldl (fun (acc : List (Term × Term)) t => match t with
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c0@(.UConst _ _)) l0@(.UConst _ _)) =>
      let free (x : Term) : Bool := !isIn taken x && !acc.any (·.1 == x)
      let pick := if free c0 && isIn names l0 then some (c0, l0, false)
        else if free l0 && isIn names c0 then some (l0, c0, true) else none
      match pick with
      | some (c, l, sw) =>
        let caps := (conjs g).filterMap fun
          | .Apply (.Apply (.UOp .eq) x) y => some (if sw then (y, x) else (x, y))
          | _ => none
        if caps.all fun (x, y) => x == y || (match x with | .UConst _ _ => free x | _ => false) then
          acc ++ (caps.filter fun (x, y) => x != y).eraseDups ++ [(c, l)]
        else acc
      | none => acc
    | _ => acc) []).map fun (x, y) => mkEq x y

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

/-- The pairs of Boolean symbols that the facts say are the same, `(= c d)` or `(=> g (= c d))`. -/
def samePairs (facts : List Term) : List (Term × Term) :=
  (facts.flatMap fun t =>
    let e := match t with
      | .Apply (.Apply (.UOp .imp) _) e => e
      | e => e
    match e with
    | .Apply (.Apply (.UOp .eq) c@(.UConst _ _)) d@(.UConst _ _) => [(c, d)]
    | _ => []).eraseDups.filter fun (c, d) =>
      decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool) && decide (__smtx_typeof (__eo_to_smt d) = SmtType.Bool)

/-- The Boolean symbols that the facts `facts` of the rules of kind `Unreachable` say are false,
and those that they are defined from under a guard, through the guarded definitions of `fresh`, or
that the facts `same` say are the same (`samePairs`): the failures of the calls that cannot fail, and
of the calls of their bodies. -/
def unreachedSyms (fresh : List Step) (facts same : List Term) : List Term :=
  go (samePairs same) (fresh.length + 1) (falseSyms facts) (falseSyms facts)
where
  /-- `seen` with the symbols that those of `todo` are defined from, or the same as by `same`, `n` deep. -/
  go (same : List (Term × Term)) : Nat → List Term → List Term → List Term
    | 0, seen, _ => seen
    | n + 1, seen, todo =>
      if todo.isEmpty then seen else
      let next := ((todo.flatMap fun c => (same.filter (·.1 == c)).map Prod.snd ++ fresh.flatMap fun st => match st with
        | .defineGuarded c' _ rhs => if c' == c then constsOf rhs else []
        | _ => []).filter fun c => decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool)).eraseDups.filter
          fun c => !seen.contains c && fresh.all fun st => match st with
            | .defineGuarded _ _ _ => true
            | st => st.const != c
      go same n (seen ++ next) next

/-- The Boolean symbols `c` of the guarded definitions `(=> g (= c rhs))` of `fresh` that a fact
`(=> b (=> (not g) (not c)))` of `facts` says are false where the guard is: the value of a
conjunction whose first operand is false, such as that of `(and g rhs)` as the solver unfolds it. -/
def falseElses (fresh : List Step) (facts : List Term) : List Term :=
  let elses := facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) (.Apply (.UOp .not) g)) (.Apply (.UOp .not) c@(.UConst _ _))
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .imp) (.Apply (.UOp .not) g))
        (.Apply (.UOp .not) c@(.UConst _ _))) => some (c, g)
    | _ => none
  if elses.isEmpty then [] else fresh.filterMap fun st => match st with
    | .defineGuarded c g _ =>
      if elses.contains (c, g) && decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool) then some c
      else none
    | _ => none

/-- The Boolean symbols `c` of the guarded definitions `(=> g (= c rhs))` of `fresh` that a fact
`(=> c g)` of `facts` says are false where the guard is not: the failure of a selection on a path of
the body of an instance at a counterexample, which the instance defines as `(and g m)`. -/
def guardElses (fresh : List Step) (facts : List Term) : List Term :=
  let imps := facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) c@(.UConst _ _)) g => some (c, g)
    | _ => none
  if imps.isEmpty then [] else fresh.filterMap fun st => match st with
    | .defineGuarded c g _ =>
      if imps.contains (c, g) && decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool) then some c
      else none
    | _ => none

/-- The Boolean symbols `c` of the guarded definitions `(=> g (= c rhs))` of `fresh` that a fact
`(=> b (=> (not g) c))` of `facts` says are true where the guard is not: the value of a disjunction
whose first operand is true, such as that of the body of a quantifier whose element is not a
member, as the solver unfolds it. -/
def trueElses (fresh : List Step) (facts : List Term) : List Term :=
  let elses := facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .imp) (.Apply (.UOp .not) g))
        c@(.UConst _ _)) => some (c, g)
    | _ => none
  if elses.isEmpty then [] else fresh.filterMap fun st => match st with
    | .defineGuarded c g _ =>
      if elses.contains (c, g) && decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool) then some c
      else none
    | _ => none

/-- The steps `fresh` where the guarded definition `(=> g (= c rhs))` of a symbol `c` of `syms` is the
definition `(= c (or (not g) rhs))`, which makes `c` true where the guard is not, and the clauses of
these guarded definitions, which are then facts. -/
def orDefs (fresh : List Step) (syms : List Term) : List Step × List Term :=
  if syms.isEmpty then (fresh, []) else
  (fresh.map fun st => match st with
    | .defineGuarded c g rhs =>
      if syms.contains c then .define c (.Apply (.Apply (.UOp .or) (.Apply (.UOp .not) g)) rhs) else st
    | st => st,
   fresh.flatMap fun st => match st with
    | .defineGuarded c _ _ => if syms.contains c then st.clauses else []
    | _ => [])

/-- The Boolean symbols that the facts say are the same, `(= c d)` or `(=> g (= c d))`. -/
def sameSyms (facts : List Term) : List Term :=
  (samePairs facts).flatMap fun (c, d) => [c, d]

/-- The step of `strictDefs` in the place of `st`. -/
def strictStep (syms : List Term) (st : Step) : Step := match st with
  | .defineGuarded c g rhs => if syms.contains c then .define c (Extend.mkAnd g rhs) else st
  | st => st

/-- The steps `fresh` where the guarded definition `(=> g (= c rhs))` of a symbol `c` of `syms` is the
definition `(= c (and g rhs))`, which makes `c` false where the guard is, and the clauses of these guarded
definitions, which are then facts. -/
def strictDefs (fresh : List Step) (syms : List Term) : List Step × List Term :=
  (fresh.map (strictStep syms),
   fresh.flatMap fun st => match st with
    | .defineGuarded c _ _ => if syms.contains c then st.clauses else []
    | _ => [])

/-- The symbols `c` of the facts `(=> c d)` that no step of `fresh` and no definition of `defs` defines,
such as the failure of the assumption of a call where the solver never needed what it means. They may
be false: all that is known of them is what holds where they do. -/
def freeBlockers (fresh : List Step) (defs facts : List Term) : List Term :=
  let names := addClauseNames {} (fresh.map (·.const) ++ defs.filterMap fun d => match d with
    | .Apply (.Apply (.UOp .eq) v) _ => some v
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v) _) => some v
    | _ => none)
  facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) c@(.UConst _ _)) (.UConst _ _) =>
      if (addClauseNames {} [c]).toList.any names.contains then none else some c
    | _ => none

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

/-- The first of the values that `p` accepts, or the last one. -/
def firstOrLast {α : Type} (p : α → Bool) : List (Unit → α) → Option α
  | [] => none
  | [f] => some (f ())
  | f :: fs => let a := f (); if p a then some a else firstOrLast p fs

/-- The sets that facts of the typing of a set split where they aren't empty, `(=> b (= s (set.union
(set.insert e empty) r)))`, each with the element `e`, the rest `r` and `(set.insert e empty)`. -/
def splitsOf (facts : List Term) : List (Term × Term × Term × Term) :=
  facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) s)
        (.Apply (.Apply (.UOp .set_union) one@(.Apply (.Apply (.UOp .set_insert) e@(.UConst _ _)) _))
          r@(.UConst _ _))) => some (s, e, r, one)
    | _ => none

/-- The calls of functions of one parameter on `s` in `t`, such as that of the typing symbol of its type. -/
def callsOn (s : Term) : Term → List Term
  | t@(.Apply f a) => if a == s && f matches .UConst _ _ then [t] else callsOn s f ++ callsOn s a
  | _ => []

/-- The term holds of any values of its constants: a conjunction of `true` and of equalities of a
term with itself. -/
def trivialExpr : Term → Bool
  | .Boolean true => true
  | .Apply (.Apply (.UOp .and) a) b => trivialExpr a && trivialExpr b
  | .Apply (.Apply (.UOp .eq) a) b => a == b
  | _ => false

/-- `t` with the definitions of the steps `sts` in place, `n` times: those without a guard and those
under the guard `g`. -/
def stepsSubst (sts : List Step) (g : Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => stepsSubst sts g n (replaceAll (sts.filterMap fun st => match st with
      | .define c u => some (c, u)
      | .defineGuarded c g' u => if g' == g then some (c, u) else none
      | _ => none) t)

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
  -- the literals of quantifiers that the source expressions state the truth of (`Checked.truths`)
  -- are constants of the query, and so are the counterexamples of these quantifiers
  let truthLits := (expressionTerms checked terms).zipIdx.filterMap fun (e, i) => match e with
    | .Apply (.Apply (.UOp .imp) c) _ => if checked.truths.contains i then some c else none
    | _ => none
  let cxsAll := cxDefs counts ruleTerms
  let cxs := cxsAll.filter fun e => !truthLits.contains e.1
  -- the constants that the instances make, by their number, which is their place among the
  -- declarations
  let numbers : Std.HashMap String Nat := Std.HashMap.ofList
    (((declarations checked).filterMap fun d => match d with
      | .expr (.atom "declare-fun" :: .atom n :: _) | .expr (.atom "declare-const" :: .atom n :: _) => some n
      | _ => none).zipIdx.map fun (n, i) => (n, i + 1))
  let made := checked.made.map fun ms =>
    Std.HashSet.ofList (ms.filterMap fun m => numbers.get? (text m))
  -- the constants of its own that the solver defines by a source expression
  let own := ownDefs (Std.HashSet.ofList (fns.named.filterMap numbers.get?)) (expressionTerms checked terms)
    (terms.take nq ++ completeTerms)
  match ruleSteps counts ruleTerms made (truthLits.filterMap constNumber) own with
  | .error e => .error e
  | .ok (fresh0, facts, derived, cyclic) =>
    -- the failures that the facts say are false are false where their guards are, and so are the
    -- symbols that the facts say are
    let kinds := factKinds checked counts ruleTerms fresh0
    let ofKind := fun (k : String) => ((facts.zip kinds).filter (·.2.1 == k)).map (·.1)
    let unreachable := ofKind "Unreachable"
    let dispatched := ofKind "DispatchFailure"
    -- and so are those that are the failures of applications, as these fail only where a function runs
    let (fresh, strict0) := strictDefs fresh0
      (unreachedSyms fresh0 unreachable dispatched ++ falseElses fresh0 facts ++ sameSyms dispatched ++
        guardElses fresh0 facts)
    -- and those that the facts say are true where their guards are not, of the symbols that the
    -- instances at counterexamples make: those of the bodies of the quantifiers of the
    -- counterexamples, whose instances are stated with them in place
    let cxMade : Std.HashSet Nat := (made.zipIdx.filter fun (_, i) =>
      checked.counterexamples.contains i).foldl (fun s (m, _) => m.fold (·.insert ·) s) {}
    let (fresh, strictOr) := orDefs fresh ((trueElses fresh facts).filter fun c =>
      (constNumber c).any cxMade.contains)
    let strict := strict0 ++ strictOr
    let unreached := (falseSyms facts ++ unreachedSyms fresh0 unreachable dispatched).eraseDups
    -- the counterexamples of the quantifiers that the certificate states (`Checked.skolems`): that
    -- of a quantifier of one variable, and none for one of several; the source expressions have
    -- the instances at them in the place of the local symbols, so that a counterexample is only
    -- fresh where the source expressions are not base clauses
    let queryNames := addClauseNames {}
      (terms.take nq ++ completeTerms ++ rest.drop (nrules + nc + ndefs.sum))
    let statedSkolems := checked.skolems.map (·.filterMap fun k => numbers.get? (text k))
    -- the instance is read with the definitions of the local symbols of its body in place
    -- (`closeAll`, `closeDefs`), such as those of a short-circuit encoding of its body, whose
    -- symbols are only defined on their paths: the names of the certificate say what these are on
    -- every path, such as the whole disjunction for the symbol of its last disjunct. The symbols of values
    -- have the definitions of their clauses: a name may give that of a representative the value itself, where it is its own
    let isBool := fun (c : Term) => decide (__smtx_typeof (__eo_to_smt c) = .Bool)
    let cxsAt := cxDefsAt counts ruleTerms
    let meantCx (cxsAt : List (Nat × Term × Term × Term)) := cxsAt.map fun (i, c, u, g) =>
      if !isBool c || (cxsAt.find? fun e => e.1 == i && isBool e.2.1).any (·.2.1 == c) then (c, u, g) else
      let m := defs.findSome? fun d => match d with
        | .Apply (.Apply (.UOp .eq) v) m => if v == c && v != m then some m else none
        | _ => none
      (c, m.getD u, g)
    let closeCx (cxsAt : List (Nat × Term × Term × Term)) := closeAll (meantCx cxsAt)
    let closed := closeCx cxsAt
    let defsT := defTable defs
    -- the typings of sets unfolded at their element and their rest, folded (`foldSetTypings`)
    let splitRests := (splitsOf facts).map fun (s, _, r, _) => (s, r)
    let setReads := readTypings fresh
    let foldSetTypingsR (t : Term) : Term :=
      let u := foldSetTypings splitRests t
      if setReads.isEmpty then u else dropReads setReads u
    -- the counterexample of a rule is defined by its first clause of an implication that no other uses, of
    -- the instance: the others define the local symbols of the paths of its body, which aren't counterexamples; those of
    -- values, such as that of the representative that its body compares the counterexample with,
    -- may come before it
    let cxAt := cxsAt.filter fun e => !truthLits.contains e.2.1 && isBool e.2.1
    let cxRoots := cxAt.filter fun e => !cxAt.any fun e' =>
      e'.1 == e.1 && e'.2.1 != e.2.1 && (constTerms [] e'.2.2.1).contains e.2.1
    let isInst (u : Term) : Bool := u matches .Apply (.Apply (.UOp .imp) _) _
    let cxFirst := cxAt.filter fun e =>
      ((((cxRoots.find? fun e' => e'.1 == e.1 && isInst e'.2.2.1).orElse fun _ =>
        cxRoots.find? (·.1 == e.1)).orElse fun _ => cxAt.find? (·.1 == e.1)).map (·.2.1)) == some e.2.1
    -- the instance at a counterexample where the evaluation of its body may fail holds unless it
    -- fails, `(=> tp (or body f))`, with a failure literal `f` that a definition `(=> g (= f m))`
    -- under the guard `g` of the instance defines: the source expressions have `m`, with `g` true,
    -- in its place, as they have the instance in the place of the local symbol; the symbols that
    -- `m` mentions, such as that of a failure that several paths share, have their definitions; the
    -- failure literal is a symbol that an instance makes, and no counterexample, which tells it from
    -- the second disjunct of a body that is a disjunction
    let isFail (f : Term) : Bool := (constNumber f).any fun i =>
      made.any (·.contains i) && !(statedSkolems.any (·.contains i))
    let failLits : List (Term × Term) := cxsAll.filterMap fun (_, u, g) => match u with
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .or) _)
          (.Apply (.Apply (.UOp .or) f) (.Boolean false))) =>
        if (f matches .UConst _ _) && !mentionsNone fresh f && isFail f then some (f, g) else none
      | _ => none
    let symDefs : List Term := fresh.filterMap fun st => match st with
      | .define c rhs => some (Extend.mkEq c rhs)
      | _ => none
    let symDefsT := defTable symDefs
    let failDefs : List (Term × Term) := fresh.filterMap fun st => match st with
      | .defineGuarded f g m =>
        if failLits.contains (f, g) then
          -- the guard is replaced before the paths have their definitions: where these mention it, the
          -- failure keeps a local symbol, and the source expression is the one without it (`noFail`)
          some (f, closeDefs symDefsT 8 (replaceAll [(g, .Boolean true)] m))
        else none
      | _ => none
    -- for the quantifier of the counterexample, the guard is replaced in the paths too, such as that
    -- of the branch of a conditional whose evaluation fails
    let failPaths : List (Term × Term) := failDefs.map fun (f, m) =>
      (f, (failLits.filter (·.1 == f)).foldl (fun m (_, g) => replaceAll [(g, .Boolean true)] m) m)
    let stated := statedSkolems.flatten
    -- the symbols that no instance makes, such as the functions of the input that only the bodies of
    -- quantifiers mention, are of the query too
    let known (i : Nat) : Bool := !stated.contains i && !made.any (·.contains i)
    -- the instances, where the counterexamples stay: a clause may define one that is a set by its element and its rest
    let cxsAtK := cxsAt.filter fun e => !(constNumber e.2.1).any stated.contains
    let closedK := closeCx cxsAtK
    let meantK := meantCx cxsAtK
    -- a symbol whose definition uses a counterexample comes after it: the instance doesn't keep it
    let edges : List (Nat × Nat) := if cxFirst.isEmpty then [] else
      ((cxsAt.map fun e => (e.2.1, e.2.2.1)) ++ fresh.filterMap fun st => match st with
        | .define c m => some (c, m)
        -- a guarded definition mentions its guard too, which has to come before it
        | .defineGuarded c g m | .defineGuardedR c g m => some (c, Extend.mkAnd g m)
        | _ => none).flatMap fun (c, m) => match constNumber c with
          | some i => (constTerms [] m).filterMap fun k => (constNumber k).map (i, ·)
          | none => []
    let addEdge (m : Std.HashMap Nat (List Nat)) (i j : Nat) := m.insert i (j :: m.getD i [])
    let usedBy := edges.foldl (fun m (i, j) => addEdge m j i) {}
    let after : List (Std.HashSet Nat) := statedSkolems.map fun ns =>
      if ns.length == 1 then reachable usedBy (2 * edges.length + 2) ns {} else {}
    let freshAt : List (List Step) := after.map fun s =>
      if s.isEmpty then fresh else fresh.filter fun st => !(constNumber st.const).any s.contains
    let sks0 := cxFirst.map fun (i, c, u, g) =>
      let tryAt (u : Term) := match statedSkolems[i]? with
        | some [n] => statedCounterexample queryNames (freshAt.getD i []) n u known
        | _ => none
      let uc := closeDefs defsT 8 ((closedK.lookup c).getD u)
      (i, c, u, match tryAt u with
      | some (k, q) => some (k, q, Instantiate.unguard u, true)
      -- the failure of a nested quantifier's instance is a symbol of its own, defined at the
      -- counterexample: the instance is stated with the definition of that in its place
      | none =>
        let uf := replaceAll failDefs ((closedK.lookup c).getD u)
        let up := replaceAll failPaths ((closedK.lookup c).getD u)
        let ud := replaceAll [(g, .Boolean true)] (stepsSubst fresh g 8 u)
        let us := (if failDefs.isEmpty then [] else [up, closeDefs defsT 8 up, uf, closeDefs defsT 8 uf]) ++ [uc]
        -- where the body may fail and none of these has a counterexample, the instance with the
        -- definitions of the steps in place, those under its guard too, where the guard holds: as the
        -- definition of its literal has it, once these are in place in both (`Rules.Coverage.sameAtB`)
        let us := us ++ (if splitRests.isEmpty then [] else us.map foldSetTypingsR) ++
          (if failDefs.isEmpty then [] else [ud])
        us.findSome? fun uf => (tryAt uf).map fun (k, q) => (k, q, Instantiate.unguard uf, false))
    -- the body of a quantifier that has others, whose counterexamples depend on the one of this
    -- quantifier, is stated with these in the place of their instances, from the inner ones on
    let depth := min 8 (sks0.countP fun e => e.2.2.2.isNone)
    -- the symbols that the definition of `c` uses, on any path
    let defines := cxsAt.foldl (fun m (_, c, u, _) => match constNumber c with
      | some i => (constTerms [] u).foldl (fun m k => match constNumber k with
        | some j => addEdge m i j
        | none => m) m
      | none => m) {}
    let uses (c : Term) : Std.HashSet Nat :=
      reachable defines (2 * edges.length + 2) (constNumber c).toList {}
    let sks := ((List.range depth).foldl (fun sks _ =>
        let σ := cxsAtK.zip closedK |>.filterMap fun ((_, c, _, _), (_, u)) =>
          if sks.any (·.2.1 == c) then none else some (c, u)
        -- the names of the certificate have the instances themselves, without their symbols
        let qs := (sks.filterMap fun (_, c, _, r) => r.map fun r => (c, r.2.1)) ++
          sks.filterMap fun (_, _, _, r) => r.map fun r => (r.2.2.1, r.2.1)
        sks.map fun e => match e with
          | (i, c, u, none) =>
            let us := uses c
            -- the instances inside come first
            if sks.any fun (_, c', _, r) => r.isNone && c' != c && (constNumber c').any us.contains then e else
            -- as the names of the certificate say it, whose guards are the calls of the typing symbols
            let uqs := ((meantK.lookup c).toList.map (·.1) ++ [u]).eraseDups.flatMap fun u =>
              let uσ := replaceAll qs (replaceAll σ (replaceAll qs u))
              [failPaths, failDefs].map fun fs =>
                replaceAll qs (foldSetTypingsR (closeDefs defsT 8 (replaceAll fs uσ)))
            (i, c, u, match statedSkolems[i]? with
              | some [n] => uqs.findSome? fun uq =>
                  (statedCounterexample queryNames (freshAt.getD i []) n uq fun i => known i || stated.contains i).map fun (k, q) =>
                    (k, q, Instantiate.unguard uq, false)
              | _ => none)
          | e => e) sks0).filterMap fun (_, c, _, r) => r.map (c, ·)
    let cxOpen := closed.filter fun e => !truthLits.contains e.1
    let cx := cxOpen.map fun (c, u) => (c, replaceAll failDefs u)
    -- a source expression that the definitions of the counterexamples leave with a local symbol
    -- of another guard, such as the typing of the counterexample, has the definitions of the
    -- symbols that name values in place too (`closeDefs`)
    let cxD := cx.map fun (c, u) => (c, foldSetTypingsR (closeDefs defsT 8 u))
    -- a typing that the solver unrolls, such as that of a function with a refined codomain, has
    -- its definitions through the unrolling in place (`TypingFold.closeTyping`), where those of the
    -- symbols that name values leave a local symbol
    -- only computed for the folded reading: it is costly on large certificates
    let cxT := if !fns.fold then [] else cxD.map fun (c, u) => (c, TypingFold.closeTyping
      (TypingFold.typingSubst defs (ruleTerms ++ facts) (TypingFold.enablesClauses counts ruleTerms)
        given0) 16 u)
    -- the body of a quantifier has a value at a counterexample, false, so its instance there is
    -- `(=> tp body)`: the source expressions have it where the failure stays a local symbol, such
    -- as that of a call whose unfolding defines it
    let noFail (u : Term) : Term := match u with
      | .Apply (.Apply (.UOp .imp) tp) (.Apply (.Apply (.UOp .or) b)
          (.Apply (.Apply (.UOp .or) f) (.Boolean false))) =>
        if failLits.any (·.1 == f) then .Apply (.Apply (.UOp .imp) tp) b else u
      | _ => u
    let cxN := if failLits.isEmpty then [] else cxOpen.map fun (c, u) => (c, noFail u)
    let cxND := cxN.map fun (c, u) => (c, foldSetTypingsR (closeDefs defsT 8 u))
    let cxNT := if !fns.fold then [] else cxND.map fun (c, u) => (c, TypingFold.closeTyping
      (TypingFold.typingSubst defs (ruleTerms ++ facts) (TypingFold.enablesClauses counts ruleTerms)
        given0) 16 u)
    -- where the guard of the instance stays a local symbol, such as the typing of a function value
    -- in the counterexample, which the certificate unrolls: the instance as the certificate means it,
    -- with the call of the typing symbol for this guard
    let meant : List (Term × Term) := closed.filterMap fun (c, _) => defs.findSome? fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) m => if v == c then some (c, m) else none
      | _ => none
    let meantAs (m : Term) : List Term := (if failLits.isEmpty then [m] else [replaceAll failDefs m, noFail m]).map
      fun m => foldSetTypingsR (closeDefs defsT 8 m)
    let cxM := meant.filter fun e => !truthLits.contains e.1
    let readings := (if fns.fold then [cx, cxD, cxT] else [cx, cxD]) ++
      (if cxN.isEmpty then [] else if fns.fold then [cxN, cxND, cxNT] else [cxN, cxND]) ++
      (if cxM.isEmpty then [] else [cxM.map fun (c, m) => (c, (meantAs m).headD m),
        cxM.map fun (c, m) => (c, (meantAs m).getLastD m)])
    let read (e : Term) : Term :=
      (firstOrLast (mentionsNone fresh) (readings.map fun s _ => replaceAll s e)).getD e
    let cxRead := if !checked.expressions.any hasAssume then [] else
      (expressionTerms checked terms).map fun e =>
        (readings.find? fun s => mentionsNone fresh (replaceAll s e)).getD (readings.getLastD [])
    -- the definitions of the symbols that no constraint mentions, such as that of the value of a let
    -- around a quantifier, whose instance at the counterexample has the symbol of another instance:
    -- the source expressions have the value in its place
    let unnamed := defTable (defs.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) v@(.UConst i _)) m => v != m && !statedSkolems.any (·.contains i) &&
          (asConst (__eo_to_smt v)).any fun (n, _) => !queryNames.contains n
      | _ => false)
    -- where the literal of a quantifier is false, so is the instance at its counterexample: a
    -- source expression, with the instance read as those in the place of the other literals
    let falseLits := truthLits.filterMap fun c => (closed.lookup c).map fun u =>
      let v := replaceAll failDefs u
      let us := [v, foldSetTypingsR (closeDefs defsT 8 v)] ++
        (if fns.fold then [TypingFold.closeTyping (TypingFold.typingSubst defs (ruleTerms ++ facts)
          (TypingFold.enablesClauses counts ruleTerms) given0) 16 (closeDefs defsT 8 v)] else []) ++
        [noFail u, foldSetTypingsR (closeDefs defsT 8 (noFail u))] ++ ((meant.lookup c).map meantAs).getD []
      Extend.mkImp (.Apply (.UOp .not) c)
        (.Apply (.UOp .not) ((firstOrLast (mentionsNone fresh) (us.map fun u _ => closeDefs unnamed 8 (read u))).getD u))
    let exprTerms := (rest.drop (nrules + nc + ndefs.sum)).map read ++ falseLits
    -- a source expression that is the negation of an instance at a counterexample whose guard
    -- stays a local symbol, such as the typing of the function value that the counterexample
    -- codes, has its conclusion false where it holds: a source expression too
    let negConcl (e : Term) : Option Term := match e with
      | .Apply (.UOp .not) (.Apply (.Apply (.UOp .imp) _) b) =>
        if mentionsNone fresh b then some (.Apply (.UOp .not) b) else none
      | _ => none
    let negs := if fns.negs then (exprTerms.filter (!mentionsNone fresh ·)).filterMap negConcl
      else []
    -- the source expression of a witness with failures, `(= d (not (= (A a ws) (B b ws))))`,
    -- whose `d` is a step (`ruleSteps`), is left out, as it fails where an application fails;
    -- and so is the one of a constant of its own that the solver defines (`ownDefs`); its arguments
    -- that no other source expression mentions stay variables of the query, with `(= w w)` for each
    let differs := witFailDiffers counts ruleTerms
    let isWitSrc (e : Term) : Bool := match e with
      | .Apply (.Apply (.UOp .eq) (.UConst i _)) (.Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) _) _)) =>
        (differs.contains i || own.contains i) && fresh.any (constNumber ·.const == some i)
      | .Apply (.Apply (.UOp .eq) c) _ => (constNumber c).any own.contains && fresh.any (·.const == c)
      | _ => false
    let witSrcs := exprTerms.filter fun e => isWitSrc e && !mentionsNone fresh e
    -- a source expression that holds of any values, `(and (= t t) true)`, as that of an instance of a quantifier
    -- whose condition compares a value with itself, is left out where it mentions a value that an instance
    -- makes: it would make that value a variable of the query, which its definition can't be a step of
    let madeNames := addClauseNames {} (defs.filterMap fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) _ => some v
      | _ => none)
    let ofMade (e : Term) : Bool := trivialExpr e && (addClauseNames {} [e]).toList.any madeNames.contains
    let kept := exprTerms.filter (fun e => mentionsNone fresh e && !ofMade e) ++ negs
    -- they are facts instead, as `Certify.withoutRefl` makes the base clauses that say nothing
    let refls := exprTerms.filter fun e => mentionsNone fresh e && ofMade e
    let keptNames := addClauseNames {} (terms.take nq ++ kept)
    -- the function values that a witness compares and that are elements of sets of the query, with the rests
    -- of these sets, are variables of the query too (`unfoldTypings`)
    let splits := splitsOf facts
    let rec splitVars : Nat → Term → List Term
      | 0, _ => []
      | n + 1, v => match splits.find? (fun q => q.2.1 == v || q.2.2.1 == v) with
        | some (s, e, r, _) =>
          if mentionsNone fresh s && exprTerms.any fun t => !witSrcs.contains t &&
              replaceAll [(s, .Boolean true)] t != t then [e, r]
          else match splitVars n s with
            | [] => []
            | vs => vs ++ [e, r]
        | none => []
    let witFns : List Term := witSrcs.flatMap fun e => match e with
      | .Apply (.Apply (.UOp .eq) _) (.Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) A) B)) =>
        ((appArgs A).take 1 ++ (appArgs B).take 1).flatMap (splitVars splits.length)
      | _ => []
    let witArgs : List Term := (witFns ++ witSrcs.flatMap fun e => match e with
      | .Apply (.Apply (.UOp .eq) _) (.Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) A) _)) =>
        (((appArgs A).drop 1).foldl valueConsts []).filter fun w => match asConst (__eo_to_smt w) with
          | some (n, _) => !keptNames.contains n && mentionsNone fresh w
          | none => false
      | .Apply (.Apply (.UOp .eq) _) rhs =>
        (valueConsts [] rhs).filter fun w => match asConst (__eo_to_smt w) with
          | some (n, _) => !keptNames.contains n && mentionsNone fresh w
          | none => false
      | _ => []).eraseDups
    -- the function values that the witnesses compare, which are no lambdas: any at which the solver
    -- compares the bodies of lambdas
    let witArgs : List Term := (witArgs ++ witSrcs.flatMap fun e => match e with
      | .Apply (.Apply (.UOp .eq) _) (.Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) A) B)) =>
        ((appArgs A).take 1 ++ (appArgs B).take 1).filter fun w => match asConst (__eo_to_smt w) with
          | some (n, _) => !keptNames.contains n && mentionsNone fresh w &&
            !lambdas0.any (·.args.head? == some w)
          | none => false
      | _ => []).eraseDups
    -- the lambdas that the bodies of these name, such as those that a function that the solver builds
    -- returns, are constants of the certificate too, which the clauses of the query don't mention
    let witArgs := witArgs ++ (innerNamed lambdas0 lambdas0.length witArgs).filter fun w =>
      match asConst (__eo_to_smt w) with
      | some (n, _) => !keptNames.contains n && mentionsNone fresh w
      | none => false
    -- so do the values that a source expression assumes the typing of and says nothing else about, which
    -- the solver takes to apply a function value to or to compare with others
    let freeNames := checked.expressions.filterMap fun
      | .expr [.atom "assume", .expr [.atom t, .atom w], .atom "true"] =>
        if t.startsWith "typing." then some w else none
      | _ => none
    let freeArgs : List Term := if freeNames.isEmpty then [] else
      (namedTerms checked freeNames.eraseDups).filterMap fun
        | (_, .Apply (.Apply (.UOp .eq) w) _) => match asConst (__eo_to_smt w) with
          | some (n, _) => if !keptNames.contains n && mentionsNone fresh w && compared fns w then some w
            else none
          | none => none
        | _ => none
    let witArgs := (witArgs ++ freeArgs).eraseDups
    -- an argument that is a function value of a type that no function of the script applies, which
    -- the bridge doesn't compare, stays one with its typing, which the source expression assumes and
    -- which the query assumes of `true` (`assumeTyping`)
    let witMarked : List Term := if witArgs.all (compared fns) then [] else
      match marked0.get with
      | .ok (ms, _) => ((exprTerms.zip (expressionTerms checked ms)).filter
          fun (e, _) => witSrcs.contains e).map (·.2)
      | .error _ => []
    let witTypings := (witArgs.filter (!compared fns ·)).filterMap fun w =>
      witMarked.findSome? (typingOf w)
    -- the elements that the typings of sets take out of these and that a witness is about, such as
    -- the function values of a set, stay variables of the query, as do the rests: the query assumes
    -- of `true` that a set is empty or made of the two (`assumeSplit`)
    let splits := facts.filterMap splitOf
    let witNames := addClauseNames {} witSrcs
    let splitEqs := if splits.any fun (e, _, _, _) => (asConst (__eo_to_smt e)).any (witNames.contains ·.1) then
        (splits.filter fun (e, r, s, _) => [e, r, s].all (mentionsNone fresh)).map assumeSplit
      else []
    -- the lambdas among these have their clauses (`madeClauses`)
    let named := witArgs.filter fun w => compared fns w && !lambdas0.any (·.args.head? == some w)
    let exprs := kept ++ named.map (fun w => Extend.mkEq w w) ++ witTypings
    let (completeBase, completeFacts) :=
      (completeTerms.zip checked.complete).partition fun (t, _) => mentionsNone fresh t
    let base := terms.take nq ++ exprs ++ completeBase.map (·.1)
    let eqs := equations0.map ({ · with tuples := tups, fns := fns })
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
    let tagDefs := (facts.zip (factTags checked counts ruleTerms (fresh ++ fresh0))).filterMap fun (t, tag) =>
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
    -- expressions (`termSteps`) or the splits of the sets mention them: a symbol defined twice
    -- is no step, and neither is a variable of the query
    -- (those of `witSrcs` are left out)
    let markedNames : Std.HashSet SmtEval.native_String := addClauseNames
      (if checked.expressions.any hasAssume then
        match marked0.get with
        | .ok (ms, _) => addClauseNames {} (((exprTerms.zip (expressionTerms checked ms)).filter
          fun (e, _) => !witSrcs.contains e).map (·.2))
        | .error _ => {}
      else {}) splitEqs
    -- (a set that is an element of a set of sets, and that is split in turn, is that element, and not
    -- the union of what it is split into, which is defined from it; and so is an argument that is a set,
    -- which the typing of a function chooses)
    let splitOf (ds : List Term) (d : Term) : Bool := match d with
      | .Apply (.Apply (.UOp .eq) s)
          (.Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) e) _)) _) =>
        ds.contains (Extend.mkEq e (.Apply (.UOp .set_choose) s))
      | _ => false
    let chosen := splitDefs ++ defs
    let definedOther : Std.HashSet SmtEval.native_String := Std.HashSet.ofList (defs.filterMap fun d =>
      if splitOf chosen d then none else match d with
      | .Apply (.Apply (.UOp .eq) v) _ => (asConst (__eo_to_smt v)).map (·.1)
      | _ => none)
    let splitDefs := splitDefs.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) _ =>
        !((asConst (__eo_to_smt v)).map (fun (n, _) => definedOther.contains n || markedNames.contains n)
          |>.getD false)
      | _ => true
    let defs := defs.filter (!splitOf chosen ·)
    -- nor is one that the certificate gives for the element or the rest of a set
    -- (`Meanings.setTyping`), of a symbol that the marked readings mention, nor one of a symbol as
    -- itself, such as that of a lambda that the solver makes (`madeClauses`)
    let defs := defs.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) (.Apply (.UOp .set_choose) _)
      | .Apply (.Apply (.UOp .eq) v) (.Apply (.Apply (.UOp .set_minus) _)
          (.Apply (.UOp .set_singleton) (.Apply (.UOp .set_choose) _))) =>
        !((asConst (__eo_to_smt v)).map (markedNames.contains ·.1) |>.getD false)
      | .Apply (.Apply (.UOp .eq) a) b => a != b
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
    -- the fact that splits an element of a set of sets, `(=> b (= e (set.union (set.insert e' empty)
    -- r')))`, says what `e` is made of, and defines no `e` that the marked readings mention
    let splits (d : Term) : Bool := match d with
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v)
          (.Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) _) _)) _))
      | .Apply (.Apply (.UOp .eq) v)
          (.Apply (.Apply (.UOp .set_union) (.Apply (.Apply (.UOp .set_insert) _) _)) _) =>
        ((asConst (__eo_to_smt v)).map (markedNames.contains ·.1)).getD false
      | _ => false
    let defs := defs.filter (!splits ·) ++ tagDefs.filter (!splits ·) ++ splitDefs
    -- a value that the unfolding of a fact about it names, `(=> b (= c e))`, as the representative of an argument of
    -- a comparison of bags has where its expression is its equation, is `e`, where nothing else defines it and all
    -- such facts of it agree; and so is the class of a representation without variables, which the instances share,
    -- and which is this representation where the function of the classes is the identity (`FnHints.consts`)
    let roots := ((facts.zip (factTags checked counts ruleTerms (fresh ++ fresh0))).filterMap fun (t, tag) =>
      if tag != some ("root", "holds") && tag != some ("adt", "definition") then none else match t with
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c@(.UConst _ _)) rhs) =>
        if isBool c then none else match rhs with
          | .Apply f e => if tag == some ("adt", "definition") && (asConst (__eo_to_smt f)).any fun (g, _) =>
              fns.consts.contains (String.ofList (g.map Char.ofNat)) then some (c, e) else some (c, rhs)
          | _ => some (c, rhs)
      | _ => none).eraseDups
    let defs := defs ++ (roots.filter fun (c, _) => (roots.filter (·.1 == c)).length == 1 &&
      !defs.any fun d => match d with
        | .Apply (.Apply (.UOp .eq) v) _ | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v) _) => v == c
        | _ => false).map fun (c, rhs) => Extend.mkEq c rhs
    -- a constant that a fact `(=> b (= c e))` unfolds and that has a definition other than the
    -- unrolling of a typing, `(ite (is C x) (and tp …) true)`, is that definition, where it can
    -- be a step, and may be true otherwise; a then-branch of only `true` conjuncts is no such
    -- unrolling, and one with a conjunct `(ite g e false)`, the refinement of a call under its
    -- precondition, is the call's, which a fact unfolds rather than the definition, as is one
    -- that is an implication `(=> w e)`, a refinement under a choice, as in the typing of a pi, but not
    -- where `w` says that an element is in a set, as in the typing of a field
    let defd (c : Term) : Bool := defs.any fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) rhs@(.Apply (.Apply (.Apply (.UOp .ite) _) th) (.Boolean true)) =>
        v == c && (typingCall.mentions rhs ||
          (!(symbolsOnly th && hasConstConj th) && !guardedCallConj th &&
            !(match th with | .Apply (.Apply (.UOp .imp) w) _ => symbolsOnly w | _ => false)))
      | .Apply (.Apply (.UOp .eq) v) _ => v == c
      | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) v) _) => v == c
      | _ => false
    let given := given0
    let lams := lambdas0.map ({ · with tuples := tups, fns := fns })
    let defConsts := defs.filterMap fun t => match freshStep "Define" t with
      | .ok st => some st.const
      | .error _ => none
    let copies := lambdaCopies base lams ++ if checked.lambdaDecls.isEmpty then
      -- the kinds of the facts take long to tell, and are only needed where there is a copy at all
      if (instanceCopies base eqs lams fresh facts).isEmpty then [] else
      -- (the constants of the instances of typings are defined where these are unfolded, and the lambdas that the
      -- input has in the bodies of others have the clauses of `madeClauses`)
      let inner := if fns.inner.isEmpty then [] else (namedTerms checked fns.inner).filterMap fun
        | (_, .Apply (.Apply (.UOp .eq) l) _) => some l
        | _ => none
      let ofInner (t : Term) : Bool := match t with
        | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) a) b) => inner.contains a || inner.contains b
        | _ => false
      (instanceCopies base eqs lams fresh ((facts.zip (factKinds checked counts ruleTerms
        (fresh ++ fresh0))).filterMap fun (t, k, _) =>
          if k.startsWith "Unfold" || ofInner t then none else some t)).filter
        -- (nor are those that a definition of the certificate defines: `addDefinitions` takes none that
        -- has two)
        (fun t => match freshStep "Define" t with
          | .ok st => !defConsts.contains st.const
          | .error _ => true) else []
    -- (a symbol that has a definition of its own is no copy)
    let copies := copies.filter fun d => match d with
      | .Apply (.Apply (.UOp .eq) c) _ => !defs.any fun d' => match d' with
        | .Apply (.Apply (.UOp .eq) c') _ | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .eq) c') _) =>
          c' == c
        | _ => false
      | _ => true
    let tried :=
      let fresh' := unconstrained eqs base fresh defs facts defd given ++ fresh
      -- a copy of a lambda of the query is this lambda, also where an instance gives it another
      -- definition
      let own := defs.filter fun
        | d@(.Apply (.Apply (.UOp .eq) c) _) => copies.contains d || !copies.any fun
          | .Apply (.Apply (.UOp .eq) c') _ => c' == c
          | _ => false
        | _ => true
      addDefinitions eqs base fresh' (own ++ copies.filter (!own.contains ·) ++
        unreachedDefs fresh' defs unreached)
    let placed (c : Term) : Bool := defd c && tried.any fun st => match st with
      | .define c' _ => c' == c
      | .defineGuarded c' _ _ => c' == c
      | _ => false
    let fresh := unconstrained eqs base fresh defs facts placed given ++ fresh
    let falses := unreachedDefs fresh defs (unreached ++ freeBlockers fresh defs facts).eraseDups
    let entries := factEntries checked counts ruleTerms (fresh ++ fresh0)
    let tags := refls.map (fun _ => none) ++ entries.map (·.2.2) ++
      (completeFacts.map fun _ => none) ++ (cyclic.map fun _ => none) ++ strict.map fun _ => none
    let facts := refls ++ facts ++ cyclic ++ strict
    .ok { assums := [], base,
          fresh := withRationals (rationalSteps (sks.map fun (c, k, q, ψ, _) => (c, k, q, ψ)))
            (withSkolems base (sks.map fun (c, k, q, ψ, _) => (c, k, q, ψ))
              (addDefinitions eqs base fresh (defs ++ copies ++ falses))),
          facts, derived, equations := eqs, tuples := tups,
          lambdas := lams,
          instances := instances.1, shared := trues,
          typingCalls := defs.filter fun d => match d with
            | .Apply (.Apply (.UOp .eq) _) rhs => typingCall.is rhs
            | _ => false,
          expressions := exprs.length, negs := negs.length, splits := splitEqs,
          foldable := exprTerms.any fun e => !mentionsNone fresh e && !witSrcs.contains e,
          completeBase := completeBase.length,
          kinds := refls.map (fun _ => ("Reflexive", .atom "true")) ++ entries.map (fun (k, c, _) => (k, c)) ++
            (completeFacts.map fun (_, c) => ("complete", c)) ++
            (cyclic.map fun _ => ("Enables", .atom "cycle")) ++
            strict.map fun _ => ("Define", .atom "guarded"),
          cx := cxRead,
          tags,
          unfolds := checked.unfolds, templateClauses := checked.templateClauses,
          cxInst := cxs.map fun (_, u, g) => .Apply (.Apply (.UOp .imp) g) u,
          -- those of the instances read with their definitions in place are only steps: their
          -- counterexamples are fresh, and no source expression has their instances
          skolems := (sks.filter (·.2.2.2.2)).filterMap fun (c, k, q, _) =>
            (cxs.find? (·.1 == c)).map fun (_, u, _) => (c, k, q, Instantiate.unguard u) }

/-- `termStepsOfW` with what it reads of the certificate (its equations, the marked reading of its
clauses, its unconstrained symbols and the equations of its lambdas) read from `checked`. -/
def termStepsOf (checked : Checked) (terms : List Term)
    (tups : List SmtEval.native_String := []) (fns : FnHints := {}) :
    Except String TermSteps :=
  termStepsOfW checked terms tups fns (equations checked)
    (Thunk.mk fun _ => parseProof (clauseText checked (markClause checked)))
    (unconstrainedTerms checked) (lambdaEquations checked)

/-- The marked assumption `(ite (xor c false) b b)` (`markAssumes`) is in `t`. -/
def hasMark : Term → Bool
  | .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) _) (.Boolean false))) _) _ =>
    true
  | .Apply f a => hasMark f || hasMark a
  | _ => false

/-- What holds where the marked term `t` is true, as `Inox.Bridge.heldIn` says of its expression: its
assumptions and conjuncts, and what holds of the branch of a conditional whose other branch is `true`. -/
def heldTerms : Term → List Term
  | .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) c) (.Boolean false))) b) _ =>
    c :: heldTerms b
  | .Apply (.Apply (.Apply (.UOp .ite) g) (.Boolean true)) a => (heldTerms a).map fun q =>
    .Apply (.Apply (.UOp .or) g) (.Apply (.Apply (.UOp .or) q) (.Boolean false))
  | .Apply (.Apply (.UOp .and) a) b => a :: heldTerms a ++ heldTerms b
  | _ => []

/-- The conditions of the marked assumptions of `t` (`markAssumes`) that hold where `t` is true, with what
holds where they do (`heldTerms`): those around it and those of its conjuncts. -/
def condTerms : Term → List Term
  | .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) c) (.Boolean false))) b) _ =>
    c :: heldTerms c ++ condTerms b
  | .Apply (.Apply (.UOp .and) a) b => condTerms a ++ condTerms b
  | _ => []

/-- The typing `(T s)` of the set `s` with that unfolded at the element and the rest that `splits`
(`splitsOf`) says, and the typing of the rest in turn, up to `n` times:
`(and (T s) (and (ite (= s empty) true (assume (= s (set.union {e} r)) (T r))) true))`. -/
def unfoldTyping (splits : List (Term × Term × Term × Term)) (T : Term) : Nat → Term → Term
  | 0, s => .Apply T s
  | n + 1, s => match splits.find? (·.1 == s) with
    | some (_, _, r, one@(.Apply _ empty)) =>
      let mkAnd (a b : Term) : Term := .Apply (.Apply (.UOp .and) a) b
      let b := unfoldTyping splits T n r
      let c := Extend.mkEq s (.Apply (.Apply (.UOp .set_union) one) r)
      let assumed : Term :=
        .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) c) (.Boolean false))) b) b
      mkAnd (.Apply T s) (mkAnd (.Apply (.Apply (.Apply (.UOp .ite) (Extend.mkEq s empty))
        (.Boolean true)) assumed) (.Boolean true))
    | _ => .Apply T s

/-- The expressions `query` of the query with the assumed typings of the sets that `facts` split unfolded
(`unfoldTyping`), where the query has the element and the rest as variables, `(= e e)` and `(= r r)`: the
solver compares the element with other function values, and the input is extended by both
(`Inox.Joined.chooseParts`). -/
def unfoldTypings (facts base query : List Term) : List Term :=
  let splits := (splitsOf facts).filter fun (_, e, r, _) =>
    base.contains (Extend.mkEq e e) && base.contains (Extend.mkEq r r)
  if splits.isEmpty then query else
  let rests := splits.map (·.2.2.1)
  let calls := ((splits.filter fun (s, _) => !rests.contains s).flatMap fun (s, _) =>
    query.flatMap (callsOn s)).eraseDups
  let σ := calls.filterMap fun c => match c with
    | .Apply T s => some (.Apply (.Apply (.UOp .xor) c) (.Boolean false),
        .Apply (.Apply (.UOp .xor) (unfoldTyping splits T splits.length s)) (.Boolean false))
    | _ => none
  query.map (replaceAll σ)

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

/-- Whether the query may be of datatypes that no other term of the certificate has (`TermSteps.sorts`): where the script
has function values, or compares lambdas. -/
def needsSorts (fns : FnHints) (r : TermSteps) : Bool :=
  !(fns.vars.isEmpty && fns.apps.isEmpty) || r.kinds.any (·.1 == "LambdaEquality")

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
          match parseProof (clauseText checked (markClause checked)) with
          | .ok (ms, _) => ((expressionTerms checked terms).zipWith (fun e s => replaceAll s e) r.cx).zip
              ((expressionTerms checked ms).zipWith (fun e s => replaceAll s e) r.cx)
          | .error _ => []
        else []
      let query := unfoldTypings r.facts r.base (r.base.map fun t => ((marked.find? (·.1 == t)).map (·.2)).getD
        (assumeTyping fns t))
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
      let cxEqs := namedVars checked fns r
      { r with assums, query := query ++ cxEqs ++ r.splits ++ madeClauses checked fns r,
               base := r.base ++ conds ++ cxEqs,
               trusted := trusted.map (·.1), fns,
               fresh := r.fresh ++ witnessSteps ks skFacts,
               facts := r.facts ++ opq.map (·.1),
               kinds := r.kinds ++ opq.map fun (_, c) => ("Trusted", c),
               tags := r.tags ++ opq.map fun _ => none,
               starts := startTerms checked, guards := gs, safe := [],
               sorts := if needsSorts fns r then sortTerms checked else [],
               lifts := (liftedEquations checked).map ({ · with tuples := tups, fns := fns }) }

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
  lifts : Thunk (List Equation)
  names : Thunk (Std.HashSet SmtEval.native_String)
  sks : Thunk (Std.HashSet SmtEval.native_String)
  trusted : Thunk (List Term)
  starts : Thunk (List (Term × Term))
  sorts : Thunk (List SmtType)

/-- What `termSteps` reads of `checked` whatever the hints. -/
def parsed (checked : Checked) : Parsed :=
  let u : Thunk Checked := Thunk.mk fun _ => usableDefinitions checked
  { proof := Thunk.mk fun _ => parseProof checked.proof
    usable := u
    clauses := Thunk.mk fun _ => parseProof (clauseText u.get)
    marked := Thunk.mk fun _ => parseProof (clauseText u.get (markClause u.get))
    eqs := Thunk.mk fun _ => equations u.get
    given := Thunk.mk fun _ => unconstrainedTerms u.get
    lams := Thunk.mk fun _ => lambdaEquations u.get
    lifts := Thunk.mk fun _ => liftedEquations u.get
    names := Thunk.mk fun _ => opaqueNames u.get
    sks := Thunk.mk fun _ => opaqueNames u.get "inox.fpsk!"
    trusted := Thunk.mk fun _ => trustedTerms u.get
    starts := Thunk.mk fun _ => startTerms u.get
    sorts := Thunk.mk fun _ => sortTerms u.get }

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
          | .ok (ms, _) => ((expressionTerms checked terms).zipWith (fun e s => replaceAll s e) r.cx).zip
              ((expressionTerms checked ms).zipWith (fun e s => replaceAll s e) r.cx)
          | .error _ => []
        else []
      let query := unfoldTypings r.facts r.base (r.base.map fun t => ((marked.find? (·.1 == t)).map (·.2)).getD
        (assumeTyping fns t))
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
      let cxEqs := namedVars checked fns r
      { r with assums, query := query ++ cxEqs ++ r.splits ++ madeClauses checked fns r,
               base := r.base ++ conds ++ cxEqs,
               trusted := trusted.map (·.1), fns,
               fresh := r.fresh ++ witnessSteps ks skFacts,
               facts := r.facts ++ opq.map (·.1),
               kinds := r.kinds ++ opq.map fun (_, c) => ("Trusted", c),
               tags := r.tags ++ opq.map fun _ => none,
               starts := p.starts.get, guards := gs, safe := [],
               sorts := if needsSorts fns r then p.sorts.get else [],
               lifts := p.lifts.get.map ({ · with tuples := tups, fns := fns }) }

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

/-- The elements of `l` where the first list has `true`, or has nothing. -/
def keptBy {α : Type} : List Bool → List α → List α
  | false :: ks, _ :: l => keptBy ks l
  | true :: ks, x :: l => x :: keptBy ks l
  | _, l => l

/-- The steps of `fresh`, with the names `acc`, whose constants the terms of `acc` or the clauses of steps after them that are
kept mention: a step only mentions constants of those before it. -/
def neededSteps (fresh : List Step) (acc : Std.HashSet SmtEval.native_String) : List Step × Std.HashSet SmtEval.native_String :=
  fresh.foldr (fun st (kept, acc) => match asConst (__eo_to_smt st.const) with
    | some (s, _) => if acc.contains s then (st :: kept, addClauseNames acc st.clauses) else (kept, acc)
    | none => (st :: kept, addClauseNames acc st.clauses)) ([], acc)

/-- Whether a conjunct of `t` is an implication. -/
def hasImpConj : Term → Bool
  | .Apply (.Apply (.UOp .and) a) b => hasImpConj a || hasImpConj b
  | .Apply (.Apply (.UOp .imp) _) _ => true
  | _ => false

/-- The constants that the steps `fresh` have as conjuncts of definitions next to implications, as the definitions of the
typings of function values have those of their rest, and that no step defines and `names` lacks: nothing constrains
these, and they may be true. -/
def openRests (eqs : List Equation) (names : Std.HashSet SmtEval.native_String) (fresh : List Step) : List Term :=
  let defined := addClauseNames {} (fresh.map (·.const))
  (fresh.flatMap fun st => match st with
    | .define _ u | .defineGuarded _ _ u => if hasImpConj u then conjConsts u else []
    | _ => []).eraseDups.filter fun c => match asConst (__eo_to_smt c) with
      | some (s, T) => T == SmtType.Bool && decide (Unreserved s) && !names.contains s && !defined.contains s &&
          eqs.all fun e => !e.params.contains (s, T)
      | none => false

/-- The steps `r` without the facts that the proof doesn't assume, and without the definitions that nothing else mentions
then: the proof refutes the others, so these needn't hold. What only these facts defined of the typings of function values
is true (`openRests`). -/
def TermSteps.onlyUsed (r : TermSteps) : TermSteps :=
  let used := Std.HashSet.ofList r.assums
  let ks := r.facts.map used.contains
  let facts := keptBy ks r.facts
  let rest := r.base ++ r.query ++ facts ++ r.cxInst ++
    r.cx.flatMap (·.flatMap fun (a, b) => [a, b]) ++ r.skolems.flatMap (fun (a, b, c, d) => [a, b, c, d]) ++
    r.derived.map (·.clause) ++ r.splits
  let (fresh, names) := neededSteps r.fresh (addClauseNames {} (r.assums ++ rest))
  let fresh := (openRests r.equations (addClauseNames {} (rest ++ r.equations.map (·.term))) fresh).map Step.root ++ fresh
  { r with
    facts, fresh, kinds := keptBy ks r.kinds, tags := keptBy ks r.tags
    starts := r.starts.filter fun (c, _) => match asConst (__eo_to_smt c) with
      | some (s, _) => names.contains s
      | none => true }

/-- The definition in a proof that tells that the facts that it doesn't assume are to be left out (`usedSteps`). -/
def usedMark : Sexp := .expr [.atom "define", .atom "@inox.used", .expr [], .atom "true"]

/-- The steps `r` of a certificate, only with what its proof uses (`TermSteps.onlyUsed`) where the proof has `usedMark`. -/
def usedSteps (checked : Checked) (r : TermSteps) : TermSteps :=
  if checked.cpc.any fun
      | .expr (.atom "define" :: .atom "@inox.used" :: _) => true
      | _ => false then r.onlyUsed else r

theorem usedSteps_same (checked : Checked) (r : TermSteps) :
    (usedSteps checked r).assums = r.assums ∧ (usedSteps checked r).trusted = r.trusted := by
  unfold usedSteps
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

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

/-- The only element of the set `t`, if it is given with one. -/
def soleElem : SmtTerm → Option SmtTerm
  | .set_singleton a | .set_union (.set_singleton a) (.set_empty _) => some a
  | _ => none

/-- The literals that `t` having the value `b` makes known: `t` itself, the operands of a true
conjunction or of a false disjunction, the operand of a negation, and the opposite comparison of a
comparison, which Inox states the negated conditions of branches with, and the equality of the
elements where sets of one element are equal or one has a member. -/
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
    | .set_member x y, true => ((soleElem y).map fun a => (SmtTerm.eq x a, true)).toList
    | .eq x y, true => (((soleElem x).bind fun a => (soleElem y).map (SmtTerm.eq a)).map (·, true)).toList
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

/-! ### `cmpR`, compiled

Most comparisons are not of integers: `cmpRL` gives up at the first operand that isn't one, and asks
for the sorts of the fields of a construction only where the selected one is an integer. -/

/-- `selR`, whatever the sorts of the fields. -/
def selU : SmtTerm → SmtTerm
  | .Apply (.DtSel s d i j) y => match (ctorSpine (selU y)).bind fun q => q.2[j]? with
    | some t => t
    | none => .Apply (.DtSel s d i j) y
  | t => t

theorem selU_eq (y : SmtTerm) : ((ctorSpine (selR y)).isSome ∨ ∃ k, selR y = .Numeral k) →
    selU y = selR y := by
  fun_induction selR y with
  | case1 s d i j y t ht ih =>
    intro _
    unfold selArg at ht
    split at ht
    · next s' d' i' args hc =>
      rw [selU, ih (.inl (by rw [hc]; rfl)), hc]
      split at ht
      · simp only [Option.bind_some, ht]
      · cases ht
    · cases ht
  | case2 s d i j y ht ih =>
    rintro (h | ⟨k, h⟩)
    · simp [ctorSpine] at h
    · cases h
  | case3 t h => intro _; unfold selU; split <;> first | rfl | exact absurd rfl (h _ _ _ _ _)

/-- `numR`, which gives up at the first operand that isn't an integer. -/
def numRL : SmtTerm → Option Int
  | .Numeral i => some i
  | .Apply (.DtSel s d i j) x => match selU (.Apply (.DtSel s d i j) x) with
    | .Numeral _ => match selR (.Apply (.DtSel s d i j) x) with
      | .Numeral k => some k
      | _ => none
    | _ => none
  | .plus x y => (numRL x).bind fun i => (numRL y).map fun j => i + j
  | .neg x y => (numRL x).bind fun i => (numRL y).map fun j => i + -j
  | _ => none

@[csimp] theorem numR_eq_L : @numR = @numRL := by
  funext t
  fun_induction numR t with
  | case1 => rfl
  | case2 s d i j x k h =>
    simp only [numRL]
    rw [selU_eq _ (.inr ⟨k, h⟩), h]
  | case3 s d i j x h =>
    simp only [numRL]
    split
    · cases hk : selR (.Apply (.DtSel s d i j) x) <;> first | rfl | exact (h _ hk).elim
    · rfl
  | case4 x y i j hx hy ihx ihy | case6 x y i j hx hy ihx ihy =>
    simp only [numRL, ← ihx, ← ihy, hx, hy, Option.bind_some, Option.map_some]
  | case5 x y h ihx ihy | case7 x y h ihx ihy =>
    simp only [numRL, ← ihx, ← ihy]
    cases hx : numR x with
    | none => rfl
    | some i => cases hy : numR y with
      | none => rfl
      | some j => exact (h i j hx hy).elim
  | case8 t h1 h2 h3 h4 =>
    unfold numRL
    split
    · exact (h1 _ rfl).elim
    · exact (h2 _ _ _ _ _ rfl).elim
    · exact (h3 _ _ rfl).elim
    · exact (h4 _ _ rfl).elim
    · rfl

/-- `cmpR`, with `numRL`. -/
def cmpRL (t : SmtTerm) : SmtTerm :=
  let cmp (x y : SmtTerm) (p : Int → Int → Bool) : SmtTerm := match numRL x with
    | some i => match numRL y with
      | some j => .Boolean (p i j)
      | none => t
    | none => t
  match t with
  | .lt x y => cmp x y fun i j => decide (i < j)
  | .leq x y => cmp x y fun i j => decide (i ≤ j)
  | .gt x y => cmp x y fun i j => decide (j < i)
  | .geq x y => cmp x y fun i j => decide (j ≤ i)
  | _ => t

@[csimp] theorem cmpR_eq_L : @cmpR = @cmpRL := by
  funext t
  unfold cmpR cmpRL
  rw [numR_eq_L]
  split
  all_goals first
    | rfl
    | (dsimp only; generalize numRL _ = a; generalize numRL _ = b; cases a <;> cases b <;> rfl)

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

/-- A hash of the top `n` levels of a term, for the table of the literals: equal terms have equal hashes,
which is all `Std.HashMap` needs of it. Hashing the whole term at each of its subterms, as the reduction looks each
of them up, would cost the square of its size. The parts that end in one long chain are one level: a conjunction or
an implication and those that it ends with, such as a guard, the arguments of a call, and a term with the
fields that are selected from it, the tests on it and its negations. The terms of a certificate often differ only below
these. The conjuncts are read to one level less, as there can be many of them. The datatypes of the selections and the
tests are left out: their names are long. -/
def smtHashD : Nat → SmtTerm → UInt64
  | 0, t => hash t.ctorIdx
  | _ + 1, .Boolean b => mixHash 1 (hash b)
  | _ + 1, .Numeral n => mixHash 2 (hash n)
  | _ + 1, .String s => mixHash 3 (hash s)
  | n + 1, .Apply (.DtSel _ _ i j) x => mixHash (mixHash (mixHash 8 (hash i)) (hash j)) (smtHashD (n + 1) x)
  | n + 1, .Apply (.DtTester _ _ i) x => mixHash (mixHash 9 (hash i)) (smtHashD (n + 1) x)
  | n + 1, .Apply f a => mixHash (mixHash 4 (smtHashD (n + 1) f)) (smtHashD n a)
  | _ + 1, .UConst s _ => mixHash 5 (hash s)
  | _ + 1, .Var s _ => mixHash 6 (hash s)
  | _ + 1, .DtCons s _ i => mixHash (mixHash 7 (hash s)) (hash i)
  | _ + 1, .DtSel s _ i j => mixHash (mixHash (mixHash 8 (hash s)) (hash i)) (hash j)
  | _ + 1, .DtTester s _ i => mixHash (mixHash 9 (hash s)) (hash i)
  | n + 1, .ite c a b => mixHash (mixHash (mixHash 10 (smtHashD n c)) (smtHashD n a)) (smtHashD n b)
  | n + 1, .not x => mixHash 11 (smtHashD (n + 1) x)
  | n + 1, .or x y => mixHash (mixHash 12 (smtHashD n x)) (smtHashD n y)
  | n + 1, .and x y => mixHash (mixHash 13 (smtHashD (n - 1) x)) (smtHashD (n + 1) y)
  | n + 1, .imp x y => mixHash (mixHash 14 (smtHashD n x)) (smtHashD (n + 1) y)
  | n + 1, .eq x y => mixHash (mixHash 15 (smtHashD n x)) (smtHashD n y)
  | n + 1, .plus x y => mixHash (mixHash 16 (smtHashD n x)) (smtHashD n y)
  | n + 1, .neg x y => mixHash (mixHash 17 (smtHashD n x)) (smtHashD n y)
  | n + 1, .mult x y => mixHash (mixHash 18 (smtHashD n x)) (smtHashD n y)
  | n + 1, .lt x y => mixHash (mixHash 19 (smtHashD n x)) (smtHashD n y)
  | n + 1, .leq x y => mixHash (mixHash 20 (smtHashD n x)) (smtHashD n y)
  | n + 1, .gt x y => mixHash (mixHash 21 (smtHashD n x)) (smtHashD n y)
  | n + 1, .geq x y => mixHash (mixHash 22 (smtHashD n x)) (smtHashD n y)
  | n + 1, .select x y => mixHash (mixHash 23 (smtHashD n x)) (smtHashD n y)
  | n + 1, .store x y z => mixHash (mixHash (mixHash 24 (smtHashD n x)) (smtHashD n y)) (smtHashD n z)
  | n + 1, .uneg x => mixHash 25 (smtHashD n x)
  | n + 1, .set_singleton x => mixHash 26 (smtHashD n x)
  | n + 1, .set_union x y => mixHash (mixHash 27 (smtHashD n x)) (smtHashD n y)
  | n + 1, .set_inter x y => mixHash (mixHash 28 (smtHashD n x)) (smtHashD n y)
  | n + 1, .set_minus x y => mixHash (mixHash 29 (smtHashD n x)) (smtHashD n y)
  | n + 1, .set_member x y => mixHash (mixHash 30 (smtHashD n x)) (smtHashD n y)
  | n + 1, .set_subset x y => mixHash (mixHash 31 (smtHashD n x)) (smtHashD n y)
  | _ + 1, t => hash t.ctorIdx

/-- `smtHashD`, of the top 4 levels, which tell most terms apart, and which are few enough to read. -/
def smtHash (t : SmtTerm) : UInt64 := smtHashD 4 t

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

/-- `lookupOr`, with the literals in a table, computing `r` only where it has no value for `t`. -/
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

/-- Single-step equality neighbors of `x` from true equality literals in `K`, when `x` is of a
sort that has values and is not that of regular languages. -/
def eqNeighbors (K : List (SmtTerm × Bool)) (x : SmtTerm) : List SmtTerm :=
  if __smtx_typeof x ≠ .None ∧ __smtx_typeof x ≠ .RegLan then
    K.filterMap fun p => match p.2, p.1 with
      | true, .eq a b =>
        if a = x then some b else if b = x then some a else none
      | _, _ => none
  else []

/-- Bounded DFS over undirected true equality literals in `K` with a visited list. -/
def eqReachAux (K : List (SmtTerm × Bool)) : Nat → List SmtTerm → SmtTerm → SmtTerm → Bool
  | 0, _, x, y => decide (x = y)
  | n + 1, seen, x, y =>
    decide (x = y) ||
    if x ∈ seen then false
    else (eqNeighbors K x).any fun z => eqReachAux K n (x :: seen) z y

/-- Transitive reachability between `x` and `y` along true equality literals in `K`. -/
def eqReach (K : List (SmtTerm × Bool)) (x y : SmtTerm) : Bool :=
  eqReachAux K K.length [] x y

/-! `eqReach` follows each path without a repeated term, of which there may be exponentially many. The
compiled code instead adds the neighbors of the terms that are reached, round by round (`eqReachRounds`). -/

/-- `y` is `x`, or at most `n` equalities of `K` away from it. -/
def EqWalk (K : List (SmtTerm × Bool)) : Nat → SmtTerm → SmtTerm → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z ∈ eqNeighbors K x, EqWalk K n z y

theorem EqWalk.refl {K : List (SmtTerm × Bool)} : ∀ {n : Nat} {x : SmtTerm}, EqWalk K n x x
  | 0, _ => rfl
  | _ + 1, _ => .inl rfl

theorem EqWalk.succ {K : List (SmtTerm × Bool)} : ∀ {n : Nat} {x y : SmtTerm},
    EqWalk K n x y → EqWalk K (n + 1) x y
  | 0, _, _, h => .inl h
  | _ + 1, _, _, h => h.imp id fun ⟨z, hz, h⟩ => ⟨z, hz, h.succ⟩

theorem EqWalk.mono {K : List (SmtTerm × Bool)} {n m : Nat} {x y : SmtTerm} (h : EqWalk K n x y)
    (hle : n ≤ m) : EqWalk K m x y := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem eqWalk_of_reach {K : List (SmtTerm × Bool)} : ∀ {n : Nat} {seen : List SmtTerm} {x y : SmtTerm},
    eqReachAux K n seen x y = true → EqWalk K n x y
  | 0, _, _, _, h => by simpa [eqReachAux, EqWalk] using h
  | n + 1, seen, x, y, h => by
    simp only [eqReachAux, Bool.or_eq_true, decide_eq_true_eq] at h
    refine h.imp id fun h => ?_
    split at h
    · cases h
    · obtain ⟨z, hz, h⟩ := List.any_eq_true.mp h
      exact ⟨z, hz, eqWalk_of_reach h⟩

theorem eqReachAux_succ {K : List (SmtTerm × Bool)} : ∀ {n : Nat} {seen : List SmtTerm} {x y : SmtTerm},
    eqReachAux K n seen x y = true → eqReachAux K (n + 1) seen x y = true
  | 0, _, _, _, h => by
    simp only [eqReachAux, decide_eq_true_eq] at h
    simp [eqReachAux, h]
  | n + 1, seen, x, y, h => by
    rw [eqReachAux, Bool.or_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    split at h
    · cases h
    · next hs =>
      rw [ite_eq_right hs]
      obtain ⟨z, hz, h⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨z, hz, eqReachAux_succ h⟩

theorem eqReachAux_le {K : List (SmtTerm × Bool)} {n m : Nat} {seen : List SmtTerm} {x y : SmtTerm}
    (h : eqReachAux K n seen x y = true) (hle : n ≤ m) : eqReachAux K m seen x y = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact eqReachAux_succ ih

/-- A shortest walk repeats no term, so that `eqReachAux` finds it where the terms `seen` are farther away. -/
theorem reach_of_eqWalk {K : List (SmtTerm × Bool)} : ∀ {n : Nat} {seen : List SmtTerm} {x y : SmtTerm},
    EqWalk K n x y → (∀ s ∈ seen, ¬ EqWalk K n s y) → eqReachAux K n seen x y = true
  | 0, _, _, _, h, _ => by simpa [eqReachAux, EqWalk] using h
  | n + 1, seen, x, y, h, hs => by
    by_cases h0 : EqWalk K n x y
    · exact eqReachAux_succ (reach_of_eqWalk h0 fun s hm h => hs s hm h.succ)
    · rcases h with rfl | ⟨z, hz, hw⟩
      · exact absurd .refl h0
      · have hx : x ∉ seen := fun hm => hs x hm (.inr ⟨z, hz, hw⟩)
        simp only [eqReachAux, ite_eq_right hx, Bool.or_eq_true]
        refine .inr (List.any_eq_true.mpr ⟨z, hz, reach_of_eqWalk hw fun s hm => ?_⟩)
        rcases List.mem_cons.mp hm with rfl | hm
        · exact h0
        · exact fun h => hs s hm h.succ

/-- The term `y` is one of `xs`, or at most `n` equalities of `K` away from one: each round adds the new
neighbors of the terms, until there are none. -/
def eqReachRounds (K : List (SmtTerm × Bool)) (y : SmtTerm) : Nat → List SmtTerm → Bool
  | 0, xs => decide (y ∈ xs)
  | n + 1, xs => decide (y ∈ xs) ||
    let ys := (xs.flatMap (eqNeighbors K)).filter fun z => decide (z ∉ xs)
    !ys.isEmpty && eqReachRounds K y n (ys.eraseDups ++ xs)

/-- Walks from terms with no other neighbors stay among them. -/
theorem EqWalk.closed {K : List (SmtTerm × Bool)} {xs : List SmtTerm} (hc : ∀ x ∈ xs, ∀ z ∈ eqNeighbors K x, z ∈ xs) :
    ∀ {n : Nat} {x y : SmtTerm}, x ∈ xs → EqWalk K n x y → y ∈ xs
  | 0, _, _, hx, h => h ▸ hx
  | _ + 1, x, _, hx, h => h.elim (fun h => h ▸ hx) fun ⟨z, hz, h⟩ => h.closed hc (hc x hx z hz)

theorem eqReachRounds_iff {K : List (SmtTerm × Bool)} {y : SmtTerm} : ∀ {n : Nat} {xs : List SmtTerm},
    eqReachRounds K y n xs = true ↔ ∃ x ∈ xs, EqWalk K n x y
  | 0, xs => by simp [eqReachRounds, EqWalk]
  | n + 1, xs => by
    have hm : ∀ z, z ∈ (xs.flatMap (eqNeighbors K)).filter (fun z => decide (z ∉ xs)) ↔
        (∃ x ∈ xs, z ∈ eqNeighbors K x) ∧ z ∉ xs := by simp
    simp only [eqReachRounds, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
    generalize (xs.flatMap (eqNeighbors K)).filter (fun z => decide (z ∉ xs)) = ys at hm
    rw [eqReachRounds_iff]
    constructor
    · rintro (h | ⟨-, x, hx, hw⟩)
      · exact ⟨y, h, .refl⟩
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨⟨u, hu, hz⟩, -⟩ := (hm x).mp (List.mem_eraseDups.mp hx)
          exact ⟨u, hu, .inr ⟨x, hz, hw⟩⟩
        · exact ⟨x, hx, hw.succ⟩
    · rintro ⟨x, hx, hw⟩
      cases ys with
      | nil =>
        refine .inl (hw.closed (xs := xs) (fun u hu z hz => Classical.byContradiction fun hn => ?_) hx)
        exact absurd ((hm z).mpr ⟨⟨u, hu, hz⟩, hn⟩) (by simp)
      | cons w ys =>
        rcases hw with rfl | ⟨z, hz, hw⟩
        · exact .inl hx
        · refine .inr ⟨rfl, z, List.mem_append.mpr ?_, hw⟩
          by_cases hzx : z ∈ xs
          · exact .inr hzx
          · exact .inl (List.mem_eraseDups.mpr ((hm z).mpr ⟨⟨x, hx, hz⟩, hzx⟩))

/-- `eqReach`, by `eqReachRounds`. -/
def eqReachFast (K : List (SmtTerm × Bool)) (x y : SmtTerm) : Bool := eqReachRounds K y K.length [x]

@[csimp] theorem eqReach_eq_fast : @eqReach = @eqReachFast := by
  funext K x y
  rw [Bool.eq_iff_iff, eqReachFast, eqReachRounds_iff]
  exact ⟨fun h => ⟨x, by simp, eqWalk_of_reach h⟩, fun ⟨_, hx, h⟩ =>
    reach_of_eqWalk (List.mem_singleton.mp hx ▸ h) (by simp)⟩

theorem eqNeighbors_mem {K : List (SmtTerm × Bool)} {x y : SmtTerm}
    (h : y ∈ eqNeighbors K x) :
    __smtx_typeof x ≠ .None ∧ __smtx_typeof x ≠ .RegLan ∧
      ((SmtTerm.eq x y, true) ∈ K ∨ (SmtTerm.eq y x, true) ∈ K) := by
  unfold eqNeighbors at h
  by_cases ht : __smtx_typeof x ≠ .None ∧ __smtx_typeof x ≠ .RegLan
  · rw [ite_eq_left ht] at h
    obtain ⟨⟨t, b⟩, hp, hpy⟩ := List.mem_filterMap.mp h
    refine ⟨ht.1, ht.2, ?_⟩
    cases b
    · cases hpy
    · cases t
      case eq a c =>
        dsimp only at hpy
        by_cases ha : a = x
        · rw [ite_eq_left ha] at hpy; injection hpy with hcy; rw [ha, hcy] at hp; exact Or.inl hp
        · rw [ite_eq_right ha] at hpy
          by_cases hb : c = x
          · rw [ite_eq_left hb] at hpy; injection hpy with hay; rw [hb, hay] at hp; exact Or.inr hp
          · rw [ite_eq_right hb] at hpy; cases hpy
      all_goals cases hpy
  · rw [ite_eq_right ht] at h; cases h

/-- `x` and `y` have the same value in each model where the literals `K` have their values: they
are the same term, or `eqReach` connects them along true equality literals of `K` (at a sort that
has values and is not that of regular languages), or they are applications of the same function, or
of functions that have the same value and are not selectors or testers, to arguments that have the
same value. -/
def congB (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm → Bool
  | .Apply f a, y =>
    decide (SmtTerm.Apply f a = y) || eqReach K (.Apply f a) y ||
      match y with
      | .Apply g b => (decide (f = g) || (plainHead f && plainHead g && congB K f g)) && congB K a b
      | _ => false
  | x, y => decide (x = y) || eqReach K x y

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
  let calls := (r.typingCalls.filter ctx.contains).filterMap defBinding
  r.instances.flatMap fun (defs, cs) =>
    let σ := (defs.filter ctx.contains).filterMap defBinding ++ calls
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
  let ndefs := (Std.HashSet.ofList ((r.instances.flatMap (·.1)).filter ctx.contains)).size
  let nprop := (checked.defined.map List.length).sum
  let left := r.facts.length - unf - byInst - direct
  let query := r.base.length - r.expressions - r.completeBase
  return s!"{r.facts.length} facts: {unf} by unfolding, {byInst} by instances, " ++
    s!"{direct} directly [{fmt done}], {left} remain [{fmt remain}]; " ++
    s!"{ndefs} of {nprop} definitions of local symbols kept; " ++
    s!"base: {query} of the query, {r.expressions} of {checked.expressions.length} " ++
    s!"source expressions, {r.completeBase} of {checked.complete.length} completeness " ++
    s!"assumptions"

/-- The facts of `r` that remain, with their kinds and clauses. -/
def TermSteps.remaining (r : TermSteps) : List (String × Sexp) :=
  let inst := Std.HashSet.ofList r.instanceFacts
  ((r.facts.zip r.kinds).filter fun (t, _) =>
    !unfoldB r.equations t && !inst.contains t && !r.verified t).map (·.2)

end Inox
