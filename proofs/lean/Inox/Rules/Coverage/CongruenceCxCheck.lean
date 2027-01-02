/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.CongruenceCx
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Deciding the premises of `Congruence` and `Holds` at counterexamples

`CongCx` and `HoldsCx` ask for closures `σ` that make one quantifier another. They are found by
walking both quantifiers together (`constPairs`), which gives the term that stands for each
constant, so that the premises are decided: `congCxB_iff` and `holdsCxB_iff`.
-/

-- `_at_purify` and the like are constructors of the terms of Logos
set_option linter.internalConstructors false

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- The constants of the first term, each with the term that the second has in its place. -/
def constPairs : SmtTerm → SmtTerm → List (native_String × SmtType × SmtTerm)
  | .Apply x1 x2, t => match t with
    | .Apply y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .UConst s T, t => [(s, T, t)]
  | .ite x1 x2 x3, t => match t with
    | .ite y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .not x1, t => match t with
    | .not y1 => constPairs x1 y1
    | _ => []
  | .or x1 x2, t => match t with
    | .or y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .and x1 x2, t => match t with
    | .and y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .imp x1 x2, t => match t with
    | .imp y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .xor x1 x2, t => match t with
    | .xor y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .eq x1 x2, t => match t with
    | .eq y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | ._at_purify x1, t => match t with
    | ._at_purify y1 => constPairs x1 y1
    | _ => []
  | .plus x1 x2, t => match t with
    | .plus y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .neg x1 x2, t => match t with
    | .neg y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .mult x1 x2, t => match t with
    | .mult y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .lt x1 x2, t => match t with
    | .lt y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .leq x1 x2, t => match t with
    | .leq y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .gt x1 x2, t => match t with
    | .gt y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .geq x1 x2, t => match t with
    | .geq y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .to_real x1, t => match t with
    | .to_real y1 => constPairs x1 y1
    | _ => []
  | .to_int x1, t => match t with
    | .to_int y1 => constPairs x1 y1
    | _ => []
  | .is_int x1, t => match t with
    | .is_int y1 => constPairs x1 y1
    | _ => []
  | .abs x1, t => match t with
    | .abs y1 => constPairs x1 y1
    | _ => []
  | .uneg x1, t => match t with
    | .uneg y1 => constPairs x1 y1
    | _ => []
  | .div x1 x2, t => match t with
    | .div y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .mod x1 x2, t => match t with
    | .mod y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .divisible x1 x2, t => match t with
    | .divisible y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .int_pow2 x1, t => match t with
    | .int_pow2 y1 => constPairs x1 y1
    | _ => []
  | .int_log2 x1, t => match t with
    | .int_log2 y1 => constPairs x1 y1
    | _ => []
  | .div_total x1 x2, t => match t with
    | .div_total y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .mod_total x1 x2, t => match t with
    | .mod_total y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .select x1 x2, t => match t with
    | .select y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .store x1 x2 x3, t => match t with
    | .store y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .map_diff x1 x2, t => match t with
    | .map_diff y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .concat x1 x2, t => match t with
    | .concat y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .extract x1 x2 x3, t => match t with
    | .extract y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .repeat x1 x2, t => match t with
    | .repeat y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvnot x1, t => match t with
    | .bvnot y1 => constPairs x1 y1
    | _ => []
  | .bvand x1 x2, t => match t with
    | .bvand y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvor x1 x2, t => match t with
    | .bvor y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvnand x1 x2, t => match t with
    | .bvnand y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvnor x1 x2, t => match t with
    | .bvnor y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvxor x1 x2, t => match t with
    | .bvxor y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvxnor x1 x2, t => match t with
    | .bvxnor y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvcomp x1 x2, t => match t with
    | .bvcomp y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvneg x1, t => match t with
    | .bvneg y1 => constPairs x1 y1
    | _ => []
  | .bvadd x1 x2, t => match t with
    | .bvadd y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvmul x1 x2, t => match t with
    | .bvmul y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvudiv x1 x2, t => match t with
    | .bvudiv y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvurem x1 x2, t => match t with
    | .bvurem y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsub x1 x2, t => match t with
    | .bvsub y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsdiv x1 x2, t => match t with
    | .bvsdiv y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsrem x1 x2, t => match t with
    | .bvsrem y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsmod x1 x2, t => match t with
    | .bvsmod y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvult x1 x2, t => match t with
    | .bvult y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvule x1 x2, t => match t with
    | .bvule y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvugt x1 x2, t => match t with
    | .bvugt y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvuge x1 x2, t => match t with
    | .bvuge y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvslt x1 x2, t => match t with
    | .bvslt y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsle x1 x2, t => match t with
    | .bvsle y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsgt x1 x2, t => match t with
    | .bvsgt y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsge x1 x2, t => match t with
    | .bvsge y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvshl x1 x2, t => match t with
    | .bvshl y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvlshr x1 x2, t => match t with
    | .bvlshr y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvashr x1 x2, t => match t with
    | .bvashr y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .zero_extend x1 x2, t => match t with
    | .zero_extend y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .sign_extend x1 x2, t => match t with
    | .sign_extend y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .rotate_left x1 x2, t => match t with
    | .rotate_left y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .rotate_right x1 x2, t => match t with
    | .rotate_right y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvuaddo x1 x2, t => match t with
    | .bvuaddo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvnego x1, t => match t with
    | .bvnego y1 => constPairs x1 y1
    | _ => []
  | .bvsaddo x1 x2, t => match t with
    | .bvsaddo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvumulo x1 x2, t => match t with
    | .bvumulo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsmulo x1 x2, t => match t with
    | .bvsmulo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvusubo x1 x2, t => match t with
    | .bvusubo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvssubo x1 x2, t => match t with
    | .bvssubo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .bvsdivo x1 x2, t => match t with
    | .bvsdivo y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_len x1, t => match t with
    | .str_len y1 => constPairs x1 y1
    | _ => []
  | .str_concat x1 x2, t => match t with
    | .str_concat y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_substr x1 x2 x3, t => match t with
    | .str_substr y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_contains x1 x2, t => match t with
    | .str_contains y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_replace x1 x2 x3, t => match t with
    | .str_replace y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_indexof x1 x2 x3, t => match t with
    | .str_indexof y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_at x1 x2, t => match t with
    | .str_at y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_prefixof x1 x2, t => match t with
    | .str_prefixof y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_suffixof x1 x2, t => match t with
    | .str_suffixof y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_rev x1, t => match t with
    | .str_rev y1 => constPairs x1 y1
    | _ => []
  | .str_update x1 x2 x3, t => match t with
    | .str_update y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_to_lower x1, t => match t with
    | .str_to_lower y1 => constPairs x1 y1
    | _ => []
  | .str_to_upper x1, t => match t with
    | .str_to_upper y1 => constPairs x1 y1
    | _ => []
  | .str_to_code x1, t => match t with
    | .str_to_code y1 => constPairs x1 y1
    | _ => []
  | .str_from_code x1, t => match t with
    | .str_from_code y1 => constPairs x1 y1
    | _ => []
  | .str_is_digit x1, t => match t with
    | .str_is_digit y1 => constPairs x1 y1
    | _ => []
  | .str_to_int x1, t => match t with
    | .str_to_int y1 => constPairs x1 y1
    | _ => []
  | .str_from_int x1, t => match t with
    | .str_from_int y1 => constPairs x1 y1
    | _ => []
  | .str_lt x1 x2, t => match t with
    | .str_lt y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_leq x1 x2, t => match t with
    | .str_leq y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_replace_all x1 x2 x3, t => match t with
    | .str_replace_all y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_replace_re x1 x2 x3, t => match t with
    | .str_replace_re y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_replace_re_all x1 x2 x3, t => match t with
    | .str_replace_re_all y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_indexof_re x1 x2 x3, t => match t with
    | .str_indexof_re y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_to_re x1, t => match t with
    | .str_to_re y1 => constPairs x1 y1
    | _ => []
  | .re_mult x1, t => match t with
    | .re_mult y1 => constPairs x1 y1
    | _ => []
  | .re_plus x1, t => match t with
    | .re_plus y1 => constPairs x1 y1
    | _ => []
  | .re_exp x1 x2, t => match t with
    | .re_exp y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .re_opt x1, t => match t with
    | .re_opt y1 => constPairs x1 y1
    | _ => []
  | .re_comp x1, t => match t with
    | .re_comp y1 => constPairs x1 y1
    | _ => []
  | .re_range x1 x2, t => match t with
    | .re_range y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .re_concat x1 x2, t => match t with
    | .re_concat y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .re_inter x1 x2, t => match t with
    | .re_inter y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .re_union x1 x2, t => match t with
    | .re_union y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .re_diff x1 x2, t => match t with
    | .re_diff y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .re_loop x1 x2 x3, t => match t with
    | .re_loop y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .str_in_re x1 x2, t => match t with
    | .str_in_re y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .seq_unit x1, t => match t with
    | .seq_unit y1 => constPairs x1 y1
    | _ => []
  | .seq_nth x1 x2, t => match t with
    | .seq_nth y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .str_indexof_re_split x1 x2 x3, t => match t with
    | .str_indexof_re_split y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .seq_diff x1 x2, t => match t with
    | .seq_diff y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | ._at_strings_occur_index x1 x2 x3, t => match t with
    | ._at_strings_occur_index y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | ._at_strings_occur_index_re x1 x2 x3, t => match t with
    | ._at_strings_occur_index_re y1 y2 y3 => constPairs x1 y1 ++ constPairs x2 y2 ++ constPairs x3 y3
    | _ => []
  | .choice _ _ x3, t => match t with
    | .choice _ _ y3 => constPairs x3 y3
    | _ => []
  | .set_singleton x1, t => match t with
    | .set_singleton y1 => constPairs x1 y1
    | _ => []
  | .set_union x1 x2, t => match t with
    | .set_union y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .set_inter x1 x2, t => match t with
    | .set_inter y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .set_minus x1 x2, t => match t with
    | .set_minus y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .set_member x1 x2, t => match t with
    | .set_member y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .set_subset x1 x2, t => match t with
    | .set_subset y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .qdiv x1 x2, t => match t with
    | .qdiv y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .qdiv_total x1 x2, t => match t with
    | .qdiv_total y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .«forall» _ _ x3, t => match t with
    | .«forall» _ _ y3 => constPairs x3 y3
    | _ => []
  | .«exists» _ _ x3, t => match t with
    | .«exists» _ _ y3 => constPairs x3 y3
    | _ => []
  | .bind _ _ x3 x4, t => match t with
    | .bind _ _ y3 y4 => constPairs x3 y3 ++ constPairs x4 y4
    | _ => []
  | .int_to_bv x1 x2, t => match t with
    | .int_to_bv y1 y2 => constPairs x1 y1 ++ constPairs x2 y2
    | _ => []
  | .ubv_to_int x1, t => match t with
    | .ubv_to_int y1 => constPairs x1 y1
    | _ => []
  | .sbv_to_int x1, t => match t with
    | .sbv_to_int y1 => constPairs x1 y1
    | _ => []
  | _, _ => []

theorem substConst_self_or {σ : List (native_String × SmtType × SmtTerm)} {s : native_String}
    {T : SmtType} : (s, T, substConst σ s T) ∈ σ ∨ substConst σ s T = .UConst s T := by
  unfold substConst
  split
  · next e he =>
    have h1 := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact .inl (List.mem_of_find?_eq_some he)
  · exact .inr rfl

/-- The pairs of a term and of what `σ` makes of it are those of `σ`. -/
theorem constPairs_subst {σ : List (native_String × SmtType × SmtTerm)} :
    ∀ (t : SmtTerm), ∀ e ∈ constPairs t (substSmt σ t), e.2.2 = substConst σ e.1 e.2.1
  | .None, _, he => absurd he List.not_mem_nil
  | .Boolean _, _, he => absurd he List.not_mem_nil
  | .Numeral _, _, he => absurd he List.not_mem_nil
  | .Rational _, _, he => absurd he List.not_mem_nil
  | .String _, _, he => absurd he List.not_mem_nil
  | .Binary _ _, _, he => absurd he List.not_mem_nil
  | .Apply x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .Var _ _, _, he => absurd he List.not_mem_nil
  | .DtCons _ _ _, _, he => absurd he List.not_mem_nil
  | .DtSel _ _ _ _, _, he => absurd he List.not_mem_nil
  | .DtTester _ _ _, _, he => absurd he List.not_mem_nil
  | .UConst _ _, e, he => by cases List.mem_singleton.mp he; rfl
  | .ite x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .not x1, e, he => constPairs_subst x1 e he
  | .or x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .and x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .imp x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .xor x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .eq x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | ._at_purify x1, e, he => constPairs_subst x1 e he
  | .plus x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .neg x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .mult x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .lt x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .leq x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .gt x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .geq x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .to_real x1, e, he => constPairs_subst x1 e he
  | .to_int x1, e, he => constPairs_subst x1 e he
  | .is_int x1, e, he => constPairs_subst x1 e he
  | .abs x1, e, he => constPairs_subst x1 e he
  | .uneg x1, e, he => constPairs_subst x1 e he
  | .div x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .mod x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .divisible x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .int_pow2 x1, e, he => constPairs_subst x1 e he
  | .int_log2 x1, e, he => constPairs_subst x1 e he
  | .div_total x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .mod_total x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .select x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .store x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .map_diff x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .concat x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .extract x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .repeat x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvnot x1, e, he => constPairs_subst x1 e he
  | .bvand x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvor x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvnand x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvnor x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvxor x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvxnor x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvcomp x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvneg x1, e, he => constPairs_subst x1 e he
  | .bvadd x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvmul x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvudiv x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvurem x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsub x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsdiv x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsrem x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsmod x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvult x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvule x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvugt x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvuge x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvslt x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsle x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsgt x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsge x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvshl x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvlshr x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvashr x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .zero_extend x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .sign_extend x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .rotate_left x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .rotate_right x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvuaddo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvnego x1, e, he => constPairs_subst x1 e he
  | .bvsaddo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvumulo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsmulo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvusubo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvssubo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .bvsdivo x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .seq_empty _, _, he => absurd he List.not_mem_nil
  | .str_len x1, e, he => constPairs_subst x1 e he
  | .str_concat x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_substr x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_contains x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_replace x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_indexof x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_at x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_prefixof x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_suffixof x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_rev x1, e, he => constPairs_subst x1 e he
  | .str_update x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_to_lower x1, e, he => constPairs_subst x1 e he
  | .str_to_upper x1, e, he => constPairs_subst x1 e he
  | .str_to_code x1, e, he => constPairs_subst x1 e he
  | .str_from_code x1, e, he => constPairs_subst x1 e he
  | .str_is_digit x1, e, he => constPairs_subst x1 e he
  | .str_to_int x1, e, he => constPairs_subst x1 e he
  | .str_from_int x1, e, he => constPairs_subst x1 e he
  | .str_lt x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_leq x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_replace_all x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_replace_re x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_replace_re_all x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_indexof_re x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .re_allchar, _, he => absurd he List.not_mem_nil
  | .re_none, _, he => absurd he List.not_mem_nil
  | .re_all, _, he => absurd he List.not_mem_nil
  | .str_to_re x1, e, he => constPairs_subst x1 e he
  | .re_mult x1, e, he => constPairs_subst x1 e he
  | .re_plus x1, e, he => constPairs_subst x1 e he
  | .re_exp x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .re_opt x1, e, he => constPairs_subst x1 e he
  | .re_comp x1, e, he => constPairs_subst x1 e he
  | .re_range x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .re_concat x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .re_inter x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .re_union x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .re_diff x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .re_loop x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .str_in_re x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .seq_unit x1, e, he => constPairs_subst x1 e he
  | .seq_nth x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .str_indexof_re_split x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .seq_diff x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | ._at_strings_occur_index x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | ._at_strings_occur_index_re x1 x2 x3, e, he => (List.mem_append.mp he).elim (fun he => (List.mem_append.mp he).elim
      (constPairs_subst x1 e) (constPairs_subst x2 e)) (constPairs_subst x3 e)
  | .choice _ _ x3, e, he => constPairs_subst x3 e he
  | .set_empty _, _, he => absurd he List.not_mem_nil
  | .set_singleton x1, e, he => constPairs_subst x1 e he
  | .set_union x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .set_inter x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .set_minus x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .set_member x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .set_subset x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .qdiv x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .qdiv_total x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .«forall» _ _ x3, e, he => constPairs_subst x3 e he
  | .«exists» _ _ x3, e, he => constPairs_subst x3 e he
  | .bind _ _ x3 x4, e, he => (List.mem_append.mp he).elim (constPairs_subst x3 e) (constPairs_subst x4 e)
  | .int_to_bv x1 x2, e, he => (List.mem_append.mp he).elim (constPairs_subst x1 e) (constPairs_subst x2 e)
  | .ubv_to_int x1, e, he => constPairs_subst x1 e he
  | .sbv_to_int x1, e, he => constPairs_subst x1 e he

theorem congr3 {α β γ δ : Type} (f : α → β → γ → δ) {a a' : α} {b b' : β} {c c' : γ} (h1 : a = a')
    (h2 : b = b') (h3 : c = c') : f a b c = f a' b' c' := by rw [h1, h2, h3]

theorem agree_left {α : Type} {P : α → Prop} {l l' : List α} (h : ∀ e ∈ l ++ l', P e) : ∀ e ∈ l, P e :=
  fun e he => h e (List.mem_append_left _ he)

theorem agree_right {α : Type} {P : α → Prop} {l l' : List α} (h : ∀ e ∈ l ++ l', P e) : ∀ e ∈ l', P e :=
  fun e he => h e (List.mem_append_right _ he)

/-- Substitutions that agree on the constants of a term make the same of it. -/
theorem substSmt_agree {σ σ' : List (native_String × SmtType × SmtTerm)} : ∀ (t : SmtTerm),
    (∀ e ∈ constPairs t (substSmt σ t), substConst σ' e.1 e.2.1 = e.2.2) →
    substSmt σ' t = substSmt σ t
  | .None, _ => rfl
  | .Boolean _, _ => rfl
  | .Numeral _, _ => rfl
  | .Rational _, _ => rfl
  | .String _, _ => rfl
  | .Binary _ _, _ => rfl
  | .Apply x1 x2, h =>
    congrArg₂ SmtTerm.Apply (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .Var _ _, _ => rfl
  | .DtCons _ _ _, _ => rfl
  | .DtSel _ _ _ _, _ => rfl
  | .DtTester _ _ _, _ => rfl
  | .UConst _ _, h => h _ (List.mem_singleton_self _)
  | .ite x1 x2 x3, h =>
    congr3 SmtTerm.ite (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .not x1, h => congrArg SmtTerm.not (substSmt_agree x1 h)
  | .or x1 x2, h =>
    congrArg₂ SmtTerm.or (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .and x1 x2, h =>
    congrArg₂ SmtTerm.and (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .imp x1 x2, h =>
    congrArg₂ SmtTerm.imp (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .xor x1 x2, h =>
    congrArg₂ SmtTerm.xor (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .eq x1 x2, h =>
    congrArg₂ SmtTerm.eq (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | ._at_purify x1, h => congrArg SmtTerm._at_purify (substSmt_agree x1 h)
  | .plus x1 x2, h =>
    congrArg₂ SmtTerm.plus (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .neg x1 x2, h =>
    congrArg₂ SmtTerm.neg (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .mult x1 x2, h =>
    congrArg₂ SmtTerm.mult (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .lt x1 x2, h =>
    congrArg₂ SmtTerm.lt (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .leq x1 x2, h =>
    congrArg₂ SmtTerm.leq (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .gt x1 x2, h =>
    congrArg₂ SmtTerm.gt (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .geq x1 x2, h =>
    congrArg₂ SmtTerm.geq (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .to_real x1, h => congrArg SmtTerm.to_real (substSmt_agree x1 h)
  | .to_int x1, h => congrArg SmtTerm.to_int (substSmt_agree x1 h)
  | .is_int x1, h => congrArg SmtTerm.is_int (substSmt_agree x1 h)
  | .abs x1, h => congrArg SmtTerm.abs (substSmt_agree x1 h)
  | .uneg x1, h => congrArg SmtTerm.uneg (substSmt_agree x1 h)
  | .div x1 x2, h =>
    congrArg₂ SmtTerm.div (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .mod x1 x2, h =>
    congrArg₂ SmtTerm.mod (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .divisible x1 x2, h =>
    congrArg₂ SmtTerm.divisible (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .int_pow2 x1, h => congrArg SmtTerm.int_pow2 (substSmt_agree x1 h)
  | .int_log2 x1, h => congrArg SmtTerm.int_log2 (substSmt_agree x1 h)
  | .div_total x1 x2, h =>
    congrArg₂ SmtTerm.div_total (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .mod_total x1 x2, h =>
    congrArg₂ SmtTerm.mod_total (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .select x1 x2, h =>
    congrArg₂ SmtTerm.select (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .store x1 x2 x3, h =>
    congr3 SmtTerm.store (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .map_diff x1 x2, h =>
    congrArg₂ SmtTerm.map_diff (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .concat x1 x2, h =>
    congrArg₂ SmtTerm.concat (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .extract x1 x2 x3, h =>
    congr3 SmtTerm.extract (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .repeat x1 x2, h =>
    congrArg₂ SmtTerm.repeat (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvnot x1, h => congrArg SmtTerm.bvnot (substSmt_agree x1 h)
  | .bvand x1 x2, h =>
    congrArg₂ SmtTerm.bvand (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvor x1 x2, h =>
    congrArg₂ SmtTerm.bvor (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvnand x1 x2, h =>
    congrArg₂ SmtTerm.bvnand (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvnor x1 x2, h =>
    congrArg₂ SmtTerm.bvnor (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvxor x1 x2, h =>
    congrArg₂ SmtTerm.bvxor (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvxnor x1 x2, h =>
    congrArg₂ SmtTerm.bvxnor (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvcomp x1 x2, h =>
    congrArg₂ SmtTerm.bvcomp (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvneg x1, h => congrArg SmtTerm.bvneg (substSmt_agree x1 h)
  | .bvadd x1 x2, h =>
    congrArg₂ SmtTerm.bvadd (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvmul x1 x2, h =>
    congrArg₂ SmtTerm.bvmul (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvudiv x1 x2, h =>
    congrArg₂ SmtTerm.bvudiv (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvurem x1 x2, h =>
    congrArg₂ SmtTerm.bvurem (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsub x1 x2, h =>
    congrArg₂ SmtTerm.bvsub (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsdiv x1 x2, h =>
    congrArg₂ SmtTerm.bvsdiv (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsrem x1 x2, h =>
    congrArg₂ SmtTerm.bvsrem (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsmod x1 x2, h =>
    congrArg₂ SmtTerm.bvsmod (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvult x1 x2, h =>
    congrArg₂ SmtTerm.bvult (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvule x1 x2, h =>
    congrArg₂ SmtTerm.bvule (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvugt x1 x2, h =>
    congrArg₂ SmtTerm.bvugt (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvuge x1 x2, h =>
    congrArg₂ SmtTerm.bvuge (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvslt x1 x2, h =>
    congrArg₂ SmtTerm.bvslt (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsle x1 x2, h =>
    congrArg₂ SmtTerm.bvsle (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsgt x1 x2, h =>
    congrArg₂ SmtTerm.bvsgt (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsge x1 x2, h =>
    congrArg₂ SmtTerm.bvsge (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvshl x1 x2, h =>
    congrArg₂ SmtTerm.bvshl (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvlshr x1 x2, h =>
    congrArg₂ SmtTerm.bvlshr (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvashr x1 x2, h =>
    congrArg₂ SmtTerm.bvashr (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .zero_extend x1 x2, h =>
    congrArg₂ SmtTerm.zero_extend (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .sign_extend x1 x2, h =>
    congrArg₂ SmtTerm.sign_extend (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .rotate_left x1 x2, h =>
    congrArg₂ SmtTerm.rotate_left (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .rotate_right x1 x2, h =>
    congrArg₂ SmtTerm.rotate_right (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvuaddo x1 x2, h =>
    congrArg₂ SmtTerm.bvuaddo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvnego x1, h => congrArg SmtTerm.bvnego (substSmt_agree x1 h)
  | .bvsaddo x1 x2, h =>
    congrArg₂ SmtTerm.bvsaddo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvumulo x1 x2, h =>
    congrArg₂ SmtTerm.bvumulo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsmulo x1 x2, h =>
    congrArg₂ SmtTerm.bvsmulo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvusubo x1 x2, h =>
    congrArg₂ SmtTerm.bvusubo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvssubo x1 x2, h =>
    congrArg₂ SmtTerm.bvssubo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .bvsdivo x1 x2, h =>
    congrArg₂ SmtTerm.bvsdivo (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .seq_empty _, _ => rfl
  | .str_len x1, h => congrArg SmtTerm.str_len (substSmt_agree x1 h)
  | .str_concat x1 x2, h =>
    congrArg₂ SmtTerm.str_concat (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_substr x1 x2 x3, h =>
    congr3 SmtTerm.str_substr (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_contains x1 x2, h =>
    congrArg₂ SmtTerm.str_contains (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_replace x1 x2 x3, h =>
    congr3 SmtTerm.str_replace (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_indexof x1 x2 x3, h =>
    congr3 SmtTerm.str_indexof (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_at x1 x2, h =>
    congrArg₂ SmtTerm.str_at (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_prefixof x1 x2, h =>
    congrArg₂ SmtTerm.str_prefixof (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_suffixof x1 x2, h =>
    congrArg₂ SmtTerm.str_suffixof (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_rev x1, h => congrArg SmtTerm.str_rev (substSmt_agree x1 h)
  | .str_update x1 x2 x3, h =>
    congr3 SmtTerm.str_update (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_to_lower x1, h => congrArg SmtTerm.str_to_lower (substSmt_agree x1 h)
  | .str_to_upper x1, h => congrArg SmtTerm.str_to_upper (substSmt_agree x1 h)
  | .str_to_code x1, h => congrArg SmtTerm.str_to_code (substSmt_agree x1 h)
  | .str_from_code x1, h => congrArg SmtTerm.str_from_code (substSmt_agree x1 h)
  | .str_is_digit x1, h => congrArg SmtTerm.str_is_digit (substSmt_agree x1 h)
  | .str_to_int x1, h => congrArg SmtTerm.str_to_int (substSmt_agree x1 h)
  | .str_from_int x1, h => congrArg SmtTerm.str_from_int (substSmt_agree x1 h)
  | .str_lt x1 x2, h =>
    congrArg₂ SmtTerm.str_lt (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_leq x1 x2, h =>
    congrArg₂ SmtTerm.str_leq (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_replace_all x1 x2 x3, h =>
    congr3 SmtTerm.str_replace_all (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_replace_re x1 x2 x3, h =>
    congr3 SmtTerm.str_replace_re (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_replace_re_all x1 x2 x3, h =>
    congr3 SmtTerm.str_replace_re_all (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_indexof_re x1 x2 x3, h =>
    congr3 SmtTerm.str_indexof_re (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .re_allchar, _ => rfl
  | .re_none, _ => rfl
  | .re_all, _ => rfl
  | .str_to_re x1, h => congrArg SmtTerm.str_to_re (substSmt_agree x1 h)
  | .re_mult x1, h => congrArg SmtTerm.re_mult (substSmt_agree x1 h)
  | .re_plus x1, h => congrArg SmtTerm.re_plus (substSmt_agree x1 h)
  | .re_exp x1 x2, h =>
    congrArg₂ SmtTerm.re_exp (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .re_opt x1, h => congrArg SmtTerm.re_opt (substSmt_agree x1 h)
  | .re_comp x1, h => congrArg SmtTerm.re_comp (substSmt_agree x1 h)
  | .re_range x1 x2, h =>
    congrArg₂ SmtTerm.re_range (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .re_concat x1 x2, h =>
    congrArg₂ SmtTerm.re_concat (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .re_inter x1 x2, h =>
    congrArg₂ SmtTerm.re_inter (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .re_union x1 x2, h =>
    congrArg₂ SmtTerm.re_union (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .re_diff x1 x2, h =>
    congrArg₂ SmtTerm.re_diff (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .re_loop x1 x2 x3, h =>
    congr3 SmtTerm.re_loop (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .str_in_re x1 x2, h =>
    congrArg₂ SmtTerm.str_in_re (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .seq_unit x1, h => congrArg SmtTerm.seq_unit (substSmt_agree x1 h)
  | .seq_nth x1 x2, h =>
    congrArg₂ SmtTerm.seq_nth (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .str_indexof_re_split x1 x2 x3, h =>
    congr3 SmtTerm.str_indexof_re_split (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .seq_diff x1 x2, h =>
    congrArg₂ SmtTerm.seq_diff (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | ._at_strings_occur_index x1 x2 x3, h =>
    congr3 SmtTerm._at_strings_occur_index (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | ._at_strings_occur_index_re x1 x2 x3, h =>
    congr3 SmtTerm._at_strings_occur_index_re (substSmt_agree x1 (agree_left (agree_left h)))
      (substSmt_agree x2 (agree_right (agree_left h))) (substSmt_agree x3 (agree_right h))
  | .choice x1 x2 x3, h => congrArg (SmtTerm.choice x1 x2) (substSmt_agree x3 h)
  | .set_empty _, _ => rfl
  | .set_singleton x1, h => congrArg SmtTerm.set_singleton (substSmt_agree x1 h)
  | .set_union x1 x2, h =>
    congrArg₂ SmtTerm.set_union (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .set_inter x1 x2, h =>
    congrArg₂ SmtTerm.set_inter (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .set_minus x1 x2, h =>
    congrArg₂ SmtTerm.set_minus (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .set_member x1 x2, h =>
    congrArg₂ SmtTerm.set_member (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .set_subset x1 x2, h =>
    congrArg₂ SmtTerm.set_subset (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .qdiv x1 x2, h =>
    congrArg₂ SmtTerm.qdiv (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .qdiv_total x1 x2, h =>
    congrArg₂ SmtTerm.qdiv_total (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .«forall» x1 x2 x3, h => congrArg (SmtTerm.«forall» x1 x2) (substSmt_agree x3 h)
  | .«exists» x1 x2 x3, h => congrArg (SmtTerm.«exists» x1 x2) (substSmt_agree x3 h)
  | .bind x1 x2 x3 x4, h =>
    congrArg₂ (SmtTerm.bind x1 x2) (substSmt_agree x3 (agree_left h)) (substSmt_agree x4 (agree_right h))
  | .int_to_bv x1 x2, h =>
    congrArg₂ SmtTerm.int_to_bv (substSmt_agree x1 (agree_left h)) (substSmt_agree x2 (agree_right h))
  | .ubv_to_int x1, h => congrArg SmtTerm.ubv_to_int (substSmt_agree x1 h)
  | .sbv_to_int x1, h => congrArg SmtTerm.sbv_to_int (substSmt_agree x1 h)

/-- The pairs that are not a constant with itself. -/
def closurePairs (ps : List (native_String × SmtType × SmtTerm)) :
    List (native_String × SmtType × SmtTerm) :=
  ps.filter fun e => !decide (e.2.2 = .UConst e.1 e.2.1)

/-- The closures read from pairs of `σ` are bindings of `σ`, and bind their constants as it does. -/
theorem closurePairs_of {σ ps : List (native_String × SmtType × SmtTerm)}
    (h : ∀ e ∈ ps, e.2.2 = substConst σ e.1 e.2.1) :
    (∀ e ∈ closurePairs ps, e ∈ σ) ∧
      ∀ e ∈ ps, substConst (closurePairs ps) e.1 e.2.1 = e.2.2 := by
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨he, hn⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hn
    obtain ⟨s, T, u⟩ := e
    have hu := h _ he
    simp only at hu hn
    subst hu
    exact substConst_self_or.resolve_right hn
  · rcases substConst_self_or (σ := closurePairs ps) (s := e.1) (T := e.2.1) with hm | hm
    · exact (h _ (List.mem_filter.mp hm).1).trans (h _ he).symm
    · rw [hm]
      refine Classical.byContradiction fun hne => ?_
      have hin : e ∈ closurePairs ps := List.mem_filter.mpr ⟨he, by simpa using fun h => hne h.symm⟩
      unfold substConst at hm
      split at hm
      · next e' he' =>
        have h1 := List.find?_some he'
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        have h2 := (List.mem_filter.mp (List.mem_of_find?_eq_some he')).2
        rw [h1.1, h1.2] at h2
        simp [hm] at h2
      · next hnone => simpa using List.find?_eq_none.mp hnone e hin

/-- The side conditions on the closures `σ` under `p`. -/
def closuresB (C : List SmtTerm) (p : Term) (σ : List (native_String × SmtType × SmtTerm)) : Bool :=
  σ.all fun e => decide (Unreserved e.1) && plainHead e.2.2 && noVarB e.2.2 &&
    decide (__smtx_typeof (.UConst e.1 e.2.1) = e.2.1) && decide (e.2.1 ≠ .None) &&
    decide (e.2.1 ≠ .RegLan) && unitFact C (.imp (__eo_to_smt p) (.eq (.UConst e.1 e.2.1) e.2.2))

theorem closuresB_iff {C : List SmtTerm} {p : Term} {σ : List (native_String × SmtType × SmtTerm)} :
    closuresB C p σ = true ↔
      (∀ e ∈ σ, Unreserved e.1 ∧ plainHead e.2.2 = true ∧ noVarB e.2.2 = true) ∧
      (∀ e ∈ σ, unitFact C (.imp (__eo_to_smt p) (.eq (.UConst e.1 e.2.1) e.2.2)) = true) ∧
      (∀ e ∈ σ, __smtx_typeof (.UConst e.1 e.2.1) = e.2.1 ∧ e.2.1 ≠ .None ∧ e.2.1 ≠ .RegLan) := by
  simp only [closuresB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun e he => ⟨(h e he).1.1.1.1.1.1, (h e he).1.1.1.1.1.2, (h e he).1.1.1.1.2⟩,
    fun e he => (h e he).2, fun e he => ⟨(h e he).1.1.1.2, (h e he).1.1.2, (h e he).1.2⟩⟩,
    fun ⟨h1, h2, h3⟩ e he => ⟨⟨⟨⟨⟨⟨(h1 e he).1, (h1 e he).2.1⟩, (h1 e he).2.2⟩, (h3 e he).1⟩,
      (h3 e he).2.1⟩, (h3 e he).2.2⟩, h2 e he⟩⟩

/-- The typings and the quantifiers `(tp, q)` by which `i` is a literal of `CxSide` under `p`. -/
def cxSides (C : List SmtTerm) (sts : List Step) (p i : Term) : List (Term × Term) :=
  sts.flatMap fun st => match st with
    | .defineGuarded i' g (.Apply (.Apply (.UOp .imp) tp) ψd) =>
      if i' = i then sts.filterMap fun st' => match st' with
        | .skolem _ q ψ =>
          if sameAtB sts g ψd ψ = true ∧ Inox.Instantiate.instanceOf q ψ = true ∧
              __smtx_typeof (__eo_to_smt tp) = .Bool ∧ __smtx_typeof (__eo_to_smt ψ) = .Bool ∧
              __smtx_typeof (__eo_to_smt q) = .Bool ∧
              unitFact C (.imp (__eo_to_smt p) (__eo_to_smt g)) = true
          then some (tp, q) else none
        | _ => none
      else []
    | _ => []

theorem mem_cxSides {C : List SmtTerm} {sts : List Step} {p i tp q : Term} :
    (tp, q) ∈ cxSides C sts p i ↔ CxSide C sts p i tp q := by
  constructor
  · intro hm
    obtain ⟨st, hst, h⟩ := List.mem_flatMap.mp hm
    clear hm
    split at h
    · split at h
      · next hi =>
        subst hi
        obtain ⟨st', hst', h⟩ := List.mem_filterMap.mp h
        split at h
        · split at h
          · next hc =>
            cases h
            obtain ⟨hm, h1, h2, h3, h4, h5⟩ := hc
            exact ⟨_, _, _, _, hst, hst', hm, h1, h5, h2, h3, h4⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨g, ψd, ψ, c, hd, hs, hm, h1, h5, h2, h3, h4⟩
    refine List.mem_flatMap.mpr ⟨_, hd, ?_⟩
    simp only [mkImp, ↓reduceIte]
    exact List.mem_filterMap.mpr ⟨_, hs, by simp only [hm, h1, h2, h3, h4, h5, and_self, ↓reduceIte]⟩

/-- The decision of `CongCx`. -/
def congCxB (C : List SmtTerm) (sts : List Step) (p i1 i2 : Term) : Bool :=
  (cxSides C sts p i1).any fun (tp1, q1) => (cxSides C sts p i2).any fun (tp2, q2) =>
    let σ := closurePairs (constPairs (__eo_to_smt q1) (__eo_to_smt q2) ++
      constPairs (__eo_to_smt tp1) (__eo_to_smt tp2))
    decide (__eo_to_smt q2 = substSmt σ (__eo_to_smt q1)) &&
      decide (__eo_to_smt tp2 = substSmt σ (__eo_to_smt tp1)) &&
      quantOnly (__eo_to_smt q1) && quantOnly (__eo_to_smt tp1) && closuresB C p σ

/-- **`congCxB` decides the premise of `Congruence` at counterexamples.** -/
theorem congCxB_iff {C : List SmtTerm} {sts : List Step} {p i1 i2 : Term} :
    congCxB C sts p i1 i2 = true ↔ CongCx C sts p i1 i2 := by
  simp only [congCxB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨tp1, q1⟩, h1, ⟨tp2, q2⟩, h2, ⟨⟨⟨hq, ht⟩, hqo⟩, hto⟩, hσ⟩
    obtain ⟨a, b, c⟩ := closuresB_iff.mp hσ
    exact ⟨_, tp1, q1, tp2, q2, mem_cxSides.mp h1, mem_cxSides.mp h2, a, b, c, hq, hqo, ht, hto⟩
  · rintro ⟨σ, tp1, q1, tp2, q2, h1, h2, a, b, c, hq, hqo, ht, hto⟩
    refine ⟨_, mem_cxSides.mpr h1, _, mem_cxSides.mpr h2, ?_⟩
    simp only [hq, ht]
    obtain ⟨hs, ha⟩ := closurePairs_of (σ := σ)
      (ps := constPairs (__eo_to_smt q1) (substSmt σ (__eo_to_smt q1)) ++
        constPairs (__eo_to_smt tp1) (substSmt σ (__eo_to_smt tp1)))
      fun e he => (List.mem_append.mp he).elim (constPairs_subst _ e) (constPairs_subst _ e)
    exact ⟨⟨⟨⟨(substSmt_agree _ fun e he => ha e (List.mem_append_left _ he)).symm,
      (substSmt_agree _ fun e he => ha e (List.mem_append_right _ he)).symm⟩, hqo⟩, hto⟩,
      closuresB_iff.mpr ⟨fun e he => a e (hs e he), fun e he => b e (hs e he),
        fun e he => c e (hs e he)⟩⟩

/-- The decision of `HoldsCx`, by the quantifiers among the parts of the clauses. -/
def holdsCxB (C : List SmtTerm) (sts : List Step) (p i : Term) : Bool :=
  (cxSides C sts p i).any fun (_, q) => C.any fun c => (subsAll c).any fun q' =>
    let σ := closurePairs (constPairs q' (__eo_to_smt q))
    decide (__eo_to_smt q = substSmt σ q') && quantOnly q' &&
      unitFact C (.imp (__eo_to_smt p) q') && closuresB C p σ

/-- **`holdsCxB` decides the premise of `Holds` at counterexamples.** -/
theorem holdsCxB_iff {C : List SmtTerm} {sts : List Step} {p i : Term} :
    holdsCxB C sts p i = true ↔ HoldsCx C sts p i := by
  simp only [holdsCxB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨tp, q⟩, h1, x, hx, q', hq', ⟨⟨hq, hqo⟩, hu⟩, hσ⟩
    obtain ⟨a, b, c⟩ := closuresB_iff.mp hσ
    exact ⟨_, tp, q, q', mem_cxSides.mp h1, ⟨x, hx, hq'⟩, hu, a, b, c, hq, hqo⟩
  · rintro ⟨σ, tp, q, q', h1, ⟨x, hx, hq'⟩, hu, a, b, c, hq, hqo⟩
    refine ⟨_, mem_cxSides.mpr h1, x, hx, q', hq', ?_⟩
    simp only [hq]
    obtain ⟨hs, ha⟩ := closurePairs_of (constPairs_subst (σ := σ) q')
    exact ⟨⟨⟨(substSmt_agree _ ha).symm, hqo⟩, hu⟩,
      closuresB_iff.mpr ⟨fun e he => a e (hs e he), fun e he => b e (hs e he),
        fun e he => c e (hs e he)⟩⟩

end Inox.Rules.Coverage
