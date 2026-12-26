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
clauses write as a singleton, as one (`unionR`). `replT` puts terms in place of equal ones in the same way.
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

/-- `t` with `h` applied to its applications, constants and unions, from the inside out, outside of its
binders. -/
def mapT (h : SmtTerm → SmtTerm) : SmtTerm → SmtTerm
  | .None => .None
  | .Boolean x1 => .Boolean x1
  | .Numeral x1 => .Numeral x1
  | .Rational x1 => .Rational x1
  | .String x1 => .String x1
  | .Binary x1 x2 => .Binary x1 x2
  | .Apply x1 x2 =>
    h (.Apply (if plainHead (mapT h x1) then mapT h x1 else x1) (mapT h x2))
  | .Var x1 x2 => .Var x1 x2
  | .DtCons x1 x2 x3 => .DtCons x1 x2 x3
  | .DtSel x1 x2 x3 x4 => .DtSel x1 x2 x3 x4
  | .DtTester x1 x2 x3 => .DtTester x1 x2 x3
  | .UConst s T => h (.UConst s T)
  | .ite x1 x2 x3 => .ite (mapT h x1) (mapT h x2) (mapT h x3)
  | .not x1 => .not (mapT h x1)
  | .or x1 x2 => .or (mapT h x1) (mapT h x2)
  | .and x1 x2 => .and (mapT h x1) (mapT h x2)
  | .imp x1 x2 => .imp (mapT h x1) (mapT h x2)
  | .xor x1 x2 => .xor (mapT h x1) (mapT h x2)
  | .eq x1 x2 => .eq (mapT h x1) (mapT h x2)
  | ._at_purify x1 => ._at_purify (mapT h x1)
  | .plus x1 x2 => .plus (mapT h x1) (mapT h x2)
  | .neg x1 x2 => .neg (mapT h x1) (mapT h x2)
  | .mult x1 x2 => .mult (mapT h x1) (mapT h x2)
  | .lt x1 x2 => .lt (mapT h x1) (mapT h x2)
  | .leq x1 x2 => .leq (mapT h x1) (mapT h x2)
  | .gt x1 x2 => .gt (mapT h x1) (mapT h x2)
  | .geq x1 x2 => .geq (mapT h x1) (mapT h x2)
  | .to_real x1 => .to_real (mapT h x1)
  | .to_int x1 => .to_int (mapT h x1)
  | .is_int x1 => .is_int (mapT h x1)
  | .abs x1 => .abs (mapT h x1)
  | .uneg x1 => .uneg (mapT h x1)
  | .div x1 x2 => .div (mapT h x1) (mapT h x2)
  | .mod x1 x2 => .mod (mapT h x1) (mapT h x2)
  | .divisible x1 x2 => .divisible (mapT h x1) (mapT h x2)
  | .int_pow2 x1 => .int_pow2 (mapT h x1)
  | .int_log2 x1 => .int_log2 (mapT h x1)
  | .div_total x1 x2 => .div_total (mapT h x1) (mapT h x2)
  | .mod_total x1 x2 => .mod_total (mapT h x1) (mapT h x2)
  | .select x1 x2 => .select (mapT h x1) (mapT h x2)
  | .store x1 x2 x3 => .store (mapT h x1) (mapT h x2) (mapT h x3)
  | .map_diff x1 x2 => .map_diff (mapT h x1) (mapT h x2)
  | .concat x1 x2 => .concat (mapT h x1) (mapT h x2)
  | .extract x1 x2 x3 => .extract (mapT h x1) (mapT h x2) (mapT h x3)
  | .repeat x1 x2 => .repeat (mapT h x1) (mapT h x2)
  | .bvnot x1 => .bvnot (mapT h x1)
  | .bvand x1 x2 => .bvand (mapT h x1) (mapT h x2)
  | .bvor x1 x2 => .bvor (mapT h x1) (mapT h x2)
  | .bvnand x1 x2 => .bvnand (mapT h x1) (mapT h x2)
  | .bvnor x1 x2 => .bvnor (mapT h x1) (mapT h x2)
  | .bvxor x1 x2 => .bvxor (mapT h x1) (mapT h x2)
  | .bvxnor x1 x2 => .bvxnor (mapT h x1) (mapT h x2)
  | .bvcomp x1 x2 => .bvcomp (mapT h x1) (mapT h x2)
  | .bvneg x1 => .bvneg (mapT h x1)
  | .bvadd x1 x2 => .bvadd (mapT h x1) (mapT h x2)
  | .bvmul x1 x2 => .bvmul (mapT h x1) (mapT h x2)
  | .bvudiv x1 x2 => .bvudiv (mapT h x1) (mapT h x2)
  | .bvurem x1 x2 => .bvurem (mapT h x1) (mapT h x2)
  | .bvsub x1 x2 => .bvsub (mapT h x1) (mapT h x2)
  | .bvsdiv x1 x2 => .bvsdiv (mapT h x1) (mapT h x2)
  | .bvsrem x1 x2 => .bvsrem (mapT h x1) (mapT h x2)
  | .bvsmod x1 x2 => .bvsmod (mapT h x1) (mapT h x2)
  | .bvult x1 x2 => .bvult (mapT h x1) (mapT h x2)
  | .bvule x1 x2 => .bvule (mapT h x1) (mapT h x2)
  | .bvugt x1 x2 => .bvugt (mapT h x1) (mapT h x2)
  | .bvuge x1 x2 => .bvuge (mapT h x1) (mapT h x2)
  | .bvslt x1 x2 => .bvslt (mapT h x1) (mapT h x2)
  | .bvsle x1 x2 => .bvsle (mapT h x1) (mapT h x2)
  | .bvsgt x1 x2 => .bvsgt (mapT h x1) (mapT h x2)
  | .bvsge x1 x2 => .bvsge (mapT h x1) (mapT h x2)
  | .bvshl x1 x2 => .bvshl (mapT h x1) (mapT h x2)
  | .bvlshr x1 x2 => .bvlshr (mapT h x1) (mapT h x2)
  | .bvashr x1 x2 => .bvashr (mapT h x1) (mapT h x2)
  | .zero_extend x1 x2 => .zero_extend (mapT h x1) (mapT h x2)
  | .sign_extend x1 x2 => .sign_extend (mapT h x1) (mapT h x2)
  | .rotate_left x1 x2 => .rotate_left (mapT h x1) (mapT h x2)
  | .rotate_right x1 x2 => .rotate_right (mapT h x1) (mapT h x2)
  | .bvuaddo x1 x2 => .bvuaddo (mapT h x1) (mapT h x2)
  | .bvnego x1 => .bvnego (mapT h x1)
  | .bvsaddo x1 x2 => .bvsaddo (mapT h x1) (mapT h x2)
  | .bvumulo x1 x2 => .bvumulo (mapT h x1) (mapT h x2)
  | .bvsmulo x1 x2 => .bvsmulo (mapT h x1) (mapT h x2)
  | .bvusubo x1 x2 => .bvusubo (mapT h x1) (mapT h x2)
  | .bvssubo x1 x2 => .bvssubo (mapT h x1) (mapT h x2)
  | .bvsdivo x1 x2 => .bvsdivo (mapT h x1) (mapT h x2)
  | .seq_empty x1 => .seq_empty x1
  | .str_len x1 => .str_len (mapT h x1)
  | .str_concat x1 x2 => .str_concat (mapT h x1) (mapT h x2)
  | .str_substr x1 x2 x3 => .str_substr (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_contains x1 x2 => .str_contains (mapT h x1) (mapT h x2)
  | .str_replace x1 x2 x3 => .str_replace (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_indexof x1 x2 x3 => .str_indexof (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_at x1 x2 => .str_at (mapT h x1) (mapT h x2)
  | .str_prefixof x1 x2 => .str_prefixof (mapT h x1) (mapT h x2)
  | .str_suffixof x1 x2 => .str_suffixof (mapT h x1) (mapT h x2)
  | .str_rev x1 => .str_rev (mapT h x1)
  | .str_update x1 x2 x3 => .str_update (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_to_lower x1 => .str_to_lower (mapT h x1)
  | .str_to_upper x1 => .str_to_upper (mapT h x1)
  | .str_to_code x1 => .str_to_code (mapT h x1)
  | .str_from_code x1 => .str_from_code (mapT h x1)
  | .str_is_digit x1 => .str_is_digit (mapT h x1)
  | .str_to_int x1 => .str_to_int (mapT h x1)
  | .str_from_int x1 => .str_from_int (mapT h x1)
  | .str_lt x1 x2 => .str_lt (mapT h x1) (mapT h x2)
  | .str_leq x1 x2 => .str_leq (mapT h x1) (mapT h x2)
  | .str_replace_all x1 x2 x3 => .str_replace_all (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_replace_re x1 x2 x3 => .str_replace_re (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_replace_re_all x1 x2 x3 =>
    .str_replace_re_all (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_indexof_re x1 x2 x3 => .str_indexof_re (mapT h x1) (mapT h x2) (mapT h x3)
  | .re_allchar => .re_allchar
  | .re_none => .re_none
  | .re_all => .re_all
  | .str_to_re x1 => .str_to_re (mapT h x1)
  | .re_mult x1 => .re_mult (mapT h x1)
  | .re_plus x1 => .re_plus (mapT h x1)
  | .re_exp x1 x2 => .re_exp (mapT h x1) (mapT h x2)
  | .re_opt x1 => .re_opt (mapT h x1)
  | .re_comp x1 => .re_comp (mapT h x1)
  | .re_range x1 x2 => .re_range (mapT h x1) (mapT h x2)
  | .re_concat x1 x2 => .re_concat (mapT h x1) (mapT h x2)
  | .re_inter x1 x2 => .re_inter (mapT h x1) (mapT h x2)
  | .re_union x1 x2 => .re_union (mapT h x1) (mapT h x2)
  | .re_diff x1 x2 => .re_diff (mapT h x1) (mapT h x2)
  | .re_loop x1 x2 x3 => .re_loop (mapT h x1) (mapT h x2) (mapT h x3)
  | .str_in_re x1 x2 => .str_in_re (mapT h x1) (mapT h x2)
  | .seq_unit x1 => .seq_unit (mapT h x1)
  | .seq_nth x1 x2 => .seq_nth (mapT h x1) (mapT h x2)
  | .str_indexof_re_split x1 x2 x3 =>
    .str_indexof_re_split (mapT h x1) (mapT h x2) (mapT h x3)
  | .seq_diff x1 x2 => .seq_diff (mapT h x1) (mapT h x2)
  | ._at_strings_occur_index x1 x2 x3 =>
    ._at_strings_occur_index (mapT h x1) (mapT h x2) (mapT h x3)
  | ._at_strings_occur_index_re x1 x2 x3 =>
    ._at_strings_occur_index_re (mapT h x1) (mapT h x2) (mapT h x3)
  | .choice x1 x2 x3 => .choice x1 x2 x3
  | .set_empty x1 => .set_empty x1
  | .set_singleton x1 => .set_singleton (mapT h x1)
  | .set_union x1 x2 => h (.set_union (mapT h x1) (mapT h x2))
  | .set_inter x1 x2 => .set_inter (mapT h x1) (mapT h x2)
  | .set_minus x1 x2 => .set_minus (mapT h x1) (mapT h x2)
  | .set_member x1 x2 => .set_member (mapT h x1) (mapT h x2)
  | .set_subset x1 x2 => .set_subset (mapT h x1) (mapT h x2)
  | .qdiv x1 x2 => .qdiv (mapT h x1) (mapT h x2)
  | .qdiv_total x1 x2 => .qdiv_total (mapT h x1) (mapT h x2)
  | .«forall» x1 x2 x3 => .«forall» x1 x2 x3
  | .«exists» x1 x2 x3 => .«exists» x1 x2 x3
  | .bind x1 x2 x3 x4 => .bind x1 x2 x3 x4
  | .int_to_bv x1 x2 => .int_to_bv (mapT h x1) (mapT h x2)
  | .ubv_to_int x1 => .ubv_to_int (mapT h x1)
  | .sbv_to_int x1 => .sbv_to_int (mapT h x1)

/-- `mapT` keeps the value of a term where `h` does. -/
theorem eval_mapT {M : SmtModel} {h : SmtTerm → SmtTerm}
    (hh : ∀ t, __smtx_model_eval M (h t) = __smtx_model_eval M t) (t : SmtTerm) :
    __smtx_model_eval M (mapT h t) = __smtx_model_eval M t := by
  cases t
  case Apply f x =>
    have ihf := eval_mapT hh f
    have ihx := eval_mapT hh x
    simp only [mapT]
    rw [hh]
    split
    · next hp =>
      rw [eval_apply_plain M hp, ihf, ihx]
      cases f <;> first | rfl | cases hp
    · cases f <;> simp only [__smtx_model_eval, ihx]
  case set_union x1 x2 => simp only [mapT, hh, __smtx_model_eval, eval_mapT hh]
  case UConst s T => simp only [mapT, hh]
  all_goals simp only [mapT, __smtx_model_eval, eval_mapT hh]
termination_by structural t

/-- `t` with the field in place of its selection from a construction, or as the singleton that it is. -/
def selTop : SmtTerm → SmtTerm
  | .set_union a b => unionR a b
  | .UConst s T => .UConst s T
  | t => selR t

/-- `t` with the selections of fields of applications of constructors (`selR`) in place as the fields,
and the singletons in place of the insertions into empty sets (`unionR`), outside of its binders. -/
def selAll (t : SmtTerm) : SmtTerm := mapT selTop t

/-- Putting the fields in place of their selections keeps the value of a term. -/
theorem eval_selAll (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) (t : SmtTerm) :
    __smtx_model_eval M (selAll t) = __smtx_model_eval M t :=
  eval_mapT (fun t => by
    unfold selTop
    split
    · exact eval_unionR hty hwf _ _
    · rfl
    · exact eval_selR hty hwf _) t

/-- `t` with the second term of the first pair of `ρ` in place of each of its applications and constants
that is the first of a pair, outside of its binders. -/
def replT (ρ : List (SmtTerm × SmtTerm)) (t : SmtTerm) : SmtTerm := mapT (fun t => (ρ.lookup t).getD t) t

theorem mem_lookup {α : Type} : ∀ {ρ : List (SmtTerm × α)} {t : SmtTerm} {u : α},
    ρ.lookup t = some u → (t, u) ∈ ρ
  | [], _, _, h => by cases h
  | (a, b) :: ρ, t, u, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      rw [eq_of_beq he]
      exact .head _
    · exact .tail _ (mem_lookup h)

theorem eval_replT {M : SmtModel} {ρ : List (SmtTerm × SmtTerm)}
    (h : ∀ p ∈ ρ, __smtx_model_eval M p.2 = __smtx_model_eval M p.1) (t : SmtTerm) :
    __smtx_model_eval M (replT ρ t) = __smtx_model_eval M t :=
  eval_mapT (fun t => by
    cases hl : ρ.lookup t with
    | none => rfl
    | some u => exact h _ (mem_lookup hl)) t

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
