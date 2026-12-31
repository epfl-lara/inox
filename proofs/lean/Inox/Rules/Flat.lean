module

public import Inox.Unfold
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
# Terms up to the grouping of sums, products, conjunctions and disjunctions

Inox makes one sum `(+ y 1 y)` of `(+ (+ y 1) y)`, where the definition that the term comes from has the
two. `flatT` groups the sums of a term to the right, without the zeros that end the inner ones, and
its products, conjunctions and disjunctions alike. Its value in a model stays (`eval_flatT`), of any
model and any term: where an operand isn't of the sort of the others, neither has a value.
-/

namespace Inox.Rules

set_option linter.internalConstructors false

open Eo
open SmtEval
open Smtm
open Inox.Extend
open Inox.Fresh

/-- The operations that `flatT` groups. -/
inductive Op
  | plus
  | mult
  | and
  | or
  deriving DecidableEq

/-- The term of the operation of two operands. -/
def Op.mk : Op → SmtTerm → SmtTerm → SmtTerm
  | .plus => .plus
  | .mult => .mult
  | .and => .and
  | .or => .or

/-- The operands of a term of the operation. -/
def Op.args : Op → SmtTerm → Option (SmtTerm × SmtTerm)
  | .plus, .plus a b => some (a, b)
  | .mult, .mult a b => some (a, b)
  | .and, .and a b => some (a, b)
  | .or, .or a b => some (a, b)
  | _, _ => none

/-- The operation, on values. -/
def Op.val : Op → SmtValue → SmtValue → SmtValue
  | .plus => __smtx_model_eval_plus
  | .mult => __smtx_model_eval_mult
  | .and => __smtx_model_eval_and
  | .or => __smtx_model_eval_or

/-- The literal is one that ends a sum, a product, a conjunction or a disjunction. -/
def Op.unit : Op → SmtTerm → Bool
  | .plus, .Numeral n => decide (n = 0)
  | .plus, .Rational q => decide (q = 0)
  | .mult, .Numeral n => decide (n = 1)
  | .mult, .Rational q => decide (q = 1)
  | .and, .Boolean b => b
  | .or, .Boolean b => !b
  | _, _ => false

/-- The literal `u` ends the term `t`, of nested operations. -/
def Op.ends (o : Op) (u : SmtTerm) : SmtTerm → Bool
  | .plus _ b => decide (o = .plus) && (decide (b = u) || o.ends u b)
  | .mult _ b => decide (o = .mult) && (decide (b = u) || o.ends u b)
  | .and _ b => decide (o = .and) && (decide (b = u) || o.ends u b)
  | .or _ b => decide (o = .or) && (decide (b = u) || o.ends u b)
  | _ => false

/-- The operation of `l` and `r`, grouped to the right: that of the operands of `l` and `r`. A unit
that ends `l` goes where it is `r` or ends `r` too. -/
def Op.join (o : Op) (l r : SmtTerm) : SmtTerm :=
  match o, l with
  | .plus, .plus a b => .plus a (Op.join .plus b r)
  | .mult, .mult a b => .mult a (Op.join .mult b r)
  | .and, .and a b => .and a (Op.join .and b r)
  | .or, .or a b => .or a (Op.join .or b r)
  | o, l => if o.unit l && (decide (r = l) || o.ends l r) then r else o.mk l r
termination_by structural l

/-- The term with its sums, products, conjunctions and disjunctions grouped to the right, but for
those under binders. -/
def flatT : SmtTerm → SmtTerm
  | .None => .None
  | .Boolean x1 => .Boolean x1
  | .Numeral x1 => .Numeral x1
  | .Rational x1 => .Rational x1
  | .String x1 => .String x1
  | .Binary x1 x2 => .Binary x1 x2
  | .Apply x1 x2 => .Apply (flatT x1) (flatT x2)
  | .Var x1 x2 => .Var x1 x2
  | .DtCons x1 x2 x3 => .DtCons x1 x2 x3
  | .DtSel x1 x2 x3 x4 => .DtSel x1 x2 x3 x4
  | .DtTester x1 x2 x3 => .DtTester x1 x2 x3
  | .UConst s T => .UConst s T
  | .ite x1 x2 x3 => .ite (flatT x1) (flatT x2) (flatT x3)
  | .not x1 => .not (flatT x1)
  | .or x1 x2 => Op.join .or (flatT x1) (flatT x2)
  | .and x1 x2 => Op.join .and (flatT x1) (flatT x2)
  | .imp x1 x2 => .imp (flatT x1) (flatT x2)
  | .xor x1 x2 => .xor (flatT x1) (flatT x2)
  | .eq x1 x2 => .eq (flatT x1) (flatT x2)
  | ._at_purify x1 => ._at_purify (flatT x1)
  | .plus x1 x2 => Op.join .plus (flatT x1) (flatT x2)
  | .neg x1 x2 => .neg (flatT x1) (flatT x2)
  | .mult x1 x2 => Op.join .mult (flatT x1) (flatT x2)
  | .lt x1 x2 => .lt (flatT x1) (flatT x2)
  | .leq x1 x2 => .leq (flatT x1) (flatT x2)
  | .gt x1 x2 => .gt (flatT x1) (flatT x2)
  | .geq x1 x2 => .geq (flatT x1) (flatT x2)
  | .to_real x1 => .to_real (flatT x1)
  | .to_int x1 => .to_int (flatT x1)
  | .is_int x1 => .is_int (flatT x1)
  | .abs x1 => .abs (flatT x1)
  | .uneg x1 => .uneg (flatT x1)
  | .div x1 x2 => .div (flatT x1) (flatT x2)
  | .mod x1 x2 => .mod (flatT x1) (flatT x2)
  | .divisible x1 x2 => .divisible (flatT x1) (flatT x2)
  | .int_pow2 x1 => .int_pow2 (flatT x1)
  | .int_log2 x1 => .int_log2 (flatT x1)
  | .div_total x1 x2 => .div_total (flatT x1) (flatT x2)
  | .mod_total x1 x2 => .mod_total (flatT x1) (flatT x2)
  | .select x1 x2 => .select (flatT x1) (flatT x2)
  | .store x1 x2 x3 => .store (flatT x1) (flatT x2) (flatT x3)
  | .map_diff x1 x2 => .map_diff (flatT x1) (flatT x2)
  | .concat x1 x2 => .concat (flatT x1) (flatT x2)
  | .extract x1 x2 x3 => .extract (flatT x1) (flatT x2) (flatT x3)
  | .repeat x1 x2 => .repeat (flatT x1) (flatT x2)
  | .bvnot x1 => .bvnot (flatT x1)
  | .bvand x1 x2 => .bvand (flatT x1) (flatT x2)
  | .bvor x1 x2 => .bvor (flatT x1) (flatT x2)
  | .bvnand x1 x2 => .bvnand (flatT x1) (flatT x2)
  | .bvnor x1 x2 => .bvnor (flatT x1) (flatT x2)
  | .bvxor x1 x2 => .bvxor (flatT x1) (flatT x2)
  | .bvxnor x1 x2 => .bvxnor (flatT x1) (flatT x2)
  | .bvcomp x1 x2 => .bvcomp (flatT x1) (flatT x2)
  | .bvneg x1 => .bvneg (flatT x1)
  | .bvadd x1 x2 => .bvadd (flatT x1) (flatT x2)
  | .bvmul x1 x2 => .bvmul (flatT x1) (flatT x2)
  | .bvudiv x1 x2 => .bvudiv (flatT x1) (flatT x2)
  | .bvurem x1 x2 => .bvurem (flatT x1) (flatT x2)
  | .bvsub x1 x2 => .bvsub (flatT x1) (flatT x2)
  | .bvsdiv x1 x2 => .bvsdiv (flatT x1) (flatT x2)
  | .bvsrem x1 x2 => .bvsrem (flatT x1) (flatT x2)
  | .bvsmod x1 x2 => .bvsmod (flatT x1) (flatT x2)
  | .bvult x1 x2 => .bvult (flatT x1) (flatT x2)
  | .bvule x1 x2 => .bvule (flatT x1) (flatT x2)
  | .bvugt x1 x2 => .bvugt (flatT x1) (flatT x2)
  | .bvuge x1 x2 => .bvuge (flatT x1) (flatT x2)
  | .bvslt x1 x2 => .bvslt (flatT x1) (flatT x2)
  | .bvsle x1 x2 => .bvsle (flatT x1) (flatT x2)
  | .bvsgt x1 x2 => .bvsgt (flatT x1) (flatT x2)
  | .bvsge x1 x2 => .bvsge (flatT x1) (flatT x2)
  | .bvshl x1 x2 => .bvshl (flatT x1) (flatT x2)
  | .bvlshr x1 x2 => .bvlshr (flatT x1) (flatT x2)
  | .bvashr x1 x2 => .bvashr (flatT x1) (flatT x2)
  | .zero_extend x1 x2 => .zero_extend (flatT x1) (flatT x2)
  | .sign_extend x1 x2 => .sign_extend (flatT x1) (flatT x2)
  | .rotate_left x1 x2 => .rotate_left (flatT x1) (flatT x2)
  | .rotate_right x1 x2 => .rotate_right (flatT x1) (flatT x2)
  | .bvuaddo x1 x2 => .bvuaddo (flatT x1) (flatT x2)
  | .bvnego x1 => .bvnego (flatT x1)
  | .bvsaddo x1 x2 => .bvsaddo (flatT x1) (flatT x2)
  | .bvumulo x1 x2 => .bvumulo (flatT x1) (flatT x2)
  | .bvsmulo x1 x2 => .bvsmulo (flatT x1) (flatT x2)
  | .bvusubo x1 x2 => .bvusubo (flatT x1) (flatT x2)
  | .bvssubo x1 x2 => .bvssubo (flatT x1) (flatT x2)
  | .bvsdivo x1 x2 => .bvsdivo (flatT x1) (flatT x2)
  | .seq_empty x1 => .seq_empty x1
  | .str_len x1 => .str_len (flatT x1)
  | .str_concat x1 x2 => .str_concat (flatT x1) (flatT x2)
  | .str_substr x1 x2 x3 => .str_substr (flatT x1) (flatT x2) (flatT x3)
  | .str_contains x1 x2 => .str_contains (flatT x1) (flatT x2)
  | .str_replace x1 x2 x3 => .str_replace (flatT x1) (flatT x2) (flatT x3)
  | .str_indexof x1 x2 x3 => .str_indexof (flatT x1) (flatT x2) (flatT x3)
  | .str_at x1 x2 => .str_at (flatT x1) (flatT x2)
  | .str_prefixof x1 x2 => .str_prefixof (flatT x1) (flatT x2)
  | .str_suffixof x1 x2 => .str_suffixof (flatT x1) (flatT x2)
  | .str_rev x1 => .str_rev (flatT x1)
  | .str_update x1 x2 x3 => .str_update (flatT x1) (flatT x2) (flatT x3)
  | .str_to_lower x1 => .str_to_lower (flatT x1)
  | .str_to_upper x1 => .str_to_upper (flatT x1)
  | .str_to_code x1 => .str_to_code (flatT x1)
  | .str_from_code x1 => .str_from_code (flatT x1)
  | .str_is_digit x1 => .str_is_digit (flatT x1)
  | .str_to_int x1 => .str_to_int (flatT x1)
  | .str_from_int x1 => .str_from_int (flatT x1)
  | .str_lt x1 x2 => .str_lt (flatT x1) (flatT x2)
  | .str_leq x1 x2 => .str_leq (flatT x1) (flatT x2)
  | .str_replace_all x1 x2 x3 => .str_replace_all (flatT x1) (flatT x2) (flatT x3)
  | .str_replace_re x1 x2 x3 => .str_replace_re (flatT x1) (flatT x2) (flatT x3)
  | .str_replace_re_all x1 x2 x3 =>
    .str_replace_re_all (flatT x1) (flatT x2) (flatT x3)
  | .str_indexof_re x1 x2 x3 => .str_indexof_re (flatT x1) (flatT x2) (flatT x3)
  | .re_allchar => .re_allchar
  | .re_none => .re_none
  | .re_all => .re_all
  | .str_to_re x1 => .str_to_re (flatT x1)
  | .re_mult x1 => .re_mult (flatT x1)
  | .re_plus x1 => .re_plus (flatT x1)
  | .re_exp x1 x2 => .re_exp (flatT x1) (flatT x2)
  | .re_opt x1 => .re_opt (flatT x1)
  | .re_comp x1 => .re_comp (flatT x1)
  | .re_range x1 x2 => .re_range (flatT x1) (flatT x2)
  | .re_concat x1 x2 => .re_concat (flatT x1) (flatT x2)
  | .re_inter x1 x2 => .re_inter (flatT x1) (flatT x2)
  | .re_union x1 x2 => .re_union (flatT x1) (flatT x2)
  | .re_diff x1 x2 => .re_diff (flatT x1) (flatT x2)
  | .re_loop x1 x2 x3 => .re_loop (flatT x1) (flatT x2) (flatT x3)
  | .str_in_re x1 x2 => .str_in_re (flatT x1) (flatT x2)
  | .seq_unit x1 => .seq_unit (flatT x1)
  | .seq_nth x1 x2 => .seq_nth (flatT x1) (flatT x2)
  | .str_indexof_re_split x1 x2 x3 =>
    .str_indexof_re_split (flatT x1) (flatT x2) (flatT x3)
  | .seq_diff x1 x2 => .seq_diff (flatT x1) (flatT x2)
  | ._at_strings_occur_index x1 x2 x3 =>
    ._at_strings_occur_index (flatT x1) (flatT x2) (flatT x3)
  | ._at_strings_occur_index_re x1 x2 x3 =>
    ._at_strings_occur_index_re (flatT x1) (flatT x2) (flatT x3)
  | .choice x1 x2 x3 => .choice x1 x2 x3
  | .set_empty x1 => .set_empty x1
  | .set_singleton x1 => .set_singleton (flatT x1)
  | .set_union x1 x2 => .set_union (flatT x1) (flatT x2)
  | .set_inter x1 x2 => .set_inter (flatT x1) (flatT x2)
  | .set_minus x1 x2 => .set_minus (flatT x1) (flatT x2)
  | .set_member x1 x2 => .set_member (flatT x1) (flatT x2)
  | .set_subset x1 x2 => .set_subset (flatT x1) (flatT x2)
  | .qdiv x1 x2 => .qdiv (flatT x1) (flatT x2)
  | .qdiv_total x1 x2 => .qdiv_total (flatT x1) (flatT x2)
  | .«forall» x1 x2 x3 => .«forall» x1 x2 x3
  | .«exists» x1 x2 x3 => .«exists» x1 x2 x3
  | .bind x1 x2 x3 x4 => .bind x1 x2 x3 x4
  | .int_to_bv x1 x2 => .int_to_bv (flatT x1) (flatT x2)
  | .ubv_to_int x1 => .ubv_to_int (flatT x1)
  | .sbv_to_int x1 => .sbv_to_int (flatT x1)

theorem Op.eval_mk (o : Op) (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (o.mk a b) = o.val (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  cases o <;> simp only [Op.mk, Op.val, __smtx_model_eval]

theorem Op.val_assoc (o : Op) (a b c : SmtValue) : o.val (o.val a b) c = o.val a (o.val b c) := by
  cases o
  all_goals
    cases a <;> try rfl
  all_goals
    cases b <;> try rfl
  all_goals
    cases c <;> try rfl
  · exact congrArg SmtValue.Numeral (Int.add_assoc _ _ _)
  · exact congrArg SmtValue.Real (by simp only [native_rplus, add_assoc])
  · exact congrArg SmtValue.Numeral (Int.mul_assoc _ _ _)
  · exact congrArg SmtValue.Real (by simp only [native_rmult, mul_assoc])
  · exact congrArg SmtValue.Boolean (Bool.and_assoc _ _ _)
  · exact congrArg SmtValue.Boolean (Bool.or_assoc _ _ _)

/-- A unit doesn't change what is an operation with it, whatever the other operand. -/
theorem Op.val_unit {o : Op} {u : SmtTerm} (h : o.unit u = true) (M : SmtModel) (v : SmtValue) :
    o.val (__smtx_model_eval M u) (o.val v (__smtx_model_eval M u)) =
      o.val v (__smtx_model_eval M u) := by
  unfold Op.unit at h
  split at h
  all_goals try simp only [Bool.false_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  all_goals subst h
  all_goals simp only [Op.val, __smtx_model_eval]
  all_goals cases v <;> try rfl
  · exact congrArg SmtValue.Numeral (Int.zero_add _)
  · exact congrArg SmtValue.Real (by simp [native_rplus, native_rat_to_real])
  · exact congrArg SmtValue.Numeral (Int.one_mul _)
  · exact congrArg SmtValue.Real (by simp [native_rmult, native_rat_to_real])

/-- The operation of a unit with itself is the unit. -/
theorem Op.val_unit_self {o : Op} {u : SmtTerm} (h : o.unit u = true) (M : SmtModel) :
    o.val (__smtx_model_eval M u) (__smtx_model_eval M u) = __smtx_model_eval M u := by
  unfold Op.unit at h
  split at h
  all_goals try simp only [Bool.false_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  all_goals subst h
  all_goals simp only [Op.val, __smtx_model_eval]
  all_goals first
    | rfl
    | exact congrArg SmtValue.Real (by simp [native_rplus, native_rmult, native_rat_to_real])

/-- A unit that ends the second operand is neutral on the left of the operation. -/
theorem Op.val_unit_mk {o : Op} {u : SmtTerm} (h : o.unit u = true) (M : SmtModel) (a b : SmtTerm)
    (hb : b = u ∨ o.val (__smtx_model_eval M u) (__smtx_model_eval M b) = __smtx_model_eval M b) :
    o.val (__smtx_model_eval M u) (o.val (__smtx_model_eval M a) (__smtx_model_eval M b)) =
      o.val (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rcases hb with rfl | hb
  · exact Op.val_unit h M _
  · have e : o.val (__smtx_model_eval M a) (__smtx_model_eval M b) = o.val (o.val
        (__smtx_model_eval M a) (__smtx_model_eval M u)) (__smtx_model_eval M b) := by
      rw [Op.val_assoc, hb]
    rw [e, ← Op.val_assoc, Op.val_unit h M]

/-- A unit that ends a term is neutral on its left. -/
theorem Op.val_ends {o : Op} {u : SmtTerm} (h : o.unit u = true) (M : SmtModel) (t : SmtTerm)
    (ht : o.ends u t = true) :
    o.val (__smtx_model_eval M u) (__smtx_model_eval M t) = __smtx_model_eval M t := by
  cases t
  case plus a b | mult a b | and a b | or a b =>
    simp only [Op.ends, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ht
    obtain ⟨rfl, ht⟩ := ht
    simp only [__smtx_model_eval]
    exact Op.val_unit_mk h M a b (ht.imp id (Op.val_ends h M b))
  all_goals simp [Op.ends] at ht
termination_by structural t

theorem Op.eval_join (o : Op) (M : SmtModel) (l r : SmtTerm) :
    __smtx_model_eval M (o.join l r) = o.val (__smtx_model_eval M l) (__smtx_model_eval M r) := by
  unfold Op.join
  split
  case h_5 =>
    split
    · next h =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h.2 with rfl | h2
      · exact (Op.val_unit_self h.1 M).symm
      · exact (Op.val_ends h.1 M _ h2).symm
    · exact Op.eval_mk _ M _ _
  · next a b =>
    simp only [__smtx_model_eval, Op.eval_join .plus M b r]
    exact (Op.val_assoc .plus _ _ _).symm
  · next a b =>
    simp only [__smtx_model_eval, Op.eval_join .mult M b r]
    exact (Op.val_assoc .mult _ _ _).symm
  · next a b =>
    simp only [__smtx_model_eval, Op.eval_join .and M b r]
    exact (Op.val_assoc .and _ _ _).symm
  · next a b =>
    simp only [__smtx_model_eval, Op.eval_join .or M b r]
    exact (Op.val_assoc .or _ _ _).symm
termination_by sizeOf l
decreasing_by all_goals (subst_vars; simp only [SmtTerm.plus.sizeOf_spec, SmtTerm.mult.sizeOf_spec,
  SmtTerm.and.sizeOf_spec, SmtTerm.or.sizeOf_spec]; omega)

/-- A grouped term is no selector or tester. -/
theorem Op.plainHead_join (o : Op) (l r : SmtTerm) : plainHead (o.join l r) = true := by
  unfold Op.join
  split
  case h_5 =>
    split
    · next h =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨hu, rfl | h⟩ := h
      · unfold Op.unit at hu
        split at hu <;> first | rfl | cases hu
      · cases r <;> first | rfl | simp [Op.ends] at h
    · cases o <;> rfl
  all_goals rfl

/-- **Grouping keeps the value of a term**, in any model. -/
theorem eval_flatT (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (flatT t) = __smtx_model_eval M t := by
  cases t
  case Apply f x =>
    have ihf := eval_flatT M f
    have ihx := eval_flatT M x
    cases f
    case plus | mult | and | or =>
      simp only [flatT] at ihf ⊢
      rw [eval_apply_plain M (Op.plainHead_join _ _ _), ihf, ihx]
      simp only [__smtx_model_eval]
    all_goals
      simp only [flatT] at ihf ⊢
      (try simp only [__smtx_model_eval] at ihf)
      simp only [__smtx_model_eval, ihf, ihx]
  all_goals
    simp only [flatT, Op.eval_join, Op.val, __smtx_model_eval, eval_flatT M]
termination_by structural t

end Inox.Rules
