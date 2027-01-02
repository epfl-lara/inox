/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.RatTerms
public import Inox.Unfold
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtReal
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Quantifiers over the rational numbers

The reals of Inox are the rational numbers and those of Logos are all of them: a quantifier of Logos over the
reals may fail at an irrational number only, where one of Inox holds. `ratAt t` is a term whose values are the
rational numbers, all of them, as `t` ranges over the reals (`ratAt_onto`, `ratAt_rat`): the quotient of the
integer part of `t` and that of the inverse of the fractional part of `t`. A quantifier of Logos at `ratAt` of its
variable says what that of Inox does, in one variable of the same sort.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Model

/-- The integer part of `t`, as a real number. -/
def floorT (t : SmtTerm) : SmtTerm := .to_real (.to_int t)

/-- The term of the reals whose values, for the reals `t`, are the rational numbers. -/
def ratAt (t : SmtTerm) : SmtTerm :=
  .qdiv_total (floorT t) (floorT (.qdiv_total (.Rational (native_mk_rational 1 1)) (.neg t (floorT t))))

theorem typeof_ratAt {t : SmtTerm} (h : __smtx_typeof t = .Real) : __smtx_typeof (ratAt t) = .Real := by
  simp [ratAt, floorT, __smtx_typeof, h, native_ite, native_Teq, __smtx_typeof_arith_overload_op_2,
    __smtx_typeof_arith_overload_op_2_ret]

/-- The number of `ratAt`. -/
noncomputable def ratOfReal (y : ℝ) : ℝ := (⌊y⌋ : ℝ) / (⌊1 / (y - ⌊y⌋)⌋ : ℝ)

theorem eval_ratAt {M : SmtModel} {t : SmtTerm} {y : ℝ} (h : __smtx_model_eval M t = .Real y) :
    __smtx_model_eval M (ratAt t) = .Real (ratOfReal y) := by
  simp [ratAt, floorT, __smtx_model_eval, h, __smtx_model_eval_qdiv_total, __smtx_model_eval_to_real,
    __smtx_model_eval_to_int, __smtx_model_eval__, native_rdiv_total, native_int_to_real, native_real_to_int,
    native_rplus, native_rneg, native_rat_to_real, native_mk_rational, ratOfReal, sub_eq_add_neg]

/-- Every value of `ratAt` is a rational number. -/
theorem ratAt_rat (y : ℝ) : ∃ q : ℚ, ratOfReal y = q :=
  ⟨(⌊y⌋ : ℚ) / (⌊1 / (y - ⌊y⌋)⌋ : ℚ), by unfold ratOfReal; push_cast; rfl⟩

theorem eval_ratAt_congr {M N : SmtModel} {t u : SmtTerm} (h : __smtx_model_eval M t = __smtx_model_eval N u) :
    __smtx_model_eval M (ratAt t) = __smtx_model_eval N (ratAt u) := by
  simp only [ratAt, floorT, __smtx_model_eval, h]

/-- Every rational number is a value of `ratAt`. -/
theorem ratAt_onto (q : ℚ) : ∃ y : ℝ, ratOfReal y = q := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hd1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have h0 : (0 : ℝ) < 1 / (2 * q.den) := by positivity
  have h1 : 1 / (2 * (q.den : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  refine ⟨((2 * q.num : ℤ) : ℝ) + 1 / (2 * q.den), ?_⟩
  have hf : ⌊((2 * q.num : ℤ) : ℝ) + 1 / (2 * (q.den : ℝ))⌋ = 2 * q.num := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨h0.le, h1⟩, add_zero]
  have hg : ⌊(2 * (q.den : ℝ))⌋ = 2 * (q.den : ℤ) := by
    rw [show (2 * (q.den : ℝ)) = ((2 * (q.den : ℤ) : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast]
  unfold ratOfReal
  rw [hf, add_sub_cancel_left, one_div_one_div, hg]
  push_cast
  rw [mul_div_mul_left _ _ two_ne_zero]
  exact_mod_cast Rat.num_div_den q

/-- Is this term the selector of a field or the test of a constructor? -/
def fieldHead : SmtTerm → Bool
  | .DtSel .. | .DtTester .. => true
  | _ => false

/-- `t` with the constants of `ρ` in the places of the quotients and the applications that they are equal to, outside
of its binders. -/
def foldQuots (ρ : List (SmtTerm × SmtTerm)) : SmtTerm → SmtTerm
  | .qdiv_total a b => match ρ.find? fun q => decide (q.1 = .qdiv_total a b) with
    | some q => q.2
    | none => .qdiv_total (foldQuots ρ a) (foldQuots ρ b)
  | .Apply f a => match ρ.find? fun q => decide (q.1 = .Apply f a) with
    | some q => q.2
    | none =>
      let g := match f with
        | .Apply _ _ => foldQuots ρ f
        | f => f
      if plainHead f && plainHead g then .Apply g (foldQuots ρ a) else if fieldHead f then .Apply f (foldQuots ρ a) else .Apply f a
  | .plus a b => .plus (foldQuots ρ a) (foldQuots ρ b)
  | .neg a b => .neg (foldQuots ρ a) (foldQuots ρ b)
  | .mult a b => .mult (foldQuots ρ a) (foldQuots ρ b)
  | .eq a b => .eq (foldQuots ρ a) (foldQuots ρ b)
  | .lt a b => .lt (foldQuots ρ a) (foldQuots ρ b)
  | .leq a b => .leq (foldQuots ρ a) (foldQuots ρ b)
  | .gt a b => .gt (foldQuots ρ a) (foldQuots ρ b)
  | .geq a b => .geq (foldQuots ρ a) (foldQuots ρ b)
  | .and a b => .and (foldQuots ρ a) (foldQuots ρ b)
  | .or a b => .or (foldQuots ρ a) (foldQuots ρ b)
  | .imp a b => .imp (foldQuots ρ a) (foldQuots ρ b)
  | .not a => .not (foldQuots ρ a)
  | .uneg a => .uneg (foldQuots ρ a)
  | .to_int a => .to_int (foldQuots ρ a)
  | .to_real a => .to_real (foldQuots ρ a)
  | .ite a b c => .ite (foldQuots ρ a) (foldQuots ρ b) (foldQuots ρ c)
  | .select a b => .select (foldQuots ρ a) (foldQuots ρ b)
  | .store a b c => .store (foldQuots ρ a) (foldQuots ρ b) (foldQuots ρ c)
  | t => t

theorem eval_foldQuots {M : SmtModel} {ρ : List (SmtTerm × SmtTerm)}
    (h : ∀ q ∈ ρ, __smtx_model_eval M q.2 = __smtx_model_eval M q.1) (t : SmtTerm) :
    __smtx_model_eval M (foldQuots ρ t) = __smtx_model_eval M t := by
  have ih : ∀ u, sizeOf u < sizeOf t → __smtx_model_eval M (foldQuots ρ u) = __smtx_model_eval M u :=
    fun u _ => eval_foldQuots h u
  cases t
  case qdiv_total a b =>
    unfold foldQuots
    split
    · next q hf =>
      have he := List.find?_some hf
      rw [h q (List.mem_of_find?_eq_some hf), of_decide_eq_true he]
    · simp only [__smtx_model_eval, ih a (by simp; omega), ih b (by simp)]
  case Apply f a =>
    have iha := ih a (by simp)
    have ihf := ih f (by simp; omega)
    unfold foldQuots
    split
    · next q hf =>
      have he := List.find?_some hf
      rw [h q (List.mem_of_find?_eq_some hf), of_decide_eq_true he]
    have key : ∀ g, __smtx_model_eval M g = __smtx_model_eval M f → __smtx_model_eval M
        (if (plainHead f && plainHead g) = true then .Apply g (foldQuots ρ a) else if fieldHead f = true then
          .Apply f (foldQuots ρ a) else .Apply f a) =
          __smtx_model_eval M (.Apply f a) := by
      intro g hg
      split
      · next hp =>
        obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hp
        rw [eval_apply_plain M hp, eval_apply_plain M hq, iha, hg]
      · split
        · next hs => cases f <;> simp only [fieldHead, reduceCtorEq] at hs <;> simp only [__smtx_model_eval, iha]
        · rfl
    dsimp only
    split
    · exact key _ ihf
    · exact key _ rfl
  case ite a b c | store a b c =>
    simp only [foldQuots, __smtx_model_eval, ih a (by simp; omega), ih b (by simp; omega), ih c (by simp)]
  case plus a b | neg a b | mult a b | eq a b | lt a b | leq a b | gt a b | geq a b | and a b | or a b |
      imp a b | select a b =>
    simp only [foldQuots, __smtx_model_eval, ih a (by simp; omega), ih b (by simp)]
  case not a | uneg a | to_int a | to_real a => simp only [foldQuots, __smtx_model_eval, ih a (by simp)]
  all_goals rfl
termination_by t

end Inox.Rules
