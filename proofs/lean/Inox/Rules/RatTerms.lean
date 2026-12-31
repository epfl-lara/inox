/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The terms whose values are rational numbers

The reals of Inox are the rational numbers and those of Logos are all of them. `ratB` finds the terms of arithmetic
that have rational values where their constants do, whose values are thus those of reals of Inox (`ratV_hasV`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The rational number that a term of the reals, or of the integers, writes, if it writes one. -/
def ratOfT : SmtTerm → Option ℚ
  | .Rational q => some q
  | .Numeral n => some (n : ℚ)
  | .uneg a => (ratOfT a).map (- ·)
  | .qdiv a b => (ratOfT a).bind fun p => (ratOfT b).bind fun q => if q = 0 then none else some (p / q)
  | _ => none

theorem eval_ratOfT {M : SmtModel} : ∀ {t : SmtTerm} {q : ℚ}, ratOfT t = some q →
    __smtx_to_real_coerce (__smtx_model_eval M t) = .Real (q : ℝ) := by
  intro t
  fun_induction ratOfT t with
  | case1 q =>
    intro q' h
    cases h
    simp [__smtx_model_eval, __smtx_to_real_coerce, native_rat_to_real]
  | case2 n =>
    intro q' h
    cases h
    simp [__smtx_model_eval, __smtx_to_real_coerce, native_int_to_real]
  | case3 a ih =>
    intro q' h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := ih hp
    simp only [__smtx_model_eval]
    cases hv : __smtx_model_eval M a <;> rw [hv] at this <;>
      simp_all [__smtx_to_real_coerce, __smtx_model_eval_uneg, native_rneg, native_zneg,
        native_int_to_real]
  | case4 a b iha ihb =>
    intro q' h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    rename_i hq0
    cases h
    have hq0' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    simp only [__smtx_model_eval, iha hp, ihb hq]
    simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
      native_rdiv_total, native_mk_real, hq0', __smtx_to_real_coerce]
  | case5 => intro _ h; cases h

/-- The value, if it is one, is an integer or a rational number. -/
def RatV (v : SmtValue) : Prop := v = .NotValue ∨ (∃ n, v = .Numeral n) ∨ ∃ q : ℚ, v = .Real (q : ℝ)

/-- Whether the value of the term is a rational number, where those of its constants among `cs` are. -/
def ratB (cs : List SmtTerm) : SmtTerm → Bool
  | .Rational _ | .Numeral _ | .to_real _ => true
  | .uneg a => ratB cs a
  | .plus a b | .neg a b | .mult a b | .qdiv_total a b => ratB cs a && ratB cs b
  | .qdiv a b => ratB cs a && (ratOfT b).any (· ≠ 0)
  | .ite _ a b => ratB cs a && ratB cs b
  | t => cs.contains t

theorem ratV_not : RatV .NotValue := .inl rfl

theorem ratV_int (n : native_Int) : RatV (.Numeral n) := .inr (.inl ⟨n, rfl⟩)

theorem ratV_real (q : ℚ) {r : ℝ} (h : r = q) : RatV (.Real r) := .inr (.inr ⟨q, by rw [h]⟩)

/-- The value of a term of `ratB` is rational. -/
theorem ratB_ok {M : SmtModel} {cs : List SmtTerm} (hcs : ∀ c ∈ cs, RatV (__smtx_model_eval M c)) :
    ∀ {t : SmtTerm}, ratB cs t = true → RatV (__smtx_model_eval M t) := by
  intro t
  fun_induction ratB cs t with
  | case1 q => intro _; exact ratV_real q rfl
  | case2 n => intro _; exact ratV_int n
  | case3 a =>
    intro _
    rw [__smtx_model_eval]
    cases __smtx_model_eval M a
    case Numeral n => exact ratV_real n (by simp [native_int_to_real])
    all_goals exact ratV_not
  | case4 a ih =>
    intro h
    rw [__smtx_model_eval]
    rcases ih h with hv | ⟨n, hv⟩ | ⟨q, hv⟩ <;> rw [hv]
    · exact ratV_not
    · exact ratV_int _
    · exact ratV_real (-q) (by simp [native_rneg])
  | case5 a b iha ihb | case6 a b iha ihb | case7 a b iha ihb | case8 a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    rw [__smtx_model_eval]
    rcases iha h.1 with hv | ⟨m, hv⟩ | ⟨p, hv⟩ <;> rcases ihb h.2 with hw | ⟨n, hw⟩ | ⟨q, hw⟩ <;>
      rw [hv, hw] <;> first
        | exact ratV_not
        | exact ratV_int _
        | solve | refine ratV_real (p + q) ?_; simp [native_rplus]
        | solve | refine ratV_real (p - q) ?_; simp [native_rplus, native_rneg, sub_eq_add_neg]
        | solve | refine ratV_real (p * q) ?_; simp [native_rmult]
        | solve | refine ratV_real (p / q) ?_; simp [native_rdiv_total]
        | solve | refine ratV_real ((m : ℚ) / n) ?_; simp [native_mk_real]
  | case9 a b iha =>
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨q, hq, h0⟩ := (Option.any_eq_true _ _).mp h.2
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast of_decide_eq_true h0
    simp only [__smtx_model_eval, eval_ratOfT (M := M) hq]
    rcases iha h.1 with hv | ⟨n, hv⟩ | ⟨p, hv⟩ <;> rw [hv] <;>
      simp only [__smtx_to_real_coerce, __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite,
        native_mk_real, __smtx_model_eval_qdiv_total, native_rdiv_total, native_int_to_real]
    · simpa [hq0, __smtx_model_eval_ite] using ratV_not
    · simpa [hq0, __smtx_model_eval_ite] using ratV_real (n / q) (by simp)
    · simpa [hq0, __smtx_model_eval_ite] using ratV_real (p / q) (by simp)
  | case10 c a b iha ihb =>
    intro h
    simp only [Bool.and_eq_true] at h
    rw [__smtx_model_eval]
    cases __smtx_model_eval M c
    case Boolean x =>
      cases x
      · exact ihb h.2
      · exact iha h.1
    all_goals exact ratV_not
  | case11 t => intro h; exact hcs _ (by simpa using h)

/-- The terms that `ratB` asks to be among its constants, in `t`. -/
def ratLeaves : SmtTerm → List SmtTerm
  | .Rational _ | .Numeral _ | .to_real _ => []
  | .uneg a | .qdiv a _ => ratLeaves a
  | .plus a b | .neg a b | .mult a b | .qdiv_total a b | .ite _ a b => ratLeaves a ++ ratLeaves b
  | t => [t]

/-- A term of the reals whose value is rational has the value of a real of Inox. -/
theorem ratV_hasV [FunTyping] [FunCodes] {D : List Data} {v : SmtValue} (h : RatV v) (ht : __smtx_typeof_value v = SmtType.Real) :
    ∃ w, HasV D w .RealType ∧ v = trV D w := by
  rcases h with rfl | ⟨n, rfl⟩ | ⟨q, rfl⟩
  · cases ht
  · cases ht
  · exact ⟨.RealV q.num q.den, hasV_real_of q, by simp [trV, ratOf_num_den, native_rat_to_real]⟩

end Inox.Rules
