module

public import Inox.TypedTerms.Negation
import all Inox.Semantics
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


/-! # The values of literal terms

The query says of a term such as `1` that it is typed only through the conditions of its type:
`(> 1 0)` for a refinement of the positive integers. Every model gives such a condition the same
value, which `groundVal` computes. Its operators are those of `Smtm.__smtx_model_eval`, except for
the comparisons, which are defined there for real numbers too and so can't be run. -/

open Eo SmtEval Smtm

namespace Inox.TypedTerms

/-- Whether two values of the Booleans, the integers or the bit vectors are equal. -/
def eqLit : SmtValue → SmtValue → Option Bool
  | .Boolean a, .Boolean b => some (decide (a = b))
  | .Numeral a, .Numeral b => some (decide (a = b))
  | .Binary w a, .Binary w' b => some (decide (w = w' ∧ a = b))
  | _, _ => none

/-- `<` of two integers. -/
def ltLit : SmtValue → SmtValue → Option Bool
  | .Numeral a, .Numeral b => some (native_zlt a b)
  | _, _ => none

/-- `<=` of two integers. -/
def leqLit : SmtValue → SmtValue → Option Bool
  | .Numeral a, .Numeral b => some (native_zleq a b)
  | _, _ => none

/-- `bvugt` of two bit vectors. -/
def ugtLit : SmtValue → SmtValue → Option Bool
  | .Binary _ a, .Binary _ b => some (native_zlt b a)
  | _, _ => none

/-- Whether the highest bit of a bit vector is set. -/
def signLit (n x : native_Int) : Option Bool :=
  eqLit (__smtx_model_eval_extract (.Numeral (native_zplus n (native_zneg 1)))
    (.Numeral (native_zplus n (native_zneg 1))) (.Binary n x)) (.Binary 1 1)

/-- `bvsgt` of two bit vectors. -/
def sgtLit : SmtValue → SmtValue → Option Bool
  | .Binary n a, .Binary m b => do
    let sa ← signLit n a
    let sb ← signLit m b
    pure ((!sa && sb) || (decide (sa = sb) && native_zlt b a))
  | _, _ => none

/-- An order that holds of equal bit vectors too. -/
def orEq (f : SmtValue → SmtValue → Option Bool) (a b : SmtValue) : Option Bool := do
  pure ((← f a b) || (← eqLit a b))

/-- The value of a term of literals, which every model gives it. -/
def groundVal : SmtTerm → Option SmtValue
  | .Boolean b => some (.Boolean b)
  | .Numeral n => some (.Numeral n)
  | .Binary w n => some (.Binary w n)
  | .not a => (groundVal a).map __smtx_model_eval_not
  | .uneg a => (groundVal a).map __smtx_model_eval_uneg
  | .bvnot a => (groundVal a).map __smtx_model_eval_bvnot
  | .bvneg a => (groundVal a).map __smtx_model_eval_bvneg
  | .or a b => do pure (__smtx_model_eval_or (← groundVal a) (← groundVal b))
  | .and a b => do pure (__smtx_model_eval_and (← groundVal a) (← groundVal b))
  | .imp a b => do pure (__smtx_model_eval_imp (← groundVal a) (← groundVal b))
  | .plus a b => do pure (__smtx_model_eval_plus (← groundVal a) (← groundVal b))
  | .neg a b => do pure (__smtx_model_eval__ (← groundVal a) (← groundVal b))
  | .mult a b => do pure (__smtx_model_eval_mult (← groundVal a) (← groundVal b))
  | .div_total a b => do pure (__smtx_model_eval_div_total (← groundVal a) (← groundVal b))
  | .mod_total a b => do pure (__smtx_model_eval_mod_total (← groundVal a) (← groundVal b))
  | .concat a b => do pure (__smtx_model_eval_concat (← groundVal a) (← groundVal b))
  | .bvand a b => do pure (__smtx_model_eval_bvand (← groundVal a) (← groundVal b))
  | .bvor a b => do pure (__smtx_model_eval_bvor (← groundVal a) (← groundVal b))
  | .bvxor a b => do pure (__smtx_model_eval_bvxor (← groundVal a) (← groundVal b))
  | .bvadd a b => do pure (__smtx_model_eval_bvadd (← groundVal a) (← groundVal b))
  | .bvsub a b => do pure (__smtx_model_eval_bvsub (← groundVal a) (← groundVal b))
  | .bvmul a b => do pure (__smtx_model_eval_bvmul (← groundVal a) (← groundVal b))
  | .bvudiv a b => do pure (__smtx_model_eval_bvudiv (← groundVal a) (← groundVal b))
  | .bvurem a b => do pure (__smtx_model_eval_bvurem (← groundVal a) (← groundVal b))
  | .bvshl a b => do pure (__smtx_model_eval_bvshl (← groundVal a) (← groundVal b))
  | .bvlshr a b => do pure (__smtx_model_eval_bvlshr (← groundVal a) (← groundVal b))
  | .eq a b => do pure (.Boolean (← eqLit (← groundVal a) (← groundVal b)))
  | .lt a b => do pure (.Boolean (← ltLit (← groundVal a) (← groundVal b)))
  | .gt a b => do pure (.Boolean (← ltLit (← groundVal b) (← groundVal a)))
  | .leq a b => do pure (.Boolean (← leqLit (← groundVal a) (← groundVal b)))
  | .geq a b => do pure (.Boolean (← leqLit (← groundVal b) (← groundVal a)))
  | .bvugt a b => do pure (.Boolean (← ugtLit (← groundVal a) (← groundVal b)))
  | .bvult a b => do pure (.Boolean (← ugtLit (← groundVal b) (← groundVal a)))
  | .bvuge a b => do pure (.Boolean (← orEq ugtLit (← groundVal a) (← groundVal b)))
  | .bvule a b => do pure (.Boolean (← orEq ugtLit (← groundVal b) (← groundVal a)))
  | .bvsgt a b => do pure (.Boolean (← sgtLit (← groundVal a) (← groundVal b)))
  | .bvslt a b => do pure (.Boolean (← sgtLit (← groundVal b) (← groundVal a)))
  | .bvsge a b => do pure (.Boolean (← orEq sgtLit (← groundVal a) (← groundVal b)))
  | .bvsle a b => do pure (.Boolean (← orEq sgtLit (← groundVal b) (← groundVal a)))
  | .ite c a b => do pure (__smtx_model_eval_ite (← groundVal c) (← groundVal a) (← groundVal b))
  | _ => none

section
variable {a b : SmtValue} {r : Bool}

theorem eqLit_eval (h : eqLit a b = some r) : __smtx_model_eval_eq a b = .Boolean r := by
  unfold eqLit at h
  split at h <;> cases h <;> simp [__smtx_model_eval_eq, native_veq]

theorem ltLit_eval (h : ltLit a b = some r) : __smtx_model_eval_lt a b = .Boolean r := by
  unfold ltLit at h
  split at h <;> cases h
  rfl

theorem leqLit_eval (h : leqLit a b = some r) : __smtx_model_eval_leq a b = .Boolean r := by
  unfold leqLit at h
  split at h <;> cases h
  rfl

theorem ugtLit_eval (h : ugtLit a b = some r) : __smtx_model_eval_bvugt a b = .Boolean r := by
  unfold ugtLit at h
  split at h <;> cases h
  rfl

theorem sgtLit_eval (h : sgtLit a b = some r) : __smtx_model_eval_bvsgt a b = .Boolean r := by
  unfold sgtLit at h
  split at h
  · next n x m y =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨sa, ha, sb, hb, rfl⟩ := h
    have hs : __smtx_model_eval_eq (.Boolean sa) (.Boolean sb) = .Boolean (decide (sa = sb)) :=
      eqLit_eval rfl
    unfold __smtx_model_eval_bvsgt
    simp only [__smtx_bv_sizeof_value, __smtx_model_eval__, eqLit_eval ha, eqLit_eval hb, hs,
      __smtx_model_eval_not, __smtx_model_eval_and, __smtx_model_eval_or, __smtx_model_eval_bvugt,
      native_not, native_and, native_or]
  · cases h

theorem orEq_eval {f : SmtValue → SmtValue → Option Bool} {g : SmtValue → SmtValue → SmtValue}
    (hf : ∀ {r}, f a b = some r → g a b = .Boolean r) (h : orEq f a b = some r) :
    __smtx_model_eval_or (g a b) (__smtx_model_eval_eq a b) = .Boolean r := by
  simp only [orEq, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h
  rw [hf hp, eqLit_eval hq]
  rfl

end

theorem of_two {f : SmtValue → SmtValue → SmtValue} {o p : Option SmtValue} {v : SmtValue}
    (h : (do pure (f (← o) (← p))) = some v) : ∃ x y, o = some x ∧ p = some y ∧ v = f x y := by
  cases o <;> cases p <;> cases h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem of_cmp {f : SmtValue → SmtValue → Option Bool} {o p : Option SmtValue} {v : SmtValue}
    (h : (do pure (.Boolean (← f (← o) (← p)))) = some v) :
    ∃ x y r, o = some x ∧ p = some y ∧ f x y = some r ∧ v = .Boolean r := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨x, hx, y, hy, r, hr, rfl⟩ := h
  exact ⟨x, y, r, hx, hy, hr, rfl⟩

/-- Every model gives a term of literals its value `groundVal`. -/
theorem groundVal_eval {M : SmtModel} :
    ∀ (t : SmtTerm) {v : SmtValue}, groundVal t = some v → __smtx_model_eval M t = v := by
  intro t
  fun_induction groundVal t with
  | case1 | case2 | case3 =>
    intro v h
    cases h
    simp only [__smtx_model_eval]
  | case4 | case5 | case6 | case7 =>
    rename_i ih
    intro v h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [__smtx_model_eval, ih hx]
  | case8 | case9 | case10 | case11 | case12 | case13 | case14 | case15 | case16 | case17
    | case18 | case19 | case20 | case21 | case22 | case23 | case24 | case25 | case26 =>
    rename_i ih ih'
    intro v h
    obtain ⟨x, y, hx, hy, rfl⟩ := of_two h
    simp only [__smtx_model_eval, ih hx, ih' hy]
  | case27 | case28 | case29 | case30 | case31 | case32 | case33 | case34 | case35 | case36
    | case37 | case38 | case39 =>
    rename_i ih ih'
    intro v h
    obtain ⟨x, y, r, hx, hy, hr, rfl⟩ := of_cmp h
    simp only [__smtx_model_eval, ih hx, ih' hy]
    first
      | exact eqLit_eval hr
      | exact ltLit_eval hr
      | exact leqLit_eval hr
      | exact ugtLit_eval hr
      | exact sgtLit_eval hr
      | exact orEq_eval ugtLit_eval hr
      | exact orEq_eval sgtLit_eval hr
  | case40 c a b ihc iha ihb =>
    intro v h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨z, hz, x, hx, y, hy, rfl⟩ := h
    simp only [__smtx_model_eval, ihc hz, iha hx, ihb hy]
  | case41 => intro v h; cases h

/-- Whether a term is false in every model, as its literals show. -/
def refuted (t : SmtTerm) : Bool := match groundVal t with
  | some (.Boolean false) => true
  | _ => false

theorem refuted_eval {M : SmtModel} {t : SmtTerm} (h : refuted t = true) :
    __smtx_model_eval M t = .Boolean false := by
  unfold refuted at h
  split at h
  · next hv => exact groundVal_eval t hv
  · cases h

/-- A term that holds among `G` is among those of `G` that aren't refuted. -/
theorem holds_not_refuted {M : SmtModel} {G : List SmtTerm}
    (h : ∃ g ∈ G, __smtx_model_eval M g = .Boolean true) :
    ∃ g ∈ G.filter (!refuted ·), __smtx_model_eval M g = .Boolean true := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, he⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro hr
  rw [refuted_eval hr] at he
  cases he

end Inox.TypedTerms
