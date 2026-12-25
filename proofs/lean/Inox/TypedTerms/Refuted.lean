/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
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


/-!
# Conditions that no model satisfies

The conditions under which a typing may fail (`GHold`) are often comparisons of integers that are
false whatever the values of their atoms, as `(<= (+ n 1) n)` where a function is applied to `n + 1`
at a parameter greater than `n`. `refutedInt` finds them: the two sides differ by a constant that
contradicts the comparison. Without them (`dropRefuted`) the typings hold the same.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Bridge Logos
open Eo SmtEval Smtm

/-- A sum of integers: the terms that it adds, those that it subtracts, and its constant. -/
structure Sum where
  pos : List SmtTerm
  neg : List SmtTerm
  k : Int

/-- The integer term `t` as a sum. -/
def sumOf : SmtTerm → Sum
  | .Numeral i => ⟨[], [], i⟩
  | .plus a b => let (x, y) := (sumOf a, sumOf b); ⟨x.pos ++ y.pos, x.neg ++ y.neg, x.k + y.k⟩
  | .neg a b => let (x, y) := (sumOf a, sumOf b); ⟨x.pos ++ y.neg, x.neg ++ y.pos, x.k - y.k⟩
  | .uneg a => let x := sumOf a; ⟨x.neg, x.pos, -x.k⟩
  | t => ⟨[t], [], 0⟩

/-- The integer that `a` exceeds `b` by, where it is the same in all models. -/
def diffOf (a b : SmtTerm) : Option Int :=
  let (x, y) := (sumOf a, sumOf b)
  if (x.pos ++ y.neg).isPerm (x.neg ++ y.pos) then some (x.k - y.k) else none

/-- The terms `a` and `b` are integers. -/
def ints (a b : SmtTerm) : Bool :=
  decide (__smtx_typeof a = .Int) && decide (__smtx_typeof b = .Int)

/-- The condition `g` is true in no model, as a comparison of integers that differ by a constant. -/
def refutedInt : SmtTerm → Bool
  | .leq a b => ints a b && (diffOf a b).any (0 < ·)
  | .lt a b => ints a b && (diffOf a b).any (0 ≤ ·)
  | .geq a b => ints a b && (diffOf a b).any (· < 0)
  | .gt a b => ints a b && (diffOf a b).any (· ≤ 0)
  | _ => false

/-- The integer that `t` holds in `M`. -/
noncomputable def intAt (M : SmtModel) (t : SmtTerm) : Int :=
  match __smtx_model_eval M t with
  | .Numeral i => i
  | _ => 0

/-- The sum of the integers that the terms `ts` hold in `M`. -/
noncomputable def intsAt (M : SmtModel) (ts : List SmtTerm) : Int := (ts.map (intAt M)).sum

theorem intsAt_append (M : SmtModel) (a b : List SmtTerm) :
    intsAt M (a ++ b) = intsAt M a + intsAt M b := by
  simp [intsAt]

theorem sumOf_eval {M : SmtModel} : ∀ (t : SmtTerm) {i : Int},
    __smtx_model_eval M t = .Numeral i →
    i = intsAt M (sumOf t).pos - intsAt M (sumOf t).neg + (sumOf t).k := by
  intro t
  fun_induction sumOf t with
  | case1 j => intro i h; simp only [__smtx_model_eval, SmtValue.Numeral.injEq] at h; simp [intsAt, h]
  | case2 a b x y he ha hb =>
    intro i h
    simp only [__smtx_model_eval] at h
    cases h1 : __smtx_model_eval M a <;> cases h2 : __smtx_model_eval M b <;>
      simp only [h1, h2, __smtx_model_eval_plus, SmtValue.Numeral.injEq, reduceCtorEq] at h
    rename_i m n
    cases he
    have h3 : @Eq Int m _ := ha h1
    have h4 : @Eq Int n _ := hb h2
    have h : @Eq Int (@HAdd.hAdd Int Int Int _ m n) i := h
    simp only [intsAt_append]
    omega
  | case3 a b x y he ha hb =>
    intro i h
    simp only [__smtx_model_eval] at h
    cases h1 : __smtx_model_eval M a <;> cases h2 : __smtx_model_eval M b <;>
      simp only [h1, h2, __smtx_model_eval__, SmtValue.Numeral.injEq, reduceCtorEq] at h
    rename_i m n
    cases he
    have h3 : @Eq Int m _ := ha h1
    have h4 : @Eq Int n _ := hb h2
    have h : @Eq Int (@HAdd.hAdd Int Int Int _ m (@Neg.neg Int _ n)) i := h
    simp only [intsAt_append]
    omega
  | case4 a x ha =>
    intro i h
    simp only [__smtx_model_eval] at h
    cases h1 : __smtx_model_eval M a <;>
      simp only [h1, __smtx_model_eval_uneg, SmtValue.Numeral.injEq, reduceCtorEq] at h
    rename_i m
    have h3 : @Eq Int m _ := ha h1
    have h : @Eq Int (@Neg.neg Int _ m) i := h
    show i = intsAt M (sumOf a).neg - intsAt M (sumOf a).pos + -(sumOf a).k
    omega
  | case5 t => intro i h; simp [intsAt, intAt, h]

theorem diffOf_eval {M : SmtModel} {a b : SmtTerm} {i j d : Int}
    (ha : __smtx_model_eval M a = .Numeral i) (hb : __smtx_model_eval M b = .Numeral j)
    (h : diffOf a b = some d) : i = j + d := by
  have h1 := sumOf_eval a ha
  have h2 := sumOf_eval b hb
  simp only [diffOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hp, rfl⟩ := h
  have hs := ((List.isPerm_iff.mp hp).map (intAt M)).sum_eq
  have : intsAt M ((sumOf a).pos ++ (sumOf b).neg) = intsAt M ((sumOf a).neg ++ (sumOf b).pos) := hs
  simp only [intsAt_append] at this
  omega

theorem ints_eval (hty : Inox.Extend.LogosTyping) {M : SmtModel} (hw : model_wf M)
    {a b : SmtTerm} (h : ints a b = true) :
    ∃ i j, __smtx_model_eval M a = .Numeral i ∧ __smtx_model_eval M b = .Numeral j := by
  simp only [ints, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi⟩ := int_of_typeof ((hty.1 M a hw (by rw [h.1]; simp)).1.trans h.1)
  obtain ⟨j, hj⟩ := int_of_typeof ((hty.1 M b hw (by rw [h.2]; simp)).1.trans h.2)
  exact ⟨i, j, hi, hj⟩

/-- A condition that `refutedInt` finds is true in no model. -/
theorem refutedInt_eval (hty : Inox.Extend.LogosTyping) {M : SmtModel} (hw : model_wf M)
    {g : SmtTerm} (h : refutedInt g = true) : __smtx_model_eval M g ≠ .Boolean true := by
  intro hg
  unfold refutedInt at h
  split at h
  case h_5 => cases h
  all_goals
    next a b =>
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, d, hd, hc⟩ := h
    obtain ⟨i, j, ha, hb⟩ := ints_eval hty hw hi
    have h1 : @Eq Int i (@HAdd.hAdd Int Int Int _ j d) := diffOf_eval ha hb hd
    simp only [__smtx_model_eval, ha, hb, __smtx_model_eval_leq, __smtx_model_eval_lt,
      __smtx_model_eval_geq, __smtx_model_eval_gt, native_zleq, native_zlt, SmtValue.Boolean.injEq,
      decide_eq_true_eq] at hg
    first
      | (have hg : @LE.le Int _ i j := hg; omega)
      | (have hg : @LT.lt Int _ i j := hg; omega)
      | (have hg : @LE.le Int _ j i := hg; omega)
      | (have hg : @LT.lt Int _ j i := hg; omega)

/-- The typings `gs` without the conditions that no model satisfies. -/
def dropRefuted (gs : List (List SmtTerm × TRef)) : List (List SmtTerm × TRef) :=
  gs.map fun (G, r) => (G.filter (!refutedInt ·), r)

theorem dropRefuted_ok [FunTyping] [FunCodes] (hty : Inox.Extend.LogosTyping) {D : List Data}
    {O : Oracle} {P : Program} {K : Inox.Lowered.CMap} {C : Codes} {CT : DCodes} {M : SmtModel}
    (hw : model_wf M) {gs : List (List SmtTerm × TRef)} (h : GHold D O P K C CT M gs) :
    GHold D O P K C CT M (dropRefuted gs) := by
  intro G r hm
  obtain ⟨⟨G0, _⟩, h0, he⟩ := List.mem_map.mp hm
  cases he
  refine (h G0 _ h0).imp_left fun ⟨g, hg, ht⟩ => ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, ht⟩
  cases hr : refutedInt g
  · rfl
  · exact absurd ht (refutedInt_eval hty hw hr)

end Inox.TypedTerms
