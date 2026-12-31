/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Binders
public import Inox.FLocal
import all Inox.FEval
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


namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

section EvCases
variable {n : Int} {Γ : List (Id × Ty)}

/-- The agreement for a conditional. -/
private theorem ev_ite {c a b : Expr} {T : Ty} (ihc : Ev G O P D S n Γ c .BooleanType)
    (iha : Ev G O P D S n Γ a T) (ihb : Ev G O P D S n Γ b T) :
    Ev G O P D S n Γ (.IfExpr c a b) T := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i b hb
  obtain ⟨_, hcM⟩ := ihc env _ hE (eval_bool_ok hb)
  cases b
  · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
    obtain ⟨hv, hbM⟩ := ihb env v hE he
    exact ⟨hv, fun M hw hc hV => by
      simp only [tr, __smtx_model_eval, hcM M hw hc hV, hbM M hw hc hV, trV]; rfl⟩
  · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    obtain ⟨hv, haM⟩ := iha env v hE he
    exact ⟨hv, fun M hw hc hV => by
      simp only [tr, __smtx_model_eval, hcM M hw hc hV, haM M hw hc hV, trV]; rfl⟩

/-- The agreement for an implication. -/
private theorem ev_implies (hty : LogosTyping) (hS : SigOk D S) {a b : Expr}
    (htb : HasTy D S Γ b .BooleanType) (iha : Ev G O P D S n Γ a .BooleanType)
    (ihb : Ev G O P D S n Γ b .BooleanType) : Ev G O P D S n Γ (.Implies a b) .BooleanType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨_, haM⟩ := iha env _ hE (eval_bool_ok hx)
  cases x
  · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    obtain ⟨y, hy⟩ := Inox.Extend.eval_bool hty hw (tr_typeof hS htb)
    simp only [tr, __smtx_model_eval, haM M hw hc hV, hy, trV]; rfl
  · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    ok_split he
    rename_i y hy
    cases he
    obtain ⟨_, hbM⟩ := ihb env _ hE (eval_bool_ok hy)
    exact ⟨trivial, fun M hw hc hV => by
      simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV, trV]; rfl⟩

/-- The agreement for an equality. -/
private theorem ev_equals (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {a b : Expr} {T : Ty}
    (hEq : EqTy D T ∨ FunEq S T ∨ (∃ A, T = .SetType A ∧ FunEq S A)) (iha : Ev G O P D S n Γ a T)
    (ihb : Ev G O P D S n Γ b T) : Ev G O P D S n Γ (.Equals a b) .BooleanType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  ok_split he
  rename_i same hsame
  cases he
  obtain ⟨hxT, haM⟩ := iha env _ hE hx
  obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
  refine ⟨trivial, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV]
  have hsame' : same = decide (trV D x = trV D y) := by
    rcases hEq with hEq | ⟨As, B, rfl, hfa⟩ | ⟨A, rfl, hA⟩
    · rw [value_eq_hasV hS.data hO P hPD hEq hxT hyT] at hsame
      cases hsame
      rfl
    swap
    · -- two sets of function values: each is a subset of the other, as their elements compare
      obtain ⟨Bx, xs, rfl, hBx, hA', hxs⟩ := hasV_set hxT
      obtain ⟨By, ys, rfl, hBy, _, hys⟩ := hasV_set hyT
      have hC := cmpV_of hO hS hPD hct (.inr hA)
      rw [trV_retag xs hBx hA', trV_retag ys hBy hA']
      have hiff := trV_set_eq hS.data hA' hxs hys
      rw [hO.value_eq] at hsame
      dsimp only at hsame
      ok_split hsame
      rename_i sub hsub
      have h1 := subset_cmp hO P hC hxs hys hsub
      cases sub
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at hsame
        cases hsame
        symm
        apply decide_eq_false
        rw [hiff]
        intro h
        have := (decide_eq_false_iff_not.mp h1.symm)
        exact this fun w hw => (h w).mp hw
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at hsame
        rw [subset_cmp hO P hC hys hxs hsame]
        apply decide_eq_decide.mpr
        rw [hiff]
        have h1' := of_decide_eq_true h1.symm
        exact ⟨fun h2 w => ⟨h1' w, h2 w⟩, fun h w hw => (h w).mpr hw⟩
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hfa
      obtain ⟨hsS, happ, hps, -⟩ := findApp_spec hs
      exact hct.2.2.1 s hsS happ _ _ x y same (by
        cases hp : s.params with
        | nil => simp [hp] at hps
        | cons q qs =>
          rw [hp] at hps
          simp only [List.map_cons, List.cons.injEq] at hps
          simp [hps.1]) hxT hyT hsame
  subst hsame'
  exact eval_eq_trV hS.data hxT

/-- The agreement for the integer operations that never fail. -/
private theorem ev_arith {a b e : Expr} (ha : HasTy D S Γ a .IntegerType)
    (iha : Ev G O P D S n Γ a .IntegerType) (ihb : Ev G O P D S n Γ b .IntegerType)
    (hop : e = .Plus a b ∨ e = .Minus a b ∨ e = .Times a b) : Ev G O P D S n Γ e .IntegerType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl⟩ := hasV_int hxT
    obtain ⟨j, rfl⟩ := hasV_int hyT
    simp only [arith_plus, arith_minus, arith_times] at he
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hw hc hV, hbM M hw hc hV, trV,
      __smtx_model_eval_plus, __smtx_model_eval__, __smtx_model_eval_mult, native_zplus,
      native_zneg, native_zmult, Int.sub_eq_add_neg]

/-- The agreement for the integer division, remainder and modulo. -/
private theorem ev_divrem {a b e : Expr} (ha : HasTy D S Γ a .IntegerType)
    (iha : Ev G O P D S n Γ a .IntegerType) (ihb : Ev G O P D S n Γ b .IntegerType)
    (hop : e = .Division a b ∨ e = .Remainder a b ∨ e = .Modulo a b) :
    Ev G O P D S n Γ e .IntegerType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl⟩ := hasV_int hxT
    obtain ⟨j, rfl⟩ := hasV_int hyT
    simp only [arith_div, arith_rem, arith_mod] at he
    split at he
    · cases he
    rename_i hj
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, __smtx_model_eval, haM M hw hc hV,
      hbM M hw hc hV, trV, __smtx_model_eval_eq, native_veq, hj, __smtx_model_eval_ite,
      __smtx_model_eval_div_total,
      __smtx_model_eval_mod_total, native_div_total, native_mod_total]

/-- The agreement for the negation of an integer. -/
private theorem ev_uminus {a : Expr} (ha : HasTy D S Γ a .IntegerType)
    (ih : Ev G O P D S n Γ a .IntegerType) : Ev G O P D S n Γ (.UMinus a) .IntegerType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨i, rfl⟩ := hasV_int hxT
  simp only [arith_neg] at he
  cases he
  refine ⟨trivial, fun M hw hc hV => ?_⟩
  simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
    haM M hw hc hV, trV, __smtx_model_eval_uneg, native_zneg, Int.zero_sub]

/-- The agreement for the comparisons of integers. -/
private theorem ev_cmp {a b e : Expr} (ha : HasTy D S Γ a .IntegerType)
    (iha : Ev G O P D S n Γ a .IntegerType) (ihb : Ev G O P D S n Γ b .IntegerType)
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    Ev G O P D S n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl⟩ := hasV_int hxT
    obtain ⟨j, rfl⟩ := hasV_int hyT
    simp only [arith_lt, arith_le] at he
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hw hc hV, hbM M hw hc hV, trV, __smtx_model_eval_lt, __smtx_model_eval_leq,
          __smtx_model_eval_gt, __smtx_model_eval_geq,
      native_zlt, native_zleq]
  · congr 1; rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm
  · congr 1; rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm

/-- The agreement for the bit-vector operations that never fail. -/
private theorem ev_bvarith {a b e : Expr} {s : Bool} {w : Int} (ha : HasTy D S Γ a (.BVType s w))
    (iha : Ev G O P D S n Γ a (.BVType s w)) (ihb : Ev G O P D S n Γ b (.BVType s w))
    (hop : e = .Plus a b ∨ e = .Minus a b ∨ e = .Times a b) : Ev G O P D S n Γ e (.BVType s w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [arith_plus, arith_minus, arith_times, same_bv, decide_true, Bool.and_self,
      ↓reduceDIte, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    first | exact bvadd_eq hw i j | exact bvsub_eq hw i j | exact bvmul_eq hw i j

/-- The agreement for the division of unsigned bit-vectors. -/
private theorem ev_bvDiv {a b : Expr} {w : Int} (ha : HasTy D S Γ a (.BVType false w))
    (iha : Ev G O P D S n Γ a (.BVType false w)) (ihb : Ev G O P D S n Γ b (.BVType false w)) :
    Ev G O P D S n Γ (.Division a b) (.BVType false w) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  obtain ⟨hxT, haM⟩ := iha env _ hE hx
  obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
  by_cases hz : j = 0
  · simp only [arith_div, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
      Bool.false_eq_true, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    rw [bvudiv_eq hw hi0, ite_eq_left_of_eq_true _ _ (eq_true hz)]
  · simp only [arith_div, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
      Bool.false_eq_true, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    rw [bvudiv_eq hw hi0, ite_eq_right_of_eq_false _ _ (eq_false hz)]

/-- The agreement for the remainder of unsigned bit-vectors. -/
private theorem ev_bvRem {a b : Expr} {w : Int} (ha : HasTy D S Γ a (.BVType false w))
    (iha : Ev G O P D S n Γ a (.BVType false w)) (ihb : Ev G O P D S n Γ b (.BVType false w)) :
    Ev G O P D S n Γ (.Remainder a b) (.BVType false w) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  obtain ⟨hxT, haM⟩ := iha env _ hE hx
  obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
  by_cases hz : j = 0
  · simp only [arith_rem, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
      Bool.false_eq_true, Result.Ok.injEq] at he
    subst he
    refine ⟨hxT, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    rw [bvurem_eq (D := D) hw hi0 hi, ite_eq_left_of_eq_true _ _ (eq_true hz)]
    rfl
  · simp only [arith_rem, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
      Bool.false_eq_true, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    rw [bvurem_eq hw hi0 hi, ite_eq_right_of_eq_false _ _ (eq_false hz)]

/-- The agreement for the negation of a bit-vector. -/
private theorem ev_bvNeg {a : Expr} {s : Bool} {w : Int} (ha : HasTy D S Γ a (.BVType s w))
    (ih : Ev G O P D S n Γ a (.BVType s w)) : Ev G O P D S n Γ (.UMinus a) (.BVType s w) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  simp only [arith_neg, Result.Ok.injEq] at he
  subst he
  refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
  simp only [tr, isBv_eq ha, Ty.isBv, ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, trV]
  exact bvneg_eq hw i

/-- The agreement for the complement of a bit-vector. -/
private theorem ev_bvNot {a : Expr} {s : Bool} {w : Int}
    (ih : Ev G O P D S n Γ a (.BVType s w)) : Ev G O P D S n Γ (.BVNot a) (.BVType s w) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  simp only [Result.Ok.injEq] at he
  subst he
  have hp := pow2_eq (Int.le_of_lt hw)
  refine ⟨hasV_bv_of hw (by omega) (by omega), fun M hwf hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, haM M hwf hc hV, trV]
  exact bvnot_eq (D := D) (s := false) hw hi0 hi

/-- The agreement for the comparisons of unsigned bit-vectors. -/
private theorem ev_bvcmp {a b e : Expr} {w : Int} (ha : HasTy D S Γ a (.BVType false w))
    (iha : Ev G O P D S n Γ a (.BVType false w)) (ihb : Ev G O P D S n Γ b (.BVType false w))
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    Ev G O P D S n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [arith_lt, arith_le, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte,
      Bool.false_eq_true] at he
    cases he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
        ↓reduceIte, __smtx_model_eval, haM M hwf hc hV,
      hbM M hwf hc hV, trV]
    simp [__smtx_model_eval_bvult, __smtx_model_eval_bvule, __smtx_model_eval_bvugt,
      __smtx_model_eval_bvuge, __smtx_model_eval_or, __smtx_model_eval_eq, native_veq, native_or,
      native_zlt]
  · simp only [← Bool.decide_or, ← decide_not]
    exact decide_eq_decide.mpr
      ⟨fun h => h.elim (fun h => Int.not_lt.mpr (Int.le_of_lt h))
          (fun h => by rw [h]; exact Int.lt_irrefl _),
        fun h => (Int.lt_or_eq_of_le (Int.not_lt.mp h)).imp id Eq.symm⟩
  · simp only [← Bool.decide_or, ← decide_not]
    exact decide_eq_decide.mpr
      ⟨fun h => h.elim (fun h => Int.not_lt.mpr (Int.le_of_lt h))
          (fun h => by rw [h]; exact Int.lt_irrefl _),
        fun h => (Int.lt_or_eq_of_le (Int.not_lt.mp h)).imp id Eq.symm⟩

/-- The agreement for the modulo of unsigned bit-vectors. -/
private theorem ev_bvMod {a b : Expr} {w : Int} (ha : HasTy D S Γ a (.BVType false w))
    (iha : Ev G O P D S n Γ a (.BVType false w)) (ihb : Ev G O P D S n Γ b (.BVType false w)) :
    Ev G O P D S n Γ (.Modulo a b) (.BVType false w) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  obtain ⟨hxT, haM⟩ := iha env _ hE hx
  obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
  by_cases hz : j = 0
  · simp only [arith_mod, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
      Bool.false_eq_true, Result.Ok.injEq] at he
    subst he
    refine ⟨hxT, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
    rw [bvurem_eq (D := D) hw hi0 hi, ite_eq_left_of_eq_true _ _ (eq_true hz)]
    rfl
  · have hneg : ¬(j < 0 ∧ ¬i % j = 0) := fun h => by omega
    simp only [arith_mod, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte, hz,
      Bool.false_eq_true, hneg, Result.Ok.injEq] at he
    subst he
    refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
    rw [bvurem_eq (D := D) hw hi0 hi, ite_eq_right_of_eq_false _ _ (eq_false hz)]
    simp [trem, tdiv, hi0, Int.emod_def]

/-- The agreement for the division, remainder and modulo of signed bit-vectors. -/
private theorem ev_sdiv {a b e : Expr} {w : Int} (ha : HasTy D S Γ a (.BVType true w))
    (iha : Ev G O P D S n Γ a (.BVType true w)) (ihb : Ev G O P D S n Γ b (.BVType true w))
    (hop : e = .Division a b ∨ e = .Remainder a b ∨ e = .Modulo a b) :
    Ev G O P D S n Γ e (.BVType true w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    first
      | (obtain ⟨hv, hm⟩ := bvsdiv_eq (D := D) hw hi0 hi hj0 hj he
         refine ⟨hv, fun M hwf hc hV => ?_⟩
         simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,            ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨hv, hm⟩ := bvsrem_eq (D := D) hw hi0 hi hj0 hj he
         refine ⟨hv, fun M hwf hc hV => ?_⟩
         simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,            ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨hv, hm⟩ := bvsmod_eq (D := D) hw hi0 hi hj0 hj he
         refine ⟨hv, fun M hwf hc hV => ?_⟩
         simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned,            ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)

/-- The agreement for the comparisons of signed bit-vectors. -/
private theorem ev_scmp {a b e : Expr} {w : Int} (ha : HasTy D S Γ a (.BVType true w))
    (iha : Ev G O P D S n Γ a (.BVType true w)) (ihb : Ev G O P D S n Γ b (.BVType true w))
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    Ev G O P D S n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [arith_lt, arith_le, same_bv, bv_int, decide_true, Bool.and_self, ↓reduceDIte]
      at he
    cases he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, isSigned_eq ha, Ty.isBv, Ty.isSigned, ↓reduceIte,
      __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV, __smtx_model_eval_bvslt,
      __smtx_model_eval_bvsle, bvsgt_eq hw hi0 hi hj0 hj, bvsgt_eq hw hj0 hj hi0 hi,
      bvsge_eq hw hi0 hi hj0 hj, bvsge_eq hw hj0 hj hi0 hi]

/-- The agreement for the conversion of a bit-vector to an integer. -/
private theorem ev_bv2int {a : Expr} {s : Bool} {w : Int} (ha : HasTy D S Γ a (.BVType s w))
    (ih : Ev G O P D S n Γ a (.BVType s w)) : Ev G O P D S n Γ (.BVToInt a) .IntegerType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  simp only [Result.Ok.injEq] at he
  subst he
  refine ⟨trivial, fun M hwf hc hV => ?_⟩
  cases s
  · simp only [tr, isSigned_eq ha, Ty.isSigned, Bool.false_eq_true, ↓reduceIte,
      __smtx_model_eval, haM M hwf hc hV, trV, __smtx_model_eval_ubv_to_int, bv_int,
      ↓reduceDIte]
  · simp only [tr, isSigned_eq ha, Ty.isSigned, ↓reduceIte, __smtx_model_eval,
      haM M hwf hc hV, trV, __smtx_model_eval_sbv_to_int, bv_int, ↓reduceDIte,
      uts_eq hw hi0 hi]

/-- The agreement for the conversion of an integer to a bit-vector. -/
private theorem ev_int2bv {a : Expr} {s : Bool} {w : Int} (hw : 0 < w)
    (ih : Ev G O P D S n Γ a .IntegerType) : Ev G O P D S n Γ (.IntToBV w s a) (.BVType s w) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i i hi
  obtain ⟨-, haM⟩ := ih env _ hE (eval_int_ok hi)
  simp only [Result.Ok.injEq] at he
  subst he
  refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
  simp [tr, __smtx_model_eval, haM M hwf hc hV, trV, __smtx_model_eval_int_to_bv,
    native_mod_total, bv, pow2_eq (Int.le_of_lt hw), int_pow2_eq (Int.le_of_lt hw)]

/-- The agreement for the bitwise operations on bit-vectors. -/
private theorem ev_bvbit {a b e : Expr} {s : Bool} {w : Int}
    (iha : Ev G O P D S n Γ a (.BVType s w)) (ihb : Ev G O P D S n Γ b (.BVType s w))
    (hop : e = .BVAnd a b ∨ e = .BVOr a b ∨ e = .BVXor a b) : Ev G O P D S n Γ e (.BVType s w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte, Result.Ok.injEq,
      bit_op] at he
    subst he
    first
      | (obtain ⟨h0, h1, hm⟩ := bvand_eq hw hi0 hi hj0 hj
         refine ⟨hasV_bv_of hw h0 h1, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨h0, h1, hm⟩ := bvor_eq hw hi0 hi hj0 hj
         refine ⟨hasV_bv_of hw h0 h1, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)
      | (obtain ⟨h0, h1, hm⟩ := bvxor_eq hw hi0 hi hj0 hj
         refine ⟨hasV_bv_of hw h0 h1, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact hm)

/-- The agreement for the shifts of bit-vectors. -/
private theorem ev_bvshift {a b e : Expr} {s : Bool} {w : Int}
    (iha : Ev G O P D S n Γ a (.BVType s w)) (ihb : Ev G O P D S n Γ b (.BVType s w))
    (hop : e = .BVShiftLeft a b ∨ e = .BVAShiftRight a b ∨ e = .BVLShiftRight a b) :
    Ev G O P D S n Γ e (.BVType s w) := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    obtain ⟨j, rfl, -, hj0, hj⟩ := hasV_bv hyT
    simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte, Result.Ok.injEq,
      bit_op] at he
    subst he
    first
      | (refine ⟨hasV_bvmk hw _, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         first | exact bvshl_eq hw hj0 | exact bvashr_eq hw hi0 hi hj0)
      | (have hr := lshr_range hi0 hi (pow2_pos (shift_amount w j))
         refine ⟨hasV_bv_of hw hr.1 hr.2, fun M hwf hc hV => ?_⟩
         simp only [tr, __smtx_model_eval, haM M hwf hc hV, hbM M hwf hc hV, trV]
         exact bvlshr_eq hw hi0 hi hj0)

/-- The agreement for the narrowing of a bit-vector. -/
private theorem ev_narrow {a : Expr} {s : Bool} {w v : Int} (hv : 0 < v) (hvw : v < w)
    (ih : Ev G O P D S n Γ a (.BVType s w)) :
    Ev G O P D S n Γ (.BVNarrowingCast a v) (.BVType s v) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  simp only [bv_cast, Result.Ok.injEq] at he
  subst he
  refine ⟨hasV_bvmk hv _, fun M hwf hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, haM M hwf hc hV, trV]
  exact extract_eq hv (Int.le_of_lt hvw)

/-- The agreement for the widening of a bit-vector. -/
private theorem ev_widen {a : Expr} {s : Bool} {w v : Int} (ha : HasTy D S Γ a (.BVType s w))
    (hwv : w < v) (ih : Ev G O P D S n Γ a (.BVType s w)) :
    Ev G O P D S n Γ (.BVWideningCast a v) (.BVType s v) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
  simp only [bv_cast, Result.Ok.injEq] at he
  subst he
  refine ⟨hasV_bvmk (by omega) _, fun M hwf hc hV => ?_⟩
  cases s
  · simp only [tr, isSigned_eq ha, width_eq ha, Ty.isSigned, Ty.width, Bool.false_eq_true,
      ↓reduceIte, __smtx_model_eval, haM M hwf hc hV, trV]
    exact zero_extend_eq hw hi0 hi (Int.le_of_lt hwv)
  · simp only [tr, isSigned_eq ha, width_eq ha, Ty.isSigned, Ty.width, ↓reduceIte,
      __smtx_model_eval, haM M hwf hc hV, trV]
    exact sign_extend_eq hw hi0 hi (Int.le_of_lt hwv)

/-- The agreement for a fraction literal. -/
private theorem ev_frac {k d : Int} (hd : d ≠ 0) :
    Ev G O P D S n Γ (.FractionLiteral k d) .RealType := by
  intro env v hE he
  rw [fevalA, real_eq hd] at he
  cases he
  refine ⟨hasV_real_of _, fun M _ _ _ => ?_⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  by_cases hneg : d < 0
  · simp [tr, hneg, __smtx_model_eval, trV, ratOf_num_den, native_mk_rational, native_rat_to_real]
    simp [ratOf]
  simp [tr, hneg, __smtx_model_eval, lit_eval, trV, ratOf_num_den, __smtx_to_real_coerce,
    __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
    native_rdiv_total, native_rat_to_real, native_mk_real, native_int_to_real, hd']
  simp [ratOf]

/-- The agreement for the real operations that never fail. -/
private theorem ev_rarith {a b e : Expr} (ha : HasTy D S Γ a .RealType)
    (iha : Ev G O P D S n Γ a .RealType) (ihb : Ev G O P D S n Γ b .RealType)
    (hop : e = .Plus a b ∨ e = .Minus a b ∨ e = .Times a b) : Ev G O P D S n Γ e .RealType := by
  rcases hop with rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨p, rfl⟩ := hasV_real hxT
    obtain ⟨q, rfl⟩ := hasV_real hyT
    simp only [arith_plus, arith_minus, arith_times] at he
    rw [real_eq (den_mul_ne p q)] at he
    cases he
    refine ⟨hasV_real_of _, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hwf hc hV, hbM M hwf hc hV, trV, ratOf_num_den, __smtx_model_eval_plus,
      __smtx_model_eval__, __smtx_model_eval_mult, native_rplus, native_rneg, native_rmult,
      native_rat_to_real, ratOf_add, ratOf_sub, ratOf_mul]
    congr 1
  all_goals push_cast; ring

/-- The agreement for the division of reals. -/
private theorem ev_rDiv {a b : Expr} (ha : HasTy D S Γ a .RealType)
    (iha : Ev G O P D S n Γ a .RealType) (ihb : Ev G O P D S n Γ b .RealType) :
    Ev G O P D S n Γ (.Division a b) .RealType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  obtain ⟨hxT, haM⟩ := iha env _ hE hx
  obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
  obtain ⟨p, rfl⟩ := hasV_real hxT
  obtain ⟨q, rfl⟩ := hasV_real hyT
  by_cases hz : q.num = 0
  · simp [arith_div, hz] at he
  simp only [arith_div, hz, ↓reduceDIte] at he
  have hd : (p.den : Int) * q.num ≠ 0 :=
    Int.mul_ne_zero (by exact_mod_cast p.den_ne_zero) hz
  rw [real_eq hd] at he
  cases he
  refine ⟨hasV_real_of _, fun M hwf hc hV => ?_⟩
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Rat.num_ne_zero.mp hz)
  simp [tr, isBv_eq ha, isReal_eq ha, Ty.isBv, Ty.isReal, __smtx_model_eval, haM M hwf hc hV,
    hbM M hwf hc hV, trV, ratOf_num_den, __smtx_to_real_coerce, ratOf_div p hz,
    __smtx_model_eval_eq, native_veq, __smtx_model_eval_ite, __smtx_model_eval_qdiv_total,
    native_rdiv_total, native_rat_to_real, native_mk_real, hq]

/-- The agreement for the negation of a real. -/
private theorem ev_rNeg {a : Expr} (ha : HasTy D S Γ a .RealType)
    (ih : Ev G O P D S n Γ a .RealType) : Ev G O P D S n Γ (.UMinus a) .RealType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  obtain ⟨hxT, haM⟩ := ih env _ hE hx
  obtain ⟨p, rfl⟩ := hasV_real hxT
  simp only [arith_neg] at he
  cases he
  have hv : Value.RealV (0 - p.num) p.den = .RealV (-p).num (-p).den := by simp
  rw [hv]
  refine ⟨hasV_real_of _, fun M hwf hc hV => ?_⟩
  simp [tr, isBv_eq ha, Ty.isBv, __smtx_model_eval, haM M hwf hc hV, trV, ratOf_num_den,
    __smtx_model_eval_uneg, native_rneg, native_rat_to_real, ratOf_neg]

/-- The agreement for the comparisons of reals. -/
private theorem ev_rcmp {a b e : Expr} (ha : HasTy D S Γ a .RealType)
    (iha : Ev G O P D S n Γ a .RealType) (ihb : Ev G O P D S n Γ b .RealType)
    (hop : e = .LessThan a b ∨ e = .GreaterThan a b ∨ e = .LessEquals a b ∨
      e = .GreaterEquals a b) :
    Ev G O P D S n Γ e .BooleanType := by
  rcases hop with rfl | rfl | rfl | rfl
  all_goals
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE hx
    obtain ⟨hyT, hbM⟩ := ihb env _ hE hy
    obtain ⟨p, rfl⟩ := hasV_real hxT
    obtain ⟨q, rfl⟩ := hasV_real hyT
    simp only [arith_lt, arith_le] at he
    cases he
    refine ⟨trivial, fun M hwf hc hV => ?_⟩
    simp only [tr, isBv_eq ha, Ty.isBv, Bool.false_eq_true, ↓reduceIte, __smtx_model_eval,
      haM M hwf hc hV, hbM M hwf hc hV, trV, ratOf_num_den, __smtx_model_eval_lt,
      __smtx_model_eval_leq, __smtx_model_eval_gt, __smtx_model_eval_geq, native_rlt, native_rleq,
      native_rat_to_real, Rat.cast_lt, Rat.cast_le]
    congr 1
    first
      | exact decide_eq_decide.mpr (Rat.lt_iff _ _)
      | (rw [← decide_not]
         exact decide_eq_decide.mpr (not_lt.symm.trans (not_congr (Rat.lt_iff _ _))))

/-- The agreement for a call of a function of the program. -/
private theorem ev_invoke (hct : CallTy G O P D S n) {s : Sig} {args : List Expr}
    (hs : findSig S s.name = some s) (hl : args.length = s.params.length) (hp : s.prop = false)
    (ih : ∀ p ∈ args.zip (s.params.map Prod.snd), Ev G O P D S n Γ p.1 p.2) :
    Ev G O P D S n Γ (.FunctionInvocation s.name [] args) s.ret := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  have hmem := (findSig_spec hs).1
  obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl) ih hvs
  refine ⟨hct.1 s hmem hp _ vs v hvsT he, fun M hw hc hV => ?_⟩
  simp only [tr, hs, trs_eq]
  rw [eval_spine M _ _ rfl, hvsM M hw hc hV]
  exact hc.1 s hmem hp _ vs v hvsT he

/-- The agreement for the application of a function value. -/
private theorem ev_app (hct : CallTy G O P D S n) {f : Expr} {args : List Expr} {As : List Ty}
    {B : Ty} {s : Sig} (hs : findApp S As B = some s) (hf : HasTy D S Γ f (.FunctionType As B))
    (hl : args.length = As.length) (ihf : Ev G O P D S n Γ f (.FunctionType As B))
    (ih : ∀ p ∈ args.zip As, Ev G O P D S n Γ p.1 p.2) :
    Ev G O P D S n Γ (.Application f args) B := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i c hcv
  ok_split he
  rename_i vs hvs
  obtain ⟨hmem, happ, hps, hret⟩ := findApp_spec hs
  obtain ⟨hcT, hcM⟩ := ihf env c hE hcv
  obtain ⟨hvsT, hvsM⟩ := ev_list hE args As vs hl ih hvs
  have hall : List.Forall₂ (HasV D) (c :: vs) (s.params.map Prod.snd) := by
    rw [hps]; exact .cons hcT hvsT
  refine ⟨hret ▸ hct.2.1 s hmem happ c vs v hall he, fun M hw hc hV => ?_⟩
  simp only [tr, tyE_eq hf, hs, trs_eq]
  rw [eval_spine M _ _ rfl]
  simp only [List.map_cons, hcM M hw hc hV, hvsM M hw hc hV]
  exact hc.2.1 s hmem happ c vs v hall he

/-- The agreement for the application of a constructor. -/
private theorem ev_adt (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {c : Id} {d : Data}
    {i : Nat} {fs : List (Id × Ty)} {args : List Expr} (hc : findCtor D c = some (d, i, fs))
    (hl : args.length = fs.length)
    (ih : ∀ p ∈ args.zip (fs.map Prod.snd), Ev G O P D S n Γ p.1 p.2) :
    Ev G O P D S n Γ (.ADT c [] args) (.ADTType d.name []) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  obtain ⟨hvsT, hvsM⟩ := ev_list hE args (fs.map Prod.snd) vs (by simpa using hl) ih hvs
  have hv : v = .ADTV c [] vs := by
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
    rw [fconstructA] at he
    simp only [hlc, hls, hO.resolve_all] at he
    cases he; rfl
  subst hv
  refine ⟨hasV_adt hc hvsT, fun M hw hcl hV => ?_⟩
  simp only [tr, hc, trs_eq, trV, trVs_eq]
  rw [eval_spine M _ _ rfl, hvsM M hw hcl hV]
  apply applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike])
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  clear hvsM hvs he
  generalize fs.map Prod.snd = Ts at hvsT
  induction hvsT with
  | nil => cases hu
  | cons h _ ihh =>
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact trV_ne hS.data h
    · exact ihh hu'

/-- The agreement for a tuple. -/
private theorem ev_tuple (hS : SigOk D S) {es : List Expr} {Ts : List Ty}
    (hT : FragTy D (.TupleType Ts)) (hl : es.length = Ts.length)
    (hes : ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2) (ih : ∀ p ∈ es.zip Ts, Ev G O P D S n Γ p.1 p.2) :
    Ev G O P D S n Γ (.Tuple es) (.TupleType Ts) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  cases he
  obtain ⟨hvsT, hvsM⟩ := ev_list hE es Ts vs hl ih hvs
  obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple hT
  refine ⟨hasV_tuple_of hT hvsT, fun M hw hcl hV => ?_⟩
  simp only [tr, tyEs_of hl hes, hT', trs_eq, trV_tuple hS.data hf hvsT]
  rw [eval_spine M _ _ rfl, hvsM M hw hcl hV]
  apply applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike])
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨T, _, hT⟩ := forall₂_left_of_mem hvsT u hu
  exact trV_ne hS.data hT

/-- The agreement for the selection of a component of a tuple. -/
private theorem ev_tupSel (hS : SigOk D S) {e : Expr} {Ts : List Ty} {i : Int} {T : Ty}
    (he : HasTy D S Γ e (.TupleType Ts)) (hT : Ts[(i - 1).toNat]? = some T)
    (ih : Ev G O P D S n Γ e (.TupleType Ts)) : Ev G O P D S n Γ (.TupleSelect e i) T := by
  intro env v hE hev
  rw [fevalA] at hev
  ok_split hev
  rename_i w hw
  obtain ⟨hwT, hM⟩ := ih env _ hE hw
  obtain ⟨vs, rfl, hvs⟩ := hasV_tuple hwT
  dsimp only at hev
  have hvj := (nth_spec vs i v hev).2
  have hv : HasV D v T := forall₂_getElem? hvs hvj hT
  obtain ⟨hTs, d, hf, hd, hs, hT'⟩ := fragTy_tuple (he.fragTy hS)
  refine ⟨hv, fun M hwf hcl hV => ?_⟩
  have hlen : vs.length = Ts.length := hvs.length_eq
  simp only [tr, tyE_eq he, hT', __smtx_model_eval, hM M hwf hcl hV, __smtx_model_eval_dt_sel,
    trV_tuple hS.data hf hvs, head_applyVs, __smtx_apply_head_value, native_veq, native_ite,
    decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, (tupSorts_spec hs).2]
  simp only [Option.map_some, trTs_eq, List.length_map, Option.getD_some, ← hlen]
  generalize (i - 1).toNat = j at hvj ⊢
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl 0) (vs.map (trV D)) j
    (trV D v) (by simp [hvj])
  simpa using this

/-- The agreement for the test of a constructor. -/
private theorem ev_isCons (hS : SigOk D S) {a : Expr} {c : Id} {d : Data} {i : Nat}
    {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs))
    (ih : Ev G O P D S n Γ a (.ADTType d.name [])) :
    Ev G O P D S n Γ (.IsConstructor a c) .BooleanType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i w hw
  obtain ⟨hwT, hM⟩ := ih env _ hE hw
  obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hwT
  dsimp only at he
  cases he
  refine ⟨by simp [HasV], fun M hwf hcl hV => ?_⟩
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
  subst hdd
  simp only [tr, hc, __smtx_model_eval, hM M hwf hcl hV, __smtx_model_eval_dt_tester, trV, hc',
    trVs_eq, head_applyVs, __smtx_apply_head_value, native_veq]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h
    injection h with _ _ hii
    subst hii
    rw [hi] at hi'
    cases hi'; rfl
  · rintro rfl
    rw [hc] at hc'
    cases hc'; rfl

/-- The agreement for the selection of a field of a constructor. -/
private theorem ev_sel [G.Reads] (hS : SigOk D S) (hPD : ProgData D P) {a : Expr} {x : Id} {d : Data}
    {i j : Nat} {T : Ty} (hx : findSel D x = some (d, i, j, T))
    (ih : Ev G O P D S n Γ a (.ADTType d.name [])) : Ev G O P D S n Γ (.ADTSelector a x) T := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i w hw
  obtain ⟨hwT, hM⟩ := ih env _ hE hw
  obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hwT
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
  have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
  subst hdd
  have hsel : select_field (fs'.map fun f => Param.Param f.1 f.2) vs x = .Ok v := by
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 c' d' i' fs' hc'
    simp only [hlc, Graph.Reads.sel] at he
    rw [← select_field_params hps]
    exact he
  obtain ⟨j', T', hj', hvj⟩ := select_field_spec fs' vs hsel
  have hfs := findSel_of hS.data hd' hi' hj'
  rw [hx] at hfs
  cases hfs
  have hv : HasV D v T := forall₂_getElem? hvs hvj (by simp [hj'])
  refine ⟨hv, fun M hwf hcl hV => ?_⟩
  have hlen : vs.length = fs'.length := by simpa using hvs.length_eq
  simp only [tr, hx, __smtx_model_eval, hM M hwf hcl hV, __smtx_model_eval_dt_sel, trV, hc',
    trVs_eq, head_applyVs, __smtx_apply_head_value, native_veq, native_ite, decide_true,
    ↓reduceIte]
  rw [dt_num_sels d'.decl, ctorFields_data hS.data hd', hi']
  simp only [Option.map_some, List.length_map, Option.getD_some, ← hlen]
  have := arg_nth_applyVs (.DtCons (nm d'.name) d'.decl i) (vs.map (trV D)) j (trV D v)
    (by simp [hvj])
  simpa using this

/-- The agreement for a set of one element. -/
private theorem ev_setOne (hO : O.Sound) (hS : SigOk D S) {a : Expr} {A : Ty} (hEA : SetEl D A)
    (ih : Ev G O P D S n Γ a A) : Ev G O P D S n Γ (.FiniteSet [a] A) (.SetType A) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i vs hvs
  ok_split he
  rename_i zs hzs
  cases he
  obtain ⟨hvT, hvM⟩ := ev_list hE [a] [A] vs rfl (fun p hp => by
    simp at hp
    subst hp
    exact ih) hvs
  obtain ⟨x, rfl, hxT⟩ : ∃ x, vs = [x] ∧ HasV D x A := by
    cases hvT with
    | cons h hs => cases hs; exact ⟨_, rfl, h⟩
  have hA := hasV_fragTy hxT
  have hx1 : ∀ y ∈ [x], HasV D y A := fun y hy => by
    rw [List.mem_singleton.mp hy]; exact hxT
  rw [set_insert_all_one hO P x] at hzs
  cases hzs
  rw [resolve_frag hO _ A hA]
  refine ⟨hasV_set_of hA hEA hx1, fun M hw hc hV => ?_⟩
  have haM := hvM M hw hc hV
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at haM
  simp only [tr, trs, __smtx_model_eval, haM]
  rw [trV_singleton hS.data hxT]

/-- The agreement for the addition of an element to a set. -/
private theorem ev_setAdd (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {s a : Expr} {A : Ty} (hCA : EqTy D A ∨ FunEq S A)
    (ihs : Ev G O P D S n Γ s (.SetType A)) (iha : Ev G O P D S n Γ a A) :
    Ev G O P D S n Γ (.SetAdd s a) (.SetType A) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i x hx
  ok_split he
  rename_i zs hzs
  cases he
  obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
  obtain ⟨hxT, hxM⟩ := iha env _ hE hx
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  have hEA : SetEl D A := (hasV_fragTy hsT).2
  simp only [set_elems] at hzs
  obtain ⟨hzT, hzm⟩ := set_insert_hasV hO P (cmpV_of hO hS hPD hct hCA) hxs hxT hzs
  have hx1 : ∀ y ∈ [x], HasV D y A := fun y hy => by
    rw [List.mem_singleton.mp hy]; exact hxT
  refine ⟨hasV_set_of' hB hA hEA hzT, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hsM M hw hc hV, hxM M hw hc hV, set_with]
  rw [trV_singleton hS.data hxT, trV_retag xs hB hA, trV_retag zs hB hA]
  exact trV_union hS.data hA hx1 hxs hzT fun w => by rw [hzm]; simp

/-- The agreement for the membership of an element in a set. -/
private theorem ev_elementOf (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {a s : Expr} {A : Ty} (hCA : EqTy D A ∨ FunEq S A)
    (iha : Ev G O P D S n Γ a A) (ihs : Ev G O P D S n Γ s (.SetType A)) :
    Ev G O P D S n Γ (.ElementOfSet a s) .BooleanType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i x hx
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i b hb
  cases he
  obtain ⟨hxT, hxM⟩ := iha env _ hE hx
  obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  simp only [set_elems] at hb
  have hb' := set_contains_cmp hO P (cmpV_of hO hS hPD hct hCA) hxs hxT hb
  subst hb'
  refine ⟨trivial, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hsM M hw hc hV, hxM M hw hc hV]
  rw [trV_retag xs hB hA, trV_member hS.data hA x hxs]
  simp only [trV]

/-- The agreement for the inclusion of sets. -/
private theorem ev_subsetOf (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {s u : Expr} {A : Ty} (hCA : EqTy D A ∨ FunEq S A)
    (ihs : Ev G O P D S n Γ s (.SetType A)) (ihu : Ev G O P D S n Γ u (.SetType A)) :
    Ev G O P D S n Γ (.SubsetOf s u) .BooleanType := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  ok_split he
  rename_i b hb
  cases he
  obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
  obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  obtain ⟨B', ys, rfl, hB', _, hys⟩ := hasV_set huT
  simp only [set_elems] at hb
  have hb' := subset_cmp hO P (cmpV_of hO hS hPD hct hCA) hxs hys hb
  subst hb'
  refine ⟨trivial, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV]
  rw [trV_retag xs hB hA, trV_retag ys hB' hA, trV_subset hS.data hA hxs hys]
  simp only [trV]

/-- The agreement for the union of sets. -/
private theorem ev_setUnion (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {s u : Expr} {A : Ty} (hCA : EqTy D A ∨ FunEq S A)
    (ihs : Ev G O P D S n Γ s (.SetType A)) (ihu : Ev G O P D S n Γ u (.SetType A)) :
    Ev G O P D S n Γ (.SetUnion s u) (.SetType A) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  ok_split he
  rename_i zs hzs
  cases he
  obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
  obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  have hEA : SetEl D A := (hasV_fragTy hsT).2
  obtain ⟨B', ys, rfl, hB', _, hys⟩ := hasV_set huT
  simp only [set_elems] at hzs
  obtain ⟨hzT, hzm⟩ := set_insert_all_hasV hO P (cmpV_of hO hS hPD hct hCA) ys xs zs hxs hys hzs
  refine ⟨hasV_set_of' hB hA hEA hzT, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV, set_with]
  rw [trV_retag xs hB hA, trV_retag ys hB' hA, trV_retag zs hB hA]
  exact trV_union hS.data hA hxs hys hzT hzm

/-- The agreement for the intersection of sets. -/
private theorem ev_setInter (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {s u : Expr} {A : Ty} (hCA : EqTy D A ∨ FunEq S A)
    (ihs : Ev G O P D S n Γ s (.SetType A)) (ihu : Ev G O P D S n Γ u (.SetType A)) :
    Ev G O P D S n Γ (.SetIntersection s u) (.SetType A) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  ok_split he
  rename_i zs hzs
  cases he
  obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
  obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  have hEA : SetEl D A := (hasV_fragTy hsT).2
  obtain ⟨B', ys, rfl, hB', _, hys⟩ := hasV_set huT
  simp only [set_elems] at hzs
  have hz := set_filter_hasV hO P (cmpV_of hO hS hPD hct hCA) ys true hys xs zs hxs hzs
  subst hz
  refine ⟨hasV_set_of' hB hA hEA fun z hz => hxs z (List.mem_filter.mp hz).1, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV, set_with]
  rw [trV_retag xs hB hA, trV_retag ys hB' hA, trV_retag _ hB hA]
  exact trV_inter hS.data hA hxs hys

/-- The agreement for the difference of sets. -/
private theorem ev_setDiff (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {s u : Expr} {A : Ty} (hCA : EqTy D A ∨ FunEq S A)
    (ihs : Ev G O P D S n Γ s (.SetType A)) (ihu : Ev G O P D S n Γ u (.SetType A)) :
    Ev G O P D S n Γ (.SetDifference s u) (.SetType A) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i sv hs'
  ok_split he
  rename_i uv hu'
  ok_split he
  rename_i zs hzs
  cases he
  obtain ⟨hsT, hsM⟩ := ihs env _ hE (eval_set_ok hs')
  obtain ⟨huT, huM⟩ := ihu env _ hE (eval_set_ok hu')
  obtain ⟨B, xs, rfl, hB, hA, hxs⟩ := hasV_set hsT
  have hEA : SetEl D A := (hasV_fragTy hsT).2
  obtain ⟨B', ys, rfl, hB', _, hys⟩ := hasV_set huT
  simp only [set_elems] at hzs
  have hz := set_filter_hasV hO P (cmpV_of hO hS hPD hct hCA) ys false hys xs zs hxs hzs
  subst hz
  refine ⟨hasV_set_of' hB hA hEA fun z hz => hxs z (List.mem_filter.mp hz).1, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hsM M hw hc hV, huM M hw hc hV, set_with]
  rw [trV_retag xs hB hA, trV_retag ys hB' hA, trV_retag _ hB hA]
  exact trV_minus hS.data hA hxs hys

/-- The agreement for the application of a map. -/
private theorem ev_mapApply (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {m k : Expr}
    {A B : Ty} (ihm : Ev G O P D S n Γ m (.MapType A B)) (ihk : Ev G O P D S n Γ k A) :
    Ev G O P D S n Γ (.MapApply m k) B := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  obtain ⟨hmT, hmM⟩ := ihm env _ hE hm
  obtain ⟨hxT, hxM⟩ := ihk env _ hE hx
  obtain ⟨A', B', xs, d, rfl, hA', -, hA, _, hkA, hd, hxs⟩ := hasV_map hmT
  have hEM := (hasV_fragTy hmT).2.2.2
  dsimp only at he
  obtain ⟨hget, hvT⟩ := map_get_hasV hS.data hO P hPD hEM.1 hxs hd hxT
  rw [hget] at he
  cases he
  refine ⟨hvT, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hmM M hw hc hV, hxM M hw hc hV]
  rw [trV_map_retag (B := B) xs d hA' hA]
  exact trV_select_ok hS.data hA hkA hd hxs hxT

/-- The agreement for the update of a map. -/
private theorem ev_mapUpdated (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {m k w : Expr}
    {A B : Ty} (ihm : Ev G O P D S n Γ m (.MapType A B)) (ihk : Ev G O P D S n Γ k A)
    (ihw : Ev G O P D S n Γ w B) : Ev G O P D S n Γ (.MapUpdated m k w) (.MapType A B) := by
  intro env v hE he
  rw [fevalA] at he
  ok_split he
  rename_i mv hm
  ok_split he
  rename_i x hx
  ok_split he
  rename_i y hy
  obtain ⟨hmT, hmM⟩ := ihm env _ hE hm
  obtain ⟨hxT, hxM⟩ := ihk env _ hE hx
  obtain ⟨hyT, hyM⟩ := ihw env _ hE hy
  obtain ⟨A', B', xs, d, rfl, hA', hB', hA, hB, hkA, hd, hxs⟩ := hasV_map hmT
  have hEM := (hasV_fragTy hmT).2.2.2
  dsimp only at he
  ok_split he
  rename_i ys hys
  cases he
  obtain ⟨hysT, hl⟩ := map_put_hasV hS.data hO P hPD hEM.1 hxs hxT hyT hys
  refine ⟨hasV_map_of' hA' hB' hA hB hkA hEM.1 hEM.2.1 hEM.2.2 hd hysT, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hmM M hw hc hV, hxM M hw hc hV, hyM M hw hc hV]
  rw [trV_map_retag (B := B) xs d hA' hA, trV_map_retag (B := B) ys d hA' hA]
  exact trV_store_ok hS.data hA hkA hd hxs hysT hxT hyT hl

end EvCases

/-- What binding `x` in `env` gives to the variables. -/
theorem lookup_env_bind (env : Env) (x : Id) (w : Value) (y : Id) :
    lookup_var (env_vars (env_bind env x w)) y =
      if y = x then .Ok w else lookup_var (env_vars env) y := by
  cases env; simp only [env_bind, env_vars, lookup_var]
  by_cases h : y = x <;> simp [h]

/-- The check `p` holds where `p` is one: true as a proposition, or as a Boolean. -/
def CheckHolds (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) (p : Expr) : Prop :=
  if Inox.FMono.propForm p then ∃ m, ftruth G O P m env p = .Ok true
  else feval_bool G O P n env p = .Ok true

/-- Where the check of `p` of a variable has a value, it is that of the variable, and the check
holds. -/
theorem feval_refCheck {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {n : Int} {env : Env}
    {p : Expr} {y : Id} {v : Value} (h : feval G O P n env (refCheck p (.Variable y)) = .Ok v) :
    feval G O P n env (.Variable y) = .Ok v ∧ CheckHolds G O P n env p := by
  unfold refCheck at h
  unfold CheckHolds
  split at h
  · next hp =>
    rw [ite_eq_left hp]
    obtain ⟨hc, h⟩ := Inox.FMono.feval_propAssume_inv hO h
    exact ⟨h, hc⟩
  · next hp =>
    rw [ite_eq_right hp]
    rw [fevalA] at h
    split at h
    · next c hc =>
      cases c with
      | true => simp only [dite_true] at h; exact ⟨h, hc⟩
      | false => simp at h
    · cases h
    · cases h

/-- Where the body with the checks of its result has a value, so has the body, the same one. -/
theorem feval_wrapRefs_ok {G : Graph} {O : Oracle} {P : Program} {n : Int} :
    ∀ (ws : List (Id × Expr)) {b : Expr} {env : Env} {v : Value},
      feval G O P n env (wrapRefs ws b) = .Ok v → feval G O P n env b = .Ok v
  | [], _, _, _, h => h
  | (y, p) :: ws, b, env, v, h => by
    have h1 := feval_wrapRefs_ok ws h
    rw [fevalA] at h1
    split at h1
    · next u hu =>
      have h2 : feval G O P n (env_bind env y u) (.Variable y) = .Ok v := by
        unfold refCheck at h1
        split at h1
        · exact Inox.FMono.feval_propAssume_body h1
        · rw [fevalA] at h1
          split at h1
          · next c _ =>
            cases c with
            | true => simpa only [dite_true] using h1
            | false => simp at h1
          · cases h1
          · cases h1
      rw [fevalA, lookup_env_bind, ite_eq_left rfl] at h2
      cases h2
      exact hu
    · cases h1
    · cases h1

/-- Binding a variable to a value of its type keeps the variables of their types. -/
theorem envTy_bind {Γ : List (Id × Ty)} {env : Env} {x : Id} {T : Ty} {w : Value}
    (hE : EnvTy D Γ env) (hwT : HasV D w T) : EnvTy D ((x, T) :: Γ) (env_bind env x w) := by
  intro y Y hy u hu
  rw [lookup_env_bind] at hu
  by_cases h : y = x
  · subst h; simp at hy hu; subst hy; subst hu; exact hwT
  · simp [List.lookup, beq_false_of_ne h, h] at hy hu; exact hE y Y hy u hu

/-- The term of a `let` is that of its body in the model that interprets the constant of its
variable as the value of the term of its value. -/
theorem eval_tr_let {Γ : List (Id × Ty)} {x : Id} {a b : Expr} {T U : Ty} (hu : Unreserved (nm x))
    (ha : HasTy D S Γ a T) (hb : HasTy D S ((x, T) :: Γ) b U) (M : SmtModel) :
    __smtx_model_eval M (tr D S Γ (.Let x a b)) =
      __smtx_model_eval (setConsts M (bindingValues M [(nm x, trT D T, tr D S Γ a)]))
        (tr D S ((x, T) :: Γ) b) := by
  simp only [tr, tyE_eq ha]
  exact eval_subst (fun e he => by
    simp only [List.mem_singleton] at he; subst he; exact ⟨hu, plainHead_tr ha⟩) M _ (noBinder_tr hb)

/-- The model of the body of a `let`: interpreting the constant of its variable as the value of
its value keeps the model well-formed, the calls agreeing with it, and makes the variables of the
body agree with it. -/
theorem letIn_model (hS : SigOk D S) {Γ : List (Id × Ty)} {x : Id} {a : Expr} {T : Ty}
    {env : Env} {w : Value} {n : Int} {M : SmtModel} (hx : ∀ s ∈ S, x ≠ s.name)
    (hwT : HasV D w T) (hwf : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
    (hwM : __smtx_model_eval M (tr D S Γ a) = trV D w) :
    model_wf (setConsts M (bindingValues M [(nm x, trT D T, tr D S Γ a)])) ∧
      CallsOk G O P D S n (setConsts M (bindingValues M [(nm x, trT D T, tr D S Γ a)])) ∧
      VarsOk D ((x, T) :: Γ) (env_bind env x w)
        (setConsts M (bindingValues M [(nm x, trT D T, tr D S Γ a)])) := by
  have hbind : ∀ s Y, bindingOf (bindingValues M [(nm x, trT D T, tr D S Γ a)]) s Y =
      if nm x = s ∧ trT D T = Y then some (nm x, trT D T, trV D w) else none := by
    intro s Y
    rw [bindingOf_bindingValues]
    simp only [bindingOf, List.find?_cons, List.find?_nil]
    by_cases h1 : nm x = s
    · subst h1
      by_cases h2 : trT D T = Y
      · subst h2; simp [hwM]
      · simp [beq_false_of_ne h2, h2]
    · simp [beq_false_of_ne h1, h1]
  refine ⟨?_, ?_, ?_⟩
  · refine wf_setConsts hwf (fun e he => ?_)
    simp only [bindingValues, List.map_cons, List.map_nil, List.mem_singleton] at he
    subst he
    rw [hwM]
    exact typed_trV hS.data M (nm x) hwT
  · refine CallsOk.of_same (fun s hs ws => ?_) hc
    rw [applyAll_setConsts]
    have hne : ¬ (nm x = nm s.name ∧ trT D T = (s.toDef D).ty) :=
      fun h => hx s hs (nm_inj h.1)
    simp only [__smtx_model_eval, lookup_setConsts, hbind, hne, ↓reduceIte]
  · intro y Y hy u hu
    rw [lookup_env_bind] at hu
    by_cases h : y = x
    · subst h
      simp at hy hu
      subst hy; subst hu
      simp [__smtx_model_eval, lookup_setConsts, hbind]
    · simp [List.lookup, beq_false_of_ne h, h] at hy hu
      have hne : ¬ (nm x = nm y ∧ trT D T = trT D Y) := fun h' => h (nm_inj h'.1).symm
      have h0 := hV y Y hy u hu
      simp only [__smtx_model_eval] at h0 ⊢
      rw [lookup_setConsts, hbind]
      simp only [hne, ↓reduceIte]
      exact h0

/-- The agreement: on the fragment, a value of an expression is of its type, and is the value of
its term in every well-formed model where the calls and the variables agree. -/
theorem ev [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
    (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) : Ev G O P D S n Γ e T := by
  induction h with
  | var hx hT =>
    intro env v hE he
    rw [fevalA] at he
    exact ⟨hE _ _ hx v he, fun M _ _ hV => by simp only [tr, hx]; exact hV _ _ hx v he⟩
  | int i => intro env v hE he; rw [fevalA] at he; cases he; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | bool b => intro env v hE he; rw [fevalA] at he; cases he; exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | ite _ _ _ ihc iha ihb =>
    exact ev_ite ihc iha ihb
  | @and Γ es hes ih =>
    intro env v hE he
    rw [fevalA] at he
    obtain ⟨hv, hM⟩ := ev_and hty hE es v hes ih hS he
    exact ⟨hv, fun M hw hc hV => by simp only [tr, trs_eq]; exact hM M hw hc hV⟩
  | @or Γ es hes ih =>
    intro env v hE he
    rw [fevalA] at he
    obtain ⟨hv, hM⟩ := ev_or hty hE es v hes ih hS he
    exact ⟨hv, fun M hw hc hV => by simp only [tr, trs_eq]; exact hM M hw hc hV⟩
  | not _ ih =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    cases he
    obtain ⟨_, hM⟩ := ih env _ hE (eval_bool_ok hb)
    exact ⟨trivial, fun M hw hc hV => by
      simp only [tr, __smtx_model_eval, hM M hw hc hV, trV]; rfl⟩
  | @implies Γ a b _ htb iha ihb =>
    exact ev_implies hty hS htb iha ihb
  | @equals Γ a b T _ _ hEq iha ihb =>
    exact ev_equals hO hS hPD hct hEq iha ihb
  | plus ha _ iha ihb =>
    exact ev_arith ha iha ihb (Or.inl rfl)
  | minus ha _ iha ihb =>
    exact ev_arith ha iha ihb (Or.inr (Or.inl rfl))
  | times ha _ iha ihb =>
    exact ev_arith ha iha ihb (Or.inr (Or.inr (rfl)))
  | div ha _ iha ihb =>
    exact ev_divrem ha iha ihb (Or.inl rfl)
  | rem ha _ iha ihb =>
    exact ev_divrem ha iha ihb (Or.inr (Or.inl rfl))
  | mod ha _ iha ihb =>
    exact ev_divrem ha iha ihb (Or.inr (Or.inr (rfl)))
  | uminus ha ih =>
    exact ev_uminus ha ih
  | lt ha _ iha ihb =>
    exact ev_cmp ha iha ihb (Or.inl rfl)
  | gt ha _ iha ihb =>
    exact ev_cmp ha iha ihb (Or.inr (Or.inl rfl))
  | le ha _ iha ihb =>
    exact ev_cmp ha iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | ge ha _ iha ihb =>
    exact ev_cmp ha iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | bvLit hw h0 hx =>
    intro env v hE he; rw [fevalA] at he; cases he
    exact ⟨hasV_bv_of hw h0 hx, fun _ _ _ _ => rfl⟩
  | bvPlus ha _ iha ihb =>
    exact ev_bvarith ha iha ihb (Or.inl rfl)
  | bvMinus ha _ iha ihb =>
    exact ev_bvarith ha iha ihb (Or.inr (Or.inl rfl))
  | bvTimes ha _ iha ihb =>
    exact ev_bvarith ha iha ihb (Or.inr (Or.inr (rfl)))
  | bvDiv ha _ iha ihb =>
    exact ev_bvDiv ha iha ihb
  | bvRem ha _ iha ihb =>
    exact ev_bvRem ha iha ihb
  | bvNeg ha ih =>
    exact ev_bvNeg ha ih
  | bvNot ha ih =>
    exact ev_bvNot ih
  | bvLt ha _ iha ihb =>
    exact ev_bvcmp ha iha ihb (Or.inl rfl)
  | bvGt ha _ iha ihb =>
    exact ev_bvcmp ha iha ihb (Or.inr (Or.inl rfl))
  | bvLe ha _ iha ihb =>
    exact ev_bvcmp ha iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | bvGe ha _ iha ihb =>
    exact ev_bvcmp ha iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | bvMod ha _ iha ihb =>
    exact ev_bvMod ha iha ihb
  | sDiv ha _ iha ihb =>
    exact ev_sdiv ha iha ihb (Or.inl rfl)
  | sRem ha _ iha ihb =>
    exact ev_sdiv ha iha ihb (Or.inr (Or.inl rfl))
  | sMod ha _ iha ihb =>
    exact ev_sdiv ha iha ihb (Or.inr (Or.inr (rfl)))
  | sLt ha _ iha ihb =>
    exact ev_scmp ha iha ihb (Or.inl rfl)
  | sGt ha _ iha ihb =>
    exact ev_scmp ha iha ihb (Or.inr (Or.inl rfl))
  | sLe ha _ iha ihb =>
    exact ev_scmp ha iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | sGe ha _ iha ihb =>
    exact ev_scmp ha iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | @bv2int Γ _ s _ ha ih =>
    exact ev_bv2int ha ih
  | @int2bv Γ _ s w _ hw ih =>
    exact ev_int2bv hw ih
  | @strLit Γ cs h =>
    intro env v hE he
    rw [fevalA] at he
    cases he
    exact ⟨by simpa only [HasV] using h, fun _ _ _ _ => by
      simp only [tr, __smtx_model_eval, trV]⟩
  | @strConcat Γ _ _ _ _ iha ihb =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i y hy
    obtain ⟨hxT, haM⟩ := iha env _ hE (eval_string_ok hx)
    obtain ⟨hyT, hbM⟩ := ihb env _ hE (eval_string_ok hy)
    simp only [HasV] at hxT hyT
    cases he
    refine ⟨?_, fun M hw hc hV => ?_⟩
    · simp only [HasV, append_chars_eq]
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hxT c hc
      · exact hyT c hc
    · simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV, trV,
        __smtx_model_eval_str_concat, native_pack_string, unpack_pack, elem_pack,
        native_seq_concat, append_chars_eq, List.map_append]
  | @strLen Γ _ _ ih =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    obtain ⟨-, haM⟩ := ih env _ hE (eval_string_ok hx)
    cases he
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    simp only [tr, __smtx_model_eval, haM M hw hc hV, trV, __smtx_model_eval_str_len,
      native_pack_string, unpack_pack, native_seq_len, length_eq, List.length_map,
      Int.ofNat_eq_natCast]
  | @substr Γ a b c _ _ _ iha ihb ihc =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    ok_split he
    rename_i i hi
    ok_split he
    rename_i j hj
    obtain ⟨hxT, haM⟩ := iha env _ hE (eval_string_ok hx)
    obtain ⟨-, hbM⟩ := ihb env _ hE (eval_int_ok hi)
    obtain ⟨-, hcM⟩ := ihc env _ hE (eval_int_ok hj)
    simp only [HasV] at hxT
    have hM : ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M →
        __smtx_model_eval M (tr D S Γ (.SubString a b c)) =
          .Seq (native_pack_seq .Char (if i < 0 ∨ j - i ≤ 0 then [] else
            strL ((x.drop i.toNat).take (j - i).toNat))) := fun M hw hc hV => by
      simp only [tr, __smtx_model_eval, haM M hw hc hV, hbM M hw hc hV, hcM M hw hc hV, trV,
        __smtx_model_eval_str_substr, native_pack_string, unpack_pack, elem_pack,
        __smtx_model_eval__, native_zplus, native_zneg, ← Int.sub_eq_add_neg]
      rw [← str_extract_eq]
      rfl
    split at he
    · cases he
      refine ⟨by simp [HasV], fun M hw hc hV => ?_⟩
      rw [hM M hw hc hV, ite_eq_left (by omega)]
      rfl
    · cases he
      refine ⟨?_, fun M hw hc hV => ?_⟩
      · simp only [HasV, take_eq, drop_eq]
        intro c hc
        exact hxT c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
      · rw [hM M hw hc hV, ite_eq_right (by omega)]
        simp only [trV, take_eq, drop_eq, native_pack_string, strL]
  | u2s _ ih | s2u _ ih =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    obtain ⟨hxT, haM⟩ := ih env _ hE hx
    obtain ⟨i, rfl, hw, hi0, hi⟩ := hasV_bv hxT
    simp only [Result.Ok.injEq] at he
    subst he
    exact ⟨hasV_bv_of hw hi0 hi, fun M hwf hc hV => by simpa only [tr, trV] using haM M hwf hc hV⟩
  | bvAnd _ _ iha ihb =>
    exact ev_bvbit iha ihb (Or.inl rfl)
  | bvOr _ _ iha ihb =>
    exact ev_bvbit iha ihb (Or.inr (Or.inl rfl))
  | bvXor _ _ iha ihb =>
    exact ev_bvbit iha ihb (Or.inr (Or.inr (rfl)))
  | @bvShl Γ _ _ _ w _ _ iha ihb =>
    exact ev_bvshift iha ihb (Or.inl rfl)
  | @bvAShr Γ _ _ _ w _ _ iha ihb =>
    exact ev_bvshift iha ihb (Or.inr (Or.inl rfl))
  | @bvLShr Γ _ _ _ w _ _ iha ihb =>
    exact ev_bvshift iha ihb (Or.inr (Or.inr (rfl)))
  | @narrow Γ _ s w v _ hv hvw ih =>
    exact ev_narrow hv hvw ih
  | @widen Γ _ s _ _ ha hwv ih =>
    exact ev_widen ha hwv ih
  | @frac Γ k d hd =>
    exact ev_frac hd
  | rPlus ha _ iha ihb =>
    exact ev_rarith ha iha ihb (Or.inl rfl)
  | rMinus ha _ iha ihb =>
    exact ev_rarith ha iha ihb (Or.inr (Or.inl rfl))
  | rTimes ha _ iha ihb =>
    exact ev_rarith ha iha ihb (Or.inr (Or.inr (rfl)))
  | rDiv ha _ iha ihb =>
    exact ev_rDiv ha iha ihb
  | rNeg ha ih =>
    exact ev_rNeg ha ih
  | rLt ha _ iha ihb =>
    exact ev_rcmp ha iha ihb (Or.inl rfl)
  | rGt ha _ iha ihb =>
    exact ev_rcmp ha iha ihb (Or.inr (Or.inl rfl))
  | rLe ha _ iha ihb =>
    exact ev_rcmp ha iha ihb (Or.inr (Or.inr (Or.inl rfl)))
  | rGe ha _ iha ihb =>
    exact ev_rcmp ha iha ihb (Or.inr (Or.inr (Or.inr (rfl))))
  | @invoke Γ s args hs hl _ hp ih =>
    exact ev_invoke hct hs hl hp ih
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    exact ev_app hct hs hf hl ihf ih
  | assume _ _ ihp ihb =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      obtain ⟨hv, hM⟩ := ihb env v hE he
      exact ⟨hv, fun M hw hc hV => by simp only [tr]; exact hM M hw hc hV⟩
  | @letIn Γ x a b T U hx hu ha hb iha ihb =>
    intro env v hE he
    rw [fevalA] at he
    ok_split he
    rename_i w hw
    obtain ⟨hwT, hwM⟩ := iha env w hE hw
    obtain ⟨hv, hM⟩ := ihb (env_bind env x w) v (envTy_bind hE hwT) he
    refine ⟨hv, fun M hwf hc hV => ?_⟩
    obtain ⟨hwf', hc', hV'⟩ := letIn_model hS hx hwT hwf hc hV (hwM M hwf hc hV)
    rw [eval_tr_let hu ha hb]
    exact hM _ hwf' hc' hV'
  | assumeAll _ _ _ _ _ ihb =>
    intro env v hE he
    obtain ⟨hv, hM⟩ := ihb env v hE (Inox.FMono.feval_propAssume_body he)
    exact ⟨hv, fun M hw hc hV => by simp only [tr]; exact hM M hw hc hV⟩
  | assumeAlls _ _ _ _ _ _ _ ihb | assumeP _ _ ihb =>
    intro env v hE he
    obtain ⟨hv, hM⟩ := ihb env v hE (Inox.FMono.feval_propAssume_body he)
    exact ⟨hv, fun M hw hc hV => by simp only [tr]; exact hM M hw hc hV⟩
  | @adt Γ c d i fs args hc hl _ ih =>
    exact ev_adt hO hS hPD hc hl ih
  | @tuple Γ es Ts hT hl hes ih =>
    exact ev_tuple hS hT hl hes ih
  | @tupSel Γ e Ts i T he hi hT ih =>
    exact ev_tupSel hS he hT ih
  | @isCons Γ a c d i fs hc _ ih =>
    exact ev_isCons hS hc ih
  | @sel Γ a x d i j T hx _ ih =>
    exact ev_sel hS hPD hx ih
  | @setEmpty Γ A hA =>
    intro env v hE he
    rw [fevalA, feval_listA] at he
    dsimp only [set_insert_all] at he
    cases he
    rw [resolve_frag hO _ A hA.1]
    exact ⟨hasV_set_of hA.1 hA.2 (fun _ h => nomatch h), fun M _ _ _ => by
      simp only [tr, trs, __smtx_model_eval, trV, trVl, setOf, erase_frag hA.1]⟩
  | @setOne Γ a A _ hEA ih =>
    exact ev_setOne hO hS hEA ih
  | @setAdd Γ s a A _ _ hCA ihs iha =>
    exact ev_setAdd hO hS hPD hct hCA ihs iha
  | @elementOf Γ a s A _ _ hCA iha ihs =>
    exact ev_elementOf hO hS hPD hct hCA iha ihs
  | @subsetOf Γ s u A _ _ hCA ihs ihu =>
    exact ev_subsetOf hO hS hPD hct hCA ihs ihu
  | @setUnion Γ s u A _ _ hCA ihs ihu =>
    exact ev_setUnion hO hS hPD hct hCA ihs ihu
  | @setInter Γ s u A _ _ hCA ihs ihu =>
    exact ev_setInter hO hS hPD hct hCA ihs ihu
  | @setDiff Γ s u A _ _ hCA ihs ihu =>
    exact ev_setDiff hO hS hPD hct hCA ihs ihu
  | @mapApply Γ m k A B _ _ ihm ihk =>
    exact ev_mapApply hO hS hPD ihm ihk
  | @mapUpdated Γ m k w A B _ _ _ ihm ihk ihw =>
    exact ev_mapUpdated hO hS hPD ihm ihk ihw

end Agree

end Inox.Bridge
