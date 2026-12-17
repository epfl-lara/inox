/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Binders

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
      exact hct.2.2 s hsS happ _ _ x y same (by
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
  · rw [Rat.cast_sub, sub_eq_add_neg]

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
private theorem ev_sel (hS : SigOk D S) (hPD : ProgData D P) {a : Expr} {x : Id} {d : Data}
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
    simp only [hlc] at he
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
  exact trV_select hS.data hA hkA hd hxs x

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
  refine ⟨hasV_map_of' hA' hB' hA hB hkA hEM.1 hEM.2 hd hysT, fun M hw hc hV => ?_⟩
  simp only [tr, __smtx_model_eval, hmM M hw hc hV, hxM M hw hc hV, hyM M hw hc hV]
  rw [trV_map_retag (B := B) xs d hA' hA, trV_map_retag (B := B) ys d hA' hA]
  exact trV_store hS.data hA hkA hd hxs hysT hxT hyT hl

end EvCases

/-- What binding `x` in `env` gives to the variables. -/
theorem lookup_env_bind (env : Env) (x : Id) (w : Value) (y : Id) :
    lookup_var (env_vars (env_bind env x w)) y =
      if y = x then .Ok w else lookup_var (env_vars env) y := by
  cases env; simp only [env_bind, env_vars, lookup_var]
  by_cases h : y = x <;> simp [h]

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
theorem ev (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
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
  | assumeAll _ _ _ _ ihb =>
    intro env v hE he
    obtain ⟨hv, hM⟩ := ihb env v hE (Inox.FMono.feval_propAssume_body he)
    exact ⟨hv, fun M hw hc hV => by simp only [tr]; exact hM M hw hc hV⟩
  | assumeAlls _ _ _ _ _ _ ihb =>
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

/-- The bodies of the functions of `S` are typed, so their calls give values of their types, with
any fuel. -/
theorem call_ty (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) :
    ∀ (k : Nat) (n : Int), n.toNat = k → CallTy G O P D S n
  | 0, n, hn => by
    refine ⟨?_, fun s hs happ f vs v hvs hc => ?_, fun s hs happ T f g c hT hf hg he =>
      (hP.app hs happ).2.2.2.2.2 T f g c hT hf hg he⟩
    · intro s _ _ tenv vs v _ hc
      rw [fcall_zero (by omega)] at hc
      cases hc
    · exact (hP.app hs happ).2.2.2.1 n f vs v hvs hc
  | k + 1, n, hn => by
    have ih := call_ty hO hty hS hP k (n - 1) (by omega)
    refine ⟨?_, fun s hs happ f vs v hvs hc => ?_, fun s hs happ T f g c hT hf hg he =>
      (hP.app hs happ).2.2.2.2.2 T f g c hT hf hg he⟩
    rotate_left
    · exact (hP.app hs happ).2.2.2.1 n f vs v hvs hc
    intro s hs hp tenv vs v hvs hc
    have hn : ¬n ≤ 0 := by omega
    rcases hP.np hs hp with ⟨-, ⟨body, hbody, hbty⟩ | ⟨g, hg, hgT⟩ | hfl⟩ | ha
    rotate_left 2
    · exact absurd hc (hfl.no_call _ _ _ _)
    · exact absurd hc (ha.no_call _ _ _ _)
    · rw [fcall_body hbody hn] at hc
      ok_split hc
      rename_i bs hbs
      have hE : EnvTy D s.params (Env.Env (bind_types [] [] tenv) bs) := by
        intro x T hx w hw
        obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
        rw [lookup_var_det hw hu]; exact huT
      exact (ev hO hty hS hP.data ih hbty _ _ hE hc).1
    · rw [fcall_graph hg hn] at hc
      exact (hgT vs v hvs hc).1

theorem call_ty' (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (n : Int) :
    CallTy G O P D S n :=
  call_ty hO hty hS hP _ n rfl

end Agree

/-! ## The intended model, with the calls as the functions

The model `star (defs D S) (interpOf G O P D S) M0 cd N` of `Inox/Model.lean`, where a function of
`S` applied to values is the value of its call, when a call with some fuel gives one. -/

section Star

theorem take_drop_cons {α : Type} : ∀ {l : List α} {k : Nat} {p : α} {rest : List α},
    l.drop k = p :: rest → l.take (k + 1) = l.take k ++ [p] ∧ l.drop (k + 1) = rest
  | [], k, _, _, h => by cases k <;> simp at h
  | a :: l, 0, _, _, h => by simp only [List.drop_zero, List.cons.injEq] at h; simp [h.1, h.2]
  | a :: l, k + 1, _, _, h => by
    simp only [List.drop_succ_cons] at h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.cons.injEq,
      true_and]
    exact take_drop_cons h

theorem drop_cons_of_lt {α : Type} {l : List α} {k : Nat} (h : k < l.length) :
    ∃ p rest, l.drop k = p :: rest := by
  cases hd : l.drop k with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons p rest => exact ⟨p, rest, rfl⟩

theorem funVal_eq (cd : Codes) {d : Def} {vs : List SmtValue} {p : native_String × SmtType}
    {rest : List (native_String × SmtType)} (h : d.params.drop vs.length = p :: rest) :
    funVal cd d vs = .Fun (cd.code d.name d.ty vs) p.2 (arrow rest d.ret) := by
  unfold funVal; rw [h]

theorem eval_apply_fun (M : SmtModel) {v : SmtValue} (hv : v ≠ .NotValue) (e : ModelId)
    (A B : SmtType) :
    __smtx_model_eval_apply M (.Fun e A B) v = native_eval_fun_apply M e A B v := by
  cases v <;> first | rfl | exact absurd rfl hv

theorem sig_eq_of_name :
    ∀ {S : List Sig}, (S.map Sig.name).Nodup → ∀ {s s' : Sig}, s ∈ S →
    s' ∈ S → s.name = s'.name → s = s'
  | [], _, _, _, h, _, _ => by simp at h
  | a :: S, hnd, s, s', h1, h2, hn => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨s', h2', hn.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨s, h1', hn⟩) hnd.1
    · exact sig_eq_of_name hnd.2 h1' h2' hn

/-- The functions of `S`, as functions of the model. -/
def defs (D : List Data) (S : List Sig) : List Def := S.map (Sig.toDef D)

theorem lookup_toDef : ∀ {S : List Sig}, (S.map Sig.name).Nodup → ∀ {s : Sig}, s ∈ S →
    lookup (defs D S) (s.toDef D).name (s.toDef D).ty = some (s.toDef D)
  | [], _, _, h => by simp at h
  | a :: S, hnd, s, hs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [lookup, defs]
    · have hne : (a.toDef D).name ≠ (s.toDef D).name := fun h =>
        hnd.1 (List.mem_map.mpr ⟨s, hs, (nm_inj h).symm⟩)
      have ih := lookup_toDef (D := D) hnd.2 hs
      simp only [lookup, defs] at ih
      simp [lookup, defs, hne, ih]

theorem toDef_params_ne {S : List Sig} (hS : SigOk D S) {s : Sig} (hs : s ∈ S) :
    ∀ q ∈ (s.toDef D).params, q.2 ≠ .None := by
  intro q hq
  simp only [Sig.toDef, ptys, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact trT_ne hS.data (hS.params s hs p hp)

/-- A result of the function `s` on the values `vs` with `n` fuel: that of its call, or that of
the application of the first value to the others, where the applications of function values call
`s`. -/
def SRes (G : Graph) (O : Oracle) (P : Program) (n : Int) (s : Sig) (vs : List Value)
    (v : Value) : Prop :=
  (s.prop = false ∧ fcall G O P n s.name [] [] vs = .Ok v) ∨
    (s.app = true ∧ ∃ f xs, vs = f :: xs ∧ fapply G O P n f xs = .Ok v)

theorem SRes.mono {G : Graph} {O : Oracle} {P : Program} {n m : Int} {s : Sig}
    {vs : List Value} {v : Value} (hO : O.Sound) (h : SRes G O P n s vs v) (hnm : n ≤ m) :
    SRes G O P m s vs v := by
  rcases h with ⟨hp, h⟩ | ⟨ha, f, xs, rfl, h⟩
  · exact .inl ⟨hp, (fcall_mono_all hO hnm _ _ _ _).ok h⟩
  · exact .inr ⟨ha, f, xs, rfl, (fapply_mono_all hO hnm _ _).ok h⟩

/-- A result of a function is that of its call, or that of an application where the
applications of function values call it. -/
theorem sres_cases {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value} {v : Value}
    (h : SRes G O P n s vs v) :
    (s.app = false ∧ s.prop = false ∧ fcall G O P n s.name [] [] vs = .Ok v) ∨
      (AppSig G O P D s ∧ ∃ f xs, vs = f :: xs ∧ fapply G O P n f xs = .Ok v) := by
  rcases h with ⟨hp, h⟩ | ⟨happ, h⟩
  · rcases hP.np hs hp with ⟨hf, -⟩ | ha
    · exact .inl ⟨hf, hp, h⟩
    · exact absurd h (ha.no_call _ _ _ _)
  · exact .inr ⟨hP.app hs happ, h⟩

/-- A result of a function that is no dispatcher is that of its call. -/
theorem SRes.call_of {G : Graph} {O : Oracle} {P : Program} {n : Int} {s : Sig}
    {vs : List Value} {v : Value} (h : SRes G O P n s vs v) (hf : s.app = false) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases h with ⟨-, h⟩ | ⟨happ, -⟩
  · exact h
  · rw [hf] at happ; cases happ

/-- A function that is no dispatcher and has a result is no predicate. -/
theorem SRes.prop_of {G : Graph} {O : Oracle} {P : Program} {n : Int} {s : Sig}
    {vs : List Value} {v : Value} (h : SRes G O P n s vs v) (hf : s.app = false) :
    s.prop = false := by
  rcases h with ⟨hp, -⟩ | ⟨happ, -⟩
  · exact hp
  · rw [hf] at happ; cases happ

/-- A result of a function on values whose first is no closure is that of its call. -/
theorem SRes.call_of_head {G : Graph} {O : Oracle} {P : Program} {n : Int} {s : Sig}
    {w : Value} {vs : List Value} {v : Value} (h : SRes G O P n s (w :: vs) v)
    (hw : ∀ ps b E, w ≠ .ClosureV ps b E) :
    fcall G O P n s.name [] [] (w :: vs) = .Ok v := by
  rcases h with ⟨-, h⟩ | ⟨-, f, xs, he, h⟩
  · exact h
  · simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases w with
    | ClosureV ps b E => exact absurd rfl (hw ps b E)
    | _ => simp [fapplyA] at h

/-- A result of a function that has a body is that of its call. -/
theorem SRes.call {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {n : Int} {s : Sig} {vs : List Value} {v : Value} (h : SRes G O P n s vs v)
    (hP : ProgTy G O D S P) (hs : s ∈ S) {body : Expr} (hb : HasBody G P s body) :
    fcall G O P n s.name [] [] vs = .Ok v := by
  rcases sres_cases hP hs h with ⟨-, -, h⟩ | ⟨ha, -⟩
  · exact h
  · obtain ⟨-, -, hp, -⟩ := ha
    cases P with
    | Program fs _ _ _ _ _ => exact absurd hb.2 (hp _)

/-- No function of `S` is a dispatcher. -/
def NoApp (S : List Sig) : Prop := ∀ s ∈ S, s.app = false

/-- The functions of a model that agrees with the calls give the results of the functions. -/
theorem CallsOk.sres {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {n : Int} {M : SmtModel} (hc : CallsOk G O P D S n M) {s : Sig} (hs : s ∈ S)
    {vs : List Value} {v : Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : SRes G O P n s vs v) :
    applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) =
      trV D v := by
  rcases h with ⟨hp, h⟩ | ⟨ha, f, xs, rfl, h⟩
  · exact hc.1 s hs hp [] vs v hvs h
  · exact hc.2.1 s hs ha f xs v hvs h

/-- A function that says where the applications of function values fail has no result. -/
theorem SRes.not_fail {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value} {v : Value}
    (h : SRes G O P n s vs v) : s.fail = false := by
  cases hf : s.fail
  · rfl
  have hF := hP.fails s hs hf
  rcases h with ⟨-, h⟩ | ⟨happ, -⟩
  · exact absurd h (hF.no_call _ _ _ _)
  · rw [hF.2.2.2.1] at happ; cases happ

open Classical in
/-- The interpretation of the functions of `S` that say where the applications of function values
fail: whether the application of a function value to arguments whose SMT values are `ws` has no
value (`Fails`). The coding makes it the same for the function values and arguments of the same
SMT values (`FailSig`). Otherwise, `I`. -/
noncomputable def failInterp (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) (I : SmtValue) : SmtValue :=
  if ∃ s ∈ S, s.fail = true ∧ s.toDef D = d then
    .Boolean (decide ¬ ∃ s ∈ S, ∃ f vs, s.toDef D = d ∧
      List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) ∧ ws = (f :: vs).map (trV D) ∧
      ¬ Fails G O P f vs)
  else I

theorem failInterp_fail {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = true) (hF : FailSig G O P D s) {f : Value}
    {vs : List Value} (hvs : List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd))
    (I : SmtValue) :
    failInterp G O P D S (s.toDef D) ((f :: vs).map (trV D)) I =
      .Boolean (decide (Fails G O P f vs)) := by
  have h1 : ∃ s' ∈ S, s'.fail = true ∧ s'.toDef D = s.toDef D := ⟨s, hs, hfl, rfl⟩
  rw [failInterp, ite_eq_left h1, Smtm.SmtValue.Boolean.injEq]
  refine decide_eq_decide.mpr ⟨fun hn => Classical.byContradiction fun hnf => hn
    ⟨s, hs, f, vs, rfl, hvs, rfl, hnf⟩, fun hfa ⟨s', hs', f', vs', hd, hvs', hm, hnf⟩ => ?_⟩
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  exact hF.2.2.2.2 f' vs' f vs hvs' hvs hm.symm hnf hfa

theorem failInterp_other {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S)
    {s : Sig} (hs : s ∈ S) (hfl : s.fail = false) (ws : List SmtValue) (I : SmtValue) :
    failInterp G O P D S (s.toDef D) ws I = I := by
  have h1 : ¬ ∃ s' ∈ S, s'.fail = true ∧ s'.toDef D = s.toDef D := by
    rintro ⟨s', hs', hf', hd⟩
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    rw [hfl] at hf'; cases hf'
  simp only [failInterp, h1, ↓reduceIte]

open Classical in
/-- The interpretation of the functions of `S` by their calls: the value of a call with some fuel
to values of Inox whose SMT values are `ws`, if one gives a value, and otherwise no value. Two
lists of values of Inox are the same SMT values when they differ by the order of the elements of
their sets only, and the calls to them give the same SMT value (`call_congr`). The functions that
say where the applications fail are interpreted by `failInterp`. -/
noncomputable def interpOf (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (d : Def) (ws : List SmtValue) : SmtValue :=
  failInterp G O P D S d ws <|
  if h : ∃ v, ∃ s ∈ S, ∃ n vs, (s.toDef D) = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      SRes G O P n s vs v then
    trV D h.choose else .NotValue

open Classical in
/-- The interpretation of the functions of `S` by their calls with `n` fuel. -/
noncomputable def interpAt (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (n : Int) (d : Def) (ws : List SmtValue) : SmtValue :=
  failInterp G O P D S d ws <|
  if h : ∃ v, ∃ s ∈ S, ∃ vs, (s.toDef D) = d ∧
      List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧ ws = vs.map (trV D) ∧
      SRes G O P n s vs v then
    trV D h.choose else .NotValue

/-- The calls with `n` fuel to values that are the same SMT values give the same SMT value. -/
def CallCongr (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int) :
    Prop :=
  ∀ s ∈ S, ∀ vs vs' v v', List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    List.Forall₂ (HasV D) vs' (s.params.map Prod.snd) → vs.map (trV D) = vs'.map (trV D) →
    SRes G O P n s vs v → SRes G O P n s vs' v' →
    trV D v = trV D v'

theorem interpAt_eq {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hS : SigOk D S) {n : Int}
    (hP : ProgTy G O D S P)
    (hcg : CallCongr G O P D S n) {s : Sig} (hs : s ∈ S) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : SRes G O P n s vs v) :
    interpAt G O P D S n (s.toDef D) (vs.map (trV D)) = trV D v := by
  rw [interpAt, failInterp_other hS hs (hc.not_fail hP hs)]
  have h : ∃ v, ∃ s' ∈ S, ∃ vs', (s'.toDef D) = (s.toDef D) ∧
      List.Forall₂ (HasV D) vs' (s'.params.map Prod.snd) ∧ vs.map (trV D) = vs'.map (trV D) ∧
      SRes G O P n s' vs' v :=
    ⟨v, s, hs, vs, rfl, hvs, rfl, hc⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨s', hs', vs', hd, hvs', hm, hc'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  exact (hcg s' hs' vs vs' v _ hvs hvs' hm hc hc').symm

theorem interpOf_eq {G : Graph} {O : Oracle} {P : Program} {S : List Sig} (hO : O.Sound)
    (hS : SigOk D S)
    (hP : ProgTy G O D S P)
    (hcg : ∀ n, CallCongr G O P D S n) {s : Sig} (hs : s ∈ S) {n : Int} {vs : List Value}
    {v : Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : SRes G O P n s vs v) :
    interpOf G O P D S (s.toDef D) (vs.map (trV D)) = trV D v := by
  rw [interpOf, failInterp_other hS hs (hc.not_fail hP hs)]
  have h : ∃ v, ∃ s' ∈ S, ∃ n vs', (s'.toDef D) = (s.toDef D) ∧
      List.Forall₂ (HasV D) vs' (s'.params.map Prod.snd) ∧ vs.map (trV D) = vs'.map (trV D) ∧
      SRes G O P n s' vs' v :=
    ⟨v, s, hs, n, vs, rfl, hvs, rfl, hc⟩
  simp only [h, ↓reduceDIte]
  obtain ⟨s', hs', n', vs', hd, hvs', hm, hc'⟩ := h.choose_spec
  have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
  subst this
  rcases Int.le_total n n' with hnn | hnn
  · exact (hcg n' s' hs' vs vs' v _ hvs hvs' hm (hc.mono hO hnn) hc').symm
  · exact (hcg n s' hs' vs vs' v _ hvs hvs' hm hc (hc'.mono hO hnn)).symm

theorem typed_map {D : List Data} (hD : DataOk D) (M : SmtModel) :
    ∀ {ps : List (Id × Ty)} {vs : List Value}, List.Forall₂ (HasV D) vs (ps.map Prod.snd) →
      List.Forall₂ (Typed M) (ptys D ps) (vs.map (trV D))
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (typed_trV hD M _ h) (typed_map hD M hs)

/-- The values of the sorts of the types of the bridge are those of the values of the types, when
no real is among them: a real of a model need not be a fraction. -/
theorem typed_inv {D : List Data} (hD : DataOk D) (hR : RealFree D) {M : SmtModel}
    {ps : List (Id × Ty)} (hf : ∀ p ∈ ps, FragTy D p.2) (hne : ∀ p ∈ ps, NoReal p.2) :
    ∀ {ws : List SmtValue}, List.Forall₂ (Typed M) (ptys D ps) ws →
      ∃ vs, List.Forall₂ (HasV D) vs (ps.map Prod.snd) ∧ ws = vs.map (trV D) := by
  induction ps with
  | nil => intro ws h; simp only [ptys, List.map_nil] at h; cases h; exact ⟨[], .nil, rfl⟩
  | cons p ps ih =>
    intro ws h
    simp only [ptys, List.map_cons] at h
    cases h with
    | cons hw hws =>
      obtain ⟨vs, hvs, rfl⟩ := ih (fun q hq => hf q (.tail _ hq)) (fun q hq => hne q (.tail _ hq))
        hws
      obtain ⟨v, hv, rfl⟩ := typed_inv1 hD hR (hf p (.head _)) (hne p (.head _)) hw.1 hw.2
      exact ⟨v :: vs, .cons hv hvs, rfl⟩

/-- Applying the function value of `d` applied to `ws` to the remaining values `rest` applies `d`
to all of them, when that gives a value of its sort. -/
theorem applyAll_funVal {Q : List Def} {I : Def → List SmtValue → SmtValue} {M0 N : SmtModel}
    {cd : Codes} {d : Def} (hd : lookup Q d.name d.ty = some d)
    (hp : ∀ q ∈ d.params, q.2 ≠ .None) :
    ∀ (rest ws : List SmtValue), ws.length < d.params.length →
      ws.length + rest.length = d.params.length →
      List.Forall₂ (Typed M0) (d.params.drop ws.length) rest →
      Typed M0 (d.name, d.ret) (I d (ws ++ rest)) →
      applyAll (Model.star Q I M0 cd N) (funVal cd d ws) rest = I d (ws ++ rest)
  | [], ws, hlt, hlen, _, _ => by simp at hlen; omega
  | x :: rest, ws, hlt, hlen, hty, hI => by
    obtain ⟨p, r, hdrop⟩ := drop_cons_of_lt hlt
    rw [hdrop] at hty
    cases hty with
    | cons hx hty =>
    have hxne : x ≠ .NotValue := by
      intro h; subst h
      exact hp p (List.mem_of_mem_drop (by rw [hdrop]; exact .head _)) (by rw [← hx.1]; rfl)
    obtain ⟨_, hdrop1⟩ := take_drop_cons hdrop
    simp only [applyAll]
    rw [funVal_eq cd hdrop, eval_apply_fun _ hxne]
    simp only [native_eval_fun_apply, native_default_fun_id, cd.ne, ↓reduceIte, model_fun_lookup,
      Model.star, fns, cd.decode_code, hd]
    by_cases hlen' : ws.length + 1 < d.params.length
    · have hap : applied I cd d ws x = funVal cd d (ws ++ [x]) := by
        simp only [applied, hlen', ↓reduceIte]
      obtain ⟨p', r', hdrop'⟩ :=
        drop_cons_of_lt (l := d.params) (k := (ws ++ [x]).length) (by simp; omega)
      have hfv := funVal_eq cd hdrop'
      have hr : r = p' :: r' := by
        rw [← hdrop1, ← hdrop']; simp
      rw [hap, typedOr_of M0 (by rw [hfv, hr]; exact ⟨rfl, rfl⟩)]
      have := applyAll_funVal (N := N) (cd := cd) hd hp rest (ws ++ [x]) (by simp; omega)
        (by simp at hlen ⊢; omega)
        (by rw [show (ws ++ [x]).length = ws.length + 1 by simp, hdrop1]; exact hty)
        (by simpa using hI)
      rw [List.append_assoc, List.singleton_append] at this
      exact this
    · have hlast : ws.length + 1 = d.params.length := by omega
      have hrest : rest = [] := by
        have : rest.length = 0 := by simp at hlen; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hrest
      have hr : r = [] := by rw [← hdrop1, hlast]; simp
      have hap : applied I cd d ws x = I d (ws ++ [x]) := by
        simp only [applied, hlen', ↓reduceIte]
      rw [hap, typedOr_of M0 (by rw [hr]; exact hI)]
      rfl

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem call_tenv (hP : ProgTy G O D S P) {s : Sig} (hs : s ∈ S) (n : Int)
    (tenv : List TypeBinding) (vs : List Value) :
    fcall G O P n s.name [] tenv vs = fcall G O P n s.name [] [] vs := by
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn, fcall_zero hn]
  rcases hP.cases hs with ⟨-, ⟨-, ⟨body, hbody, _⟩ | ⟨g, hg, _⟩ | ⟨-, hg, hp, -⟩⟩ |
      ⟨-, hg, hp, -⟩⟩ | ⟨-, -, -, -, body, hbody⟩
  · rw [fcall_body hbody hn, fcall_body hbody hn]; simp only [bind_types]
  · rw [fcall_graph hg hn, fcall_graph hg hn]
  rotate_left 2
  · rw [fcall_body hbody hn, fcall_body hbody hn]; simp only [bind_types]
  all_goals
    cases P with
    | Program fs _ _ _ _ _ =>
    dsimp only at hp
    rw [fcallA, fcallA, dite_eq_right_of_eq_false (eq_false hn),
      dite_eq_right_of_eq_false (eq_false hn), hg]
    dsimp only
    cases hl : lookup_fun fs s.name with
    | Ok fd => exact absurd hl (hp fd)
    | Stuck => rfl
    | OutOfFuel => rfl

/-- The calls with `n` fuel agree with the functions of a model that interprets them by an
interpretation that agrees with these calls. -/
theorem star_apply (hS : SigOk D S) (I : Def → List SmtValue → SmtValue) (M0 N : SmtModel)
    (cd : Codes) {s : Sig} (hs : s ∈ S) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) (hv : HasV D v s.ret)
    (hI : I (s.toDef D) (vs.map (trV D)) = trV D v) :
    applyAll (Model.star (defs D S) I M0 cd N)
      (__smtx_model_eval (Model.star (defs D S) I M0 cd N)
        (.UConst (nm s.name) (s.toDef D).ty)) (vs.map (trV D)) = trV D v := by
  have hlook := lookup_toDef (D := D) hS.nodup hs
  have hlen : vs.length = s.params.length := by simpa using hvs.length_eq
  simp only [__smtx_model_eval, native_model_lookup]
  by_cases hnil : s.params = []
  · have hdp : (s.toDef D).params = [] := by simp [Sig.toDef, ptys, hnil]
    have hvs0 : vs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnil]; rfl)
    subst hvs0
    have hdv : defVal I cd (s.toDef D) = trV D v := by
      simp only [defVal, hdp, ↓reduceIte]; exact hI
    rw [star_def (defs D S) I M0 cd N (k := model_key (nm s.name) (s.toDef D).ty)
        rfl
      hlook (by
        rw [hdv]
        simp only [model_key, Sig.toDef, ptys, hnil, List.map_nil, arrow]
        exact typed_trV hS.data M0 (nm s.name) hv)]
    rw [hdv]; rfl
  · have hpos : 0 < (s.toDef D).params.length := by
      simp only [Sig.toDef, ptys, List.length_map]
      exact List.length_pos_iff.mpr hnil
    have hdp : (s.toDef D).params ≠ [] := List.ne_nil_of_length_pos hpos
    obtain ⟨p, rest, hdrop0⟩ := drop_cons_of_lt (k := 0) hpos
    have hfv := funVal_eq cd (vs := []) hdrop0
    have hpar : (s.toDef D).params = p :: rest := by simpa using hdrop0
    have hdv : defVal I cd (s.toDef D) = funVal cd (s.toDef D) [] := by
      simp only [defVal, hdp, ↓reduceIte]
    rw [star_def (defs D S) I M0 cd N (k := model_key (nm s.name) (s.toDef D).ty)
        rfl
      hlook (by
        rw [hdv, hfv]
        show __smtx_typeof_value _ = arrow (s.toDef D).params (s.toDef D).ret ∧ _
        rw [hpar]; exact ⟨rfl, rfl⟩)]
    rw [hdv]
    have := applyAll_funVal (Q := defs D S) (I := I) (M0 := M0) (N := N) (cd := cd)
      hlook (toDef_params_ne hS hs) (vs.map (trV D)) [] (by simpa using hpos)
      (by simp only [List.length_nil, List.length_map, Nat.zero_add, hlen]
          simp [Sig.toDef, ptys])
      (by rw [List.length_nil, List.drop_zero]; exact typed_map hS.data M0 hvs)
      (by rw [List.nil_append, hI]; exact typed_trV hS.data M0 _ hv)
    rw [this, List.nil_append]; exact hI

/-- The calls and the applications with `n` fuel agree with the functions of a model that
interprets them by an interpretation that agrees with their results. -/
theorem callsOk_of (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (I : Def → List SmtValue → SmtValue) (M0 N : SmtModel) (cd : Codes) (n : Int)
    (hIn : ∀ s ∈ S, ∀ vs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      SRes G O P n s vs v → I (s.toDef D) (vs.map (trV D)) = trV D v)
    (hIf : ∀ s ∈ S, s.fail = true → ∀ f vs, List.Forall₂ (HasV D) (f :: vs) (s.params.map Prod.snd) →
      I (s.toDef D) ((f :: vs).map (trV D)) = .Boolean (decide (Fails G O P f vs))) :
    CallsOk G O P D S n (Model.star (defs D S) I M0 cd N) := by
  refine ⟨fun s hs hp tenv vs v hvs hc => ?_, fun s hs happ f vs v hvs hc => ?_,
    fun s hs hfl f vs hvs => ?_⟩
  rotate_left 2
  · have hv : HasV D (.BoolV (decide (Fails G O P f vs))) s.ret := by
      rw [(hP.fails s hs hfl).1]; trivial
    exact star_apply hS I M0 N cd hs hvs hv (hIf s hs hfl f vs hvs)
  · rw [call_tenv hP hs] at hc
    exact star_apply hS I M0 N cd hs hvs ((call_ty' hO hty hS hP n).1 s hs hp [] vs v hvs hc)
      (hIn s hs vs v hvs (.inl ⟨hp, hc⟩))
  · exact star_apply hS I M0 N cd hs hvs ((call_ty' hO hty hS hP n).2.1 s hs happ f vs v hvs hc)
      (hIn s hs _ v hvs (.inr ⟨happ, f, vs, rfl, hc⟩))

end Star

/-! ## The defining equations hold in the intended model -/

section Equations

theorem eval_eq_term (M : SmtModel) (x y : SmtTerm) :
    __smtx_model_eval M (.eq x y) =
      __smtx_model_eval_eq (__smtx_model_eval M x) (__smtx_model_eval M y) := by
  rw [__smtx_model_eval]

theorem eval_eq_bool (a b : SmtValue) : ∃ c, __smtx_model_eval_eq a b = .Boolean c := by
  unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩

theorem eval_eq_self {D : List Data} (hD : DataOk D) {v : Value} {T : Ty} (h : HasV D v T) :
    __smtx_model_eval_eq (trV D v) (trV D v) = .Boolean true := by
  rw [eval_eq_trV hD h]; simp [trV]

theorem typed_bindValues {M : SmtModel} : ∀ {qs : List (native_String × SmtType)}
    {ws : List SmtValue}, List.Forall₂ (Typed M) qs ws → ∀ e ∈ bindValues qs ws,
      __smtx_typeof_value e.2.2 = e.2.1 ∧ __smtx_value_canonical M.usortDom e.2.2 = true
  | [], [], .nil, e, h => by simp [bindValues] at h
  | _ :: _, _ :: _, .cons hw hws, e, h => by
    simp only [bindValues, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact hw
    · exact typed_bindValues hws e h

theorem mem_bindValues : ∀ {qs : List (native_String × SmtType)} {ws : List SmtValue}
    {e : native_String × SmtType × SmtValue}, e ∈ bindValues qs ws → (e.1, e.2.1) ∈ qs
  | [], _, _, h => by simp [bindValues] at h
  | _ :: _, [], _, h => by simp [bindValues] at h
  | _ :: _, _ :: _, e, h => by
    simp only [bindValues, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindValues h)

/-- The constants of distinct names `qs`, bound to `ws` after bindings of other names, have the
values `ws`. -/
theorem eval_consts (M : SmtModel) : ∀ (qs : List (native_String × SmtType)) (ws : List SmtValue)
    (pre : List (native_String × SmtType × SmtValue)),
    (qs.map Prod.fst).Nodup → ws.length = qs.length →
    (∀ e ∈ pre, e.1 ∉ qs.map Prod.fst) →
    (qs.map fun q => SmtTerm.UConst q.1 q.2).map
      (__smtx_model_eval (setConsts M (pre ++ bindValues qs ws))) = ws
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | q :: qs, w :: ws, pre, hnd, hlen, hpre => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · have hnone : pre.find? (fun e => e.1 == q.1 && e.2.1 == q.2) = none := by
        apply List.find?_eq_none.mpr
        intro e he h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hpre e he (by rw [h.1]; simp)
      have hb : bindingOf (pre ++ bindValues (q :: qs) (w :: ws)) q.1 q.2 = some (q.1, q.2, w) := by
        unfold bindingOf; rw [List.find?_append, hnone]; simp [bindValues]
      show native_model_lookup _ q.1 q.2 = w
      rw [lookup_setConsts, hb]
    · have := eval_consts M qs ws (pre ++ [(q.1, q.2, w)]) hnd.2 (by simpa using hlen) (by
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact fun h => hpre e he (by simp [h])
        · simp only [List.mem_singleton] at he; subst he; exact hnd.1)
      rw [List.append_assoc, List.singleton_append] at this
      exact this

/-- The constant of a variable bound by a call is bound to its value. -/
theorem bindingOf_var : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → ∀ x T, ps.lookup x = some T → ∀ w,
      lookup_var bs x = .Ok w →
      bindingOf (bindValues (ptys D ps) (vs.map (trV D))) (nm x) (trT D T) = some (nm x, trT D T,
          trV D w)
  | [], _, _, _, x, T, hx, _, _ => by simp at hx
  | _ :: _, [], _, h, _, _, _, _, _ => by simp [bind_all] at h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx, w, hw => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)] at hw
      cases hw
      simp [bindingOf, bindValues, ptys]
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)] at hw
      have ih := bindingOf_var (D := D) ps vs bs' hbs' x T hx' w hw
      have hne : nm y ≠ nm x := fun h => hxy (nm_inj h).symm
      simp only [bindingOf, bindValues, ptys] at ih ⊢
      simp only [List.zipWith_map] at ih
      simp [hne, ih]

/-- `e` is the defining equation of the function `s` of `P`: its parameters are the constants of
those of `s`, and its term equates the constant of `s` applied to them with the translation of
the body of `s`. -/
def EqFor (G : Graph) (P : Program) (D : List Data) (S : List Sig) (s : Sig) (e : Equation) :
    Prop :=
  s.prop = false ∧
  ∃ body, HasBody G P s body ∧ HasTy D S s.params body s.ret ∧ e.params = ptys D s.params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm s.name) (s.toDef D).ty) ((ptys D s.params).map fun q => .UConst q.1 q.2))
      (tr D S s.params body)

/-- The arguments `ws` of a defining equation are accepted when the calls of its function to them
give a value with some fuel. -/
def okCall (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqFor G P D S s e → ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    ws = vs.map (trV D) → ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- The arguments `ws` of a defining equation are accepted when they are values of Inox to which
the call of its function gives a value with some fuel. Unlike `okCall`, it refuses the arguments
that are not values of Inox: the reals that are not fractions. -/
def okCallV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (e : Equation)
    (ws : List SmtValue) : Prop :=
  ∀ s ∈ S, EqFor G P D S s e → ∃ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) ∧
    ws = vs.map (trV D) ∧ ∃ n v, fcall G O P n s.name [] [] vs = .Ok v

/-- No real is among the parameters of the functions and the fields of the datatypes: then every
value of a model at their sorts is a value of Inox. -/
structure Discrete (D : List Data) (S : List Sig) : Prop where
  data : RealFree D
  params : ∀ s ∈ S, ∀ p ∈ s.params, NoReal p.2

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- A model where the calls agree, with the constants of the parameters of a function set to
values of their types: it is well-formed, the calls agree in it, and the variables of the function
have the values. -/
theorem bound_model' (hS : SigOk D S) {s : Sig} (hfr : ∀ p ∈ s.params, ∀ s' ∈ S, p.1 ≠ s'.name)
    {M : SmtModel} (hw : model_wf M)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    model_wf (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) ∧
      (∀ m, CallsOk G O P D S m M →
        CallsOk G O P D S m (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))) ∧
      ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
        VarsOk D s.params (Env.Env (bind_types [] [] []) bs)
          (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) := by
  have hσ : ∀ s' ∈ S, bindingOf (bindValues (ptys D s.params) (vs.map (trV D))) (nm s'.name)
      (s'.toDef D).ty = none := by
    intro s' hs'
    unfold bindingOf
    apply List.find?_eq_none.mpr
    intro e he h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hm := mem_bindValues he
    simp only [ptys, List.mem_map] at hm
    obtain ⟨p, hp, hpe⟩ := hm
    have h1 : nm p.1 = e.1 := congrArg Prod.fst hpe
    exact hfr p hp s' hs' (nm_inj (h1.trans h.1))
  refine ⟨wf_setConsts hw (typed_bindValues (typed_map hS.data _ hvs)), ?_, ?_⟩
  · intro m hcalls
    refine ⟨fun s' hs' tenv us u hus hu => ?_, fun s' hs' happ f us u hus hu => ?_,
      fun s' hs' hfl f us hus => ?_⟩
    · have := hcalls.1 s' hs' tenv us u hus hu
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.1 s' hs' happ f us u hus hu
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
    · have := hcalls.2.2 s' hs' hfl f us hus
      simp only [__smtx_model_eval] at this ⊢
      rw [applyAll_setConsts, lookup_setConsts, hσ s' hs']
      exact this
  · intro bs hbs x T hx w hw
    show native_model_lookup _ (nm x) (trT D T) = trV D w
    rw [lookup_setConsts, bindingOf_var s.params vs bs hbs x T hx w hw]


theorem bound_model (hS : SigOk D S) {s : Sig} (hs : s ∈ S) {M : SmtModel} (hw : model_wf M)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) :
    model_wf (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) ∧
      (∀ m, CallsOk G O P D S m M →
        CallsOk G O P D S m (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))) ∧
      ∀ bs, bind_all (s.params.map Prod.fst) vs = .Ok bs →
        VarsOk D s.params (Env.Env (bind_types [] [] []) bs)
          (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) :=
  bound_model' hS (hS.fresh s hs) hw hvs

/-- The type of the function of the model of a signature is that of its types. -/
theorem toDef_ty_eq {s s' : Sig} (hp : s.params.map Prod.snd = s'.params.map Prod.snd)
    (hr : s.ret = s'.ret) : (s.toDef D).ty = (s'.toDef D).ty := by
  simp only [Sig.toDef, hr]
  generalize s.params = ps at hp
  generalize s'.params = qs at hp
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons _ _ => simp at hp
  | cons p ps ih => cases qs with
    | nil => simp at hp
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at hp
      simp only [ptys, List.map_cons, arrow, hp.1]
      exact congrArg _ (ih qs hp.2)

/-- The value of a call is that of the term of the body of the function, in a well-formed model
where the calls with less fuel agree and where the constants of the parameters are set to the
arguments. -/
theorem call_eval (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) {body : Expr} (hbody : HasBody G P s body)
    (hbty : HasTy D S s.params body s.ret) {M : SmtModel} (hw : model_wf M) {n : Int}
    (hcalls0 : CallsOk G O P D S (n - 1) M) {vs : List Value} {v : Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (hc : fcall G O P n s.name [] [] vs = .Ok v) :
    HasV D v s.ret ∧
      __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
        (tr D S s.params body) = trV D v := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hcalls := hcallsT (n - 1) hcalls0
  generalize setConsts M (bindValues (ptys D s.params) (vs.map (trV D))) = M' at hwf' hcalls hVgen
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at hc; cases hc
  rw [fcall_body hbody hn] at hc
  ok_split hc
  rename_i bs hbs
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  have hV := hVgen bs hbs
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP (n - 1)) hbty _ _ hE hc
  exact ⟨hvT, hvM _ hwf' hcalls hV⟩

/-- The calls to values that are the same SMT values give the same SMT value: the value of a
call is that of a term in a model that depends on the SMT values of the arguments only. -/
theorem call_congr (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) : ∀ (k : Nat) (n : Int), n.toNat = k → CallCongr G O P D S n
  | 0, n, hn => fun s hs vs vs' v v' hvs hvs' hm hc hc' => by
    rcases sres_cases hP hs hc with ⟨-, -, hc⟩ | ⟨ha, f, xs, rfl, hca⟩
    · rw [fcall_zero (by omega)] at hc
      cases hc
    · rcases sres_cases hP hs hc' with ⟨hf, -, -⟩ | ⟨-, f', xs', rfl, hca'⟩
      · rw [ha.1] at hf; cases hf
      · obtain ⟨m, w, hw, he⟩ := ha.2.2.2.2.1 n f xs v f' xs' hvs hvs' hm hca
        rw [Inox.FMono.fapply_ok_unique hO hca' hw]
        exact he
  | k + 1, n, hn => by
    have ih := call_congr hO hty hS hP cd hM0 hN hu k (n - 1) (by omega)
    intro s hs vs vs' v v' hvs hvs' hm hc hc'
    rcases sres_cases hP hs hc with ⟨hf, hp, hc⟩ | ⟨ha, f, xs, rfl, hca⟩
    rotate_left
    · rcases sres_cases hP hs hc' with ⟨hf, -, -⟩ | ⟨-, f', xs', rfl, hca'⟩
      · rw [ha.1] at hf; cases hf
      · obtain ⟨m, w, hw, he⟩ := ha.2.2.2.2.1 n f xs v f' xs' hvs hvs' hm hca
        rw [Inox.FMono.fapply_ok_unique hO hca' hw]
        exact he
    rcases sres_cases hP hs hc' with ⟨-, -, hc'⟩ | ⟨ha, -⟩
    rotate_left
    · rw [ha.1] at hf; cases hf
    have hw : model_wf (Model.star (defs D S) (interpAt G O P D S (n - 1)) M0 cd N) :=
      wf_star (defs D S) _ M0 cd hM0 hN hu
    have hcalls : CallsOk G O P D S (n - 1)
        (Model.star (defs D S) (interpAt G O P D S (n - 1)) M0 cd N) :=
      callsOk_of hO hty hS hP _ M0 N cd (n - 1) (fun s hs vs v hvs hc => interpAt_eq hS hP ih hs hvs hc)
        fun s hs hfl f vs hvs => failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _
    rcases hP.np hs hp with ⟨-, ⟨body, hlook, hbty⟩ | ⟨g, hg, hgT⟩ | hfl⟩ | ha
    rotate_left 2
    · exact absurd hc (hfl.no_call _ _ _ _)
    · rw [ha.1] at hf; cases hf
    · have h1 := (call_eval hO hty hS hP hs (body := body) hlook hbty hw hcalls hvs hc).2
      have h2 := (call_eval hO hty hS hP hs (body := body) hlook hbty hw hcalls hvs' hc').2
      rw [hm] at h1
      exact h1.symm.trans h2
    · rw [fcall_graph hg (by omega)] at hc hc'
      exact (hgT vs v hvs hc).2 vs' v' hvs' hm hc'

/-- The calls agree with the functions of the intended model. -/
theorem callsOk_star (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) (n : Int) :
    CallsOk G O P D S n (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  callsOk_of hO hty hS hP _ M0 N cd n (fun _ hs _ _ hvs hc =>
    interpOf_eq hO hS hP (fun m => call_congr hO hty hS hP cd hM0 hN hu _ m rfl) hs hvs hc)
    fun s hs hfl _f _vs hvs => failInterp_fail hS hs hfl (hP.fails s hs hfl) hvs _

/-- A well-formed model where the calls agree satisfies the defining equations of the program on
the values of Inox where the calls give values. -/
theorem goodOn_callsV (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e) {M : SmtModel}
    (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) :
    GoodOn (okCallV G O P D S) eqs M := by
  intro e he ws hws
  obtain ⟨s, hs, hfor⟩ := hE e he
  obtain ⟨hp, body, hbody, hbty, hpe, hterm⟩ := hfor
  rw [hterm, eval_eq_term]
  refine ⟨eval_eq_bool _ _, fun hok => ?_⟩
  rw [hpe] at hws ⊢
  obtain ⟨vs, hvs, rfl, n, v, hc⟩ := hok s hs ⟨hp, body, hbody, hbty, hpe, hterm⟩
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hnd : ((ptys D s.params).map Prod.fst).Nodup := by
    have : (ptys D s.params).map Prod.fst = (s.params.map Prod.fst).map nm := by
      simp [ptys, List.map_map, Function.comp_def]
    rw [this]
    exact (hS.pnodup s hs).map (fun _ _ h => nm_inj h)
  have hlen : (vs.map (trV D)).length = (ptys D s.params).length := by
    simpa [ptys] using hvs.length_eq
  have hl := eval_consts M (ptys D s.params) (vs.map (trV D)) [] hnd hlen (by simp)
  rw [List.nil_append] at hl
  rw [eval_spine _ _ _ rfl, hl, (hcallsT n (hcalls0 n)).1 s hs hp [] vs v hvs hc]
  obtain ⟨hvT, hvM⟩ := call_eval hO hty hS hP hs hbody hbty hw (hcalls0 (n - 1)) hvs hc
  rw [hvM]
  exact eval_eq_self hS.data hvT

/-- A well-formed model where the calls agree satisfies the defining equations of the program on
the arguments where the calls give values, when no real is among the parameters. -/
theorem goodOn_calls (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hdis : Discrete D S)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e) {M : SmtModel}
    (hw : model_wf M) (hcalls0 : ∀ m, CallsOk G O P D S m M) : GoodOn (okCall G O P D S) eqs M := by
  intro e he ws hws
  have hg := goodOn_callsV hO hty hS hP hE hw hcalls0 e he ws hws
  refine ⟨hg.1, fun hok => hg.2 fun s hs hfor => ?_⟩
  have hfor' := hfor
  obtain ⟨_, _, _, _, hpe, _⟩ := hfor'
  rw [hpe] at hws
  obtain ⟨vs, hvs, rfl⟩ := typed_inv hS.data hdis.data (hS.params s hs) (hdis.params s hs) hws
  exact ⟨vs, hvs, rfl, hok s hs hfor vs hvs rfl⟩

/-- The intended model satisfies the defining equations of the program on the arguments where
the calls give values. -/
theorem goodOn_star (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hdis : Discrete D S) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    GoodOn (okCall G O P D S) eqs (Model.star (defs D S) (interpOf G O P D S) M0 cd N) :=
  goodOn_calls hO hty hS hP hdis hE (wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu)
    fun m => callsOk_star hO hty hS hP cd hM0 hN hu m

/-- When the calls of the functions of `S` to values of their types give values, every guard is
fine: `GuardOk` holds for every clause. -/
theorem guardOk_total
    (htot : ∀ s ∈ S, ∀ vs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      ∃ n v, fcall G O P n s.name [] [] vs = .Ok v)
    (eqs : List Equation) (assums : List Term) (c : Term) :
    GuardOk (okCall G O P D S) eqs assums c :=
  fun _ _ _ _ _ _ _ _ _ _ _ s hs _ vs hvs _ => htot s hs vs hvs

/-- What an accepted certificate says of the intended model: if the checker accepts a certificate
whose defining equations are those of the functions of `S` in `P`, then the intended model, whose
functions are the calls of `P`, does not satisfy the base clauses of the query, given that the
facts hold in the models where the equations hold on the arguments where the calls give values
(except the unfoldings whose guards imply that the calls give values). The hypothesis on the
facts stays: only the guarded unfoldings are discharged. -/
theorem no_star_model (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hdis : Discrete D S)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e)
    (hfacts : FactsHoldBy (GoodOn (okCall G O P D S) r.equations)
      (GuardedUnfold (okCall G O P D S) r.equations) (extend r.base r.fresh) r.facts)
    {M0 N : SmtModel} (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    ¬ Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd N) r.base := by
  have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu
  exact no_good_model_of_unfold_on sound hty (okCall G O P D S) hAccept hr hcheck htrust hkeeps hfacts _
    (goodOn_star hO hty hS hP hdis hE cd hM0 hN hu)

end Equations

end Inox.Bridge
