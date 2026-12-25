/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.InputPrint
public import Inox.InputSums
public import Inox.InputBagValue
public import Inox.Steps.ArithValues
public import Inox.Quotient.ExtEqual
import all Inox.InputPrint
import all Inox.Input
public import Inox.Equivalent
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-! # The read-back form evaluates like the expression

Wherever the proof evaluator (`fevalA`) gives an expression a value, it gives its read-back form
(`readBack`) the same value, with the same fuel, in the same environment (`Ref`). The read-back
form differs from the expression where the reader reads the print of the expression as another
expression, of the same value: sums and products nested to the right, the literals of sets and maps
as insertions into the empty one, negative integers and unsigned bit-vectors as conversions, and
remainders and moduli of the operation of SMT-LIB that they share, and the unions of a bag of
several pairs, where the reader reads their print as the bag, as that bag, which has their value
where their keys are compared as the bag compares them (`ChainEval`, `ref_chain`).

This module gives the congruences of `Ref` through each operation, whose evaluation goes through the
results of its operands.
-/

namespace Inox.InputEval
open Inox.Semantics

section
variable {As : Asm} {O : Oracle} {P : Program}

/-- `a'` refines `a`: wherever `a` has a value, `a'` has it too, with the same fuel. -/
def Ref (As : Asm) (O : Oracle) (P : Program) (a a' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (v : Value),
    fevalA As noGraph O P fuel env a = .Ok v → fevalA As noGraph O P fuel env a' = .Ok v

theorem ref_refl {a : Expr} : Ref As O P a a := fun _ _ _ h => h

theorem ref_trans {a b c : Expr} (h1 : Ref As O P a b) (h2 : Ref As O P b c) : Ref As O P a c :=
  fun fuel env v h => h2 fuel env v (h1 fuel env v h)

theorem lift_fevalA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {v : Value}
    (hv : fevalA As noGraph O P fuel env a = .Ok v) : fevalA As noGraph O P fuel env a' = .Ok v :=
  h fuel env v hv

theorem lift_feval_boolA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {r : Bool}
    (hv : feval_boolA As noGraph O P fuel env a = .Ok r) :
    feval_boolA As noGraph O P fuel env a' = .Ok r := by
  unfold feval_boolA at hv ⊢
  split at hv
  · next v hv' => rw [h fuel env v hv']; exact hv
  · cases hv
  · cases hv

theorem lift_feval_intA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {r : Int}
    (hv : feval_intA As noGraph O P fuel env a = .Ok r) :
    feval_intA As noGraph O P fuel env a' = .Ok r := by
  unfold feval_intA at hv ⊢
  split at hv
  · next v hv' => rw [h fuel env v hv']; exact hv
  · cases hv
  · cases hv

theorem lift_feval_stringA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {r : (List Int)}
    (hv : feval_stringA As noGraph O P fuel env a = .Ok r) :
    feval_stringA As noGraph O P fuel env a' = .Ok r := by
  unfold feval_stringA at hv ⊢
  split at hv
  · next v hv' => rw [h fuel env v hv']; exact hv
  · cases hv
  · cases hv

theorem lift_feval_rmA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {r : RoundingMode}
    (hv : feval_rmA As noGraph O P fuel env a = .Ok r) :
    feval_rmA As noGraph O P fuel env a' = .Ok r := by
  unfold feval_rmA at hv ⊢
  split at hv
  · next v hv' => rw [h fuel env v hv']; exact hv
  · cases hv
  · cases hv

theorem lift_feval_setA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {r : Value}
    (hv : feval_setA As noGraph O P fuel env a = .Ok r) :
    feval_setA As noGraph O P fuel env a' = .Ok r := by
  unfold feval_setA at hv ⊢
  split at hv
  · next v hv' => rw [h fuel env v hv']; exact hv
  · cases hv
  · cases hv

theorem lift_feval_bagA {a a' : Expr} (h : Ref As O P a a') {fuel : Int} {env : Env} {r : Value}
    (hv : feval_bagA As noGraph O P fuel env a = .Ok r) :
    feval_bagA As noGraph O P fuel env a' = .Ok r := by
  unfold feval_bagA at hv ⊢
  split at hv
  · next v hv' => rw [h fuel env v hv']; exact hv
  · cases hv
  · cases hv

/-- The congruence of refinement through an operand `x` of an operation, which the evaluator `H`
evaluates before the operation goes through its result. -/
local macro "pos_cong " h:term ", " x:term ", " H:ident ", " L:term : tactic => `(tactic| (
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  rcases hx : $H As noGraph O P fuel env $x with vx | _ | _
  · rw [hx] at hv; rw [$L $h hx]; exact hv
  all_goals (simp only [hx] at hv; repeat' (first | (cases hv; done) | split at hv))))

theorem pos_IsConstructor_1 {expr expr' : Expr} {id : Id} (h : Ref As O P expr expr') :
    Ref As O P (.IsConstructor expr id) (.IsConstructor expr' id) := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_IsConstructor {expr : Expr} {id : Id} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.IsConstructor expr id) (.IsConstructor expr' id) :=
  (pos_IsConstructor_1 h1)

theorem pos_ADTSelector_1 {adt adt' : Expr} {selector : Id} (h : Ref As O P adt adt') :
    Ref As O P (.ADTSelector adt selector) (.ADTSelector adt' selector) := by
  pos_cong h, adt, fevalA, lift_fevalA

theorem cong_ADTSelector {adt : Expr} {selector : Id} {adt' : Expr} (h1 : Ref As O P adt adt') :
    Ref As O P (.ADTSelector adt selector) (.ADTSelector adt' selector) :=
  (pos_ADTSelector_1 h1)

theorem pos_Equals_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Equals lhs rhs) (.Equals lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Equals_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Equals lhs' rhs) (.Equals lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Equals {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Equals lhs rhs) (.Equals lhs' rhs') :=
  (ref_trans (pos_Equals_1 h1) (pos_Equals_2 h2))

theorem pos_Not_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.Not expr) (.Not expr') := by
  pos_cong h, expr, feval_boolA, lift_feval_boolA

theorem cong_Not {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.Not expr) (.Not expr') :=
  (pos_Not_1 h1)

theorem pos_StringConcat_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.StringConcat lhs rhs) (.StringConcat lhs' rhs) := by
  pos_cong h, lhs, feval_stringA, lift_feval_stringA

theorem pos_StringConcat_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.StringConcat lhs' rhs) (.StringConcat lhs' rhs') := by
  pos_cong h, rhs, feval_stringA, lift_feval_stringA

theorem cong_StringConcat {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.StringConcat lhs rhs) (.StringConcat lhs' rhs') :=
  (ref_trans (pos_StringConcat_1 h1) (pos_StringConcat_2 h2))

theorem pos_SubString_1 {expr expr' : Expr} {start : Expr} {end_ : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.SubString expr start end_) (.SubString expr' start end_) := by
  pos_cong h, expr, feval_stringA, lift_feval_stringA

theorem pos_SubString_2 {expr' : Expr} {start start' : Expr} {end_ : Expr} (h : Ref As O P start start') :
    Ref As O P (.SubString expr' start end_) (.SubString expr' start' end_) := by
  pos_cong h, start, feval_intA, lift_feval_intA

theorem pos_SubString_3 {expr' : Expr} {start' : Expr} {end_ end_' : Expr} (h : Ref As O P end_ end_') :
    Ref As O P (.SubString expr' start' end_) (.SubString expr' start' end_') := by
  pos_cong h, end_, feval_intA, lift_feval_intA

theorem cong_SubString {expr : Expr} {start : Expr} {end_ : Expr} {expr' : Expr} {start' : Expr} {end_' : Expr} (h1 : Ref As O P expr expr') (h2 : Ref As O P start start') (h3 : Ref As O P end_ end_') :
    Ref As O P (.SubString expr start end_) (.SubString expr' start' end_') :=
  (ref_trans (ref_trans (pos_SubString_1 h1) (pos_SubString_2 h2)) (pos_SubString_3 h3))

theorem pos_StringLength_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.StringLength expr) (.StringLength expr') := by
  pos_cong h, expr, feval_stringA, lift_feval_stringA

theorem cong_StringLength {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.StringLength expr) (.StringLength expr') :=
  (pos_StringLength_1 h1)

theorem pos_Plus_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Plus lhs rhs) (.Plus lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Plus_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Plus lhs' rhs) (.Plus lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Plus {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Plus lhs rhs) (.Plus lhs' rhs') :=
  (ref_trans (pos_Plus_1 h1) (pos_Plus_2 h2))

theorem pos_Minus_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Minus lhs rhs) (.Minus lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Minus_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Minus lhs' rhs) (.Minus lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Minus {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Minus lhs rhs) (.Minus lhs' rhs') :=
  (ref_trans (pos_Minus_1 h1) (pos_Minus_2 h2))

theorem pos_UMinus_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.UMinus expr) (.UMinus expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_UMinus {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.UMinus expr) (.UMinus expr') :=
  (pos_UMinus_1 h1)

theorem pos_Times_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Times lhs rhs) (.Times lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Times_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Times lhs' rhs) (.Times lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Times {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Times lhs rhs) (.Times lhs' rhs') :=
  (ref_trans (pos_Times_1 h1) (pos_Times_2 h2))

theorem pos_Division_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Division lhs rhs) (.Division lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Division_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Division lhs' rhs) (.Division lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Division {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Division lhs rhs) (.Division lhs' rhs') :=
  (ref_trans (pos_Division_1 h1) (pos_Division_2 h2))

theorem pos_Remainder_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Remainder lhs rhs) (.Remainder lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Remainder_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Remainder lhs' rhs) (.Remainder lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Remainder {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Remainder lhs rhs) (.Remainder lhs' rhs') :=
  (ref_trans (pos_Remainder_1 h1) (pos_Remainder_2 h2))

theorem pos_Modulo_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.Modulo lhs rhs) (.Modulo lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_Modulo_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.Modulo lhs' rhs) (.Modulo lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_Modulo {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.Modulo lhs rhs) (.Modulo lhs' rhs') :=
  (ref_trans (pos_Modulo_1 h1) (pos_Modulo_2 h2))

theorem pos_LessThan_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.LessThan lhs rhs) (.LessThan lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_LessThan_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.LessThan lhs' rhs) (.LessThan lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_LessThan {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.LessThan lhs rhs) (.LessThan lhs' rhs') :=
  (ref_trans (pos_LessThan_1 h1) (pos_LessThan_2 h2))

theorem pos_GreaterThan_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.GreaterThan lhs rhs) (.GreaterThan lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_GreaterThan_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.GreaterThan lhs' rhs) (.GreaterThan lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_GreaterThan {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.GreaterThan lhs rhs) (.GreaterThan lhs' rhs') :=
  (ref_trans (pos_GreaterThan_1 h1) (pos_GreaterThan_2 h2))

theorem pos_LessEquals_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.LessEquals lhs rhs) (.LessEquals lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_LessEquals_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.LessEquals lhs' rhs) (.LessEquals lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_LessEquals {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.LessEquals lhs rhs) (.LessEquals lhs' rhs') :=
  (ref_trans (pos_LessEquals_1 h1) (pos_LessEquals_2 h2))

theorem pos_GreaterEquals_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.GreaterEquals lhs rhs) (.GreaterEquals lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_GreaterEquals_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.GreaterEquals lhs' rhs) (.GreaterEquals lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_GreaterEquals {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.GreaterEquals lhs rhs) (.GreaterEquals lhs' rhs') :=
  (ref_trans (pos_GreaterEquals_1 h1) (pos_GreaterEquals_2 h2))

theorem pos_BVNot_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.BVNot expr) (.BVNot expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_BVNot {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.BVNot expr) (.BVNot expr') :=
  (pos_BVNot_1 h1)

theorem pos_BVAnd_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BVAnd lhs rhs) (.BVAnd lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_BVAnd_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BVAnd lhs' rhs) (.BVAnd lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_BVAnd {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BVAnd lhs rhs) (.BVAnd lhs' rhs') :=
  (ref_trans (pos_BVAnd_1 h1) (pos_BVAnd_2 h2))

theorem pos_BVOr_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BVOr lhs rhs) (.BVOr lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_BVOr_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BVOr lhs' rhs) (.BVOr lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_BVOr {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BVOr lhs rhs) (.BVOr lhs' rhs') :=
  (ref_trans (pos_BVOr_1 h1) (pos_BVOr_2 h2))

theorem pos_BVXor_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BVXor lhs rhs) (.BVXor lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_BVXor_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BVXor lhs' rhs) (.BVXor lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_BVXor {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BVXor lhs rhs) (.BVXor lhs' rhs') :=
  (ref_trans (pos_BVXor_1 h1) (pos_BVXor_2 h2))

theorem pos_BVShiftLeft_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BVShiftLeft lhs rhs) (.BVShiftLeft lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_BVShiftLeft_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BVShiftLeft lhs' rhs) (.BVShiftLeft lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_BVShiftLeft {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BVShiftLeft lhs rhs) (.BVShiftLeft lhs' rhs') :=
  (ref_trans (pos_BVShiftLeft_1 h1) (pos_BVShiftLeft_2 h2))

theorem pos_BVAShiftRight_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BVAShiftRight lhs rhs) (.BVAShiftRight lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_BVAShiftRight_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BVAShiftRight lhs' rhs) (.BVAShiftRight lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_BVAShiftRight {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BVAShiftRight lhs rhs) (.BVAShiftRight lhs' rhs') :=
  (ref_trans (pos_BVAShiftRight_1 h1) (pos_BVAShiftRight_2 h2))

theorem pos_BVLShiftRight_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BVLShiftRight lhs rhs) (.BVLShiftRight lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_BVLShiftRight_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BVLShiftRight lhs' rhs) (.BVLShiftRight lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_BVLShiftRight {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BVLShiftRight lhs rhs) (.BVLShiftRight lhs' rhs') :=
  (ref_trans (pos_BVLShiftRight_1 h1) (pos_BVLShiftRight_2 h2))

theorem pos_BVNarrowingCast_1 {expr expr' : Expr} {width : Int} (h : Ref As O P expr expr') :
    Ref As O P (.BVNarrowingCast expr width) (.BVNarrowingCast expr' width) := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_BVNarrowingCast {expr : Expr} {width : Int} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.BVNarrowingCast expr width) (.BVNarrowingCast expr' width) :=
  (pos_BVNarrowingCast_1 h1)

theorem pos_BVWideningCast_1 {expr expr' : Expr} {width : Int} (h : Ref As O P expr expr') :
    Ref As O P (.BVWideningCast expr width) (.BVWideningCast expr' width) := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_BVWideningCast {expr : Expr} {width : Int} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.BVWideningCast expr width) (.BVWideningCast expr' width) :=
  (pos_BVWideningCast_1 h1)

theorem pos_BVUnsignedToSigned_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.BVUnsignedToSigned expr) (.BVUnsignedToSigned expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_BVUnsignedToSigned {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.BVUnsignedToSigned expr) (.BVUnsignedToSigned expr') :=
  (pos_BVUnsignedToSigned_1 h1)

theorem pos_BVSignedToUnsigned_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.BVSignedToUnsigned expr) (.BVSignedToUnsigned expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_BVSignedToUnsigned {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.BVSignedToUnsigned expr) (.BVSignedToUnsigned expr') :=
  (pos_BVSignedToUnsigned_1 h1)

theorem pos_BVToInt_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.BVToInt expr) (.BVToInt expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_BVToInt {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.BVToInt expr) (.BVToInt expr') :=
  (pos_BVToInt_1 h1)

theorem pos_IntToBV_1 {width : Int} {signed : Bool} {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.IntToBV width signed expr) (.IntToBV width signed expr') := by
  pos_cong h, expr, feval_intA, lift_feval_intA

theorem cong_IntToBV {width : Int} {signed : Bool} {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.IntToBV width signed expr) (.IntToBV width signed expr') :=
  (pos_IntToBV_1 h1)

theorem pos_FPEquals_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPEquals lhs rhs) (.FPEquals lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPEquals_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPEquals lhs' rhs) (.FPEquals lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPEquals {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPEquals lhs rhs) (.FPEquals lhs' rhs') :=
  (ref_trans (pos_FPEquals_1 h1) (pos_FPEquals_2 h2))

theorem pos_FPAdd_1 {rm rm' : Expr} {lhs : Expr} {rhs : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPAdd rm lhs rhs) (.FPAdd rm' lhs rhs) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPAdd_2 {rm' : Expr} {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPAdd rm' lhs rhs) (.FPAdd rm' lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPAdd_3 {rm' : Expr} {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPAdd rm' lhs' rhs) (.FPAdd rm' lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPAdd {rm : Expr} {lhs : Expr} {rhs : Expr} {rm' : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P lhs lhs') (h3 : Ref As O P rhs rhs') :
    Ref As O P (.FPAdd rm lhs rhs) (.FPAdd rm' lhs' rhs') :=
  (ref_trans (ref_trans (pos_FPAdd_1 h1) (pos_FPAdd_2 h2)) (pos_FPAdd_3 h3))

theorem pos_FPSub_1 {rm rm' : Expr} {lhs : Expr} {rhs : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPSub rm lhs rhs) (.FPSub rm' lhs rhs) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPSub_2 {rm' : Expr} {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPSub rm' lhs rhs) (.FPSub rm' lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPSub_3 {rm' : Expr} {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPSub rm' lhs' rhs) (.FPSub rm' lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPSub {rm : Expr} {lhs : Expr} {rhs : Expr} {rm' : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P lhs lhs') (h3 : Ref As O P rhs rhs') :
    Ref As O P (.FPSub rm lhs rhs) (.FPSub rm' lhs' rhs') :=
  (ref_trans (ref_trans (pos_FPSub_1 h1) (pos_FPSub_2 h2)) (pos_FPSub_3 h3))

theorem pos_FPUMinus_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPUMinus expr) (.FPUMinus expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPUMinus {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPUMinus expr) (.FPUMinus expr') :=
  (pos_FPUMinus_1 h1)

theorem pos_FPFMA_1 {rm rm' : Expr} {e1 : Expr} {e2 : Expr} {e3 : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPFMA rm e1 e2 e3) (.FPFMA rm' e1 e2 e3) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPFMA_2 {rm' : Expr} {e1 e1' : Expr} {e2 : Expr} {e3 : Expr} (h : Ref As O P e1 e1') :
    Ref As O P (.FPFMA rm' e1 e2 e3) (.FPFMA rm' e1' e2 e3) := by
  pos_cong h, e1, fevalA, lift_fevalA

theorem pos_FPFMA_3 {rm' : Expr} {e1' : Expr} {e2 e2' : Expr} {e3 : Expr} (h : Ref As O P e2 e2') :
    Ref As O P (.FPFMA rm' e1' e2 e3) (.FPFMA rm' e1' e2' e3) := by
  pos_cong h, e2, fevalA, lift_fevalA

theorem pos_FPFMA_4 {rm' : Expr} {e1' : Expr} {e2' : Expr} {e3 e3' : Expr} (h : Ref As O P e3 e3') :
    Ref As O P (.FPFMA rm' e1' e2' e3) (.FPFMA rm' e1' e2' e3') := by
  pos_cong h, e3, fevalA, lift_fevalA

theorem cong_FPFMA {rm : Expr} {e1 : Expr} {e2 : Expr} {e3 : Expr} {rm' : Expr} {e1' : Expr} {e2' : Expr} {e3' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P e1 e1') (h3 : Ref As O P e2 e2') (h4 : Ref As O P e3 e3') :
    Ref As O P (.FPFMA rm e1 e2 e3) (.FPFMA rm' e1' e2' e3') :=
  (ref_trans (ref_trans (ref_trans (pos_FPFMA_1 h1) (pos_FPFMA_2 h2)) (pos_FPFMA_3 h3)) (pos_FPFMA_4 h4))

theorem pos_FPMul_1 {rm rm' : Expr} {lhs : Expr} {rhs : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPMul rm lhs rhs) (.FPMul rm' lhs rhs) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPMul_2 {rm' : Expr} {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPMul rm' lhs rhs) (.FPMul rm' lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPMul_3 {rm' : Expr} {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPMul rm' lhs' rhs) (.FPMul rm' lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPMul {rm : Expr} {lhs : Expr} {rhs : Expr} {rm' : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P lhs lhs') (h3 : Ref As O P rhs rhs') :
    Ref As O P (.FPMul rm lhs rhs) (.FPMul rm' lhs' rhs') :=
  (ref_trans (ref_trans (pos_FPMul_1 h1) (pos_FPMul_2 h2)) (pos_FPMul_3 h3))

theorem pos_FPDiv_1 {rm rm' : Expr} {lhs : Expr} {rhs : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPDiv rm lhs rhs) (.FPDiv rm' lhs rhs) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPDiv_2 {rm' : Expr} {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPDiv rm' lhs rhs) (.FPDiv rm' lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPDiv_3 {rm' : Expr} {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPDiv rm' lhs' rhs) (.FPDiv rm' lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPDiv {rm : Expr} {lhs : Expr} {rhs : Expr} {rm' : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P lhs lhs') (h3 : Ref As O P rhs rhs') :
    Ref As O P (.FPDiv rm lhs rhs) (.FPDiv rm' lhs' rhs') :=
  (ref_trans (ref_trans (pos_FPDiv_1 h1) (pos_FPDiv_2 h2)) (pos_FPDiv_3 h3))

theorem pos_FPAbs_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPAbs expr) (.FPAbs expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPAbs {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPAbs expr) (.FPAbs expr') :=
  (pos_FPAbs_1 h1)

theorem pos_FPMax_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPMax lhs rhs) (.FPMax lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPMax_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPMax lhs' rhs) (.FPMax lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPMax {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPMax lhs rhs) (.FPMax lhs' rhs') :=
  (ref_trans (pos_FPMax_1 h1) (pos_FPMax_2 h2))

theorem pos_FPMin_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPMin lhs rhs) (.FPMin lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPMin_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPMin lhs' rhs) (.FPMin lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPMin {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPMin lhs rhs) (.FPMin lhs' rhs') :=
  (ref_trans (pos_FPMin_1 h1) (pos_FPMin_2 h2))

theorem pos_FPRound_1 {rm rm' : Expr} {expr : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPRound rm expr) (.FPRound rm' expr) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPRound_2 {rm' : Expr} {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPRound rm' expr) (.FPRound rm' expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPRound {rm : Expr} {expr : Expr} {rm' : Expr} {expr' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P expr expr') :
    Ref As O P (.FPRound rm expr) (.FPRound rm' expr') :=
  (ref_trans (pos_FPRound_1 h1) (pos_FPRound_2 h2))

theorem pos_Sqrt_1 {rm rm' : Expr} {expr : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.Sqrt rm expr) (.Sqrt rm' expr) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_Sqrt_2 {rm' : Expr} {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.Sqrt rm' expr) (.Sqrt rm' expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_Sqrt {rm : Expr} {expr : Expr} {rm' : Expr} {expr' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P expr expr') :
    Ref As O P (.Sqrt rm expr) (.Sqrt rm' expr') :=
  (ref_trans (pos_Sqrt_1 h1) (pos_Sqrt_2 h2))

theorem pos_FPCast_1 {exponent : Int} {significand : Int} {rm rm' : Expr} {expr : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPCast exponent significand rm expr) (.FPCast exponent significand rm' expr) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPCast_2 {exponent : Int} {significand : Int} {rm' : Expr} {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPCast exponent significand rm' expr) (.FPCast exponent significand rm' expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPCast {exponent : Int} {significand : Int} {rm : Expr} {expr : Expr} {rm' : Expr} {expr' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P expr expr') :
    Ref As O P (.FPCast exponent significand rm expr) (.FPCast exponent significand rm' expr') :=
  (ref_trans (pos_FPCast_1 h1) (pos_FPCast_2 h2))

theorem pos_FPFromBinary_1 {exponent : Int} {significand : Int} {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPFromBinary exponent significand expr) (.FPFromBinary exponent significand expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPFromBinary {exponent : Int} {significand : Int} {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPFromBinary exponent significand expr) (.FPFromBinary exponent significand expr') :=
  (pos_FPFromBinary_1 h1)

theorem pos_FPToBV_1 {width : Int} {signed : Bool} {rm rm' : Expr} {expr : Expr} (h : Ref As O P rm rm') :
    Ref As O P (.FPToBV width signed rm expr) (.FPToBV width signed rm' expr) := by
  pos_cong h, rm, feval_rmA, lift_feval_rmA

theorem pos_FPToBV_2 {width : Int} {signed : Bool} {rm' : Expr} {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPToBV width signed rm' expr) (.FPToBV width signed rm' expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPToBV {width : Int} {signed : Bool} {rm : Expr} {expr : Expr} {rm' : Expr} {expr' : Expr} (h1 : Ref As O P rm rm') (h2 : Ref As O P expr expr') :
    Ref As O P (.FPToBV width signed rm expr) (.FPToBV width signed rm' expr') :=
  (ref_trans (pos_FPToBV_1 h1) (pos_FPToBV_2 h2))

theorem pos_FPToReal_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPToReal expr) (.FPToReal expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPToReal {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPToReal expr) (.FPToReal expr') :=
  (pos_FPToReal_1 h1)

theorem pos_FPLessThan_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPLessThan lhs rhs) (.FPLessThan lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPLessThan_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPLessThan lhs' rhs) (.FPLessThan lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPLessThan {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPLessThan lhs rhs) (.FPLessThan lhs' rhs') :=
  (ref_trans (pos_FPLessThan_1 h1) (pos_FPLessThan_2 h2))

theorem pos_FPGreaterThan_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPGreaterThan lhs rhs) (.FPGreaterThan lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPGreaterThan_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPGreaterThan lhs' rhs) (.FPGreaterThan lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPGreaterThan {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPGreaterThan lhs rhs) (.FPGreaterThan lhs' rhs') :=
  (ref_trans (pos_FPGreaterThan_1 h1) (pos_FPGreaterThan_2 h2))

theorem pos_FPLessEquals_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPLessEquals lhs rhs) (.FPLessEquals lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPLessEquals_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPLessEquals lhs' rhs) (.FPLessEquals lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPLessEquals {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPLessEquals lhs rhs) (.FPLessEquals lhs' rhs') :=
  (ref_trans (pos_FPLessEquals_1 h1) (pos_FPLessEquals_2 h2))

theorem pos_FPGreaterEquals_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.FPGreaterEquals lhs rhs) (.FPGreaterEquals lhs' rhs) := by
  pos_cong h, lhs, fevalA, lift_fevalA

theorem pos_FPGreaterEquals_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.FPGreaterEquals lhs' rhs) (.FPGreaterEquals lhs' rhs') := by
  pos_cong h, rhs, fevalA, lift_fevalA

theorem cong_FPGreaterEquals {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.FPGreaterEquals lhs rhs) (.FPGreaterEquals lhs' rhs') :=
  (ref_trans (pos_FPGreaterEquals_1 h1) (pos_FPGreaterEquals_2 h2))

theorem pos_FPIsZero_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsZero expr) (.FPIsZero expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsZero {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsZero expr) (.FPIsZero expr') :=
  (pos_FPIsZero_1 h1)

theorem pos_FPIsInfinite_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsInfinite expr) (.FPIsInfinite expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsInfinite {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsInfinite expr) (.FPIsInfinite expr') :=
  (pos_FPIsInfinite_1 h1)

theorem pos_FPIsNaN_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsNaN expr) (.FPIsNaN expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsNaN {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsNaN expr) (.FPIsNaN expr') :=
  (pos_FPIsNaN_1 h1)

theorem pos_FPIsNegative_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsNegative expr) (.FPIsNegative expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsNegative {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsNegative expr) (.FPIsNegative expr') :=
  (pos_FPIsNegative_1 h1)

theorem pos_FPIsPositive_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsPositive expr) (.FPIsPositive expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsPositive {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsPositive expr) (.FPIsPositive expr') :=
  (pos_FPIsPositive_1 h1)

theorem pos_FPIsNormal_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsNormal expr) (.FPIsNormal expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsNormal {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsNormal expr) (.FPIsNormal expr') :=
  (pos_FPIsNormal_1 h1)

theorem pos_FPIsSubnormal_1 {expr expr' : Expr} (h : Ref As O P expr expr') :
    Ref As O P (.FPIsSubnormal expr) (.FPIsSubnormal expr') := by
  pos_cong h, expr, fevalA, lift_fevalA

theorem cong_FPIsSubnormal {expr : Expr} {expr' : Expr} (h1 : Ref As O P expr expr') :
    Ref As O P (.FPIsSubnormal expr) (.FPIsSubnormal expr') :=
  (pos_FPIsSubnormal_1 h1)

theorem pos_TupleSelect_1 {tuple tuple' : Expr} {index : Int} (h : Ref As O P tuple tuple') :
    Ref As O P (.TupleSelect tuple index) (.TupleSelect tuple' index) := by
  pos_cong h, tuple, fevalA, lift_fevalA

theorem cong_TupleSelect {tuple : Expr} {index : Int} {tuple' : Expr} (h1 : Ref As O P tuple tuple') :
    Ref As O P (.TupleSelect tuple index) (.TupleSelect tuple' index) :=
  (pos_TupleSelect_1 h1)

theorem pos_SetAdd_1 {set set' : Expr} {elem : Expr} (h : Ref As O P set set') :
    Ref As O P (.SetAdd set elem) (.SetAdd set' elem) := by
  pos_cong h, set, feval_setA, lift_feval_setA

theorem pos_SetAdd_2 {set' : Expr} {elem elem' : Expr} (h : Ref As O P elem elem') :
    Ref As O P (.SetAdd set' elem) (.SetAdd set' elem') := by
  pos_cong h, elem, fevalA, lift_fevalA

theorem cong_SetAdd {set : Expr} {elem : Expr} {set' : Expr} {elem' : Expr} (h1 : Ref As O P set set') (h2 : Ref As O P elem elem') :
    Ref As O P (.SetAdd set elem) (.SetAdd set' elem') :=
  (ref_trans (pos_SetAdd_1 h1) (pos_SetAdd_2 h2))

theorem pos_ElementOfSet_1 {elem elem' : Expr} {set : Expr} (h : Ref As O P elem elem') :
    Ref As O P (.ElementOfSet elem set) (.ElementOfSet elem' set) := by
  pos_cong h, elem, fevalA, lift_fevalA

theorem pos_ElementOfSet_2 {elem' : Expr} {set set' : Expr} (h : Ref As O P set set') :
    Ref As O P (.ElementOfSet elem' set) (.ElementOfSet elem' set') := by
  pos_cong h, set, feval_setA, lift_feval_setA

theorem cong_ElementOfSet {elem : Expr} {set : Expr} {elem' : Expr} {set' : Expr} (h1 : Ref As O P elem elem') (h2 : Ref As O P set set') :
    Ref As O P (.ElementOfSet elem set) (.ElementOfSet elem' set') :=
  (ref_trans (pos_ElementOfSet_1 h1) (pos_ElementOfSet_2 h2))

theorem pos_SubsetOf_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.SubsetOf lhs rhs) (.SubsetOf lhs' rhs) := by
  pos_cong h, lhs, feval_setA, lift_feval_setA

theorem pos_SubsetOf_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.SubsetOf lhs' rhs) (.SubsetOf lhs' rhs') := by
  pos_cong h, rhs, feval_setA, lift_feval_setA

theorem cong_SubsetOf {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.SubsetOf lhs rhs) (.SubsetOf lhs' rhs') :=
  (ref_trans (pos_SubsetOf_1 h1) (pos_SubsetOf_2 h2))

theorem pos_SetIntersection_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.SetIntersection lhs rhs) (.SetIntersection lhs' rhs) := by
  pos_cong h, lhs, feval_setA, lift_feval_setA

theorem pos_SetIntersection_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.SetIntersection lhs' rhs) (.SetIntersection lhs' rhs') := by
  pos_cong h, rhs, feval_setA, lift_feval_setA

theorem cong_SetIntersection {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.SetIntersection lhs rhs) (.SetIntersection lhs' rhs') :=
  (ref_trans (pos_SetIntersection_1 h1) (pos_SetIntersection_2 h2))

theorem pos_SetUnion_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.SetUnion lhs rhs) (.SetUnion lhs' rhs) := by
  pos_cong h, lhs, feval_setA, lift_feval_setA

theorem pos_SetUnion_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.SetUnion lhs' rhs) (.SetUnion lhs' rhs') := by
  pos_cong h, rhs, feval_setA, lift_feval_setA

theorem cong_SetUnion {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.SetUnion lhs rhs) (.SetUnion lhs' rhs') :=
  (ref_trans (pos_SetUnion_1 h1) (pos_SetUnion_2 h2))

theorem pos_SetDifference_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.SetDifference lhs rhs) (.SetDifference lhs' rhs) := by
  pos_cong h, lhs, feval_setA, lift_feval_setA

theorem pos_SetDifference_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.SetDifference lhs' rhs) (.SetDifference lhs' rhs') := by
  pos_cong h, rhs, feval_setA, lift_feval_setA

theorem cong_SetDifference {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.SetDifference lhs rhs) (.SetDifference lhs' rhs') :=
  (ref_trans (pos_SetDifference_1 h1) (pos_SetDifference_2 h2))

theorem pos_BagAdd_1 {bag bag' : Expr} {elem : Expr} (h : Ref As O P bag bag') :
    Ref As O P (.BagAdd bag elem) (.BagAdd bag' elem) := by
  pos_cong h, bag, feval_bagA, lift_feval_bagA

theorem pos_BagAdd_2 {bag' : Expr} {elem elem' : Expr} (h : Ref As O P elem elem') :
    Ref As O P (.BagAdd bag' elem) (.BagAdd bag' elem') := by
  pos_cong h, elem, fevalA, lift_fevalA

theorem cong_BagAdd {bag : Expr} {elem : Expr} {bag' : Expr} {elem' : Expr} (h1 : Ref As O P bag bag') (h2 : Ref As O P elem elem') :
    Ref As O P (.BagAdd bag elem) (.BagAdd bag' elem') :=
  (ref_trans (pos_BagAdd_1 h1) (pos_BagAdd_2 h2))

theorem pos_MultiplicityInBag_1 {elem elem' : Expr} {bag : Expr} (h : Ref As O P elem elem') :
    Ref As O P (.MultiplicityInBag elem bag) (.MultiplicityInBag elem' bag) := by
  pos_cong h, elem, fevalA, lift_fevalA

theorem pos_MultiplicityInBag_2 {elem' : Expr} {bag bag' : Expr} (h : Ref As O P bag bag') :
    Ref As O P (.MultiplicityInBag elem' bag) (.MultiplicityInBag elem' bag') := by
  pos_cong h, bag, feval_bagA, lift_feval_bagA

theorem cong_MultiplicityInBag {elem : Expr} {bag : Expr} {elem' : Expr} {bag' : Expr} (h1 : Ref As O P elem elem') (h2 : Ref As O P bag bag') :
    Ref As O P (.MultiplicityInBag elem bag) (.MultiplicityInBag elem' bag') :=
  (ref_trans (pos_MultiplicityInBag_1 h1) (pos_MultiplicityInBag_2 h2))

theorem pos_BagIntersection_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BagIntersection lhs rhs) (.BagIntersection lhs' rhs) := by
  pos_cong h, lhs, feval_bagA, lift_feval_bagA

theorem pos_BagIntersection_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BagIntersection lhs' rhs) (.BagIntersection lhs' rhs') := by
  pos_cong h, rhs, feval_bagA, lift_feval_bagA

theorem cong_BagIntersection {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BagIntersection lhs rhs) (.BagIntersection lhs' rhs') :=
  (ref_trans (pos_BagIntersection_1 h1) (pos_BagIntersection_2 h2))

theorem pos_BagUnion_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BagUnion lhs rhs) (.BagUnion lhs' rhs) := by
  pos_cong h, lhs, feval_bagA, lift_feval_bagA

theorem pos_BagUnion_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BagUnion lhs' rhs) (.BagUnion lhs' rhs') := by
  pos_cong h, rhs, feval_bagA, lift_feval_bagA

theorem cong_BagUnion {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BagUnion lhs rhs) (.BagUnion lhs' rhs') :=
  (ref_trans (pos_BagUnion_1 h1) (pos_BagUnion_2 h2))

theorem pos_BagDifference_1 {lhs lhs' : Expr} {rhs : Expr} (h : Ref As O P lhs lhs') :
    Ref As O P (.BagDifference lhs rhs) (.BagDifference lhs' rhs) := by
  pos_cong h, lhs, feval_bagA, lift_feval_bagA

theorem pos_BagDifference_2 {lhs' : Expr} {rhs rhs' : Expr} (h : Ref As O P rhs rhs') :
    Ref As O P (.BagDifference lhs' rhs) (.BagDifference lhs' rhs') := by
  pos_cong h, rhs, feval_bagA, lift_feval_bagA

theorem cong_BagDifference {lhs : Expr} {rhs : Expr} {lhs' : Expr} {rhs' : Expr} (h1 : Ref As O P lhs lhs') (h2 : Ref As O P rhs rhs') :
    Ref As O P (.BagDifference lhs rhs) (.BagDifference lhs' rhs') :=
  (ref_trans (pos_BagDifference_1 h1) (pos_BagDifference_2 h2))

theorem pos_MapApply_1 {map map' : Expr} {key : Expr} (h : Ref As O P map map') :
    Ref As O P (.MapApply map key) (.MapApply map' key) := by
  pos_cong h, map, fevalA, lift_fevalA

theorem pos_MapApply_2 {map' : Expr} {key key' : Expr} (h : Ref As O P key key') :
    Ref As O P (.MapApply map' key) (.MapApply map' key') := by
  pos_cong h, key, fevalA, lift_fevalA

theorem cong_MapApply {map : Expr} {key : Expr} {map' : Expr} {key' : Expr} (h1 : Ref As O P map map') (h2 : Ref As O P key key') :
    Ref As O P (.MapApply map key) (.MapApply map' key') :=
  (ref_trans (pos_MapApply_1 h1) (pos_MapApply_2 h2))

theorem pos_MapUpdated_1 {map map' : Expr} {key : Expr} {value : Expr} (h : Ref As O P map map') :
    Ref As O P (.MapUpdated map key value) (.MapUpdated map' key value) := by
  pos_cong h, map, fevalA, lift_fevalA

theorem pos_MapUpdated_2 {map' : Expr} {key key' : Expr} {value : Expr} (h : Ref As O P key key') :
    Ref As O P (.MapUpdated map' key value) (.MapUpdated map' key' value) := by
  pos_cong h, key, fevalA, lift_fevalA

theorem pos_MapUpdated_3 {map' : Expr} {key' : Expr} {value value' : Expr} (h : Ref As O P value value') :
    Ref As O P (.MapUpdated map' key' value) (.MapUpdated map' key' value') := by
  pos_cong h, value, fevalA, lift_fevalA

theorem cong_MapUpdated {map : Expr} {key : Expr} {value : Expr} {map' : Expr} {key' : Expr} {value' : Expr} (h1 : Ref As O P map map') (h2 : Ref As O P key key') (h3 : Ref As O P value value') :
    Ref As O P (.MapUpdated map key value) (.MapUpdated map' key' value') :=
  (ref_trans (ref_trans (pos_MapUpdated_1 h1) (pos_MapUpdated_2 h2)) (pos_MapUpdated_3 h3))

theorem pos_MapMerge_1 {mask mask' : Expr} {map1 : Expr} {map2 : Expr} (h : Ref As O P mask mask') :
    Ref As O P (.MapMerge mask map1 map2) (.MapMerge mask' map1 map2) := by
  pos_cong h, mask, feval_setA, lift_feval_setA

theorem pos_MapMerge_2 {mask' : Expr} {map1 map1' : Expr} {map2 : Expr} (h : Ref As O P map1 map1') :
    Ref As O P (.MapMerge mask' map1 map2) (.MapMerge mask' map1' map2) := by
  pos_cong h, map1, fevalA, lift_fevalA

theorem pos_MapMerge_3 {mask' : Expr} {map1' : Expr} {map2 map2' : Expr} (h : Ref As O P map2 map2') :
    Ref As O P (.MapMerge mask' map1' map2) (.MapMerge mask' map1' map2') := by
  pos_cong h, map2, fevalA, lift_fevalA

theorem cong_MapMerge {mask : Expr} {map1 : Expr} {map2 : Expr} {mask' : Expr} {map1' : Expr} {map2' : Expr} (h1 : Ref As O P mask mask') (h2 : Ref As O P map1 map1') (h3 : Ref As O P map2 map2') :
    Ref As O P (.MapMerge mask map1 map2) (.MapMerge mask' map1' map2') :=
  (ref_trans (ref_trans (pos_MapMerge_1 h1) (pos_MapMerge_2 h2)) (pos_MapMerge_3 h3))

/-! ## Operations whose operands are evaluated as a list, under a condition, or in another
environment -/

/-- Lists of expressions of which each refines the one at its place in the other. -/
inductive Refs (As : Asm) (O : Oracle) (P : Program) : List Expr → List Expr → Prop where
  | nil : Refs As O P [] []
  | cons {e e' : Expr} {es es' : List Expr} : Ref As O P e e' → Refs As O P es es' →
      Refs As O P (e :: es) (e' :: es')

theorem lift_list {fuel : Int} {env : Env} : ∀ {es es' : List Expr},
    Refs As O P es es' → ∀ {vs : List Value},
      feval_listA As noGraph O P fuel env es = .Ok vs →
        feval_listA As noGraph O P fuel env es' = .Ok vs
  | [], [], .nil, _, hv => hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [feval_listA] at hv ⊢
    split at hv
    · next v hv1 =>
      rw [h fuel env v hv1]
      split at hv
      · next ws hws => rw [lift_list hs hws]; exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem lift_and {fuel : Int} {env : Env} : ∀ {es es' : List Expr},
    Refs As O P es es' → ∀ {v : Value},
      feval_andA As noGraph O P fuel env es = .Ok v →
        feval_andA As noGraph O P fuel env es' = .Ok v
  | [], [], .nil, _, hv => hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [feval_andA] at hv ⊢
    split at hv
    · next b hb =>
      rw [lift_feval_boolA h hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact lift_and hs hv
      · simp only [e] at hv ⊢
        exact hv
    · cases hv
    · cases hv

theorem lift_or {fuel : Int} {env : Env} : ∀ {es es' : List Expr},
    Refs As O P es es' → ∀ {v : Value},
      feval_orA As noGraph O P fuel env es = .Ok v →
        feval_orA As noGraph O P fuel env es' = .Ok v
  | [], [], .nil, _, hv => hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [feval_orA] at hv ⊢
    split at hv
    · next b hb =>
      rw [lift_feval_boolA h hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact hv
      · simp only [e] at hv ⊢
        exact lift_or hs hv
    · cases hv
    · cases hv

theorem cong_And {es es' : List Expr} (h : Refs As O P es es') :
    Ref As O P (.And es) (.And es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  exact lift_and h hv

theorem cong_Or {es es' : List Expr} (h : Refs As O P es es') :
    Ref As O P (.Or es) (.Or es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  exact lift_or h hv

theorem cong_Tuple {es es' : List Expr} (h : Refs As O P es es') :
    Ref As O P (.Tuple es) (.Tuple es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [lift_list h hvs]; exact hv
  · cases hv
  · cases hv

theorem cong_ADT {k : Id} {tps : List Ty} {es es' : List Expr}
    (h : Refs As O P es es') : Ref As O P (.ADT k tps es) (.ADT k tps es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [lift_list h hvs]; exact hv
  · cases hv
  · cases hv

theorem cong_FunctionInvocation {f : Id} {tps : List Ty} {es es' : List Expr}
    (h : Refs As O P es es') :
    Ref As O P (.FunctionInvocation f tps es) (.FunctionInvocation f tps es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [lift_list h hvs]; exact hv
  · cases hv
  · cases hv

theorem cong_UninterpretedCall {f : Id} {tps : List Ty} {es es' : List Expr}
    (h : Refs As O P es es') :
    Ref As O P (.UninterpretedCall f tps es) (.UninterpretedCall f tps es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next vs hvs => rw [lift_list h hvs]; exact hv
  · cases hv
  · cases hv

theorem cong_Application {g g' : Expr} {es es' : List Expr} (h1 : Ref As O P g g')
    (h : Refs As O P es es') :
    Ref As O P (.Application g es) (.Application g' es') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next f hf =>
    rw [h1 fuel env f hf]
    split at hv
    · next vs hvs => rw [lift_list h hvs]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem cong_IfExpr {c c' a a' b b' : Expr} (h1 : Ref As O P c c') (h2 : Ref As O P a a')
    (h3 : Ref As O P b b') : Ref As O P (.IfExpr c a b) (.IfExpr c' a' b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hx =>
    rw [lift_feval_boolA h1 hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hv ⊢
      exact h2 fuel env v hv
    · simp only [e] at hv ⊢
      exact h3 fuel env v hv
  · cases hv
  · cases hv

theorem cong_Assume {p p' b b' : Expr} (h1 : Ref As O P p p') (h2 : Ref As O P b b') :
    Ref As O P (.Assume p b) (.Assume p' b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hx =>
    rw [lift_feval_boolA h1 hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hv ⊢
      exact h2 fuel env v hv
    · simp only [e] at hv
      cases hv
  · cases hv
  · cases hv

theorem cong_Implies {a a' b b' : Expr} (h1 : Ref As O P a a') (h2 : Ref As O P b b') :
    Ref As O P (.Implies a b) (.Implies a' b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hx =>
    rw [lift_feval_boolA h1 hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hv ⊢
      split at hv
      · next y hy => rw [lift_feval_boolA h2 hy]; exact hv
      · cases hv
      · cases hv
    · simp only [e] at hv ⊢
      exact hv
  · cases hv
  · cases hv

theorem cong_Let {x : Id} {a a' b b' : Expr} (h1 : Ref As O P a a') (h2 : Ref As O P b b') :
    Ref As O P (.Let x a b) (.Let x a' b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next w hw => rw [h1 fuel env w hw]; exact h2 _ _ v hv
  · cases hv
  · cases hv

theorem cong_PropAssume {p b b' : Expr} (h2 : Ref As O P b b') :
    Ref As O P (.PropAssume p b) (.PropAssume p b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · exact h2 fuel env v hv
  · cases hv
  · cases hv

/-! ## Sums and products nested to the right -/

theorem plusNest_cons {x : Expr} {l : List Expr} (hl : l ≠ []) :
    Inox.InputPrint.plusNest (x :: l) = .Plus x (Inox.InputPrint.plusNest l) := by
  match l, hl with
  | _ :: _, _ => rfl

theorem timesNest_cons {x : Expr} {l : List Expr} (hl : l ≠ []) :
    Inox.InputPrint.timesNest (x :: l) = .Times x (Inox.InputPrint.timesNest l) := by
  match l, hl with
  | _ :: _, _ => rfl

/-- A sum of two sums nested to the right refines the sum of all their operands nested to the
right, as sums are associative. -/
theorem ref_plusNest : ∀ {l r : List Expr}, l ≠ [] → r ≠ [] →
    Ref As O P (.Plus (Inox.InputPrint.plusNest l) (Inox.InputPrint.plusNest r))
      (Inox.InputPrint.plusNest (l ++ r))
  | [x], r, _, hr => by
    rw [List.singleton_append, plusNest_cons hr]
    exact ref_refl
  | x :: y :: l, r, _, hr => by
    have ih := ref_plusNest (l := y :: l) (r := r) (by simp) hr
    rw [show Inox.InputPrint.plusNest (x :: y :: l) = .Plus x (Inox.InputPrint.plusNest (y :: l)) from rfl,
      List.cons_append, List.cons_append,
      show Inox.InputPrint.plusNest (x :: y :: (l ++ r)) = .Plus x (Inox.InputPrint.plusNest (y :: (l ++ r)))
        from rfl, ← List.cons_append]
    intro fuel env v hv
    obtain ⟨u, z, hu, hz, hv⟩ := Inox.Steps.Assoc.plus_ok.mp hv
    obtain ⟨x', w, hx, hw, hu⟩ := Inox.Steps.Assoc.plus_ok.mp hu
    obtain ⟨t, ht, hv⟩ := (Inox.Steps.Assoc.plus_assoc x' w z v).mp ⟨u, hu, hv⟩
    exact Inox.Steps.Assoc.plus_ok.mpr ⟨x', t, hx,
      ih fuel env t (Inox.Steps.Assoc.plus_ok.mpr ⟨w, z, hw, hz, ht⟩), hv⟩

/-- A product of two products nested to the right refines the product of all their operands
nested to the right, as products are associative. -/
theorem ref_timesNest : ∀ {l r : List Expr}, l ≠ [] → r ≠ [] →
    Ref As O P (.Times (Inox.InputPrint.timesNest l) (Inox.InputPrint.timesNest r))
      (Inox.InputPrint.timesNest (l ++ r))
  | [x], r, _, hr => by
    rw [List.singleton_append, timesNest_cons hr]
    exact ref_refl
  | x :: y :: l, r, _, hr => by
    have ih := ref_timesNest (l := y :: l) (r := r) (by simp) hr
    rw [show Inox.InputPrint.timesNest (x :: y :: l) = .Times x (Inox.InputPrint.timesNest (y :: l)) from rfl,
      List.cons_append, List.cons_append,
      show Inox.InputPrint.timesNest (x :: y :: (l ++ r)) = .Times x (Inox.InputPrint.timesNest (y :: (l ++ r)))
        from rfl, ← List.cons_append]
    intro fuel env v hv
    obtain ⟨u, z, hu, hz, hv⟩ := Inox.Steps.Assoc.times_ok.mp hv
    obtain ⟨x', w, hx, hw, hu⟩ := Inox.Steps.Assoc.times_ok.mp hu
    obtain ⟨t, ht, hv⟩ := (Inox.Steps.Assoc.times_assoc x' w z v).mp ⟨u, hu, hv⟩
    exact Inox.Steps.Assoc.times_ok.mpr ⟨x', t, hx,
      ih fuel env t (Inox.Steps.Assoc.times_ok.mpr ⟨w, z, hw, hz, ht⟩), hv⟩

/-! ## Literals and conversions -/

theorem ref_unsigned_lit {w x : Int} :
    Ref As O P (.BVLiteral false w x) (.BVSignedToUnsigned (.BVLiteral true w x)) := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  exact hv

theorem ref_neg_lit {i : Int} : Ref As O P (.IntegerLiteral i) (.UMinus (.IntegerLiteral (-i))) := by
  intro fuel env v hv
  simp only [fevalA, arith_neg] at hv ⊢
  rw [← hv]
  congr 2
  omega

theorem ref_unsigned_intToBV {w : Int} {a a' : Expr} (h : Ref As O P a a') :
    Ref As O P (.IntToBV w false a) (.BVSignedToUnsigned (.IntToBV w true a')) := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next i hi => rw [lift_feval_intA h hi]; simp only [bv] at hv ⊢; exact hv
  · cases hv
  · cases hv

/-! ## Remainders and moduli -/

/-- The remainder and the modulo of the values of `a` and `b` agree. -/
def RemIsMod (As : Asm) (O : Oracle) (P : Program) (a b : Expr) : Prop :=
  ∀ fuel env x y, fevalA As noGraph O P fuel env a = .Ok x →
    fevalA As noGraph O P fuel env b = .Ok y → arith_rem x y = arith_mod x y

theorem ref_rem_mod {a a' b b' : Expr} (h : RemIsMod As O P a b) (ha : Ref As O P a a')
    (hb : Ref As O P b b') : Ref As O P (.Remainder a b) (.Modulo a' b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hx =>
    split at hv
    · next y hy =>
      simp only [ha fuel env x hx, hb fuel env y hy]
      rw [← h fuel env x y hx hy]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

theorem ref_mod_rem {a a' b b' : Expr} (h : RemIsMod As O P a b) (ha : Ref As O P a a')
    (hb : Ref As O P b b') : Ref As O P (.Modulo a b) (.Remainder a' b') := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next x hx =>
    split at hv
    · next y hy =>
      simp only [ha fuel env x hx, hb fuel env y hy]
      rw [h fuel env x y hx hy]; exact hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- The remainder and the modulo of integers agree, as both are the remainder of the Euclidean
division. -/
theorem rem_mod_int (x y : Int) : arith_rem (.IntV x) (.IntV y) = arith_mod (.IntV x) (.IntV y) := by
  simp [arith_rem, arith_mod]

/-! ## The literals of sets, maps and bags -/

/-- Inserting the values `vs` into a set, one at a time, as `SetAdd` of the expressions of
those values does. -/
theorem fold_setAdd {fuel : Int} {env : Env} : ∀ (es : List Expr) (s : Expr) (T : Ty)
    (acc vs xs : List Value), fevalA As noGraph O P fuel env s = .Ok (.SetV T acc) →
    feval_listA As noGraph O P fuel env es = .Ok vs → set_insert_all O P fuel acc vs = .Ok xs →
    fevalA As noGraph O P fuel env (es.foldl .SetAdd s) = .Ok (.SetV T xs)
  | [], s, T, acc, vs, xs, hs, hl, hi => by
    rw [feval_listA] at hl
    cases hl
    simp only [set_insert_all] at hi
    cases hi
    exact hs
  | e :: es, s, T, acc, vs, xs, hs, hl, hi => by
    rw [feval_listA] at hl
    split at hl
    · next v hv =>
      split at hl
      · next ws hws =>
        cases hl
        rw [set_insert_all] at hi
        split at hi
        · next ys hys =>
          refine fold_setAdd es _ T ys ws xs ?_ hws hi
          simp only [fevalA, feval_setA, hs, hv, set_elems, hys, set_with]
        · cases hi
        · cases hi
      · cases hl
      · cases hl
    · cases hl
    · cases hl

theorem ref_finiteSet {es es' : List Expr} {T : Ty} (h : Refs As O P es es') :
    Ref As O P (.FiniteSet es T) (es'.foldl .SetAdd (.FiniteSet [] T)) := by
  intro fuel env v hv
  simp only [fevalA] at hv
  split at hv
  · next vs hvs =>
    split at hv
    · next xs hxs =>
      cases hv
      refine fold_setAdd es' _ _ [] vs xs ?_ (lift_list h hvs) hxs
      simp only [fevalA, feval_listA, set_insert_all]
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- Pairs of expressions of which each refines the one at its place in the other. -/
inductive RefPairs (As : Asm) (O : Oracle) (P : Program) : List ExprPair → List ExprPair → Prop where
  | nil : RefPairs As O P [] []
  | cons {a a' b b' : Expr} {ps ps' : List ExprPair} : Ref As O P a a' → Ref As O P b b' →
      RefPairs As O P ps ps' → RefPairs As O P (.ExprPair a b :: ps) (.ExprPair a' b' :: ps')

theorem lift_map_entries {fuel : Int} {env : Env} : ∀ {ps ps' : List ExprPair},
    RefPairs As O P ps ps' → ∀ {acc xs : List MapEntry},
      feval_map_entriesA As noGraph O P fuel env acc ps = .Ok xs →
        feval_map_entriesA As noGraph O P fuel env acc ps' = .Ok xs
  | [], [], .nil, _, _, hv => hv
  | _ :: _, _ :: _, .cons ha hb hs, _, _, hv => by
    rw [feval_map_entriesA] at hv ⊢
    split at hv
    · next k hk =>
      rw [ha fuel env k hk]
      split at hv
      · next w hw =>
        rw [hb fuel env w hw]
        split at hv
        · next ys hys => simp only [hys]; exact lift_map_entries hs hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem lift_bag_entries {fuel : Int} {env : Env} : ∀ {ps ps' : List ExprPair},
    RefPairs As O P ps ps' → ∀ {acc xs : List BagEntry},
      feval_bag_entriesA As noGraph O P fuel env acc ps = .Ok xs →
        feval_bag_entriesA As noGraph O P fuel env acc ps' = .Ok xs
  | [], [], .nil, _, _, hv => hv
  | _ :: _, _ :: _, .cons ha hb hs, _, _, hv => by
    rw [feval_bag_entriesA] at hv ⊢
    split at hv
    · next k hk =>
      rw [ha fuel env k hk]
      split at hv
      · next n hn =>
        rw [lift_feval_intA hb hn]
        split at hv
        · next ys hys => simp only [hys]; exact lift_bag_entries hs hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem cong_FiniteBag {ps ps' : List ExprPair} {T : Ty} (h : RefPairs As O P ps ps') :
    Ref As O P (.FiniteBag ps T) (.FiniteBag ps' T) := by
  intro fuel env v hv
  simp only [fevalA] at hv ⊢
  split at hv
  · next xs hxs => rw [lift_bag_entries h hxs]; exact hv
  · cases hv
  · cases hv

/-- The value of updating a map at the pairs `ps`, one at a time, as `MapUpdated` of their
expressions does. -/
theorem fold_mapUpdated {fuel : Int} {env : Env} : ∀ (ps : List ExprPair) (m : Expr) (K V : Ty)
    (acc xs : List MapEntry) (d : Value), fevalA As noGraph O P fuel env m = .Ok (.MapV K V acc d) →
    feval_map_entriesA As noGraph O P fuel env acc ps = .Ok xs →
    fevalA As noGraph O P fuel env (ps.foldl (fun m (p : ExprPair) => match p with
      | .ExprPair a b => .MapUpdated m a b) m) = .Ok (.MapV K V xs d)
  | [], m, K, V, acc, xs, d, hm, hl => by
    rw [feval_map_entriesA] at hl
    cases hl
    exact hm
  | .ExprPair a b :: ps, m, K, V, acc, xs, d, hm, hl => by
    rw [feval_map_entriesA] at hl
    split at hl
    · next k hk =>
      split at hl
      · next w hw =>
        split at hl
        · next ys hys =>
          refine fold_mapUpdated ps _ K V ys xs d ?_ hl
          simp only [fevalA, hm, hk, hw, hys]
        · cases hl
        · cases hl
      · cases hl
      · cases hl
    · cases hl
    · cases hl

theorem ref_finiteMap {ps ps' : List ExprPair} {d d' : Expr} {K V : Ty}
    (h : RefPairs As O P ps ps') (hd : Ref As O P d d') :
    Ref As O P (.FiniteMap ps d K V) (ps'.foldl (fun m (p : ExprPair) => match p with
      | .ExprPair a b => .MapUpdated m a b) (.FiniteMap [] d' K V)) := by
  intro fuel env v hv
  simp only [fevalA] at hv
  split at hv
  · next xs hxs =>
    split at hv
    · next dv hdv =>
      cases hv
      refine fold_mapUpdated ps' _ _ _ [] xs dv ?_ (lift_map_entries h hxs)
      simp only [fevalA, feval_map_entriesA, hd fuel env dv hdv]
    · cases hv
    · cases hv
  · cases hv
  · cases hv

end

/-! ## The conditions and the theorem -/

section
variable (As : Asm) (O : Oracle) (P : Program)
open Inox.InputPrint

/-- `e` is the unions of a bag of several pairs as the reader reads them (`chainFrom`), whose print
the reader reads as the bag of the pairs (`Input.bagChain`), where the unions have the value of that
bag (`InputBagValue.chain_value`): the keys and the values of the pairs have the values of their
read-back forms, and wherever the unions have a value, the keys of the steps, and those that their
conditions compare them with, evaluate to elements on which the equality of the program is an
equivalence `E` with any fuel (`Bags.KeyEq`, `Bags.KeyAll`), and aren't propositions as the reader tells them, the values
evaluate to integers (`StepEval`), and the condition of each step finds a key equal to its own
exactly when one of the later keys is (`ChainOk`). -/
def ChainEval (N : Names) (c : Inox.Input.Ctx) (e : Expr) : Prop :=
  ∃ (T : Ty) (steps : List (List Expr × Expr × Expr)),
    e = InputBagValue.chainFrom (readOps c) (.FiniteBag [] T) steps ∧
    (∃ s x, printExpr N e = some s ∧ Inox.Input.bagChain s = some x) ∧
    RefPairs As O P (steps.map fun s => .ExprPair s.2.1 s.2.2)
      (steps.map (InputBagValue.rbPair N c)) ∧
    O.Sound ∧ ∃ (K : Value → Prop) (E : Value → Value → Bool), Bags.KeyEq O P K E ∧
      Bags.KeyAll O P K E ∧ ∀ fuel env v, fevalA As noGraph O P fuel env e = .Ok v →
        ∃ vals, InputBagValue.Rel2 (InputBagValue.StepEval As noGraph O P fuel env K) steps vals ∧
          InputBagValue.ChainOk E vals

/-- **The unions of a bag have the value of the bag that they read back as** (`ChainEval`). -/
theorem ref_chain {N : Names} {c : Inox.Input.Ctx} {e : Expr} (h : ChainEval As O P N c e) :
    Ref As O P e (readBack N c e) := by
  obtain ⟨T, steps, rfl, ⟨s, x, hp, hch⟩, hr, hO, K, E, hE, hA, hv⟩ := h
  rw [InputBagValue.readBack_chain N c hp hch]
  intro fuel env v he
  obtain ⟨vals, hs, hok⟩ := hv fuel env v he
  rw [InputBagValue.chain_value hO hE hA T hs hok] at he
  exact cong_FiniteBag hr fuel env v he

mutual
/-- The conditions under which the read-back form of an expression refines it. -/
def EvalOk (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : Expr → Prop
  -- the reader reads the condition as a Boolean, not as a proposition
  | .Assume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .Assume (readBack N c p) (readBack N c b) ∧ EvalOk N c p ∧ EvalOk N c b
  | .Variable _ => True
  | .Let _ value body => EvalOk N c value ∧ EvalOk N c body
  | .Application f as => EvalOk N c f ∧ EvalOks N c as
  -- the body of a lambda, which its value holds, reads back as itself
  | .Lambda _ b => readBack N c b = b
  -- the body of a forall, which its value holds, reads back as itself
  | .Forall _ b => readBack N c b = b
  | .UninterpretedCall _ _ as => EvalOks N c as
  | .Error => True
  | .FunctionInvocation _ _ as => EvalOks N c as
  -- the unions of a bag that read back as the bag (`ChainEval`), or a conditional that the reader
  -- reads as such, with its condition as a Boolean, not as a proposition
  | .IfExpr i a b => ChainEval As O P N c (.IfExpr i a b) ∨ (NoChain N (.IfExpr i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .IfExpr (readBack N c i) (readBack N c a) (readBack N c b) ∧
      EvalOk N c i ∧ EvalOk N c a ∧ EvalOk N c b)
  | .CharLiteral _ => True
  | .BVLiteral _ _ _ => True
  | .IntegerLiteral _ => True
  | .FractionLiteral _ _ => True
  | .FPLiteral _ _ _ => True
  | .BooleanLiteral _ => True
  | .StringLiteral _ => True
  | .UnitLiteral => True
  | .RoundNearestTiesToEven => True
  | .RoundNearestTiesToAway => True
  | .RoundTowardPositive => True
  | .RoundTowardNegative => True
  | .RoundTowardZero => True
  | .ADT _ _ as => EvalOks N c as
  | .IsConstructor expr _ => EvalOk N c expr
  | .ADTSelector adt _ => EvalOk N c adt
  -- the reader reads the operands as Booleans or other values, not as propositions
  | .Equals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk N c a ∧ EvalOk N c b
  | .And es => Inox.Input.mkAnd (readBacks N c es) = .And (readBacks N c es) ∧ EvalOks N c es
  | .Or es => Inox.Input.mkOr (readBacks N c es) = .Or (readBacks N c es) ∧ EvalOks N c es
  | .Implies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .Implies (readBack N c a) (readBack N c b) ∧ EvalOk N c a ∧ EvalOk N c b
  | .Not a => Inox.Input.mkNot (readBack N c a) = .Not (readBack N c a) ∧ EvalOk N c a
  | .StringConcat lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .SubString expr start end_ => EvalOk N c expr ∧ EvalOk N c start ∧ EvalOk N c end_
  | .StringLength expr => EvalOk N c expr
  | .Plus a b => EvalOk N c a ∧ EvalOk N c b
  | .Minus lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .UMinus expr => EvalOk N c expr
  | .Times a b => EvalOk N c a ∧ EvalOk N c b
  | .Division lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  -- the remainder of integers, which the reader reads as their modulo, is their modulo
  | .Remainder a b => EvalOk N c a ∧ EvalOk N c b ∧
      (N.ty a = .IntegerType → RemIsMod As O P a b)
  -- the modulo of unsigned bit-vectors, which the reader reads as their remainder, is their
  -- remainder
  | .Modulo a b => EvalOk N c a ∧ EvalOk N c b ∧
      (∀ w, N.ty a = .BVType false w → RemIsMod As O P a b)
  | .LessThan lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .GreaterThan lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .LessEquals lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .GreaterEquals lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVNot expr => EvalOk N c expr
  | .BVAnd lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVOr lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVXor lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVShiftLeft lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVAShiftRight lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVLShiftRight lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .BVNarrowingCast expr _ => EvalOk N c expr
  | .BVWideningCast expr _ => EvalOk N c expr
  | .BVUnsignedToSigned expr => EvalOk N c expr
  | .BVSignedToUnsigned expr => EvalOk N c expr
  | .BVToInt expr => EvalOk N c expr
  | .IntToBV _ _ a => EvalOk N c a
  | .FPEquals lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPAdd rm lhs rhs => EvalOk N c rm ∧ EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPSub rm lhs rhs => EvalOk N c rm ∧ EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPUMinus expr => EvalOk N c expr
  | .FPFMA rm e1 e2 e3 => EvalOk N c rm ∧ EvalOk N c e1 ∧ EvalOk N c e2 ∧ EvalOk N c e3
  | .FPMul rm lhs rhs => EvalOk N c rm ∧ EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPDiv rm lhs rhs => EvalOk N c rm ∧ EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPAbs expr => EvalOk N c expr
  | .FPMax lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPMin lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPRound rm expr => EvalOk N c rm ∧ EvalOk N c expr
  | .Sqrt rm expr => EvalOk N c rm ∧ EvalOk N c expr
  | .FPCast _ _ rm expr => EvalOk N c rm ∧ EvalOk N c expr
  | .FPFromBinary _ _ expr => EvalOk N c expr
  | .FPToBV _ _ rm expr => EvalOk N c rm ∧ EvalOk N c expr
  | .FPToReal expr => EvalOk N c expr
  | .FPLessThan lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPGreaterThan lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPLessEquals lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPGreaterEquals lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FPIsZero expr => EvalOk N c expr
  | .FPIsInfinite expr => EvalOk N c expr
  | .FPIsNaN expr => EvalOk N c expr
  | .FPIsNegative expr => EvalOk N c expr
  | .FPIsPositive expr => EvalOk N c expr
  | .FPIsNormal expr => EvalOk N c expr
  | .FPIsSubnormal expr => EvalOk N c expr
  | .Tuple es => EvalOks N c es
  | .TupleSelect tuple _ => EvalOk N c tuple
  | .FiniteSet es _ => EvalOks N c es
  | .SetAdd set elem => EvalOk N c set ∧ EvalOk N c elem
  | .ElementOfSet elem set => EvalOk N c elem ∧ EvalOk N c set
  | .SubsetOf lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .SetIntersection lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .SetUnion lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .SetDifference lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  -- a bag of one element, which the reader reads of the type of the elements that the context
  -- gives (`bagElemTy`), is of that type
  | .FiniteBag ps t => EvalOkPairs N c ps ∧ (ps.length = 1 → bagElemTy c = t)
  | .BagAdd bag elem => EvalOk N c bag ∧ EvalOk N c elem
  | .MultiplicityInBag elem bag => EvalOk N c elem ∧ EvalOk N c bag
  | .BagIntersection lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  -- the unions of a bag that read back as the bag (`ChainEval`), or a union that the reader reads
  -- as such
  | .BagUnion lhs rhs => ChainEval As O P N c (.BagUnion lhs rhs) ∨
      (NoChain N (.BagUnion lhs rhs) ∧ EvalOk N c lhs ∧ EvalOk N c rhs)
  | .BagDifference lhs rhs => EvalOk N c lhs ∧ EvalOk N c rhs
  | .FiniteMap ps d _ _ => EvalOkPairs N c ps ∧ EvalOk N c d
  | .MapApply map key => EvalOk N c map ∧ EvalOk N c key
  | .MapUpdated map key value => EvalOk N c map ∧ EvalOk N c key ∧ EvalOk N c value
  | .MapMerge mask map1 map2 => EvalOk N c mask ∧ EvalOk N c map1 ∧ EvalOk N c map2
  -- a proposition, which its value holds, reads back as itself
  | .PropAnd es => readBack N c (.PropAnd es) = .PropAnd es
  -- a proposition, which its value holds, reads back as itself
  | .PropOr es => readBack N c (.PropOr es) = .PropOr es
  -- a proposition, which its value holds, reads back as itself
  | .PropImplies a b => readBack N c (.PropImplies a b) = .PropImplies a b
  -- a proposition, which its value holds, reads back as itself
  | .PropNot a => readBack N c (.PropNot a) = .PropNot a
  -- a proposition, which its value holds, reads back as itself
  | .PropEquals a b => readBack N c (.PropEquals a b) = .PropEquals a b
  -- a proposition, which its value holds, reads back as itself
  | .PropIf i a b => readBack N c (.PropIf i a b) = .PropIf i a b
  -- the reader reads the condition as a proposition, which is the one that it is
  | .PropAssume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b) =
      .PropAssume p (readBack N c b) ∧ EvalOk N c b
  -- the reader reads an extensional relation as a Boolean one
  | .ExtEquals _ _ => False
  -- the reader reads an extensional relation as a Boolean one
  | .ExtElementOfSet _ _ => False
  -- the reader reads an extensional relation as a Boolean one
  | .ExtSubsetOf _ _ => False

def EvalOks (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List Expr → Prop
  | [] => True
  | e :: es => EvalOk N c e ∧ EvalOks N c es

def EvalOkPairs (N : Inox.InputPrint.Names) (c : Inox.Input.Ctx) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => EvalOk N c a ∧ EvalOk N c b ∧ EvalOkPairs N c ps
end
end

section
variable {As : Asm} {O : Oracle} {P : Program}
open Inox.InputPrint

theorem readBackPairs_length (N : Names) (c : Inox.Input.Ctx) :
    ∀ ps : List ExprPair, (readBackPairs N c ps).length = ps.length
  | [] => by simp [readBackPairs]
  | .ExprPair _ _ :: ps => by simp [readBackPairs, readBackPairs_length N c ps]

mutual
/-- Wherever an expression has a value, its read-back form has the same value. -/
theorem ref_readBack (N : Names) (c : Inox.Input.Ctx) :
    ∀ (e : Expr), EvalOk As O P N c e → Ref As O P e (readBack N c e)
  | .Assume p b, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_Assume (ref_readBack N c p h.2.1) (ref_readBack N c b h.2.2)
  | .Variable _, _ => by simp only [readBack]; exact ref_refl
  | .Let _ value body, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_Let (ref_readBack N c value h.1) (ref_readBack N c body h.2)
  | .Application f as, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_Application (ref_readBack N c f h.1) (refs_readBacks N c as h.2)
  | .Lambda ps b, h => by
    simp only [EvalOk] at h
    simp only [readBack, h]
    exact ref_refl
  | .Forall ps b, h => by
    simp only [EvalOk] at h
    simp only [readBack, h]
    exact ref_refl
  | .UninterpretedCall f tps as, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_UninterpretedCall (refs_readBacks N c as h)
  | .Error , _ => by simp only [readBack]; exact ref_refl
  | .FunctionInvocation f tps as, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FunctionInvocation (refs_readBacks N c as h)
  | .IfExpr i a b, h => by
    simp only [EvalOk] at h
    rcases h with h | h
    · exact ref_chain As O P h
    · have e : readBack N c (.IfExpr i a b) =
          Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
        flatBag_of_noChain _ h.1
      rw [e, h.2.1]
      exact cong_IfExpr (ref_readBack N c i h.2.2.1) (ref_readBack N c a h.2.2.2.1)
        (ref_readBack N c b h.2.2.2.2)
  | .CharLiteral _, _ => by simp only [readBack]; exact ref_refl
  | .BVLiteral s w x, _ => by
    cases s
    · simp only [readBack, Bool.false_eq_true, ite_false]; exact ref_unsigned_lit
    · simp only [readBack, ite_true]; exact ref_refl
  | .IntegerLiteral i, _ => by
    by_cases hi : 0 ≤ i
    · simp only [readBack, hi, ite_true]; exact ref_refl
    · simp only [readBack, hi, ite_false]; exact ref_neg_lit
  | .FractionLiteral _ _, _ => by simp only [readBack]; exact ref_refl
  | .FPLiteral _ _ _, _ => by simp only [readBack]; exact ref_refl
  | .BooleanLiteral _, _ => by simp only [readBack]; exact ref_refl
  | .StringLiteral cs, _ => by simp only [readBack]; exact ref_refl
  | .UnitLiteral , _ => by simp only [readBack]; exact ref_refl
  | .RoundNearestTiesToEven , _ => by simp only [readBack]; exact ref_refl
  | .RoundNearestTiesToAway , _ => by simp only [readBack]; exact ref_refl
  | .RoundTowardPositive , _ => by simp only [readBack]; exact ref_refl
  | .RoundTowardNegative , _ => by simp only [readBack]; exact ref_refl
  | .RoundTowardZero , _ => by simp only [readBack]; exact ref_refl
  | .ADT f tps as, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_ADT (refs_readBacks N c as h)
  | .IsConstructor expr _, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_IsConstructor (ref_readBack N c expr h)
  | .ADTSelector adt _, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_ADTSelector (ref_readBack N c adt h)
  | .Equals a b, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_Equals (ref_readBack N c a h.2.1) (ref_readBack N c b h.2.2)
  | .And es, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_And (refs_readBacks N c es h.2)
  | .Or es, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_Or (refs_readBacks N c es h.2)
  | .Implies a b, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_Implies (ref_readBack N c a h.2.1) (ref_readBack N c b h.2.2)
  | .Not a, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_Not (ref_readBack N c a h.2)
  | .StringConcat lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_StringConcat (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .SubString expr start end_, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_SubString (ref_readBack N c expr h.1) (ref_readBack N c start h.2.1) (ref_readBack N c end_ h.2.2)
  | .StringLength expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_StringLength (ref_readBack N c expr h)
  | .Plus a b, h => by
    simp only [EvalOk] at h
    have ha := ref_readBack N c a h.1
    have hb := ref_readBack N c b h.2
    simp only [readBack]
    split
    · have e1 : ∀ (x : Expr) (q : Bool), plusNest (if q then plusSpine x else [x]) = x := by
        intro x q; cases q
        · rfl
        · exact plusNest_spine x
      have n1 : ∀ (x : Expr) (q : Bool), (if q then plusSpine x else [x]) ≠ [] := by
        intro x q; cases q
        · simp
        · exact plusSpine_ne_nil x
      refine ref_trans (cong_Plus ?_ ?_) (ref_plusNest (n1 _ _) (n1 _ _))
      · rw [e1]; exact ha
      · rw [e1]; exact hb
    · exact cong_Plus ha hb
  | .Minus lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_Minus (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .UMinus expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_UMinus (ref_readBack N c expr h)
  | .Times a b, h => by
    simp only [EvalOk] at h
    have ha := ref_readBack N c a h.1
    have hb := ref_readBack N c b h.2
    simp only [readBack]
    split
    · have e1 : ∀ (x : Expr) (q : Bool), timesNest (if q then timesSpine x else [x]) = x := by
        intro x q; cases q
        · rfl
        · exact timesNest_spine x
      have n1 : ∀ (x : Expr) (q : Bool), (if q then timesSpine x else [x]) ≠ [] := by
        intro x q; cases q
        · simp
        · exact timesSpine_ne_nil x
      refine ref_trans (cong_Times ?_ ?_) (ref_timesNest (n1 _ _) (n1 _ _))
      · rw [e1]; exact ha
      · rw [e1]; exact hb
    · exact cong_Times ha hb
  | .Division lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_Division (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .Remainder a b, h => by
    simp only [EvalOk] at h
    have ha := ref_readBack N c a h.1
    have hb := ref_readBack N c b h.2.1
    simp only [readBack]
    split
    · next e => exact ref_rem_mod (h.2.2 e) ha hb
    · exact cong_Remainder ha hb
  | .Modulo a b, h => by
    simp only [EvalOk] at h
    have ha := ref_readBack N c a h.1
    have hb := ref_readBack N c b h.2.1
    simp only [readBack]
    split
    · next w e => exact ref_mod_rem (h.2.2 w e) ha hb
    · exact cong_Modulo ha hb
  | .LessThan lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_LessThan (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .GreaterThan lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_GreaterThan (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .LessEquals lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_LessEquals (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .GreaterEquals lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_GreaterEquals (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVNot expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVNot (ref_readBack N c expr h)
  | .BVAnd lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVAnd (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVOr lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVOr (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVXor lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVXor (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVShiftLeft lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVShiftLeft (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVAShiftRight lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVAShiftRight (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVLShiftRight lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVLShiftRight (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BVNarrowingCast expr _, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVNarrowingCast (ref_readBack N c expr h)
  | .BVWideningCast expr _, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVWideningCast (ref_readBack N c expr h)
  | .BVUnsignedToSigned expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVUnsignedToSigned (ref_readBack N c expr h)
  | .BVSignedToUnsigned expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVSignedToUnsigned (ref_readBack N c expr h)
  | .BVToInt expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BVToInt (ref_readBack N c expr h)
  | .IntToBV w s a, h => by
    simp only [EvalOk] at h
    have ha := ref_readBack N c a h
    cases s
    · simp only [readBack, Bool.false_eq_true, ite_false]; exact ref_unsigned_intToBV ha
    · simp only [readBack, ite_true]; exact cong_IntToBV ha
  | .FPEquals lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPEquals (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPAdd rm lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPAdd (ref_readBack N c rm h.1) (ref_readBack N c lhs h.2.1) (ref_readBack N c rhs h.2.2)
  | .FPSub rm lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPSub (ref_readBack N c rm h.1) (ref_readBack N c lhs h.2.1) (ref_readBack N c rhs h.2.2)
  | .FPUMinus expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPUMinus (ref_readBack N c expr h)
  | .FPFMA rm e1 e2 e3, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPFMA (ref_readBack N c rm h.1) (ref_readBack N c e1 h.2.1) (ref_readBack N c e2 h.2.2.1) (ref_readBack N c e3 h.2.2.2)
  | .FPMul rm lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPMul (ref_readBack N c rm h.1) (ref_readBack N c lhs h.2.1) (ref_readBack N c rhs h.2.2)
  | .FPDiv rm lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPDiv (ref_readBack N c rm h.1) (ref_readBack N c lhs h.2.1) (ref_readBack N c rhs h.2.2)
  | .FPAbs expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPAbs (ref_readBack N c expr h)
  | .FPMax lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPMax (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPMin lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPMin (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPRound rm expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPRound (ref_readBack N c rm h.1) (ref_readBack N c expr h.2)
  | .Sqrt rm expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_Sqrt (ref_readBack N c rm h.1) (ref_readBack N c expr h.2)
  | .FPCast _ _ rm expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPCast (ref_readBack N c rm h.1) (ref_readBack N c expr h.2)
  | .FPFromBinary _ _ expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPFromBinary (ref_readBack N c expr h)
  | .FPToBV _ _ rm expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPToBV (ref_readBack N c rm h.1) (ref_readBack N c expr h.2)
  | .FPToReal expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPToReal (ref_readBack N c expr h)
  | .FPLessThan lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPLessThan (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPGreaterThan lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPGreaterThan (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPLessEquals lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPLessEquals (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPGreaterEquals lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPGreaterEquals (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FPIsZero expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsZero (ref_readBack N c expr h)
  | .FPIsInfinite expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsInfinite (ref_readBack N c expr h)
  | .FPIsNaN expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsNaN (ref_readBack N c expr h)
  | .FPIsNegative expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsNegative (ref_readBack N c expr h)
  | .FPIsPositive expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsPositive (ref_readBack N c expr h)
  | .FPIsNormal expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsNormal (ref_readBack N c expr h)
  | .FPIsSubnormal expr, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_FPIsSubnormal (ref_readBack N c expr h)
  | .Tuple es, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_Tuple (refs_readBacks N c es h)
  | .TupleSelect tuple _, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_TupleSelect (ref_readBack N c tuple h)
  | .FiniteSet es t, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact ref_finiteSet (refs_readBacks N c es h)
  | .SetAdd set elem, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_SetAdd (ref_readBack N c set h.1) (ref_readBack N c elem h.2)
  | .ElementOfSet elem set, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_ElementOfSet (ref_readBack N c elem h.1) (ref_readBack N c set h.2)
  | .SubsetOf lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_SubsetOf (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .SetIntersection lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_SetIntersection (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .SetUnion lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_SetUnion (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .SetDifference lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_SetDifference (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FiniteBag ps t, h => by
    simp only [EvalOk] at h
    have hp := refPairs_readBackPairs N c ps h.1
    have hl := readBackPairs_length N c ps
    rcases hq : readBackPairs N c ps with _ | ⟨p, _ | ⟨p2, qs⟩⟩
    · simp only [readBack, hq]; rw [hq] at hp; exact cong_FiniteBag hp
    · have h1 : ps.length = 1 := by rw [← hl, hq]; rfl
      simp only [readBack, hq]
      rw [hq] at hp
      rw [h.2 h1]
      exact cong_FiniteBag hp
    · simp only [readBack, hq]; rw [hq] at hp; exact cong_FiniteBag hp
  | .BagAdd bag elem, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BagAdd (ref_readBack N c bag h.1) (ref_readBack N c elem h.2)
  | .MultiplicityInBag elem bag, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_MultiplicityInBag (ref_readBack N c elem h.1) (ref_readBack N c bag h.2)
  | .BagIntersection lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BagIntersection (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .BagUnion lhs rhs, h => by
    simp only [EvalOk] at h
    rcases h with h | h
    · exact ref_chain As O P h
    · have e : readBack N c (.BagUnion lhs rhs) = .BagUnion (readBack N c lhs) (readBack N c rhs) :=
        flatBag_of_noChain _ h.1
      rw [e]
      exact cong_BagUnion (ref_readBack N c lhs h.2.1) (ref_readBack N c rhs h.2.2)
  | .BagDifference lhs rhs, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_BagDifference (ref_readBack N c lhs h.1) (ref_readBack N c rhs h.2)
  | .FiniteMap ps d k v, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact ref_finiteMap (refPairs_readBackPairs N c ps h.1) (ref_readBack N c d h.2)
  | .MapApply map key, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_MapApply (ref_readBack N c map h.1) (ref_readBack N c key h.2)
  | .MapUpdated map key value, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_MapUpdated (ref_readBack N c map h.1) (ref_readBack N c key h.2.1) (ref_readBack N c value h.2.2)
  | .MapMerge mask map1 map2, h => by
    simp only [EvalOk] at h
    simp only [readBack]
    exact cong_MapMerge (ref_readBack N c mask h.1) (ref_readBack N c map1 h.2.1) (ref_readBack N c map2 h.2.2)
  | .PropAnd es, h => by
    simp only [EvalOk] at h
    rw [h]
    exact ref_refl
  | .PropOr es, h => by
    simp only [EvalOk] at h
    rw [h]
    exact ref_refl
  | .PropImplies a b, h => by
    simp only [EvalOk] at h
    rw [h]
    exact ref_refl
  | .PropNot a, h => by
    simp only [EvalOk] at h
    rw [h]
    exact ref_refl
  | .PropEquals a b, h => by
    simp only [EvalOk] at h
    rw [h]
    exact ref_refl
  | .PropIf i a b, h => by
    simp only [EvalOk] at h
    rw [h]
    exact ref_refl
  | .PropAssume p b, h => by
    simp only [EvalOk] at h
    simp only [readBack, h.1]
    exact cong_PropAssume (ref_readBack N c b h.2)
  | .ExtEquals _ _, h => by simp only [EvalOk] at h
  | .ExtElementOfSet _ _, h => by simp only [EvalOk] at h
  | .ExtSubsetOf _ _, h => by simp only [EvalOk] at h

theorem refs_readBacks (N : Names) (c : Inox.Input.Ctx) :
    ∀ (es : List Expr), EvalOks As O P N c es → Refs As O P es (readBacks N c es)
  | [], _ => by simp only [readBacks]; exact .nil
  | e :: es, h => by
    simp only [EvalOks] at h
    simp only [readBacks]
    exact .cons (ref_readBack N c e h.1) (refs_readBacks N c es h.2)

theorem refPairs_readBackPairs (N : Names) (c : Inox.Input.Ctx) :
    ∀ (ps : List ExprPair), EvalOkPairs As O P N c ps → RefPairs As O P ps (readBackPairs N c ps)
  | [], _ => by simp only [readBackPairs]; exact .nil
  | .ExprPair a b :: ps, h => by
    simp only [EvalOkPairs] at h
    simp only [readBackPairs]
    exact .cons (ref_readBack N c a h.1) (ref_readBack N c b h.2.1)
      (refPairs_readBackPairs N c ps h.2.2)
end
end

/-! ## The truth of propositions -/

section
variable {As : Asm} {O : Oracle} {P : Program}

/-- `a'` refines `a` as a proposition: wherever `a` holds or fails, `a'` does too, with the same
fuel. -/
def TRef (As : Asm) (O : Oracle) (P : Program) (a a' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (b : Bool),
    ftruthA As noGraph O P fuel env a = .Ok b → ftruthA As noGraph O P fuel env a' = .Ok b

/-- Lists of propositions of which each refines the one at its place in the other. -/
inductive TRefs (As : Asm) (O : Oracle) (P : Program) : List Expr → List Expr → Prop where
  | nil : TRefs As O P [] []
  | cons {e e' : Expr} {es es' : List Expr} : TRef As O P e e' → TRefs As O P es es' →
      TRefs As O P (e :: es) (e' :: es')

/-- The expressions whose truth isn't that of their value. -/
def truthForm : Expr → Bool
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | _ => false

/-- The truth of an expression that isn't a proposition of its own: that of its value. -/
noncomputable def leafTruth (As : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) :
    Result Bool :=
  match fevalA As noGraph O P fuel env e with
  | Result.Ok (Value.BoolV b) => Result.Ok b
  | Result.Ok (Value.PropV t penv) =>
    if _h : fuel ≤ (0 : Int) then Result.OutOfFuel
    else if Inox.FMono.propForm t then ftruthA As noGraph O P (fuel - (1 : Int)) penv t
    else Result.Stuck
  | Result.Ok _ => Result.Stuck
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel

theorem ftruth_leaf {fuel : Int} {env : Env} :
    ∀ (e : Expr), truthForm e = false →
      ftruthA As noGraph O P fuel env e = leafTruth As O P fuel env e := by
  intro e he
  cases e <;> simp only [truthForm, Bool.true_eq_false] at he <;> (rw [ftruthA.eq_def]; rfl)

theorem tref_leaf {e e' : Expr} (he : truthForm e = false) (he' : truthForm e' = false)
    (h : Ref As O P e e') : TRef As O P e e' := by
  intro fuel env b hb
  rw [ftruth_leaf e he] at hb
  rw [ftruth_leaf e' he']
  unfold leafTruth at hb ⊢
  rcases hv : fevalA As noGraph O P fuel env e with v | _ | _
  · rw [hv] at hb; rw [h fuel env v hv]; exact hb
  · rw [hv] at hb; cases hb
  · rw [hv] at hb; cases hb

theorem lift_all {fuel : Int} {env : Env} : ∀ {es es' : List Expr},
    TRefs As O P es es' → ∀ {b : Bool},
      ftruth_allA As noGraph O P fuel env es = .Ok b →
        ftruth_allA As noGraph O P fuel env es' = .Ok b
  | [], [], .nil, _, hv => hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_allA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h fuel env b hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact lift_all hs hv
      · simp only [e] at hv ⊢
        exact hv
    · cases hv
    · cases hv

theorem lift_any {fuel : Int} {env : Env} : ∀ {es es' : List Expr},
    TRefs As O P es es' → ∀ {b : Bool},
      ftruth_anyA As noGraph O P fuel env es = .Ok b →
        ftruth_anyA As noGraph O P fuel env es' = .Ok b
  | [], [], .nil, _, hv => hv
  | _ :: _, _ :: _, .cons h hs, _, hv => by
    rw [ftruth_anyA] at hv ⊢
    split at hv
    · next b hb =>
      rw [h fuel env b hb]
      by_cases e : b = true
      · subst e
        simp only [dite_true] at hv ⊢
        exact hv
      · simp only [e] at hv ⊢
        exact lift_any hs hv
    · cases hv
    · cases hv

theorem tcong_PropAnd {es es' : List Expr} (h : TRefs As O P es es') :
    TRef As O P (.PropAnd es) (.PropAnd es') := by
  intro fuel env b hb
  rw [ftruthA] at hb ⊢
  exact lift_all h hb

theorem tcong_PropOr {es es' : List Expr} (h : TRefs As O P es es') :
    TRef As O P (.PropOr es) (.PropOr es') := by
  intro fuel env b hb
  rw [ftruthA] at hb ⊢
  exact lift_any h hb

theorem tcong_PropNot {a a' : Expr} (h : TRef As O P a a') :
    TRef As O P (.PropNot a) (.PropNot a') := by
  intro fuel env b hb
  rw [ftruthA] at hb ⊢
  split at hb
  · next x hx => rw [h fuel env x hx]; exact hb
  · cases hb
  · cases hb

theorem tcong_PropImplies {a a' b b' : Expr} (h1 : TRef As O P a a') (h2 : TRef As O P b b') :
    TRef As O P (.PropImplies a b) (.PropImplies a' b') := by
  intro fuel env r hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 fuel env x hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h2 fuel env r hr
    · simp only [e] at hr ⊢
      exact hr
  · cases hr
  · cases hr

theorem tcong_PropEquals {a a' b b' : Expr} (h1 : TRef As O P a a') (h2 : TRef As O P b b') :
    TRef As O P (.PropEquals a b) (.PropEquals a' b') := by
  intro fuel env r hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h1 fuel env x hx]
    split at hr
    · next y hy => simp only [h2 fuel env y hy]; exact hr
    · cases hr
    · cases hr
  · cases hr
  · cases hr

theorem tcong_PropIf {i i' a a' b b' : Expr} (h0 : TRef As O P i i') (h1 : TRef As O P a a')
    (h2 : TRef As O P b b') : TRef As O P (.PropIf i a b) (.PropIf i' a' b') := by
  intro fuel env r hr
  rw [ftruthA] at hr ⊢
  split at hr
  · next x hx =>
    rw [h0 fuel env x hx]
    by_cases e : x = true
    · subst e
      simp only [dite_true] at hr ⊢
      exact h1 fuel env r hr
    · simp only [e] at hr ⊢
      exact h2 fuel env r hr
  · cases hr
  · cases hr
end

/-- Wherever the operands `a` and `b` have values, `value_eq` compares them as their extensional
equality does (`Quotient.value_eq_ext_equal`: values of a shape, without functions, where no sort
has an equality of its own). -/
def ExtAgree (As : Asm) (O : Oracle) (P : Program) (a b : Expr) : Prop :=
  ∀ fuel env va vb, fevalA As noGraph O P fuel env a = .Ok va →
    fevalA As noGraph O P fuel env b = .Ok vb → O.value_eq P fuel va vb = .Ok (O.ext_equal P va vb)

/-- Wherever the element `e` and the set `t` have values, membership by `value_eq` is extensional
membership (`Quotient.set_contains_ext`). -/
def ExtMemAgree (As : Asm) (O : Oracle) (P : Program) (e t : Expr) : Prop :=
  ∀ fuel env v b xs, fevalA As noGraph O P fuel env e = .Ok v →
    fevalA As noGraph O P fuel env t = .Ok (.SetV b xs) →
      O.set_contains P fuel xs v = .Ok (ext_member O P xs v)

/-- Wherever the sets `a` and `b` have values, inclusion by `value_eq` is extensional inclusion
(`Quotient.subset_ext`). -/
def ExtSubAgree (As : Asm) (O : Oracle) (P : Program) (a b : Expr) : Prop :=
  ∀ fuel env b1 xs b2 ys, fevalA As noGraph O P fuel env a = .Ok (.SetV b1 xs) →
    fevalA As noGraph O P fuel env b = .Ok (.SetV b2 ys) →
      O.subset P fuel xs ys = .Ok (ext_subset O P xs ys)

/-- Operands whose values are of one shape, where no sort has an equality of its own, agree. -/
theorem extAgree_of_shapes {As : Asm} {O : Oracle} {P : Program}
    {F : Id → List Ty → Option (List Inox.Quotient.Shape)} {Rep : Id → List Ty → Value → Prop}
    (hO : O.Sound) (hL : Inox.Quotient.Laws O P Rep) (hEq : ∀ c, sort_equality P c = none)
    {a b : Expr} (hs : ∀ fuel env va vb, fevalA As noGraph O P fuel env a = .Ok va →
      fevalA As noGraph O P fuel env b = .Ok vb →
        ∃ T, Inox.Quotient.HasS O P F Rep T va ∧ Inox.Quotient.HasS O P F Rep T vb) :
    ExtAgree As O P a b := fun fuel env va vb ha hb => by
  obtain ⟨T, h1, h2⟩ := hs fuel env va vb ha hb
  exact Inox.Quotient.value_eq_ext_equal hO hL hEq h1 h2 fuel

/-- An element and a set whose elements are of one shape, where no sort has an equality of its
own, agree. -/
theorem extMemAgree_of_shapes {As : Asm} {O : Oracle} {P : Program}
    {F : Id → List Ty → Option (List Inox.Quotient.Shape)} {Rep : Id → List Ty → Value → Prop}
    (hO : O.Sound) (hL : Inox.Quotient.Laws O P Rep) (hEq : ∀ c, sort_equality P c = none)
    {e t : Expr} (hs : ∀ fuel env v b xs, fevalA As noGraph O P fuel env e = .Ok v →
      fevalA As noGraph O P fuel env t = .Ok (.SetV b xs) →
        ∃ T, Inox.Quotient.HasS O P F Rep T v ∧ ∀ x ∈ xs, Inox.Quotient.HasS O P F Rep T x) :
    ExtMemAgree As O P e t := fun fuel env v b xs he ht => by
  obtain ⟨T, hv, hx⟩ := hs fuel env v b xs he ht
  refine Inox.Quotient.set_contains_ext hO.toSoundRest xs fun x hx' => ?_
  rw [Inox.Quotient.value_eq_ext_equal hO hL hEq (hx x hx') hv fuel,
    Inox.Quotient.ext_equal_symm hO hL (hx x hx') hv]

/-- Sets whose elements are of one shape, where no sort has an equality of its own, agree. -/
theorem extSubAgree_of_shapes {As : Asm} {O : Oracle} {P : Program}
    {F : Id → List Ty → Option (List Inox.Quotient.Shape)} {Rep : Id → List Ty → Value → Prop}
    (hO : O.Sound) (hL : Inox.Quotient.Laws O P Rep) (hEq : ∀ c, sort_equality P c = none)
    {a b : Expr} (hs : ∀ fuel env b1 xs b2 ys, fevalA As noGraph O P fuel env a = .Ok (.SetV b1 xs) →
      fevalA As noGraph O P fuel env b = .Ok (.SetV b2 ys) →
        ∃ T, (∀ x ∈ xs, Inox.Quotient.HasS O P F Rep T x) ∧ ∀ y ∈ ys, Inox.Quotient.HasS O P F Rep T y) :
    ExtSubAgree As O P a b := fun fuel env b1 xs b2 ys ha hb => by
  obtain ⟨T, hx, hy⟩ := hs fuel env b1 xs b2 ys ha hb
  refine Inox.Quotient.subset_ext hO.toSoundRest xs fun x hx' y hy' => ?_
  rw [Inox.Quotient.value_eq_ext_equal hO hL hEq (hy y hy') (hx x hx') fuel,
    Inox.Quotient.ext_equal_symm hO hL (hy y hy') (hx x hx')]

section
variable (As : Asm) (O : Oracle) (P : Program)
open Inox.InputPrint

mutual
/-- The conditions under which the read-back form of a proposition refines it. -/
def TruthOk (N : Names) (c : Inox.Input.Ctx) : Expr → Prop
  -- the body of a quantifier, which its truth reads, reads back as itself
  | .Forall _ b => readBack N c b = b
  -- the reader reads a connective of propositions as one of propositions
  | .PropAnd es => Inox.Input.mkAnd (readBacks N c es) = .PropAnd (readBacks N c es) ∧ TruthOks N c es
  | .PropOr es => Inox.Input.mkOr (readBacks N c es) = .PropOr (readBacks N c es) ∧ TruthOks N c es
  | .PropImplies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b) =
      .PropImplies (readBack N c a) (readBack N c b) ∧ TruthOk N c a ∧ TruthOk N c b
  | .PropNot a => Inox.Input.mkNot (readBack N c a) = .PropNot (readBack N c a) ∧ TruthOk N c a
  | .PropEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .PropEquals (readBack N c a) (readBack N c b) ∧ TruthOk N c a ∧ TruthOk N c b
  | .PropIf i a b => NoChain N (.PropIf i a b) ∧
      Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) =
        .PropIf (readBack N c i) (readBack N c a) (readBack N c b) ∧
      TruthOk N c i ∧ TruthOk N c a ∧ TruthOk N c b
  -- the reader reads an extensional equality as a Boolean one, which is the same where
  -- `value_eq` agrees with it (`ExtAgree`)
  | .ExtEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b) =
      .Equals (readBack N c a) (readBack N c b) ∧ EvalOk As O P N c a ∧ EvalOk As O P N c b ∧
      ExtAgree As O P a b
  | .ExtElementOfSet e t => EvalOk As O P N c e ∧ EvalOk As O P N c t ∧ ExtMemAgree As O P e t
  | .ExtSubsetOf a b => EvalOk As O P N c a ∧ EvalOk As O P N c b ∧ ExtSubAgree As O P a b
  | e => EvalOk As O P N c e

def TruthOks (N : Names) (c : Inox.Input.Ctx) : List Expr → Prop
  | [] => True
  | e :: es => TruthOk N c e ∧ TruthOks N c es
end
end

section
variable {As : Asm} {O : Oracle} {P : Program}
open Inox.InputPrint

theorem foldl_setAdd_truth : ∀ (es : List Expr) (s : Expr), truthForm s = false →
    truthForm (es.foldl .SetAdd s) = false
  | [], _, h => h
  | _ :: es, _, _ => foldl_setAdd_truth es _ rfl

theorem foldl_mapUpdated_truth : ∀ (ps : List ExprPair) (m : Expr), truthForm m = false →
    truthForm (ps.foldl (fun m (p : ExprPair) => match p with
      | .ExprPair a b => .MapUpdated m a b) m) = false
  | [], _, h => h
  | .ExprPair _ _ :: ps, _, _ => foldl_mapUpdated_truth ps _ rfl

theorem plusNest_truth {l r : List Expr} (hl : l ≠ []) (hr : r ≠ []) :
    truthForm (plusNest (l ++ r)) = false := by
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.cons_append, plusNest_cons (by simp [hr])]
  rfl

theorem timesNest_truth {l r : List Expr} (hl : l ≠ []) (hr : r ≠ []) :
    truthForm (timesNest (l ++ r)) = false := by
  obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.cons_append, timesNest_cons (by simp [hr])]
  rfl

theorem spine_ne {sp : Expr → List Expr} (hs : ∀ x, sp x ≠ []) (x : Expr) (q : Bool) :
    (if q then sp x else [x]) ≠ [] := by
  cases q
  · simp
  · exact hs x

/-- The read-back form of an expression that isn't a proposition of its own isn't one either. -/
theorem notTruth_readBack (N : Names) (c : Inox.Input.Ctx) (e : Expr) (h : EvalOk As O P N c e)
    (he : truthForm e = false) : truthForm (readBack N c e) = false := by
  cases e <;> simp only [truthForm, Bool.true_eq_false] at he
  all_goals try first
    | (simp only [EvalOk] at h; simp only [readBack, h.1]; rfl)
    | (simp only [readBack]; rfl)
    | (simp only [readBack]; split <;> rfl)
  case IfExpr i a b =>
    simp only [EvalOk] at h
    rcases h with ⟨T, steps, he, ⟨s, x, hp, hch⟩, -⟩ | h
    · rw [he] at hp ⊢
      rw [InputBagValue.readBack_chain N c hp hch]
      rfl
    · have e : readBack N c (.IfExpr i a b) =
          Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
        flatBag_of_noChain _ h.1
      rw [e, h.2.1]
      rfl
  case BagUnion a b =>
    simp only [EvalOk] at h
    rcases h with ⟨T, steps, he, ⟨s, x, hp, hch⟩, -⟩ | h
    · rw [he] at hp ⊢
      rw [InputBagValue.readBack_chain N c hp hch]
      rfl
    · have e : readBack N c (.BagUnion a b) = .BagUnion (readBack N c a) (readBack N c b) :=
        flatBag_of_noChain _ h.1
      rw [e]
      rfl
  case Plus a b =>
    simp only [readBack]
    split
    · exact plusNest_truth (spine_ne plusSpine_ne_nil _ _) (spine_ne plusSpine_ne_nil _ _)
    · rfl
  case Times a b =>
    simp only [readBack]
    split
    · exact timesNest_truth (spine_ne timesSpine_ne_nil _ _) (spine_ne timesSpine_ne_nil _ _)
    · rfl
  case FiniteSet es t => simp only [readBack]; exact foldl_setAdd_truth _ _ rfl
  case FiniteMap ps d k v => simp only [readBack]; exact foldl_mapUpdated_truth _ _ rfl

mutual
/-- Wherever a proposition holds or fails, its read-back form does the same. -/
theorem tref_readBack (N : Names) (c : Inox.Input.Ctx) :
    ∀ (e : Expr), TruthOk As O P N c e → TRef As O P e (readBack N c e)
  | .Forall ps b, h => by
    simp only [TruthOk] at h
    simp only [readBack, h]
    exact fun _ _ _ hb => hb
  | .PropAnd es, h => by
    simp only [TruthOk] at h
    simp only [readBack, h.1]
    exact tcong_PropAnd (trefs_readBacks N c es h.2)
  | .PropOr es, h => by
    simp only [TruthOk] at h
    simp only [readBack, h.1]
    exact tcong_PropOr (trefs_readBacks N c es h.2)
  | .PropImplies a b, h => by
    simp only [TruthOk] at h
    simp only [readBack, h.1]
    exact tcong_PropImplies (tref_readBack N c a h.2.1) (tref_readBack N c b h.2.2)
  | .PropNot a, h => by
    simp only [TruthOk] at h
    simp only [readBack, h.1]
    exact tcong_PropNot (tref_readBack N c a h.2)
  | .PropEquals a b, h => by
    simp only [TruthOk] at h
    simp only [readBack, h.1]
    exact tcong_PropEquals (tref_readBack N c a h.2.1) (tref_readBack N c b h.2.2)
  | .PropIf i a b, h => by
    simp only [TruthOk] at h
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    exact tcong_PropIf (tref_readBack N c i h.2.2.1) (tref_readBack N c a h.2.2.2.1)
      (tref_readBack N c b h.2.2.2.2)
  | .ExtEquals a b, h => by
    simp only [TruthOk] at h
    obtain ⟨hm, ha, hb, hag⟩ := h
    simp only [readBack, hm]
    intro fuel env r hr
    rw [ftruthA] at hr
    rcases hva : fevalA As noGraph O P fuel env a with va | _ | _ <;> simp only [hva] at hr <;>
      try cases hr
    rcases hvb : fevalA As noGraph O P fuel env b with vb | _ | _ <;> simp only [hvb] at hr <;>
      try cases hr
    split at hr
    · cases hr
      rw [ftruth_leaf _ rfl]
      unfold leafTruth
      rw [fevalA, ref_readBack N c a ha fuel env va hva, ref_readBack N c b hb fuel env vb hvb]
      simp only [hag fuel env va vb hva hvb]
    · cases hr
  | .ExtElementOfSet e t, h => by
    simp only [TruthOk] at h
    obtain ⟨he, ht, hag⟩ := h
    simp only [readBack]
    intro fuel env r hr
    rw [ftruthA] at hr
    rcases hv : fevalA As noGraph O P fuel env e with v | _ | _ <;> simp only [hv] at hr <;>
      try cases hr
    rcases hs : fevalA As noGraph O P fuel env t with u | _ | _ <;> simp only [hs] at hr <;>
      try cases hr
    cases u <;> simp only at hr <;> try cases hr
    rename_i b xs
    split at hr
    · cases hr
      rw [ftruth_leaf _ rfl]
      unfold leafTruth
      rw [fevalA, ref_readBack N c e he fuel env v hv, feval_setA,
        ref_readBack N c t ht fuel env _ hs]
      simp only [set_elems, hag fuel env v b xs hv hs]
    · cases hr
  | .ExtSubsetOf a b, h => by
    simp only [TruthOk] at h
    obtain ⟨ha, hb, hag⟩ := h
    simp only [readBack]
    intro fuel env r hr
    rw [ftruthA] at hr
    rcases hva : fevalA As noGraph O P fuel env a with u | _ | _ <;> simp only [hva] at hr <;>
      try cases hr
    cases u <;> simp only at hr <;> try cases hr
    rename_i b1 xs
    rcases hvb : fevalA As noGraph O P fuel env b with w | _ | _ <;> simp only [hvb] at hr <;>
      try cases hr
    cases w <;> simp only at hr <;> try cases hr
    rename_i b2 ys
    split at hr
    · cases hr
      rw [ftruth_leaf _ rfl]
      unfold leafTruth
      rw [fevalA, feval_setA, ref_readBack N c a ha fuel env _ hva, feval_setA,
        ref_readBack N c b hb fuel env _ hvb]
      simp only [set_elems, hag fuel env b1 xs b2 ys hva hvb]
    · cases hr
  | .Assume _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Variable _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Let _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Application _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Lambda _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .UninterpretedCall _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Error , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FunctionInvocation _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .IfExpr _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .CharLiteral _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVLiteral _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .IntegerLiteral _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FractionLiteral _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPLiteral _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BooleanLiteral _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .StringLiteral _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .UnitLiteral , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .RoundNearestTiesToEven , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .RoundNearestTiesToAway , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .RoundTowardPositive , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .RoundTowardNegative , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .RoundTowardZero , h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .ADT _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .IsConstructor _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .ADTSelector _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Equals _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .And _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Or _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Implies _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Not _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .StringConcat _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .SubString _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .StringLength _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Plus _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Minus _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .UMinus _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Times _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Division _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Remainder _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Modulo _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .LessThan _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .GreaterThan _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .LessEquals _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .GreaterEquals _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVNot _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVAnd _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVOr _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVXor _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVShiftLeft _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVAShiftRight _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVLShiftRight _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVNarrowingCast _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVWideningCast _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVUnsignedToSigned _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVSignedToUnsigned _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BVToInt _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .IntToBV _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPEquals _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPAdd _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPSub _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPUMinus _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPFMA _ _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPMul _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPDiv _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPAbs _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPMax _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPMin _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPRound _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Sqrt _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPCast _ _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPFromBinary _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPToBV _ _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPToReal _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPLessThan _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPGreaterThan _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPLessEquals _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPGreaterEquals _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsZero _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsInfinite _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsNaN _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsNegative _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsPositive _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsNormal _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FPIsSubnormal _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .Tuple _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .TupleSelect _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FiniteSet _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .SetAdd _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .ElementOfSet _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .SubsetOf _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .SetIntersection _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .SetUnion _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .SetDifference _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FiniteBag _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BagAdd _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .MultiplicityInBag _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BagIntersection _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BagUnion _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .BagDifference _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .FiniteMap _ _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .MapApply _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .MapUpdated _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .MapMerge _ _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)
  | .PropAssume _ _, h => tref_leaf rfl (notTruth_readBack N c _ h rfl) (ref_readBack N c _ h)

theorem trefs_readBacks (N : Names) (c : Inox.Input.Ctx) :
    ∀ (es : List Expr), TruthOks As O P N c es → TRefs As O P es (readBacks N c es)
  | [], _ => by simp only [readBacks]; exact .nil
  | e :: es, h => by
    simp only [TruthOks] at h
    simp only [readBacks]
    exact .cons (tref_readBack N c e h.1) (trefs_readBacks N c es h.2)
end
end

section
variable {As : Asm} {O : Oracle} {P : Program}
open Inox.InputPrint

/-- The read-back form of an expression has a value equivalent (`equiv_value`) to that of the
expression, wherever the expression has one: the same value. -/
theorem readBack_equiv (N : Names) (c : Inox.Input.Ctx) {e : Expr} (h : EvalOk As O P N c e)
    {fuel : Int} {env : Env} {v : Value} (hv : fevalA As noGraph O P fuel env e = .Ok v) :
    ∃ w, fevalA As noGraph O P fuel env (readBack N c e) = .Ok w ∧ equiv_value v w = true :=
  ⟨v, ref_readBack N c e h fuel env v hv, Inox.Equivalent.eqv_refl v⟩

/-- A constraint that holds has a read-back form that holds. -/
theorem readBack_holds (N : Names) (c : Inox.Input.Ctx) {e : Expr} (h : TruthOk As O P N c e)
    {fuel : Int} {env : Env} (hv : ftruthA As noGraph O P fuel env e = .Ok true) :
    ftruthA As noGraph O P fuel env (readBack N c e) = .Ok true :=
  tref_readBack N c e h fuel env true hv
end

end Inox.InputEval
