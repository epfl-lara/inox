/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bits
public import Inox.Bridge.Binders
public import Inox.Extend
public import Inox.Lowered.Eval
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
# Terms with the units that Logos reads

Logos reads a product `(* a b)` of an answer as `(* a (* b 1))`, and sums and the operations on
bit-vectors alike, each with its unit. `unitT` gives a term these units, so that it is the term that
Logos reads where Inox prints the operation. Its value stays (`eval_unitT`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Extend
open Inox.Bridge
open Inox.Lowered

/-- The operations whose unit Logos adds. -/
inductive UnitOp
  | plus
  | mult
  | bvadd
  | bvmul
  | bvand
  | bvor
  | bvxor
  deriving DecidableEq

namespace UnitOp

/-- The operation, on terms. -/
def mk : UnitOp → SmtTerm → SmtTerm → SmtTerm
  | .plus => .plus
  | .mult => .mult
  | .bvadd => .bvadd
  | .bvmul => .bvmul
  | .bvand => .bvand
  | .bvor => .bvor
  | .bvxor => .bvxor

/-- Whether the term is the operation on two terms. -/
def isHead : UnitOp → SmtTerm → Bool
  | .plus, .plus _ _ => true
  | .mult, .mult _ _ => true
  | .bvadd, .bvadd _ _ => true
  | .bvmul, .bvmul _ _ => true
  | .bvand, .bvand _ _ => true
  | .bvor, .bvor _ _ => true
  | .bvxor, .bvxor _ _ => true
  | _, _ => false

/-- The unit of the operation on terms of the type. -/
def unit : UnitOp → SmtType → Option SmtTerm
  | .plus, .Int => some (.Numeral 0)
  | .plus, .Real => some (.Rational 0)
  | .mult, .Int => some (.Numeral 1)
  | .mult, .Real => some (.Rational 1)
  | .bvadd, .BitVec (w + 1) | .bvor, .BitVec (w + 1) | .bvxor, .BitVec (w + 1) =>
    some (.Binary ((w + 1 : Nat) : Int) 0)
  | .bvmul, .BitVec (w + 1) => some (.Binary ((w + 1 : Nat) : Int) 1)
  | .bvand, .BitVec (w + 1) => some (.Binary ((w + 1 : Nat) : Int) (2 ^ (w + 1) - 1))
  | _, _ => none

/-- The operation on `a` and `b`, which its unit ends. -/
def ends (o : UnitOp) (a b : SmtTerm) : SmtTerm :=
  if o.isHead b then o.mk a b else
  match o.unit (__smtx_typeof b) with
  | some u => o.mk a (o.mk b u)
  | none => o.mk a b

end UnitOp

/-- The term with the units that Logos adds to its sums, its products and its operations on
bit-vectors. -/
def unitT : SmtTerm → SmtTerm
  | .plus a b => UnitOp.plus.ends (unitT a) (unitT b)
  | .mult a b => UnitOp.mult.ends (unitT a) (unitT b)
  | .bvadd a b => UnitOp.bvadd.ends (unitT a) (unitT b)
  | .bvmul a b => UnitOp.bvmul.ends (unitT a) (unitT b)
  | .bvand a b => UnitOp.bvand.ends (unitT a) (unitT b)
  | .bvor a b => UnitOp.bvor.ends (unitT a) (unitT b)
  | .bvxor a b => UnitOp.bvxor.ends (unitT a) (unitT b)
  | .neg a b => .neg (unitT a) (unitT b)
  | .uneg a => .uneg (unitT a)
  | .lt a b => .lt (unitT a) (unitT b)
  | .leq a b => .leq (unitT a) (unitT b)
  | .gt a b => .gt (unitT a) (unitT b)
  | .geq a b => .geq (unitT a) (unitT b)
  | .eq a b => .eq (unitT a) (unitT b)
  | .not a => .not (unitT a)
  | .and a b => .and (unitT a) (unitT b)
  | .or a b => .or (unitT a) (unitT b)
  | .imp a b => .imp (unitT a) (unitT b)
  | .ite a b c => .ite (unitT a) (unitT b) (unitT c)
  | .bvneg a => .bvneg (unitT a)
  | .bvnot a => .bvnot (unitT a)
  | .bvsub a b => .bvsub (unitT a) (unitT b)
  | t => t

section
variable [FunTyping] [FunCodes]

/-- A value of Logos of the sort of the real numbers is one. -/
theorem real_of_typeof {w : SmtValue} (h : __smtx_typeof_value w = .Real) :
    ∃ q, w = .Real q := by
  cases w
  case Real q => exact ⟨q, rfl⟩
  case Apply f a => have := dtcTy_apply f a; rw [h] at this; exact this.elim
  case DtCons s dd n =>
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this; exact this.elim
  case Binary => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  case Map m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Set m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  case Seq q =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_seq_value_shape q with ⟨_, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Char => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  all_goals simp [__smtx_typeof_value] at h

end

/-- The unit of an operation is neutral on the right of the terms of the type. -/
theorem UnitOp.eval_unit (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (o : UnitOp) {b u : SmtTerm}
    (h : o.unit (__smtx_typeof b) = some u) :
    __smtx_model_eval M (o.mk b u) = __smtx_model_eval M b := by
  have hb := (hty.1 M b hw (fun hn => by rw [hn] at h; cases o <;> cases h)).1
  rw [← hb] at h
  let _ : FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  let _ : FunTyping := .any
  have hbv : ∀ {w : Nat}, __smtx_typeof_value (__smtx_model_eval M b) = .BitVec (w + 1) →
      ∃ x, __smtx_model_eval M b = .Binary ((w + 1 : Nat) : Int) x ∧ 0 ≤ x ∧
        x < 2 ^ ((w + 1 : Nat) : Int).toNat :=
    fun h => bv_of_typeof (by omega) (by rw [h, Int.toNat_natCast])
  have h1 : ∀ w : Nat, (1 : Int) < 2 ^ ((w + 1 : Nat) : Int).toNat := fun w => by
    rw [Int.toNat_natCast, pow_succ]; have := Inox.Lowered.two_pow_pos' w; omega
  unfold UnitOp.unit at h
  split at h
  all_goals cases h
  all_goals
    simp only [UnitOp.mk, __smtx_model_eval]
    first
    | (next w ht =>
       obtain ⟨x, hx, h0, hl⟩ := hbv ht
       rw [hx]
       first
       | (have hw1 := h1 w
          have hn : (2 : Int) ^ (w + 1) - 1 = 2 ^ ((w + 1 : Nat) : Int).toNat - 1 := by
            rw [Int.toNat_natCast]
          rw [hn, (bvand_eq (by omega) h0 hl (by omega) (by omega)).2.2, bit_and_ones _ x h0 hl])
       | rw [(bvor_eq (by omega) h0 hl (by omega) (by have := h1 w; omega)).2.2, bit_or_zero x h0]
       | rw [(bvxor_eq (by omega) h0 hl (by omega) (by have := h1 w; omega)).2.2, bit_xor_zero x h0]
       | simp only [__smtx_model_eval_bvadd, __smtx_model_eval_bvmul, native_mod_total, native_zplus,
           native_zmult, Int.add_zero, Int.mul_one, int_pow2_eq (Int.natCast_nonneg _),
           Int.emod_eq_of_lt h0 hl])
    | (next ht =>
       obtain ⟨i, hi⟩ := int_of_typeof ht
       rw [hi]
       first
       | exact congrArg SmtValue.Numeral (Int.add_zero _)
       | exact congrArg SmtValue.Numeral (Int.mul_one _))
    | (next ht =>
       obtain ⟨i, hi⟩ := real_of_typeof ht
       rw [hi]
       first
       | exact congrArg SmtValue.Real ((congrArg (native_rplus _) (Rat.cast_zero : ((0 : ℚ) : ℝ) = 0)).trans
           (add_zero (M := ℝ) _))
       | exact congrArg SmtValue.Real ((congrArg (native_rmult _) (Rat.cast_one : ((1 : ℚ) : ℝ) = 1)).trans
           (mul_one (M := ℝ) _)))

/-- The units that end an operation keep its value. -/
theorem UnitOp.eval_ends (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (o : UnitOp) (a b : SmtTerm) :
    __smtx_model_eval M (o.ends a b) = __smtx_model_eval M (o.mk a b) := by
  unfold UnitOp.ends
  split
  · rfl
  · split
    · next u hu =>
      have h := o.eval_unit hty hw hu
      cases o <;> simp only [UnitOp.mk, __smtx_model_eval] at h ⊢ <;> rw [h]
    · rfl

/-- **The units keep the value of a term.** -/
theorem eval_unitT (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (t : SmtTerm) :
    __smtx_model_eval M (unitT t) = __smtx_model_eval M t := by
  cases t
  all_goals
    simp only [unitT, UnitOp.eval_ends hty hw, UnitOp.mk, __smtx_model_eval, eval_unitT hty hw]
termination_by structural t

end Inox.Rules
