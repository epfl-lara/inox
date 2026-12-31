/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# Scalar forms give values of their types

`tcvIn_step_s` has its own cases for the forms of `stepForm`: variables, lets, conditionals,
assumptions, selectors, tuples, lambdas, applications, calls, constructors, the forms of sets, bags
and maps, and propositions. The other forms that type check are of scalar types: literals,
arithmetic, comparisons, connectives, the operations of bit-vectors, floating-point numbers,
strings and characters, and the tests of constructors, membership, inclusion, multiplicity and
equality. Their values are values of their types (`scalarStepIn`), given those of the operands
that they evaluate (`valKids`).

This holds of the evaluation in any program `Pe`, whatever the program `P` that types the
expression: unlike `tr_congr`, it relates no two evaluations, and it asks nothing of `Pe` or of
the oracle, whose answers only ever come back as Booleans or integers here.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The expressions that `tcvIn_step_s` types by their own cases; the others are of scalar types. -/
def stepForm : Expr → Bool
  | .Variable .. | .Let .. | .IfExpr .. | .Assume .. | .PropAssume .. | .ADTSelector .. | .Tuple ..
  | .TupleSelect .. | .Lambda .. | .Application .. | .FunctionInvocation .. | .UninterpretedCall ..
  | .ADT .. | .FiniteSet .. | .SetAdd .. | .SetUnion .. | .SetIntersection .. | .SetDifference ..
  | .FiniteBag .. | .BagAdd .. | .BagUnion .. | .BagIntersection .. | .BagDifference ..
  | .FiniteMap .. | .MapApply .. | .MapUpdated .. | .MapMerge .. | .PropAnd .. | .PropOr ..
  | .PropImplies .. | .PropNot .. | .PropEquals .. | .PropIf .. | .Forall .. | .ExtEquals ..
  | .ExtElementOfSet .. | .ExtSubsetOf .. => true
  | _ => false

/-- Evaluation in `Pe` gives the other expressions, of scalar types, values of type-checked
closures of `P` of their types, where it gives their parts such values. -/
def ScalarStepIn (A : Ask) (P Pe : Program) (O : Oracle) : Prop :=
  ∀ GT σ Γ e T tys vs n v, tcE (pCs P) (pSs P) GT σ Γ e = some T → stepForm e = false →
    (∀ a ∈ valKids e, ∀ U w, tcE (pCs P) (pSs P) GT σ Γ a = some U →
      eval O Pe true n (.Env tys vs) a = .Ok w → TCVA A P (erase U) w) →
    eval O Pe true n (.Env tys vs) e = .Ok v → TCVA A P (erase T) v

section
variable {A : Ask} {P : Program} {O : Oracle}

/-- A value of a scalar type is a base value of it. -/
theorem baseV_of_tcva_sc {T : Ty} {v : Value} (h : TCVA A P (erase T) v) (hs : scalarTy T = true) :
    baseV T v = true := by
  rw [erase_sc hs] at h
  cases T <;> simp [scalarTy] at hs <;> cases h <;> assumption

/-- The characters of a string result whose values are of type-checked closures are valid codes. -/
theorem str_vc_tcva {Q : Program} {n : Int} {env : Env} {a : Expr} {cs : List Int}
    (h : ∀ w, eval O Q true n env a = .Ok w → TCVA A P (erase .StringType) w)
    (hv : eval_string O Q true n env a = .Ok cs) : valid_chars cs = true := by
  rw [eval_string] at hv
  cases hw : eval O Q true n env a with
  | Ok w =>
    rw [hw] at hv
    cases w <;> simp only [reduceCtorEq, Result.Ok.injEq] at hv
    subst hv
    simpa [baseV, value_in_range] using baseV_of_tcva_sc (h _ hw) rfl
  | _ => rw [hw] at hv; cases hv

theorem eval_and_eq_bool {Q : Program} {n : Int} {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_and O Q true n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_and] at h; cases h; exact ⟨_, rfl⟩
  | e :: rest, v, h => by
    rw [eval_and] at h
    split at h
    · split at h
      · exact eval_and_eq_bool h
      · cases h; exact ⟨_, rfl⟩
    · cases h
    · cases h

theorem eval_or_eq_bool {Q : Program} {n : Int} {env : Env} : ∀ {es : List Expr} {v : Value},
    eval_or O Q true n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_or] at h; cases h; exact ⟨_, rfl⟩
  | e :: rest, v, h => by
    rw [eval_or] at h
    split at h
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · exact eval_or_eq_bool h
    · cases h
    · cases h

end

set_option maxHeartbeats 40000000 in
/-- The forms other than those of `stepForm` that type check in the program `P` have, evaluated in
any program `Pe`, values of their types, given that their operands (`valKids`) do. The
soundness of the oracle isn't needed. -/
theorem scalarStepIn {A : Ask} {P Pe : Program} {O : Oracle} (_hO : O.SoundRest) :
    ScalarStepIn A P Pe O := by
  intro GT σ Γ e T tys vs n v hok hf IH hv
  have IH : ∀ a U, a ∈ valKids e → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ∀ w, eval O Pe true n (.Env tys vs) a = .Ok w → TCVA A P (erase U) w :=
    fun a U ha hU w hw => IH a ha U w hU hw
  cases e <;> simp only [stepForm, Bool.true_eq_false] at hf <;> simp only [tcE] at hok
  case IntegerLiteral i =>
    cases hok; rw [eval] at hv; cases hv
    exact .base rfl
  case BooleanLiteral b =>
    cases hok; rw [eval] at hv; cases hv
    exact .base rfl
  case UnitLiteral =>
    cases hok; rw [eval] at hv; cases hv
    exact .base rfl
  case Plus a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Minus a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Times a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Division a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Remainder a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case Modulo a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVAnd a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVOr a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVXor a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVShiftLeft a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVAShiftRight a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVLShiftRight a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case FPMax a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case FPMin a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case LessThan a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case LessEquals a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case GreaterThan a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case GreaterEquals a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case FPEquals a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case FPLessThan a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case FPGreaterThan a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case FPLessEquals a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case FPGreaterEquals a b =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      split at hv
      · rename_i y hy
        have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
        refine .base ?_
        sc_bool
      all_goals cases hv
    all_goals cases hv
  case UMinus a =>
    obtain ⟨hTa, hsc⟩ := sc1_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_fin
    all_goals cases hv
  case BVNot a =>
    obtain ⟨hTa, hsc⟩ := sc1_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_fin
    all_goals cases hv
  case FPUMinus a =>
    obtain ⟨hTa, hsc⟩ := sc1_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_fin
    all_goals cases hv
  case FPAbs a =>
    obtain ⟨hTa, hsc⟩ := sc1_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_fin
    all_goals cases hv
  case FPIsZero a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case FPIsInfinite a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case FPIsNaN a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case FPIsNegative a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case FPIsPositive a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case FPIsNormal a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case FPIsSubnormal a =>
    obtain ⟨T0, h0, rfl⟩ := Option.map_eq_some_iff.mp hok
    obtain ⟨hTa, hsc⟩ := sc1_inv h0
    rw [eval] at hv
    split at hv
    · rename_i x hx
      have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
      refine .base ?_
      sc_bool
    all_goals cases hv
  case BVNarrowingCast a w =>
    split at hok
    · rename_i sg w0 hTa
      split at hok
      swap; · cases hok
      rename_i hw
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) rfl
        refine .base ?_
        sc_fin
      all_goals cases hv
    cases hok
  case BVWideningCast a w =>
    split at hok
    · rename_i sg w0 hTa
      split at hok
      swap; · cases hok
      rename_i hw
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) rfl
        refine .base ?_
        sc_fin
      all_goals cases hv
    cases hok
  case BVUnsignedToSigned a =>
    split at hok
    · rename_i sg w0 hTa
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) rfl
        refine .base ?_
        sc_fin
      all_goals cases hv
    cases hok
  case BVSignedToUnsigned a =>
    split at hok
    · rename_i sg w0 hTa
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) rfl
        refine .base ?_
        sc_fin
      all_goals cases hv
    cases hok
  case BVToInt a =>
    split at hok
    · rename_i sg w0 hTa
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) rfl
        refine .base ?_
        sc_fin
      all_goals cases hv
    cases hok
  case FPFromBinary e m a =>
    split at hok
    · rename_i hsome
      simp only [Bool.and_eq_true] at hsome
      obtain ⟨hfmt, hsome⟩ := hsome
      cases hok
      obtain ⟨T0, h0⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
        refine .base ?_
        simp only [fp_format, Bool.and_eq_true, decide_eq_true_eq] at hfmt
        sc_fin
      all_goals cases hv
    · cases hok
  case FPToReal a =>
    split at hok
    · rename_i hsome
      cases hok
      obtain ⟨T0, h0⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
        refine .base ?_
        sc_fin
      all_goals cases hv
    · cases hok
  case CharLiteral c =>
    split at hok
    · cases hok; rw [eval] at hv; cases hv
      exact .base (by simp_all [baseV, erase, value_in_range])
    · cases hok
  case BVLiteral sg w i =>
    split at hok
    · cases hok; rw [eval] at hv; cases hv
      exact .base (by simp_all [baseV, erase, value_in_range])
    · cases hok
  case FPLiteral e m i =>
    split at hok
    · rename_i hvr
      simp only [fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq] at hvr
      cases hok; rw [eval] at hv; cases hv
      refine .base ?_
      simp only [erase, baseV, beq_self_eq_true, Bool.true_and]
      exact vr_fp_canonical hvr.1.1 hvr.1.2 hvr.2.1 hvr.2.2
    · cases hok
  case StringLiteral cs =>
    split at hok
    · cases hok; rw [eval] at hv; cases hv
      exact .base (by simp_all [baseV, erase, value_in_range])
    · cases hok
  case RoundNearestTiesToEven  =>
    cases hok; rw [eval] at hv; cases hv
    exact .base (by simp [baseV, erase])
  case RoundNearestTiesToAway  =>
    cases hok; rw [eval] at hv; cases hv
    exact .base (by simp [baseV, erase])
  case RoundTowardPositive  =>
    cases hok; rw [eval] at hv; cases hv
    exact .base (by simp [baseV, erase])
  case RoundTowardNegative  =>
    cases hok; rw [eval] at hv; cases hv
    exact .base (by simp [baseV, erase])
  case RoundTowardZero  =>
    cases hok; rw [eval] at hv; cases hv
    exact .base (by simp [baseV, erase])
  case FractionLiteral i j =>
    cases hok; rw [eval] at hv
    refine .base ?_
    have hr := vr_real hv
    simp only [real] at hv; split at hv
    · cases hv
    · cases hv; simpa [baseV, erase] using hr
  case Implies a b =>
    split at hok
    · rename_i hab
      cases hok
      simp only [Bool.and_eq_true] at hab
      have hTa := isTy_inv hab.1
      have hTb := isTy_inv hab.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        by_cases hxt : x = true
        · simp only [hxt, dite_true] at hv
          split at hv
          · rename_i y hy
            cases hv
            exact .base rfl
          all_goals cases hv
        · simp only [hxt] at hv
          cases hv
          exact .base rfl
      all_goals cases hv
    · cases hok
  case StringConcat a b =>
    split at hok
    · rename_i hab
      cases hok
      simp only [Bool.and_eq_true] at hab
      have hTa := isTy_inv hab.1
      have hTb := isTy_inv hab.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hcx := str_vc_tcva (IH _ _ (by simp [valKids]) hTa) hx
        split at hv
        · rename_i y hy
          have hcy := str_vc_tcva (IH _ _ (by simp [valKids]) hTb) hy
          refine .base ?_
          cases hv; simp [erase, baseV, value_in_range, valid_chars_append hcx hcy]
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case SubString a b c =>
    split at hok
    · rename_i hab
      cases hok
      simp only [Bool.and_eq_true] at hab
      have hTa := isTy_inv hab.1.1
      have hTb := isTy_inv hab.1.2
      have hTc := isTy_inv hab.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hcx := str_vc_tcva (IH _ _ (by simp [valKids]) hTa) hx
        split at hv
        · rename_i y hy
          split at hv
          · rename_i z hz
            refine .base ?_
            split at hv <;> cases hv
            · simp [erase, baseV, value_in_range, valid_chars]
            · simp [erase, baseV, value_in_range, valid_chars_take _ (valid_chars_drop _ hcx)]
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case StringLength a =>
    split at hok
    · rename_i ha
      cases hok
      have hTa := isTy_inv ha
      rw [eval] at hv
      split at hv
      · rename_i x hx
        refine .base ?_
        sc_ok
      all_goals cases hv
    · cases hok
  case IntToBV w sg a =>
    split at hok
    · rename_i ha
      cases hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      have hTa := isTy_inv ha.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        refine .base ?_
        cases hv; simp only [erase]; exact baseV_bv ha.1 _
      all_goals cases hv
    · cases hok
  case FPAdd r a b =>
    split at hok
    · rename_i hr0
      have hTr := isTy_inv hr0
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          split at hv
          · rename_i y hy
            have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
            refine .base ?_
            sc_fin
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPSub r a b =>
    split at hok
    · rename_i hr0
      have hTr := isTy_inv hr0
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          split at hv
          · rename_i y hy
            have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
            refine .base ?_
            sc_fin
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPMul r a b =>
    split at hok
    · rename_i hr0
      have hTr := isTy_inv hr0
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          split at hv
          · rename_i y hy
            have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
            refine .base ?_
            sc_fin
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPDiv r a b =>
    split at hok
    · rename_i hr0
      have hTr := isTy_inv hr0
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          split at hv
          · rename_i y hy
            have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
            refine .base ?_
            sc_fin
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPFMA r a b c =>
    split at hok
    · rename_i hr0
      simp only [Bool.and_eq_true] at hr0
      have hTr := isTy_inv hr0.1
      obtain ⟨T', h'⟩ := Option.isSome_iff_exists.mp hr0.2
      obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
      rw [erase_sc hsc]
      obtain ⟨hTa', hTc, -⟩ := sc2_inv h'
      rw [hTa] at hTa'; cases hTa'
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          split at hv
          · rename_i y hy
            have hby := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTb _ hy) hsc
            split at hv
            · rename_i z hz
              have hbz := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTc _ hz) hsc
              refine .base ?_
              sc_fin
            all_goals cases hv
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPRound r a =>
    split at hok
    · rename_i hr0
      have hTr := isTy_inv hr0
      obtain ⟨hTa, hsc⟩ := sc1_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          refine .base ?_
          sc_fin
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case Sqrt r a =>
    split at hok
    · rename_i hr0
      have hTr := isTy_inv hr0
      obtain ⟨hTa, hsc⟩ := sc1_inv hok
      rw [erase_sc hsc]
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          refine .base ?_
          sc_fin
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPCast e m r a =>
    split at hok
    · rename_i hr0
      simp only [Bool.and_eq_true] at hr0
      obtain ⟨hfmt, hr0⟩ := hr0
      cases hok
      have hTr := isTy_inv hr0.1
      obtain ⟨T', h'⟩ := Option.isSome_iff_exists.mp hr0.2
      obtain ⟨hTa, hsc⟩ := sc1_inv h'
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          refine .base ?_
          simp only [fp_format, Bool.and_eq_true, decide_eq_true_eq] at hfmt
          split at hv
          · rename_i r hr
            cases hv
            have hR := vr_of_baseV hbx
            simp only [erase, baseV, beq_self_eq_true, Bool.true_and]
            have hd : ∀ n d, x = .RealV n d → 0 ≤ d :=
              fun n d h => by subst h; simp [value_in_range] at hR; omega
            exact vr_fpv hfmt.1 hfmt.2 (Inox.Lowered.FpRange.fp_cast_range hfmt.1 hfmt.2 hd hr)
              (Inox.Lowered.FpCanon.fp_cast_canon hfmt.1 hfmt.2 hd hr)
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case FPToBV w sg r a =>
    split at hok
    · rename_i hr0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr0
      obtain ⟨hfmt, hr0⟩ := hr0
      cases hok
      have hTr := isTy_inv hr0.1
      obtain ⟨T', h'⟩ := Option.isSome_iff_exists.mp hr0.2
      obtain ⟨hTa, hsc⟩ := sc1_inv h'
      rw [eval] at hv
      split at hv
      · rename_i k hk
        split at hv
        · rename_i x hx
          have hbx := baseV_of_tcva_sc (IH _ _ (by simp [valKids]) hTa _ hx) hsc
          refine .base ?_
          sc_fin
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case And es =>
    repeat' split at hok
    all_goals cases hok
    rw [eval] at hv
    obtain ⟨b, rfl⟩ := eval_and_eq_bool hv
    exact .base rfl
  case Or es =>
    repeat' split at hok
    all_goals cases hok
    rw [eval] at hv
    obtain ⟨b, rfl⟩ := eval_or_eq_bool hv
    exact .base rfl
  case Not a | IsConstructor a c | Equals a b | ElementOfSet a b | SubsetOf a b |
      MultiplicityInBag a b =>
    repeat' split at hok
    all_goals cases hok
    rw [eval] at hv
    revert hv
    (repeat' split) <;> intro hv <;> cases hv; exact .base rfl
  case Error => cases hok

end Inox.Joined
