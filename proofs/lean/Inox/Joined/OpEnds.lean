/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.OpForms
public import Inox.Halts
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
# When operations end

An operation (`opE`) ends where the evaluation of its subexpressions does (`op_ends`), if no sort has an equality of
its own, as it evaluates them in the same order and stops at the first that is stuck. Where it type checks, it ends only
then (`kids_end`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Halts

theorem kid3 {α : Type} {r : Result α} (h : r ≠ .OutOfFuel) : r = .Stuck ∨ ∃ v, r = .Ok v := by
  cases r with
  | Ok v => exact .inr ⟨v, rfl⟩
  | Stuck => exact .inl rfl
  | OutOfFuel => exact absurd rfl h

set_option maxHeartbeats 2000000 in
/-- **A type-checked operation that ends** ends the evaluation of its subexpressions, in order, up to one that is stuck. -/
theorem kids_end {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {e : Expr} (ho : opE e = true)
    {T : Ty} (hok : tcE cs ss GT σ Γ e = some T)
    (ht : ∀ a ∈ kidsE e, ∀ U v, tcE cs ss GT σ Γ a = some U → eval O P g n env a = .Ok v → valTy cs ss U v = true)
    (h : eval O P g n env e ≠ .OutOfFuel) : eval_list O P g n env (kidsE e) ≠ .OutOfFuel := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [tcE] at hok <;> simp only [kidsE] at ht ⊢
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0] at hh; cases hh
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b =>
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
  case SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr _
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨t, xs, rfl⟩ := vt_set (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
  case BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr _
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨t, xs, rfl⟩ := vt_bag (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
  case FPRound a b
    | Sqrt a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    replace hr := isTy_inv hr
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
  case FPCast w s a b
    | FPToBV w s a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    replace hr := isTy_inv hr.2.1
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
  case StringConcat a b =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    replace hr := isTy_inv hr.1
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨m, rfl⟩ := vt_str (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    replace hr := isTy_inv hr
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    rcases kid3 (r := eval O P g n env c) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
  case MapUpdated a b c =>
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    rcases kid3 (r := eval O P g n env c) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
  case MapMerge a b c =>
    split at hok <;> try (cases hok; done)
    rename_i hr _ _
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨t, xs, rfl⟩ := vt_set (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    rcases kid3 (r := eval O P g n env c) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
  case SubString a b c =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    have hi := isTy_inv hr.1.2
    replace hr := isTy_inv hr.1.1
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨m, rfl⟩ := vt_str (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    obtain ⟨i, rfl⟩ := vt_int (ht b (by simp) _ _ hi e1)
    rcases kid3 (r := eval O P g n env c) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
  case FPFMA a b c d =>
    split at hok <;> try (cases hok; done)
    rename_i hr
    simp only [Bool.and_eq_true] at hr
    replace hr := isTy_inv hr.1
    rcases kid3 (r := eval O P g n env a) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e])) with e0 | ⟨v0, e0⟩
    · exact fun hh => by simp only [eval_list, e0] at hh; cases hh
    obtain ⟨m, rfl⟩ := vt_rm (ht a (by simp) _ _ hr e0)
    rcases kid3 (r := eval O P g n env b) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e])) with e1 | ⟨v1, e1⟩
    · exact fun hh => by simp only [eval_list, e0, e1] at hh; cases hh
    rcases kid3 (r := eval O P g n env c) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · exact fun hh => by simp only [eval_list, e0, e1, e2] at hh; cases hh
    rcases kid3 (r := eval O P g n env d) (fun e => h (by rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2, e])) with e3 | ⟨v3, e3⟩
    · exact fun hh => by simp only [eval_list, e0, e1, e2, e3] at hh; cases hh
    exact fun hh => by simp only [eval_list, e0, e1, e2, e3] at hh; cases hh
  case Tuple es
    | FiniteSet es t =>
    exact fun e => h (by rw [eval, e])
  all_goals exact fun hh => by rw [eval_list] at hh; cases hh


set_option hygiene false in
/-- One step of the proof of `op_ends`: an operation on values ends. -/
macro "dn_vals" : tactic => `(tactic| repeat' (first
  | exact Dn.ok _
  | exact Dn.stuck
  | exact lookup_var_dn _ _
  | dn_step (hve _ _)
  | dn_step (dn_set_insert hO hve)
  | dn_step (dn_set_insert_all hO hve)
  | dn_step (dn_set_contains hO.toSoundRest fun _ _ => hve _ _)
  | dn_step (dn_subset hO.toSoundRest fun _ _ _ _ => hve _ _)
  | dn_step (dn_set_filter hO hve)
  | dn_step (dn_bag_get' hO hve)
  | dn_step (dn_bag_set hve)
  | dn_step (dn_bag_merge hO hve)
  | dn_step (dn_bag_add_all hO hve)
  | dn_step (dn_sub_bag hO.toSoundRest fun _ _ _ _ _ _ => hve _ _)
  | exact dn_map_get' hO hve
  | dn_step (dn_map_put hve)
  | dn_step (dn_map_without hO hve)
  | dn_step (dn_map_take hO hve)
  | exact real_dn _ _
  | exact plus_dn _ _
  | exact minus_dn _ _
  | exact neg_dn _
  | exact times_dn _ _
  | exact div_dn _ _
  | exact rem_dn _ _
  | exact mod_dn _ _
  | exact bv_binary_dn _ _ _
  | exact bv_cast_dn _ _
  | exact fp_rel_dn _ _ _
  | exact fp_binary_dn _ _ _ _
  | exact fp_class_dn _ _
  | exact nth_dn _ _
  | exact select_field_dn _ _ _
  | dn_step (lt_dn _ _)
  | dn_step (le_dn _ _)
  | dn_step (fp_cast_dn _ _ _ _)
  | dn_step (lookup_ctor_dn _ _)
  | split
  | (exfalso; rename_i heq; split at heq <;> cases heq)))

/-- The operations on values don't read the answers. -/
macro "ops_with" : tactic => `(tactic| simp only [set_insert_with, set_insert_all_with, set_filter_with, bag_set_with, bag_merge_with, bag_add_all_with, map_put_with, map_without_with,
      map_take_with])

set_option maxHeartbeats 2000000 in
/-- **An operation ends where the evaluation of its subexpressions does**, if the comparison of values does. -/
theorem op_ends {O : Oracle} {qa : Question → Bool} {P : Program} (hO : O.Sound) {n : Int} (hve : ∀ a b, VeDn O P n a b) {g : Bool} {env : Env}
    {e : Expr} (ho : opE e = true) (h : eval_list (O.withAnswers qa) P g n env (kidsE e) ≠ .OutOfFuel) : Dn (eval (O.withAnswers qa) P g n env e) := by
  cases e <;> (first | (cases ho; done) | skip) <;> simp only [kidsE] at h
  case UMinus a
    | BVNot a
    | FPUMinus a
    | FPAbs a
    | FPIsZero a
    | FPIsInfinite a
    | FPIsNaN a
    | FPIsNegative a
    | FPIsPositive a
    | FPIsNormal a
    | FPIsSubnormal a
    | BVUnsignedToSigned a
    | BVSignedToUnsigned a
    | BVToInt a
    | FPToReal a
    | StringLength a
    | Not a
    | BVNarrowingCast a w
    | BVWideningCast a w
    | ADTSelector a w
    | TupleSelect a w
    | IsConstructor a w
    | IntToBV w s a
    | FPFromBinary w s a =>
    rcases kid3 (r := eval (O.withAnswers qa) P g n env a) (fun e => h (by simp only [eval_list, e])) with e0 | ⟨v0, e0⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0]; (try ops_with); dn_vals
    rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0]; (try ops_with); dn_vals
  case Plus a b
    | Minus a b
    | Times a b
    | Division a b
    | Remainder a b
    | Modulo a b
    | BVAnd a b
    | BVOr a b
    | BVXor a b
    | BVShiftLeft a b
    | BVAShiftRight a b
    | BVLShiftRight a b
    | FPMax a b
    | FPMin a b
    | LessThan a b
    | LessEquals a b
    | GreaterThan a b
    | GreaterEquals a b
    | FPEquals a b
    | FPLessThan a b
    | FPGreaterThan a b
    | FPLessEquals a b
    | FPGreaterEquals a b
    | Equals a b
    | ElementOfSet a b
    | MultiplicityInBag a b
    | MapApply a b
    | SetAdd a b
    | SubsetOf a b
    | SetIntersection a b
    | SetDifference a b
    | SetUnion a b
    | BagAdd a b
    | BagIntersection a b
    | BagUnion a b
    | BagDifference a b
    | FPRound a b
    | Sqrt a b
    | FPCast w s a b
    | FPToBV w s a b
    | StringConcat a b =>
    rcases kid3 (r := eval (O.withAnswers qa) P g n env a) (fun e => h (by simp only [eval_list, e])) with e0 | ⟨v0, e0⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0]; (try ops_with); dn_vals
    rcases kid3 (r := eval (O.withAnswers qa) P g n env b) (fun e => h (by simp only [eval_list, e0, e])) with e1 | ⟨v1, e1⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1]; (try ops_with); dn_vals
    rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1]; (try ops_with); dn_vals
  case FPAdd a b c
    | FPSub a b c
    | FPMul a b c
    | FPDiv a b c
    | MapUpdated a b c
    | MapMerge a b c
    | SubString a b c =>
    rcases kid3 (r := eval (O.withAnswers qa) P g n env a) (fun e => h (by simp only [eval_list, e])) with e0 | ⟨v0, e0⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0]; (try ops_with); dn_vals
    rcases kid3 (r := eval (O.withAnswers qa) P g n env b) (fun e => h (by simp only [eval_list, e0, e])) with e1 | ⟨v1, e1⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1]; (try ops_with); dn_vals
    rcases kid3 (r := eval (O.withAnswers qa) P g n env c) (fun e => h (by simp only [eval_list, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2]; (try ops_with); dn_vals
    rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2]; (try ops_with); dn_vals
  case FPFMA a b c d =>
    rcases kid3 (r := eval (O.withAnswers qa) P g n env a) (fun e => h (by simp only [eval_list, e])) with e0 | ⟨v0, e0⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0]; (try ops_with); dn_vals
    rcases kid3 (r := eval (O.withAnswers qa) P g n env b) (fun e => h (by simp only [eval_list, e0, e])) with e1 | ⟨v1, e1⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1]; (try ops_with); dn_vals
    rcases kid3 (r := eval (O.withAnswers qa) P g n env c) (fun e => h (by simp only [eval_list, e0, e1, e])) with e2 | ⟨v2, e2⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2]; (try ops_with); dn_vals
    rcases kid3 (r := eval (O.withAnswers qa) P g n env d) (fun e => h (by simp only [eval_list, e0, e1, e2, e])) with e3 | ⟨v3, e3⟩
    · rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2, e3]; (try ops_with); dn_vals
    rw [eval]; simp only [eval_int, eval_bool, eval_string, eval_rm, eval_set, eval_bag, e0, e1, e2, e3]; (try ops_with); dn_vals
  case Tuple es
    | FiniteSet es t =>
    rcases kid3 h with e0 | ⟨v0, e0⟩ <;> rw [eval, e0] <;> dsimp only <;> (try ops_with) <;> dn_vals
  all_goals rw [eval]; dn_vals

theorem veDn_of {O : Oracle} {P : Program} (hO : O.SoundRest) (hEq : ∀ c, sort_equality P c = none) (n : Int) (a b : Value) :
    VeDn O P n a b :=
  value_eq_halts hO hEq (max (sizeOf a) (sizeOf b) + 1) a b (by omega) (by omega)

end Inox.Joined
