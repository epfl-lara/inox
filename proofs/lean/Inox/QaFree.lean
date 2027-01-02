/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.AnswerMono
public import Inox.FEq
public import Inox.Joined.BoolRes
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation that reads no answers

Evaluation with answers `qa` reads them only at `PropAssume`. An expression of `qaFree F` has no
`PropAssume`, no application of a function value, no lambda and no call of an uninterpreted
function, and calls only functions of `F`; where the bodies of the functions of `F` are of
`qaFree F` and the invariants of the sorts are functions of `F` (`QaProg`), its evaluation is the
same with any answers (`eval_qaFree`).
-/

namespace Inox.QaFree
open Inox.Semantics Inox.Bridge Inox.AnswerMono

mutual
/-- An expression whose evaluation reads no answers, calling only functions of `F`. -/
def qaFree (F : Id → Bool) : Expr → Bool
  | .Assume p b => qaFree F p && qaFree F b
  | .Variable _ => true
  | .Let _ v b => qaFree F v && qaFree F b
  | .Application _ _ => false
  | .Lambda _ _ => false
  | .Forall _ _ => true
  | .UninterpretedCall _ _ _ => false
  | .FunctionInvocation f _ as => F f && qaFreeL F as
  | .IfExpr c a b => qaFree F c && qaFree F a && qaFree F b
  | .ADT _ _ts as => qaFreeL F as
  | .IsConstructor e _ => qaFree F e
  | .ADTSelector e _ => qaFree F e
  | .Equals a b => qaFree F a && qaFree F b
  | .And es => qaFreeL F es
  | .Or es => qaFreeL F es
  | .Implies a b => qaFree F a && qaFree F b
  | .Not e => qaFree F e
  | .StringConcat a b => qaFree F a && qaFree F b
  | .SubString e a b => qaFree F e && qaFree F a && qaFree F b
  | .StringLength e => qaFree F e
  | .Plus a b => qaFree F a && qaFree F b
  | .Minus a b => qaFree F a && qaFree F b
  | .UMinus e => qaFree F e
  | .Times a b => qaFree F a && qaFree F b
  | .Division a b => qaFree F a && qaFree F b
  | .Remainder a b => qaFree F a && qaFree F b
  | .Modulo a b => qaFree F a && qaFree F b
  | .LessThan a b => qaFree F a && qaFree F b
  | .GreaterThan a b => qaFree F a && qaFree F b
  | .LessEquals a b => qaFree F a && qaFree F b
  | .GreaterEquals a b => qaFree F a && qaFree F b
  | .BVNot e => qaFree F e
  | .BVAnd a b => qaFree F a && qaFree F b
  | .BVOr a b => qaFree F a && qaFree F b
  | .BVXor a b => qaFree F a && qaFree F b
  | .BVShiftLeft a b => qaFree F a && qaFree F b
  | .BVAShiftRight a b => qaFree F a && qaFree F b
  | .BVLShiftRight a b => qaFree F a && qaFree F b
  | .BVNarrowingCast e _ => qaFree F e
  | .BVWideningCast e _ => qaFree F e
  | .BVUnsignedToSigned e => qaFree F e
  | .BVSignedToUnsigned e => qaFree F e
  | .BVToInt e => qaFree F e
  | .IntToBV _ _ e => qaFree F e
  | .FPEquals a b => qaFree F a && qaFree F b
  | .FPAdd r a b => qaFree F r && qaFree F a && qaFree F b
  | .FPSub r a b => qaFree F r && qaFree F a && qaFree F b
  | .FPUMinus e => qaFree F e
  | .FPFMA r a b c => qaFree F r && qaFree F a && qaFree F b && qaFree F c
  | .FPMul r a b => qaFree F r && qaFree F a && qaFree F b
  | .FPDiv r a b => qaFree F r && qaFree F a && qaFree F b
  | .FPAbs e => qaFree F e
  | .FPMax a b => qaFree F a && qaFree F b
  | .FPMin a b => qaFree F a && qaFree F b
  | .FPRound r e => qaFree F r && qaFree F e
  | .Sqrt r e => qaFree F r && qaFree F e
  | .FPCast _ _ r e => qaFree F r && qaFree F e
  | .FPFromBinary _ _ e => qaFree F e
  | .FPToBV _ _ r e => qaFree F r && qaFree F e
  | .FPToReal e => qaFree F e
  | .FPLessThan a b => qaFree F a && qaFree F b
  | .FPGreaterThan a b => qaFree F a && qaFree F b
  | .FPLessEquals a b => qaFree F a && qaFree F b
  | .FPGreaterEquals a b => qaFree F a && qaFree F b
  | .FPIsZero e => qaFree F e
  | .FPIsInfinite e => qaFree F e
  | .FPIsNaN e => qaFree F e
  | .FPIsNegative e => qaFree F e
  | .FPIsPositive e => qaFree F e
  | .FPIsNormal e => qaFree F e
  | .FPIsSubnormal e => qaFree F e
  | .Tuple es => qaFreeL F es
  | .TupleSelect e _ => qaFree F e
  | .FiniteSet es _t => qaFreeL F es && true
  | .SetAdd s e => qaFree F s && qaFree F e
  | .ElementOfSet e s => qaFree F e && qaFree F s
  | .SubsetOf a b => qaFree F a && qaFree F b
  | .SetIntersection a b => qaFree F a && qaFree F b
  | .SetUnion a b => qaFree F a && qaFree F b
  | .SetDifference a b => qaFree F a && qaFree F b
  | .FiniteBag es _t => qaFreeE F es && true
  | .BagAdd b e => qaFree F b && qaFree F e
  | .MultiplicityInBag e b => qaFree F e && qaFree F b
  | .BagIntersection a b => qaFree F a && qaFree F b
  | .BagUnion a b => qaFree F a && qaFree F b
  | .BagDifference a b => qaFree F a && qaFree F b
  | .FiniteMap es d _k _v => qaFreeE F es && qaFree F d && true && true
  | .MapApply m k => qaFree F m && qaFree F k
  | .MapUpdated m k v => qaFree F m && qaFree F k && qaFree F v
  | .MapMerge mask m1 m2 => qaFree F mask && qaFree F m1 && qaFree F m2
  | .PropAnd _ => true
  | .PropOr _ => true
  | .PropImplies _ _ => true
  | .PropNot _ => true
  | .PropEquals _ _ => true
  | .PropIf _ _ _ => true
  | .PropAssume _ _ => false
  | .ExtEquals _ _ => true
  | .ExtElementOfSet _ _ => true
  | .ExtSubsetOf _ _ => true
  | _ => true

def qaFreeL (F : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => qaFree F e && qaFreeL F es

def qaFreeE (F : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => qaFree F a && qaFree F b && qaFreeE F es
end

theorem qaFreeL_mem {F : Id → Bool} : ∀ {es : List Expr} {a : Expr}, qaFreeL F es = true → a ∈ es →
    qaFree F a = true
  | [], _, _, h => by cases h
  | e :: es, a, h, hm => by
    simp only [qaFreeL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact qaFreeL_mem h.2 hm

theorem qaFreeE_mem {F : Id → Bool} : ∀ {es : List ExprPair} {a b : Expr}, qaFreeE F es = true →
    ExprPair.ExprPair a b ∈ es → qaFree F a = true ∧ qaFree F b = true
  | [], _, _, _, h => by cases h
  | .ExprPair c d :: es, a, b, h, hm => by
    simp only [qaFreeE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨h.1.1, h.1.2⟩
    · exact qaFreeE_mem h.2 hm

/-- The bodies of the functions of `F` are of `qaFree F`, and the invariants of the sorts are
functions of `F`. -/
def QaProg (F : Id → Bool) : Program → Prop
  | .Program fs _ ss _ _ _ =>
    (∀ f g tps ps pts r b, F f = true → lookup_fun fs f = .Ok (.FunDef g tps ps pts r b) → qaFree F b = true) ∧
    (∀ s s' tps i eq, lookup_sort ss s = .Ok (.Sort s' tps (some i) eq) →
      F i = true ∧ Inox.Joined.boolInv fs i = true)

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n m : Int}
  {F : Id → Bool}

theorem le_call_qf (hP : QaProg F P) (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, qaFree F e = true →
      Le (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (m - 1) env e))
    (f : Id) (hf : F f = true) (tps tenv vs) :
    Le (call_with O qa P g n f tps tenv vs) (call_with O qa' P g m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [call_with, dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call_with, call_with, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd hfd
      obtain ⟨g', tparams, params, pts, r, body⟩ := fd
      dsimp only
      split
      · exact hpred (by omega) _ _ (hP.1 f g' tparams params pts r body hf hfd)
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

theorem le_construct_qf (hP : QaProg F P)
    (hcall : ∀ f, F f = true → ∀ tps tenv vs,
      Le (call_with O qa P g n f tps tenv vs) (call_with O qa' P g m f tps tenv vs))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    Le (construct_with O qa P g n env c tps vs) (construct_with O qa' P g m env c tps vs) := by
  cases P with
  | Program fs cs ss is eq _ =>
    rw [construct_with, construct_with]
    dsimp only
    split
    · rename_i k _
      obtain ⟨_, s, _⟩ := k
      dsimp only
      split
      · rename_i srt hs
        obtain ⟨s', tps', inv, eq'⟩ := srt
        cases inv with
        | none => exact Le.refl _
        | some i =>
          dsimp only
          have hi := hP.2 s s' tps' i eq' hs
          le_step (hcall i hi.1 _ _ _)
          rename_i holds hh
          obtain ⟨b, rfl⟩ := Inox.Joined.boolInv_call_with hi.2 hh
          cases b <;> exact Le.refl _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

end

set_option hygiene false in
/-- One step of the proof of `eval_step_qf`: the subexpressions are smaller than `s` and of
`qaFree F`. -/
macro "qf_auto" : tactic => `(tactic| repeat' (first
  | exact Le.refl _
  | exact Or.inl rfl
  | le_step (ih _ (by omega) _ (by assumption))
  | le_step (le_bool (ih _ (by omega) _ (by assumption)))
  | le_step (le_int (ih _ (by omega) _ (by assumption)))
  | le_step (le_set (ih _ (by omega) _ (by assumption)))
  | le_step (le_bag (ih _ (by omega) _ (by assumption)))
  | le_step (le_rm (ih _ (by omega) _ (by assumption)))
  | le_step (le_string (ih _ (by omega) _ (by assumption)))
  | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (qaFreeL_mem (by assumption) ha))
  | le_step (le_bag_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have hkc := qaFreeE_mem (by assumption) hm
      exact ⟨ih k (by omega) _ hkc.1, ih c (by omega) _ hkc.2⟩)
  | le_step (le_map_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have hkc := qaFreeE_mem (by assumption) hm
      exact ⟨ih k (by omega) _ hkc.1, ih c (by omega) _ hkc.2⟩)
  | le_step (hve _ _)
  | le_step (le_set_insert hO hve)
  | le_step (le_set_insert_all hO hve)
  | le_step (le_set_contains' hO hve)
  | le_step (le_subset' hO hve)
  | le_step (le_set_filter hO hve)
  | le_step (le_bag_get' hO hve)
  | le_step (le_bag_set hve)
  | le_step (le_bag_merge hO hve)
  | le_step (le_bag_add_all hO hve)
  | le_step (le_sub_bag' hO hve)
  | le_step (le_map_get' hO hve)
  | le_step (le_map_put hve)
  | le_step (le_map_without hO hve)
  | le_step (le_map_take hO hve)
  | exact le_map_get' hO hve
  | le_step (hcall _ (by assumption) _ _ _)
  | exact ih _ (by omega) _ (by assumption)
  | exact hcall _ (by assumption) _ _ _
  | exact le_construct_qf hP hcall _ _ _ _
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (qaFreeL_mem (by assumption) ha)
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
      (qaFreeL_mem (by assumption) ha)
  | split
  | (exfalso; omega)))

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n m : Int}
  {F : Id → Bool}

set_option maxHeartbeats 2000000 in
/-- Evaluation of an expression of `qaFree F`, with any answers, from `n` to `m ≥ n`, given it at
`n - 1` and `m - 1`. -/
theorem eval_step_qf (hO : O.Sound) (hP : QaProg F P) (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, qaFree F e = true →
      Le (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (m - 1) env e)) :
    ∀ e env, qaFree F e = true → Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) := by
  have hcall := le_call_qf (O := O) (qa := qa) (qa' := qa') hP hnm hpred
  have hve : ∀ a b, VeLe O P n m a b := Inox.Bridge.value_eq_mono_all hO hnm
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, qaFree F e = true →
      Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env hq
    cases e <;> simp at hs <;> simp only [qaFree, Bool.and_eq_true, Bool.false_eq_true] at hq <;>
      (try casesm* _ ∧ _) <;> rw [eval_with, eval_with]
    all_goals qf_auto

theorem eval_qf_k (hO : O.Sound) (hP : QaProg F P) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env, qaFree F e = true →
      Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e)
  | 0 => fun _ _ hn hnm => eval_step_qf hO hP hnm (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm =>
    eval_step_qf hO hP hnm (fun _ => eval_qf_k hO hP k _ _ (by omega) (by omega))

/-- An expression of `qaFree F` has the same result with any answers, unless the first is
`OutOfFuel`, with as much fuel or more. -/
theorem eval_qaFree (hO : O.Sound) (hP : QaProg F P) (hnm : n ≤ m) {e : Expr} (env : Env)
    (he : qaFree F e = true) :
    Le (eval_with O qa P g n env e) (eval_with O qa' P g m env e) :=
  eval_qf_k hO hP _ n m (Nat.le_refl _) hnm e env he

end

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {n : Int} {F : Id → Bool}

end

theorem lookup_sort_mem : ∀ {ss : List ADTSort} {s : Id} {srt : ADTSort},
    lookup_sort ss s = .Ok srt → srt ∈ ss
  | [], _, _, h => by simp [lookup_sort] at h
  | .Sort t a b c :: rest, s, srt, h => by
    simp only [lookup_sort] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_sort_mem h)

end Inox.QaFree
