/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Relation
public import Inox.Subst
public import Inox.Joined.FreeVars
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Lambdas named by variables

Where a variable `x` has the value of a lambda, an expression and the one with `x` in the place of
the lambda have the same value (`Naming.expr_eval`), and a proposition and the one with `x` in its
place hold and fail alike (`Naming.prop_truth`): under the binders that bind neither `x` nor a
variable that the lambda captures, and outside of other lambdas, whose closures hold their bodies.
So an input with a lambda is one with a variable of its type, which says nothing of what the lambda
captures. A variable that a let binds to an expression may have the value of the expression in the
environment already: the body of the let is then in its place (`Naming.out`).
-/

namespace Inox

open Inox.Semantics Inox.Subst

/-- The variable `x` in the place of the lambda `lam`, or, if `out`, of any expression `lam` that lets bind
to `x`, whose bodies are in their places, unless they are propositions. -/
structure Naming where
  x : Id
  lam : Expr
  out : Bool := false

/-- `y` is the variable, or one that the lambda captures. -/
def Naming.binds (N : Naming) (y : Id) : Bool := y == N.x || (Inox.Joined.fvE N.lam).contains y

mutual
/-- The expression with the variable in the place of the lambda, wherever it is evaluated. -/
def Naming.expr (N : Naming) : Expr → Expr
  | .Lambda ps b => if Inox.Lowered.exprEq 1000 (.Lambda ps b) N.lam then .Variable N.x else .Lambda ps b
  | .Let y x1 x2 =>
    if N.out && y == N.x && Inox.Lowered.exprEq 1000 x1 N.lam && !Inox.FMono.propForm (N.expr x2) then N.expr x2
    else .Let y (N.expr x1) (if N.binds y then x2 else N.expr x2)
  | .PropAssume p b => .PropAssume (if N.out then p else N.prop p) (N.expr b)
  | .Assume x0 x1 => .Assume (N.expr x0) (N.expr x1)
  | .Application x0 x1 => .Application (N.expr x0) (N.exprs x1)
  | .UninterpretedCall y0 x1 x2 => .UninterpretedCall y0 x1 (N.exprs x2)
  | .FunctionInvocation y0 x1 x2 => .FunctionInvocation y0 x1 (N.exprs x2)
  | .IfExpr x0 x1 x2 => .IfExpr (N.expr x0) (N.expr x1) (N.expr x2)
  | .ADT y0 x1 x2 => .ADT y0 x1 (N.exprs x2)
  | .IsConstructor x0 y0 => .IsConstructor (N.expr x0) y0
  | .ADTSelector x0 y0 => .ADTSelector (N.expr x0) y0
  | .Equals x0 x1 => .Equals (N.expr x0) (N.expr x1)
  | .And x0 => .And (N.exprs x0)
  | .Or x0 => .Or (N.exprs x0)
  | .Implies x0 x1 => .Implies (N.expr x0) (N.expr x1)
  | .Not x0 => .Not (N.expr x0)
  | .StringConcat x0 x1 => .StringConcat (N.expr x0) (N.expr x1)
  | .SubString x0 x1 x2 => .SubString (N.expr x0) (N.expr x1) (N.expr x2)
  | .StringLength x0 => .StringLength (N.expr x0)
  | .Plus x0 x1 => .Plus (N.expr x0) (N.expr x1)
  | .Minus x0 x1 => .Minus (N.expr x0) (N.expr x1)
  | .UMinus x0 => .UMinus (N.expr x0)
  | .Times x0 x1 => .Times (N.expr x0) (N.expr x1)
  | .Division x0 x1 => .Division (N.expr x0) (N.expr x1)
  | .Remainder x0 x1 => .Remainder (N.expr x0) (N.expr x1)
  | .Modulo x0 x1 => .Modulo (N.expr x0) (N.expr x1)
  | .LessThan x0 x1 => .LessThan (N.expr x0) (N.expr x1)
  | .GreaterThan x0 x1 => .GreaterThan (N.expr x0) (N.expr x1)
  | .LessEquals x0 x1 => .LessEquals (N.expr x0) (N.expr x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (N.expr x0) (N.expr x1)
  | .BVNot x0 => .BVNot (N.expr x0)
  | .BVAnd x0 x1 => .BVAnd (N.expr x0) (N.expr x1)
  | .BVOr x0 x1 => .BVOr (N.expr x0) (N.expr x1)
  | .BVXor x0 x1 => .BVXor (N.expr x0) (N.expr x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (N.expr x0) (N.expr x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (N.expr x0) (N.expr x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (N.expr x0) (N.expr x1)
  | .BVNarrowingCast x0 y0 => .BVNarrowingCast (N.expr x0) y0
  | .BVWideningCast x0 y0 => .BVWideningCast (N.expr x0) y0
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (N.expr x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (N.expr x0)
  | .BVToInt x0 => .BVToInt (N.expr x0)
  | .IntToBV y0 y1 x2 => .IntToBV y0 y1 (N.expr x2)
  | .FPEquals x0 x1 => .FPEquals (N.expr x0) (N.expr x1)
  | .FPAdd x0 x1 x2 => .FPAdd (N.expr x0) (N.expr x1) (N.expr x2)
  | .FPSub x0 x1 x2 => .FPSub (N.expr x0) (N.expr x1) (N.expr x2)
  | .FPUMinus x0 => .FPUMinus (N.expr x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (N.expr x0) (N.expr x1) (N.expr x2) (N.expr x3)
  | .FPMul x0 x1 x2 => .FPMul (N.expr x0) (N.expr x1) (N.expr x2)
  | .FPDiv x0 x1 x2 => .FPDiv (N.expr x0) (N.expr x1) (N.expr x2)
  | .FPAbs x0 => .FPAbs (N.expr x0)
  | .FPMax x0 x1 => .FPMax (N.expr x0) (N.expr x1)
  | .FPMin x0 x1 => .FPMin (N.expr x0) (N.expr x1)
  | .FPRound x0 x1 => .FPRound (N.expr x0) (N.expr x1)
  | .Sqrt x0 x1 => .Sqrt (N.expr x0) (N.expr x1)
  | .FPCast y0 y1 x2 x3 => .FPCast y0 y1 (N.expr x2) (N.expr x3)
  | .FPFromBinary y0 y1 x2 => .FPFromBinary y0 y1 (N.expr x2)
  | .FPToBV y0 y1 x2 x3 => .FPToBV y0 y1 (N.expr x2) (N.expr x3)
  | .FPToReal x0 => .FPToReal (N.expr x0)
  | .FPLessThan x0 x1 => .FPLessThan (N.expr x0) (N.expr x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (N.expr x0) (N.expr x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (N.expr x0) (N.expr x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (N.expr x0) (N.expr x1)
  | .FPIsZero x0 => .FPIsZero (N.expr x0)
  | .FPIsInfinite x0 => .FPIsInfinite (N.expr x0)
  | .FPIsNaN x0 => .FPIsNaN (N.expr x0)
  | .FPIsNegative x0 => .FPIsNegative (N.expr x0)
  | .FPIsPositive x0 => .FPIsPositive (N.expr x0)
  | .FPIsNormal x0 => .FPIsNormal (N.expr x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (N.expr x0)
  | .Tuple x0 => .Tuple (N.exprs x0)
  | .TupleSelect x0 y0 => .TupleSelect (N.expr x0) y0
  | .FiniteSet x0 y1 => .FiniteSet (N.exprs x0) y1
  | .FiniteBag x0 y1 => .FiniteBag (N.exprPairs x0) y1
  | .FiniteMap x0 x1 y2 y3 => .FiniteMap (N.exprPairs x0) (N.expr x1) y2 y3
  | .SetAdd x0 x1 => .SetAdd (N.expr x0) (N.expr x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (N.expr x0) (N.expr x1)
  | .SubsetOf x0 x1 => .SubsetOf (N.expr x0) (N.expr x1)
  | .SetIntersection x0 x1 => .SetIntersection (N.expr x0) (N.expr x1)
  | .SetUnion x0 x1 => .SetUnion (N.expr x0) (N.expr x1)
  | .SetDifference x0 x1 => .SetDifference (N.expr x0) (N.expr x1)
  | .BagAdd x0 x1 => .BagAdd (N.expr x0) (N.expr x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (N.expr x0) (N.expr x1)
  | .BagIntersection x0 x1 => .BagIntersection (N.expr x0) (N.expr x1)
  | .BagUnion x0 x1 => .BagUnion (N.expr x0) (N.expr x1)
  | .BagDifference x0 x1 => .BagDifference (N.expr x0) (N.expr x1)
  | .MapApply x0 x1 => .MapApply (N.expr x0) (N.expr x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (N.expr x0) (N.expr x1) (N.expr x2)
  | .MapMerge x0 x1 x2 => .MapMerge (N.expr x0) (N.expr x1) (N.expr x2)
  | e => e
termination_by e => (sizeOf e, 0)
/-- The proposition with the variable in the place of the lambda. -/
def Naming.prop (N : Naming) : Expr → Expr
  | .Forall ps b => .Forall ps (if N.out || (param_ids ps).any N.binds then b else N.prop b)
  | .PropAnd es => .PropAnd (N.props es)
  | .PropOr es => .PropOr (N.props es)
  | .PropImplies a b => .PropImplies (N.prop a) (N.prop b)
  | .PropNot a => .PropNot (N.prop a)
  | .PropEquals a b => .PropEquals (N.prop a) (N.prop b)
  | .PropIf c a b => .PropIf (N.prop c) (N.prop a) (N.prop b)
  | .ExtEquals a b => .ExtEquals (N.expr a) (N.expr b)
  | .ExtElementOfSet a b => .ExtElementOfSet (N.expr a) (N.expr b)
  | .ExtSubsetOf a b => .ExtSubsetOf (N.expr a) (N.expr b)
  | e => N.expr e
termination_by e => (sizeOf e, 1)
/-- `Naming.expr` of each expression. -/
def Naming.exprs (N : Naming) : List Expr → List Expr
  | [] => []
  | e :: es => N.expr e :: N.exprs es
termination_by es => (sizeOf es, 0)
/-- `Naming.prop` of each proposition. -/
def Naming.props (N : Naming) : List Expr → List Expr
  | [] => []
  | e :: es => N.prop e :: N.props es
termination_by es => (sizeOf es, 0)
/-- `Naming.expr` of both expressions of each pair. -/
def Naming.exprPairs (N : Naming) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: es => .ExprPair (N.expr a) (N.expr b) :: N.exprPairs es
termination_by es => (sizeOf es, 0)
end

section
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem Naming.feq_bag_entries {env env' : Env} {N : Naming} :
    ∀ {es : List ExprPair}, (∀ a b, .ExprPair a b ∈ es →
        feval G O P n env a = feval G O P n env' (N.expr a) ∧
        feval G O P n env b = feval G O P n env' (N.expr b)) → ∀ acc,
      feval_bag_entries G O P n env acc es = feval_bag_entries G O P n env' acc (N.exprPairs es)
  | [], _, acc => by rw [Naming.exprPairs, feval_bag_entriesA, feval_bag_entriesA]
  | .ExprPair a b :: rest, h, acc => by
    have ih := Naming.feq_bag_entries fun a b ha => h a b (List.mem_cons_of_mem _ ha)
    rw [Naming.exprPairs, feval_bag_entriesA, feval_bag_entriesA, (h a b List.mem_cons_self).1,
      feq_int (h a b List.mem_cons_self).2]
    simp only [ih]

theorem Naming.feq_map_entries {env env' : Env} {N : Naming} :
    ∀ {es : List ExprPair}, (∀ a b, .ExprPair a b ∈ es →
        feval G O P n env a = feval G O P n env' (N.expr a) ∧
        feval G O P n env b = feval G O P n env' (N.expr b)) → ∀ acc,
      feval_map_entries G O P n env acc es = feval_map_entries G O P n env' acc (N.exprPairs es)
  | [], _, acc => by rw [Naming.exprPairs, feval_map_entriesA, feval_map_entriesA]
  | .ExprPair a b :: rest, h, acc => by
    have ih := Naming.feq_map_entries fun a b ha => h a b (List.mem_cons_of_mem _ ha)
    rw [Naming.exprPairs, feval_map_entriesA, feval_map_entriesA, (h a b List.mem_cons_self).1,
      (h a b List.mem_cons_self).2]
    simp only [ih]

theorem Naming.feq_list {env env' : Env} {N : Naming} :
    ∀ {es : List Expr}, (∀ a ∈ es, feval G O P n env a = feval G O P n env' (N.expr a)) →
      feval_list G O P n env es = feval_list G O P n env' (N.exprs es)
  | [], _ => by rw [Naming.exprs, feval_listA, feval_listA]
  | e :: rest, h => by
    rw [Naming.exprs, feval_listA, feval_listA, h e List.mem_cons_self,
      Naming.feq_list fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem Naming.feq_and {env env' : Env} {N : Naming} :
    ∀ {es : List Expr}, (∀ a ∈ es, feval G O P n env a = feval G O P n env' (N.expr a)) →
      feval_and G O P n env es = feval_and G O P n env' (N.exprs es)
  | [], _ => by rw [Naming.exprs, feval_andA, feval_andA]
  | e :: rest, h => by
    rw [Naming.exprs, feval_andA, feval_andA, feq_bool (h e List.mem_cons_self),
      Naming.feq_and fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem Naming.feq_or {env env' : Env} {N : Naming} :
    ∀ {es : List Expr}, (∀ a ∈ es, feval G O P n env a = feval G O P n env' (N.expr a)) →
      feval_or G O P n env es = feval_or G O P n env' (N.exprs es)
  | [], _ => by rw [Naming.exprs, feval_orA, feval_orA]
  | e :: rest, h => by
    rw [Naming.exprs, feval_orA, feval_orA, feq_bool (h e List.mem_cons_self),
      Naming.feq_or fun a ha => h a (List.mem_cons_of_mem _ ha)]


theorem exprPair_sizes {es : List ExprPair} {s : Nat} (hs : sizeOf es < s)
    {a b : Expr} (hm : .ExprPair a b ∈ es) : sizeOf a < s ∧ sizeOf b < s := by
  have := List.sizeOf_lt_of_mem hm
  simp only [ExprPair.ExprPair.sizeOf_spec] at this
  omega

/-- The variable has the value of the expression with the fuel `n`, and with every fuel unless `out`. -/
def Naming.Holds (N : Naming) (G : Graph) (O : Oracle) (P : Program) (n : Int) (tys : List TypeBinding)
    (vs : List Binding) : Prop :=
  ∃ v, lookup_var vs N.x = .Ok v ∧ ∀ m, m = n ∨ N.out = false → feval G O P m (.Env tys vs) N.lam = .Ok v

theorem Naming.Holds.all {N : Naming} {tys : List TypeBinding} {vs : List Binding}
    (h : N.Holds G O P n tys vs) (ho : N.out = false) (m : Int) : N.Holds G O P m tys vs := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h1, fun k _ => h2 k (.inr ho)⟩

theorem Naming.Holds.agree {N : Naming} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : N.Holds G O P n tys vs) (hag : ∀ y, N.binds y = true → lookup_var vs' y = lookup_var vs y) :
    N.Holds G O P n tys vs' := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨v, (hag _ (by simp [Naming.binds])).trans h1, fun n hn => ?_⟩
  rw [← h2 n hn]
  exact Inox.FLocal.feval_local (fun z hz => hag z (by
    simp [Naming.binds, Inox.Joined.fvE_sound _ hz])) n

theorem Naming.Holds.cons {N : Naming} {tys : List TypeBinding} {vs : List Binding}
    (h : N.Holds G O P n tys vs) {y : Id} (hy : N.binds y = false) (w : Value) :
    N.Holds G O P n tys (.Binding y w :: vs) :=
  h.agree fun z hz => by
    simp only [lookup_var]
    exact dite_eq_right fun he : z = y => by rw [he, hy] at hz; cases hz

theorem Naming.Holds.append {N : Naming} {tys : List TypeBinding} {vs : List Binding}
    (h : N.Holds G O P n tys vs) : ∀ {ids : List Id} {us : List Value} {bs : List Binding},
      ids.any N.binds = false → bind_all ids us = .Ok bs → N.Holds G O P n tys (append_env bs vs)
  | [], [], _, _, hb => by cases hb; exact h
  | [], _ :: _, _, _, hb | _ :: _, [], _, _, hb => by simp [bind_all] at hb
  | x :: ids, u :: us, bs, hy, hb => by
    simp only [bind_all] at hb
    simp only [List.any_cons, Bool.or_eq_false_iff] at hy
    split at hb
    · next bs' hbs => cases hb; exact (h.append hy.2 hbs).cons hy.1 u
    · cases hb
    · cases hb

theorem Naming.expr_leaf (N : Naming) {e : Expr} (h : Inox.FMono.propForm e = false) :
    Inox.FMono.propForm (N.expr e) = false := by
  cases e <;> first
    | (simp [Inox.FMono.propForm] at h; done)
    | (simp only [Naming.expr]; first | rfl | (split <;> rfl))
    | (simp only [Naming.expr]
       split
       · next h => simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2
       · rfl)

theorem Naming.expr_prop (N : Naming) {e : Expr} (h : Inox.FMono.propForm e = true) :
    N.expr e = e := by
  cases e <;> first
    | (simp [Inox.FMono.propForm] at h; done)
    | (simp only [Naming.expr])

theorem Naming.prop_leaf (N : Naming) {e : Expr} (h : Inox.FMono.propForm e = false) :
    N.prop e = N.expr e := by
  cases e <;> first
    | (simp [Inox.FMono.propForm] at h; done)
    | (simp only [Naming.prop])

set_option hygiene false in
/-- One step of the proof of `Naming.eval_s`. -/
macro "naming_auto" : tactic => `(tactic| repeat' (first
  | rfl
  | rw [ih _ (by omega) _ _ (by first | exact hv | exact hv.cons (by simpa using by assumption) _)]
  | rw [feq_bool (ih _ (by omega) _ _ hv)]
  | rw [feq_int (ih _ (by omega) _ _ hv)]
  | rw [feq_rm (ih _ (by omega) _ _ hv)]
  | rw [feq_string (ih _ (by omega) _ _ hv)]
  | rw [feq_set (ih _ (by omega) _ _ hv)]
  | rw [feq_bag (ih _ (by omega) _ _ hv)]
  | rw [Naming.feq_bag_entries (N := N) fun a b ha => hpair _ (by omega) a b ha]
  | rw [Naming.feq_map_entries (N := N) fun a b ha => hpair _ (by omega) a b ha]
  | rw [Naming.feq_list (N := N) fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv]
  | rw [Naming.feq_and (N := N) fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv]
  | rw [Naming.feq_or (N := N) fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv]
  | split
  | contradiction
  | (exfalso; omega)))

theorem Naming.truth_all {N : Naming} {env : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ftruth G O P n env a = ftruth G O P n env (N.prop a)) →
      ftruth_all G O P n env es = ftruth_all G O P n env (N.props es)
  | [], _ => by rw [Naming.props]
  | e :: rest, h => by
    rw [Naming.props, ftruth_allA, ftruth_allA, h e List.mem_cons_self,
      Naming.truth_all fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem Naming.truth_any {N : Naming} {env : Env} : ∀ {es : List Expr},
    (∀ a ∈ es, ftruth G O P n env a = ftruth G O P n env (N.prop a)) →
      ftruth_any G O P n env es = ftruth_any G O P n env (N.props es)
  | [], _ => by rw [Naming.props]
  | e :: rest, h => by
    rw [Naming.props, ftruth_anyA, ftruth_anyA, h e List.mem_cons_self,
      Naming.truth_any fun a ha => h a (List.mem_cons_of_mem _ ha)]

set_option maxHeartbeats 4000000 in
theorem Naming.eval_s (hO : O.Sound) {N : Naming} : ∀ s, ∀ e : Expr, sizeOf e < s →
    (∀ (n : Int) tys vs, N.Holds G O P n tys vs →
      feval G O P n (.Env tys vs) e = feval G O P n (.Env tys vs) (N.expr e)) ∧
    (∀ (n : Int) tys vs, N.Holds G O P n tys vs →
      ftruth G O P n (.Env tys vs) e = ftruth G O P n (.Env tys vs) (N.prop e)) := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih0 =>
    intro e hs
    have hE : ∀ (n : Int) tys vs, N.Holds G O P n tys vs →
        feval G O P n (.Env tys vs) e = feval G O P n (.Env tys vs) (N.expr e) := by
      intro n tys vs hv
      have ih := fun e hs tys vs hv => (ih0 e hs).1 n tys vs hv
      have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ a b, .ExprPair a b ∈ es →
          feval G O P n (.Env tys vs) a = feval G O P n (.Env tys vs) (N.expr a) ∧
          feval G O P n (.Env tys vs) b = feval G O P n (.Env tys vs) (N.expr b) := by
        intro es hes a b hm
        have h := exprPair_sizes hes hm
        exact ⟨ih a h.1 _ _ hv, ih b h.2 _ _ hv⟩
      by_cases hp : Inox.FMono.propForm e = true
      · rw [N.expr_prop hp]
      cases e
      case Lambda ps b =>
        simp only [Naming.expr]
        split
        · next h =>
          rw [Inox.Lowered.exprEq_eq _ _ _ h]
          obtain ⟨v, h1, h2⟩ := hv
          rw [h2 n (.inl rfl), fevalA]
          exact h1.symm
        · rfl
      case PropAssume p b =>
        simp only [Expr.PropAssume.sizeOf_spec] at hs
        simp only [Naming.expr]
        split
        · rw [fevalA, fevalA, ih b (by omega) _ _ hv]
        · next ho =>
          rw [fevalA, fevalA, ih b (by omega) _ _ hv,
            asmC_as_congr hO (p' := N.prop p) fun r => by
              simp only [(ih0 p (by omega)).2 _ tys vs (hv.all (by simpa using ho) _)]]
      case Let y a b =>
        simp only [Expr.Let.sizeOf_spec] at hs
        simp only [Naming.expr]
        split
        · next h =>
          -- the variable has the value that the let binds it to
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨-, rfl⟩, he⟩, -⟩ := h
          obtain ⟨v, h1, h2⟩ := id hv
          rw [fevalA, Inox.Lowered.exprEq_eq _ _ _ he, h2 n (.inl rfl), ← ih b (by omega) _ _ hv]
          refine Inox.FLocal.feval_local (fun z _ => ?_) n
          rw [lookup_var]
          split
          · next hz => rw [hz, h1]
          · rfl
        rw [fevalA, fevalA, ih a (by omega) _ _ hv]
        split
        · split
          · rfl
          · next hb => simp only [env_bind]; rw [ih b (by omega) _ _ (hv.cons (by simpa using hb) _)]
        · rfl
        · rfl
      all_goals (try (exfalso; exact hp rfl))
      all_goals (simp at hs)
      all_goals (simp only [Naming.expr])
      all_goals (first | done | (rw [fevalA, fevalA]; (try simp only [env_types])))
      all_goals naming_auto
    refine ⟨hE, fun n tys vs hv => ?_⟩
    have ihT := fun e hs => (ih0 e hs).2 n tys vs hv
    have ihE := fun e hs => (ih0 e hs).1 n tys vs hv
    by_cases hp : Inox.FMono.propForm e = false
    · rw [N.prop_leaf hp]
      exact ftruth_leaf_eq hp (N.expr_leaf hp) (hE n tys vs hv)
    cases e <;> try (exfalso; exact hp rfl)
    case Forall ps b =>
      simp only [Expr.Forall.sizeOf_spec] at hs
      simp only [Naming.prop]
      split
      · rfl
      next hb =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hb
      obtain ⟨ho, hb⟩ := hb
      have hi : ∀ {us bs}, bind_all (param_ids ps) us = .Ok bs →
          N.Holds G O P n tys (append_env bs vs) := fun hbs =>
        hv.append hb hbs
      rw [ftruthA, ftruthA, asmC_congr hO (b' := N.prop b)]
      · intro us r
        simp only [ftinstanceA]
        cases hbs : bind_all (param_ids ps) us with
        | Stuck => simp
        | OutOfFuel => simp
        | Ok bs => simp only [(ih0 b (by omega)).2 _ tys _ ((hi hbs).all ho _)]
      · intro us
        simp only [finstanceA]
        cases hbs : bind_all (param_ids ps) us with
        | Stuck => simp
        | OutOfFuel => simp
        | Ok bs =>
          by_cases hpb : Inox.FMono.propForm b = false
          · simp only [N.prop_leaf hpb, (ih0 b (by omega)).1 _ tys _ ((hi hbs).all ho _)]
          · -- a proposition evaluates to itself
            cases b <;> first
              | (exfalso; exact hpb rfl)
              | simp only [Naming.prop, fevalA, reduceCtorEq]
    all_goals (simp at hs)
    case PropAnd es =>
      rw [Naming.prop, ftruthA, ftruthA, Naming.truth_all fun a ha => ihT a (by
        have := List.sizeOf_lt_of_mem ha; omega)]
    case PropOr es =>
      rw [Naming.prop, ftruthA, ftruthA, Naming.truth_any fun a ha => ihT a (by
        have := List.sizeOf_lt_of_mem ha; omega)]
    case PropImplies a b =>
      rw [Naming.prop, ftruthA, ftruthA, ihT a (by omega), ihT b (by omega)]
    case PropNot a => rw [Naming.prop, ftruthA, ftruthA, ihT a (by omega)]
    case PropEquals a b =>
      rw [Naming.prop, ftruthA, ftruthA, ihT a (by omega), ihT b (by omega)]
    case PropIf c a b =>
      rw [Naming.prop, ftruthA, ftruthA, ihT a (by omega), ihT b (by omega), ihT c (by omega)]
    case ExtEquals a b | ExtElementOfSet a b | ExtSubsetOf a b =>
      rw [Naming.prop, ftruthA, ftruthA, ihE a (by omega), ihE b (by omega)]

/-- An expression has the value of the one where the variable names the lambda. -/
theorem Naming.expr_eval (hO : O.Sound) {N : Naming} {tys : List TypeBinding} {vs : List Binding}
    {n : Int} (h : N.Holds G O P n tys vs) (e : Expr) :
    feval G O P n (.Env tys vs) e = feval G O P n (.Env tys vs) (N.expr e) :=
  (Naming.eval_s hO _ e (Nat.lt_succ_self _)).1 n tys vs h

/-- A proposition holds, and fails, where the one where the variable names the lambda does. -/
theorem Naming.prop_truth (hO : O.Sound) {N : Naming} {tys : List TypeBinding} {vs : List Binding}
    {n : Int} (h : N.Holds G O P n tys vs) (e : Expr) :
    ftruth G O P n (.Env tys vs) e = ftruth G O P n (.Env tys vs) (N.prop e) :=
  (Naming.eval_s hO _ e (Nat.lt_succ_self _)).2 n tys vs h

end

end Inox
