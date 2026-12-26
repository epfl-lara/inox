/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SortTyping
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation that depends on type parameters only by what they resolve to

An expression that builds no lambda and no quantifier (`tyFree`) evaluates alike in two environments with the
same variables whose type parameters resolve to the same types (`TyAlike`): its type arguments only go to the
calls of functions, whose bodies are such expressions again, and to the types of the values that it
constructs, which are resolved. A lambda or a quantifier would hold its environment. The answers to questions are the same
on both sides.

So the truth of an invariant whose body, and those of the functions that it calls, are such expressions
depends only on what its type arguments resolve to (`invMoves`), as `Inox.Local.PlainSorts` asks of the
invariants of datatypes with type parameters.
-/

namespace Inox.TypeFree

open Inox.Semantics Inox.Local

variable {O : Oracle} {Q : Program}

/-! ## Type parameters that resolve alike -/

mutual
theorem _root_.Inox.Local.TyAlike.resolve (hO : O.Sound) {e1 e2 : List TypeBinding} (h : TyAlike O e1 e2) :
    ∀ T : Ty, O.resolve e1 T = O.resolve e2 T
  | .TypeParameter x => by
    rw [hO.resolve e1, hO.resolve e2]
    rcases h x with ⟨h1, h2⟩ | ⟨y, t, u, y', t', u', h1, h2, h3⟩ <;> simp only [h1, h2]
    exact h3
  | .TupleType ts => by rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve_all hO ts]
  | .SetType t => by rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve hO t]
  | .BagType t => by rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve hO t]
  | .MapType a b => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve hO a, h.resolve hO b]
  | .FunctionType ts t => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve_all hO ts, h.resolve hO t]
  | .ADTType s ts => by rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve_all hO ts]
  | .RefinementType x t p => by rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve hO t]
  | .PiType ps t => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve_params hO ps, h.resolve hO t]
  | .SigmaType ps t => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [h.resolve_params hO ps, h.resolve hO t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve e1, hO.resolve e2]
theorem _root_.Inox.Local.TyAlike.resolve_all (hO : O.Sound) {e1 e2 : List TypeBinding} (h : TyAlike O e1 e2) :
    ∀ ts : List Ty, O.resolve_all e1 ts = O.resolve_all e2 ts
  | [] => by rw [hO.resolve_all e1, hO.resolve_all e2]
  | t :: ts => by
    rw [hO.resolve_all e1, hO.resolve_all e2]; simp only [h.resolve hO t, h.resolve_all hO ts]
theorem _root_.Inox.Local.TyAlike.resolve_params (hO : O.Sound) {e1 e2 : List TypeBinding} (h : TyAlike O e1 e2) :
    ∀ ps : List Param, O.resolve_params e1 ps = O.resolve_params e2 ps
  | [] => by rw [hO.resolve_params e1, hO.resolve_params e2]
  | .Param x t :: ps => by
    rw [hO.resolve_params e1, hO.resolve_params e2]
    simp only [h.resolve hO t, h.resolve_params hO ps]
end

/-- Type arguments that resolve alike bind type parameters alike. -/
theorem tyAlike_bind (hO : O.Sound) {e1 e2 : List TypeBinding} : ∀ (ps : List Id) (ts1 ts2 : List Ty),
    O.resolve_all e1 ts1 = O.resolve_all e2 ts2 →
      TyAlike O (bind_types ps ts1 e1) (bind_types ps ts2 e2)
  | [], _, _, _ => fun x => .inl (by simp [bind_types, lookup_type])
  | _ :: _, [], [], _ => fun x => .inl (by simp [bind_types, lookup_type])
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by
    rw [hO.resolve_all e1, hO.resolve_all e2] at h
    simp at h
  | p :: ps, t1 :: ts1, t2 :: ts2, h => fun x => by
    rw [hO.resolve_all e1, hO.resolve_all e2] at h
    simp only [List.cons.injEq] at h
    simp only [bind_types, lookup_type]
    split
    · exact .inr ⟨_, _, _, _, _, _, rfl, rfl, h.1⟩
    · exact tyAlike_bind hO ps ts1 ts2 h.2 x

/-- A way to compare type arguments: `lit` are the types whose values may be literal sets, bags and maps, `args`
relates type arguments, once resolved, and `env` the environments whose types it takes as alike. -/
structure Rule (O : Oracle) where
  lit : Ty → Bool
  args : List Ty → List Ty → Prop
  env : List TypeBinding → List TypeBinding → Prop
  lits : ∀ {e1 e2}, env e1 e2 → ∀ t, lit t = true → O.resolve e1 t = O.resolve e2 t
  resolved : ∀ {e1 e2}, env e1 e2 → ∀ ts, args (O.resolve_all e1 ts) (O.resolve_all e2 ts)
  erased : ∀ {as bs}, args as bs → erase_all as = erase_all bs
  bind : ∀ {e1 e2} (ps : List Id) (ts1 ts2 : List Ty), args (O.resolve_all e1 ts1) (O.resolve_all e2 ts2) →
    env (bind_types ps ts1 e1) (bind_types ps ts2 e2)

/-- Type arguments that resolve to the same types. -/
def Rule.same (hO : O.Sound) : Rule O where
  lit _ := true
  args := Eq
  env := TyAlike O
  lits h t _ := h.resolve hO t
  resolved h ts := h.resolve_all hO ts
  erased h := h ▸ rfl
  bind ps ts1 ts2 h := tyAlike_bind hO ps ts1 ts2 h

/-! ## Expressions without lambdas and quantifiers -/

mutual
/-- The expression builds no lambda, quantifier or other proposition, calls functions of `F` and
constructs values with constructors of `C`, and sets, bags and maps of the types of `lit`. Uninterpreted
functions may be called at any type arguments, as their interpretations are looked up at the erasure of these. -/
def tyFree (lit : Ty → Bool) (F C : Id → Bool) : Expr → Bool
  | .Lambda _ _ | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .PropAssume _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => false
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .FunctionInvocation f _ es => F f && tyFrees lit F C es
  | .ADT c _ es => C c && tyFrees lit F C es
  | .Application f es => tyFree lit F C f && tyFrees lit F C es
  | .And es | .Or es | .Tuple es => tyFrees lit F C es
  | .UninterpretedCall _ _ es => tyFrees lit F C es
  | .FiniteSet es t => lit t && tyFrees lit F C es
  | .FiniteBag es t => lit t && tyFreePairs lit F C es
  | .FiniteMap es d t u => lit t && lit u && tyFreePairs lit F C es && tyFree lit F C d
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ => tyFree lit F C a
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b
  | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
  | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
    tyFree lit F C a && tyFree lit F C b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => tyFree lit F C a && tyFree lit F C b && tyFree lit F C c
  | .FPFMA a b c d => tyFree lit F C a && tyFree lit F C b && tyFree lit F C c && tyFree lit F C d
/-- `tyFree` of each expression. -/
def tyFrees (lit : Ty → Bool) (F C : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => tyFree lit F C e && tyFrees lit F C es
/-- `tyFree` of both expressions of each pair. -/
def tyFreePairs (lit : Ty → Bool) (F C : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => tyFree lit F C a && tyFree lit F C b && tyFreePairs lit F C es
end

/-- The functions of `F` give the same results at type arguments that resolve alike, at the fuel `n`. -/
def CallsAlike (r : Rule O) (qa : Question → Bool) (Q : Program) (F : Id → Bool) (n : Int) : Prop :=
  ∀ f, F f = true → ∀ ts1 ts2 e1 e2, r.args (O.resolve_all e1 ts1) (O.resolve_all e2 ts2) →
    ∀ vs, call_with O qa Q true n f ts1 e1 vs = call_with O qa Q true n f ts2 e2 vs

/-- The program checks the values of the constructors of `C` with invariants of `F`, if any. -/
def InvsOf (F C : Id → Bool) : Program → Prop
  | .Program _ cs ss _ _ _ => ∀ c, C c = true → ∀ c' s fs s' tps g eq,
    lookup_ctor cs c = .Ok (.Constructor c' s fs) → lookup_sort ss s = .Ok (.Sort s' tps (some g) eq) →
      F g = true

theorem construct_tys {r : Rule O} {qa : Question → Bool} {F C : Id → Bool} {n : Int}
    (hF : CallsAlike r qa Q F n) (hC : InvsOf F C Q) {e1 e2 : List TypeBinding} (h : r.env e1 e2)
    (w : List Binding) {c : Id} (hc : C c = true) (ts : List Ty) (vs : List Value) :
    construct_with O qa Q true n (.Env e1 w) c ts vs = construct_with O qa Q true n (.Env e2 w) c ts vs := by
  cases Q with
  | Program fs cs ss is eq ft =>
  have hr := r.erased (r.resolved h ts)
  simp only [construct_with, env_types, hr]
  split
  · next hl =>
    split
    · next hs =>
      split
      · rfl
      · rw [hF _ (hC c hc _ _ _ _ _ _ _ hl hs) ts ts e1 e2 (r.resolved h ts)]
    · rfl
    · rfl
  · rfl
  · rfl

/-- Types of `lit` resolve alike. -/
theorem Rule.lit_all (r : Rule O) (hO : O.Sound) {e1 e2 : List TypeBinding} (h : r.env e1 e2) :
    ∀ ts : List Ty, ts.all r.lit = true → O.resolve_all e1 ts = O.resolve_all e2 ts
  | [], _ => by rw [hO.resolve_all e1, hO.resolve_all e2]
  | t :: ts, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [hO.resolve_all e1, hO.resolve_all e2]
    simp only [r.lits h t hl.1, r.lit_all hO h ts hl.2]

section
set_option linter.unusedSectionVars false
variable {r : Rule O} (hO : O.Sound) {qa : Question → Bool} {F C : Id → Bool} {n : Int} (hF : CallsAlike r qa Q F n)
  (hC : InvsOf F C Q) {e1 e2 : List TypeBinding} (h : r.env e1 e2)
include hO hF hC h

mutual
/-- An expression of `tyFree` evaluates alike where the type parameters resolve alike. -/
theorem eval_tys : ∀ (e : Expr) (w : List Binding), tyFree r.lit F C e = true →
    eval_with O qa Q true n (.Env e1 w) e = eval_with O qa Q true n (.Env e2 w) e
  | .Lambda _ _, _, hf | .Forall _ _, _, hf | .PropAnd _, _, hf | .PropOr _, _, hf
  | .PropImplies _ _, _, hf | .PropNot _, _, hf | .PropEquals _ _, _, hf | .PropIf _ _ _, _, hf
  | .PropAssume _ _, _, hf | .ExtEquals _ _, _, hf | .ExtElementOfSet _ _, _, hf
  | .ExtSubsetOf _ _, _, hf => by simp [tyFree] at hf
  | .Variable _, _, _ | .Error, _, _ | .CharLiteral _, _, _ | .BVLiteral _ _ _, _, _
  | .IntegerLiteral _, _, _ | .FractionLiteral _ _, _, _ | .FPLiteral _ _ _, _, _
  | .BooleanLiteral _, _, _ | .StringLiteral _, _, _ | .UnitLiteral, _, _
  | .RoundNearestTiesToEven, _, _ | .RoundNearestTiesToAway, _, _ | .RoundTowardPositive, _, _
  | .RoundTowardNegative, _, _ | .RoundTowardZero, _, _ => by simp only [eval_with, env_vars]
  | .FunctionInvocation f ts es, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, evals_tys es w hf.2, env_types]
    split
    · exact hF f hf.1 _ _ _ _ (r.resolved h ts) _
    · rfl
    · rfl
  | .ADT c ts es, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, evals_tys es w hf.2, construct_tys hF hC h w hf.1]
  | .Application f es, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, eval_tys f w hf.1, evals_tys es w hf.2]
  | .UninterpretedCall f ts es, w, hf => by
    simp only [tyFree] at hf
    simp only [eval_with, evals_tys es w hf, env_types, r.erased (r.resolved h ts)]
  | .And es, w, hf => by
    simp only [tyFree] at hf
    simp only [eval_with, and_tys es w hf]
  | .Or es, w, hf => by
    simp only [tyFree] at hf
    simp only [eval_with, or_tys es w hf]
  | .Tuple es, w, hf => by
    simp only [tyFree] at hf
    simp only [eval_with, evals_tys es w hf]
  | .FiniteSet es t, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, evals_tys es w hf.2, env_types, r.lits h t hf.1]
  | .FiniteBag es t, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, bag_tys es w hf.2, env_types, r.lits h t hf.1]
  | .FiniteMap es d t u, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, map_tys es w hf.1.2, eval_tys d w hf.2, env_types, r.lits h t hf.1.1.1,
      r.lits h u hf.1.1.2]
  | .IsConstructor a _, w, hf | .ADTSelector a _, w, hf | .Not a, w, hf | .StringLength a, w, hf
  | .UMinus a, w, hf | .BVNot a, w, hf | .BVNarrowingCast a _, w, hf | .BVWideningCast a _, w, hf
  | .BVUnsignedToSigned a, w, hf | .BVSignedToUnsigned a, w, hf | .BVToInt a, w, hf
  | .IntToBV _ _ a, w, hf | .FPUMinus a, w, hf | .FPAbs a, w, hf | .FPFromBinary _ _ a, w, hf
  | .FPToReal a, w, hf | .FPIsZero a, w, hf | .FPIsInfinite a, w, hf | .FPIsNaN a, w, hf
  | .FPIsNegative a, w, hf | .FPIsPositive a, w, hf | .FPIsNormal a, w, hf | .FPIsSubnormal a, w, hf
  | .TupleSelect a _, w, hf => by
    simp only [tyFree] at hf
    simp only [eval_with, eval_bool_with, eval_int_with, eval_string_with, eval_tys a w hf]
  | .Let x a b, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, eval_tys a w hf.1, env_bind]
    split
    · exact eval_tys b _ hf.2
    · rfl
    · rfl
  | .Assume a b, w, hf | .Equals a b, w, hf | .Implies a b, w, hf | .StringConcat a b, w, hf
  | .Plus a b, w, hf | .Minus a b, w, hf | .Times a b, w, hf | .Division a b, w, hf
  | .Remainder a b, w, hf | .Modulo a b, w, hf | .LessThan a b, w, hf | .GreaterThan a b, w, hf
  | .LessEquals a b, w, hf | .GreaterEquals a b, w, hf | .BVAnd a b, w, hf | .BVOr a b, w, hf
  | .BVXor a b, w, hf | .BVShiftLeft a b, w, hf | .BVAShiftRight a b, w, hf
  | .BVLShiftRight a b, w, hf | .FPEquals a b, w, hf | .FPMax a b, w, hf | .FPMin a b, w, hf
  | .FPRound a b, w, hf | .Sqrt a b, w, hf | .FPCast _ _ a b, w, hf | .FPToBV _ _ a b, w, hf
  | .FPLessThan a b, w, hf | .FPGreaterThan a b, w, hf | .FPLessEquals a b, w, hf
  | .FPGreaterEquals a b, w, hf | .SetAdd a b, w, hf | .ElementOfSet a b, w, hf | .SubsetOf a b, w, hf
  | .SetIntersection a b, w, hf | .SetUnion a b, w, hf | .SetDifference a b, w, hf | .BagAdd a b, w, hf
  | .MultiplicityInBag a b, w, hf | .BagIntersection a b, w, hf | .BagUnion a b, w, hf
  | .BagDifference a b, w, hf | .MapApply a b, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, eval_bool_with, eval_string_with, eval_rm_with, eval_set_with,
      eval_bag_with, eval_tys a w hf.1, eval_tys b w hf.2]
  | .IfExpr a b c, w, hf | .SubString a b c, w, hf | .FPAdd a b c, w, hf | .FPSub a b c, w, hf
  | .FPMul a b c, w, hf | .FPDiv a b c, w, hf | .MapUpdated a b c, w, hf | .MapMerge a b c, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, eval_bool_with, eval_int_with, eval_string_with, eval_rm_with, eval_set_with,
      eval_tys a w hf.1.1, eval_tys b w hf.1.2, eval_tys c w hf.2]
  | .FPFMA a b c d, w, hf => by
    simp only [tyFree, Bool.and_eq_true] at hf
    simp only [eval_with, eval_rm_with, eval_tys a w hf.1.1.1, eval_tys b w hf.1.1.2,
      eval_tys c w hf.1.2, eval_tys d w hf.2]
theorem evals_tys : ∀ (es : List Expr) (w : List Binding), tyFrees r.lit F C es = true →
    eval_list_with O qa Q true n (.Env e1 w) es = eval_list_with O qa Q true n (.Env e2 w) es
  | [], _, _ => by simp only [eval_list_with]
  | e :: es, w, hf => by
    simp only [tyFrees, Bool.and_eq_true] at hf
    simp only [eval_list_with, eval_tys e w hf.1, evals_tys es w hf.2]
theorem and_tys : ∀ (es : List Expr) (w : List Binding), tyFrees r.lit F C es = true →
    eval_and_with O qa Q true n (.Env e1 w) es = eval_and_with O qa Q true n (.Env e2 w) es
  | [], _, _ => by simp only [eval_and_with]
  | e :: es, w, hf => by
    simp only [tyFrees, Bool.and_eq_true] at hf
    simp only [eval_and_with, eval_bool_with, eval_tys e w hf.1, and_tys es w hf.2]
theorem or_tys : ∀ (es : List Expr) (w : List Binding), tyFrees r.lit F C es = true →
    eval_or_with O qa Q true n (.Env e1 w) es = eval_or_with O qa Q true n (.Env e2 w) es
  | [], _, _ => by simp only [eval_or_with]
  | e :: es, w, hf => by
    simp only [tyFrees, Bool.and_eq_true] at hf
    simp only [eval_or_with, eval_bool_with, eval_tys e w hf.1, or_tys es w hf.2]
theorem bag_tys : ∀ (es : List ExprPair) (w : List Binding), tyFreePairs r.lit F C es = true → ∀ {acc},
    eval_bag_entries_with O qa Q true n (.Env e1 w) acc es =
      eval_bag_entries_with O qa Q true n (.Env e2 w) acc es
  | [], _, _, _ => by simp only [eval_bag_entries_with]
  | .ExprPair a b :: es, w, hf, _ => by
    simp only [tyFreePairs, Bool.and_eq_true] at hf
    simp only [eval_bag_entries_with, eval_int_with, eval_tys a w hf.1.1, eval_tys b w hf.1.2,
      bag_tys es w hf.2]
theorem map_tys : ∀ (es : List ExprPair) (w : List Binding), tyFreePairs r.lit F C es = true → ∀ {acc},
    eval_map_entries_with O qa Q true n (.Env e1 w) acc es =
      eval_map_entries_with O qa Q true n (.Env e2 w) acc es
  | [], _, _, _ => by simp only [eval_map_entries_with]
  | .ExprPair a b :: es, w, hf, _ => by
    simp only [tyFreePairs, Bool.and_eq_true] at hf
    simp only [eval_map_entries_with, eval_tys a w hf.1.1, eval_tys b w hf.1.2, map_tys es w hf.2]
end

end

/-! ## The functions of a program -/

/-- The bodies of the functions of `F` are of `tyFree`. -/
def BodiesFree (lit : Ty → Bool) (F C : Id → Bool) : Program → Prop
  | .Program fs _ _ _ _ _ => ∀ f, F f = true → ∀ f' tps ps pts r body,
    lookup_fun fs f = .Ok (.FunDef f' tps ps pts r body) → tyFree lit F C body = true

theorem calls_alike (r : Rule O) (hO : O.Sound) {qa : Question → Bool} {F C : Id → Bool} (hC : InvsOf F C Q)
    (hB : BodiesFree r.lit F C Q) : ∀ (m : Nat) (n : Int), n ≤ m → CallsAlike r qa Q F n
  | 0, n, hn => fun f _ ts1 ts2 e1 e2 _ vs => by
    have hn : n ≤ 0 := hn
    rw [call_with, call_with]
    simp only [hn, dite_true]
  | m + 1, n, hn => fun f hf ts1 ts2 e1 e2 h vs => by
    have ih := calls_alike (qa := qa) r hO hC hB m (n - 1) (by omega)
    cases Q with
    | Program fs cs ss is eq ft =>
    rw [call_with, call_with]
    split
    · rfl
    · dsimp only
      split
      · next hl =>
        split
        · exact eval_tys hO ih hC (r.bind _ ts1 ts2 h) _ _ (hB f hf _ _ _ _ _ _ hl)
        · rfl
        · rfl
      · rfl
      · rfl

/-- The truth of a function of `F` is the same at type arguments that the rule relates. -/
theorem inv_alike (r : Rule O) (hO : O.Sound) {F C : Id → Bool} (hC : InvsOf F C Q) (hB : BodiesFree r.lit F C Q) {g : Id}
    (hg : F g = true) {t1 t2 : List TypeBinding} {ts1 ts2 : List Ty}
    (h : r.args (O.resolve_all t1 ts1) (O.resolve_all t2 ts2)) (v : Value) (qa : Question → Bool) :
    O.rhsWith qa (.invariant_holds Q g ts1 t1 v) = O.rhsWith qa (.invariant_holds Q g ts2 t2 v) := by
  simp only [Oracle.rhsWith, decide_eq_decide]
  exact exists_congr fun n => by
    rw [calls_alike (qa := qa) r hO hC hB n.toNat n (by omega) g hg ts1 ts2 t1 t2 h [v]]

/-- The truth of an expression of `tyFree` is the same in environments that the rule relates. -/
theorem holds_alike (r : Rule O) (hO : O.Sound) {F C : Id → Bool} (hC : InvsOf F C Q) (hB : BodiesFree r.lit F C Q)
    {p : Expr} (hp : tyFree r.lit F C p = true) {e1 e2 : List TypeBinding} (h : r.env e1 e2) (w : List Binding)
    (qa : Question → Bool) : O.rhsWith qa (.holds Q (.Env e1 w) p) = O.rhsWith qa (.holds Q (.Env e2 w) p) := by
  simp only [Oracle.rhsWith, decide_eq_decide]
  exact exists_congr fun n => by
    rw [eval_tys hO (calls_alike (qa := qa) r hO hC hB n.toNat n (by omega)) hC h p w hp]

/-- The names among `F` of the functions of the program whose bodies are of `tyFree`, removing the others
until none is removed. The constructors are those of sorts without an invariant or with one of these. -/
def freeFuns (lit : Ty → Bool) (Q : Program) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, F =>
    let kept := F.filter (free F)
    if kept.length == F.length then F else freeFuns lit Q n kept
where
  free (F : List Id) (f : Id) : Bool :=
    match Q with
    | .Program fs cs ss _ _ _ =>
      match lookup_fun fs f with
      | .Ok (.FunDef _ _ _ _ _ body) => tyFree lit F.contains (ctorFree F cs ss) body
      | _ => true
  /-- Whether the values of the constructor are checked with an invariant of `F`, or with none. -/
  ctorFree (F : List Id) (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => match lookup_sort ss s with
      | .Ok (.Sort _ _ (some g) _) => F.contains g
      | _ => true
    | _ => true

/-- Whether an expression is of `tyFree`, with the functions of `freeFuns`. -/
def freeCheck (lit : Ty → Bool) (Q : Program) (p : Expr) : Bool :=
  match Q with
  | .Program fs cs ss _ _ _ =>
    let F := freeFuns lit Q (fs.length + 1) (fs.map fun | .FunDef f _ _ _ _ _ => f)
    tyFree lit F.contains (freeFuns.ctorFree F cs ss) p

/-- `freeFuns` reads only the functions, the constructors and the sorts of the program. -/
theorem freeFuns_same {lit : Ty → Bool} {fs cs ss is is' eq eq' ft ft'} : ∀ (n : Nat) (F : List Id),
    freeFuns lit (.Program fs cs ss is eq ft) n F = freeFuns lit (.Program fs cs ss is' eq' ft') n F
  | 0, _ => rfl
  | n + 1, F => by
    have hf : freeFuns.free lit (.Program fs cs ss is eq ft) F = freeFuns.free lit (.Program fs cs ss is' eq' ft') F := rfl
    simp only [freeFuns, hf,
      freeFuns_same (is := is) (is' := is') (eq := eq) (eq' := eq') (ft := ft) (ft' := ft') n]

theorem freeCheck_same {lit : Ty → Bool} {fs cs ss is is' eq eq' ft ft'} (p : Expr) :
    freeCheck lit (.Program fs cs ss is eq ft) p = freeCheck lit (.Program fs cs ss is' eq' ft') p := by
  simp only [freeCheck, freeFuns_same (is := is) (is' := is') (eq := eq) (eq' := eq') (ft := ft) (ft' := ft')]

theorem freeFuns_ok {lit : Ty → Bool} : ∀ (n : Nat) (F : List Id), freeFuns lit Q n F = [] ∨
    ∀ f ∈ freeFuns lit Q n F, freeFuns.free lit Q (freeFuns lit Q n F) f = true
  | 0, _ => .inl rfl
  | n + 1, F => by
    rw [freeFuns]
    split
    · next hl => exact .inr (List.length_filter_eq_length_iff.1 (beq_iff_eq.1 hl))
    · exact freeFuns_ok n _

theorem freeFuns_free (lit : Ty → Bool) (n : Nat) (F : List Id) : match Q with
    | .Program _ cs ss _ _ _ => InvsOf (freeFuns lit Q n F).contains (freeFuns.ctorFree (freeFuns lit Q n F) cs ss) Q ∧
      BodiesFree lit (freeFuns lit Q n F).contains (freeFuns.ctorFree (freeFuns lit Q n F) cs ss) Q := by
  have hall : ∀ f ∈ freeFuns lit Q n F, freeFuns.free lit Q (freeFuns lit Q n F) f = true :=
    (freeFuns_ok n F).elim (fun h => by simp [h]) id
  generalize freeFuns lit Q n F = F at hall ⊢
  cases Q with
  | Program fs cs ss is eq ft =>
  refine ⟨?_, ?_⟩
  · intro c hc c' s fs' s' tps g' eq' h1 h2
    simpa only [freeFuns.ctorFree, h1, h2] using hc
  · intro f hf f' tps ps pts r body h1
    have := hall f (List.contains_iff_mem.1 hf)
    simpa only [freeFuns.free, h1] using this

theorem freeFuns_alike (r : Rule O) (hO : O.Sound) {g : Id} (n : Nat) (F : List Id)
    (h : (freeFuns r.lit Q n F).contains g = true) {t1 t2 : List TypeBinding} {ts1 ts2 : List Ty}
    (ht : r.args (O.resolve_all t1 ts1) (O.resolve_all t2 ts2)) (v : Value) (qa : Question → Bool) :
    O.rhsWith qa (.invariant_holds Q g ts1 t1 v) = O.rhsWith qa (.invariant_holds Q g ts2 t2 v) := by
  have hF := freeFuns_free (Q := Q) r.lit n F
  cases Q
  exact inv_alike r hO hF.1 hF.2 h ht v qa

theorem freeCheck_alike (r : Rule O) (hO : O.Sound) {p : Expr} (h : freeCheck r.lit Q p = true)
    {e1 e2 : List TypeBinding} (he : r.env e1 e2) (w : List Binding) (qa : Question → Bool) :
    O.rhsWith qa (.holds Q (.Env e1 w) p) = O.rhsWith qa (.holds Q (.Env e2 w) p) := by
  cases Q with
  | Program fs cs ss is eq ft =>
  have hF := freeFuns_free (Q := .Program fs cs ss is eq ft) r.lit (fs.length + 1)
    (fs.map fun | .FunDef f _ _ _ _ _ => f)
  exact holds_alike r hO hF.1 hF.2 h he w qa

theorem freeFuns_sound (hO : O.Sound) {g : Id} (n : Nat) (F : List Id)
    (h : (freeFuns (fun _ => true) Q n F).contains g = true) : InvMoves O Q g :=
  fun _ _ _ _ ht v qa => freeFuns_alike (.same hO) hO n F h ht v qa

theorem freeCheck_sound (hO : O.Sound) {p : Expr} (h : freeCheck (fun _ => true) Q p = true) : HoldsMove O Q p :=
  fun _ _ he w qa => freeCheck_alike (.same hO) hO h he w qa

end Inox.TypeFree
