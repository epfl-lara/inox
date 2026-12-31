/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
public import Inox.Scoped
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `drop-variables`

A quantifier over parameters that its body doesn't mention holds or fails as its body does, where
the types of the parameters have values (`dropCheck`): each instance of the quantifier is the
body in an environment that only adds the parameters, which the body doesn't read
(`ftruth_avoids`), and there is an instance. Inox's simplifier records the step as `unused` where
the types are among those that `Simplified.inhabited` knows to have values, and as
`drop-variables` otherwise, as for floating-point numbers, which have the value of `+0`.

The body is of a fragment that reads its variables only (`avoids`): literals, arithmetic,
comparisons, equalities, the connectives of Booleans, conditionals, assumptions, operations of
sets and applications; or of any form, lambdas and propositions included, where no parameter is
free in it (`offX`). Closures and propositions keep only the bindings of their free variables, so
such a body has the same result with the parameters bound in front of the environment as without
them (`ftruth_off`). `Steps/DropPart.lean` checks the steps that drop some of the parameters
only.
-/

namespace Inox.Steps.Drop

open Inox.Semantics Inox.Simplified Inox.Lowered

variable {Gs : Graph}

mutual
/-- The expression reads no variable of `X`, and is made of any non-binding, non-proposition
expression constructors (literals, rounding modes, errors, arithmetic, comparisons, equalities,
connectives of Booleans, conditionals, assumptions, bindings, operations of strings, bit vectors,
floating-point numbers, sets, bags, maps, tuples and constructors, applications and calls). -/
def avoids (X : List Id) : Expr → Bool
  | .Variable x => !X.contains x
  | .Error | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _ | .BVLiteral _ _ _
  | .FPLiteral _ _ _ | .CharLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => true
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .StringLength a | .BVNot a | .BVToInt a | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a
  | .FPFromBinary _ _ a | .FPToReal a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a => avoids X a
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b | .Equals a b | .Implies a b | .Assume a b | .Division a b | .Remainder a b
  | .Modulo a b | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b
  | .SetDifference a b | .SetAdd a b | .StringConcat a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b
  | .FPMin a b | .FPRound a b | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b
  | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b | .BagAdd a b
  | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .Let _ a b =>
    avoids X a && avoids X b
  | .IfExpr c a b | .SubString c a b | .FPAdd c a b | .FPSub c a b | .FPMul c a b | .FPDiv c a b
  | .MapUpdated c a b | .MapMerge c a b =>
    avoids X c && avoids X a && avoids X b
  | .FPFMA r a b c => avoids X r && avoids X a && avoids X b && avoids X c
  | .And es | .Or es | .Tuple es | .FiniteSet es _ | .FunctionInvocation _ _ es
  | .UninterpretedCall _ _ es | .ADT _ _ es => avoidsL X es
  | .FiniteBag es _ => avoidsP X es
  | .FiniteMap es d _ _ => avoidsP X es && avoids X d
  | .Application f args => avoids X f && avoidsL X args
  | _ => false
/-- `avoids` of each expression. -/
def avoidsL (X : List Id) : List Expr → Bool
  | [] => true
  | e :: es => avoids X e && avoidsL X es
/-- `avoids` of each expression pair. -/
def avoidsP (X : List Id) : List ExprPair → Bool
  | [] => true
  | .ExprPair k v :: es => avoids X k && avoids X v && avoidsP X es
end

theorem avoidsL_mem {X : List Id} : ∀ {es : List Expr} {a : Expr}, avoidsL X es = true →
    a ∈ es → avoids X a = true
  | [], _, _, hm => by simp at hm
  | e :: es, a, h, hm => by
    simp only [avoidsL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact avoidsL_mem h.2 hm

theorem avoidsP_mem {X : List Id} : ∀ {es : List ExprPair} {k v : Expr}, avoidsP X es = true →
    .ExprPair k v ∈ es → avoids X k = true ∧ avoids X v = true
  | [], _, _, _, hm => by simp at hm
  | .ExprPair k0 v0 :: es, k, v, h, hm => by
    simp only [avoidsP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq; exact h.1
    · exact avoidsP_mem h.2 hm

/-- A variable that bindings don't bind has the value that it has without them. -/
theorem lookup_append_out : ∀ (bs vars : List Binding) (x : Id), x ∉ Inox.Scoped.bkeys bs →
    lookup_var (append_env bs vars) x = lookup_var vars x
  | [], _, _, _ => by simp [append_env]
  | .Binding y w :: bs, vars, x, hx => by
    simp only [Inox.Scoped.bkeys, List.mem_cons, not_or] at hx
    simp only [append_env, lookup_var]
    split
    · next hxy => exact absurd hxy hx.1
    · exact lookup_append_out bs vars x hx.2

theorem pow2_pos' : ∀ (k : Nat) (n : Int), n.toNat = k → 0 < pow2 n
  | 0, n, h => by unfold pow2; simp [show n ≤ 0 by omega]
  | k + 1, n, h => by
    have := pow2_pos' k (n - 1) (by omega)
    unfold pow2
    simp [show ¬n ≤ 0 by omega]
    omega

theorem pow2_pos (n : Int) : 0 < pow2 n := pow2_pos' _ n rfl

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem andA_agree {env1 env2 : Env} : ∀ es : List Expr,
    (∀ a ∈ es, fevalA A G O P n env1 a = fevalA A G O P n env2 a) →
    feval_andA A G O P n env1 es = feval_andA A G O P n env2 es
  | [], _ => by simp only [feval_andA]
  | a :: es, h => by
    simp only [feval_andA, feval_boolA, h a List.mem_cons_self,
      andA_agree es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem orA_agree {env1 env2 : Env} : ∀ es : List Expr,
    (∀ a ∈ es, fevalA A G O P n env1 a = fevalA A G O P n env2 a) →
    feval_orA A G O P n env1 es = feval_orA A G O P n env2 es
  | [], _ => by simp only [feval_orA]
  | a :: es, h => by
    simp only [feval_orA, feval_boolA, h a List.mem_cons_self,
      orA_agree es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem listA_agree {env1 env2 : Env} : ∀ es : List Expr,
    (∀ a ∈ es, fevalA A G O P n env1 a = fevalA A G O P n env2 a) →
    feval_listA A G O P n env1 es = feval_listA A G O P n env2 es
  | [], _ => by simp only [feval_listA]
  | a :: es, h => by
    simp only [feval_listA, h a List.mem_cons_self,
      listA_agree es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem bagEntriesA_agree {env1 env2 : Env} : ∀ (acc : List BagEntry) (es : List ExprPair),
    (∀ k c, .ExprPair k c ∈ es →
      fevalA A G O P n env1 k = fevalA A G O P n env2 k ∧
      fevalA A G O P n env1 c = fevalA A G O P n env2 c) →
    feval_bag_entriesA A G O P n env1 acc es = feval_bag_entriesA A G O P n env2 acc es
  | _, [], _ => by simp only [feval_bag_entriesA]
  | _, .ExprPair k c :: es, h => by
    obtain ⟨hk, hc⟩ := h k c List.mem_cons_self
    have ih : ∀ acc2, feval_bag_entriesA A G O P n env1 acc2 es =
        feval_bag_entriesA A G O P n env2 acc2 es :=
      fun acc2 => bagEntriesA_agree acc2 es fun k' c' hm => h k' c' (List.mem_cons_of_mem _ hm)
    simp only [feval_bag_entriesA, feval_intA, hk, hc, ih]

theorem mapEntriesA_agree {env1 env2 : Env} : ∀ (acc : List MapEntry) (es : List ExprPair),
    (∀ k v, .ExprPair k v ∈ es →
      fevalA A G O P n env1 k = fevalA A G O P n env2 k ∧
      fevalA A G O P n env1 v = fevalA A G O P n env2 v) →
    feval_map_entriesA A G O P n env1 acc es = feval_map_entriesA A G O P n env2 acc es
  | _, [], _ => by simp only [feval_map_entriesA]
  | _, .ExprPair k v :: es, h => by
    obtain ⟨hk, hv⟩ := h k v List.mem_cons_self
    have ih : ∀ acc2, feval_map_entriesA A G O P n env1 acc2 es =
        feval_map_entriesA A G O P n env2 acc2 es :=
      fun acc2 => mapEntriesA_agree acc2 es fun k' v' hm => h k' v' (List.mem_cons_of_mem _ hm)
    simp only [feval_map_entriesA, hk, hv, ih]

/-- An expression of `avoids X` has the same result in environments whose variables outside `X`
have the same values. -/
theorem feval_avoids_gen {X : List Id} {tys : List TypeBinding} :
    ∀ e (vs vs' : List Binding), (∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) →
      avoids X e = true →
        fevalA A G O P n (.Env tys vs) e = fevalA A G O P n (.Env tys vs') e := by
  intro e
  induction hn : sizeOf e using Nat.strongRecOn generalizing e with
  | _ m ih =>
  intro vs vs' h
  cases e with
  | Error | IntegerLiteral _ | BooleanLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _
  | FPLiteral _ _ _ | CharLiteral _ | StringLiteral _ | UnitLiteral
  | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
  | RoundTowardNegative | RoundTowardZero => intro _; simp only [fevalA]
  | Variable z =>
    intro hp
    have hz : z ∉ X := by simpa [avoids] using hp
    simp only [fevalA, env_vars, h z hz]
  | Not a | UMinus a | IsConstructor a _ | ADTSelector a _ | TupleSelect a _ | StringLength a
  | BVNot a | BVToInt a =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, feval_boolA, feval_stringA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp]
  | BVNarrowingCast a _ | BVWideningCast a _ | BVUnsignedToSigned a | BVSignedToUnsigned a
  | FPUMinus a | FPAbs a | FPFromBinary _ _ a | FPToReal a | FPIsZero a | FPIsInfinite a
  | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a | FPIsSubnormal a =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp]
  | IntToBV _ _ a =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, feval_intA,
      ih _ (by subst hn; simp) a rfl vs vs' h hp]
  | Plus a b | Minus a b | Times a b | LessThan a b | GreaterThan a b | LessEquals a b
  | GreaterEquals a b | Equals a b | Implies a b | Assume a b | Division a b | Remainder a b
  | Modulo a b | ElementOfSet a b | SubsetOf a b | SetUnion a b | SetIntersection a b
  | SetDifference a b | SetAdd a b | StringConcat a b | BVAnd a b | BVOr a b | BVXor a b
  | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_boolA, feval_setA, feval_stringA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | FPEquals a b | FPMax a b | FPMin a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b
  | FPGreaterEquals a b | MapApply a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | FPRound a b | Sqrt a b | FPCast _ _ a b | FPToBV _ _ a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_rmA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | BagAdd a b | MultiplicityInBag a b | BagIntersection a b | BagUnion a b | BagDifference a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_bagA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | Let x a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1]
    split
    · next w _ =>
      simp only [env_bind]
      exact ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl _ _ (fun y hy => by
        simp only [lookup_var]
        split
        · rfl
        · exact h y hy) hp.2
    · rfl
    · rfl
  | IfExpr c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_boolA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | SubString c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_stringA, feval_intA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | FPAdd c a b | FPSub c a b | FPMul c a b | FPDiv c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_rmA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | MapUpdated c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | MapMerge c a b =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_setA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.2]
  | FPFMA r a b c =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, feval_rmA,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) r rfl vs vs' h hp.1.1.1,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) a rfl vs vs' h hp.1.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) b rfl vs vs' h hp.1.2,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) c rfl vs vs' h hp.2]
  | And es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA]
    exact andA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl vs vs' h (avoidsL_mem hp ha)
  | Or es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA]
    exact orA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
      a rfl vs vs' h (avoidsL_mem hp ha)
  | Tuple es | FiniteSet es _ | FunctionInvocation _ _ es | UninterpretedCall _ _ es =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, env_types,
      listA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl vs vs' h (avoidsL_mem hp ha)]
  | FiniteBag es _ =>
    intro hp
    simp only [avoids] at hp
    simp only [fevalA, env_types,
      bagEntriesA_agree List.nil es fun k c hm =>
        have hlt := List.sizeOf_lt_of_mem hm
        have ⟨hk, hc⟩ := avoidsP_mem hp hm
        ⟨ih _ (by subst hn; simp at hlt ⊢; omega) k rfl vs vs' h hk,
         ih _ (by subst hn; simp at hlt ⊢; omega) c rfl vs vs' h hc⟩]
  | FiniteMap es d _ _ =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, env_types,
      mapEntriesA_agree List.nil es fun k v hm =>
        have hlt := List.sizeOf_lt_of_mem hm
        have ⟨hk, hv⟩ := avoidsP_mem hp.1 hm
        ⟨ih _ (by subst hn; simp at hlt ⊢; omega) k rfl vs vs' h hk,
         ih _ (by subst hn; simp at hlt ⊢; omega) v rfl vs vs' h hv⟩,
      ih _ (by subst hn; first | (simp; done) | (simp; omega)) d rfl vs vs' h hp.2]
  | ADT c tps es =>
    intro hp
    simp only [avoids] at hp
    have hc : ∀ vals, fconstructA A G O P n (.Env tys vs) c tps vals =
        fconstructA A G O P n (.Env tys vs') c tps vals := by
      intro vals
      unfold fconstructA
      simp only [env_types]
    simp only [fevalA, hc,
      listA_agree es fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl vs vs' h (avoidsL_mem hp ha)]
  | Application f args =>
    intro hp
    simp only [avoids, Bool.and_eq_true] at hp
    simp only [fevalA, ih _ (by subst hn; first | (simp; done) | (simp; omega)) f rfl vs vs' h hp.1,
      listA_agree args fun a ha => ih _ (by subst hn; have := List.sizeOf_lt_of_mem ha; simp; omega)
        a rfl vs vs' h (avoidsL_mem hp.2 ha)]
  | _ => intro hp; simp [avoids] at hp

theorem feval_avoids {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) :
    ∀ e, avoids X e = true → fevalA A G O P n (.Env tys vs) e = fevalA A G O P n (.Env tys vs') e :=
  fun e hp => feval_avoids_gen e vs vs' h hp

/-- An expression of `avoids X` holds or fails alike in environments whose variables outside `X`
have the same values. -/
theorem ftruth_avoids {X : List Id} {tys : List TypeBinding} {vs vs' : List Binding}
    (h : ∀ x, x ∉ X → lookup_var vs x = lookup_var vs' x) {e : Expr} (hp : avoids X e = true) :
    ftruthA A G O P n (.Env tys vs) e = ftruthA A G O P n (.Env tys vs') e := by
  have hf : Inox.FMono.propForm e = false := by
    cases e <;> simp_all [avoids, Inox.FMono.propForm]
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf,
    feval_avoids h e hp]

end

mutual
/-- Decides whether `e` is a trivially constant Boolean expression (`BooleanLiteral`, `Not`,
`And`, `Or`, `Implies`, `IfExpr`, `Assume`) independent of the environment and oracle. -/
def trivBool : Expr → Option Bool
  | .BooleanLiteral b => some b
  | .Not a => (trivBool a).map (!·)
  | .And es => trivAnd es
  | .Or es => trivOr es
  | .Implies a b =>
    match trivBool a with
    | some false => some true
    | some true => trivBool b
    | none => none
  | .IfExpr c a b =>
    match trivBool c with
    | some true => trivBool a
    | some false => trivBool b
    | none => none
  | .Assume c a =>
    match trivBool c with
    | some true => trivBool a
    | _ => none
  | _ => none

def trivAnd : List Expr → Option Bool
  | [] => some true
  | e :: es =>
    match trivBool e with
    | some false => some false
    | some true => trivAnd es
    | none => none

def trivOr : List Expr → Option Bool
  | [] => some false
  | e :: es =>
    match trivBool e with
    | some true => some true
    | some false => trivOr es
    | none => none
end

/-- Whether `e` is trivially `true` in every environment and oracle. -/
def trivTrue (e : Expr) : Bool := trivBool e == some true

mutual
theorem trivBool_eval_with {O : Oracle} {P : Program} :
    ∀ (e : Expr) {b : Bool}, trivBool e = some b →
      ∀ (qa : Question → Bool) (fuel : Int) (env : Env),
        eval_with O qa P true fuel env e = .Ok (.BoolV b)
  | e, b, h, qa, fuel, env => by
    cases he : e with
    | BooleanLiteral b0 =>
      rw [he] at h; simp only [trivBool, Option.some.injEq] at h; subst h
      simp only [eval_with]
    | Not a =>
      rw [he] at h; simp only [trivBool] at h
      cases ha : trivBool a with
      | none => simp [ha] at h
      | some ba =>
        simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
        simp only [eval_with, eval_bool_with, trivBool_eval_with a ha qa fuel env]
    | And es =>
      rw [he] at h; simp only [trivBool] at h
      rw [eval_with]
      exact trivAnd_eval_with (O := O) (P := P) es h qa fuel env
    | Or es =>
      rw [he] at h; simp only [trivBool] at h
      rw [eval_with]
      exact trivOr_eval_with (O := O) (P := P) es h qa fuel env
    | Implies a c =>
      rw [he] at h; simp only [trivBool] at h
      cases ha : trivBool a with
      | none => simp [ha] at h
      | some ba =>
        cases ba with
        | false =>
          simp only [ha, Option.some.injEq] at h; subst h
          simp only [eval_with, eval_bool_with, trivBool_eval_with a ha qa fuel env,
            Bool.false_eq_true, ↓reduceDIte]
        | true =>
          simp only [ha] at h
          simp only [eval_with, eval_bool_with, trivBool_eval_with a ha qa fuel env,
            ↓reduceDIte, trivBool_eval_with c h qa fuel env]
    | IfExpr c a d =>
      rw [he] at h; simp only [trivBool] at h
      cases hc : trivBool c with
      | none => simp [hc] at h
      | some bc =>
        cases bc with
        | false =>
          simp only [hc] at h
          simp only [eval_with, eval_bool_with, trivBool_eval_with c hc qa fuel env,
            Bool.false_eq_true, ↓reduceDIte, trivBool_eval_with d h qa fuel env]
        | true =>
          simp only [hc] at h
          simp only [eval_with, eval_bool_with, trivBool_eval_with c hc qa fuel env,
            ↓reduceDIte, trivBool_eval_with a h qa fuel env]
    | Assume c a =>
      rw [he] at h; simp only [trivBool] at h
      cases hc : trivBool c with
      | none => simp [hc] at h
      | some bc =>
        cases bc with
        | false => simp [hc] at h
        | true =>
          simp only [hc] at h
          simp only [eval_with, eval_bool_with, trivBool_eval_with c hc qa fuel env,
            ↓reduceDIte, trivBool_eval_with a h qa fuel env]
    | _ => rw [he] at h; simp [trivBool] at h
termination_by e _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals (rw [he]; simp_wf)
  all_goals omega

theorem trivAnd_eval_with {O : Oracle} {P : Program} :
    ∀ (es : List Expr) {b : Bool}, trivAnd es = some b →
      ∀ (qa : Question → Bool) (fuel : Int) (env : Env),
        eval_and_with O qa P true fuel env es = .Ok (.BoolV b)
  | [], _, h, _, _, _ => by
    simp only [trivAnd, Option.some.injEq] at h; subst h
    rw [eval_and_with]
  | e :: es, b, h, qa, fuel, env => by
    simp only [trivAnd] at h
    cases he : trivBool e with
    | none => simp [he] at h
    | some be =>
      cases be with
      | false =>
        simp only [he, Option.some.injEq] at h; subst h
        rw [eval_and_with]
        simp only [eval_bool_with, trivBool_eval_with e he qa fuel env,
          Bool.false_eq_true, ↓reduceDIte]
      | true =>
        simp only [he] at h
        rw [eval_and_with]
        simp only [eval_bool_with, trivBool_eval_with e he qa fuel env, ↓reduceDIte]
        exact trivAnd_eval_with es h qa fuel env
termination_by es _ _ _ _ _ => sizeOf es
decreasing_by
  all_goals (simp_wf; omega)

theorem trivOr_eval_with {O : Oracle} {P : Program} :
    ∀ (es : List Expr) {b : Bool}, trivOr es = some b →
      ∀ (qa : Question → Bool) (fuel : Int) (env : Env),
        eval_or_with O qa P true fuel env es = .Ok (.BoolV b)
  | [], _, h, _, _, _ => by
    simp only [trivOr, Option.some.injEq] at h; subst h
    rw [eval_or_with]
  | e :: es, b, h, qa, fuel, env => by
    simp only [trivOr] at h
    cases he : trivBool e with
    | none => simp [he] at h
    | some be =>
      cases be with
      | true =>
        simp only [he, Option.some.injEq] at h; subst h
        rw [eval_or_with]
        simp only [eval_bool_with, trivBool_eval_with e he qa fuel env, ↓reduceDIte]
      | false =>
        simp only [he] at h
        rw [eval_or_with]
        simp only [eval_bool_with, trivBool_eval_with e he qa fuel env,
          Bool.false_eq_true, ↓reduceDIte]
        exact trivOr_eval_with es h qa fuel env
termination_by es _ _ _ _ _ => sizeOf es
decreasing_by
  all_goals (simp_wf; omega)
end

theorem holds_trivTrue_det {O : Oracle} {P : Program} (hO : O.Sound) (env : Env) {p : Expr}
    (h : trivTrue p = true) : O.Det (.holds P env p) true :=
  have _ := hO
  Oracle.Det.step fun qa _ => by
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    have hp : trivBool p = some true := by simp only [trivTrue, beq_iff_eq] at h; exact h
    exact ⟨0, .BoolV true, by
      simp [trivBool_eval_with (O := O) (P := P) p hp qa 0 env, value_holds_with]⟩

/-- A type whose witness is an `inert_expr` literal (`IntegerLiteral 0`, `BooleanLiteral true`,
`UnitLiteral`), extended through trivially-true refinements (`trivTrue`). -/
def inertWit : Ty → Option Expr
  | .IntegerType => some (.IntegerLiteral 0)
  | .BooleanType => some (.BooleanLiteral true)
  | .UnitType => some .UnitLiteral
  | .RefinementType _ u p => if trivTrue p then inertWit u else none
  | _ => none

theorem inertWit_mem {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    (wu = .IntegerLiteral 0 ∧ erase U = .IntegerType) ∨
    (wu = .BooleanLiteral true ∧ erase U = .BooleanType) ∨
    (wu = .UnitLiteral ∧ erase U = .UnitType) := by
  cases hU : U with
  | IntegerType => rw [hU] at h; cases h; exact .inl ⟨rfl, rfl⟩
  | BooleanType => rw [hU] at h; cases h; exact .inr (.inl ⟨rfl, rfl⟩)
  | UnitType => rw [hU] at h; cases h; exact .inr (.inr ⟨rfl, rfl⟩)
  | RefinementType _ u p =>
    rw [hU] at h; simp only [inertWit] at h
    split at h
    · exact inertWit_mem (U := u) h
    · cases h
  | _ => rw [hU] at h; simp [inertWit] at h
termination_by sizeOf U
decreasing_by rw [hU]; simp_wf; omega

theorem inertWit_inert {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    inert_expr wu = true := by
  rcases inertWit_mem h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem inertWit_pure {U : Ty} {wu : Expr} (h : inertWit U = some wu) (ss : List ADTSort) :
    pure_expr ss wu = true := by
  rcases inertWit_mem h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem inertWit_closed {U : Ty} {wu : Expr} (h : inertWit U = some wu) (x : Id) :
    occurs_free x wu = false := by
  rcases inertWit_mem h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

theorem inertWit_type_of {U : Ty} {wu : Expr} (h : inertWit U = some wu)
    (P : Program) (sub ctx : List Param) :
    type_of P [] sub ctx wu = some (erase U) := by
  cases P
  rcases inertWit_mem h with ⟨rfl, hU⟩ | ⟨rfl, hU⟩ | ⟨rfl, hU⟩ <;>
    (rw [hU]; unfold type_of; rfl)

theorem is_type_erase_inert {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    is_type (erase U) (some (erase U)) = true := by
  rcases inertWit_mem h with ⟨_, hU⟩ | ⟨_, hU⟩ | ⟨_, hU⟩ <;>
    (rw [hU]; simp [is_type])

mutual
/-- Helper predicate checking whether a single type has a provably valid value under `O.Sound`
without program-level constructor/invariant/admissibility information. -/
def inhabTy : Ty → Bool
  | .PropType => true
  | .UnitType => true
  | .CharType => true
  | .RealType => true
  | .StringType => true
  | .RoundingModeType => true
  | .BVType _ _ => true
  | .FPType _ _ => true
  | .SetType _ => true
  | .BagType _ => true
  | .RefinementType _ u p => if trivTrue p then inhabTy u else false
  | .FunctionType _ u => (inertWit u).isSome
  | .PiType _ u => (inertWit u).isSome
  | .MapType _ w => inhabTy w
  | .TupleType ts => inhabTys ts
  | .SigmaType ps tb => inhab ps && inhabTy tb
  | T => (witness T).isSome

def inhabTys : List Ty → Bool
  | [] => true
  | t :: ts => inhabTy t && inhabTys ts

/-- The types of the parameters have values: those of `Simplified.inhabited`, propositions,
floating-point numbers, primitive types (`Unit`, `Char`, `Real`, `String`, `BV`, `RoundingMode`),
empty sets and bags, trivially-true refinements (`trivTrue`), functions and dependent functions
(`FunctionType`/`PiType`) returning any `inertWit` type, maps with inhabited codomain, tuples, and
sigmas. -/
def inhab : List Param → Bool
  | [] => true
  | .Param _ T :: ps => inhabTy T && inhab ps
end

section
variable {O : Oracle} {P : Program}

theorem fp_typed (hO : O.Sound) (e s : Int) (env : Env) :
    O.Det (.has_type P env (.FPV e s 0) (.FPType e s)) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, fp_canonical, fp_nan, fp_frac, pow2_pos]

theorem real_typed (hO : O.Sound) (env : Env) :
    O.Det (.has_type P env (.RealV 0 1) .RealType) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    have ha : abs (0 : Int) = 0 := by decide
    have hg1 : gcd (1 : Int) 0 = 1 := by unfold gcd; simp
    have hg : gcd (0 : Int) 1 = 1 := by unfold gcd; simp [hg1]
    simp [Oracle.rhsWith, prim_has_type, ha, hg]

theorem bv_typed (hO : O.Sound) (s : Bool) (w : Int) (env : Env) :
    O.Det (.has_type P env (.BVV s w 0) (.BVType s w)) true :=
  have _ := hO
  Oracle.Det.leaf fun _ _ => by
    simp [Oracle.rhsWith, prim_has_type, pow2_pos]

open Classical in
theorem set_typed (hO : O.Sound) (u : Ty) (env : Env) :
    O.Det (.has_type P env (.SetV (O.resolve (env_types env) u) []) (.SetType u)) true :=
  have _ := hO
  Oracle.Det.step fun qa hqa => by
    have h0 : O.Det (.all_have_type P env [] u) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int, decide (distinct_values O P fuel [] = .Ok true) = true :=
      ⟨0, by simp [distinct_values]⟩
    simp only [Oracle.rhsWith, hqa _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]

open Classical in
theorem bag_typed (hO : O.Sound) (u : Ty) (env : Env) :
    O.Det (.has_type P env (.BagV (O.resolve (env_types env) u) []) (.BagType u)) true :=
  have _ := hO
  Oracle.Det.step fun qa hqa => by
    have h0 : O.Det (.bag_has_type P env [] u) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int,
        decide (distinct_values O P fuel (bag_elems []) = .Ok true) = true :=
      ⟨0, by simp [bag_elems, distinct_values]⟩
    simp only [Oracle.rhsWith, hqa _ _ h0, decide_eq_true hdis, decide_true, Bool.and_self]

open Classical in
theorem map_typed (hO : O.Sound) (u w : Ty) (d : Value) (env : Env)
    (hd : O.Det (.has_type P env d w) true) :
    O.Det (.has_type P env (.MapV (O.resolve (env_types env) u)
      (O.resolve (env_types env) w) [] d) (.MapType u w)) true :=
  have _ := hO
  Oracle.Det.step fun qa hqa => by
    have h0 : O.Det (.map_has_type P env [] u w) true := Oracle.Det.leaf fun _ _ => rfl
    have hdis : ∃ fuel : Int,
        decide (distinct_values O P fuel (map_keys []) = .Ok true) = true :=
      ⟨0, by simp [map_keys, distinct_values]⟩
    simp only [Oracle.rhsWith, hqa _ _ hd, hqa _ _ h0, decide_eq_true hdis, decide_true,
      Bool.and_self]

theorem holds_true_det (hO : O.Sound) (env : Env) :
    O.Det (.holds P env (.BooleanLiteral true)) true :=
  holds_trivTrue_det hO env rfl

theorem inertWit_typed (hO : O.Sound) {U : Ty} {wu : Expr} (h : inertWit U = some wu) :
    ∃ v, (∀ fuel env, eval O P true fuel env wu = .Ok v) ∧
         (∀ qa fuel env, eval_with O qa P true fuel env wu = .Ok v) ∧
         (∀ env', O.Det (.has_type P env' v U) true) ∧
         (∀ env', O.Det (.has_type P env' v (erase U)) true) := by
  cases hU : U with
  | IntegerType =>
    rw [hU] at h; cases h
    exact ⟨.IntV 0, fun _ _ => by simp only [eval], fun _ _ _ => by simp only [eval_with],
      fun _ => Oracle.Det.leaf fun _ _ => rfl, fun _ => Oracle.Det.leaf fun _ _ => rfl⟩
  | BooleanType =>
    rw [hU] at h; cases h
    exact ⟨.BoolV true, fun _ _ => by simp only [eval], fun _ _ _ => by simp only [eval_with],
      fun _ => Oracle.Det.leaf fun _ _ => rfl, fun _ => Oracle.Det.leaf fun _ _ => rfl⟩
  | UnitType =>
    rw [hU] at h; cases h
    exact ⟨.UnitV, fun _ _ => by simp only [eval], fun _ _ _ => by simp only [eval_with],
      fun _ => Oracle.Det.leaf fun _ _ => rfl, fun _ => Oracle.Det.leaf fun _ _ => rfl⟩
  | RefinementType _ u p =>
    rw [hU] at h; simp only [inertWit] at h
    split at h
    · next hp =>
      obtain ⟨v, hev, hevw, ht, hte⟩ := inertWit_typed hO (U := u) h
      exact ⟨v, hev, hevw, fun env' => Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ (ht env'), hqa _ _ (holds_trivTrue_det hO _ hp),
          Bool.and_self], hte⟩
    · cases h
  | _ => rw [hU] at h; simp [inertWit] at h
termination_by sizeOf U
decreasing_by rw [hU]; simp_wf; omega

theorem inertWit_resolve (hO : O.Sound) {U : Ty} {wu : Expr} (h : inertWit U = some wu)
    (tys : List TypeBinding) : erase (O.resolve tys U) = erase U := by
  cases hU : U with
  | IntegerType => rw [hO.resolve]
  | BooleanType => rw [hO.resolve]
  | UnitType => rw [hO.resolve]
  | RefinementType _ u p =>
    rw [hU] at h; simp only [inertWit] at h
    split at h
    · rw [← Inox.Semantics.erase_subst_resolve hO tys, subst_type,
        Inox.Semantics.erase_subst_resolve hO tys]
      exact inertWit_resolve hO (U := u) h tys
    · cases h
  | _ => rw [hU] at h; simp [inertWit] at h
termination_by sizeOf U
decreasing_by rw [hU]; simp_wf; omega

theorem resolve_params_length (hO : O.Sound) (tys : List TypeBinding) :
    ∀ ps : List Param, (O.resolve_params tys ps).length = ps.length
  | [] => by rw [hO.resolve_params]
  | .Param _ _ :: ps => by rw [hO.resolve_params]; simp [resolve_params_length hO tys ps]

theorem erase_params_length : ∀ ps : List Param, (erase_params ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [erase_params, erase_params_length ps]

open Classical in
theorem inertClosure_admitted (hO : O.Sound) {U : Ty} {wu : Expr} (hu : inertWit U = some wu)
    {Ts' : List Ty} {t : Ty} (heq : erase t = .FunctionType Ts' (erase U)) :
    admitted O P t (.ClosureV (witParams Ts') wu (.Env [] [])) = true := by
  have hadm0 : admissible O P (O.lambdas P) t (.ClosureV (witParams Ts') wu (.Env [] [])) = true := by
    unfold admissible
    refine decide_eq_true ⟨.ClosureV (witParams Ts') wu (.Env [] []), [], ?_⟩
    rw [Inox.Equivalent.eqv_refl, Bool.true_and, heq]
    have hwt : ∀ sub ctx, type_of P [] sub ctx wu = some (erase U) :=
      fun sub ctx => inertWit_type_of hu P sub ctx
    have hpu : ∀ ss, pure_expr ss wu = true := fun ss => inertWit_pure hu ss
    have hrd : ∀ ss, reads_declared ss (witParams Ts') wu = true := fun ss =>
      reads_declared_of_closed (inertWit_closed hu) _
    simp only [instances_ok, value_checks, no_type_bindings, param_types_wit, hpu, hrd,
      Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [Inox.Semantics.erase_subst_resolve_all hO [] Ts', Inox.Bridge.resolve_all_empty hO]
    exact ⟨rfl, .inl ⟨[], by simp [ctx_bound, ctx_covers, captured_typed, declared_params, hwt,
      Inox.Semantics.erase_erase, is_type]⟩⟩
  exact admitted_of_inert hadm0 (inertWit_inert hu)

open Classical in
theorem fn_inertWit_det (hO : O.Sound) (Ts : List Ty) {U : Ty} {wu : Expr}
    (hu : inertWit U = some wu) (env : Env) :
    ∃ v, O.Det (.has_type P env v (.FunctionType Ts U)) true := by
  cases env with
  | Env tys vars =>
  obtain ⟨r', _, hevw, hrt, hrte⟩ := inertWit_typed (P := P) hO hu
  let Ts' := erase_all (O.resolve_all tys Ts)
  have hlen : Ts'.length = Ts.length := by
    have h1 : ∀ ts : List Ty, (erase_all ts).length = ts.length := fun ts => by
      induction ts with
      | nil => rfl
      | cons _ ts ih => simp [erase_all, ih]
    have h2 : ∀ ts : List Ty, (O.resolve_all tys ts).length = ts.length := fun ts => by
      induction ts with
      | nil => rw [hO.resolve_all]
      | cons _ ts ih => rw [hO.resolve_all]; simp [ih]
    simp only [Ts', h1, h2]
  refine ⟨.ClosureV (witParams Ts') wu (.Env [] []), ?_⟩
  have hft : O.Det (.function_terminates P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) Ts) true :=
    Inox.Typing.function_terminates_of_body_det ((witParams_length Ts').trans hlen) fun qa env'' =>
      ⟨0, Int.le_refl 0, r', hevw qa 0 env''⟩
  have hU : erase (O.resolve tys U) = erase U := inertWit_resolve hO hu tys
  have hfh : O.Det (.function_has_type P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) Ts U) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    refine decide_eq_true (fun vs fuel' r => ?_)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases ha : apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs = .Ok r
    · right
      simp only [apply_with, hevw] at ha
      split at ha
      · cases ha
      · split at ha
        · cases ha
          simp only [env_types, env_vars, hU]
          exact ⟨.inr (hqa _ _ (hrte (.Env [] vars))), .inr (hqa _ _ (hrt (.Env tys vars)))⟩
        · cases ha
        · cases ha
    · left; exact ha
  apply Oracle.Det.step; intro qa hqa
  have hP : erase_all (O.resolve_all [] (param_types (witParams Ts'))) =
      erase_all (O.resolve_all tys Ts) := by
    simp only [param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
      Inox.Semantics.erase_all_erase_all]
  have heq : erase (O.resolve tys (.FunctionType Ts U)) = .FunctionType Ts' (erase U) := by
    rw [← Inox.Semantics.erase_subst_resolve hO tys, subst_type]
    simp only [erase, Inox.Semantics.erase_subst_resolve_all hO tys Ts,
      Inox.Semantics.erase_subst_resolve hO tys U, hU, Ts']
  have hadm := inertClosure_admitted (P := P) hO hu heq
  have hcg := hqa _ _ (Inox.Typing.congruent_of_inert_det hO (P := P) (ps := witParams Ts')
    (body := wu) (cenv := .Env [] []) (inertWit_inert hu))
  simp only [Oracle.rhsWith, env_types, hP, decide_true, Bool.true_and,
    hqa _ _ hfh, hqa _ _ hft, hcg, hadm]

open Classical in
theorem pi_inertWit_det (hO : O.Sound) (ps : List Param) {U : Ty} {wu : Expr}
    (hu : inertWit U = some wu) (env : Env) :
    ∃ v, O.Det (.has_type P env v (.PiType ps U)) true := by
  cases env with
  | Env tys vars =>
  obtain ⟨r', _, hevw, hrt, hrte⟩ := inertWit_typed (P := P) hO hu
  let Ts' := erase_params (O.resolve_params tys ps)
  have hlen : Ts'.length = ps.length := by
    simp only [Ts', erase_params_length, resolve_params_length hO tys ps]
  refine ⟨.ClosureV (witParams Ts') wu (.Env [] []), ?_⟩
  have hpt : O.Det (.pi_terminates P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) ps) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    split
    · rfl
    · simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      by_cases hl : vs.length = ps.length
      · obtain ⟨fuel, r, h⟩ := Inox.Typing.apply_ok_of_body (ps := witParams Ts') (cenv := .Env [] [])
          (fun qa env'' => ⟨0, Int.le_refl 0, r', hevw qa 0 env''⟩) qa (vs := vs)
          (by rw [hl, ← hlen, witParams_length])
        exact .inr ⟨fuel, r, by simpa using h⟩
      · exact .inl (hqa _ _ (Inox.Typing.params_have_types_len_det vs ps hl))
  have hU : erase (O.resolve tys U) = erase U := inertWit_resolve hO hu tys
  have hph : O.Det (.pi_has_type P (.Env tys vars) (.ClosureV (witParams Ts') wu (.Env [] [])) ps U) true := by
    apply Oracle.Det.step; intro qa hqa
    simp only [Oracle.rhsWith]
    refine decide_eq_true (fun vs fuel' r bs => ?_)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    by_cases ha : bind_all (param_ids ps) vs = .Ok bs ∧
        apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs = .Ok r
    · right
      have h2 := ha.2
      simp only [apply_with, hevw] at h2
      split at h2
      · cases h2
      · split at h2
        · cases h2
          simp only [env_types, env_vars, hU]
          exact ⟨.inr (hqa _ _ (hrte (.Env [] vars))),
            .inr (hqa _ _ (hrt (.Env tys (append_env bs vars))))⟩
        · cases h2
        · cases h2
    · left
      by_cases hb : bind_all (param_ids ps) vs = .Ok bs
      · have hne : apply_with O qa P true fuel' (.ClosureV (witParams Ts') wu (.Env [] [])) vs ≠ .Ok r :=
          fun hf => ha ⟨hb, hf⟩
        simp [hb, hne]
      · simp [hb]
  apply Oracle.Det.step; intro qa hqa
  have hP : erase_all (O.resolve_all [] (param_types (witParams Ts'))) =
      erase_params (O.resolve_params tys ps) := by
    simp only [param_types_wit, Inox.Bridge.resolve_all_empty hO, Ts',
      Inox.Semantics.erase_all_erase_params]
  have heq : erase (O.resolve tys (.PiType ps U)) = .FunctionType Ts' (erase U) := by
    rw [← Inox.Semantics.erase_subst_resolve hO tys, subst_type]
    simp only [erase, Inox.Semantics.erase_subst_resolve_params hO tys ps,
      Inox.Semantics.erase_subst_resolve hO tys U, hU, Ts']
  have hadm := inertClosure_admitted (P := P) hO hu heq
  have hcg := hqa _ _ (Inox.Typing.congruent_of_inert_det hO (P := P) (ps := witParams Ts')
    (body := wu) (cenv := .Env [] []) (inertWit_inert hu))
  simp only [Oracle.rhsWith, env_types, hP, decide_true, Bool.true_and,
    hqa _ _ hph, hqa _ _ hpt, hcg, hadm]

mutual
theorem inhabTy_det (hO : O.Sound) : ∀ (T : Ty), inhabTy T = true →
    ∀ env, ∃ v, O.Det (.has_type P env v T) true
  | .PropType, _, _ => ⟨.BoolV true, Oracle.Det.leaf fun _ _ => rfl⟩
  | .UnitType, _, _ => ⟨.UnitV, Oracle.Det.leaf fun _ _ => rfl⟩
  | .CharType, _, _ => ⟨.CharV 0, Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, prim_has_type]⟩
  | .RealType, _, env => ⟨.RealV 0 1, real_typed hO env⟩
  | .StringType, _, _ => ⟨.StringV [], Oracle.Det.leaf fun _ _ => rfl⟩
  | .RoundingModeType, _, _ => ⟨.RoundingModeV .RNE, Oracle.Det.leaf fun _ _ => rfl⟩
  | .BVType s w, _, env => ⟨.BVV s w 0, bv_typed hO s w env⟩
  | .FPType e s, _, env => ⟨.FPV e s 0, fp_typed hO e s env⟩
  | .SetType u, _, env => ⟨_, set_typed hO u env⟩
  | .BagType u, _, env => ⟨_, bag_typed hO u env⟩
  | .RefinementType _ u p, h, env => by
    simp only [inhabTy] at h
    split at h
    · next hp =>
      obtain ⟨v, hv⟩ := inhabTy_det hO u h env
      exact ⟨v, Oracle.Det.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ (holds_trivTrue_det hO _ hp),
          Bool.and_self]⟩
    · cases h
  | .FunctionType Ts U, h, env => by
    simp only [inhabTy, Option.isSome_iff_exists] at h
    obtain ⟨wu, hu⟩ := h
    exact fn_inertWit_det hO Ts hu env
  | .PiType ps U, h, env => by
    simp only [inhabTy, Option.isSome_iff_exists] at h
    obtain ⟨wu, hu⟩ := h
    exact pi_inertWit_det hO ps hu env
  | .MapType u w, h, env => by
    simp only [inhabTy] at h
    obtain ⟨d, hd⟩ := inhabTy_det hO w h env
    exact ⟨_, map_typed hO u w d env hd⟩
  | .TupleType ts, h, env => by
    simp only [inhabTy] at h
    obtain ⟨vs, hvs⟩ := inhabTys_det hO ts h env
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | .SigmaType ps tb, h, env => by
    simp only [inhabTy, Bool.and_eq_true] at h
    obtain ⟨vs, hvs⟩ := inhabSigma_det hO ps tb h.1 h.2 env
    exact ⟨.TupleV vs, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hvs]⟩
  | .IntegerType, h, env | .BooleanType, h, env | .TypeParameter _, h, env
  | .ADTType _ _, h, env => by
    simp only [inhabTy] at h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v, hv⟩ := witness_typed (P := P) hO hw (env_types env)
    exact ⟨v, hv env rfl⟩
termination_by T _ _ => sizeOf T
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem inhabTys_det (hO : O.Sound) : ∀ (ts : List Ty), inhabTys ts = true →
    ∀ env, ∃ vs, O.Det (.have_types P env vs ts) true
  | [], _, _ => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | t :: ts, h, env => by
    simp only [inhabTys, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTy_det hO t h.1 env
    obtain ⟨vs, hvs⟩ := inhabTys_det hO ts h.2 env
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by ts _ _ => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem inhabSigma_det (hO : O.Sound) : ∀ (ps : List Param) (tb : Ty),
    inhab ps = true → inhabTy tb = true → ∀ env,
    ∃ vs, O.Det (.sigma_has_type P env vs ps tb) true
  | [], tb, _, hto, env => by
    obtain ⟨v, hv⟩ := inhabTy_det hO tb hto env
    exact ⟨[v], Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hv]⟩
  | .Param x T :: ps, tb, hps, hto, env => by
    simp only [inhab, Bool.and_eq_true] at hps
    obtain ⟨v, hv⟩ := inhabTy_det hO T hps.1 env
    obtain ⟨vs, hvs⟩ := inhabSigma_det hO ps tb hps.2 hto (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩
termination_by ps tb _ _ _ => sizeOf ps + sizeOf tb
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Parameters of `inhab` have values of their types. -/
theorem inhab_vals_det (hO : O.Sound) : ∀ (ps : List Param), inhab ps = true →
    ∀ env, ∃ vs, O.Det (.params_have_types P env vs ps) true
  | [], _, env => ⟨[], Oracle.Det.leaf fun _ _ => rfl⟩
  | .Param x T :: ps, h, env => by
    simp only [inhab, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := inhabTy_det (P := P) hO T h.1 env
    obtain ⟨vs, hvs⟩ := inhab_vals_det hO ps h.2 (env_bind env x v)
    exact ⟨v :: vs, Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa _ _ hv, hqa _ _ hvs, Bool.and_self]⟩

theorem inhab_vals (hO : O.Sound) (ps : List Param) (h : inhab ps = true) (env : Env) :
    ∃ vs, O.params_have_types P env vs ps = true :=
  let ⟨vs, hvs⟩ := inhab_vals_det (P := P) hO ps h env; ⟨vs, hO.det hvs⟩

end

/-! ## Bodies of any form that read none of the variables

Closures and propositions keep only the bindings of their free variables, so an expression of any
form in which no variable of `X` is free has the same result in an environment with bindings of
`X` in front (`ftruth_off`): the two environments keep the same bindings for it. -/

/-- No variable of `X` is free in the expression. -/
def offX (X : List Id) (e : Expr) : Bool := X.all fun x => !occurs_free x e

theorem tr_skip {p : Id → Bool} : ∀ (bs : List Binding) (s : List Id) (l : List Binding),
    (∀ x ∈ Inox.Scoped.bkeys bs, p x = false) → Inox.Local.tr p s (bs ++ l) = Inox.Local.tr p s l
  | [], _, _, _ => rfl
  | .Binding y v :: bs, s, l, h => by
    have hy : p y = false := h y (by simp [Inox.Scoped.bkeys])
    simp only [List.cons_append, Inox.Local.tr, hy, Bool.false_eq_true, false_and, ite_false]
    rw [tr_skip bs (y :: s) l (fun x hx => h x (by simp [Inox.Scoped.bkeys, hx]))]
    refine Inox.Local.tr_seen l fun z hz => ?_
    have hne : z ≠ y := by intro e; subst e; rw [hy] at hz; cases hz
    rw [Inox.Local.mem_id_cons]; simp [hne]

/-- Bindings of variables of `X` in front of an environment keep the same bindings for an
expression in which none of them is free. -/
theorem agree_off {X : List Id} {e : Expr} (h : offX X e = true) (bs vars : List Binding)
    (hk : ∀ x ∈ Inox.Scoped.bkeys bs, x ∈ X) : Inox.Local.Agree e (append_env bs vars) vars := by
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq]
  refine tr_skip bs [] vars fun x hx => ?_
  have := List.all_eq_true.mp h x (hk x hx)
  simpa using this

/-- A binding of a variable that `p` doesn't take, after other bindings, keeps the same bindings
for `p`. -/
theorem tr_mid {p : Id → Bool} {z : Id} {w : Value} (hz : p z = false) :
    ∀ (B1 : List Binding) (s : List Id) (l : List Binding),
      Inox.Local.tr p s (B1 ++ .Binding z w :: l) = Inox.Local.tr p s (B1 ++ l)
  | [], s, l => tr_skip [.Binding z w] s l (by simp [Inox.Scoped.bkeys, hz])
  | .Binding y v :: B1, s, l => by simp only [List.cons_append, Inox.Local.tr, tr_mid hz B1 (y :: s) l]

/-- An expression in which `z` is not free holds or fails alike with a binding of `z` among the
bindings of the environment. -/
theorem feval_off_mid {z : Id} {e : Expr} (h : occurs_free z e = false) {tys : List TypeBinding}
    (B1 l : List Binding) (w : Value) (n : Int) :
    feval G O P n (.Env tys (append_env B1 (.Binding z w :: l))) e =
      feval G O P n (.Env tys (append_env B1 l)) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
  exact tr_mid h B1 [] l

theorem ftruth_off_mid {z : Id} {e : Expr} (h : occurs_free z e = false) {tys : List TypeBinding}
    (B1 l : List Binding) (w : Value) (n : Int) :
    ftruth G O P n (.Env tys (append_env B1 (.Binding z w :: l))) e =
      ftruth G O P n (.Env tys (append_env B1 l)) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq, Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
  exact tr_mid h B1 [] l

/-- An expression in which no variable of `X` is free holds or fails alike with bindings of `X`
in front of the environment. -/
theorem ftruth_off {X : List Id} {e : Expr} (h : offX X e = true) {tys : List TypeBinding}
    (bs vars : List Binding) (hk : ∀ x ∈ Inox.Scoped.bkeys bs, x ∈ X) (n : Int) :
    ftruth G O P n (.Env tys (append_env bs vars)) e = ftruth G O P n (.Env tys vars) e :=
  (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 e (Nat.lt_succ_self _) n tys _ _
    (agree_off h bs vars hk)

/-- `drop-variables`: a quantifier over parameters whose types have values, of a body that doesn't
read them, is its body. Where the functions are partial, the quantifier holds where its body is
stuck while the body doesn't, so Inox keeps it, and so does the checker (`TruthCheck.total`). -/
def dropCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall ps b => exprEq 1000 b t' && (avoids (param_ids ps) b || offX (param_ids ps) b) &&
    inhab ps
  | _ => false

theorem dropCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) (hpf : partialFns P = false)
    {Fs : List Fact}
    {t t' : Expr} (h : dropCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth Gs O P fuel env t = .Ok r → ∃ m, ftruth Gs O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropCheck at h
  split at h
  · next ps b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, hav⟩, hin⟩ := h
    rw [← exprEq_eq _ _ _ hb]
    rw [Inox.FMono.ftruth_forall] at ht
    have key : ∀ vs m, O.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps
        = true → ftinstance Gs O P m env ps vs b = ftruth Gs O P m env b := by
      intro vs m hvs
      obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) vs
        (by rw [param_ids_length]; exact params_length hO hvs)
      cases env with
      | Env tys vars =>
      simp only [ftinstanceA, hbs]
      rcases Bool.or_eq_true_iff.mp hav with hav | hav
      · exact ftruth_avoids (fun x hx => lookup_append_out bs vars x
          (by rw [Inox.Scoped.bind_all_keys hbs]; exact hx)) hav
      · exact ftruth_off hav bs vars (fun x hx => by rwa [Inox.Scoped.bind_all_keys hbs] at hx) m
    cases r with
    | false =>
      obtain ⟨vs, -, hvs, m, hm⟩ := (Inox.FLocal.asmC_false_iff hO).1 ht
      exact ⟨m, (key vs m hvs) ▸ hm⟩
    | true =>
      have hall := (Inox.FLocal.asmC_true_iff_total hO hpf).1 ht
      obtain ⟨vs, hvs⟩ := inhab_vals hO ps hin (capture env (.Forall ps (.BooleanLiteral true)))
      obtain ⟨m, hm⟩ := hall vs fun _ => hvs
      exact ⟨m, (key vs m hvs) ▸ hm⟩
  · cases h

end Inox.Steps.Drop
