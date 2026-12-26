/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Substituting an expression for a variable

`subst x w n e` is `e` where the variable `x` is `w`, for the expressions without binders. Where
`w` has the value of `x`, the substituted expression has the value of `e`, for any assignment of
the truth of quantifiers and any graph (`subst_evalA`): the simplifications inline lets with it.

`substL` also takes expressions with lets and lambdas. A lambda that captures the variable keeps it,
bound by a let around the lambda, so that the closure is the same value: the lowering inlines with it
the lets of variables that lambdas capture (`substL_evalA`).
-/

namespace Inox.Simplified

open Inox.Semantics

/-- The pair of expressions `p` with `f` of each, or nothing. -/
def substPair (f : Expr → Option Expr) : ExprPair → Option ExprPair
  | .ExprPair k v =>
    match f k, f v with
    | some k', some v' => some (.ExprPair k' v')
    | _, _ => none

/-- `e` where the variable `x` is the expression `w`, `n` deep, or nothing: for the expressions
without binders, and, where `lam`, for those whose binders are lets of variables that `w` doesn't
read, and lambdas, which a let of `x` binds it in. -/
def substW (lam : Bool) (x : Id) (w : Expr) : Nat → Expr → Option Expr
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .Variable y => some (if y = x then w else .Variable y)
    | .IntegerLiteral i => some (.IntegerLiteral i)
    | .BooleanLiteral b => some (.BooleanLiteral b)
    | .FractionLiteral a b => some (.FractionLiteral a b)
    | .BVLiteral s k v => some (.BVLiteral s k v)
    | .CharLiteral c => some (.CharLiteral c)
    | .StringLiteral t => some (.StringLiteral t)
    | .UnitLiteral => some .UnitLiteral
    | .Error => some .Error
    | .Not a => (substW lam x w n a).map .Not
    | .UMinus a => (substW lam x w n a).map .UMinus
    | .IsConstructor a c => (substW lam x w n a).map (.IsConstructor · c)
    | .ADTSelector a f => (substW lam x w n a).map (.ADTSelector · f)
    | .Plus a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Plus a' b')
      | _, _ => none
    | .Minus a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Minus a' b')
      | _, _ => none
    | .Times a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Times a' b')
      | _, _ => none
    | .Division a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Division a' b')
      | _, _ => none
    | .Remainder a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Remainder a' b')
      | _, _ => none
    | .Modulo a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Modulo a' b')
      | _, _ => none
    | .LessThan a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.LessThan a' b')
      | _, _ => none
    | .GreaterThan a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.GreaterThan a' b')
      | _, _ => none
    | .LessEquals a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.LessEquals a' b')
      | _, _ => none
    | .GreaterEquals a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.GreaterEquals a' b')
      | _, _ => none
    | .Equals a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Equals a' b')
      | _, _ => none
    | .Implies a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Implies a' b')
      | _, _ => none
    | .Assume a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Assume a' b')
      | _, _ => none
    | .IfExpr c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.IfExpr c' a' b')
      | _, _, _ => none
    | .And es => (es.mapM (substW lam x w n)).map .And
    | .Or es => (es.mapM (substW lam x w n)).map .Or
    | .FunctionInvocation f tps es => (es.mapM (substW lam x w n)).map (.FunctionInvocation f tps)
    | .UninterpretedCall f tps es =>
      (es.mapM (substW lam x w n)).map (.UninterpretedCall f tps)
    | .ADT c tps es => (es.mapM (substW lam x w n)).map (.ADT c tps)
    | .Application f es =>
      match substW lam x w n f, es.mapM (substW lam x w n) with
      | some f', some es' => some (.Application f' es')
      | _, _ => none
    | .StringLength a => (substW lam x w n a).map .StringLength
    | .BVNot a => (substW lam x w n a).map .BVNot
    | .BVUnsignedToSigned a => (substW lam x w n a).map .BVUnsignedToSigned
    | .BVSignedToUnsigned a => (substW lam x w n a).map .BVSignedToUnsigned
    | .BVToInt a => (substW lam x w n a).map .BVToInt
    | .BVNarrowingCast a k => (substW lam x w n a).map (.BVNarrowingCast · k)
    | .BVWideningCast a k => (substW lam x w n a).map (.BVWideningCast · k)
    | .TupleSelect a k => (substW lam x w n a).map (.TupleSelect · k)
    | .IntToBV k s a => (substW lam x w n a).map (.IntToBV k s)
    | .StringConcat a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.StringConcat a' b')
      | _, _ => none
    | .BVAnd a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BVAnd a' b')
      | _, _ => none
    | .BVOr a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BVOr a' b')
      | _, _ => none
    | .BVXor a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BVXor a' b')
      | _, _ => none
    | .BVShiftLeft a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BVShiftLeft a' b')
      | _, _ => none
    | .BVAShiftRight a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BVAShiftRight a' b')
      | _, _ => none
    | .BVLShiftRight a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BVLShiftRight a' b')
      | _, _ => none
    | .ElementOfSet a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.ElementOfSet a' b')
      | _, _ => none
    | .SubsetOf a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.SubsetOf a' b')
      | _, _ => none
    | .SetAdd a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.SetAdd a' b')
      | _, _ => none
    | .MapApply a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.MapApply a' b')
      | _, _ => none
    | .SubString c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.SubString c' a' b')
      | _, _, _ => none
    | .Tuple es => (es.mapM (substW lam x w n)).map .Tuple
    | .SetUnion a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.SetUnion a' b')
      | _, _ => none
    | .SetIntersection a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.SetIntersection a' b')
      | _, _ => none
    | .SetDifference a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.SetDifference a' b')
      | _, _ => none
    | .BagAdd a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BagAdd a' b')
      | _, _ => none
    | .MultiplicityInBag a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.MultiplicityInBag a' b')
      | _, _ => none
    | .BagUnion a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BagUnion a' b')
      | _, _ => none
    | .BagIntersection a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BagIntersection a' b')
      | _, _ => none
    | .BagDifference a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.BagDifference a' b')
      | _, _ => none
    | .MapUpdated c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.MapUpdated c' a' b')
      | _, _, _ => none
    | .MapMerge c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.MapMerge c' a' b')
      | _, _, _ => none
    | .FiniteSet es T => (es.mapM (substW lam x w n)).map (.FiniteSet · T)
    | .FiniteBag ps T => (ps.mapM (substPair (substW lam x w n))).map (.FiniteBag · T)
    | .FiniteMap ps d K V =>
      match ps.mapM (substPair (substW lam x w n)), substW lam x w n d with
      | some ps', some d' => some (.FiniteMap ps' d' K V)
      | _, _ => none
    | .FPUMinus a => (substW lam x w n a).map .FPUMinus
    | .FPAbs a => (substW lam x w n a).map .FPAbs
    | .FPToReal a => (substW lam x w n a).map .FPToReal
    | .FPIsZero a => (substW lam x w n a).map .FPIsZero
    | .FPIsInfinite a => (substW lam x w n a).map .FPIsInfinite
    | .FPIsNaN a => (substW lam x w n a).map .FPIsNaN
    | .FPIsNegative a => (substW lam x w n a).map .FPIsNegative
    | .FPIsPositive a => (substW lam x w n a).map .FPIsPositive
    | .FPIsNormal a => (substW lam x w n a).map .FPIsNormal
    | .FPIsSubnormal a => (substW lam x w n a).map .FPIsSubnormal
    | .FPEquals a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPEquals a' b')
      | _, _ => none
    | .FPMax a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPMax a' b')
      | _, _ => none
    | .FPMin a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPMin a' b')
      | _, _ => none
    | .FPLessThan a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPLessThan a' b')
      | _, _ => none
    | .FPGreaterThan a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPGreaterThan a' b')
      | _, _ => none
    | .FPLessEquals a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPLessEquals a' b')
      | _, _ => none
    | .FPGreaterEquals a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPGreaterEquals a' b')
      | _, _ => none
    | .FPRound a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPRound a' b')
      | _, _ => none
    | .Sqrt a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.Sqrt a' b')
      | _, _ => none
    | .FPCast k s a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPCast k s a' b')
      | _, _ => none
    | .FPToBV k s a b =>
      match substW lam x w n a, substW lam x w n b with
      | some a', some b' => some (.FPToBV k s a' b')
      | _, _ => none
    | .FPFromBinary k s a => (substW lam x w n a).map (.FPFromBinary k s)
    | .FPAdd c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.FPAdd c' a' b')
      | _, _, _ => none
    | .FPSub c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.FPSub c' a' b')
      | _, _, _ => none
    | .FPMul c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.FPMul c' a' b')
      | _, _, _ => none
    | .FPDiv c a b =>
      match substW lam x w n c, substW lam x w n a, substW lam x w n b with
      | some c', some a', some b' => some (.FPDiv c' a' b')
      | _, _, _ => none
    | .Let z a b =>
      if lam && !decide (z = x) && !occurs_free z w then
        match substW lam x w n a, substW lam x w n b with
        | some a', some b' => some (.Let z a' b')
        | _, _ => none
      else none
    | .Lambda ps b =>
      if lam then
        some (if occurs_free x (.Lambda ps b) then .Let x w (.Lambda ps b) else .Lambda ps b)
      else none
    | _ => none

/-- `e` where the variable `x` is the expression `w`, for the expressions without binders, `n`
deep, or nothing. -/
abbrev subst (x : Id) (w : Expr) : Nat → Expr → Option Expr := substW false x w

/-- `e` where the variable `x` is the expression `w`, for the expressions whose binders are lets
and lambdas, `n` deep, or nothing. -/
abbrev substL (x : Id) (w : Expr) : Nat → Expr → Option Expr := substW true x w

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem subst_listA {lam : Bool} {x : Id} {w : Expr} {n : Nat} {fuel : Int} {env env' : Env}
    (ih : ∀ e e', substW lam x w n e = some e' → fevalA A G O P fuel env' e = fevalA A G O P fuel env e') :
    ∀ (es es' : List Expr), es.mapM (substW lam x w n) = some es' →
      feval_listA A G O P fuel env' es = feval_listA A G O P fuel env es' ∧
      feval_andA A G O P fuel env' es = feval_andA A G O P fuel env es' ∧
      feval_orA A G O P fuel env' es = feval_orA A G O P fuel env es'
  | [], es', h => by
    simp at h; subst h
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA]
    · rw [feval_andA, feval_andA]
    · rw [feval_orA, feval_orA]
  | a :: as, es', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a', ha, as', has, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := subst_listA ih as as' has
    have hae := ih a a' ha
    refine ⟨?_, ?_, ?_⟩
    · rw [feval_listA, feval_listA, hae, h1]
    · rw [feval_andA, feval_andA, feval_boolA, feval_boolA, hae, h2]
    · rw [feval_orA, feval_orA, feval_boolA, feval_boolA, hae, h3]

theorem substPair_spec {f : Expr → Option Expr} {p p' : ExprPair} (h : substPair f p = some p') :
    ∃ k v k' v', p = .ExprPair k v ∧ p' = .ExprPair k' v' ∧ f k = some k' ∧ f v = some v' := by
  cases p with
  | ExprPair k v =>
    simp only [substPair] at h
    split at h
    · next k' v' hk hv => cases h; exact ⟨k, v, k', v', rfl, rfl, hk, hv⟩
    · cases h

theorem subst_pairsA {lam : Bool} {x : Id} {w : Expr} {n : Nat} {fuel : Int} {env env' : Env}
    (ih : ∀ e e', substW lam x w n e = some e' → fevalA A G O P fuel env' e = fevalA A G O P fuel env e') :
    ∀ (ps ps' : List ExprPair), ps.mapM (substPair (substW lam x w n)) = some ps' →
      (∀ acc, feval_map_entriesA A G O P fuel env' acc ps = feval_map_entriesA A G O P fuel env acc ps') ∧
      ∀ acc, feval_bag_entriesA A G O P fuel env' acc ps = feval_bag_entriesA A G O P fuel env acc ps'
  | [], ps', h => by
    simp at h; subst h
    exact ⟨fun acc => by rw [feval_map_entriesA, feval_map_entriesA],
      fun acc => by rw [feval_bag_entriesA, feval_bag_entriesA]⟩
  | p :: ps, ps', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨p', hp, qs, hps, rfl⟩ := h
    obtain ⟨k, v, k', v', rfl, rfl, hk, hv⟩ := substPair_spec hp
    obtain ⟨h1, h2⟩ := subst_pairsA ih ps qs hps
    exact ⟨fun acc => by rw [feval_map_entriesA, feval_map_entriesA, ih _ _ hk, ih _ _ hv]; simp only [h1],
      fun acc => by
        rw [feval_bag_entriesA, feval_bag_entriesA, feval_intA, feval_intA, ih _ _ hk, ih _ _ hv]
        simp only [h2]⟩

theorem construct_typesA (fuel : Int) {env env' : Env} (h : env_types env' = env_types env)
    (c : Id) (tps : List Ty) (vs : List Value) :
    fconstructA A G O P fuel env' c tps vs = fconstructA A G O P fuel env c tps vs := by
  rw [fconstructA, fconstructA, h]

/-- The value of an expression doesn't depend on a variable that it doesn't read. -/
theorem fevalA_bind (hA : Inox.FLocal.ALocal A) {x : Id} {w : Expr} {fuel : Int} {env : Env}
    {v : Value} (hx : occurs_free x w = false) :
    fevalA A G O P fuel (env_bind env x v) w = fevalA A G O P fuel env w := by
  cases env
  refine (Inox.FLocal.flocal_all hA _).1 w (Nat.lt_succ_self _) _ _ _ _ fun z hz => ?_
  have : z ≠ x := fun he => by subst he; rw [hx] at hz; cases hz
  simp [lookup_var, this]

/-- Where the variables of `env'` are those of `env`, other than `x`, which is the value of `w`
in `env`, an expression has in `env'` the value of the expression where `x` is `w` in `env`. Where
the expression has binders, `w` has a value, and the evaluation reads only the free variables of
expressions (`ALocal`). -/
theorem subst_eval_genA {lam : Bool} {x : Id} {w : Expr} {fuel : Int}
    (hA : lam = true → Inox.FLocal.ALocal A) : ∀ (n : Nat) {env env' : Env},
    env_types env' = env_types env →
    (∀ y, fevalA A G O P fuel env' (.Variable y) =
      fevalA A G O P fuel env (if y = x then w else .Variable y)) →
    (lam = true → ∃ vw, fevalA A G O P fuel env w = .Ok vw) →
    ∀ e e', substW lam x w n e = some e' → fevalA A G O P fuel env' e = fevalA A G O P fuel env e'
  | 0, _, _, _, _, _, _, _, h => by simp [substW] at h
  | n + 1, env, env', htys, hvar, hwv, e, e', h => by
    have ih := subst_eval_genA hA n htys hvar hwv
    unfold substW at h
    split at h
    · next y =>
      cases h
      exact hvar y
    all_goals try (cases h; simp only [fevalA])
    all_goals try first
      | cases h
      | (obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
         first
           | (simp only [fevalA, feval_boolA, feval_stringA, feval_intA, ih _ _ ha])
           | (obtain ⟨l1, l2, l3⟩ := subst_listA ih _ _ ha
              first
                | (simp only [fevalA, l1, htys]; done)
                | (simp only [fevalA, l1, construct_typesA fuel htys]; done)
                | (simp only [fevalA]; exact l2)
                | (simp only [fevalA]; exact l3))
           | (simp only [fevalA, (subst_pairsA ih _ _ ha).2, htys]))
      | (split at h
         · next a' b' ha hb =>
           cases h
           first
             | (simp only [fevalA, feval_boolA, feval_stringA, feval_intA, feval_setA, feval_bagA,
                  feval_rmA, ih _ _ ha, ih _ _ hb]; done)
             | (simp only [fevalA, (subst_pairsA ih _ _ ha).1, ih _ _ hb, htys])
             | (simp only [fevalA, ih _ _ ha, (subst_listA ih _ _ hb).1])
         · cases h)
      | (split at h
         · next c' a' b' hc ha hb =>
           cases h
           simp only [fevalA, feval_boolA, feval_stringA, feval_intA, feval_setA, feval_rmA,
             ih _ _ hc, ih _ _ ha, ih _ _ hb]
         · cases h)
    · next z a b =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        obtain ⟨⟨hl, hzx⟩, hzw⟩ := hc
        split at h
        · next a' b' ha hb =>
          cases h
          simp only [fevalA, ih _ _ ha]
          cases fevalA A G O P fuel env a' with
          | Ok v =>
            -- the value of `w` doesn't depend on the variable of the let
            have hw : fevalA A G O P fuel (env_bind env z v) w = fevalA A G O P fuel env w :=
              fevalA_bind (hA hl) hzw
            refine subst_eval_genA hA n (by cases env; cases env'; exact htys) (fun y => ?_)
              (fun _ => by rw [hw]; exact hwv hl) _ _ hb
            by_cases hy : y = z
            · subst hy
              cases env; cases env'
              simp [fevalA, env_bind, env_vars, lookup_var, hzx]
            · have hb : ∀ env : Env, fevalA A G O P fuel (env_bind env z v) (.Variable y) =
                  fevalA A G O P fuel env (.Variable y) := fun env => by
                cases env
                simp [fevalA, env_bind, env_vars, lookup_var, hy]
              rw [hb, hvar]
              split
              · exact hw.symm
              · exact (hb _).symm
          | Stuck => rfl
          | OutOfFuel => rfl
        · cases h
      · cases h
    · next ps b =>
      split at h
      · next hl =>
        obtain ⟨vw, hvw⟩ := hwv hl
        -- what the lambda captures is what it captures where `x` is bound
        have hlk : ∀ y, lookup_var (env_vars env') y =
            lookup_var (env_vars (env_bind env x vw)) y := fun y => by
          have h1 := hvar y
          by_cases hy : y = x
          · subst hy
            rw [ite_eq_left rfl, hvw] at h1
            cases env
            simpa [fevalA, env_bind, env_vars, lookup_var] using h1
          · rw [ite_eq_right hy] at h1
            cases env
            simpa [fevalA, env_bind, env_vars, lookup_var, hy] using h1
        cases env with
        | Env tys vars =>
        cases env' with
        | Env tys' vars' =>
        cases htys
        simp only [env_bind, env_vars] at hlk
        split at h
        · cases h
          simp only [fevalA, hvw, env_bind, capture, Inox.Canon.sort_trim_eq fun z _ => hlk z]
        · next hx =>
          cases h
          simp only [fevalA, capture]
          rw [Inox.Canon.sort_trim_eq (v2 := vars) fun z hz => ?_]
          rw [hlk]
          have : z ≠ x := fun he => hx (he ▸ hz)
          simp [lookup_var, this]
      · cases h

/-- Where `w` has the value `vw`, an expression where the variable `x` is `vw` has the value of
the expression where `x` is `w`. -/
theorem substW_evalA {lam : Bool} (hA : lam = true → Inox.FLocal.ALocal A) {x : Id} {w : Expr}
    {fuel : Int} {env : Env} {vw : Value} (hw : fevalA A G O P fuel env w = .Ok vw)
    (n : Nat) (e e' : Expr) (h : substW lam x w n e = some e') :
    fevalA A G O P fuel (env_bind env x vw) e = fevalA A G O P fuel env e' :=
  subst_eval_genA hA n (by cases env; rfl) (fun y => by
    by_cases hy : y = x
    · subst hy
      cases env
      simp [fevalA, env_bind, env_vars, lookup_var, hw]
    · cases env
      simp [fevalA, env_bind, env_vars, lookup_var, hy]) (fun _ => ⟨vw, hw⟩) e e' h

/-- `substW_evalA` of `subst`. -/
theorem subst_evalA {x : Id} {w : Expr} {fuel : Int} {env : Env} {vw : Value}
    (hw : fevalA A G O P fuel env w = .Ok vw) (n : Nat) (e e' : Expr)
    (h : subst x w n e = some e') :
    fevalA A G O P fuel (env_bind env x vw) e = fevalA A G O P fuel env e' :=
  substW_evalA (by simp) hw n e e' h

/-- `substW_evalA` of `substL`. -/
theorem substL_evalA (hA : Inox.FLocal.ALocal A) {x : Id} {w : Expr} {fuel : Int} {env : Env}
    {vw : Value} (hw : fevalA A G O P fuel env w = .Ok vw) (n : Nat) (e e' : Expr)
    (h : substL x w n e = some e') :
    fevalA A G O P fuel (env_bind env x vw) e = fevalA A G O P fuel env e' :=
  substW_evalA (fun _ => hA) hw n e e' h

end

end Inox.Simplified
