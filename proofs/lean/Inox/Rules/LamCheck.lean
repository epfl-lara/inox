/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.EqualityCheck
import Inox.Rules.LamModel
import Inox.Rules.LamEquality
import Inox.Rules.AppInj
import Inox.Extensional

/-!
# Soundness of the lambda rule checks in the intended model

Decidable recognizers and intended-model soundness proofs (`IntendedL` / `Intended`) for:

- `Unfold` of a lambda application (`lam_unfold` / `lam_unfold_intended`, discharging `AppInj`
  via `appInj_classes`);
- `DispatchFailure` of a lambda (`lam_fails`, with failure bodies checked via `failT_spec`);
- extensional `LambdaEquality` (`lam_eq_ext`);
- intensional `LambdaEquality` (`lam_eq_int` and `lam_ne_int`, discharging `CodeSame` via
  `codeSame_classes`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics
open Inox.Classes
open Inox.FEquivalent

section LamCheck

/-! ## Term decomposers and free variables -/

/-- Decomposes a negation `.not x` into `x`. -/
def asNot : SmtTerm → Option SmtTerm
  | .not x => some x
  | _ => none

theorem asNot_eq {t x : SmtTerm} (h : asNot t = some x) : t = .not x := by
  unfold asNot at h
  split at h <;> cases h
  rfl

/-- Flattens a conjunction `.and` (with `.Boolean true` empty) into its conjuncts. -/
def conjuncts : SmtTerm → List SmtTerm
  | .and a b => conjuncts a ++ conjuncts b
  | .Boolean true => []
  | t => [t]

private theorem conjuncts_ne {t : SmtTerm}
    (hand : ∀ a b, t ≠ .and a b) (htrue : t ≠ .Boolean true) :
    conjuncts t = [t] := by
  unfold conjuncts
  split
  · exact absurd rfl (hand _ _)
  · exact absurd rfl htrue
  · rfl

private theorem typeof_and_bool {a b : SmtTerm}
    (ht : __smtx_typeof (.and a b) = SmtType.Bool) :
    __smtx_typeof a = SmtType.Bool ∧ __smtx_typeof b = SmtType.Bool := by
  by_cases ha : __smtx_typeof a = SmtType.Bool <;>
    by_cases hb : __smtx_typeof b = SmtType.Bool <;>
    simp [__smtx_typeof, ha, hb, native_Teq, native_ite] at ht ⊢

theorem typeof_conjuncts : ∀ {t : SmtTerm}, __smtx_typeof t = SmtType.Bool →
    ∀ c ∈ conjuncts t, __smtx_typeof c = SmtType.Bool := by
  intro t ht c hc
  by_cases hand : ∃ a b, t = .and a b
  · obtain ⟨a, b, rfl⟩ := hand
    simp only [conjuncts, List.mem_append] at hc
    obtain ⟨ha, hb⟩ := typeof_and_bool ht
    rcases hc with hc | hc
    · exact typeof_conjuncts ha c hc
    · exact typeof_conjuncts hb c hc
  · by_cases htrue : t = .Boolean true
    · subst htrue
      simp [conjuncts] at hc
    · rw [conjuncts_ne (fun a b h => hand ⟨a, b, h⟩) htrue] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact ht
termination_by t => sizeOf t

theorem eval_of_conjuncts {M : SmtModel} : ∀ {t : SmtTerm},
    __smtx_model_eval M t = SmtValue.Boolean true →
    ∀ c ∈ conjuncts t, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro t h c hc
  by_cases hand : ∃ a b, t = .and a b
  · obtain ⟨a, b, rfl⟩ := hand
    simp only [conjuncts, List.mem_append] at hc
    simp only [__smtx_model_eval, __smtx_model_eval_and] at h
    cases ha : __smtx_model_eval M a <;> rw [ha] at h <;>
      cases hb : __smtx_model_eval M b <;> rw [hb] at h <;>
      simp at h
    rename_i ba bb
    cases ba <;> cases bb <;> simp [native_and] at h
    rcases hc with hc | hc
    · exact eval_of_conjuncts ha c hc
    · exact eval_of_conjuncts hb c hc
  · by_cases htrue : t = .Boolean true
    · subst htrue
      simp [conjuncts] at hc
    · rw [conjuncts_ne (fun a b h => hand ⟨a, b, h⟩) htrue] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact h
termination_by t => sizeOf t

theorem conjuncts_eval (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) :
    ∀ {t : SmtTerm}, __smtx_typeof t = SmtType.Bool →
      (∀ c ∈ conjuncts t, __smtx_model_eval M c = SmtValue.Boolean true) →
      __smtx_model_eval M t = SmtValue.Boolean true := by
  intro t ht h
  by_cases hand : ∃ a b, t = .and a b
  · obtain ⟨a, b, rfl⟩ := hand
    simp only [conjuncts, List.mem_append] at h
    obtain ⟨ha, hb⟩ := typeof_and_bool ht
    have iha := conjuncts_eval hty hwf ha (fun c hc => h c (.inl hc))
    have ihb := conjuncts_eval hty hwf hb (fun c hc => h c (.inr hc))
    simp [__smtx_model_eval, iha, ihb, __smtx_model_eval_and, native_and]
  · by_cases htrue : t = .Boolean true
    · subst htrue
      simp [__smtx_model_eval]
    · have h0 := h t (by rw [conjuncts_ne (fun a b h => hand ⟨a, b, h⟩) htrue]; simp)
      exact h0
termination_by t => sizeOf t

/-- Checks that `t` is immediately true under `(K, prem)`. -/
def termTrueIn (K : List (SmtTerm × Bool)) (prem t : SmtTerm) : Bool :=
  decide (t = .Boolean true) || decide (t = prem) || K.contains (t, true)

theorem eval_of_termTrueIn {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {prem t : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : termTrueIn K prem t = true) :
    __smtx_model_eval M t = SmtValue.Boolean true := by
  simp only [termTrueIn, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (rfl | rfl) | hmem
  · simp [__smtx_model_eval]
  · exact hprem
  · exact hK _ hmem

/-- Checks that `g` is Boolean and every conjunct of `g` holds under `(K, prem)`. -/
def conjunctsTrueIn (K : List (SmtTerm × Bool)) (prem g : SmtTerm) : Bool :=
  decide (__smtx_typeof g = SmtType.Bool) && (conjuncts g).all (termTrueIn K prem)

theorem eval_of_conjunctsTrueIn (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {prem g : SmtTerm}
    (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : conjunctsTrueIn K prem g = true) :
    __smtx_model_eval M g = SmtValue.Boolean true := by
  simp only [conjunctsTrueIn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine conjuncts_eval hty hwf h.1 fun c hc => ?_
  exact eval_of_termTrueIn hK hprem (h.2 c hc)

/-- Checks that `a` and `b` are equated syntactically or in `K`. -/
def termEqIn (K : List (SmtTerm × Bool)) (a b : SmtTerm) : Bool :=
  decide (a = b) || K.contains (.eq a b, true) || K.contains (.eq b a, true)

/-- Decomposes `(sigOf e).params` when it begins with a closure parameter `(c, C)`. -/
def lamSigSplit (e : Equation) : Option (Id × Ty × List (Id × Ty)) :=
  match (sigOf e).params with
  | (c, C) :: xs => some (c, C, xs)
  | _ => none

theorem lamSigSplit_eq {e : Equation} {c : Id} {C : Ty} {xs : List (Id × Ty)}
    (h : lamSigSplit e = some (c, C, xs)) :
    (sigOf e).params = (c, C) :: xs := by
  unfold lamSigSplit at h
  cases hp : (sigOf e).params with
  | nil => simp [hp] at h
  | cons p ps =>
    rcases p with ⟨c', C'⟩
    simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

/-- Checks whether `call` is one of `startCands r` whose `Unfold` start step holds under `(p, prem)`. -/
def startReached (r : TermSteps) (p : Paths) (prem call : SmtTerm) : Bool :=
  r.fresh.any fun st =>
    match st with
    | .enables st' _ =>
      termTrueIn (p.under prem) prem (__eo_to_smt st') &&
      (startCands r).any fun q => decide (q.1 = __eo_to_smt st') && decide (q.2 = call)
    | _ => false

-- All variable identifiers occurring anywhere in an expression, type, or parameter list.
mutual
def exprIds : Expr → List Id
  | .Assume p b => exprIds p ++ exprIds b
  | .Variable x => [x]
  | .Let _ v b => exprIds v ++ exprIds b
  | .Application f as => exprIds f ++ exprsIds as
  | .Lambda ps b => paramsIds ps ++ exprIds b
  | .Forall ps b => paramsIds ps ++ exprIds b
  | .UninterpretedCall _ ts as => typesIds ts ++ exprsIds as
  | .FunctionInvocation _ ts as => typesIds ts ++ exprsIds as
  | .IfExpr c a b => exprIds c ++ exprIds a ++ exprIds b
  | .ADT _ ts as => typesIds ts ++ exprsIds as
  | .IsConstructor e _ => exprIds e
  | .ADTSelector e _ => exprIds e
  | .Equals a b => exprIds a ++ exprIds b
  | .And es => exprsIds es
  | .Or es => exprsIds es
  | .Implies a b => exprIds a ++ exprIds b
  | .Not e => exprIds e
  | .StringConcat a b => exprIds a ++ exprIds b
  | .SubString e a b => exprIds e ++ exprIds a ++ exprIds b
  | .StringLength e => exprIds e
  | .Plus a b => exprIds a ++ exprIds b
  | .Minus a b => exprIds a ++ exprIds b
  | .UMinus e => exprIds e
  | .Times a b => exprIds a ++ exprIds b
  | .Division a b => exprIds a ++ exprIds b
  | .Remainder a b => exprIds a ++ exprIds b
  | .Modulo a b => exprIds a ++ exprIds b
  | .LessThan a b => exprIds a ++ exprIds b
  | .GreaterThan a b => exprIds a ++ exprIds b
  | .LessEquals a b => exprIds a ++ exprIds b
  | .GreaterEquals a b => exprIds a ++ exprIds b
  | .BVNot e => exprIds e
  | .BVAnd a b => exprIds a ++ exprIds b
  | .BVOr a b => exprIds a ++ exprIds b
  | .BVXor a b => exprIds a ++ exprIds b
  | .BVShiftLeft a b => exprIds a ++ exprIds b
  | .BVAShiftRight a b => exprIds a ++ exprIds b
  | .BVLShiftRight a b => exprIds a ++ exprIds b
  | .BVNarrowingCast e _ => exprIds e
  | .BVWideningCast e _ => exprIds e
  | .BVUnsignedToSigned e => exprIds e
  | .BVSignedToUnsigned e => exprIds e
  | .BVToInt e => exprIds e
  | .IntToBV _ _ e => exprIds e
  | .FPEquals a b => exprIds a ++ exprIds b
  | .FPAdd r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPSub r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPUMinus e => exprIds e
  | .FPFMA r a b c => exprIds r ++ exprIds a ++ exprIds b ++ exprIds c
  | .FPMul r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPDiv r a b => exprIds r ++ exprIds a ++ exprIds b
  | .FPAbs e => exprIds e
  | .FPMax a b => exprIds a ++ exprIds b
  | .FPMin a b => exprIds a ++ exprIds b
  | .FPRound r e => exprIds r ++ exprIds e
  | .Sqrt r e => exprIds r ++ exprIds e
  | .FPCast _ _ r e => exprIds r ++ exprIds e
  | .FPFromBinary _ _ e => exprIds e
  | .FPToBV _ _ r e => exprIds r ++ exprIds e
  | .FPToReal e => exprIds e
  | .FPLessThan a b => exprIds a ++ exprIds b
  | .FPGreaterThan a b => exprIds a ++ exprIds b
  | .FPLessEquals a b => exprIds a ++ exprIds b
  | .FPGreaterEquals a b => exprIds a ++ exprIds b
  | .FPIsZero e => exprIds e
  | .FPIsInfinite e => exprIds e
  | .FPIsNaN e => exprIds e
  | .FPIsNegative e => exprIds e
  | .FPIsPositive e => exprIds e
  | .FPIsNormal e => exprIds e
  | .FPIsSubnormal e => exprIds e
  | .Tuple es => exprsIds es
  | .TupleSelect e _ => exprIds e
  | .FiniteSet es t => exprsIds es ++ typeIds t
  | .SetAdd s e => exprIds s ++ exprIds e
  | .ElementOfSet e s => exprIds e ++ exprIds s
  | .SubsetOf a b => exprIds a ++ exprIds b
  | .SetIntersection a b => exprIds a ++ exprIds b
  | .SetUnion a b => exprIds a ++ exprIds b
  | .SetDifference a b => exprIds a ++ exprIds b
  | .FiniteBag es t => entriesIds es ++ typeIds t
  | .BagAdd b e => exprIds b ++ exprIds e
  | .MultiplicityInBag e b => exprIds e ++ exprIds b
  | .BagIntersection a b => exprIds a ++ exprIds b
  | .BagUnion a b => exprIds a ++ exprIds b
  | .BagDifference a b => exprIds a ++ exprIds b
  | .FiniteMap es d k v => entriesIds es ++ exprIds d ++ typeIds k ++ typeIds v
  | .MapApply m k => exprIds m ++ exprIds k
  | .MapUpdated m k v => exprIds m ++ exprIds k ++ exprIds v
  | .MapMerge mask m1 m2 => exprIds mask ++ exprIds m1 ++ exprIds m2
  | .PropAnd es => exprsIds es
  | .PropOr es => exprsIds es
  | .PropImplies a b => exprIds a ++ exprIds b
  | .PropNot e => exprIds e
  | .PropEquals a b => exprIds a ++ exprIds b
  | .PropIf c a b => exprIds c ++ exprIds a ++ exprIds b
  | .PropAssume p b => exprIds p ++ exprIds b
  | .ExtEquals a b => exprIds a ++ exprIds b
  | .ExtElementOfSet e s => exprIds e ++ exprIds s
  | .ExtSubsetOf a b => exprIds a ++ exprIds b
  | _ => []

def exprsIds : List Expr → List Id
  | [] => []
  | e :: es => exprIds e ++ exprsIds es

def entriesIds : List ExprPair → List Id
  | [] => []
  | .ExprPair a b :: es => exprIds a ++ exprIds b ++ entriesIds es

def typeIds : Ty → List Id
  | .TupleType ts => typesIds ts
  | .SetType t => typeIds t
  | .BagType t => typeIds t
  | .MapType a b => typeIds a ++ typeIds b
  | .FunctionType ps r => typesIds ps ++ typeIds r
  | .ADTType _ ts => typesIds ts
  | .RefinementType _ b p => typeIds b ++ exprIds p
  | .PiType ps r => paramsIds ps ++ typeIds r
  | .SigmaType ps r => paramsIds ps ++ typeIds r
  | _ => []

def typesIds : List Ty → List Id
  | [] => []
  | t :: ts => typeIds t ++ typesIds ts

def paramsIds : List Param → List Id
  | [] => []
  | .Param _ t :: ps => typeIds t ++ paramsIds ps
end

mutual
theorem occurs_free_mem_exprIds (z : Id) : ∀ (e : Expr),
    occurs_free z e = true → z ∈ exprIds e
  | .Variable x, h => by
    simp only [occurs_free, decide_eq_true_eq] at h
    subst h
    simp [exprIds]
  | .Assume p b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Let _ v b, h => by
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩ <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Application f as, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_mem_exprIds z f h]
    · simp [exprIds, occurs_free_exprs_mem_exprsIds z as h]
  | .Lambda ps b, h => by
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [exprIds, occurs_free_params_mem_paramsIds z ps h]
    · simp [exprIds, occurs_free_mem_exprIds z b h]
  | .Forall ps b, h => by
    simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [exprIds, occurs_free_params_mem_paramsIds z ps h]
    · simp [exprIds, occurs_free_mem_exprIds z b h]
  | .UninterpretedCall _ ts as, h | .FunctionInvocation _ ts as, h | .ADT _ ts as, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_types_mem_typesIds z ts h]
    · simp [exprIds, occurs_free_exprs_mem_exprsIds z as h]
  | .IfExpr c a b, h | .PropIf c a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .FPAdd r a b, h | .FPSub r a b, h | .FPMul r a b, h | .FPDiv r a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .FPFMA r a b c, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .SubString e a b, h | .MapUpdated e a b, h | .MapMerge e a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .FiniteSet es t, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_exprs_mem_exprsIds z es h]
    · simp [exprIds, occurs_free_type_mem_typeIds z t h]
  | .FiniteBag es t, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occurs_free_entries_mem_entriesIds z es h]
    · simp [exprIds, occurs_free_type_mem_typeIds z t h]
  | .FiniteMap es d k v, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h | h | h
    · simp [exprIds, occurs_free_entries_mem_entriesIds z es h]
    · simp [exprIds, occurs_free_mem_exprIds z d h]
    · simp [exprIds, occurs_free_type_mem_typeIds z k h]
    · simp [exprIds, occurs_free_type_mem_typeIds z v h]
  | .And es, h | .Or es, h | .Tuple es, h | .PropAnd es, h | .PropOr es, h => by
    simp only [occurs_free] at h
    exact occurs_free_exprs_mem_exprsIds z es h
  | .IsConstructor e _, h | .ADTSelector e _, h | .Not e, h | .StringLength e, h
  | .UMinus e, h | .BVNot e, h | .BVNarrowingCast e _, h | .BVWideningCast e _, h
  | .BVUnsignedToSigned e, h | .BVSignedToUnsigned e, h | .BVToInt e, h
  | .IntToBV _ _ e, h | .FPUMinus e, h | .FPAbs e, h | .FPFromBinary _ _ e, h
  | .FPToReal e, h | .FPIsZero e, h | .FPIsInfinite e, h | .FPIsNaN e, h
  | .FPIsNegative e, h | .FPIsPositive e, h | .FPIsNormal e, h | .FPIsSubnormal e, h
  | .TupleSelect e _, h | .PropNot e, h => by
    simp only [occurs_free] at h
    exact occurs_free_mem_exprIds z e h
  | .FPRound r e, h | .Sqrt r e, h | .FPCast _ _ r e, h | .FPToBV _ _ r e, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Equals a b, h | .Implies a b, h | .StringConcat a b, h | .Plus a b, h | .Minus a b, h
  | .Times a b, h | .Division a b, h | .Remainder a b, h | .Modulo a b, h
  | .LessThan a b, h | .GreaterThan a b, h | .LessEquals a b, h | .GreaterEquals a b, h
  | .BVAnd a b, h | .BVOr a b, h | .BVXor a b, h | .BVShiftLeft a b, h
  | .BVAShiftRight a b, h | .BVLShiftRight a b, h | .FPEquals a b, h | .FPMax a b, h
  | .FPMin a b, h | .FPLessThan a b, h | .FPGreaterThan a b, h | .FPLessEquals a b, h
  | .FPGreaterEquals a b, h | .SetAdd a b, h | .ElementOfSet a b, h | .SubsetOf a b, h
  | .SetIntersection a b, h | .SetUnion a b, h | .SetDifference a b, h | .BagAdd a b, h
  | .MultiplicityInBag a b, h | .BagIntersection a b, h | .BagUnion a b, h
  | .BagDifference a b, h | .MapApply a b, h | .PropImplies a b, h | .PropEquals a b, h
  | .PropAssume a b, h | .ExtEquals a b, h | .ExtElementOfSet a b, h | .ExtSubsetOf a b, h => by
    simp only [occurs_free, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occurs_free_mem_exprIds z _ h]
  | .Error, h | .CharLiteral _, h | .BVLiteral _ _ _, h | .IntegerLiteral _, h
  | .FractionLiteral _ _, h | .FPLiteral _ _ _, h | .BooleanLiteral _, h | .StringLiteral _, h
  | .UnitLiteral, h | .RoundNearestTiesToEven, h | .RoundNearestTiesToAway, h
  | .RoundTowardPositive, h | .RoundTowardNegative, h | .RoundTowardZero, h => by
    simp [occurs_free] at h

theorem occurs_free_exprs_mem_exprsIds (z : Id) : ∀ (es : List Expr),
    occurs_free_exprs z es = true → z ∈ exprsIds es
  | [], h => by simp [occurs_free_exprs] at h
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprsIds, occurs_free_mem_exprIds z e h]
    · simp [exprsIds, occurs_free_exprs_mem_exprsIds z es h]

theorem occurs_free_entries_mem_entriesIds (z : Id) : ∀ (es : List ExprPair),
    occurs_free_entries z es = true → z ∈ entriesIds es
  | [], h => by simp [occurs_free_entries] at h
  | .ExprPair a b :: es, h => by
    simp only [occurs_free_entries, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp [entriesIds, occurs_free_mem_exprIds z a h]
    · simp [entriesIds, occurs_free_mem_exprIds z b h]
    · simp [entriesIds, occurs_free_entries_mem_entriesIds z es h]

theorem occurs_free_type_mem_typeIds (z : Id) : ∀ (t : Ty),
    occurs_free_type z t = true → z ∈ typeIds t
  | .TupleType ts, h | .ADTType _ ts, h => by
    simp only [occurs_free_type] at h
    exact occurs_free_types_mem_typesIds z ts h
  | .SetType t, h | .BagType t, h => by
    simp only [occurs_free_type] at h
    exact occurs_free_type_mem_typeIds z t h
  | .MapType a b, h => by
    simp only [occurs_free_type, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [typeIds, occurs_free_type_mem_typeIds z _ h]
  | .FunctionType ps r, h => by
    simp only [occurs_free_type, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [typeIds, occurs_free_types_mem_typesIds z ps h]
    · simp [typeIds, occurs_free_type_mem_typeIds z r h]
  | .RefinementType _ b p, h => by
    simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [typeIds, occurs_free_type_mem_typeIds z b h]
    · simp [typeIds, occurs_free_mem_exprIds z p h]
  | .PiType ps r, h | .SigmaType ps r, h => by
    simp only [occurs_free_type, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [typeIds, occurs_free_params_mem_paramsIds z ps h]
    · simp [typeIds, occurs_free_type_mem_typeIds z r h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .PropType, h => by
    simp [occurs_free_type] at h

theorem occurs_free_types_mem_typesIds (z : Id) : ∀ (ts : List Ty),
    occurs_free_types z ts = true → z ∈ typesIds ts
  | [], h => by simp [occurs_free_types] at h
  | t :: ts, h => by
    simp only [occurs_free_types, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [typesIds, occurs_free_type_mem_typeIds z t h]
    · simp [typesIds, occurs_free_types_mem_typesIds z ts h]

theorem occurs_free_params_mem_paramsIds (z : Id) : ∀ (ps : List Param),
    occurs_free_params z ps = true → z ∈ paramsIds ps
  | [], h => by simp [occurs_free_params] at h
  | .Param _ t :: ps, h => by
    simp only [occurs_free_params, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h⟩
    · simp [paramsIds, occurs_free_type_mem_typeIds z t h]
    · simp [paramsIds, occurs_free_params_mem_paramsIds z ps h]
end

mutual
theorem occursFree_mem_exprIds (z : Id) : ∀ (e : Expr),
    occursFree z e = true → z ∈ exprIds e
  | .Variable x, h => by
    simp only [occursFree, decide_eq_true_eq] at h
    subst h
    simp [exprIds]
  | .Assume p b, h | .PropAssume p b, h => by
    simp only [occursFree, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occursFree_mem_exprIds z _ h]
  | .Application f as, h => by
    simp only [occursFree, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprIds, occursFree_mem_exprIds z f h]
    · simp [exprIds, occursFreeL_mem_exprsIds z as h]
  | .UninterpretedCall _ _ as, h | .FunctionInvocation _ _ as, h | .ADT _ _ as, h => by
    simp only [occursFree] at h
    simp [exprIds, occursFreeL_mem_exprsIds z as h]
  | .And es, h | .Or es, h | .Tuple es, h | .FiniteSet es _, h => by
    simp only [occursFree] at h
    simp [exprIds, occursFreeL_mem_exprsIds z es h]
  | .IfExpr c a b, h | .MapUpdated c a b, h => by
    simp only [occursFree, Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> simp [exprIds, occursFree_mem_exprIds z _ h]
  | .IsConstructor e _, h | .ADTSelector e _, h | .Not e, h | .UMinus e, h
  | .TupleSelect e _, h => by
    simp only [occursFree] at h
    exact occursFree_mem_exprIds z e h
  | .Equals a b, h | .Implies a b, h | .Plus a b, h | .Minus a b, h | .Times a b, h
  | .LessThan a b, h | .GreaterThan a b, h | .LessEquals a b, h | .GreaterEquals a b, h
  | .SetAdd a b, h | .ElementOfSet a b, h | .MapApply a b, h => by
    simp only [occursFree, Bool.or_eq_true] at h
    rcases h with h | h <;> simp [exprIds, occursFree_mem_exprIds z _ h]
  | .Let _ _ _, h | .Lambda _ _, h | .Forall _ _, h | .PropIf _ _ _, h
  | .FPAdd _ _ _, h | .FPSub _ _ _, h | .FPMul _ _ _, h | .FPDiv _ _ _, h
  | .FPFMA _ _ _ _, h | .SubString _ _ _, h | .MapMerge _ _ _, h | .FiniteBag _ _, h
  | .FiniteMap _ _ _ _, h | .PropAnd _, h | .PropOr _, h | .StringLength _, h
  | .BVNot _, h | .BVNarrowingCast _ _, h | .BVWideningCast _ _, h
  | .BVUnsignedToSigned _, h | .BVSignedToUnsigned _, h | .BVToInt _, h
  | .IntToBV _ _ _, h | .FPUMinus _, h | .FPAbs _, h | .FPFromBinary _ _ _, h
  | .FPToReal _, h | .FPIsZero _, h | .FPIsInfinite _, h | .FPIsNaN _, h
  | .FPIsNegative _, h | .FPIsPositive _, h | .FPIsNormal _, h | .FPIsSubnormal _, h
  | .PropNot _, h | .FPRound _ _, h | .Sqrt _ _, h | .FPCast _ _ _ _, h
  | .FPToBV _ _ _ _, h | .StringConcat _ _, h | .Division _ _, h | .Remainder _ _, h
  | .Modulo _ _, h | .BVAnd _ _, h | .BVOr _ _, h | .BVXor _ _, h
  | .BVShiftLeft _ _, h | .BVAShiftRight _ _, h | .BVLShiftRight _ _, h
  | .FPEquals _ _, h | .FPMax _ _, h | .FPMin _ _, h | .FPLessThan _ _, h
  | .FPGreaterThan _ _, h | .FPLessEquals _ _, h | .FPGreaterEquals _ _, h
  | .SubsetOf _ _, h | .SetIntersection _ _, h | .SetUnion _ _, h | .SetDifference _ _, h
  | .BagAdd _ _, h | .MultiplicityInBag _ _, h | .BagIntersection _ _, h
  | .BagUnion _ _, h | .BagDifference _ _, h | .PropImplies _ _, h | .PropEquals _ _, h
  | .ExtEquals _ _, h | .ExtElementOfSet _ _, h | .ExtSubsetOf _ _, h
  | .Error, h | .CharLiteral _, h | .BVLiteral _ _ _, h | .IntegerLiteral _, h
  | .FractionLiteral _ _, h | .FPLiteral _ _ _, h | .BooleanLiteral _, h | .StringLiteral _, h
  | .UnitLiteral, h | .RoundNearestTiesToEven, h | .RoundNearestTiesToAway, h
  | .RoundTowardPositive, h | .RoundTowardNegative, h | .RoundTowardZero, h => by
    simp [occursFree] at h

theorem occursFreeL_mem_exprsIds (z : Id) : ∀ (es : List Expr),
    occursFreeL z es = true → z ∈ exprsIds es
  | [], h => by simp [occursFreeL] at h
  | e :: es, h => by
    simp only [occursFreeL, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [exprsIds, occursFree_mem_exprIds z e h]
    · simp [exprsIds, occursFreeL_mem_exprsIds z es h]
end

/-- The free variable identifiers of `.Lambda (lamParams xs) b`. -/
def lamFVs (xs : List (Id × Ty)) (b : Expr) : List Id :=
  (exprIds b ++ paramsIds (lamParams xs)).filter fun z =>
    occurs_free z (.Lambda (lamParams xs) b)

theorem mem_lamFVs_of_occurs_free {xs : List (Id × Ty)} {b : Expr} {z : Id}
    (h : occurs_free z (.Lambda (lamParams xs) b) = true) : z ∈ lamFVs xs b := by
  simp only [lamFVs, List.mem_filter, List.mem_append, h, and_true]
  simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hp | ⟨_, hb⟩
  · exact .inr (occurs_free_params_mem_paramsIds z _ hp)
  · exact .inl (occurs_free_mem_exprIds z _ hb)

/-- Recognizes base argument types (`Int`, `Bool`, non-zero-width `BV`) whose SMT equality
implies value equality (`eq_of_trV_base`). -/
def baseArgTyB : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .BVType _ w => 0 < w
  | _ => false

theorem argTy_of_baseArgTyB {T : Ty} (h : baseArgTyB T = true) : ArgTy T := by
  cases T <;> simp [baseArgTyB, ArgTy] at h ⊢
  exact h

theorem baseTy_of_baseArgTyB {T : Ty} (h : baseArgTyB T = true) : BaseTy T := by
  cases T <;> simp [baseArgTyB, BaseTy] at h ⊢

/-- Computable equality on `(Id × Ty)` parameter lists whose types are in `tyBeq`. -/
def paramsTyBeq : List (Id × Ty) → List (Id × Ty) → Bool
  | [], [] => true
  | (x, T) :: xs, (y, U) :: ys => x == y && tyBeq T U && paramsTyBeq xs ys
  | _, _ => false

theorem paramsTyBeq_eq : ∀ xs ys : List (Id × Ty), paramsTyBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (x, T) :: xs, (y, U) :: ys, h => by
    simp only [paramsTyBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, tyBeq_eq T U h.1.2, paramsTyBeq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsTyBeq] at h

/-- Computable equality on `List Int`. -/
def intsBeq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && intsBeq xs ys
  | _, _ => false

theorem intsBeq_eq : ∀ xs ys : List Int, intsBeq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [intsBeq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, intsBeq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [intsBeq] at h

mutual
/-- Structural AST depth of a `Ty`, for bounding fuel in computable checks. -/
def tyDepth : Ty → Nat
  | .TupleType ts => 1 + tysDepth ts
  | .SetType t | .BagType t => 1 + tyDepth t
  | .MapType k v => 1 + max (tyDepth k) (tyDepth v)
  | .FunctionType ts t => 1 + max (tysDepth ts) (tyDepth t)
  | .ADTType _ ts => 1 + tysDepth ts
  | .RefinementType _ t p => 1 + max (tyDepth t) (exprDepth p)
  | .PiType ps t | .SigmaType ps t => 1 + max (paramsDepth ps) (tyDepth t)
  | _ => 1

/-- Max depth over `List Ty`. -/
def tysDepth : List Ty → Nat
  | [] => 0
  | t :: ts => max (tyDepth t) (tysDepth ts)

/-- Depth of `Param`. -/
def paramDepth : Param → Nat
  | .Param _ t => tyDepth t

/-- Max depth over `List Param`. -/
def paramsDepth : List Param → Nat
  | [] => 0
  | p :: ps => max (paramDepth p) (paramsDepth ps)

/-- Structural AST depth of an `Expr`, for bounding fuel in computable checks. -/
def exprDepth : Expr → Nat
  | .Assume p b => 1 + max (exprDepth p) (exprDepth b)
  | .Variable _ => 1
  | .Let _ v b => 1 + max (exprDepth v) (exprDepth b)
  | .Application f as => 1 + max (exprDepth f) (exprsDepth as)
  | .Lambda ps b | .Forall ps b => 1 + max (paramsDepth ps) (exprDepth b)
  | .UninterpretedCall _ ts as | .FunctionInvocation _ ts as | .ADT _ ts as =>
    1 + max (tysDepth ts) (exprsDepth as)
  | .Error => 1
  | .IfExpr c t e | .SubString c t e | .FPAdd c t e | .FPSub c t e
  | .FPMul c t e | .FPDiv c t e | .MapUpdated c t e | .MapMerge c t e
  | .PropIf c t e => 1 + max (exprDepth c) (max (exprDepth t) (exprDepth e))
  | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => 1
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e | .UMinus e
  | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _ | .BVUnsignedToSigned e
  | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e | .FPUMinus e | .FPAbs e
  | .FPFromBinary _ _ e | .FPToReal e | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e
  | .FPIsNegative e | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => 1 + exprDepth e
  | .Equals l r | .Implies l r | .StringConcat l r | .Plus l r | .Minus l r
  | .Times l r | .Division l r | .Remainder l r | .Modulo l r | .LessThan l r
  | .GreaterThan l r | .LessEquals l r | .GreaterEquals l r | .BVAnd l r | .BVOr l r
  | .BVXor l r | .BVShiftLeft l r | .BVAShiftRight l r | .BVLShiftRight l r
  | .FPEquals l r | .FPMax l r | .FPMin l r | .FPRound l r | .Sqrt l r
  | .FPCast _ _ l r | .FPToBV _ _ l r | .FPLessThan l r | .FPGreaterThan l r
  | .FPLessEquals l r | .FPGreaterEquals l r | .SetAdd l r | .ElementOfSet l r
  | .SubsetOf l r | .SetIntersection l r | .SetUnion l r | .SetDifference l r
  | .BagAdd l r | .MultiplicityInBag l r | .BagIntersection l r | .BagUnion l r
  | .BagDifference l r | .MapApply l r | .PropImplies l r | .PropEquals l r
  | .PropAssume l r | .ExtEquals l r | .ExtElementOfSet l r | .ExtSubsetOf l r =>
    1 + max (exprDepth l) (exprDepth r)
  | .And es | .Or es | .Tuple es | .PropAnd es | .PropOr es => 1 + exprsDepth es
  | .FPFMA r a b c => 1 + max (exprDepth r) (max (exprDepth a) (max (exprDepth b) (exprDepth c)))
  | .FiniteSet es t => 1 + max (exprsDepth es) (tyDepth t)
  | .FiniteBag ps t => 1 + max (exprPairsDepth ps) (tyDepth t)
  | .FiniteMap ps d k v =>
    1 + max (exprPairsDepth ps) (max (exprDepth d) (max (tyDepth k) (tyDepth v)))

/-- Max depth over `List Expr`. -/
def exprsDepth : List Expr → Nat
  | [] => 0
  | e :: es => max (exprDepth e) (exprsDepth es)

/-- Depth of `ExprPair`. -/
def exprPairDepth : ExprPair → Nat
  | .ExprPair a b => max (exprDepth a) (exprDepth b)

/-- Max depth over `List ExprPair`. -/
def exprPairsDepth : List ExprPair → Nat
  | [] => 0
  | p :: ps => max (exprPairDepth p) (exprPairsDepth ps)
end

/-- Three-valued conjunction (`none` = out of fuel). -/
def optAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private theorem optAnd_spec {o1 o2 : Option Bool} {P Q : Prop}
    (h1 : ∀ b, o1 = some b → (b = true ↔ P))
    (h2 : ∀ b, o2 = some b → (b = true ↔ Q)) :
    ∀ b, optAnd o1 o2 = some b → (b = true ↔ P ∧ Q) := by
  intro b h
  cases o1 with
  | none =>
    cases o2 with
    | none => simp [optAnd] at h
    | some y =>
      cases y
      · simp only [optAnd, Option.some.injEq] at h
        subst h
        exact ⟨(fun hf => Bool.noConfusion hf), fun ⟨_, hq⟩ => (h2 false rfl).mpr hq⟩
      · simp [optAnd] at h
  | some x =>
    cases x
    · simp only [optAnd, Option.some.injEq] at h
      subst h
      exact ⟨(fun hf => Bool.noConfusion hf), fun ⟨hp, _⟩ => (h1 false rfl).mpr hp⟩
    · cases o2 with
      | none => simp [optAnd] at h
      | some y =>
        cases y
        · simp only [optAnd, Option.some.injEq] at h
          subst h
          exact ⟨(fun hf => Bool.noConfusion hf), fun ⟨_, hq⟩ => (h2 false rfl).mpr hq⟩
        · simp only [optAnd, Option.some.injEq] at h
          subst h
          exact ⟨fun _ => ⟨(h1 true rfl).mp rfl, (h2 true rfl).mp rfl⟩, fun _ => rfl⟩

private theorem optBool_iff_true {r : Bool} {P : Prop} (hP : P)
    (h : some true = some r) : r = true ↔ P := by
  cases h; exact ⟨fun _ => hP, fun _ => rfl⟩

private theorem optBool_iff_false {r : Bool} {P : Prop} (hP : ¬ P)
    (h : some false = some r) : r = true ↔ P := by
  cases h; exact ⟨(fun hf => Bool.noConfusion hf), fun hp => absurd hp hP⟩

private theorem beq_spec {α : Type} [BEq α] [LawfulBEq α] (x y : α) (r : Bool)
    (h : some (x == y) = some r) : r = true ↔ x = y := by
  cases h; exact beq_iff_eq

private theorem pairBeq_spec {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (x x' : α) (y y' : β) (r : Bool) (h : some (x == x' && y == y') = some r) :
    r = true ↔ x = x' ∧ y = y' := by
  cases h; simp [Bool.and_eq_true, beq_iff_eq]

private theorem intsBeq_spec (xs ys : List Int) (r : Bool)
    (h : some (intsBeq xs ys) = some r) : r = true ↔ xs = ys := by
  cases h
  induction xs generalizing ys with
  | nil => cases ys <;> simp [intsBeq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [intsBeq]
    | cons y ys => simp [intsBeq, Bool.and_eq_true, beq_iff_eq, ih ys]

/-- Three-valued list equality. -/
def listEqM {α : Type} (eq : α → α → Option Bool) : List α → List α → Option Bool
  | [], [] => some true
  | x :: xs, y :: ys => optAnd (eq x y) (listEqM eq xs ys)
  | _, _ => some false

theorem listEqM_spec {α : Type} {eq : α → α → Option Bool}
    (heq : ∀ x y b, eq x y = some b → (b = true ↔ x = y)) :
    ∀ (xs ys : List α) (b : Bool), listEqM eq xs ys = some b → (b = true ↔ xs = ys)
  | [], [], b, h => by cases h; simp
  | [], _ :: _, b, h => by cases h; simp
  | _ :: _, [], b, h => by cases h; simp
  | x :: xs, y :: ys, b, h => by
    dsimp only [listEqM] at h
    exact Iff.trans
      (optAnd_spec (fun r hr => heq x y r hr) (fun r hr => listEqM_spec heq xs ys r hr) b h)
      ⟨fun ⟨hxy, htl⟩ => by rw [hxy, htl], fun he => by cases he; exact ⟨rfl, rfl⟩⟩

/-- One step of `Param` structural equality (`Option Bool`). -/
def paramEqMWith (tyF : Ty → Ty → Option Bool) (a b : Param) : Option Bool :=
  match a, b with
  | .Param x t, .Param y u => optAnd (some (x == y)) (tyF t u)

theorem paramEqMWith_spec {tyF : Ty → Ty → Option Bool}
    (ht : ∀ a b r, tyF a b = some r → (r = true ↔ a = b)) (a b : Param) (r : Bool)
    (h : paramEqMWith tyF a b = some r) : r = true ↔ a = b := by
  cases a with
  | Param x t =>
    cases b with
    | Param y u =>
      dsimp only [paramEqMWith] at h
      exact Iff.trans (optAnd_spec (beq_spec x y) (ht t u) r h)
        ⟨fun ⟨hx, htu⟩ => by rw [hx, htu], fun he => by cases he; exact ⟨rfl, rfl⟩⟩

/-- One step of `ExprPair` structural equality (`Option Bool`). -/
def exprPairEqMWith (exF : Expr → Expr → Option Bool) (a b : ExprPair) : Option Bool :=
  match a, b with
  | .ExprPair x y, .ExprPair x' y' => optAnd (exF x x') (exF y y')

theorem exprPairEqMWith_spec {exF : Expr → Expr → Option Bool}
    (he : ∀ a b r, exF a b = some r → (r = true ↔ a = b)) (a b : ExprPair) (r : Bool)
    (h : exprPairEqMWith exF a b = some r) : r = true ↔ a = b := by
  cases a with
  | ExprPair x y =>
    cases b with
    | ExprPair x' y' =>
      dsimp only [exprPairEqMWith] at h
      exact Iff.trans (optAnd_spec (he x x') (he y y') r h)
        ⟨fun ⟨hx, hy⟩ => by rw [hx, hy], fun he => by cases he; exact ⟨rfl, rfl⟩⟩

/-- One step of structural equality on all `Ty` values (`Option Bool`). -/
def tyFullEqStep (tyF : Ty → Ty → Option Bool) (exF : Expr → Expr → Option Bool)
    (a b : Ty) : Option Bool :=
  match a with
  | .IntegerType => match b with | .IntegerType => some true | _ => some false
  | .BooleanType => match b with | .BooleanType => some true | _ => some false
  | .UnitType => match b with | .UnitType => some true | _ => some false
  | .CharType => match b with | .CharType => some true | _ => some false
  | .RealType => match b with | .RealType => some true | _ => some false
  | .StringType => match b with | .StringType => some true | _ => some false
  | .BVType s w => match b with | .BVType s' w' => some (s == s' && w == w') | _ => some false
  | .FPType e s => match b with | .FPType e' s' => some (e == e' && s == s') | _ => some false
  | .RoundingModeType => match b with | .RoundingModeType => some true | _ => some false
  | .TypeParameter x => match b with | .TypeParameter y => some (x == y) | _ => some false
  | .TupleType ts => match b with | .TupleType us => listEqM tyF ts us | _ => some false
  | .SetType t => match b with | .SetType u => tyF t u | _ => some false
  | .BagType t => match b with | .BagType u => tyF t u | _ => some false
  | .MapType k v => match b with | .MapType k' v' => optAnd (tyF k k') (tyF v v') | _ => some false
  | .FunctionType ts t => match b with | .FunctionType us u => optAnd (listEqM tyF ts us) (tyF t u) | _ => some false
  | .ADTType s ts => match b with | .ADTType s' us => optAnd (some (s == s')) (listEqM tyF ts us) | _ => some false
  | .RefinementType x t p => match b with | .RefinementType y u q => optAnd (optAnd (some (x == y)) (tyF t u)) (exF p q) | _ => some false
  | .PropType => match b with | .PropType => some true | _ => some false
  | .PiType ps t => match b with | .PiType qs u => optAnd (listEqM (paramEqMWith tyF) ps qs) (tyF t u) | _ => some false
  | .SigmaType ps t => match b with | .SigmaType qs u => optAnd (listEqM (paramEqMWith tyF) ps qs) (tyF t u) | _ => some false

private theorem tyFullEqStep_spec {tyF : Ty → Ty → Option Bool} {exF : Expr → Expr → Option Bool}
    (ht : ∀ a b r, tyF a b = some r → (r = true ↔ a = b))
    (he : ∀ a b r, exF a b = some r → (r = true ↔ a = b))
    (a b : Ty) (r : Bool) (h : tyFullEqStep tyF exF a b = some r) : r = true ↔ a = b := by
  cases a
  · -- IntegerType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- BooleanType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- UnitType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- CharType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- RealType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- StringType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- BVType
    dsimp only [tyFullEqStep] at h; split at h
    · next s' w' => cases h; simp [Bool.and_eq_true, beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- FPType
    dsimp only [tyFullEqStep] at h; split at h
    · next e' s' => cases h; simp [Bool.and_eq_true, beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- RoundingModeType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- TypeParameter
    dsimp only [tyFullEqStep] at h; split at h
    · next y => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- TupleType
    rename_i ts
    dsimp only [tyFullEqStep] at h; split at h
    · next us => exact Iff.trans (listEqM_spec ht ts us r h) ⟨fun h => congrArg Ty.TupleType h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- SetType
    rename_i t
    dsimp only [tyFullEqStep] at h; split at h
    · next u => exact Iff.trans (ht t u r h) ⟨fun h => congrArg Ty.SetType h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- BagType
    rename_i t
    dsimp only [tyFullEqStep] at h; split at h
    · next u => exact Iff.trans (ht t u r h) ⟨fun h => congrArg Ty.BagType h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  · -- MapType
    rename_i k v
    dsimp only [tyFullEqStep] at h; split at h
    · next k' v' =>
      exact Iff.trans (optAnd_spec (ht k k') (ht v v') r h)
        ⟨fun ⟨hk, hv⟩ => by rw [hk, hv], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- FunctionType
    rename_i ts t
    dsimp only [tyFullEqStep] at h; split at h
    · next us u =>
      exact Iff.trans (optAnd_spec (listEqM_spec ht ts us) (ht t u) r h)
        ⟨fun ⟨hts, ht⟩ => by rw [hts, ht], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- ADTType
    rename_i s ts
    dsimp only [tyFullEqStep] at h; split at h
    · next s' us =>
      exact Iff.trans (optAnd_spec (beq_spec s s') (listEqM_spec ht ts us) r h)
        ⟨fun ⟨hs, hts⟩ => by rw [hs, hts], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- RefinementType
    rename_i x t p
    dsimp only [tyFullEqStep] at h; split at h
    · next y u q =>
      exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec x y) (ht t u)) (he p q) r h)
        ⟨fun ⟨⟨hx, htu⟩, hpq⟩ => by rw [hx, htu, hpq], fun heq => by cases heq; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  · -- PropType
    dsimp only [tyFullEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  · -- PiType
    rename_i ps t
    dsimp only [tyFullEqStep] at h; split at h
    · next qs u =>
      exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (ht t u) r h)
        ⟨fun ⟨hps, ht⟩ => by rw [hps, ht], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  · -- SigmaType
    rename_i ps t
    dsimp only [tyFullEqStep] at h; split at h
    · next qs u =>
      exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (ht t u) r h)
        ⟨fun ⟨hps, ht⟩ => by rw [hps, ht], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h

/-- One step of structural equality on all `Expr` values (`Option Bool`). -/
def exprEqStep (tyF : Ty → Ty → Option Bool) (exF : Expr → Expr → Option Bool)
    (a b : Expr) : Option Bool :=
  match a with
  | .Assume p1 b1 => match b with | .Assume p2 b2 => optAnd (exF p1 p2) (exF b1 b2) | _ => some false
  | .Variable x => match b with | .Variable y => some (x == y) | _ => some false
  | .Let x v b1 => match b with | .Let y w b2 => optAnd (optAnd (some (x == y)) (exF v w)) (exF b1 b2) | _ => some false
  | .Application f as => match b with | .Application g bs => optAnd (exF f g) (listEqM exF as bs) | _ => some false
  | .Lambda ps b1 => match b with | .Lambda qs b2 => optAnd (listEqM (paramEqMWith tyF) ps qs) (exF b1 b2) | _ => some false
  | .Forall ps b1 => match b with | .Forall qs b2 => optAnd (listEqM (paramEqMWith tyF) ps qs) (exF b1 b2) | _ => some false
  | .UninterpretedCall f ts as => match b with | .UninterpretedCall g us bs => optAnd (optAnd (some (f == g)) (listEqM tyF ts us)) (listEqM exF as bs) | _ => some false
  | .Error => match b with | .Error => some true | _ => some false
  | .FunctionInvocation f ts as => match b with | .FunctionInvocation g us bs => optAnd (optAnd (some (f == g)) (listEqM tyF ts us)) (listEqM exF as bs) | _ => some false
  | .IfExpr c t e => match b with | .IfExpr c' t' e' => optAnd (optAnd (exF c c') (exF t t')) (exF e e') | _ => some false
  | .CharLiteral c => match b with | .CharLiteral c' => some (c == c') | _ => some false
  | .BVLiteral s w v => match b with | .BVLiteral s' w' v' => some (s == s' && w == w' && v == v') | _ => some false
  | .IntegerLiteral v => match b with | .IntegerLiteral v' => some (v == v') | _ => some false
  | .FractionLiteral n d => match b with | .FractionLiteral n' d' => some (n == n' && d == d') | _ => some false
  | .FPLiteral e s v => match b with | .FPLiteral e' s' v' => some (e == e' && s == s' && v == v') | _ => some false
  | .BooleanLiteral v => match b with | .BooleanLiteral v' => some (v == v') | _ => some false
  | .StringLiteral cs => match b with | .StringLiteral cs' => some (intsBeq cs cs') | _ => some false
  | .UnitLiteral => match b with | .UnitLiteral => some true | _ => some false
  | .RoundNearestTiesToEven => match b with | .RoundNearestTiesToEven => some true | _ => some false
  | .RoundNearestTiesToAway => match b with | .RoundNearestTiesToAway => some true | _ => some false
  | .RoundTowardPositive => match b with | .RoundTowardPositive => some true | _ => some false
  | .RoundTowardNegative => match b with | .RoundTowardNegative => some true | _ => some false
  | .RoundTowardZero => match b with | .RoundTowardZero => some true | _ => some false
  | .ADT x ts as => match b with | .ADT y us bs => optAnd (optAnd (some (x == y)) (listEqM tyF ts us)) (listEqM exF as bs) | _ => some false
  | .IsConstructor e x => match b with | .IsConstructor e' y => optAnd (exF e e') (some (x == y)) | _ => some false
  | .ADTSelector e x => match b with | .ADTSelector e' y => optAnd (exF e e') (some (x == y)) | _ => some false
  | .Equals l r => match b with | .Equals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .And es => match b with | .And fs => listEqM exF es fs | _ => some false
  | .Or es => match b with | .Or fs => listEqM exF es fs | _ => some false
  | .Implies l r => match b with | .Implies l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Not e => match b with | .Not e' => exF e e' | _ => some false
  | .StringConcat l r => match b with | .StringConcat l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SubString e s t => match b with | .SubString e' s' t' => optAnd (optAnd (exF e e') (exF s s')) (exF t t') | _ => some false
  | .StringLength e => match b with | .StringLength e' => exF e e' | _ => some false
  | .Plus l r => match b with | .Plus l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Minus l r => match b with | .Minus l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .UMinus e => match b with | .UMinus e' => exF e e' | _ => some false
  | .Times l r => match b with | .Times l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Division l r => match b with | .Division l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Remainder l r => match b with | .Remainder l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .Modulo l r => match b with | .Modulo l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .LessThan l r => match b with | .LessThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .GreaterThan l r => match b with | .GreaterThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .LessEquals l r => match b with | .LessEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .GreaterEquals l r => match b with | .GreaterEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVNot e => match b with | .BVNot e' => exF e e' | _ => some false
  | .BVAnd l r => match b with | .BVAnd l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVOr l r => match b with | .BVOr l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVXor l r => match b with | .BVXor l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVShiftLeft l r => match b with | .BVShiftLeft l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVAShiftRight l r => match b with | .BVAShiftRight l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVLShiftRight l r => match b with | .BVLShiftRight l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BVNarrowingCast e w => match b with | .BVNarrowingCast e' w' => optAnd (exF e e') (some (w == w')) | _ => some false
  | .BVWideningCast e w => match b with | .BVWideningCast e' w' => optAnd (exF e e') (some (w == w')) | _ => some false
  | .BVUnsignedToSigned e => match b with | .BVUnsignedToSigned e' => exF e e' | _ => some false
  | .BVSignedToUnsigned e => match b with | .BVSignedToUnsigned e' => exF e e' | _ => some false
  | .BVToInt e => match b with | .BVToInt e' => exF e e' | _ => some false
  | .IntToBV w s e => match b with | .IntToBV w' s' e' => optAnd (some (w == w' && s == s')) (exF e e') | _ => some false
  | .FPEquals l r => match b with | .FPEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPAdd rm l r => match b with | .FPAdd rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPSub rm l r => match b with | .FPSub rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPUMinus e => match b with | .FPUMinus e' => exF e e' | _ => some false
  | .FPFMA rm e1 e2 e3 => match b with | .FPFMA rm' e1' e2' e3' => optAnd (optAnd (optAnd (exF rm rm') (exF e1 e1')) (exF e2 e2')) (exF e3 e3') | _ => some false
  | .FPMul rm l r => match b with | .FPMul rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPDiv rm l r => match b with | .FPDiv rm' l' r' => optAnd (optAnd (exF rm rm') (exF l l')) (exF r r') | _ => some false
  | .FPAbs e => match b with | .FPAbs e' => exF e e' | _ => some false
  | .FPMax l r => match b with | .FPMax l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPMin l r => match b with | .FPMin l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPRound rm e => match b with | .FPRound rm' e' => optAnd (exF rm rm') (exF e e') | _ => some false
  | .Sqrt rm e => match b with | .Sqrt rm' e' => optAnd (exF rm rm') (exF e e') | _ => some false
  | .FPCast ex sg rm e => match b with | .FPCast ex' sg' rm' e' => optAnd (optAnd (some (ex == ex' && sg == sg')) (exF rm rm')) (exF e e') | _ => some false
  | .FPFromBinary ex sg e => match b with | .FPFromBinary ex' sg' e' => optAnd (some (ex == ex' && sg == sg')) (exF e e') | _ => some false
  | .FPToBV w s rm e => match b with | .FPToBV w' s' rm' e' => optAnd (optAnd (some (w == w' && s == s')) (exF rm rm')) (exF e e') | _ => some false
  | .FPToReal e => match b with | .FPToReal e' => exF e e' | _ => some false
  | .FPLessThan l r => match b with | .FPLessThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPGreaterThan l r => match b with | .FPGreaterThan l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPLessEquals l r => match b with | .FPLessEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPGreaterEquals l r => match b with | .FPGreaterEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FPIsZero e => match b with | .FPIsZero e' => exF e e' | _ => some false
  | .FPIsInfinite e => match b with | .FPIsInfinite e' => exF e e' | _ => some false
  | .FPIsNaN e => match b with | .FPIsNaN e' => exF e e' | _ => some false
  | .FPIsNegative e => match b with | .FPIsNegative e' => exF e e' | _ => some false
  | .FPIsPositive e => match b with | .FPIsPositive e' => exF e e' | _ => some false
  | .FPIsNormal e => match b with | .FPIsNormal e' => exF e e' | _ => some false
  | .FPIsSubnormal e => match b with | .FPIsSubnormal e' => exF e e' | _ => some false
  | .Tuple es => match b with | .Tuple fs => listEqM exF es fs | _ => some false
  | .TupleSelect e i => match b with | .TupleSelect e' j => optAnd (exF e e') (some (i == j)) | _ => some false
  | .FiniteSet es t => match b with | .FiniteSet fs u => optAnd (listEqM exF es fs) (tyF t u) | _ => some false
  | .SetAdd s e => match b with | .SetAdd s' e' => optAnd (exF s s') (exF e e') | _ => some false
  | .ElementOfSet e s => match b with | .ElementOfSet e' s' => optAnd (exF e e') (exF s s') | _ => some false
  | .SubsetOf l r => match b with | .SubsetOf l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SetIntersection l r => match b with | .SetIntersection l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SetUnion l r => match b with | .SetUnion l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .SetDifference l r => match b with | .SetDifference l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FiniteBag ps t => match b with | .FiniteBag qs u => optAnd (listEqM (exprPairEqMWith exF) ps qs) (tyF t u) | _ => some false
  | .BagAdd bg e => match b with | .BagAdd bg' e' => optAnd (exF bg bg') (exF e e') | _ => some false
  | .MultiplicityInBag e bg => match b with | .MultiplicityInBag e' bg' => optAnd (exF e e') (exF bg bg') | _ => some false
  | .BagIntersection l r => match b with | .BagIntersection l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BagUnion l r => match b with | .BagUnion l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .BagDifference l r => match b with | .BagDifference l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .FiniteMap ps d k v => match b with | .FiniteMap qs d' k' v' => optAnd (optAnd (optAnd (listEqM (exprPairEqMWith exF) ps qs) (exF d d')) (tyF k k')) (tyF v v') | _ => some false
  | .MapApply m k => match b with | .MapApply m' k' => optAnd (exF m m') (exF k k') | _ => some false
  | .MapUpdated m k v => match b with | .MapUpdated m' k' v' => optAnd (optAnd (exF m m') (exF k k')) (exF v v') | _ => some false
  | .MapMerge m a1 a2 => match b with | .MapMerge m' b1 b2 => optAnd (optAnd (exF m m') (exF a1 b1)) (exF a2 b2) | _ => some false
  | .PropAnd es => match b with | .PropAnd fs => listEqM exF es fs | _ => some false
  | .PropOr es => match b with | .PropOr fs => listEqM exF es fs | _ => some false
  | .PropImplies l r => match b with | .PropImplies l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .PropNot e => match b with | .PropNot e' => exF e e' | _ => some false
  | .PropEquals l r => match b with | .PropEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .PropIf c t e => match b with | .PropIf c' t' e' => optAnd (optAnd (exF c c') (exF t t')) (exF e e') | _ => some false
  | .PropAssume p b1 => match b with | .PropAssume q b2 => optAnd (exF p q) (exF b1 b2) | _ => some false
  | .ExtEquals l r => match b with | .ExtEquals l' r' => optAnd (exF l l') (exF r r') | _ => some false
  | .ExtElementOfSet e s => match b with | .ExtElementOfSet e' s' => optAnd (exF e e') (exF s s') | _ => some false
  | .ExtSubsetOf l r => match b with | .ExtSubsetOf l' r' => optAnd (exF l l') (exF r r') | _ => some false

private theorem exprEqStep_spec {tyF : Ty → Ty → Option Bool} {exF : Expr → Expr → Option Bool}
    (ht : ∀ a b r, tyF a b = some r → (r = true ↔ a = b))
    (he : ∀ a b r, exF a b = some r → (r = true ↔ a = b))
    (a b : Expr) (r : Bool) (h : exprEqStep tyF exF a b = some r) : r = true ↔ a = b := by
  cases a with
  | Assume p1 b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next p2 b2 => exact Iff.trans (optAnd_spec (he p1 p2) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Variable x =>
    dsimp only [exprEqStep] at h; split at h
    · next y => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Let x v b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next y w b2 => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec x y) (he v w)) (he b1 b2) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | Application f as =>
    dsimp only [exprEqStep] at h; split at h
    · next g bs => exact Iff.trans (optAnd_spec (he f g) (listEqM_spec he as bs) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Lambda ps b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next qs b2 => exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Forall ps b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next qs b2 => exact Iff.trans (optAnd_spec (listEqM_spec (paramEqMWith_spec ht) ps qs) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | UninterpretedCall f ts as =>
    dsimp only [exprEqStep] at h; split at h
    · next g us bs => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec f g) (listEqM_spec ht ts us)) (listEqM_spec he as bs) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | Error =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | FunctionInvocation f ts as =>
    dsimp only [exprEqStep] at h; split at h
    · next g us bs => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec f g) (listEqM_spec ht ts us)) (listEqM_spec he as bs) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | IfExpr c t e =>
    dsimp only [exprEqStep] at h; split at h
    · next c' t' e' => exact Iff.trans (optAnd_spec (optAnd_spec (he c c') (he t t')) (he e e') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | CharLiteral c =>
    dsimp only [exprEqStep] at h; split at h
    · next c' => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVLiteral s w v =>
    dsimp only [exprEqStep] at h; split at h
    · next s' w' v' => cases h; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | IntegerLiteral v =>
    dsimp only [exprEqStep] at h; split at h
    · next v' => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FractionLiteral n d =>
    dsimp only [exprEqStep] at h; split at h
    · next n' d' => cases h; simp [Bool.and_eq_true, beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPLiteral e s v =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' v' => cases h; simp [Bool.and_eq_true, beq_iff_eq, and_assoc]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | BooleanLiteral v =>
    dsimp only [exprEqStep] at h; split at h
    · next v' => cases h; simp [beq_iff_eq]
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | StringLiteral cs =>
    dsimp only [exprEqStep] at h; split at h
    · next cs' =>
      cases h
      exact Iff.trans (intsBeq_spec cs cs' _ rfl)
        ⟨fun hcs => congrArg Expr.StringLiteral hcs, fun he => by cases he; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | UnitLiteral =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundNearestTiesToEven =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundNearestTiesToAway =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundTowardPositive =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundTowardNegative =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | RoundTowardZero =>
    dsimp only [exprEqStep] at h; split at h
    · exact optBool_iff_true rfl h
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne rfl) h
  | ADT x ts as =>
    dsimp only [exprEqStep] at h; split at h
    · next y us bs => exact Iff.trans (optAnd_spec (optAnd_spec (beq_spec x y) (listEqM_spec ht ts us)) (listEqM_spec he as bs) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | IsConstructor e x =>
    dsimp only [exprEqStep] at h; split at h
    · next e' y => exact Iff.trans (optAnd_spec (he e e') (beq_spec x y) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ADTSelector e x =>
    dsimp only [exprEqStep] at h; split at h
    · next e' y => exact Iff.trans (optAnd_spec (he e e') (beq_spec x y) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Equals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | And es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.And h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Or es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.Or h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Implies l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Not e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.Not h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | StringConcat l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SubString e s t =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' t' => exact Iff.trans (optAnd_spec (optAnd_spec (he e e') (he s s')) (he t t') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | StringLength e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.StringLength h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Plus l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Minus l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | UMinus e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.UMinus h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Times l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Division l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Remainder l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Modulo l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | LessThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | GreaterThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | LessEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | GreaterEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVNot e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVNot h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVAnd l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVOr l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVXor l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVShiftLeft l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVAShiftRight l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVLShiftRight l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVNarrowingCast e w =>
    dsimp only [exprEqStep] at h; split at h
    · next e' w' => exact Iff.trans (optAnd_spec (he e e') (beq_spec w w') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVWideningCast e w =>
    dsimp only [exprEqStep] at h; split at h
    · next e' w' => exact Iff.trans (optAnd_spec (he e e') (beq_spec w w') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BVUnsignedToSigned e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVUnsignedToSigned h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVSignedToUnsigned e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVSignedToUnsigned h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | BVToInt e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.BVToInt h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | IntToBV w s e =>
    dsimp only [exprEqStep] at h; split at h
    · next w' s' e' =>
      exact Iff.trans (optAnd_spec (pairBeq_spec _ _ _ _) (he e e') r h)
        ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPAdd rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPSub rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPUMinus e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPUMinus h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPFMA rm e1 e2 e3 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' e1' e2' e3' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (optAnd_spec (he rm rm') (he e1 e1')) (he e2 e2')) (he e3 e3') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | FPMul rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPDiv rm l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' l' r' => exact Iff.trans (optAnd_spec (optAnd_spec (he rm rm') (he l l')) (he r0 r') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPAbs e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPAbs h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPMax l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPMin l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPRound rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' e' => exact Iff.trans (optAnd_spec (he rm rm') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | Sqrt rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next rm' e' => exact Iff.trans (optAnd_spec (he rm rm') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPCast ex sg rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next ex' sg' rm' e' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (pairBeq_spec _ _ _ _) (he rm rm')) (he e e') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | FPFromBinary ex sg e =>
    dsimp only [exprEqStep] at h; split at h
    · next ex' sg' e' =>
      exact Iff.trans (optAnd_spec (pairBeq_spec _ _ _ _) (he e e') r h)
        ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | FPToBV w s rm e =>
    dsimp only [exprEqStep] at h; split at h
    · next w' s' rm' e' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (pairBeq_spec _ _ _ _) (he rm rm')) (he e e') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | FPToReal e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPToReal h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPLessThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPGreaterThan l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPLessEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPGreaterEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FPIsZero e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsZero h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsInfinite e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsInfinite h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsNaN e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsNaN h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsNegative e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsNegative h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsPositive e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsPositive h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsNormal e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsNormal h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | FPIsSubnormal e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.FPIsSubnormal h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | Tuple es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.Tuple h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | TupleSelect e i =>
    dsimp only [exprEqStep] at h; split at h
    · next e' j => exact Iff.trans (optAnd_spec (he e e') (beq_spec i j) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FiniteSet es t =>
    dsimp only [exprEqStep] at h; split at h
    · next fs u => exact Iff.trans (optAnd_spec (listEqM_spec he es fs) (ht t u) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetAdd s e =>
    dsimp only [exprEqStep] at h; split at h
    · next s' e' => exact Iff.trans (optAnd_spec (he s s') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ElementOfSet e s =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' => exact Iff.trans (optAnd_spec (he e e') (he s s') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SubsetOf l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetIntersection l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetUnion l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | SetDifference l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FiniteBag ps t =>
    dsimp only [exprEqStep] at h; split at h
    · next qs u => exact Iff.trans (optAnd_spec (listEqM_spec (exprPairEqMWith_spec he) ps qs) (ht t u) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagAdd bg e =>
    dsimp only [exprEqStep] at h; split at h
    · next bg' e' => exact Iff.trans (optAnd_spec (he bg bg') (he e e') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | MultiplicityInBag e bg =>
    dsimp only [exprEqStep] at h; split at h
    · next e' bg' => exact Iff.trans (optAnd_spec (he e e') (he bg bg') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagIntersection l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagUnion l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | BagDifference l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | FiniteMap ps d k v =>
    dsimp only [exprEqStep] at h; split at h
    · next qs d' k' v' =>
      exact Iff.trans (optAnd_spec (optAnd_spec (optAnd_spec (listEqM_spec (exprPairEqMWith_spec he) ps qs) (he d d')) (ht k k')) (ht v v') r h)
        ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by rw [h1, h2, h3, h4], fun he => by cases he; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ _ rfl) h
  | MapApply m k =>
    dsimp only [exprEqStep] at h; split at h
    · next m' k' => exact Iff.trans (optAnd_spec (he m m') (he k k') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | MapUpdated m k v =>
    dsimp only [exprEqStep] at h; split at h
    · next m' k' v' => exact Iff.trans (optAnd_spec (optAnd_spec (he m m') (he k k')) (he v v') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | MapMerge m a1 a2 =>
    dsimp only [exprEqStep] at h; split at h
    · next m' b1 b2 => exact Iff.trans (optAnd_spec (optAnd_spec (he m m') (he a1 b1)) (he a2 b2) r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | PropAnd es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.PropAnd h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | PropOr es =>
    dsimp only [exprEqStep] at h; split at h
    · next fs => exact Iff.trans (listEqM_spec he es fs r h) ⟨fun h => congrArg Expr.PropOr h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | PropImplies l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | PropNot e =>
    dsimp only [exprEqStep] at h; split at h
    · next e' => exact Iff.trans (he e e' r h) ⟨fun h => congrArg Expr.PropNot h, fun h => by cases h; rfl⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ rfl) h
  | PropEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | PropIf c t e =>
    dsimp only [exprEqStep] at h; split at h
    · next c' t' e' => exact Iff.trans (optAnd_spec (optAnd_spec (he c c') (he t t')) (he e e') r h) ⟨fun ⟨⟨h1, h2⟩, h3⟩ => by rw [h1, h2, h3], fun he => by cases he; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ _ rfl) h
  | PropAssume p b1 =>
    dsimp only [exprEqStep] at h; split at h
    · next q b2 => exact Iff.trans (optAnd_spec (he p q) (he b1 b2) r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ExtEquals l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ExtElementOfSet e s =>
    dsimp only [exprEqStep] at h; split at h
    · next e' s' => exact Iff.trans (optAnd_spec (he e e') (he s s') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h
  | ExtSubsetOf l r0 =>
    dsimp only [exprEqStep] at h; split at h
    · next l' r' => exact Iff.trans (optAnd_spec (he l l') (he r0 r') r h) ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun he => by cases he; exact ⟨rfl, rfl⟩⟩
    · next hne => exact optBool_iff_false (fun heq => by cases heq; exact hne _ _ rfl) h

mutual
/-- Fuel-bounded computable equality on `Ty`. -/
def tyFullEqFuel : Nat → Ty → Ty → Option Bool
  | 0, _, _ => none
  | n + 1, a, b => tyFullEqStep (tyFullEqFuel n) (exprEqFuel n) a b

/-- Fuel-bounded computable equality on `Expr`. -/
def exprEqFuel : Nat → Expr → Expr → Option Bool
  | 0, _, _ => none
  | n + 1, a, b => exprEqStep (tyFullEqFuel n) (exprEqFuel n) a b
end

private theorem fullEqFuel_spec : ∀ n : Nat,
    (∀ a b r, tyFullEqFuel n a b = some r → (r = true ↔ a = b)) ∧
    (∀ a b r, exprEqFuel n a b = some r → (r = true ↔ a = b))
  | 0 => ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | n + 1 =>
    let ⟨ht, he⟩ := fullEqFuel_spec n
    ⟨fun a b r h => tyFullEqStep_spec ht he a b r h, fun a b r h => exprEqStep_spec ht he a b r h⟩

/-- Computable structural equality on `Expr`. -/
def exprBeq (a b : Expr) : Bool :=
  match exprEqFuel (exprDepth a + 1) a b with
  | some true => true
  | _ => false

theorem exprBeq_eq (a b : Expr) (h : exprBeq a b = true) : a = b := by
  unfold exprBeq at h
  split at h
  · next heq => exact ((fullEqFuel_spec (exprDepth a + 1)).2 a b true heq).mp rfl
  · cases h

/-- Computable `append_pairs`. -/
def appendPairs : List IdPair → List IdPair → List IdPair
  | [], ys => ys
  | x :: rest, ys => x :: appendPairs rest ys

theorem appendPairs_eq : ∀ xs ys, appendPairs xs ys = append_pairs xs ys
  | [], ys => rfl
  | x :: rest, ys => by simp only [appendPairs, append_pairs, appendPairs_eq rest ys]

/-- Three-valued `join_pairs` (`none` = out of fuel, `some none` = mismatch). -/
def joinPairsM : Option (Option (List IdPair)) → Option (Option (List IdPair)) → Option (Option (List IdPair))
  | some none, _ => some none
  | _, some none => some none
  | some (some xs), some (some ys) => some (some (appendPairs xs ys))
  | _, _ => none

private theorem joinPairsM_eq {a b : Option (Option (List IdPair))} {A B : Option (List IdPair)}
    (ha : ∀ r, a = some r → A = r) (hb : ∀ r, b = some r → B = r)
    {res : Option (List IdPair)} (h : joinPairsM a b = some res) : join_pairs A B = res := by
  cases a with
  | none =>
    cases b with
    | none => simp [joinPairsM] at h
    | some ob =>
      cases ob
      · cases h; simp [hb none rfl, join_pairs]; cases A <;> rfl
      · simp [joinPairsM] at h
  | some oa =>
    cases oa with
    | none => cases h; simp [ha none rfl, join_pairs]
    | some xs =>
      cases b with
      | none => simp [joinPairsM] at h
      | some ob =>
        cases ob with
        | none => cases h; simp [hb none rfl, join_pairs]; cases A <;> rfl
        | some ys =>
          cases h
          simp [ha (some xs) rfl, hb (some ys) rfl, join_pairs, appendPairs_eq]

section PairEnv
/-! The computable match is that of two lambdas read in one type environment `T`, any one. -/
variable {T : List TypeBinding}

/-- Computes `pairs_if` lifted to `Option (Option (List IdPair))`. -/
def pairsIfB (c : Bool) : Option (Option (List IdPair)) :=
  some (if c then some [] else none)

private theorem pairsIfB_eq {c : Bool} {P : Prop} {d : Decidable P}
    (hc : c = true ↔ P) {res : Option (List IdPair)} (h : pairsIfB c = some res) :
    pairs_if (@decide P d) = res := by
  cases h
  cases b : c with
  | false =>
    have hnp : ¬ P := fun hp => Bool.false_ne_true (b ▸ hc.mpr hp)
    simp [pairsIfB, b, pairs_if, decide_eq_false hnp]
  | true =>
    have hp : P := hc.mp b
    simp [pairsIfB, b, pairs_if, decide_eq_true hp]

/-- Lifts a three-valued equality result to `pairs_if`. -/
def pairsIfOpt : Option Bool → Option (Option (List IdPair))
  | none => none
  | some c => pairsIfB c

private theorem pairsIfOpt_eq {o : Option Bool} {P : Prop} {d : Decidable P}
    (ho : ∀ b, o = some b → (b = true ↔ P)) {res : Option (List IdPair)}
    (h : pairsIfOpt o = some res) : pairs_if (@decide P d) = res := by
  cases o with
  | none => cases h
  | some b => exact pairsIfB_eq (ho b rfl) h

/-- Computable `pair_var`. -/
def pairVarB : List IdPair → Id → Id → Option (List IdPair)
  | [], x, y => some [.IdPair x y]
  | .IdPair a b :: rest, x, y =>
    if x == a then (if y == b then some [] else none)
    else if y == b then none
    else pairVarB rest x y

theorem pairVarB_eq : ∀ rho x y, pairVarB rho x y = pair_var rho x y
  | [], x, y => rfl
  | .IdPair a b :: rest, x, y => by
    unfold pairVarB pair_var
    by_cases hx : x = a
    · simp only [hx, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
      by_cases hy : y = b
      · simp [hy, pairs_if]
      · simp [hy, pairs_if, beq_false_of_ne hy]
    · simp only [hx, beq_false_of_ne hx, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      by_cases hy : y = b
      · simp [hy]
      · simp only [hy, beq_false_of_ne hy, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        exact pairVarB_eq rest x y

/-- Computable `bind_pairs`. -/
def bindPairs : List Param → List Param → List IdPair → List IdPair
  | [], _, rho => rho
  | .Param _ _ :: _, [], rho => rho
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => .IdPair x y :: bindPairs ps2 qs2 rho

theorem bindPairs_eq : ∀ ps qs rho, bindPairs ps qs rho = bind_pairs ps qs rho
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => by
    simp only [bindPairs, bind_pairs, bindPairs_eq ps2 qs2 rho]

/-- Computable `bind_pairs_seq`. -/
def bindPairsSeq : List Param → List Param → List IdPair → List IdPair
  | [], _, rho => rho
  | .Param _ _ :: _, [], rho => rho
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => bindPairsSeq ps2 qs2 (.IdPair x y :: rho)

theorem bindPairsSeq_eq : ∀ ps qs rho, bindPairsSeq ps qs rho = bind_pairs_seq ps qs rho
  | [], _, _ => rfl
  | .Param _ _ :: _, [], _ => rfl
  | .Param x _ :: ps2, .Param y _ :: qs2, rho => by
    simp only [bindPairsSeq, bind_pairs_seq, bindPairsSeq_eq ps2 qs2 (.IdPair x y :: rho)]

/-- Helper for `pair_types` given a `Ty` matcher. -/
def pairTypesWith (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (rho : List IdPair) : List Ty → List Ty → Option (Option (List IdPair))
  | [], [] => some (some [])
  | t :: ts2, u :: us2 => joinPairsM (tyP rho t u) (pairTypesWith tyP rho ts2 us2)
  | _, _ => some none

private theorem pairTypesWith_eq {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho t u res, tyP rho t u = some res → pair_type T T rho t u = res)
    (rho : List IdPair) : ∀ ts us res, pairTypesWith tyP rho ts us = some res → pair_types T T rho ts us = res
  | [], [], res, h => by rw [pair_types.eq_def]; cases h; rfl
  | [], _ :: _, res, h => by rw [pair_types.eq_def]; cases h; rfl
  | _ :: _, [], res, h => by rw [pair_types.eq_def]; cases h; rfl
  | t :: ts2, u :: us2, res, h => by
    rw [pair_types.eq_def]
    exact joinPairsM_eq (fun r hr => hty rho t u r hr) (fun r hr => pairTypesWith_eq hty rho ts2 us2 r hr) h

/-- Helper for `pair_params` given a `Ty` matcher. -/
def pairParamsWith (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (rho : List IdPair) : List Param → List Param → Option (Option (List IdPair))
  | [], [] => some (some [])
  | .Param x t :: ps2, .Param y u :: qs2 =>
    joinPairsM (tyP rho t u) (pairParamsWith tyP (.IdPair x y :: rho) ps2 qs2)
  | _, _ => some none

private theorem pairParamsWith_eq {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho t u res, tyP rho t u = some res → pair_type T T rho t u = res) :
    ∀ rho ps qs res, pairParamsWith tyP rho ps qs = some res → pair_params T T rho ps qs = res
  | _, [], [], res, h => by rw [pair_params.eq_def]; cases h; rfl
  | _, [], _ :: _, res, h => by rw [pair_params.eq_def]; cases h; rfl
  | _, .Param _ _ :: _, [], res, h => by rw [pair_params.eq_def]; cases h; rfl
  | rho, .Param x t :: ps2, .Param y u :: qs2, res, h => by
    rw [pair_params.eq_def]
    exact joinPairsM_eq (fun r hr => hty rho t u r hr)
      (fun r hr => pairParamsWith_eq hty (.IdPair x y :: rho) ps2 qs2 r hr) h

/-- Helper for `pair_exprs` given an `Expr` matcher. -/
def pairExprsWith (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) : List Expr → List Expr → Option (Option (List IdPair))
  | [], [] => some (some [])
  | e :: es2, f :: fs2 => joinPairsM (exP rho e f) (pairExprsWith exP rho es2 fs2)
  | _, _ => some none

private theorem pairExprsWith_eq {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho e f res, exP rho e f = some res → pair_expr T T rho e f = res)
    (rho : List IdPair) : ∀ es fs res, pairExprsWith exP rho es fs = some res → pair_exprs T T rho es fs = res
  | [], [], res, h => by rw [pair_exprs.eq_def]; cases h; rfl
  | [], _ :: _, res, h => by rw [pair_exprs.eq_def]; cases h; rfl
  | _ :: _, [], res, h => by rw [pair_exprs.eq_def]; cases h; rfl
  | e :: es2, f :: fs2, res, h => by
    rw [pair_exprs.eq_def]
    exact joinPairsM_eq (fun r hr => hex rho e f r hr) (fun r hr => pairExprsWith_eq hex rho es2 fs2 r hr) h

/-- Helper for `pair_entries` given an `Expr` matcher. -/
def pairEntriesWith (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) : List ExprPair → List ExprPair → Option (Option (List IdPair))
  | [], [] => some (some [])
  | .ExprPair a b :: es2, .ExprPair c d :: fs2 =>
    joinPairsM (joinPairsM (exP rho a c) (exP rho b d)) (pairEntriesWith exP rho es2 fs2)
  | _, _ => some none

private theorem pairEntriesWith_eq {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho e f res, exP rho e f = some res → pair_expr T T rho e f = res)
    (rho : List IdPair) : ∀ es fs res, pairEntriesWith exP rho es fs = some res → pair_entries T T rho es fs = res
  | [], [], res, h => by rw [pair_entries.eq_def]; cases h; rfl
  | [], _ :: _, res, h => by rw [pair_entries.eq_def]; cases h; rfl
  | .ExprPair _ _ :: _, [], res, h => by rw [pair_entries.eq_def]; cases h; rfl
  | .ExprPair a b :: es2, .ExprPair c d :: fs2, res, h => by
    rw [pair_entries.eq_def]
    exact joinPairsM_eq
      (fun _ hr => joinPairsM_eq (fun r1 hr1 => hex rho a c r1 hr1) (fun r2 hr2 => hex rho b d r2 hr2) hr)
      (fun r hr => pairEntriesWith_eq hex rho es2 fs2 r hr) h

/-- One step of computable `pair_shape`. -/
def pairShapeStep (tyEq : Ty → Ty → Option Bool)
    (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) (t u : Ty) : Option (Option (List IdPair)) :=
  match t with
  | .IntegerType => match u with | .IntegerType => some (some []) | _ => some none
  | .BooleanType => match u with | .BooleanType => some (some []) | _ => some none
  | .UnitType => match u with | .UnitType => some (some []) | _ => some none
  | .CharType => match u with | .CharType => some (some []) | _ => some none
  | .RealType => match u with | .RealType => some (some []) | _ => some none
  | .StringType => match u with | .StringType => some (some []) | _ => some none
  | .BVType s1 w1 => match u with | .BVType s2 w2 => joinPairsM (pairsIfB (s1 == s2)) (pairsIfB (w1 == w2)) | _ => some none
  | .FPType e1 s1 => match u with | .FPType e2 s2 => joinPairsM (pairsIfB (e1 == e2)) (pairsIfB (s1 == s2)) | _ => some none
  | .RoundingModeType => match u with | .RoundingModeType => some (some []) | _ => some none
  | .TypeParameter x1 => match u with | .TypeParameter x2 => pairsIfB (x1 == x2) | _ => some none
  | .TupleType ts1 => match u with | .TupleType ts2 => pairTypesWith tyP rho ts1 ts2 | _ => some none
  | .SetType t1 => match u with | .SetType t2 => tyP rho t1 t2 | _ => some none
  | .BagType t1 => match u with | .BagType t2 => tyP rho t1 t2 | _ => some none
  | .MapType f1 t1 => match u with | .MapType f2 t2 => joinPairsM (tyP rho f1 f2) (tyP rho t1 t2) | _ => some none
  | .FunctionType f1 t1 => match u with | .FunctionType f2 t2 => joinPairsM (pairTypesWith tyP rho f1 f2) (tyP rho t1 t2) | _ => some none
  | .ADTType s1 ts1 => match u with | .ADTType s2 ts2 => joinPairsM (pairsIfB (s1 == s2)) (pairTypesWith tyP rho ts1 ts2) | _ => some none
  | .RefinementType x1 b1 p1 => match u with | .RefinementType x2 b2 p2 => joinPairsM (tyP rho b1 b2) (exP (.IdPair x1 x2 :: rho) p1 p2) | _ => some none
  | .PropType => match u with | .PropType => some (some []) | _ => some none
  | .PiType ps1 t1 => match u with | .PiType ps2 t2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (tyP (bindPairs ps1 ps2 rho) t1 t2) | _ => some none
  | .SigmaType ps1 t1 => match u with | .SigmaType ps2 t2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (tyP (bindPairsSeq ps1 ps2 rho) t1 t2) | _ => some none

private theorem pairShapeStep_eq {tyEq : Ty → Ty → Option Bool}
    (htEq : ∀ a b r, tyEq a b = some r → (r = true ↔ a = b))
    {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho a b res, tyP rho a b = some res → pair_type T T rho a b = res)
    {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho a b res, exP rho a b = some res → pair_expr T T rho a b = res)
    (rho : List IdPair) (t u : Ty) {res : Option (List IdPair)}
    (h : pairShapeStep tyEq tyP exP rho t u = some res) : pair_shape T T rho t u = res := by
  cases t
  · -- IntegerType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- BooleanType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- UnitType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- CharType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- RealType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- StringType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- BVType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  · -- FPType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  · -- RoundingModeType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- TypeParameter
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  · -- TupleType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact pairTypesWith_eq hty rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  · -- SetType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact hty rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  · -- BagType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact hty rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  · -- MapType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hty rho _ _ _ hb) (fun _ hb => hty rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  · -- FunctionType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairTypesWith_eq hty rho _ _ _ hb) (fun _ hb => hty rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  · -- ADTType
    rename_i s1 ts1
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · next s2 ts2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => pairTypesWith_eq hty rho ts1 ts2 _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  · -- RefinementType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hty rho _ _ _ hb) (fun _ hb => hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  · -- PropType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  · -- PiType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairs_eq] at hb; exact hty _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  · -- SigmaType
    dsimp only [pairShapeStep] at h; rw [pair_shape.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairsSeq_eq] at hb; exact hty _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))

/-- Whether a type is a type parameter. -/
def isTyParam : Ty → Bool
  | .TypeParameter _ => true
  | _ => false

/-- One step of computable `pair_type`: type parameters, which the environment may bind, are left
undecided. -/
def pairTypeStep (tyEq : Ty → Ty → Option Bool)
    (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) (t u : Ty) : Option (Option (List IdPair)) :=
  if isTyParam t || isTyParam u then none else pairShapeStep tyEq tyP exP rho t u

private theorem pairTypeStep_eq {tyEq : Ty → Ty → Option Bool}
    (htEq : ∀ a b r, tyEq a b = some r → (r = true ↔ a = b))
    {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho a b res, tyP rho a b = some res → pair_type T T rho a b = res)
    {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho a b res, exP rho a b = some res → pair_expr T T rho a b = res)
    (rho : List IdPair) (t u : Ty) {res : Option (List IdPair)}
    (h : pairTypeStep tyEq tyP exP rho t u = some res) : pair_type T T rho t u = res := by
  unfold pairTypeStep at h
  split at h
  · cases h
  · rename_i hc
    have ht : ∀ x, t ≠ .TypeParameter x := by rintro x rfl; simp [isTyParam] at hc
    have hu : ∀ x, u ≠ .TypeParameter x := by rintro x rfl; simp [isTyParam] at hc
    rw [Inox.Equivalent.pair_type_shape ht (Inox.Equivalent.not_bound hu)]
    exact pairShapeStep_eq htEq hty hex rho t u h

/-- One step of computable `pair_expr`. -/
def pairExprStep (tyEq : Ty → Ty → Option Bool)
    (tyP : List IdPair → Ty → Ty → Option (Option (List IdPair)))
    (exP : List IdPair → Expr → Expr → Option (Option (List IdPair)))
    (rho : List IdPair) (e f : Expr) : Option (Option (List IdPair)) :=
  match e with
  | .Assume p1 b1 => match f with | .Assume p2 b2 => joinPairsM (exP rho p1 p2) (exP rho b1 b2) | _ => some none
  | .Variable x1 => match f with | .Variable x2 => some (pairVarB rho x1 x2) | _ => some none
  | .Let x1 v1 b1 => match f with | .Let x2 v2 b2 => joinPairsM (exP rho v1 v2) (exP (.IdPair x1 x2 :: rho) b1 b2) | _ => some none
  | .Application fn1 as1 => match f with | .Application fn2 as2 => joinPairsM (exP rho fn1 fn2) (pairExprsWith exP rho as1 as2) | _ => some none
  | .Lambda ps1 b1 => match f with | .Lambda ps2 b2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (exP (bindPairs ps1 ps2 rho) b1 b2) | _ => some none
  | .Forall ps1 b1 => match f with | .Forall ps2 b2 => joinPairsM (pairParamsWith tyP rho ps1 ps2) (exP (bindPairs ps1 ps2 rho) b1 b2) | _ => some none
  | .UninterpretedCall x1 ts1 as1 => match f with | .UninterpretedCall x2 ts2 as2 => joinPairsM (pairsIfB (x1 == x2)) (joinPairsM (pairTypesWith tyP rho ts1 ts2) (pairExprsWith exP rho as1 as2)) | _ => some none
  | .Error => match f with | .Error => some (some []) | _ => some none
  | .FunctionInvocation x1 ts1 as1 => match f with | .FunctionInvocation x2 ts2 as2 => joinPairsM (pairsIfB (x1 == x2)) (joinPairsM (pairTypesWith tyP rho ts1 ts2) (pairExprsWith exP rho as1 as2)) | _ => some none
  | .IfExpr c1 t1 e1 => match f with | .IfExpr c2 t2 e2 => joinPairsM (exP rho c1 c2) (joinPairsM (exP rho t1 t2) (exP rho e1 e2)) | _ => some none
  | .CharLiteral c1 => match f with | .CharLiteral c2 => pairsIfB (c1 == c2) | _ => some none
  | .BVLiteral s1 w1 b1 => match f with | .BVLiteral s2 w2 b2 => joinPairsM (pairsIfB (s1 == s2)) (joinPairsM (pairsIfB (w1 == w2)) (pairsIfB (b1 == b2))) | _ => some none
  | .IntegerLiteral v1 => match f with | .IntegerLiteral v2 => pairsIfB (v1 == v2) | _ => some none
  | .FractionLiteral n1 d1 => match f with | .FractionLiteral n2 d2 => joinPairsM (pairsIfB (n1 == n2)) (pairsIfB (d1 == d2)) | _ => some none
  | .FPLiteral ex1 s1 b1 => match f with | .FPLiteral ex2 s2 b2 => joinPairsM (pairsIfB (ex1 == ex2)) (joinPairsM (pairsIfB (s1 == s2)) (pairsIfB (b1 == b2))) | _ => some none
  | .BooleanLiteral v1 => match f with | .BooleanLiteral v2 => pairsIfB (v1 == v2) | _ => some none
  | .StringLiteral cs1 => match f with | .StringLiteral cs2 => pairsIfB (intsBeq cs1 cs2) | _ => some none
  | .UnitLiteral => match f with | .UnitLiteral => some (some []) | _ => some none
  | .RoundNearestTiesToEven => match f with | .RoundNearestTiesToEven => some (some []) | _ => some none
  | .RoundNearestTiesToAway => match f with | .RoundNearestTiesToAway => some (some []) | _ => some none
  | .RoundTowardPositive => match f with | .RoundTowardPositive => some (some []) | _ => some none
  | .RoundTowardNegative => match f with | .RoundTowardNegative => some (some []) | _ => some none
  | .RoundTowardZero => match f with | .RoundTowardZero => some (some []) | _ => some none
  | .ADT x1 ts1 as1 => match f with | .ADT x2 ts2 as2 => joinPairsM (pairsIfB (x1 == x2)) (joinPairsM (pairTypesWith tyP rho ts1 ts2) (pairExprsWith exP rho as1 as2)) | _ => some none
  | .IsConstructor e1 x1 => match f with | .IsConstructor e2 x2 => joinPairsM (exP rho e1 e2) (pairsIfB (x1 == x2)) | _ => some none
  | .ADTSelector e1 x1 => match f with | .ADTSelector e2 x2 => joinPairsM (exP rho e1 e2) (pairsIfB (x1 == x2)) | _ => some none
  | .Equals l1 r1 => match f with | .Equals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .And es1 => match f with | .And es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .Or es1 => match f with | .Or es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .Implies l1 r1 => match f with | .Implies l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Not e1 => match f with | .Not e2 => exP rho e1 e2 | _ => some none
  | .StringConcat l1 r1 => match f with | .StringConcat l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SubString e1 s1 t1 => match f with | .SubString e2 s2 t2 => joinPairsM (exP rho e1 e2) (joinPairsM (exP rho s1 s2) (exP rho t1 t2)) | _ => some none
  | .StringLength e1 => match f with | .StringLength e2 => exP rho e1 e2 | _ => some none
  | .Plus l1 r1 => match f with | .Plus l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Minus l1 r1 => match f with | .Minus l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .UMinus e1 => match f with | .UMinus e2 => exP rho e1 e2 | _ => some none
  | .Times l1 r1 => match f with | .Times l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Division l1 r1 => match f with | .Division l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Remainder l1 r1 => match f with | .Remainder l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .Modulo l1 r1 => match f with | .Modulo l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .LessThan l1 r1 => match f with | .LessThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .GreaterThan l1 r1 => match f with | .GreaterThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .LessEquals l1 r1 => match f with | .LessEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .GreaterEquals l1 r1 => match f with | .GreaterEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVNot e1 => match f with | .BVNot e2 => exP rho e1 e2 | _ => some none
  | .BVAnd l1 r1 => match f with | .BVAnd l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVOr l1 r1 => match f with | .BVOr l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVXor l1 r1 => match f with | .BVXor l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVShiftLeft l1 r1 => match f with | .BVShiftLeft l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVAShiftRight l1 r1 => match f with | .BVAShiftRight l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVLShiftRight l1 r1 => match f with | .BVLShiftRight l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BVNarrowingCast e1 w1 => match f with | .BVNarrowingCast e2 w2 => joinPairsM (exP rho e1 e2) (pairsIfB (w1 == w2)) | _ => some none
  | .BVWideningCast e1 w1 => match f with | .BVWideningCast e2 w2 => joinPairsM (exP rho e1 e2) (pairsIfB (w1 == w2)) | _ => some none
  | .BVUnsignedToSigned e1 => match f with | .BVUnsignedToSigned e2 => exP rho e1 e2 | _ => some none
  | .BVSignedToUnsigned e1 => match f with | .BVSignedToUnsigned e2 => exP rho e1 e2 | _ => some none
  | .BVToInt e1 => match f with | .BVToInt e2 => exP rho e1 e2 | _ => some none
  | .IntToBV w1 s1 e1 => match f with | .IntToBV w2 s2 e2 => joinPairsM (pairsIfB (w1 == w2)) (joinPairsM (pairsIfB (s1 == s2)) (exP rho e1 e2)) | _ => some none
  | .FPEquals l1 r1 => match f with | .FPEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPAdd rm1 l1 r1 => match f with | .FPAdd rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPSub rm1 l1 r1 => match f with | .FPSub rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPUMinus e1 => match f with | .FPUMinus e2 => exP rho e1 e2 | _ => some none
  | .FPFMA rm1 a1 b1 c1 => match f with | .FPFMA rm2 a2 b2 c2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho a1 a2) (joinPairsM (exP rho b1 b2) (exP rho c1 c2))) | _ => some none
  | .FPMul rm1 l1 r1 => match f with | .FPMul rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPDiv rm1 l1 r1 => match f with | .FPDiv rm2 l2 r2 => joinPairsM (exP rho rm1 rm2) (joinPairsM (exP rho l1 l2) (exP rho r1 r2)) | _ => some none
  | .FPAbs e1 => match f with | .FPAbs e2 => exP rho e1 e2 | _ => some none
  | .FPMax l1 r1 => match f with | .FPMax l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPMin l1 r1 => match f with | .FPMin l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPRound rm1 e1 => match f with | .FPRound rm2 e2 => joinPairsM (exP rho rm1 rm2) (exP rho e1 e2) | _ => some none
  | .Sqrt rm1 e1 => match f with | .Sqrt rm2 e2 => joinPairsM (exP rho rm1 rm2) (exP rho e1 e2) | _ => some none
  | .FPCast ex1 sg1 rm1 e1 => match f with | .FPCast ex2 sg2 rm2 e2 => joinPairsM (pairsIfB (ex1 == ex2)) (joinPairsM (pairsIfB (sg1 == sg2)) (joinPairsM (exP rho rm1 rm2) (exP rho e1 e2))) | _ => some none
  | .FPFromBinary ex1 sg1 e1 => match f with | .FPFromBinary ex2 sg2 e2 => joinPairsM (pairsIfB (ex1 == ex2)) (joinPairsM (pairsIfB (sg1 == sg2)) (exP rho e1 e2)) | _ => some none
  | .FPToBV w1 s1 rm1 e1 => match f with | .FPToBV w2 s2 rm2 e2 => joinPairsM (pairsIfB (w1 == w2)) (joinPairsM (pairsIfB (s1 == s2)) (joinPairsM (exP rho rm1 rm2) (exP rho e1 e2))) | _ => some none
  | .FPToReal e1 => match f with | .FPToReal e2 => exP rho e1 e2 | _ => some none
  | .FPLessThan l1 r1 => match f with | .FPLessThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPGreaterThan l1 r1 => match f with | .FPGreaterThan l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPLessEquals l1 r1 => match f with | .FPLessEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPGreaterEquals l1 r1 => match f with | .FPGreaterEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FPIsZero e1 => match f with | .FPIsZero e2 => exP rho e1 e2 | _ => some none
  | .FPIsInfinite e1 => match f with | .FPIsInfinite e2 => exP rho e1 e2 | _ => some none
  | .FPIsNaN e1 => match f with | .FPIsNaN e2 => exP rho e1 e2 | _ => some none
  | .FPIsNegative e1 => match f with | .FPIsNegative e2 => exP rho e1 e2 | _ => some none
  | .FPIsPositive e1 => match f with | .FPIsPositive e2 => exP rho e1 e2 | _ => some none
  | .FPIsNormal e1 => match f with | .FPIsNormal e2 => exP rho e1 e2 | _ => some none
  | .FPIsSubnormal e1 => match f with | .FPIsSubnormal e2 => exP rho e1 e2 | _ => some none
  | .Tuple es1 => match f with | .Tuple es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .TupleSelect e1 i1 => match f with | .TupleSelect e2 i2 => joinPairsM (exP rho e1 e2) (pairsIfB (i1 == i2)) | _ => some none
  | .FiniteSet es1 t1 => match f with | .FiniteSet es2 t2 => joinPairsM (pairExprsWith exP rho es1 es2) (tyP rho t1 t2) | _ => some none
  | .SetAdd s1 e1 => match f with | .SetAdd s2 e2 => joinPairsM (exP rho s1 s2) (exP rho e1 e2) | _ => some none
  | .ElementOfSet e1 s1 => match f with | .ElementOfSet e2 s2 => joinPairsM (exP rho e1 e2) (exP rho s1 s2) | _ => some none
  | .SubsetOf l1 r1 => match f with | .SubsetOf l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SetIntersection l1 r1 => match f with | .SetIntersection l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SetUnion l1 r1 => match f with | .SetUnion l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .SetDifference l1 r1 => match f with | .SetDifference l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FiniteBag ps1 t1 => match f with | .FiniteBag ps2 t2 => joinPairsM (pairEntriesWith exP rho ps1 ps2) (tyP rho t1 t2) | _ => some none
  | .BagAdd b1 e1 => match f with | .BagAdd b2 e2 => joinPairsM (exP rho b1 b2) (exP rho e1 e2) | _ => some none
  | .MultiplicityInBag e1 b1 => match f with | .MultiplicityInBag e2 b2 => joinPairsM (exP rho e1 e2) (exP rho b1 b2) | _ => some none
  | .BagIntersection l1 r1 => match f with | .BagIntersection l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BagUnion l1 r1 => match f with | .BagUnion l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .BagDifference l1 r1 => match f with | .BagDifference l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .FiniteMap ps1 d1 k1 v1 => match f with | .FiniteMap ps2 d2 k2 v2 => joinPairsM (pairEntriesWith exP rho ps1 ps2) (joinPairsM (exP rho d1 d2) (joinPairsM (tyP rho k1 k2) (tyP rho v1 v2))) | _ => some none
  | .MapApply m1 k1 => match f with | .MapApply m2 k2 => joinPairsM (exP rho m1 m2) (exP rho k1 k2) | _ => some none
  | .MapUpdated m1 k1 v1 => match f with | .MapUpdated m2 k2 v2 => joinPairsM (exP rho m1 m2) (joinPairsM (exP rho k1 k2) (exP rho v1 v2)) | _ => some none
  | .MapMerge m1 a1 b1 => match f with | .MapMerge m2 a2 b2 => joinPairsM (exP rho m1 m2) (joinPairsM (exP rho a1 a2) (exP rho b1 b2)) | _ => some none
  | .PropAnd es1 => match f with | .PropAnd es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .PropOr es1 => match f with | .PropOr es2 => pairExprsWith exP rho es1 es2 | _ => some none
  | .PropImplies l1 r1 => match f with | .PropImplies l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .PropNot e1 => match f with | .PropNot e2 => exP rho e1 e2 | _ => some none
  | .PropEquals l1 r1 => match f with | .PropEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .PropIf c1 t1 e1 => match f with | .PropIf c2 t2 e2 => joinPairsM (exP rho c1 c2) (joinPairsM (exP rho t1 t2) (exP rho e1 e2)) | _ => some none
  | .PropAssume p1 b1 => match f with | .PropAssume p2 b2 => joinPairsM (exP rho p1 p2) (exP rho b1 b2) | _ => some none
  | .ExtEquals l1 r1 => match f with | .ExtEquals l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none
  | .ExtElementOfSet e1 s1 => match f with | .ExtElementOfSet e2 s2 => joinPairsM (exP rho e1 e2) (exP rho s1 s2) | _ => some none
  | .ExtSubsetOf l1 r1 => match f with | .ExtSubsetOf l2 r2 => joinPairsM (exP rho l1 l2) (exP rho r1 r2) | _ => some none

private theorem pairExprStep_eq {tyEq : Ty → Ty → Option Bool}
    (htEq : ∀ a b r, tyEq a b = some r → (r = true ↔ a = b))
    {tyP : List IdPair → Ty → Ty → Option (Option (List IdPair))}
    (hty : ∀ rho a b res, tyP rho a b = some res → pair_type T T rho a b = res)
    {exP : List IdPair → Expr → Expr → Option (Option (List IdPair))}
    (hex : ∀ rho a b res, exP rho a b = some res → pair_expr T T rho a b = res)
    (rho : List IdPair) (e f : Expr) {res : Option (List IdPair)}
    (h : pairExprStep tyEq tyP exP rho e f = some res) : pair_expr T T rho e f = res := by
  cases e with
  | Assume p1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Variable x1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; dsimp only; exact (pairVarB_eq rho _ _).symm
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | Let x1 v1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | Application fn1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairExprsWith_eq hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Lambda ps1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairs_eq] at hb; exact hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Forall ps1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairParamsWith_eq hty rho _ _ _ hb)
        (fun _ hb => by rw [bindPairs_eq] at hb; exact hex _ _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | UninterpretedCall x1 ts1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next x2 ts2 as2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq
          (fun _ hc => pairTypesWith_eq hty rho ts1 ts2 _ hc)
          (fun _ hc => pairExprsWith_eq hex rho as1 as2 _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | Error =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | FunctionInvocation x1 ts1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next x2 ts2 as2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq
          (fun _ hc => pairTypesWith_eq hty rho ts1 ts2 _ hc)
          (fun _ hc => pairExprsWith_eq hex rho as1 as2 _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | IfExpr c1 t1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | CharLiteral c1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | BVLiteral s1 w1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => pairsIfB_eq beq_iff_eq hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | IntegerLiteral v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FractionLiteral n1 d1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPLiteral ex1 s1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => pairsIfB_eq beq_iff_eq hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | BooleanLiteral v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairsIfB_eq beq_iff_eq h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | StringLiteral cs1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next cs2 => exact pairsIfB_eq (intsBeq_spec cs1 cs2 _ rfl) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | UnitLiteral =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | RoundNearestTiesToEven =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | RoundNearestTiesToAway =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | RoundTowardPositive =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | RoundTowardNegative =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | RoundTowardZero =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · cases h; rfl
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl hne | exact absurd (by assumption) hne)
  | ADT x1 ts1 as1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next x2 ts2 as2 =>
      exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq
          (fun _ hc => pairTypesWith_eq hty rho ts1 ts2 _ hc)
          (fun _ hc => pairExprsWith_eq hex rho as1 as2 _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | IsConstructor e1 x1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | ADTSelector e1 x1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Equals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | And es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | Or es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | Implies l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Not e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | StringConcat l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | SubString e1 s1 t1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | StringLength e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | Plus l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Minus l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | UMinus e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | Times l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Division l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Remainder l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Modulo l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | LessThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | GreaterThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | LessEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | GreaterEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVNot e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | BVAnd l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVOr l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVXor l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVShiftLeft l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVAShiftRight l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVLShiftRight l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVNarrowingCast e1 w1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVWideningCast e1 w1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BVUnsignedToSigned e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | BVSignedToUnsigned e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | BVToInt e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | IntToBV w1 s1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | FPEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPAdd rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | FPSub rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | FPUMinus e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPFMA rm1 a1 b1 c1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hex rho _ _ _ hd) (fun _ hd => hex rho _ _ _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _) | exact absurd (by assumption) (hne _ _ _ _))
  | FPMul rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | FPDiv rm1 l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | FPAbs e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPMax l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPMin l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPRound rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | Sqrt rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPCast ex1 sg1 rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hex rho _ _ _ hd) (fun _ hd => hex rho _ _ _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _) | exact absurd (by assumption) (hne _ _ _ _))
  | FPFromBinary ex1 sg1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | FPToBV w1 s1 rm1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => pairsIfB_eq beq_iff_eq hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => pairsIfB_eq beq_iff_eq hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hex rho _ _ _ hd) (fun _ hd => hex rho _ _ _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _) | exact absurd (by assumption) (hne _ _ _ _))
  | FPToReal e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPLessThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPGreaterThan l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPLessEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPGreaterEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FPIsZero e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPIsInfinite e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPIsNaN e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPIsNegative e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPIsPositive e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPIsNormal e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | FPIsSubnormal e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | Tuple es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | TupleSelect e1 i1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => pairsIfB_eq beq_iff_eq hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FiniteSet es1 t1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next es2 t2 =>
      exact joinPairsM_eq (fun _ hb => pairExprsWith_eq hex rho es1 es2 _ hb)
        (fun _ hb => hty rho t1 t2 _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | SetAdd s1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | ElementOfSet e1 s1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | SubsetOf l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | SetIntersection l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | SetUnion l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | SetDifference l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FiniteBag ps1 t1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next ps2 t2 =>
      exact joinPairsM_eq (fun _ hb => pairEntriesWith_eq hex rho ps1 ps2 _ hb)
        (fun _ hb => hty rho t1 t2 _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BagAdd b1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | MultiplicityInBag e1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BagIntersection l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BagUnion l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | BagDifference l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | FiniteMap ps1 d1 k1 v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · next ps2 d2 k2 v2 =>
      exact joinPairsM_eq (fun _ hb => pairEntriesWith_eq hex rho ps1 ps2 _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho d1 d2 _ hc)
          (fun _ hc => joinPairsM_eq (fun _ hd => hty rho k1 k2 _ hd)
            (fun _ hd => hty rho v1 v2 _ hd) hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _ _) | exact absurd (by assumption) (hne _ _ _ _))
  | MapApply m1 k1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | MapUpdated m1 k1 v1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | MapMerge m1 a1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | PropAnd es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | PropOr es1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact pairExprsWith_eq hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | PropImplies l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | PropNot e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact hex rho _ _ _ h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _) | exact absurd (by assumption) (hne _))
  | PropEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | PropIf c1 t1 e1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb)
        (fun _ hb => joinPairsM_eq (fun _ hc => hex rho _ _ _ hc) (fun _ hc => hex rho _ _ _ hc) hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _ _) | exact absurd (by assumption) (hne _ _ _))
  | PropAssume p1 b1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | ExtEquals l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | ExtElementOfSet e1 s1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))
  | ExtSubsetOf l1 r1 =>
    dsimp only [pairExprStep] at h; rw [pair_expr.eq_def]; dsimp only
    split at h
    · exact joinPairsM_eq (fun _ hb => hex rho _ _ _ hb) (fun _ hb => hex rho _ _ _ hb) h
    · next hne => cases h; split <;> (first | rfl | exact absurd rfl (hne _ _) | exact absurd (by assumption) (hne _ _))

mutual
/-- Fuel-bounded computable `pair_type`. -/
def pairTypeFuel : Nat → List IdPair → Ty → Ty → Option (Option (List IdPair))
  | 0, _, _, _ => none
  | n + 1, rho, t, u => pairTypeStep (tyFullEqFuel n) (pairTypeFuel n) (pairExprFuel n) rho t u

/-- Fuel-bounded computable `pair_expr`. -/
def pairExprFuel : Nat → List IdPair → Expr → Expr → Option (Option (List IdPair))
  | 0, _, _, _ => none
  | n + 1, rho, e, f => pairExprStep (tyFullEqFuel n) (pairTypeFuel n) (pairExprFuel n) rho e f
end

private theorem pairFuel_eq : ∀ n : Nat,
    (∀ rho t u res, pairTypeFuel n rho t u = some res → pair_type T T rho t u = res) ∧
    (∀ rho e f res, pairExprFuel n rho e f = some res → pair_expr T T rho e f = res)
  | 0 => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | n + 1 =>
    let ⟨ht, he⟩ := pairFuel_eq n
    ⟨fun rho t u _ h => pairTypeStep_eq (fullEqFuel_spec n).1 ht he rho t u h,
     fun rho e f _ h => pairExprStep_eq (fullEqFuel_spec n).1 ht he rho e f h⟩

/-- Computable test that `pair_expr T T rho e f = none`. -/
def pairExprIsNone (rho : List IdPair) (e f : Expr) : Bool :=
  match pairExprFuel (exprDepth e + 1) rho e f with
  | some none => true
  | _ => false

theorem pairExprIsNone_eq (rho : List IdPair) (e f : Expr)
    (h : pairExprIsNone rho e f = true) : pair_expr T T rho e f = none := by
  unfold pairExprIsNone at h
  split at h
  · next heq => exact (pairFuel_eq (exprDepth e + 1)).2 rho e f none heq
  · cases h



end PairEnv

/-! ## Lambda sites and capture maps -/

/-- A lambda site paired with optional SMT terms representing its captured variables. -/
structure CapSite where
  site : LamSite
  caps : List (Id × SmtTerm)

/-- The SMT term representing variable `z` of type `T` at capture site `c`: its explicit
capture term if listed, otherwise `(nm z : trT D T)`. -/
def capTerm (c : CapSite) (D : List Data) (z : Id) (T : Ty) : SmtTerm :=
  (c.caps.lookup z).getD (.UConst (nm z) (trT D T))

section SitePredicates
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

/-- Every site's environment has the types of its context. -/
def SiteEnvOk (D : List Data) (sites : List LamSite) : Prop :=
  ∀ q ∈ sites, EnvTy D q.ctx q.env

/-- Under its guard, every site's model variables agree with its environment. -/
def SiteVarsOk (D : List Data) (sites : List LamSite) (M : SmtModel) : Prop :=
  ∀ q ∈ sites, __smtx_model_eval M q.guard = SmtValue.Boolean true → VarsOk D q.ctx q.env M

/-- All sites share the same environment type bindings (`lam_eq_ext` requires equal `tys`). -/
def SiteTysOk (sites : List LamSite) : Prop :=
  ∀ q1 ∈ sites, ∀ q2 ∈ sites, env_types q1.env = env_types q2.env

/-- Under its guard, every capture site's capture terms evaluate to its environment's values. -/
def CapVarsOk (D : List Data) (cs : List CapSite) (M : SmtModel) : Prop :=
  ∀ c ∈ cs, __smtx_model_eval M c.site.guard = SmtValue.Boolean true →
    EnvTy D c.site.ctx c.site.env ∧
    ∀ z T, c.site.ctx.lookup z = some T →
      ∃ v, lookup_var (env_vars c.site.env) z = .Ok v ∧
        __smtx_model_eval M (capTerm c D z T) = trV D v

theorem capVarsOk_of_sites {D : List Data} {S : List Sig}
    {sites : List LamSite} {M : SmtModel}
    (hL : LamSites D S sites M) (hE : SiteEnvOk D sites) (hV : SiteVarsOk D sites M) :
    CapVarsOk D (sites.map fun q => CapSite.mk q []) M := by
  intro c hc hg
  simp only [List.mem_map] at hc
  obtain ⟨q, hq, rfl⟩ := hc
  refine ⟨hE q hq, fun z T hz => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hvals, _, _, _⟩ := hL q hq hg
  obtain ⟨v, hv⟩ := hvals z T hz
  exact ⟨v, hv, hV q hq hg z T hz v hv⟩

end SitePredicates

/-! ## Decidable recognizers -/

/-- Recognizes a lambda `Unfold` clause `(=> prem (= (app u0 us) rhs))` at site `q`. -/
def lamUnfoldSiteB (p : Paths) (J : List (SmtTerm × SmtTerm)) (r : TermSteps)
    (D : List Data) (S : List Sig) (prem lhs rhs : SmtTerm) (q : LamSite) : Bool :=
  let K := p.under prem
  conjunctsTrueIn K prem q.guard &&
  match lamSigSplit q.eq with
  | some (c, C, xs) =>
    let cTerm := SmtTerm.UConst (nm c) (trT D C)
    let head := SmtTerm.UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty
    match smtArgs lhs with
    | u0 :: us =>
      let call := spine head (cTerm :: us)
      decide (lhs = spine head (u0 :: us)) &&
      termEqIn K u0 cTerm &&
      paramsB q.eq.params (cTerm :: us) &&
      noBinder (tr D S (xs ++ q.ctx) (bodyOf q.eq)) &&
      decide (rhs = substSmt (bindParams q.eq.params (cTerm :: us))
        (tr D S (xs ++ q.ctx) (bodyOf q.eq))) &&
      (startReached r p prem call || callReached p J prem call || callReached p J prem lhs)
    | [] => false
  | none => false

/-- `lamUnfoldSiteB` over `sites` at `pathsI r` and `callsI r`. -/
def lamUnfoldBP (p : Paths) (J : List (SmtTerm × SmtTerm)) (r : TermSteps)
    (D : List Data) (S : List Sig) (sites : List LamSite) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) => sites.any (lamUnfoldSiteB p J r D S prem lhs rhs)
    | none => false
  | none => false

def lamUnfoldB (r : TermSteps) (D : List Data) (S : List Sig) (sites : List LamSite)
    (t : Term) : Bool :=
  lamUnfoldBP (pathsI r) (callsI r) r D S sites t

/-- The failure-call specification from the defining equations `funEqs r`. -/
def failCall (r : TermSteps) (D : List Data) (S : List Sig) :
    Id → List SmtTerm → Option SmtTerm :=
  failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1)

/-- Recognizes a lambda `DispatchFailure` clause `(=> prem (= (fail u0 us) rhs))` at site `q`. -/
def lamFailsSiteB (p : Paths) (r : TermSteps) (D : List Data) (S : List Sig)
    (prem lhs rhs : SmtTerm) (q : LamSite) : Bool :=
  let K := p.under prem
  conjunctsTrueIn K prem q.guard &&
  match lamSigSplit q.eq with
  | some (c, C, xs) =>
    let cTerm := SmtTerm.UConst (nm c) (trT D C)
    S.any fun sF =>
      sF.fail &&
      tysBeq (sF.params.map Prod.snd) ((sigOf q.eq).params.map Prod.snd) &&
      match smtArgs lhs with
      | u0 :: us =>
        decide (lhs = spine (.UConst (nm sF.name) (sF.toDef D).ty) (u0 :: us)) &&
        termEqIn K u0 cTerm &&
        paramsB q.eq.params (cTerm :: us) &&
        decide (xs.length = us.length) &&
        ((xs.zip us).all fun pu => argOkV D q.ctx pu.1.2 pu.2) &&
        match failT D S (failCall r D S) (fun _ _ => none) (xs ++ q.ctx) (bodyOf q.eq) with
        | some ft => noBinder ft && decide (rhs = substSmt (bindParams q.eq.params (cTerm :: us)) ft)
        | none => false
      | [] => false
  | none => false

/-- `lamFailsSiteB` over `sites` at `pathsI r`. -/
def lamFailsBP (p : Paths) (r : TermSteps) (D : List Data) (S : List Sig)
    (sites : List LamSite) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) => sites.any (lamFailsSiteB p r D S prem lhs rhs)
    | none => false
  | none => false

def lamFailsB (r : TermSteps) (D : List Data) (S : List Sig) (sites : List LamSite)
    (t : Term) : Bool :=
  lamFailsBP (pathsI r) r D S sites t

/-- Recognizes an intensional mismatch `LambdaEquality` clause `(=> prem (not (= u1 u2)))`. -/
def lamNeIntSiteB (p : Paths) (D : List Data) (prem lhs rhs : SmtTerm)
    (q1 q2 : LamSite) : Bool :=
  let K := p.under prem
  conjunctsTrueIn K prem q1.guard &&
  conjunctsTrueIn K prem q2.guard &&
  match lamSigSplit q1.eq, lamSigSplit q2.eq with
  | some (c1, C1, xs), some (c2, C2, ys) =>
    tyBeq C1 C2 &&
    termEqIn K lhs (.UConst (nm c1) (trT D C1)) &&
    termEqIn K rhs (.UConst (nm c2) (trT D C1)) &&
    pairExprIsNone [] (.Lambda (lamParams xs) (bodyOf q1.eq))
      (.Lambda (lamParams ys) (bodyOf q2.eq))
  | _, _ => false

def lamNeIntBP (p : Paths) (D : List Data) (sites : List LamSite) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asNot conc with
    | some eqc =>
      match asEq eqc with
      | some (lhs, rhs) => sites.any fun q1 => sites.any fun q2 => lamNeIntSiteB p D prem lhs rhs q1 q2
      | none => false
    | none => false
  | none => false

def lamNeIntB (r : TermSteps) (D : List Data) (sites : List LamSite) (t : Term) : Bool :=
  lamNeIntBP (pathsI r) D sites t

/-- Checks that the free variables of `bodyOf c1.site.eq` agree under `K` at `c1` and `c2`. -/
def fvsAgreeIn (K : List (SmtTerm × Bool)) (D : List Data) (xs : List (Id × Ty))
    (c1 c2 : CapSite) : Bool :=
  (lamFVs xs (bodyOf c1.site.eq)).all fun z =>
    match c1.site.ctx.lookup z, c2.site.ctx.lookup z with
    | some T1, some T2 =>
      tyBeq T1 T2 && baseArgTyB T1 && termEqIn K (capTerm c1 D z T1) (capTerm c2 D z T1)
    | _, _ => false

/-- Recognizes an extensional `LambdaEquality` clause `(=> prem (= u1 u2))`. -/
def lamEqExtCapSiteB (p : Paths) (D : List Data) (prem lhs rhs : SmtTerm)
    (c1 c2 : CapSite) : Bool :=
  let K := p.under prem
  conjunctsTrueIn K prem c1.site.guard &&
  conjunctsTrueIn K prem c2.site.guard &&
  match lamSigSplit c1.site.eq, lamSigSplit c2.site.eq with
  | some (id1, C1, xs), some (id2, C2, ys) =>
    tyBeq C1 C2 && paramsTyBeq xs ys && exprBeq (bodyOf c1.site.eq) (bodyOf c2.site.eq) &&
    termEqIn K lhs (.UConst (nm id1) (trT D C1)) &&
    termEqIn K rhs (.UConst (nm id2) (trT D C1)) &&
    fvsAgreeIn K D xs c1 c2
  | _, _ => false

def lamEqExtCapBP (p : Paths) (D : List Data) (cs : List CapSite) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) => cs.any fun c1 => cs.any fun c2 => lamEqExtCapSiteB p D prem lhs rhs c1 c2
    | none => false
  | none => false

def lamEqExtCapB (r : TermSteps) (D : List Data) (cs : List CapSite) (t : Term) : Bool :=
  lamEqExtCapBP (pathsI r) D cs t

def lamEqExtB (r : TermSteps) (D : List Data) (sites : List LamSite) (t : Term) : Bool :=
  lamEqExtCapB r D (sites.map fun q => CapSite.mk q []) t

/-- Checks that each conjunct of `eqsTerm` equates a captured variable of `c1` and `c2` (or is
already true under `(K, prem)`). -/
def eqsFromCapturesIn (K : List (SmtTerm × Bool)) (prem eqsTerm : SmtTerm) (D : List Data)
    (xs : List (Id × Ty)) (c1 c2 : CapSite) : Bool :=
  (conjuncts eqsTerm).all fun q =>
    termTrueIn K prem q ||
    match asEq q with
    | some (a, b) =>
      decide (a = b) ||
      (exprIds (bodyOf c1.site.eq)).any fun z =>
        !(xs.map Prod.fst).contains z &&
        occursFree z (bodyOf c1.site.eq) &&
        match c1.site.ctx.lookup z, c2.site.ctx.lookup z with
        | some T1, some T2 =>
          tyBeq T1 T2 &&
          ((termEqIn K a (capTerm c1 D z T1) && termEqIn K b (capTerm c2 D z T1)) ||
           (termEqIn K a (capTerm c2 D z T1) && termEqIn K b (capTerm c1 D z T1)))
        | _, _ => false
    | none => false

/-- Recognizes an intensional matching `LambdaEquality` clause `(=> prem (= eqs (= u1 u2)))` (or
with the sides of `=` swapped). -/
def lamEqIntCapSiteB (p : Paths) (D : List Data) (prem eqsTerm lhs rhs : SmtTerm)
    (c1 c2 : CapSite) : Bool :=
  let K := p.under prem
  let Keq := K ++ (conjuncts eqsTerm).map (·, true)
  decide (__smtx_typeof eqsTerm = SmtType.Bool) &&
  decide (__smtx_typeof (.eq lhs rhs) = SmtType.Bool) &&
  conjunctsTrueIn K prem c1.site.guard &&
  conjunctsTrueIn K prem c2.site.guard &&
  match lamSigSplit c1.site.eq, lamSigSplit c2.site.eq with
  | some (id1, C1, xs), some (id2, C2, ys) =>
    tyBeq C1 C2 && paramsTyBeq xs ys && exprBeq (bodyOf c1.site.eq) (bodyOf c2.site.eq) &&
    termEqIn K lhs (.UConst (nm id1) (trT D C1)) &&
    termEqIn K rhs (.UConst (nm id2) (trT D C1)) &&
    fvsAgreeIn Keq D xs c1 c2 &&
    eqsFromCapturesIn K prem eqsTerm D xs c1 c2
  | _, _ => false

def lamEqIntCapBP (p : Paths) (D : List Data) (cs : List CapSite) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  decide (__smtx_typeof φ = SmtType.Bool) &&
  match asImp φ with
  | some (prem, conc) =>
    match asEq conc with
    | some (lhs, rhs) =>
      (match asEq rhs with
       | some (u1, u2) =>
         cs.any fun c1 => cs.any fun c2 => lamEqIntCapSiteB p D prem lhs u1 u2 c1 c2
       | none => false) ||
      (match asEq lhs with
       | some (u1, u2) =>
         cs.any fun c1 => cs.any fun c2 => lamEqIntCapSiteB p D prem rhs u1 u2 c1 c2
       | none => false)
    | none => false
  | none => false

def lamEqIntCapB (r : TermSteps) (D : List Data) (cs : List CapSite) (t : Term) : Bool :=
  lamEqIntCapBP (pathsI r) D cs t

def lamEqIntB (r : TermSteps) (D : List Data) (sites : List LamSite) (t : Term) : Bool :=
  lamEqIntCapB r D (sites.map fun q => CapSite.mk q []) t

/-- Combined lambda rule check over capture sites `cs`. -/
def lamCapI (r : TermSteps) (D : List Data) (S : List Sig) (cs : List CapSite)
    (t : Term) : Bool :=
  let sites := cs.map (·.site)
  lamUnfoldB r D S sites t ||
  lamFailsB r D S sites t ||
  lamEqExtCapB r D cs t ||
  lamEqIntCapB r D cs t ||
  lamNeIntB r D sites t

/-- Combined lambda rule check over lambda sites `sites`. -/
def lamI (r : TermSteps) (D : List Data) (S : List Sig) (sites : List LamSite)
    (t : Term) : Bool :=
  lamUnfoldB r D S sites t ||
  lamFailsB r D S sites t ||
  lamEqExtB r D sites t ||
  lamEqIntB r D sites t ||
  lamNeIntB r D sites t

theorem lamI_eq_lamCapI (r : TermSteps) (D : List Data) (S : List Sig) (sites : List LamSite)
    (t : Term) :
    lamI r D S sites t = lamCapI r D S (sites.map fun q => CapSite.mk q []) t := by
  simp [lamI, lamCapI, lamEqExtB, lamEqIntB, Function.comp_def]

/-! ## Soundness in the intended model -/

section GenericSoundness

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem eq_of_tyBeq {a b : Ty} (h : tyBeq a b = true) : a = b :=
  tyBeq_eq _ _ h

private theorem eq_of_tysBeq {as bs : List Ty} (h : tysBeq as bs = true) : as = bs :=
  tysBeq_eq _ _ h

private theorem eval_imp_of (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {p q : SmtTerm}
    (hbool : __smtx_typeof (.imp p q) = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true →
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.imp p q) = SmtValue.Boolean true := by
  have ⟨hp, hq⟩ := typeof_imp_bool hbool
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hp
  cases bp
  · obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq
    cases bq <;> simp [__smtx_model_eval, hbp, hbq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, SmtEval.native_not, SmtEval.native_or]
  · rw [__smtx_model_eval, hpq hbp]
    exact eval_imp_true hty hwf hp

private theorem kSound_under_prem (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env} {p : Paths}
    {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {q : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true) :
    KSound M (p.under q) :=
  kSound_under hty hctx.wf
    (kSound_append (kSound_closeK hctx.close (p.defs.length + p.ones.length) (lits_sound q true hq))
      hctx.known)

private theorem called_of_callReached (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) (hJ : Inv G O P D S M J) {q call : SmtTerm}
    (hq : __smtx_model_eval M q = SmtValue.Boolean true)
    (h : callReached p J q call = true) :
    Called G O P D S M call := by
  simp only [callReached, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact hJ (q, call) h hq
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hctx hJ (kSound_under_prem hty hctx hq) h

private theorem eval_eq_of_termEqIn_left {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {a b : SmtTerm} (h : termEqIn K a b = true)
    (hne : ∀ r, __smtx_model_eval M b ≠ .RegLan r) :
    __smtx_model_eval M a = __smtx_model_eval M b := by
  simp only [termEqIn, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (rfl | hmem) | hmem
  · rfl
  · exact eval_eq_true_eq (hK _ hmem) hne
  · exact (eval_eq_true_eq (hK _ hmem) (fun r hr => by
      have heq : __smtx_model_eval M (.eq b a) = SmtValue.Boolean true := hK _ hmem
      simp only [__smtx_model_eval, hr] at heq
      cases hb : __smtx_model_eval M b <;> simp [hb, __smtx_model_eval_eq] at heq
      all_goals first
        | exact hne _ hb
        | (unfold native_veq at heq; simp at heq))).symm

private theorem eval_not_eq_of {M : SmtModel} {a b : SmtTerm}
    (hneR : ∀ r, __smtx_model_eval M b ≠ .RegLan r)
    (hne : __smtx_model_eval M a ≠ __smtx_model_eval M b) :
    __smtx_model_eval M (.not (.eq a b)) = SmtValue.Boolean true := by
  cases h : __smtx_model_eval M (.eq a b) with
  | Boolean b0 =>
    cases b0
    · change __smtx_model_eval_not (__smtx_model_eval M (.eq a b)) = SmtValue.Boolean true
      rw [h]
      rfl
    · exact absurd (eval_eq_true_eq h hneR) hne
  | _ =>
    have : ∃ x, __smtx_model_eval M (.eq a b) = .Boolean x := by
      simp only [__smtx_model_eval]
      exact eval_eq_isBool _ _
    obtain ⟨x, hx⟩ := this
    rw [hx] at h
    cases h

private theorem eval_eq_symm_of {M : SmtModel} {a b : SmtTerm}
    (hne : ∀ r, __smtx_model_eval M b ≠ .RegLan r)
    (h : __smtx_model_eval M (.eq a b) = SmtValue.Boolean true) :
    __smtx_model_eval M (.eq b a) = SmtValue.Boolean true := by
  have hab := eval_eq_true_eq h hne
  simp only [__smtx_model_eval, hab]
  exact eval_eq_refl _

private theorem eval_iff_of (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {p q : SmtTerm} (hpB : __smtx_typeof p = SmtType.Bool) (hqB : __smtx_typeof q = SmtType.Bool)
    (hpq : __smtx_model_eval M p = SmtValue.Boolean true ↔
      __smtx_model_eval M q = SmtValue.Boolean true) :
    __smtx_model_eval M (.eq p q) = SmtValue.Boolean true := by
  obtain ⟨bp, hbp⟩ := eval_bool hty hwf hpB
  obtain ⟨bq, hbq⟩ := eval_bool hty hwf hqB
  have hbb : bp = bq := by
    cases bp <;> cases bq
    · rfl
    · have h1 := hpq.mpr hbq
      rw [hbp] at h1
      cases h1
    · have h1 := hpq.mp hbp
      rw [hbq] at h1
      cases h1
    · rfl
  subst hbb
  simp [__smtx_model_eval, hbp, hbq, eval_eq_refl]

private theorem holds_lamFailsSiteB (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {r : TermSteps} (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    {Γ : List (Id × Ty)} {env : Env} {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites)
    {M : SmtModel} {q : LamSite} (hq : q ∈ sites)
    (hI : IntendedL G O P D S Γ env r sites M) (hSV : SiteVarsOk D sites M)
    (hctx : Ctx G O P D S Γ env (pathsI r) M)
    {prem lhs rhs : SmtTerm} (hbool : __smtx_typeof (.imp prem (.eq lhs rhs)) = SmtType.Bool)
    (hsiteB : lamFailsSiteB (pathsI r) r D S prem lhs rhs q = true) :
    __smtx_model_eval M (.imp prem (.eq lhs rhs)) = SmtValue.Boolean true := by
  refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
  have hK := kSound_under_prem hty hctx hprem
  unfold lamFailsSiteB at hsiteB
  simp only [Bool.and_eq_true] at hsiteB
  obtain ⟨hguard, hrest⟩ := hsiteB
  cases hsp : lamSigSplit q.eq with
  | none => simp [hsp] at hrest
  | some ps =>
    rcases ps with ⟨c, C, xs⟩
    simp only [hsp, List.any_eq_true] at hrest
    obtain ⟨sF, hsF, hmatch⟩ := hrest
    cases hargs : smtArgs lhs with
    | nil => simp [hargs] at hmatch
    | cons u0 us =>
      simp only [hargs, Bool.and_eq_true, decide_eq_true_eq] at hmatch
      obtain ⟨⟨hfail, hFpB⟩, ⟨⟨⟨⟨⟨hlhs, hu0⟩, hparams⟩, hlen⟩, hargV⟩, hft⟩⟩ := hmatch
      have hFp : sF.params.map Prod.snd = (sigOf q.eq).params.map Prod.snd :=
        eq_of_tysBeq hFpB
      cases hftm : failT D S (failCall r D S) (fun _ _ => none) (xs ++ q.ctx) (bodyOf q.eq) with
      | none => simp [hftm] at hft
      | some ft =>
        simp only [hftm, Bool.and_eq_true, decide_eq_true_eq] at hft
        obtain ⟨hnb, hrhs⟩ := hft
        have hps := lamSigSplit_eq hsp
        have hguardM : __smtx_model_eval M q.guard = SmtValue.Boolean true :=
          eval_of_conjunctsTrueIn hty hctx.wf hK hprem hguard
        have hLam : LamAt D S q.ctx q.env M q.eq := hI.2 q hq hguardM
        have hEe : EnvTy D q.ctx q.env := hSiteEnv q hq
        have hVe : VarsOk D q.ctx q.env M := hSV q hq hguardM
        rcases hqenv : q.env with ⟨tys, vars⟩
        rw [hqenv] at hLam hEe hVe
        have ⟨c0, C0, xs0, s0, hps0, hs0, happ0, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
          hvals, hclo, hcM, hcΓ⟩ := hLam
        rw [hps] at hps0
        simp only [List.cons.injEq, Prod.mk.injEq] at hps0
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
        have hne : ∀ r', __smtx_model_eval M (.UConst (nm c) (trT D C)) ≠ .RegLan r' := by
          rw [hcM]; exact trV_ne_regLanV D _
        have hu0eq : __smtx_model_eval M u0 = __smtx_model_eval M (.UConst (nm c) (trT D C)) :=
          eval_eq_of_termEqIn_left hK hu0 hne
        obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hctx.wf hVe hEe hvals hlen hargV
        have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
        obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
          (by simpa using hxs.length_eq.symm)
        obtain ⟨b, hb_app, hb_iff⟩ := lam_fails hO hI.1.1.1 hLam hps hsF hfail hFp hxs hbs
        have hlhsM : __smtx_model_eval M lhs = .Boolean b := by
          rw [hlhs, eval_spine M _ _ rfl]
          simp only [List.map_cons, hu0eq, hmap]
          exact hb_app
        obtain ⟨hσ, _⟩ := params_of_paramsB hty hctx.wf hparams
        have hvs' : List.Forall₂ (HasV D)
            (.ClosureV (lamParams xs) (bodyOf q.eq) (.Env tys vars) :: ws)
            ((sigOf q.eq).params.map Prod.snd) := by
          rw [hps]
          exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
        obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hctx.wf hvs'
        rw [hps] at hwf' hcallsT
        have hrhsM : __smtx_model_eval M rhs =
            __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
              ((Value.ClosureV (lamParams xs) (bodyOf q.eq) (.Env tys vars) :: ws).map (trV D)))) ft := by
          rw [hrhs, eval_subst hσ M _ hnb, bindingValues_bindParams, hpe, hps]
          simp only [List.map_cons, hcM, hmap]
        have hEb := envTy_bounds hEe hxs hbs
        rw [hps] at hpnd
        simp only [List.map_cons, List.nodup_cons] at hpnd
        have hV1 := varsOk_closure hVe hpnd hcΓ rfl hxs hbs
        have htot : ∀ x T, (xs ++ q.ctx).lookup x = some T →
            ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
          intro x T hx
          simp only [env_vars]
          rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
          · exact ⟨u', lookup_bind_found vars hbs h3⟩
          · rw [lookup_append_none h1] at hx
            rw [lookup_bind_not vars hbs h2]
            exact hvals x T hx
        have hcallK : CallSpec G O P D S (failCall r D S) :=
          failK_spec hO hty hS hP (B := (funEqs r).map fun e => (sigOf e, bodyOf e))
            (fun p hp => by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
              exact ⟨(hEB e' he').1, (hEB e' he').2.1, (hEB e' he').2.2.1⟩)
            ((funEqs r).length + 1)
        obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcallK hbty hEb htot hwf'
          (fun m => hcallsT m (hI.1.1.1 m)) hV1 (appSpec_none) hftm
        have hbb : b = b' := by
          by_cases hv : Val G O P (.Env tys (append_env bs vars)) (bodyOf q.eq)
          · have hbF : b = false := by
              cases hb0 : b with
              | false => rfl
              | true =>
                obtain ⟨k, v, hk⟩ := hv
                exact absurd hk (hb_iff.mp hb0 k v)
            exact hbF.trans (hbf.mpr hv).symm
          · have hbT : b = true := hb_iff.mpr fun k v hk => hv ⟨k, v, hk⟩
            have hbT' : b' = true := by
              cases hb0 : b' with
              | true => rfl
              | false => exact absurd (hbf.mp hb0) hv
            exact hbT.trans hbT'.symm
        subst hbb
        rw [eval_eq_term, hlhsM, hrhsM, hb']
        exact eval_eq_refl _

/-- A lambda `DispatchFailure` fact accepted by `lamFailsB` holds in the intended models
under `LamSites`, `SiteEnvOk`, `SiteVarsOk`, and `EqBody`. -/
theorem holds_lamFailsB (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites)
    {t : Term} (h : lamFailsB r D S sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t := by
  intro M ⟨hI, hSV⟩ hsat
  simp only [lamFailsB, lamFailsBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, conc⟩
    simp only [himp] at h
    cases heq : asEq conc with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq, List.any_eq_true] at h
      obtain ⟨q, hq, hsiteB⟩ := h
      rw [asImp_eq himp, asEq_eq heq] at hbool ⊢
      exact holds_lamFailsSiteB hO hty hS hP hEB hSiteEnv hq hI hSV
        (ctx_intended hI.1 hnd hsub hsat hbase hE halls) hbool hsiteB

private theorem holds_lamEqExtCapSiteB_eval (hty : LogosTyping) {cs : List CapSite}
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    {M : SmtModel} {c1 c2 : CapSite} (hc1 : c1 ∈ cs) (hc2 : c2 ∈ cs)
    (hL : LamSites D S (cs.map (·.site)) M) (hCap : CapVarsOk D cs M)
    (hwf : model_wf M) {K KPrem : List (SmtTerm × Bool)}
    (hKP : KSound M KPrem) (hK : KSound M K)
    {prem lhs rhs : SmtTerm} (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (hg1 : conjunctsTrueIn KPrem prem c1.site.guard = true)
    (hg2 : conjunctsTrueIn KPrem prem c2.site.guard = true)
    {id1 id2 : Id} {C1 : Ty} {xs : List (Id × Ty)}
    (hps1 : (sigOf c1.site.eq).params = (id1, C1) :: xs)
    (hps2 : (sigOf c2.site.eq).params = (id2, C1) :: xs)
    (hbody : bodyOf c1.site.eq = bodyOf c2.site.eq)
    (hlhs : termEqIn KPrem lhs (.UConst (nm id1) (trT D C1)) = true)
    (hrhs : termEqIn KPrem rhs (.UConst (nm id2) (trT D C1)) = true)
    (hfvs : fvsAgreeIn K D xs c1 c2 = true) :
    __smtx_model_eval M (.eq lhs rhs) = SmtValue.Boolean true := by
  have hguard1 : __smtx_model_eval M c1.site.guard = SmtValue.Boolean true :=
    eval_of_conjunctsTrueIn hty hwf hKP hprem hg1
  have hguard2 : __smtx_model_eval M c2.site.guard = SmtValue.Boolean true :=
    eval_of_conjunctsTrueIn hty hwf hKP hprem hg2
  have hL1 : LamAt D S c1.site.ctx c1.site.env M c1.site.eq :=
    hL c1.site (List.mem_map_of_mem hc1) hguard1
  have hL2 : LamAt D S c2.site.ctx c2.site.env M c2.site.eq :=
    hL c2.site (List.mem_map_of_mem hc2) hguard2
  obtain ⟨hE1, hC1⟩ := hCap c1 hc1 hguard1
  obtain ⟨hE2, hC2⟩ := hCap c2 hc2 hguard2
  have htys : env_types c1.site.env = env_types c2.site.env :=
    hSiteTys c1.site (List.mem_map_of_mem hc1) c2.site (List.mem_map_of_mem hc2)
  rcases h1 : c1.site.env with ⟨tys1, vars1⟩
  rcases h2 : c2.site.env with ⟨tys2, vars2⟩
  simp only [h1, h2, env_types] at htys
  subst htys
  rw [h1] at hL1 hE1 hC1
  rw [h2] at hL2 hE2 hC2
  have hag : ∀ z, occurs_free z (.Lambda (lamParams xs) (bodyOf c1.site.eq)) = true →
      lookup_var vars1 z = lookup_var vars2 z := by
    intro z hz
    have hzmem := mem_lamFVs_of_occurs_free hz
    unfold fvsAgreeIn at hfvs
    have hfz := List.all_eq_true.mp hfvs z hzmem
    cases hl1 : c1.site.ctx.lookup z <;> cases hl2 : c2.site.ctx.lookup z <;>
      simp [hl1, hl2] at hfz
    next T1 T2 =>
    obtain ⟨⟨hT12, hbT⟩, hteq⟩ := hfz
    have hT := eq_of_tyBeq hT12
    subst hT
    obtain ⟨v1, hv1, hm1⟩ := hC1 z T1 hl1
    obtain ⟨v2, hv2, hm2⟩ := hC2 z T1 hl2
    have htr : trV D v1 = trV D v2 := by
      rw [← hm1, ← hm2]
      exact eval_eq_of_termEqIn_left hK hteq (by rw [hm2]; exact trV_ne_regLanV D v2)
    have hv : v1 = v2 :=
      eq_of_trV_base (argTy_of_baseArgTyB hbT) (baseTy_of_baseArgTyB hbT)
        (hE1 z T1 hl1 v1 hv1) (hE2 z T1 hl2 v2 hv2) htr
    simp only [env_vars] at hv1 hv2
    rw [hv1, hv2, hv]
  have hcEq := lam_eq_ext hL1 hL2 hps1 hps2 hbody hag
  obtain ⟨_, _, _, _, hps1', _, _, _, _, _, _, _, _, _, _, _, _, hcM1, _⟩ := hL1
  obtain ⟨_, _, _, _, hps2', _, _, _, _, _, _, _, _, _, _, _, _, hcM2, _⟩ := hL2
  rw [hps1] at hps1'
  rw [hps2] at hps2'
  simp only [List.cons.injEq, Prod.mk.injEq] at hps1' hps2'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps1'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps2'
  have hne1 : ∀ r', __smtx_model_eval M (.UConst (nm id1) (trT D C1)) ≠ .RegLan r' := by
    rw [hcM1]; exact trV_ne_regLanV D _
  have hne2 : ∀ r', __smtx_model_eval M (.UConst (nm id2) (trT D C1)) ≠ .RegLan r' := by
    rw [hcM2]; exact trV_ne_regLanV D _
  have hu1 := eval_eq_of_termEqIn_left hKP hlhs hne1
  have hu2 := eval_eq_of_termEqIn_left hKP hrhs hne2
  change __smtx_model_eval_eq (__smtx_model_eval M lhs) (__smtx_model_eval M rhs) = SmtValue.Boolean true
  rw [hu1, hu2]
  rw [hcEq]
  exact eval_eq_refl _

/-- An extensional `LambdaEquality` fact accepted by `lamEqExtCapB` holds in the intended models
under `LamSites`, `SiteTysOk`, and `CapVarsOk`. -/
theorem holds_lamEqExtCapB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {cs : List CapSite} (hSiteTys : SiteTysOk (cs.map (·.site)))
    {t : Term} (h : lamEqExtCapB r D cs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧ CapVarsOk D cs M) assums t := by
  intro M ⟨hI, hCap⟩ hsat
  simp only [lamEqExtCapB, lamEqExtCapBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, conc⟩
    simp only [himp] at h
    cases heq : asEq conc with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq, List.any_eq_true] at h
      obtain ⟨c1, hc1, c2, hc2, hsiteB⟩ := h
      rw [asImp_eq himp, asEq_eq heq] at hbool ⊢
      have hctx := ctx_intended hI.1 hnd hsub hsat hbase hE halls
      refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
      have hK := kSound_under_prem hty hctx hprem
      unfold lamEqExtCapSiteB at hsiteB
      simp only [Bool.and_eq_true] at hsiteB
      obtain ⟨⟨hg1, hg2⟩, hrest⟩ := hsiteB
      cases hsp1 : lamSigSplit c1.site.eq with
      | none => simp [hsp1] at hrest
      | some ps1 =>
        cases hsp2 : lamSigSplit c2.site.eq with
        | none => simp [hsp1, hsp2] at hrest
        | some ps2 =>
          rcases ps1 with ⟨id1, C1, xs⟩
          rcases ps2 with ⟨id2, C2, ys⟩
          simp only [hsp1, hsp2, Bool.and_eq_true] at hrest
          obtain ⟨⟨⟨⟨⟨hCeq, hxsEq⟩, hbodyB⟩, hlhs⟩, hrhs⟩, hfvs⟩ := hrest
          rcases tyBeq_eq C1 C2 hCeq with rfl
          rcases paramsTyBeq_eq xs ys hxsEq with rfl
          have hbody : bodyOf c1.site.eq = bodyOf c2.site.eq := exprBeq_eq _ _ hbodyB
          exact holds_lamEqExtCapSiteB_eval hty hSiteTys hc1 hc2 hI.2 hCap hctx.wf hK hK hprem
            hg1 hg2 (lamSigSplit_eq hsp1) (lamSigSplit_eq hsp2) hbody hlhs hrhs hfvs

/-- An extensional `LambdaEquality` fact accepted by `lamEqExtB` holds in the intended models
under `LamSites`, `SiteEnvOk`, `SiteVarsOk`, and `SiteTysOk`. -/
theorem holds_lamEqExtB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    {t : Term} (h : lamEqExtB r D sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t := by
  intro M ⟨hI, hSV⟩ hsat
  have hCap := capVarsOk_of_sites hI.2 hSiteEnv hSV
  have hI' : IntendedL G O P D S Γ env r ((sites.map fun q => CapSite.mk q []).map (·.site)) M := by
    simpa [Function.comp_def] using hI
  have hTys' : SiteTysOk ((sites.map fun q => CapSite.mk q []).map (·.site)) := by
    simpa [Function.comp_def] using hSiteTys
  exact holds_lamEqExtCapB hty hnd hbase hE halls hTys' h hsub M ⟨hI', hCap⟩ hsat

end GenericSoundness

section ClassesSoundness

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false

variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

private theorem param_ids_lamParams_mem {z : Id} {xs : List (Id × Ty)}
    (h : !(xs.map Prod.fst).contains z = true) :
    z ∉ param_ids (lamParams xs) := by
  have hz : z ∉ xs.map Prod.fst := by
    intro hm
    have hc : (xs.map Prod.fst).contains z = true := List.contains_iff_mem.mpr hm
    rw [hc] at h
    cases h
  clear h
  induction xs with
  | nil => simp [lamParams, param_ids]
  | cons p xs ih =>
    rcases p with ⟨x, T⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    have hlam : param_ids (lamParams ((x, T) :: xs)) = x :: param_ids (lamParams xs) := by
      simp [lamParams, param_ids]
    rw [hlam, List.mem_cons, not_or]
    exact ⟨hz.1, ih hz.2⟩

private theorem holds_lamUnfoldSiteB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites)
    {M : SmtModel} {q : LamSite} (hq : q ∈ sites)
    (hI : (letI := FunCodes.classes; IntendedL G O P D S Γ env r sites M))
    (hSV : (letI := FunCodes.classes; SiteVarsOk D sites M))
    (hctx : (letI := FunCodes.classes; Ctx G O P D S Γ env (pathsI r) M))
    (hJ : (letI := FunCodes.classes; Inv G O P D S M (callsI r)))
    {prem lhs rhs : SmtTerm} (hbool : __smtx_typeof (.imp prem (.eq lhs rhs)) = SmtType.Bool)
    (hsiteB : lamUnfoldSiteB (pathsI r) (callsI r) r D S prem lhs rhs q = true) :
    (letI := FunCodes.classes;
     __smtx_model_eval M (.imp prem (.eq lhs rhs)) = SmtValue.Boolean true) := by
  letI := FunCodes.classes
  refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
  have hK := kSound_under_prem hty hctx hprem
  unfold lamUnfoldSiteB at hsiteB
  simp only [Bool.and_eq_true] at hsiteB
  obtain ⟨hguard, hrest⟩ := hsiteB
  cases hsp : lamSigSplit q.eq with
  | none => simp [hsp] at hrest
  | some ps =>
    rcases ps with ⟨c, C, xs⟩
    simp only [hsp] at hrest
    cases hargs : smtArgs lhs with
    | nil => simp [hargs] at hrest
    | cons u0 us =>
      simp only [hargs, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hrest
      obtain ⟨⟨⟨⟨⟨hlhs, hu0⟩, hparams⟩, hnb⟩, hrhs⟩, hreach⟩ := hrest
      have hps := lamSigSplit_eq hsp
      have hguardM : __smtx_model_eval M q.guard = SmtValue.Boolean true :=
        eval_of_conjunctsTrueIn hty hctx.wf hK hprem hguard
      have hLam : LamAt D S q.ctx q.env M q.eq := hI.2 q hq hguardM
      have hEe : EnvTy D q.ctx q.env := hSiteEnv q hq
      have hVe : VarsOk D q.ctx q.env M := hSV q hq hguardM
      rcases hqenv : q.env with ⟨tys, vars⟩
      rw [hqenv] at hLam hEe hVe
      have ⟨c0, C0, xs0, s0, hps0, hs0, happ0, _, _, _, _, _, _, _, _, _, _, hcM, _⟩ := hLam
      rw [hps] at hps0
      simp only [List.cons.injEq, Prod.mk.injEq] at hps0
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps0
      have hne : ∀ r', __smtx_model_eval M (.UConst (nm c) (trT D C)) ≠ .RegLan r' := by
        rw [hcM]; exact trV_ne_regLanV D _
      have hu0eq : __smtx_model_eval M u0 = __smtx_model_eval M (.UConst (nm c) (trT D C)) :=
        eval_eq_of_termEqIn_left hK hu0 hne
      have hinj : ∀ s ∈ S, s.app = true → s.name = (sigOf q.eq).name →
          @AppInj _ FunCodes.classes G O P D s :=
        fun s _ _ _ => appInj_classes hF s
      have hunf : __smtx_model_eval M (.eq
          (spine (.UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty)
            (.UConst (nm c) (trT D C) :: us)) rhs) = SmtValue.Boolean true := by
        rw [hrhs]
        have hq' : { guard := q.guard, ctx := q.ctx, env := .Env tys vars, eq := q.eq } ∈ sites := by
          simpa [← hqenv] using hq
        rcases hreach with (hstart | hcreach) | hlreach
        · simp only [startReached, List.any_eq_true] at hstart
          obtain ⟨st, hst, hmatch⟩ := hstart
          cases st with
          | enables st' bs =>
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hmatch
            obtain ⟨hst', sc, hsc, hsc1, hsc2⟩ := hmatch
            have hstM := eval_of_termTrueIn hK hprem hst'
            exact lam_unfold_intended hO hty hS hP hctx.wf hI hq' hguardM hEe hVe hinj hps
              hparams hnb hst hstM hsc hsc1 hsc2
          | _ => simp at hmatch
        · have hcalled := called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem hcreach
          exact lam_unfold hO hty hS hP hctx.wf hI.1.1.1 hLam hEe hVe hinj hps hparams hnb hcalled
        · have hcalled0 := called_of_callReached hO hTW hty hS hP hEnv hctx hJ hprem hlreach
          rw [hlhs] at hcalled0
          have hcalled : Called G O P D S M
              (spine (.UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty)
                (.UConst (nm c) (trT D C) :: us)) := by
            obtain ⟨s, hs, us', vs, hc, hus, hvs, n, v, hres⟩ := hcalled0
            have hh := congrArg smtHead hc
            have ha := congrArg smtArgs hc
            simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hh ha
            subst ha
            refine ⟨s, hs, .UConst (nm c) (trT D C) :: us, vs, ?_, ?_, hvs, n, v, hres⟩
            · simp only [SmtTerm.UConst.injEq] at hh
              rw [hh.1, hh.2]
            · simp only [List.map_cons] at hus ⊢
              rw [← hu0eq]
              exact hus
          exact lam_unfold hO hty hS hP hctx.wf hI.1.1.1 hLam hEe hVe hinj hps hparams hnb hcalled
      have hspLhs : __smtx_model_eval M lhs = __smtx_model_eval M
          (spine (.UConst (nm (sigOf q.eq).name) ((sigOf q.eq).toDef D).ty)
            (.UConst (nm c) (trT D C) :: us)) := by
        rw [hlhs, eval_spine M _ _ rfl, eval_spine M _ _ rfl]
        simp only [List.map_cons, hu0eq]
      simpa [__smtx_model_eval, hspLhs] using hunf

/-- A lambda `Unfold` fact accepted by `lamUnfoldB` holds in the intended models for
`FunCodes.classes`, under `LamSites`, `SiteEnvOk`, `SiteVarsOk`, and `FRespects`. -/
theorem holds_lamUnfoldB (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites)
    {t : Term} (h : lamUnfoldB r D S sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t) := by
  letI := FunCodes.classes
  intro M ⟨hI, hSV⟩ hsat
  simp only [lamUnfoldB, lamUnfoldBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, conc⟩
    simp only [himp] at h
    cases heq : asEq conc with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq, List.any_eq_true] at h
      obtain ⟨q, hq, hsiteB⟩ := h
      rw [asImp_eq himp, asEq_eq heq] at hbool ⊢
      exact holds_lamUnfoldSiteB hO hTW hty hS hP hF hEnv hSiteEnv hq hI hSV
        (ctx_intended hI.1 hnd hsub hsat hbase hE halls) (inv_intended hI.1) hbool hsiteB

private theorem holds_lamNeIntSiteB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {sites : List LamSite} {M : SmtModel}
    (hSiteTys : SiteTysOk sites)
    {q1 q2 : LamSite} (hq1 : q1 ∈ sites) (hq2 : q2 ∈ sites)
    (hI : (letI := FunCodes.classes; IntendedL G O P D S Γ env r sites M))
    (hctx : (letI := FunCodes.classes; Ctx G O P D S Γ env (pathsI r) M))
    {prem lhs rhs : SmtTerm}
    (hbool : __smtx_typeof (.imp prem (.not (.eq lhs rhs))) = SmtType.Bool)
    (hsiteB : lamNeIntSiteB (pathsI r) D prem lhs rhs q1 q2 = true) :
    (letI := FunCodes.classes;
     __smtx_model_eval M (.imp prem (.not (.eq lhs rhs))) = SmtValue.Boolean true) := by
  letI := FunCodes.classes
  refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
  have hK := kSound_under_prem hty hctx hprem
  unfold lamNeIntSiteB at hsiteB
  simp only [Bool.and_eq_true] at hsiteB
  obtain ⟨⟨hg1, hg2⟩, hrest⟩ := hsiteB
  cases hsp1 : lamSigSplit q1.eq with
  | none => simp [hsp1] at hrest
  | some ps1 =>
    cases hsp2 : lamSigSplit q2.eq with
    | none => simp [hsp1, hsp2] at hrest
    | some ps2 =>
      rcases ps1 with ⟨c1, C1, xs⟩
      rcases ps2 with ⟨c2, C2, ys⟩
      simp only [hsp1, hsp2, Bool.and_eq_true] at hrest
      obtain ⟨⟨⟨hCeq, hlhs⟩, hrhs⟩, hno⟩ := hrest
      rcases tyBeq_eq C1 C2 hCeq with rfl
      have hguard1 : __smtx_model_eval M q1.guard = SmtValue.Boolean true :=
        eval_of_conjunctsTrueIn hty hctx.wf hK hprem hg1
      have hguard2 : __smtx_model_eval M q2.guard = SmtValue.Boolean true :=
        eval_of_conjunctsTrueIn hty hctx.wf hK hprem hg2
      have hL1 : LamAt D S q1.ctx q1.env M q1.eq := hI.2 q1 hq1 hguard1
      have hL2 : LamAt D S q2.ctx q2.env M q2.eq := hI.2 q2 hq2 hguard2
      have hps1 := lamSigSplit_eq hsp1
      have hps2 := lamSigSplit_eq hsp2
      rcases hqe1 : q1.env with ⟨tys1, vars1⟩
      rcases hqe2 : q2.env with ⟨tys2, vars2⟩
      rw [hqe1] at hL1
      rw [hqe2] at hL2
      have ⟨_, _, _, _, hps1', _, _, _, _, _, _, _, _, _, _, _, _, hcM1, _⟩ := hL1
      have ⟨_, _, _, _, hps2', _, _, _, _, _, _, _, _, _, _, _, _, hcM2, _⟩ := hL2
      rw [hps1] at hps1'
      rw [hps2] at hps2'
      simp only [List.cons.injEq, Prod.mk.injEq] at hps1' hps2'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps1'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps2'
      have hne1 : ∀ r', __smtx_model_eval M (.UConst (nm c1) (trT D C1)) ≠ .RegLan r' := by
        rw [hcM1]; exact trV_ne_regLanV D _
      have hne2 : ∀ r', __smtx_model_eval M (.UConst (nm c2) (trT D C1)) ≠ .RegLan r' := by
        rw [hcM2]; exact trV_ne_regLanV D _
      have hlhsEq := eval_eq_of_termEqIn_left hK hlhs hne1
      have hrhsEq := eval_eq_of_termEqIn_left hK hrhs hne2
      have htys : tys1 = tys2 := by
        have := hSiteTys q1 hq1 q2 hq2
        rw [hqe1, hqe2] at this
        simpa [env_types] using this
      subst htys
      have hdiff := lam_ne_int (codeSame_classes D) hL1 hL2 hps1 hps2 (pairExprIsNone_eq _ _ _ hno)
      refine eval_not_eq_of (by rw [hrhsEq]; exact hne2) ?_
      rw [hlhsEq, hrhsEq]
      exact hdiff

/-- An intensional non-matching `LambdaEquality` fact accepted by `lamNeIntB` holds in the
intended models for `FunCodes.classes` under `LamSites`. -/
theorem holds_lamNeIntB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List LamSite} (hSiteTys : SiteTysOk sites) {t : Term} (h : lamNeIntB r D sites t = true)
    {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (IntendedL G O P D S Γ env r sites) assums t) := by
  letI := FunCodes.classes
  intro M hI hsat
  simp only [lamNeIntB, lamNeIntBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, conc⟩
    simp only [himp] at h
    cases hnot : asNot conc with
    | none => simp [hnot] at h
    | some eqc =>
      simp only [hnot] at h
      cases heq : asEq eqc with
      | none => simp [heq] at h
      | some lr =>
        rcases lr with ⟨lhs, rhs⟩
        simp only [heq, List.any_eq_true] at h
        obtain ⟨q1, hq1, q2, hq2, hsiteB⟩ := h
        rw [asImp_eq himp, asNot_eq hnot, asEq_eq heq] at hbool ⊢
        exact holds_lamNeIntSiteB hty hSiteTys hq1 hq2 hI
          (ctx_intended hI.1 hnd hsub hsat hbase hE halls) hbool hsiteB

private theorem holds_lamEqIntCapSiteB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {cs : List CapSite}
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    {M : SmtModel} {c1 c2 : CapSite} (hc1 : c1 ∈ cs) (hc2 : c2 ∈ cs)
    (hI : (letI := FunCodes.classes; IntendedL G O P D S Γ env r (cs.map (·.site)) M))
    (hCap : (letI := FunCodes.classes; CapVarsOk D cs M))
    (hctx : (letI := FunCodes.classes; Ctx G O P D S Γ env (pathsI r) M))
    {prem eqsTerm lhs rhs : SmtTerm}
    (hprem : __smtx_model_eval M prem = SmtValue.Boolean true)
    (hsiteB : lamEqIntCapSiteB (pathsI r) D prem eqsTerm lhs rhs c1 c2 = true) :
    (letI := FunCodes.classes;
     __smtx_model_eval M (.eq eqsTerm (.eq lhs rhs)) = SmtValue.Boolean true) := by
  letI := FunCodes.classes
  have hK := kSound_under_prem hty hctx hprem
  unfold lamEqIntCapSiteB at hsiteB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsiteB
  obtain ⟨⟨⟨⟨heqsB, heqB⟩, hg1⟩, hg2⟩, hrest⟩ := hsiteB
  cases hsp1 : lamSigSplit c1.site.eq with
  | none => simp [hsp1] at hrest
  | some ps1 =>
    cases hsp2 : lamSigSplit c2.site.eq with
    | none => simp [hsp1, hsp2] at hrest
    | some ps2 =>
      rcases ps1 with ⟨id1, C1, xs⟩
      rcases ps2 with ⟨id2, C2, ys⟩
      simp only [hsp1, hsp2, Bool.and_eq_true] at hrest
      obtain ⟨⟨⟨⟨⟨⟨hCeq, hxsEq⟩, hbodyB⟩, hlhs⟩, hrhs⟩, hfvs⟩, heqsCap⟩ := hrest
      rcases tyBeq_eq C1 C2 hCeq with rfl
      rcases paramsTyBeq_eq xs ys hxsEq with rfl
      have hbody : bodyOf c1.site.eq = bodyOf c2.site.eq := exprBeq_eq _ _ hbodyB
      have hps1 := lamSigSplit_eq hsp1
      have hps2 := lamSigSplit_eq hsp2
      refine eval_iff_of hty hctx.wf heqsB heqB ⟨?_, ?_⟩
      · intro heqsM
        have hKeq : KSound M ((pathsI r).under prem ++ (conjuncts eqsTerm).map (·, true)) := by
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hK p hp
          · simp only [List.mem_map] at hp
            obtain ⟨q, hq, rfl⟩ := hp
            exact eval_of_conjuncts heqsM q hq
        exact holds_lamEqExtCapSiteB_eval hty hSiteTys hc1 hc2 hI.2 hCap hctx.wf hK hKeq hprem
          hg1 hg2 hps1 hps2 hbody hlhs hrhs hfvs
      · intro heqM
        have hguard1 : __smtx_model_eval M c1.site.guard = SmtValue.Boolean true :=
          eval_of_conjunctsTrueIn hty hctx.wf hK hprem hg1
        have hguard2 : __smtx_model_eval M c2.site.guard = SmtValue.Boolean true :=
          eval_of_conjunctsTrueIn hty hctx.wf hK hprem hg2
        have hL1 : LamAt D S c1.site.ctx c1.site.env M c1.site.eq :=
          hI.2 c1.site (List.mem_map_of_mem hc1) hguard1
        have hL2 : LamAt D S c2.site.ctx c2.site.env M c2.site.eq :=
          hI.2 c2.site (List.mem_map_of_mem hc2) hguard2
        obtain ⟨_, hC1⟩ := hCap c1 hc1 hguard1
        obtain ⟨_, hC2⟩ := hCap c2 hc2 hguard2
        rcases h1 : c1.site.env with ⟨tys1, vars1⟩
        rcases h2 : c2.site.env with ⟨tys2, vars2⟩
        rw [h1] at hL1 hC1
        rw [h2] at hL2 hC2
        have ⟨_, _, _, _, hps1', _, _, _, _, _, _, _, _, _, _, _, _, hcM1, _⟩ := hL1
        have ⟨_, _, _, _, hps2', _, _, _, _, _, _, _, _, _, _, _, _, hcM2, _⟩ := hL2
        rw [hps1] at hps1'
        rw [hps2] at hps2'
        simp only [List.cons.injEq, Prod.mk.injEq] at hps1' hps2'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps1'
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hps2'
        have hne1 : ∀ r', __smtx_model_eval M (.UConst (nm id1) (trT D C1)) ≠ .RegLan r' := by
          rw [hcM1]; exact trV_ne_regLanV D _
        have hne2 : ∀ r', __smtx_model_eval M (.UConst (nm id2) (trT D C1)) ≠ .RegLan r' := by
          rw [hcM2]; exact trV_ne_regLanV D _
        have hu1 := eval_eq_of_termEqIn_left hK hlhs hne1
        have hu2 := eval_eq_of_termEqIn_left hK hrhs hne2
        have heqTerms : __smtx_model_eval M lhs = __smtx_model_eval M rhs :=
          eval_eq_true_eq heqM (by rw [hu2]; exact hne2)
        have hc12 : __smtx_model_eval M (.UConst (nm id1) (trT D C1)) =
            __smtx_model_eval M (.UConst (nm id2) (trT D C1)) := by
          rw [← hu1, ← hu2]; exact heqTerms
        refine conjuncts_eval hty hctx.wf heqsB fun q hq => ?_
        unfold eqsFromCapturesIn at heqsCap
        have hqc := List.all_eq_true.mp heqsCap q hq
        simp only [Bool.or_eq_true] at hqc
        rcases hqc with htrue | hmatch
        · exact eval_of_termTrueIn hK hprem htrue
        · cases has : asEq q with
          | none => simp [has] at hmatch
          | some ab =>
            rcases ab with ⟨a, b⟩
            rw [asEq_eq has]
            simp only [has, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hmatch
            rcases hmatch with rfl | ⟨z, _, hzmatch⟩
            · change __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M a) = SmtValue.Boolean true
              exact eval_eq_refl _
            · simp only [Bool.and_eq_true] at hzmatch
              obtain ⟨⟨hznot, hzocc⟩, hcapz⟩ := hzmatch
              cases hl1 : c1.site.ctx.lookup z <;> cases hl2 : c2.site.ctx.lookup z <;>
                simp [hl1, hl2] at hcapz
              next T1 T2 =>
              obtain ⟨hT12, hord⟩ := hcapz
              have hT := eq_of_tyBeq hT12
              subst hT
              have hznotin : z ∉ param_ids (lamParams xs) :=
                param_ids_lamParams_mem hznot
              have hsameLk := lam_eq_int (codeSame_classes D) hL1 hL2 hps1 hps2 hbody hc12 hznotin hzocc
              obtain ⟨v1, hv1, hm1⟩ := hC1 z T1 hl1
              obtain ⟨v2, hv2, hm2⟩ := hC2 z T1 hl2
              simp only [env_vars] at hv1 hv2
              rw [hv1, hv2] at hsameLk
              have hsame : Same v1 v2 := hsameLk
              have htrV : trV D v1 = trV D v2 := trV_same D hsame
              have hevalCap : __smtx_model_eval M (capTerm c1 D z T1) =
                  __smtx_model_eval M (capTerm c2 D z T1) := by
                rw [hm1, hm2, htrV]
              have hab : __smtx_model_eval M a = __smtx_model_eval M b := by
                rcases hord with ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
                · rw [eval_eq_of_termEqIn_left hK ha1 (by rw [hm1]; exact trV_ne_regLanV D v1),
                      eval_eq_of_termEqIn_left hK hb2 (by rw [hm2]; exact trV_ne_regLanV D v2),
                      hevalCap]
                · rw [eval_eq_of_termEqIn_left hK ha2 (by rw [hm2]; exact trV_ne_regLanV D v2),
                      eval_eq_of_termEqIn_left hK hb1 (by rw [hm1]; exact trV_ne_regLanV D v1),
                      hevalCap]
              change __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) = SmtValue.Boolean true
              rw [hab]
              exact eval_eq_refl _

/-- An intensional matching `LambdaEquality` fact accepted by `lamEqIntCapB` holds in the intended
models for `FunCodes.classes` under `LamSites`, `SiteTysOk`, and `CapVarsOk`. -/
theorem holds_lamEqIntCapB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {cs : List CapSite} (hSiteTys : SiteTysOk (cs.map (·.site)))
    {t : Term} (h : lamEqIntCapB r D cs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧ CapVarsOk D cs M) assums t) := by
  letI := FunCodes.classes
  intro M ⟨hI, hCap⟩ hsat
  simp only [lamEqIntCapB, lamEqIntCapBP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hbool, h⟩ := h
  cases himp : asImp (__eo_to_smt t) with
  | none => simp [himp] at h
  | some qp =>
    rcases qp with ⟨prem, conc⟩
    simp only [himp] at h
    cases heq : asEq conc with
    | none => simp [heq] at h
    | some lr =>
      rcases lr with ⟨lhs, rhs⟩
      simp only [heq, Bool.or_eq_true] at h
      have hctx := ctx_intended hI.1 hnd hsub hsat hbase hE halls
      rw [asImp_eq himp, asEq_eq heq] at hbool ⊢
      refine eval_imp_of hty hctx.wf hbool fun hprem => ?_
      rcases h with hR | hL
      · cases heqR : asEq rhs with
        | none => simp [heqR] at hR
        | some uv =>
          rcases uv with ⟨u1, u2⟩
          simp only [heqR, List.any_eq_true] at hR
          obtain ⟨c1, hc1, c2, hc2, hsiteB⟩ := hR
          rw [asEq_eq heqR]
          exact holds_lamEqIntCapSiteB hty hSiteTys hc1 hc2 hI hCap hctx hprem hsiteB
      · cases heqL : asEq lhs with
        | none => simp [heqL] at hL
        | some uv =>
          rcases uv with ⟨u1, u2⟩
          simp only [heqL, List.any_eq_true] at hL
          obtain ⟨c1, hc1, c2, hc2, hsiteB⟩ := hL
          rw [asEq_eq heqL]
          have hsw := holds_lamEqIntCapSiteB hty hSiteTys hc1 hc2 hI hCap hctx hprem hsiteB
          have ⟨b, hb⟩ := eval_eq_isBool (__smtx_model_eval M u1) (__smtx_model_eval M u2)
          exact eval_eq_symm_of (fun r hr => by simp only [__smtx_model_eval, hb] at hr; cases hr) hsw

/-- An intensional matching `LambdaEquality` fact accepted by `lamEqIntB` holds in the intended
models for `FunCodes.classes` under `LamSites`, `SiteEnvOk`, `SiteVarsOk`, and `SiteTysOk`. -/
theorem holds_lamEqIntB (hty : LogosTyping)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    {t : Term} (h : lamEqIntB r D sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t) := by
  letI := FunCodes.classes
  intro M ⟨hI, hSV⟩ hsat
  have hCap := capVarsOk_of_sites hI.2 hSiteEnv hSV
  have hI' : IntendedL G O P D S Γ env r ((sites.map fun q => CapSite.mk q []).map (·.site)) M := by
    simpa [Function.comp_def] using hI
  have hTys' : SiteTysOk ((sites.map fun q => CapSite.mk q []).map (·.site)) := by
    simpa [Function.comp_def] using hSiteTys
  exact holds_lamEqIntCapB hty hnd hbase hE halls hTys' h hsub M ⟨hI', hCap⟩ hsat

/-- Combined soundness for `lamCapI` in the intended models for `FunCodes.classes`. -/
theorem holds_lamCapI (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {cs : List CapSite} (hSiteEnv : SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : SiteTysOk (cs.map (·.site)))
    {t : Term} (h : lamCapI r D S cs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
       SiteVarsOk D (cs.map (·.site)) M ∧ CapVarsOk D cs M) assums t) := by
  letI := FunCodes.classes
  intro M ⟨hI, hSV, hCap⟩ hsat
  simp only [lamCapI, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact holds_lamUnfoldB hO hTW hty hS hP hF hEnv hnd hbase hE halls hSiteEnv h hsub M ⟨hI, hSV⟩ hsat
  · exact holds_lamFailsB hO hty hS hP hnd hbase hE hEB halls hSiteEnv h hsub M ⟨hI, hSV⟩ hsat
  · exact holds_lamEqExtCapB hty hnd hbase hE halls hSiteTys h hsub M ⟨hI, hCap⟩ hsat
  · exact holds_lamEqIntCapB hty hnd hbase hE halls hSiteTys h hsub M ⟨hI, hCap⟩ hsat
  · exact holds_lamNeIntB hty hnd hbase hE halls hSiteTys h hsub M hI hsat

/-- Combined soundness for `lamI` in the intended models for `FunCodes.classes`. -/
theorem holds_lamI (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List LamSite} (hSiteEnv : SiteEnvOk D sites) (hSiteTys : SiteTysOk sites)
    {t : Term} (h : lamI r D S sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := FunCodes.classes;
     Holds (fun M => IntendedL G O P D S Γ env r sites M ∧ SiteVarsOk D sites M) assums t) := by
  letI := FunCodes.classes
  intro M ⟨hI, hSV⟩ hsat
  rw [lamI_eq_lamCapI] at h
  have hCap := capVarsOk_of_sites hI.2 hSiteEnv hSV
  have hI' : IntendedL G O P D S Γ env r ((sites.map fun q => CapSite.mk q []).map (·.site)) M := by
    simpa [Function.comp_def] using hI
  have hSV' : SiteVarsOk D ((sites.map fun q => CapSite.mk q []).map (·.site)) M := by
    simpa [Function.comp_def] using hSV
  have hEnv' : SiteEnvOk D ((sites.map fun q => CapSite.mk q []).map (·.site)) := by
    simpa [Function.comp_def] using hSiteEnv
  have hTys' : SiteTysOk ((sites.map fun q => CapSite.mk q []).map (·.site)) := by
    simpa [Function.comp_def] using hSiteTys
  exact holds_lamCapI hO hTW hty hS hP hF hEnv hnd hbase hE hEB halls hEnv' hTys' h hsub M
    ⟨hI', hSV', hCap⟩ hsat

end ClassesSoundness

end LamCheck

end Inox.Rules
