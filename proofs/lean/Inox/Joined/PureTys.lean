/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InstSubst
public import Inox.Quotient.Match
public import Inox.ScopedSubst
import all Inox.Semantics

@[expose] public section

/-!
# The types that pure expressions name

`typesE q` holds of the expressions without quantifiers, assumptions and propositions (`pure_expr`) all of whose types `q`
takes: those of the parameters of lambdas, type arguments, and the types of literal sets, bags and maps. What matches
such an expression is one too (`typesE_pair`). Where the types resolve to declared types without refinements
(`argAt`), the expression with these types in place of its type parameters is pure (`typesE_subst`, `typesE_pure`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.TypeSubst Inox.QEquiv
open Inox.Quotient (simpleT simpleA)
open Inox.Semantics.Intended (resolveT resolveA)

mutual
/-- The expression is pure, and the types that it names are of `q`. -/
def typesE (q : Ty → Bool) : Expr → Bool
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .PropAssume _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => false
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _ | .FractionLiteral _ _
  | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral | .RoundNearestTiesToEven
  | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .Lambda ps b => (param_types ps).all q && typesE q b
  | .FunctionInvocation _ ts es | .ADT _ ts es | .UninterpretedCall _ ts es => ts.all q && typesL q es
  | .Application f es => typesE q f && typesL q es
  | .And es | .Or es | .Tuple es => typesL q es
  | .FiniteSet es t => q t && typesL q es
  | .FiniteBag es t => q t && typesP q es
  | .FiniteMap es d t u => q t && q u && typesP q es && typesE q d
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a | .UMinus a | .BVNot a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a
  | .FPIsSubnormal a | .TupleSelect a _ => typesE q a
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b | .Minus a b
  | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
  | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
    typesE q a && typesE q b
  | .IfExpr a b c | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c => typesE q a && typesE q b && typesE q c
  | .FPFMA a b c d => typesE q a && typesE q b && typesE q c && typesE q d
/-- `typesE` of each expression. -/
def typesL (q : Ty → Bool) : List Expr → Bool
  | [] => true
  | e :: es => typesE q e && typesL q es
/-- `typesE` of both expressions of each pair. -/
def typesP (q : Ty → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => typesE q a && typesE q b && typesP q es
end

/-! ## Pure expressions -/

theorem declared_all {ss : List ADTSort} {q : Ty → Bool} (hq : ∀ T, q T = true → declared_type ss T = true) :
    ∀ {Ts : List Ty}, Ts.all q = true → declared_types ss Ts = true
  | [], _ => by simp [declared_types]
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [declared_types, hq T h.1, declared_all hq h.2, Bool.and_self]

theorem declared_params_all {ss : List ADTSort} {q : Ty → Bool} (hq : ∀ T, q T = true → declared_type ss T = true) :
    ∀ {ps : List Param}, (param_types ps).all q = true → declared_params ss ps = true
  | [], _ => by simp [declared_params]
  | .Param x T :: ps, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at h
    simp only [declared_params, hq T h.1, declared_params_all hq h.2, Bool.and_self]

mutual
/-- An expression whose types are declared is pure. -/
theorem typesE_pure {ss : List ADTSort} {q : Ty → Bool} (hq : ∀ T, q T = true → declared_type ss T = true) :
    ∀ e : Expr, typesE q e = true → pure_expr ss e = true := fun e h => by
  cases e <;> simp only [typesE, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    simp only [pure_expr, Bool.and_eq_true] <;>
    (try casesm* _ ∧ _) <;> (repeat' apply And.intro) <;>
    first
      | exact typesE_pure hq _ (by assumption)
      | exact typesL_pure hq _ (by assumption)
      | exact typesP_pure hq _ (by assumption)
      | exact declared_all hq (by assumption)
      | exact declared_params_all hq (by assumption)
      | exact hq _ (by assumption)
theorem typesL_pure {ss : List ADTSort} {q : Ty → Bool} (hq : ∀ T, q T = true → declared_type ss T = true) :
    ∀ es : List Expr, typesL q es = true → pure_exprs ss es = true
  | [], _ => by simp [pure_exprs]
  | e :: es, h => by
    simp only [typesL, Bool.and_eq_true] at h
    simp only [pure_exprs, typesE_pure hq e h.1, typesL_pure hq es h.2, Bool.and_self]
theorem typesP_pure {ss : List ADTSort} {q : Ty → Bool} (hq : ∀ T, q T = true → declared_type ss T = true) :
    ∀ es : List ExprPair, typesP q es = true → pure_entries ss es = true
  | [], _ => by simp [pure_entries]
  | .ExprPair a b :: es, h => by
    simp only [typesP, Bool.and_eq_true] at h
    simp only [pure_entries, typesE_pure hq a h.1.1, typesE_pure hq b h.1.2, typesP_pure hq es h.2, Bool.and_self]
end

/-! ## With other types in place of the type parameters -/

section
variable {q : Ty → Bool} {σ : Id → Option Ty}

theorem dsubsts_id (hq : ∀ T, q T = true → dsubst σ T = T) : ∀ {Ts : List Ty}, Ts.all q = true → dsubsts σ Ts = Ts
  | [], _ => by simp [dsubsts]
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [dsubsts, hq T h.1, dsubsts_id hq h.2]

theorem psubst_id (hq : ∀ T, q T = true → dsubst σ T = T) : ∀ {ps : List Param}, (param_types ps).all q = true →
    psubst σ ps = ps
  | [], _ => by simp [psubst]
  | .Param x T :: ps, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at h
    simp only [psubst, hq T h.1, psubst_id hq h.2]

mutual
/-- A substitution that leaves the types of an expression alone leaves the expression alone. -/
theorem typesE_id (hq : ∀ T, q T = true → dsubst σ T = T) : ∀ e : Expr, typesE q e = true → esubst σ e = e := fun e h => by
  cases e <;> simp only [typesE, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    simp only [esubst] <;>
    (try casesm* _ ∧ _) <;> congr 1 <;>
    first
      | exact typesE_id hq _ (by assumption)
      | exact typesL_id hq _ (by assumption)
      | exact typesP_id hq _ (by assumption)
      | exact dsubsts_id hq (by assumption)
      | exact psubst_id hq (by assumption)
      | exact hq _ (by assumption)
theorem typesL_id (hq : ∀ T, q T = true → dsubst σ T = T) : ∀ es : List Expr, typesL q es = true → esubsts σ es = es
  | [], _ => by simp [esubsts]
  | e :: es, h => by
    simp only [typesL, Bool.and_eq_true] at h
    simp only [esubsts, typesE_id hq e h.1, typesL_id hq es h.2]
theorem typesP_id (hq : ∀ T, q T = true → dsubst σ T = T) : ∀ es : List ExprPair, typesP q es = true → epsubst σ es = es
  | [], _ => by simp [epsubst]
  | .ExprPair a b :: es, h => by
    simp only [typesP, Bool.and_eq_true] at h
    simp only [epsubst, typesE_id hq a h.1.1, typesE_id hq b h.1.2, typesP_id hq es h.2]
end

variable {q' : Ty → Bool}

theorem dsubsts_all (hq : ∀ T, q T = true → q' (dsubst σ T) = true) : ∀ {Ts : List Ty}, Ts.all q = true →
    (dsubsts σ Ts).all q' = true
  | [], _ => by simp [dsubsts]
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [dsubsts, List.all_cons, hq T h.1, dsubsts_all hq h.2, Bool.and_self]

theorem psubst_all (hq : ∀ T, q T = true → q' (dsubst σ T) = true) : ∀ {ps : List Param}, (param_types ps).all q = true →
    (param_types (psubst σ ps)).all q' = true
  | [], _ => by simp [psubst, param_types]
  | .Param x T :: ps, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at h
    simp only [psubst, param_types, List.all_cons, hq T h.1, psubst_all hq h.2, Bool.and_self]

mutual
/-- The types of an expression after a substitution are those of before after it. -/
theorem typesE_subst (hq : ∀ T, q T = true → q' (dsubst σ T) = true) : ∀ e : Expr, typesE q e = true →
    typesE q' (esubst σ e) = true := fun e h => by
  cases e <;> simp only [typesE, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    simp only [esubst, typesE, Bool.and_eq_true] <;>
    (try casesm* _ ∧ _) <;> (repeat' apply And.intro) <;>
    first
      | exact typesE_subst hq _ (by assumption)
      | exact typesL_subst hq _ (by assumption)
      | exact typesP_subst hq _ (by assumption)
      | exact dsubsts_all hq (by assumption)
      | exact psubst_all hq (by assumption)
      | exact hq _ (by assumption)
theorem typesL_subst (hq : ∀ T, q T = true → q' (dsubst σ T) = true) : ∀ es : List Expr, typesL q es = true →
    typesL q' (esubsts σ es) = true
  | [], _ => by simp [esubsts, typesL]
  | e :: es, h => by
    simp only [typesL, Bool.and_eq_true] at h
    simp only [esubsts, typesL, typesE_subst hq e h.1, typesL_subst hq es h.2, Bool.and_self]
theorem typesP_subst (hq : ∀ T, q T = true → q' (dsubst σ T) = true) : ∀ es : List ExprPair, typesP q es = true →
    typesP q' (epsubst σ es) = true
  | [], _ => by simp [epsubst, typesP]
  | .ExprPair a b :: es, h => by
    simp only [typesP, Bool.and_eq_true] at h
    simp only [epsubst, typesP, typesE_subst hq a h.1.1, typesE_subst hq b h.1.2, typesP_subst hq es h.2, Bool.and_self]
end

mutual
theorem typesE_mono (hq : ∀ T, q T = true → q' T = true) : ∀ e : Expr, typesE q e = true → typesE q' e = true := fun e h => by
  cases e <;> simp only [typesE, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    simp only [typesE, Bool.and_eq_true] <;>
    (try casesm* _ ∧ _) <;> (repeat' apply And.intro) <;>
    first
      | exact typesE_mono hq _ (by assumption)
      | exact typesL_mono hq _ (by assumption)
      | exact typesP_mono hq _ (by assumption)
      | exact List.all_eq_true.2 fun T hT => hq T (List.all_eq_true.1 (by assumption) T hT)
      | exact hq _ (by assumption)
theorem typesL_mono (hq : ∀ T, q T = true → q' T = true) : ∀ es : List Expr, typesL q es = true → typesL q' es = true
  | [], _ => by simp [typesL]
  | e :: es, h => by
    simp only [typesL, Bool.and_eq_true] at h ⊢
    exact ⟨typesE_mono hq e h.1, typesL_mono hq es h.2⟩
theorem typesP_mono (hq : ∀ T, q T = true → q' T = true) : ∀ es : List ExprPair, typesP q es = true → typesP q' es = true
  | [], _ => by simp [typesP]
  | .ExprPair a b :: es, h => by
    simp only [typesP, Bool.and_eq_true] at h ⊢
    exact ⟨⟨typesE_mono hq a h.1.1, typesE_mono hq b h.1.2⟩, typesP_mono hq es h.2⟩
end
end

/-! ## What matches -/

section
variable {ta tb : List TypeBinding} {qa qb : Ty → Bool}
  (hq : ∀ {rho ps : List IdPair} {t u : Ty}, pair_type ta tb rho t u = some ps → qa t = true → qb u = true)
include hq

theorem types_pair : ∀ {rho ps : List IdPair} {ts us : List Ty}, pair_types ta tb rho ts us = some ps →
    ts.all qa = true → us.all qb = true
  | _, _, [], [], _, _ => rfl
  | _, _, [], _ :: _, h, _ => by simp [pair_types] at h
  | _, _, _ :: _, [], h, _ => by simp [pair_types] at h
  | _, _, t :: ts, u :: us, h, ho => by
    simp only [pair_types, join_iff] at h
    obtain ⟨_, _, h1, h2, -⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at ho ⊢
    exact ⟨hq h1 ho.1, types_pair h2 ho.2⟩

theorem params_pair : ∀ {rho ps : List IdPair} {xs ys : List Param}, pair_params ta tb rho xs ys = some ps →
    (param_types xs).all qa = true → (param_types ys).all qb = true
  | _, _, [], [], _, _ => rfl
  | _, _, [], _ :: _, h, _ => by simp [pair_params] at h
  | _, _, .Param _ _ :: _, [], h, _ => by simp [pair_params] at h
  | _, _, .Param x t :: xs, .Param y u :: ys, h, ho => by
    simp only [pair_params, join_iff] at h
    obtain ⟨_, _, h1, h2, -⟩ := h
    simp only [param_types, List.all_cons, Bool.and_eq_true] at ho ⊢
    exact ⟨hq h1 ho.1, params_pair h2 ho.2⟩

set_option maxHeartbeats 8000000 in
/-- What matches an expression whose types are of `qa` has types of `qb`, if what matches a type of `qa` is of `qb`. -/
theorem typesE_pair : ∀ (s : Nat) (e f : Expr), sizeOf e < s → ∀ {rho ps : List IdPair},
    pair_expr ta tb rho e f = some ps → typesE qa e = true → typesE qb f = true
  | 0, _, _, h => by omega
  | s + 1, e, f, hs => by
    intro h ho
    have ih : ∀ {a b : Expr} {rho ps : List IdPair}, pair_expr ta tb rho a b = some ps →
        typesE qa a = true → sizeOf a < s → typesE qb b = true := fun h ho hs => typesE_pair s _ _ hs h ho
    have ihL : ∀ {as bs : List Expr} {rho ps : List IdPair}, pair_exprs ta tb rho as bs = some ps →
        typesL qa as = true → sizeOf as < s → typesL qb bs = true := by
      intro as
      induction as with
      | nil => intro bs _ _ h _ _; cases bs with | nil => rfl | cons _ _ => simp [pair_exprs] at h
      | cons a as iha =>
        intro bs rho ps h ho hs
        cases bs with
        | nil => simp [pair_exprs] at h
        | cons b bs =>
          simp only [pair_exprs, join_iff] at h
          obtain ⟨_, _, h1, h2, -⟩ := h
          simp only [typesL, Bool.and_eq_true] at ho ⊢
          simp only [List.cons.sizeOf_spec] at hs
          exact ⟨ih h1 ho.1 (by omega), iha h2 ho.2 (by omega)⟩
    have ihE : ∀ {as bs : List ExprPair} {rho ps : List IdPair}, pair_entries ta tb rho as bs = some ps →
        typesP qa as = true → sizeOf as < s → typesP qb bs = true := by
      intro as
      induction as with
      | nil => intro bs _ _ h _ _; cases bs with | nil => rfl | cons _ _ => simp [pair_entries] at h
      | cons a as iha =>
        intro bs rho ps h ho hs
        obtain ⟨a1, a2⟩ := a
        cases bs with
        | nil => simp [pair_entries] at h
        | cons b bs =>
          obtain ⟨b1, b2⟩ := b
          simp only [pair_entries, join_iff] at h
          obtain ⟨_, _, ⟨_, _, h1, h3, -⟩, h2, -⟩ := h
          simp only [typesP, Bool.and_eq_true] at ho ⊢
          simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
          exact ⟨⟨ih h1 ho.1.1 (by omega), ih h3 ho.1.2 (by omega)⟩, iha h2 ho.2 (by omega)⟩
    cases e <;> simp only [typesE, Bool.and_eq_true, Bool.false_eq_true] at ho <;>
      unfold pair_expr at h <;> split at h <;> (try (cases h; done)) <;>
      (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq] at h) <;>
      (try casesm* ∃ _, _, _ ∧ _) <;> subst_vars <;>
      simp only [typesE, Bool.and_eq_true] <;>
      simp at hs <;>
      (repeat' apply And.intro) <;>
      first
        | exact ih (by assumption) (by assumption) (by omega)
        | exact ihL (by assumption) (by assumption) (by omega)
        | exact ihE (by assumption) (by assumption) (by omega)
        | exact types_pair hq (by assumption) (by assumption)
        | exact params_pair hq (by assumption) (by assumption)
        | exact hq (by assumption) (by assumption)
end

/-! ## Types that resolve to declared types without refinements -/

/-- With the type bindings `tys`, the type `T` stands for a declared type without refinements. -/
def argAt (ss : List ADTSort) (tys : List TypeBinding) (T : Ty) : Bool :=
  simpleT (resolveT tys T) && declared_type ss (resolveT tys T)

section
variable (tys : List TypeBinding)

/-- The type parameters that stand for types without refinements. -/
def plainS (x : Id) : Bool := simpleT (resolveT tys (.TypeParameter x))

/-- The types that the type bindings give the type parameters, where they have no refinements. -/
def givenS (x : Id) : Option Ty := if plainS tys x = true then some (resolveT tys (.TypeParameter x)) else none

theorem givenS_erased (x : Id) (u : Ty) (h : givenS tys x = some u) : erase u = u := by
  unfold givenS at h
  split at h
  · next hx => cases h; exact Inox.Quotient.erase_simple _ hx
  · cases h

mutual
/-- The type parameters of a type that resolves to one without refinements do as well, and with what they stand for in their place it is
what it resolves to. -/
theorem simple_subst : ∀ T : Ty, simpleT (resolveT tys T) = true →
    dsubst (outS (plainS tys)) T = T ∧ dsubst (givenS tys) T = resolveT tys T := fun T h => by
  cases T with
  | TypeParameter x => exact ⟨by simp [dsubst, outS, plainS, h], by simp [dsubst, givenS, plainS, h]⟩
  | TupleType ts | ADTType _ ts =>
    simp only [resolveT, simpleT] at h ⊢
    obtain ⟨h1, h2⟩ := simple_substs ts h
    exact ⟨by rw [dsubst, h1], by rw [dsubst, h2]⟩
  | SetType t | BagType t =>
    simp only [resolveT, simpleT] at h ⊢
    obtain ⟨h1, h2⟩ := simple_subst t h
    exact ⟨by rw [dsubst, h1], by rw [dsubst, h2]⟩
  | MapType t u =>
    simp only [resolveT, simpleT, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := simple_subst t h.1
    obtain ⟨h3, h4⟩ := simple_subst u h.2
    exact ⟨by rw [dsubst, h1, h3], by rw [dsubst, h2, h4]⟩
  | FunctionType ts u =>
    simp only [resolveT, simpleT, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := simple_substs ts h.1
    obtain ⟨h3, h4⟩ := simple_subst u h.2
    exact ⟨by rw [dsubst, h1, h3], by rw [dsubst, h2, h4]⟩
  | RefinementType _ _ _ | PiType _ _ | SigmaType _ _ => simp [resolveT, simpleT] at h
  | _ => simp [dsubst, resolveT]
theorem simple_substs : ∀ Ts : List Ty, simpleA (resolveA tys Ts) = true →
    dsubsts (outS (plainS tys)) Ts = Ts ∧ dsubsts (givenS tys) Ts = resolveA tys Ts
  | [], _ => by simp [dsubsts, resolveA]
  | T :: Ts, h => by
    simp only [resolveA, simpleA, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := simple_subst T h.1
    obtain ⟨h3, h4⟩ := simple_substs Ts h.2
    exact ⟨by rw [dsubsts, h1, h3], by rw [dsubsts, h2, h4]⟩
end

variable {ss : List ADTSort}

theorem resolveA_size : ∀ Ts : List Ty, (resolveA tys Ts).length = Ts.length
  | [] => by simp [resolveA]
  | T :: Ts => by simp [resolveA, resolveA_size Ts]

theorem same_arity_dec : ∀ {xs : List Id} {Ts : List Ty}, same_arity xs Ts = decide (xs.length = Ts.length)
  | [], [] => by simp [same_arity]
  | [], _ :: _ => by simp [same_arity]
  | _ :: _, [] => by simp [same_arity]
  | _ :: xs, _ :: Ts => by simp [same_arity, same_arity_dec (xs := xs) (Ts := Ts)]

mutual
/-- A type is declared if it resolves to a declared type without refinements. -/
theorem declared_of_resolve : ∀ T : Ty, simpleT (resolveT tys T) = true → declared_type ss (resolveT tys T) = true →
    declared_type ss T = true := fun T h h' => by
  cases T with
  | TupleType ts =>
    simp only [resolveT, simpleT, declared_type] at h h' ⊢
    exact declared_of_resolves ts h h'
  | ADTType s ts =>
    simp only [resolveT, simpleT, declared_type, Bool.and_eq_true] at h h' ⊢
    refine ⟨?_, declared_of_resolves ts h h'.2⟩
    have := h'.1
    split at this
    · simpa only [same_arity_dec, resolveA_size] using this
    · cases this
  | SetType t | BagType t =>
    simp only [resolveT, simpleT, declared_type] at h h' ⊢
    exact declared_of_resolve t h h'
  | MapType t u =>
    simp only [resolveT, simpleT, declared_type, Bool.and_eq_true] at h h' ⊢
    exact ⟨declared_of_resolve t h.1 h'.1, declared_of_resolve u h.2 h'.2⟩
  | FunctionType ts u =>
    simp only [resolveT, simpleT, declared_type, Bool.and_eq_true] at h h' ⊢
    exact ⟨declared_of_resolves ts h.1 h'.1, declared_of_resolve u h.2 h'.2⟩
  | RefinementType _ _ _ | PiType _ _ | SigmaType _ _ => simp [resolveT, simpleT] at h
  | PropType => simpa only [resolveT] using h'
  | _ => simp [declared_type]
theorem declared_of_resolves : ∀ Ts : List Ty, simpleA (resolveA tys Ts) = true → declared_types ss (resolveA tys Ts) = true →
    declared_types ss Ts = true
  | [], _, _ => by simp [declared_types]
  | T :: Ts, h, h' => by
    simp only [resolveA, simpleA, declared_types, Bool.and_eq_true] at h h' ⊢
    exact ⟨declared_of_resolve T h.1 h'.1, declared_of_resolves Ts h.2 h'.2⟩
end
end

mutual
/-- A type without type parameters nor refinements stands for itself. -/
theorem plain_resolve (tys : List TypeBinding) : ∀ T : Ty, plainTy T = true → resolveT tys T = T ∧ simpleT T = true := fun T h => by
  cases T with
  | TypeParameter _ | RefinementType _ _ _ | PiType _ _ | SigmaType _ _ => cases h
  | TupleType ts | ADTType _ ts =>
    simp only [plainTy] at h
    obtain ⟨h1, h2⟩ := plains_resolve tys ts h
    exact ⟨by rw [resolveT, h1], by rw [simpleT, h2]⟩
  | SetType t | BagType t =>
    simp only [plainTy] at h
    obtain ⟨h1, h2⟩ := plain_resolve tys t h
    exact ⟨by rw [resolveT, h1], by rw [simpleT, h2]⟩
  | MapType t u =>
    simp only [plainTy, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := plain_resolve tys t h.1
    obtain ⟨h3, h4⟩ := plain_resolve tys u h.2
    exact ⟨by rw [resolveT, h1, h3], by rw [simpleT, h2, h4]; rfl⟩
  | FunctionType ts u =>
    simp only [plainTy, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := plains_resolve tys ts h.1
    obtain ⟨h3, h4⟩ := plain_resolve tys u h.2
    exact ⟨by rw [resolveT, h1, h3], by rw [simpleT, h2, h4]; rfl⟩
  | _ => exact ⟨by simp [resolveT], by simp [simpleT]⟩
theorem plains_resolve (tys : List TypeBinding) : ∀ Ts : List Ty, plainTys Ts = true → resolveA tys Ts = Ts ∧ simpleA Ts = true
  | [], _ => by simp [resolveA, simpleA]
  | T :: Ts, h => by
    simp only [plainTys, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := plain_resolve tys T h.1
    obtain ⟨h3, h4⟩ := plains_resolve tys Ts h.2
    exact ⟨by rw [resolveA, h1, h3], by rw [simpleA, h2, h4]; rfl⟩
end

/-- A declared type without type parameters nor refinements. -/
def nameTy (ss : List ADTSort) (T : Ty) : Bool := plainTy T && declared_type ss T

theorem nameTy_ok {ss : List ADTSort} {T : Ty} (h : nameTy ss T = true) (tys : List TypeBinding) : argAt ss tys T = true := by
  simp only [nameTy, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := plain_resolve tys T h.1
  simp only [argAt, h1, h2, h.2, Bool.and_self]

/-- Of two types that match, if one stands for a declared type without refinements, the other does. -/
theorem argAt_pair {ss : List ADTSort} {ta tb : List TypeBinding} {rho ps : List IdPair} {t u : Ty}
    (h : pair_type ta tb rho t u = some ps) (hq : argAt ss ta t = true) : argAt ss tb u = true := by
  simp only [argAt, Bool.and_eq_true] at hq ⊢
  rw [Inox.Quotient.pair_resolve_eq h hq.1]; exact hq

end Inox.Joined
