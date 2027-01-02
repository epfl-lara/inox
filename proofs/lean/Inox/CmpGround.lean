/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeOfSubst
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
# The check of the comparisons of a body, at maps of types

`TypeOfSubst.cmpE` asks that the checks that `type_of` makes of the types it computes pass at the
images under a substitution `σ`. `cmpF` is the same check at four maps of types (`CMaps`), one for
each kind of check (`comparable_type`, `bag_elem_type`, `fo_type`, the equalities of fields) in place
of `erase ∘ subst_type σ`, and it is computable. Where each check at a map gives the check at the image
under `σ` (`ChkTo`), `cmpF` gives `cmpE` (`cmpF_cmpE`); where each check at the image gives the check
at a map (`ChkFrom`), `cmpE` gives `cmpF` (`cmpE_cmpF`).

At `gF`, which keeps types without type parameters and maps the others to a type of functions, which
no check accepts, `cmpF` holds only where the checked types have no type parameters, and it gives `cmpE`
at every substitution (`chkTo_gF`): `gcmpE` for a body, `gBodies` for the bodies of the instances of a
table (`BodiesCmp`).
-/

namespace Inox.TypeOfSubst

open Inox.Semantics Inox.Encoded Inox.BagInput

/-- A map of types for each kind of check of `type_of`: comparisons (`c`), elements of bags (`b`),
keys of merges of maps (`f`), and fields of constructors of sorts with an equality (`e`). -/
structure CMaps where
  c : Ty → Ty
  b : Ty → Ty
  f : Ty → Ty
  e : Ty → Ty

/-- The same map for each kind of check. -/
def CMaps.uni (F : Ty → Ty) : CMaps := ⟨F, F, F, F⟩

/-! ## The check at maps of types -/

/-- The image of a type compares. -/
def cmpAtF (P : Program) (M : CMaps) : Option Ty → Bool
  | some t => comparable_type (progCmp P) (M.c t)
  | none => true

/-- The image of the type of the elements of a set compares. -/
def setCmpF (P : Program) (M : CMaps) : Option Ty → Bool
  | some (.SetType t) => comparable_type (progCmp P) (M.c t)
  | _ => true

/-- The image of the type of the elements of a bag is one of elements of bags. -/
def bagCmpF (P : Program) (M : CMaps) : Option Ty → Bool
  | some (.BagType t) => bag_elem_type P (M.b t)
  | _ => true

/-- The image of the type of the keys of a map compares. -/
def mapCmpF (P : Program) (M : CMaps) : Option Ty → Bool
  | some (.MapType k _) => comparable_type (progCmp P) (M.c k)
  | _ => true

/-- The image of the type of the keys of a map is first-order. -/
def mapFoF (P : Program) (M : CMaps) : Option Ty → Bool
  | some (.MapType k _) => fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (M.f k)
  | _ => true

/-- Where the sort of a constructor has an equality, the images of its fields have equalities. -/
def adtOkF (P : Program) (s : List Param) (M : CMaps) (c : Id) (tps : List Ty) : Bool :=
  match ctor_sort (progCs P) c with
  | some s0 =>
    match field_types (progCs P) (program_sorts P) s0 (erase_all (subst_types s tps)) c with
    | some fs => !sort_has_equality (program_sorts P) s0 ||
        eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map M.e)
    | none => true
  | none => true

mutual
/-- **The check of the comparisons**: where `type_of` at `s` checks a type that it computes
(`comparing`, `bag_elem_type`, `fo_type`, the equalities of the fields of a constructor), the image
of that type under `σ` passes the check. `PropAssume`, whose check reads the context as it is, isn't
accepted. -/
def cmpF (P : Program) (gt : List Inst) (s : List Param) (M : CMaps) (ctx : List Param) : Expr → Bool
  | .Assume a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Variable _ => true
  | .Let y a1 a2 => cmpF P gt s M ctx a1 && (match type_of P gt s ctx a1 with
    | some t => cmpF P gt s M (.Param y t :: ctx) a2
    | none => true)
  | .Application a0 a1 => cmpF P gt s M ctx a0 && cmpLF P gt s M ctx a1
  | .Lambda a0 a1 =>
    cmpF P gt s M (append_params (zip_params (param_ids a0) (erase_all (subst_types s (param_types a0)))) ctx) a1
  | .Forall _ _ => true
  | .UninterpretedCall _ _ a2 => cmpLF P gt s M ctx a2
  | .Error => true
  | .FunctionInvocation _ _ a2 => cmpLF P gt s M ctx a2
  | .IfExpr a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT c a1 a2 => cmpLF P gt s M ctx a2 && adtOkF P s M c a1
  | .IsConstructor a0 _ => cmpF P gt s M ctx a0
  | .ADTSelector a0 _ => cmpF P gt s M ctx a0
  | .Equals a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpAtF P M (type_of P gt s ctx a0)
  | .And a0 => cmpLF P gt s M ctx a0
  | .Or a0 => cmpLF P gt s M ctx a0
  | .Implies a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Not a0 => cmpF P gt s M ctx a0
  | .StringConcat a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .SubString a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2
  | .StringLength a0 => cmpF P gt s M ctx a0
  | .Plus a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Minus a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .UMinus a0 => cmpF P gt s M ctx a0
  | .Times a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Division a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Remainder a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Modulo a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .LessThan a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .GreaterThan a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .LessEquals a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .GreaterEquals a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVNot a0 => cmpF P gt s M ctx a0
  | .BVAnd a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVOr a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVXor a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVShiftLeft a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVAShiftRight a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVLShiftRight a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .BVNarrowingCast a0 _ => cmpF P gt s M ctx a0
  | .BVWideningCast a0 _ => cmpF P gt s M ctx a0
  | .BVUnsignedToSigned a0 => cmpF P gt s M ctx a0
  | .BVSignedToUnsigned a0 => cmpF P gt s M ctx a0
  | .BVToInt a0 => cmpF P gt s M ctx a0
  | .IntToBV _ _ a2 => cmpF P gt s M ctx a2
  | .FPEquals a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPAdd a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2
  | .FPSub a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2
  | .FPUMinus a0 => cmpF P gt s M ctx a0
  | .FPFMA a0 a1 a2 a3 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2 && cmpF P gt s M ctx a3
  | .FPMul a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2
  | .FPDiv a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2
  | .FPAbs a0 => cmpF P gt s M ctx a0
  | .FPMax a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPMin a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPRound a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .Sqrt a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPCast _ _ a2 a3 => cmpF P gt s M ctx a2 && cmpF P gt s M ctx a3
  | .FPFromBinary _ _ a2 => cmpF P gt s M ctx a2
  | .FPToBV _ _ a2 a3 => cmpF P gt s M ctx a2 && cmpF P gt s M ctx a3
  | .FPToReal a0 => cmpF P gt s M ctx a0
  | .FPLessThan a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPGreaterThan a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPLessEquals a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPGreaterEquals a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .FPIsZero a0 => cmpF P gt s M ctx a0
  | .FPIsInfinite a0 => cmpF P gt s M ctx a0
  | .FPIsNaN a0 => cmpF P gt s M ctx a0
  | .FPIsNegative a0 => cmpF P gt s M ctx a0
  | .FPIsPositive a0 => cmpF P gt s M ctx a0
  | .FPIsNormal a0 => cmpF P gt s M ctx a0
  | .FPIsSubnormal a0 => cmpF P gt s M ctx a0
  | .Tuple a0 => cmpLF P gt s M ctx a0
  | .TupleSelect a0 _ => cmpF P gt s M ctx a0
  | .FiniteSet a0 _ => cmpLF P gt s M ctx a0
  | .SetAdd a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .ElementOfSet a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && setCmpF P M (type_of P gt s ctx a1)
  | .SubsetOf a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && setCmpF P M (type_of P gt s ctx a0)
  | .SetIntersection a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && setCmpF P M (type_of P gt s ctx a0)
  | .SetUnion a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1
  | .SetDifference a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && setCmpF P M (type_of P gt s ctx a0)
  | .FiniteBag a0 a1 => cmpPairsF P gt s M ctx a0 && bag_elem_type P (M.b (subst_type s a1))
  | .BagAdd a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && bagCmpF P M (type_of P gt s ctx a0)
  | .MultiplicityInBag a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && bagCmpF P M (type_of P gt s ctx a1)
  | .BagIntersection a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && bagCmpF P M (type_of P gt s ctx a0)
  | .BagUnion a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && bagCmpF P M (type_of P gt s ctx a0)
  | .BagDifference a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && bagCmpF P M (type_of P gt s ctx a0)
  | .FiniteMap a0 a1 a2 _ =>
    cmpPairsF P gt s M ctx a0 && cmpF P gt s M ctx a1 && comparable_type (progCmp P) (M.c (subst_type s a2))
  | .MapApply a0 a1 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && mapCmpF P M (type_of P gt s ctx a0)
  | .MapUpdated a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2 && mapCmpF P M (type_of P gt s ctx a0)
  | .MapMerge a0 a1 a2 => cmpF P gt s M ctx a0 && cmpF P gt s M ctx a1 && cmpF P gt s M ctx a2 && mapFoF P M (type_of P gt s ctx a1)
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
/-- `cmpE` of each expression. -/
def cmpLF (P : Program) (gt : List Inst) (s : List Param) (M : CMaps) (ctx : List Param) : List Expr → Bool
  | [] => true
  | e :: es => cmpF P gt s M ctx e && cmpLF P gt s M ctx es
/-- `cmpE` of both expressions of each pair. -/
def cmpPairsF (P : Program) (gt : List Inst) (s : List Param) (M : CMaps) (ctx : List Param) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => cmpF P gt s M ctx a && cmpF P gt s M ctx b && cmpPairsF P gt s M ctx es
end

/-! ## From maps of types to a substitution, and back -/

/-- Each check that passes at a map passes at the image under `σ`. -/
structure ChkTo (P : Program) (M : CMaps) (σ : List Param) : Prop where
  cmp : ∀ t, comparable_type (progCmp P) (M.c t) = true → comparable_type (progCmp P) (sty σ t) = true
  bag : ∀ t, bag_elem_type P (M.b t) = true → bag_elem_type P (sty σ t) = true
  fo : ∀ t, fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (M.f t) = true →
    fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (sty σ t) = true
  eqs : ∀ fs : List Ty, eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map M.e) = true →
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ)) = true

/-- Each check that passes at the image under `σ` passes at a map. -/
structure ChkFrom (P : Program) (σ : List Param) (M : CMaps) : Prop where
  cmp : ∀ t, comparable_type (progCmp P) (sty σ t) = true → comparable_type (progCmp P) (M.c t) = true
  bag : ∀ t, bag_elem_type P (sty σ t) = true → bag_elem_type P (M.b t) = true
  fo : ∀ t, fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (sty σ t) = true →
    fo_type (program_sorts P) (fo_sorts (progCs P) (program_sorts P)) (M.f t) = true
  eqs : ∀ fs : List Ty, eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ)) = true →
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map M.e) = true

section
variable {P : Program} {M : CMaps} {σ : List Param}

theorem ChkTo.at (h : ChkTo P M σ) : ∀ {o : Option Ty}, cmpAtF P M o = true → cmpAt P σ o = true
  | none, _ => rfl
  | some t, h1 => h.cmp t h1

theorem ChkTo.set (h : ChkTo P M σ) : ∀ {o : Option Ty}, setCmpF P M o = true → setCmp P σ o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.cmp _ h1

theorem ChkTo.bagC (h : ChkTo P M σ) : ∀ {o : Option Ty}, bagCmpF P M o = true → bagCmp P σ o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.bag _ h1

theorem ChkTo.map (h : ChkTo P M σ) : ∀ {o : Option Ty}, mapCmpF P M o = true → mapCmp P σ o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.cmp _ h1

theorem ChkTo.mapFo (h : ChkTo P M σ) : ∀ {o : Option Ty}, mapFoF P M o = true → mapFo P σ o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.fo _ h1

theorem ChkTo.adt (h : ChkTo P M σ) {s : List Param} {c : Id} {tps : List Ty}
    (h1 : adtOkF P s M c tps = true) : adtOk P s σ c tps = true := by
  unfold adtOkF at h1; unfold adtOk
  cases hc : ctor_sort (progCs P) c with
  | none => rfl
  | some s0 =>
    rw [hc] at h1; simp only at h1 ⊢
    cases hf : field_types (progCs P) (program_sorts P) s0 (erase_all (subst_types s tps)) c with
    | none => rfl
    | some fs =>
      rw [hf] at h1; simp only [Bool.or_eq_true] at h1 ⊢
      exact h1.imp id (h.eqs fs)

theorem ChkFrom.at (h : ChkFrom P σ M) : ∀ {o : Option Ty}, cmpAt P σ o = true → cmpAtF P M o = true
  | none, _ => rfl
  | some t, h1 => h.cmp t h1

theorem ChkFrom.set (h : ChkFrom P σ M) : ∀ {o : Option Ty}, setCmp P σ o = true → setCmpF P M o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.cmp _ h1

theorem ChkFrom.bagC (h : ChkFrom P σ M) : ∀ {o : Option Ty}, bagCmp P σ o = true → bagCmpF P M o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.bag _ h1

theorem ChkFrom.map (h : ChkFrom P σ M) : ∀ {o : Option Ty}, mapCmp P σ o = true → mapCmpF P M o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.cmp _ h1

theorem ChkFrom.mapFo (h : ChkFrom P σ M) : ∀ {o : Option Ty}, mapFo P σ o = true → mapFoF P M o = true
  | none, _ => rfl
  | some t, h1 => by cases t <;> first | rfl | exact h.fo _ h1

theorem ChkFrom.adt (h : ChkFrom P σ M) {s : List Param} {c : Id} {tps : List Ty}
    (h1 : adtOk P s σ c tps = true) : adtOkF P s M c tps = true := by
  unfold adtOk at h1; unfold adtOkF
  cases hc : ctor_sort (progCs P) c with
  | none => rfl
  | some s0 =>
    rw [hc] at h1; simp only at h1 ⊢
    cases hf : field_types (progCs P) (program_sorts P) s0 (erase_all (subst_types s tps)) c with
    | none => rfl
    | some fs =>
      rw [hf] at h1; simp only [Bool.or_eq_true] at h1 ⊢
      exact h1.imp id (h.eqs fs)

end

set_option hygiene false in
/-- The parts of `cmpF` give those of `cmpE`. -/
local macro "cmp_close" : tactic => `(tactic| (
  (try casesm* _ ∧ _)
  (repeat' apply And.intro)
  all_goals first
    | exact cmpF_cmpE hC _ _ (by assumption)
    | exact cmpLF_cmpL hC _ _ (by assumption)
    | exact cmpPairsF_cmpPairs hC _ _ (by assumption)
    | exact hC.at (by assumption)
    | exact hC.set (by assumption)
    | exact hC.bagC (by assumption)
    | exact hC.map (by assumption)
    | exact hC.mapFo (by assumption)
    | exact hC.adt (by assumption)
    | exact hC.bag _ (by assumption)
    | exact hC.cmp _ (by assumption)))

set_option hygiene false in
/-- The parts of `cmpE` give those of `cmpF`. -/
local macro "cmp_close2" : tactic => `(tactic| (
  (try casesm* _ ∧ _)
  (repeat' apply And.intro)
  all_goals first
    | exact cmpE_cmpF hC _ _ (by assumption)
    | exact cmpL_cmpLF hC _ _ (by assumption)
    | exact cmpPairs_cmpPairsF hC _ _ (by assumption)
    | exact hC.at (by assumption)
    | exact hC.set (by assumption)
    | exact hC.bagC (by assumption)
    | exact hC.map (by assumption)
    | exact hC.mapFo (by assumption)
    | exact hC.adt (by assumption)
    | exact hC.bag _ (by assumption)
    | exact hC.cmp _ (by assumption)))

section
variable {P : Program} {gt : List Inst} {s : List Param} {M : CMaps} {σ : List Param}

set_option maxHeartbeats 4000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
mutual
/-- **`cmpF` gives `cmpE`**, where the checks at the maps give those at `σ`. -/
theorem cmpF_cmpE (hC : ChkTo P M σ) : ∀ (e : Expr) (ctx : List Param),
    cmpF P gt s M ctx e = true → cmpE P gt s σ ctx e = true
  | .Assume a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Variable _, _, _ => by simp [cmpE]
  | .Let y a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    refine ⟨cmpF_cmpE hC a1 ctx h.1, ?_⟩
    have h2 := h.2
    cases ht : type_of P gt s ctx a1 with
    | none => rfl
    | some t => simp only [ht] at h2 ⊢; exact cmpF_cmpE hC a2 _ h2
  | .Application a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Lambda a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Forall _ _, _, _ => by simp [cmpE]
  | .UninterpretedCall _ _ a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Error, _, _ => by simp [cmpE]
  | .FunctionInvocation _ _ a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .IfExpr a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .CharLiteral _, _, _ => by simp [cmpE]
  | .BVLiteral _ _ _, _, _ => by simp [cmpE]
  | .IntegerLiteral _, _, _ => by simp [cmpE]
  | .FractionLiteral _ _, _, _ => by simp [cmpE]
  | .FPLiteral _ _ _, _, _ => by simp [cmpE]
  | .BooleanLiteral _, _, _ => by simp [cmpE]
  | .StringLiteral _, _, _ => by simp [cmpE]
  | .UnitLiteral, _, _ => by simp [cmpE]
  | .RoundNearestTiesToEven, _, _ => by simp [cmpE]
  | .RoundNearestTiesToAway, _, _ => by simp [cmpE]
  | .RoundTowardPositive, _, _ => by simp [cmpE]
  | .RoundTowardNegative, _, _ => by simp [cmpE]
  | .RoundTowardZero, _, _ => by simp [cmpE]
  | .ADT c a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .IsConstructor a0 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .ADTSelector a0 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Equals a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .And a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Or a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Implies a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Not a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .StringConcat a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .SubString a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .StringLength a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Plus a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Minus a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .UMinus a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Times a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Division a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Remainder a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Modulo a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .LessThan a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .GreaterThan a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .LessEquals a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .GreaterEquals a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVNot a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVAnd a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVOr a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVXor a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVShiftLeft a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVAShiftRight a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVLShiftRight a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVNarrowingCast a0 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVWideningCast a0 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVUnsignedToSigned a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVSignedToUnsigned a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BVToInt a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .IntToBV _ _ a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPEquals a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPAdd a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPSub a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPUMinus a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPFMA a0 a1 a2 a3, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPMul a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPDiv a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPAbs a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPMax a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPMin a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPRound a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Sqrt a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPCast _ _ a2 a3, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPFromBinary _ _ a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPToBV _ _ a2 a3, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPToReal a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPLessThan a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPGreaterThan a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPLessEquals a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPGreaterEquals a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsZero a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsInfinite a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsNaN a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsNegative a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsPositive a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsNormal a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FPIsSubnormal a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .Tuple a0, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .TupleSelect a0 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FiniteSet a0 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .SetAdd a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .ElementOfSet a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .SubsetOf a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .SetIntersection a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .SetUnion a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .SetDifference a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FiniteBag a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BagAdd a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .MultiplicityInBag a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BagIntersection a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BagUnion a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .BagDifference a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .FiniteMap a0 a1 a2 _, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .MapApply a0 a1, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .MapUpdated a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .MapMerge a0 a1 a2, ctx, h => by
    simp only [cmpF, cmpE, Bool.and_eq_true] at h ⊢
    cmp_close
  | .PropAnd _, _, _ => by simp [cmpE]
  | .PropOr _, _, _ => by simp [cmpE]
  | .PropImplies _ _, _, _ => by simp [cmpE]
  | .PropNot _, _, _ => by simp [cmpE]
  | .PropEquals _ _, _, _ => by simp [cmpE]
  | .PropIf _ _ _, _, _ => by simp [cmpE]
  | .PropAssume _ _, ctx, h => by simp [cmpF] at h
  | .ExtEquals _ _, _, _ => by simp [cmpE]
  | .ExtElementOfSet _ _, _, _ => by simp [cmpE]
  | .ExtSubsetOf _ _, _, _ => by simp [cmpE]
theorem cmpLF_cmpL (hC : ChkTo P M σ) : ∀ (es : List Expr) (ctx : List Param),
    cmpLF P gt s M ctx es = true → cmpL P gt s σ ctx es = true
  | [], _, _ => rfl
  | e :: es, ctx, h => by
    simp only [cmpLF, cmpL, Bool.and_eq_true] at h ⊢
    exact ⟨cmpF_cmpE hC e ctx h.1, cmpLF_cmpL hC es ctx h.2⟩
theorem cmpPairsF_cmpPairs (hC : ChkTo P M σ) : ∀ (es : List ExprPair) (ctx : List Param),
    cmpPairsF P gt s M ctx es = true → cmpPairs P gt s σ ctx es = true
  | [], _, _ => rfl
  | .ExprPair a b :: es, ctx, h => by
    simp only [cmpPairsF, cmpPairs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨cmpF_cmpE hC a ctx h.1.1, cmpF_cmpE hC b ctx h.1.2⟩, cmpPairsF_cmpPairs hC es ctx h.2⟩
end

set_option maxHeartbeats 4000000 in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
mutual
/-- **`cmpE` gives `cmpF`**, where the checks at `σ` give those at the maps. -/
theorem cmpE_cmpF (hC : ChkFrom P σ M) : ∀ (e : Expr) (ctx : List Param),
    cmpE P gt s σ ctx e = true → cmpF P gt s M ctx e = true
  | .Assume a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Variable _, _, _ => by simp [cmpF]
  | .Let y a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    refine ⟨cmpE_cmpF hC a1 ctx h.1, ?_⟩
    have h2 := h.2
    cases ht : type_of P gt s ctx a1 with
    | none => rfl
    | some t => simp only [ht] at h2 ⊢; exact cmpE_cmpF hC a2 _ h2
  | .Application a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Lambda a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Forall _ _, _, _ => by simp [cmpF]
  | .UninterpretedCall _ _ a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Error, _, _ => by simp [cmpF]
  | .FunctionInvocation _ _ a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .IfExpr a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .CharLiteral _, _, _ => by simp [cmpF]
  | .BVLiteral _ _ _, _, _ => by simp [cmpF]
  | .IntegerLiteral _, _, _ => by simp [cmpF]
  | .FractionLiteral _ _, _, _ => by simp [cmpF]
  | .FPLiteral _ _ _, _, _ => by simp [cmpF]
  | .BooleanLiteral _, _, _ => by simp [cmpF]
  | .StringLiteral _, _, _ => by simp [cmpF]
  | .UnitLiteral, _, _ => by simp [cmpF]
  | .RoundNearestTiesToEven, _, _ => by simp [cmpF]
  | .RoundNearestTiesToAway, _, _ => by simp [cmpF]
  | .RoundTowardPositive, _, _ => by simp [cmpF]
  | .RoundTowardNegative, _, _ => by simp [cmpF]
  | .RoundTowardZero, _, _ => by simp [cmpF]
  | .ADT c a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .IsConstructor a0 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .ADTSelector a0 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Equals a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .And a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Or a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Implies a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Not a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .StringConcat a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .SubString a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .StringLength a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Plus a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Minus a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .UMinus a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Times a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Division a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Remainder a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Modulo a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .LessThan a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .GreaterThan a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .LessEquals a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .GreaterEquals a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVNot a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVAnd a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVOr a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVXor a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVShiftLeft a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVAShiftRight a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVLShiftRight a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVNarrowingCast a0 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVWideningCast a0 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVUnsignedToSigned a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVSignedToUnsigned a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BVToInt a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .IntToBV _ _ a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPEquals a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPAdd a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPSub a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPUMinus a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPFMA a0 a1 a2 a3, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPMul a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPDiv a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPAbs a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPMax a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPMin a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPRound a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Sqrt a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPCast _ _ a2 a3, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPFromBinary _ _ a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPToBV _ _ a2 a3, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPToReal a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPLessThan a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPGreaterThan a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPLessEquals a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPGreaterEquals a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsZero a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsInfinite a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsNaN a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsNegative a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsPositive a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsNormal a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FPIsSubnormal a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .Tuple a0, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .TupleSelect a0 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FiniteSet a0 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .SetAdd a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .ElementOfSet a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .SubsetOf a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .SetIntersection a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .SetUnion a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .SetDifference a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FiniteBag a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BagAdd a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .MultiplicityInBag a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BagIntersection a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BagUnion a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .BagDifference a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .FiniteMap a0 a1 a2 _, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .MapApply a0 a1, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .MapUpdated a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .MapMerge a0 a1 a2, ctx, h => by
    simp only [cmpE, cmpF, Bool.and_eq_true] at h ⊢
    cmp_close2
  | .PropAnd _, _, _ => by simp [cmpF]
  | .PropOr _, _, _ => by simp [cmpF]
  | .PropImplies _ _, _, _ => by simp [cmpF]
  | .PropNot _, _, _ => by simp [cmpF]
  | .PropEquals _ _, _, _ => by simp [cmpF]
  | .PropIf _ _ _, _, _ => by simp [cmpF]
  | .PropAssume _ _, ctx, h => by simp [cmpE] at h
  | .ExtEquals _ _, _, _ => by simp [cmpF]
  | .ExtElementOfSet _ _, _, _ => by simp [cmpF]
  | .ExtSubsetOf _ _, _, _ => by simp [cmpF]
theorem cmpL_cmpLF (hC : ChkFrom P σ M) : ∀ (es : List Expr) (ctx : List Param),
    cmpL P gt s σ ctx es = true → cmpLF P gt s M ctx es = true
  | [], _, _ => rfl
  | e :: es, ctx, h => by
    simp only [cmpLF, cmpL, Bool.and_eq_true] at h ⊢
    exact ⟨cmpE_cmpF hC e ctx h.1, cmpL_cmpLF hC es ctx h.2⟩
theorem cmpPairs_cmpPairsF (hC : ChkFrom P σ M) : ∀ (es : List ExprPair) (ctx : List Param),
    cmpPairs P gt s σ ctx es = true → cmpPairsF P gt s M ctx es = true
  | [], _, _ => rfl
  | .ExprPair a b :: es, ctx, h => by
    simp only [cmpPairsF, cmpPairs, Bool.and_eq_true] at h ⊢
    exact ⟨⟨cmpE_cmpF hC a ctx h.1.1, cmpE_cmpF hC b ctx h.1.2⟩, cmpPairs_cmpPairsF hC es ctx h.2⟩
end

end

/-! ## Types without type parameters -/

/-- Keeps the types without type parameters, erased, and maps the others to a type that no check
accepts. -/
def gF (t : Ty) : Ty := if noTP t then erase t else .FunctionType [] .UnitType

theorem gF_cases (σ : List Param) (t : Ty) : gF t = sty σ t ∨ gF t = .FunctionType [] .UnitType := by
  unfold gF
  by_cases h : noTP t = true
  · left; rw [sty_noTP h]; simp [h]
  · right; simp [h]

theorem eq_types_gF {P : Program} (σ : List Param) : ∀ fs : List Ty,
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map gF) = true →
    eq_types (program_sorts P) (eq_sorts (progCs P) (program_sorts P) true) true (fs.map (sty σ)) = true
  | [], _ => rfl
  | t :: fs, h => by
    simp only [List.map_cons, eq_types, Bool.and_eq_true] at h ⊢
    refine ⟨?_, eq_types_gF σ fs h.2⟩
    rcases gF_cases σ t with e | e
    · rw [← e]; exact h.1
    · rw [e] at h; simp [eq_type] at h

/-- **The checks at `gF` give those at every substitution.** -/
theorem chkTo_gF (P : Program) (σ : List Param) : ChkTo P (.uni gF) σ where
  cmp t h := by
    rcases gF_cases σ t with e | e
    · rwa [← e]
    · simp only [CMaps.uni] at h; rw [e] at h; simp [comparable_type] at h
  bag t h := by
    rcases gF_cases σ t with e | e
    · rwa [← e]
    · simp only [CMaps.uni] at h; rw [e] at h; cases P; simp [bag_elem_type, eq_type] at h
  fo t h := by
    rcases gF_cases σ t with e | e
    · rwa [← e]
    · simp only [CMaps.uni] at h; rw [e] at h; simp [fo_type] at h
  eqs := eq_types_gF σ

/-- The comparisons of an expression at `s`, where the checked types have no type parameters. -/
def gcmpE (P : Program) (gt : List Inst) (s ctx : List Param) (e : Expr) : Bool := cmpF P gt s (.uni gF) ctx e

/-- `cmpF` at the bodies of the instances of functions of a table, at their type arguments. -/
def bodiesF (P : Program) (gt : List Inst) (M : CMaps) : Bool :=
  gt.all fun
    | .Instance g us ts _ => match lookup_fun (progFuns P) g with
      | .Ok (.FunDef _ tps ids _ _ body) => cmpF P gt (zip_params tps us) M (zip_params ids ts) body
      | _ => true
    | .Interp .. | .Assumption .. => true

/-- The comparisons of the bodies of the instances of functions of a table, at their type arguments,
where the checked types have no type parameters. -/
def gBodies (P : Program) (gt : List Inst) : Bool := bodiesF P gt (.uni gF)

theorem bodiesF_sound {P : Program} {gt : List Inst} {M : CMaps} {σ : List Param} (hC : ChkTo P M σ)
    (h : bodiesF P gt M = true) : BodiesCmp P gt σ := by
  intro g us ts u hm nm tps ids pts r body hl
  have := List.all_eq_true.1 h _ hm
  simp only [hl] at this
  exact cmpF_cmpE hC _ _ this

theorem gcmpE_sound {P : Program} {gt : List Inst} {s ctx : List Param} {e : Expr}
    (h : gcmpE P gt s ctx e = true) (σ : List Param) : cmpE P gt s σ ctx e = true :=
  cmpF_cmpE (chkTo_gF P σ) e ctx h

theorem gBodies_sound {P : Program} {gt : List Inst} (h : gBodies P gt = true) (σ : List Param) :
    BodiesCmp P gt σ :=
  bodiesF_sound (chkTo_gF P σ) h

end Inox.TypeOfSubst
