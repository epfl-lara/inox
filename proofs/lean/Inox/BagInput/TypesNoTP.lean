/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeOfSubst
public import Inox.EncNoTP
import all Inox.Semantics

@[expose] public section

/-!
# Types of typings without type parameters

In a closed program (`closedCheck`), under a table whose instances of uninterpreted functions mention no
type parameters (`GroundI`), an expression whose annotations mention none (`noTPE`) has a type that
mentions none, in a context of types without type parameters (`type_of_noTP_ty`): the typing at the
image of each substitution is the image of the typing (`type_of_rel_gen`).
-/

namespace Inox.Encoded

open Inox.Semantics

section PMono
variable {p p' : Expr → Bool} {q : Ty → Bool}

theorem pfalse (hp : ∀ e, p' e = true → p e = true) (e : Expr) (h : p e = false) : p' e = false := by
  cases h' : p' e
  · rfl
  · rw [hp e h'] at h; cases h

macro "pm_tac" hp:term "," h:ident : tactic => `(tactic| (
  simp only [anyE, anyL, anyPairs, Bool.or_eq_false_iff, Bool.or_false, and_true] at $h:ident ⊢
  first
  | exact pfalse $hp _ $h
  | exact ⟨pfalse $hp _ ($h).1, by simp_all⟩))

mutual
/-- `anyE` is monotone in the predicate on expressions. -/
theorem anyE_pmono (hp : ∀ e, p' e = true → p e = true) : ∀ e : Expr, anyE p q e = false → anyE p' q e = false
  | .Assume a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Variable _, h => by pm_tac hp, h
  | .Let _ a1 a2, h => by have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .Application a0 a1, h => by have := anyE_pmono hp a0; have := anyL_pmono hp a1; pm_tac hp, h
  | .Lambda a0 a1, h => by have := anyE_pmono hp a1; pm_tac hp, h
  | .Forall a0 a1, h => by have := anyE_pmono hp a1; pm_tac hp, h
  | .UninterpretedCall _ a1 a2, h => by have := anyL_pmono hp a2; pm_tac hp, h
  | .Error, h => by pm_tac hp, h
  | .FunctionInvocation _ a1 a2, h => by have := anyL_pmono hp a2; pm_tac hp, h
  | .IfExpr a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .CharLiteral _, h => by pm_tac hp, h
  | .BVLiteral _ _ _, h => by pm_tac hp, h
  | .IntegerLiteral _, h => by pm_tac hp, h
  | .FractionLiteral _ _, h => by pm_tac hp, h
  | .FPLiteral _ _ _, h => by pm_tac hp, h
  | .BooleanLiteral _, h => by pm_tac hp, h
  | .StringLiteral _, h => by pm_tac hp, h
  | .UnitLiteral, h => by pm_tac hp, h
  | .RoundNearestTiesToEven, h => by pm_tac hp, h
  | .RoundNearestTiesToAway, h => by pm_tac hp, h
  | .RoundTowardPositive, h => by pm_tac hp, h
  | .RoundTowardNegative, h => by pm_tac hp, h
  | .RoundTowardZero, h => by pm_tac hp, h
  | .ADT _ a1 a2, h => by have := anyL_pmono hp a2; pm_tac hp, h
  | .IsConstructor a0 _, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .ADTSelector a0 _, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .Equals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .And a0, h => by have := anyL_pmono hp a0; pm_tac hp, h
  | .Or a0, h => by have := anyL_pmono hp a0; pm_tac hp, h
  | .Implies a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Not a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .StringConcat a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .SubString a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .StringLength a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .Plus a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Minus a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .UMinus a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .Times a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Division a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Remainder a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Modulo a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .LessThan a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .GreaterThan a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .LessEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .GreaterEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVNot a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .BVAnd a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVOr a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVXor a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVShiftLeft a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVAShiftRight a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVLShiftRight a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BVNarrowingCast a0 _, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .BVWideningCast a0 _, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .BVUnsignedToSigned a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .BVSignedToUnsigned a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .BVToInt a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .IntToBV _ _ a2, h => by have := anyE_pmono hp a2; pm_tac hp, h
  | .FPEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPAdd a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .FPSub a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .FPUMinus a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPFMA a0 a1 a2 a3, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; have := anyE_pmono hp a3; pm_tac hp, h
  | .FPMul a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .FPDiv a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .FPAbs a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPMax a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPMin a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPRound a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .Sqrt a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPCast _ _ a2 a3, h => by have := anyE_pmono hp a2; have := anyE_pmono hp a3; pm_tac hp, h
  | .FPFromBinary _ _ a2, h => by have := anyE_pmono hp a2; pm_tac hp, h
  | .FPToBV _ _ a2 a3, h => by have := anyE_pmono hp a2; have := anyE_pmono hp a3; pm_tac hp, h
  | .FPToReal a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPLessThan a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPGreaterThan a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPLessEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPGreaterEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FPIsZero a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPIsInfinite a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPIsNaN a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPIsNegative a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPIsPositive a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPIsNormal a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FPIsSubnormal a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .Tuple a0, h => by have := anyL_pmono hp a0; pm_tac hp, h
  | .TupleSelect a0 _, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .FiniteSet a0 a1, h => by have := anyL_pmono hp a0; pm_tac hp, h
  | .SetAdd a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .ElementOfSet a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .SubsetOf a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .SetIntersection a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .SetUnion a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .SetDifference a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FiniteBag a0 a1, h => by have := anyPairs_pmono hp a0; pm_tac hp, h
  | .BagAdd a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .MultiplicityInBag a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BagIntersection a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BagUnion a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .BagDifference a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .FiniteMap a0 a1 a2 a3, h => by have := anyPairs_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .MapApply a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .MapUpdated a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .MapMerge a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .PropAnd a0, h => by have := anyL_pmono hp a0; pm_tac hp, h
  | .PropOr a0, h => by have := anyL_pmono hp a0; pm_tac hp, h
  | .PropImplies a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .PropNot a0, h => by have := anyE_pmono hp a0; pm_tac hp, h
  | .PropEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .PropIf a0 a1 a2, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; have := anyE_pmono hp a2; pm_tac hp, h
  | .PropAssume a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .ExtEquals a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .ExtElementOfSet a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
  | .ExtSubsetOf a0 a1, h => by have := anyE_pmono hp a0; have := anyE_pmono hp a1; pm_tac hp, h
theorem anyL_pmono (hp : ∀ e, p' e = true → p e = true) : ∀ es : List Expr, anyL p q es = false → anyL p' q es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [anyL, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyE_pmono hp e h.1, anyL_pmono hp es h.2⟩
theorem anyPairs_pmono (hp : ∀ e, p' e = true → p e = true) :
    ∀ es : List ExprPair, anyPairs p q es = false → anyPairs p' q es = false
  | [], _ => rfl
  | .ExprPair a b :: es, h => by
    simp only [anyPairs, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨anyE_pmono hp a h.1.1, anyE_pmono hp b h.1.2⟩, anyPairs_pmono hp es h.2⟩
end

end PMono
set_option linter.unusedSimpArgs false

section Ground
open Inox.TypeOfSubst

/-- The instances of uninterpreted functions of the table `gt` mention no type parameters. -/
def GroundI (gt : List Inst) : Prop :=
  ∀ f us ts u, Inst.Interp f us ts u ∈ gt → (∀ t ∈ us, noTP t = true) ∧ (∀ t ∈ ts, noTP t = true) ∧
    noTP u = true

/-- At a key and at its image, the instances of uninterpreted functions of a table that mention no type
parameters have related types. -/
theorem interpRel_groundI {σ : List Param} {P : Program} {gt gt0 : List Inst} (hi : InterpOk P gt)
    (hg : GroundI gt) (hi0 : InterpOk P gt0) : InterpRel σ gt gt0 := by
  intro f K g0 g1 us ts us0 ts0 u u0 hf hf0
  obtain ⟨us', ts', u', he, hm, hk⟩ := find_interp_spec hf
  simp only [Inst.Interp.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨hus, hts, hu⟩ := hg _ _ _ _ hm
  have hK : K.map (sty σ) = K := by rw [← hk, map_sty_erase_all, map_sty_ground hus]
  rw [hK] at hf0
  obtain ⟨e1, e2⟩ := interp_same hi hi0 hf hf0
  rw [e1, e2, map_sty_ground hts, sty_noTP (σ := σ) hu]
  exact ⟨rfl, rfl⟩

theorem append_types_app : ∀ us vs : List Ty, append_types us vs = us ++ vs
  | [], _ => by simp [append_types]
  | _ :: us, vs => by simp [append_types, append_types_app us vs]

/-- The substitutions of one type parameter by the integers and by the booleans. -/
abbrev sI (x : Id) : List Param := [.Param x .IntegerType]
abbrev sB (x : Id) : List Param := [.Param x .BooleanType]

mutual
/-- **A type whose images under the substitutions of each type parameter by the integers and by the
booleans are the same mentions no type parameter.** -/
theorem noTP_of_sty : ∀ t : Ty, (∀ x, sty (sI x) t = sty (sB x) t) → noTP t = true
  | .TypeParameter y, h => by have := h y; simp [sty, subst_type, ctx_type, erase] at this
  | .TupleType ts, h => by
    simp only [noTP]
    exact noTPs_of_sty ts fun x => by have := h x; simpa [sty, subst_type, erase] using this
  | .ADTType _ ts, h => by
    simp only [noTP]
    exact noTPs_of_sty ts fun x => by have := h x; simpa [sty, subst_type, erase] using this
  | .SetType t, h => by
    simp only [noTP]
    exact noTP_of_sty t fun x => by have := h x; simpa [sty, subst_type, erase] using this
  | .BagType t, h => by
    simp only [noTP]
    exact noTP_of_sty t fun x => by have := h x; simpa [sty, subst_type, erase] using this
  | .RefinementType _ t _, h => by
    simp only [noTP]
    exact noTP_of_sty t fun x => by have := h x; simpa [sty, subst_type, erase] using this
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true]
    exact ⟨noTP_of_sty k fun x => by have := h x; simp [sty, subst_type, erase] at this; exact this.1,
      noTP_of_sty v fun x => by have := h x; simp [sty, subst_type, erase] at this; exact this.2⟩
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true]
    exact ⟨noTPs_of_sty ts fun x => by have := h x; simp [sty, subst_type, erase] at this; exact this.1,
      noTP_of_sty t fun x => by have := h x; simp [sty, subst_type, erase] at this; exact this.2⟩
  | .PiType ps t, h => by
    simp only [noTP, Bool.and_eq_true]
    exact ⟨noTPPs_of_sty ps fun x => by have := h x; simp [sty, subst_type, erase] at this; exact this.1,
      noTP_of_sty t fun x => by have := h x; simp [sty, subst_type, erase] at this; exact this.2⟩
  | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true]
    have key : ∀ x, erase_all (subst_params (sI x) ps) = erase_all (subst_params (sB x) ps) ∧
        sty (sI x) t = sty (sB x) t := fun x => by
      have := h x
      simp only [sty, subst_type, erase, Ty.TupleType.injEq, append_types_app, Inox.BagInput.erase_all_eq_map_erase,
        List.map_append, List.map_cons, List.map_nil] at this
      have := List.append_inj' this rfl
      simp only [List.cons.injEq, and_true] at this
      exact ⟨by simpa [Inox.BagInput.erase_all_eq_map_erase] using this.1, this.2⟩
    exact ⟨noTPPs_of_sty ps fun x => (key x).1, noTP_of_sty t fun x => (key x).2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem noTPs_of_sty : ∀ ts : List Ty, (∀ x, erase_all (subst_types (sI x) ts) = erase_all (subst_types (sB x) ts)) →
    noTPs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true]
    exact ⟨noTP_of_sty t fun x => by have := h x; simp [subst_types, erase_all] at this; exact this.1,
      noTPs_of_sty ts fun x => by have := h x; simp [subst_types, erase_all] at this; exact this.2⟩
theorem noTPPs_of_sty : ∀ ps : List Param,
    (∀ x, erase_all (subst_params (sI x) ps) = erase_all (subst_params (sB x) ps)) → noTPPs ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true]
    exact ⟨noTP_of_sty t fun x => by have := h x; simp [subst_params, erase_all] at this; exact this.1,
      noTPPs_of_sty ps fun x => by have := h x; simp [subst_params, erase_all] at this; exact this.2⟩
end

theorem ctx_type_noTP : ∀ {ctx : List Param}, noTPPs ctx = true → ∀ {x : Id} {t : Ty}, ctx_type ctx x = some t →
    noTP t = true
  | [], _, _, _, h => by simp [ctx_type] at h
  | .Param y u :: ctx, hc, x, t, h => by
    simp only [noTPPs, Bool.and_eq_true] at hc
    simp only [ctx_type] at h
    split at h
    · cases h; exact hc.1
    · exact ctx_type_noTP hc.2 h

/-- An annotation without type parameters is the same at the image of every substitution. -/
theorem annQ_noTP (σ s : List Param) {t : Ty} (h : noTP t = true) : annQ σ s s t = false := by
  simp only [annQ, Bool.not_eq_false', decide_eq_true_eq]
  rw [sty_noTP (σ := s) h, subst_type_noTP s [] t h, Inox.BagInput.subst_nil, sty_erase, sty_noTP (σ := σ) h]

/-- **The type of an expression without type parameters mentions none**, in a closed program, under a table
whose instances of uninterpreted functions mention none, in a context of types without type parameters. -/
theorem type_of_noTP_ty {P : Program} {gt : List Inst} (s : List Param) (hs : SigOk P gt) (ha : Arity P gt)
    (hcl : closedCheck P = true) (hi : InterpOk P gt) (hg : GroundI gt) {ctx : List Param} {e : Expr} {T : Ty}
    (hc : noTPPs ctx = true) (he : anyE isAsmE (fun t => !noTP t) e = false)
    (h : type_of P gt s ctx e = some T) : noTP T = true := by
  have he' : anyE (fun _ => false) (fun t => !noTP t) e = false := anyE_pmono (fun _ h => by cases h) e he
  have key : ∀ σ, T = sty σ T := fun σ => by
    have hann : anyE (fun _ => false) (annQ σ s s) e = false :=
      anyE_mono (fun t ht => by
        cases hn : noTP t
        · rfl
        · rw [annQ_noTP σ s hn] at ht; cases ht) e he'
    have hctx : CtxRel σ ctx ctx := fun x => by
      cases hx : ctx_type ctx x with
      | none => rfl
      | some t => simp [sty_noTP (σ := σ) (ctx_type_noTP hc hx)]
    exact (type_of_rel_gen hs ha hs hcl (interpRel_groundI hi hg hi) hann hctx h h).1
  exact noTP_of_sty T fun x => by rw [← key, ← key]

end Ground

end Inox.Encoded
