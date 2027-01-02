/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NestedGuards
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
# Checking the contracts inside a type

`ctOk` is a check of the types whose contracts say the same of all values of one class at the
erased type (`ctOk_sound`): the premise `CtOk` of `has_type_csame`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

theorem isErased_eq {T : Ty} (h : isErased T = true) : erase T = T :=
  ((ebeq_iff_r (erase_erase T)).mp h).symm

theorem isErased_all : ∀ {Ts : List Ty}, Ts.all isErased = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [erase_all, isErased_eq h.1, isErased_all h.2]

mutual
theorem domCheck_sound {total : Bool} : ∀ {T : Ty}, domCheck total T = true → domOk total T
  | .RefinementType _ B _, h => by
    simp only [domCheck] at h; simp only [domOk]; exact domCheck_sound h
  | .TupleType Ts, h => by
    simp only [domCheck] at h; simp only [domOk]; exact domChecks_sound h
  | .FunctionType As _, h => by
    simp only [domCheck, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [domOk]
    exact fun ht => isErased_all (h.resolve_left (by simp [ht]))
  | .PiType _ _, h => by simpa only [domCheck, domOk, Bool.not_eq_true'] using h
  | .SigmaType ps U, h => by
    simp only [domCheck, Bool.and_eq_true] at h
    simp only [domOk]
    exact ⟨domCheckP_sound h.1, domCheck_sound h.2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp only [domCheck] at h; simp only [domOk]; exact isErased_eq h
theorem domChecks_sound {total : Bool} : ∀ {Ts : List Ty}, domChecks total Ts = true →
    domOks total Ts
  | [], _ => by simp only [domOks]
  | T :: Ts, h => by
    simp only [domChecks, Bool.and_eq_true] at h
    simp only [domOks]
    exact ⟨domCheck_sound h.1, domChecks_sound h.2⟩
theorem domCheckP_sound {total : Bool} : ∀ {ps : List Param}, domCheckP total ps = true →
    domOkP total ps
  | [], _ => by simp only [domOkP]
  | .Param _ T :: ps, h => by
    simp only [domCheckP, Bool.and_eq_true] at h
    simp only [domOkP]
    exact ⟨domCheck_sound h.1, domCheckP_sound h.2⟩
end

mutual
theorem freeFnTy_sound {total : Bool} : ∀ {T : Ty}, freeFnTy total T = true → FreeTy total T
  | .RefinementType _ _ _, h => by simp only [freeFnTy, Bool.false_eq_true] at h
  | .TupleType Ts, h => by
    simp only [freeFnTy] at h; simp only [FreeTy]; exact freeFnTys_sound h
  | .FunctionType As U, h => by
    simp only [freeFnTy, Bool.and_eq_true] at h
    simp only [FreeTy]; exact ⟨domChecks_sound h.1, freeFnTy_sound h.2⟩
  | .PiType ps U, h => by
    simp only [freeFnTy, Bool.and_eq_true] at h
    simp only [FreeTy]; exact ⟨domCheckP_sound h.1, freeFnTy_sound h.2⟩
  | .SigmaType ps U, h => by
    simp only [freeFnTy, Bool.and_eq_true] at h
    simp only [FreeTy]; exact ⟨freeFnTyP_sound h.1, freeFnTy_sound h.2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp only [freeFnTy] at h; simp only [FreeTy]; exact isErased_eq h
theorem freeFnTys_sound {total : Bool} : ∀ {Ts : List Ty}, freeFnTys total Ts = true →
    FreeTys total Ts
  | [], _ => by simp only [FreeTys]
  | T :: Ts, h => by
    simp only [freeFnTys, Bool.and_eq_true] at h
    simp only [FreeTys]; exact ⟨freeFnTy_sound h.1, freeFnTys_sound h.2⟩
theorem freeFnTyP_sound {total : Bool} : ∀ {ps : List Param}, freeFnTyP total ps = true →
    FreeTyP total ps
  | [], _ => by simp only [FreeTyP]
  | .Param _ T :: ps, h => by
    simp only [freeFnTyP, Bool.and_eq_true] at h
    simp only [FreeTyP]; exact ⟨freeFnTy_sound h.1, freeFnTyP_sound h.2⟩
end

/-- **An argument of a type whose contracts are all in parameters needs no guard**: a value of the
erased type is of the type, with total and with partial functions, in every environment. -/
theorem typed_of_freeFnTy {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty}
    (hT : freeFnTy (totalFns P) T = true) {vars : List Binding} {v : Value}
    (hv : O.has_type P (.Env [] vars) v (erase T) = true) :
    O.has_type P (.Env [] vars) v T = true :=
  typed_of_free hO hTW T (freeFnTy_sound hT) hv

theorem predCheck_sound {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {Γ : List (Id × Ty)} {p : Expr}
    (h : predCheck cs ss GT Γ p = true) :
    tcE cs ss GT [] Γ p = some .BooleanType ∧ lamsPure cs ss GT [] Γ p = true ∧
      ∀ z, occurs_free z p = true → (ibVarTy Γ z).isSome = true := by
  unfold predCheck at h
  obtain ⟨h, hfv⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, hp⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · exact ⟨by assumption, hp, fun z hz => List.all_eq_true.mp hfv z (fvE_sound p hz)⟩
  · cases h

section Sound
variable {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}

mutual
theorem envCheck_sound : ∀ {T : Ty} {Γ : List (Id × Ty)},
    envCheck (pCs P) (pSs P) GT Γ T = true → PredEnvOk P GT Γ T
  | .RefinementType _ B _, Γ, h => by
    simp only [envCheck, Bool.and_eq_true] at h
    simp only [PredEnvOk]
    exact ⟨envCheck_sound h.1.1, predCheck_sound h.1.2, h.2⟩
  | .TupleType Ts, Γ, h => by
    simp only [envCheck] at h; simp only [PredEnvOk]; exact envChecks_sound h
  | .SigmaType ps U, Γ, h => by
    simp only [envCheck, Bool.and_eq_true] at h
    simp only [PredEnvOk]
    exact ⟨envCheckP_sound h.1, envCheck_sound h.2⟩
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h | .FunctionType _ _, _, h
  | .PiType _ _, _, h => by
    simp only [envCheck] at h; simp only [PredEnvOk]; exact isErased_eq h
theorem envChecks_sound : ∀ {Ts : List Ty} {Γ : List (Id × Ty)},
    envChecks (pCs P) (pSs P) GT Γ Ts = true → PredEnvOks P GT Γ Ts
  | [], _, _ => by simp only [PredEnvOks]
  | T :: Ts, _, h => by
    simp only [envChecks, Bool.and_eq_true] at h
    simp only [PredEnvOks]
    exact ⟨envCheck_sound h.1, envChecks_sound h.2⟩
theorem envCheckP_sound : ∀ {ps : List Param} {Γ : List (Id × Ty)},
    envCheckP (pCs P) (pSs P) GT Γ ps = true → PredEnvOkP P GT Γ ps
  | [], _, _ => by simp only [PredEnvOkP]
  | .Param _ T :: ps, _, h => by
    simp only [envCheckP, Bool.and_eq_true] at h
    simp only [PredEnvOkP]
    exact ⟨envCheck_sound h.1.1, h.1.2, envCheckP_sound h.2⟩
end

theorem rawResCheck_sound {As : List Ty} {U : Ty} (h : rawResCheck (pCs P) (pSs P) As U = true) :
    RawRes P As U := by
  simp only [rawResCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  exact ⟨h.1, h.2.imp_left fun h => ⟨isErased_all h.1, h.2⟩⟩

mutual
theorem ctCheck_sound : ∀ {T : Ty} {nf er opn both same : Bool} {Γ : List (Id × Ty)},
    ctCheck (pCs P) (pSs P) GT (totalFns P) nf er opn both same Γ T = true →
      CtOk P GT (nf = true) er opn both same Γ T
  | .RefinementType _ B _, _, _, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]
    exact ⟨ctCheck_sound h.1.1, predCheck_sound h.1.2, h.2⟩
  | .TupleType Ts, _, _, _, _, _, _, h => by
    simp only [ctCheck] at h; simp only [CtOk]; exact ctChecks_sound h
  | .FunctionType As U, _, er, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]
    refine h.imp (fun h => ⟨h.1, freeFnTy_sound h.2⟩) fun h =>
      ⟨h.1.1.1.1.1, h.1.1.1.1.2.imp_right fun h => ⟨h.1, envChecks_sound h.2⟩, h.1.1.1.2,
        h.1.1.2.imp_right (And.imp_right rawResCheck_sound), _, fun he => ?_, fun he => ?_, ctCheck_sound h.2⟩
    · rw [Bool.and_eq_true] at he; exact ⟨he.1, domChecks_sound he.2⟩
    · exact h.1.2.resolve_left fun h' => by simp [h'.1, h'.2] at he
  | .PiType ps U, _, er, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]
    refine h.imp (fun h => ⟨h.1, freeFnTy_sound h.2⟩) fun h =>
      ⟨h.1.1.1.1.1, h.1.1.1.1.2.imp_right fun h => ⟨h.1, envCheckP_sound h.2⟩, h.1.1.1.2,
        h.1.1.2.imp_right (And.imp_right rawResCheck_sound), _, fun he => ?_, fun he => ?_, ctCheck_sound h.2⟩
    · rw [Bool.and_eq_true] at he; exact ⟨he.1, domCheckP_sound he.2⟩
    · exact h.1.2.resolve_left fun h' => by simp [h'.1, h'.2] at he
  | .SigmaType ps U, _, _, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true] at h
    simp only [CtOk]
    exact ⟨ctCheckP_sound h.1, ctCheck_sound h.2⟩
  | .IntegerType, _, _, _, _, _, _, h | .BooleanType, _, _, _, _, _, _, h
  | .UnitType, _, _, _, _, _, _, h | .CharType, _, _, _, _, _, _, h | .RealType, _, _, _, _, _, _, h
  | .StringType, _, _, _, _, _, _, h | .BVType _ _, _, _, _, _, _, _, h
  | .FPType _ _, _, _, _, _, _, _, h | .RoundingModeType, _, _, _, _, _, _, h
  | .TypeParameter _, _, _, _, _, _, _, h | .SetType _, _, _, _, _, _, _, h
  | .BagType _, _, _, _, _, _, _, h | .MapType _ _, _, _, _, _, _, _, h
  | .ADTType _ _, _, _, _, _, _, _, h | .PropType, _, _, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]; exact ⟨isErased_eq h.1, h.2⟩
theorem ctChecks_sound : ∀ {Ts : List Ty} {nf er opn both same : Bool} {Γ : List (Id × Ty)},
    ctChecks (pCs P) (pSs P) GT (totalFns P) nf er opn both same Γ Ts = true →
      CtOks P GT (nf = true) er opn both same Γ Ts
  | [], _, _, _, _, _, _, _ => by simp only [CtOks]
  | T :: Ts, _, _, _, _, _, _, h => by
    simp only [ctChecks, Bool.and_eq_true] at h
    simp only [CtOks]
    exact ⟨ctCheck_sound h.1, ctChecks_sound h.2⟩
theorem ctCheckP_sound : ∀ {ps : List Param} {nf er opn both same : Bool} {Γ : List (Id × Ty)},
    ctCheckP (pCs P) (pSs P) GT (totalFns P) nf er opn both same Γ ps = true →
      CtOkP P GT (nf = true) er opn both same Γ ps
  | [], _, _, _, _, _, _, _ => by simp only [CtOkP]
  | .Param _ T :: ps, _, _, _, _, _, _, h => by
    simp only [ctCheckP, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOkP]
    exact ⟨ctCheck_sound h.1.1, h.1.2, ctCheckP_sound h.2⟩
end

theorem ctOk_sound {nf opn : Bool} {T : Ty}
    (h : ctOk (pCs P) (pSs P) GT (totalFns P) nf opn T = true) :
    CtOk P GT (nf = true) true opn true true [] T := ctCheck_sound h
end Sound

end Inox.Joined
