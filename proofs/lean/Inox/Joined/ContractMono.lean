/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ContractDefs
public import Inox.Joined.DeepDefs
public import Inox.Joined.LamInstances
public import Inox.Joined.LamsPure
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
# The checks of the contracts inside a type, with more instances

`ctOk` and `deepOk` type check the predicates of a type with the instances of the functions that they
call. They accept a type with any list that has the same instances (`ctOk_mono`, `deepOk_mono`). So a
checker may read the calls of uninterpreted functions in contracts at the types that the input declares
(`ctOk_tyGtU`, `deepOk_tyGtU`).
-/

namespace Inox.Joined
open Inox.Semantics

variable {cs : List Constructor} {ss : List ADTSort}
  {GT GT' : List (Callee × List Ty × List Ty × Ty)}

theorem predCheck_mono (hA : InstAgree GT GT') {Γ : List (Id × Ty)} {p : Expr}
    (h : predCheck cs ss GT Γ p = true) : predCheck cs ss GT' Γ p = true := by
  unfold predCheck at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨?_, h.2⟩
  replace h := h.1
  split at h
  · next hT =>
    simp only [Bool.true_and] at h
    rw [tcE_mono hA _ _ _ hT]
    exact lamsPure_mono (P := .Program [] cs ss [] .NoFunctionEquality .PartialFunctions) hA hT h
  · cases h

mutual
theorem envCheck_mono (hA : InstAgree GT GT') : ∀ (T : Ty) {Γ : List (Id × Ty)},
    envCheck cs ss GT Γ T = true → envCheck cs ss GT' Γ T = true
  | .RefinementType x B p, Γ, h => by
    simp only [envCheck, Bool.and_eq_true] at h ⊢
    exact ⟨⟨envCheck_mono hA B h.1.1, predCheck_mono hA h.1.2⟩, h.2⟩
  | .TupleType Ts, Γ, h => by
    simp only [envCheck] at h ⊢
    exact envChecks_mono hA Ts h
  | .SigmaType ps U, Γ, h => by
    simp only [envCheck, Bool.and_eq_true] at h ⊢
    exact ⟨envCheckP_mono hA ps h.1, envCheck_mono hA U h.2⟩
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h
  | .FunctionType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h | .PiType _ _, _, h => by
    simpa only [envCheck] using h
theorem envChecks_mono (hA : InstAgree GT GT') : ∀ (Ts : List Ty) {Γ : List (Id × Ty)},
    envChecks cs ss GT Γ Ts = true → envChecks cs ss GT' Γ Ts = true
  | [], _, _ => by simp only [envChecks]
  | T :: Ts, _, h => by
    simp only [envChecks, Bool.and_eq_true] at h ⊢
    exact ⟨envCheck_mono hA T h.1, envChecks_mono hA Ts h.2⟩
theorem envCheckP_mono (hA : InstAgree GT GT') : ∀ (ps : List Param) {Γ : List (Id × Ty)},
    envCheckP cs ss GT Γ ps = true → envCheckP cs ss GT' Γ ps = true
  | [], _, _ => by simp only [envCheckP]
  | .Param x T :: ps, _, h => by
    simp only [envCheckP, Bool.and_eq_true] at h ⊢
    exact ⟨⟨envCheck_mono hA T h.1.1, h.1.2⟩, envCheckP_mono hA ps h.2⟩
end

mutual
theorem ctCheck_mono (hA : InstAgree GT GT') {total nf opn : Bool} : ∀ (T : Ty) {er both same : Bool}
    {Γ : List (Id × Ty)}, ctCheck cs ss GT total nf er opn both same Γ T = true →
      ctCheck cs ss GT' total nf er opn both same Γ T = true
  | .RefinementType x B p, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ctCheck_mono hA B h.1.1, predCheck_mono hA h.1.2⟩, h.2⟩
  | .TupleType Ts, _, _, _, _, h => by
    simp only [ctCheck] at h ⊢
    exact ctChecks_mono hA Ts h
  | .FunctionType As U, _, _, _, _, h => by
    simp only [ctCheck, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨⟨⟨⟨⟨h1, h2.imp id fun h => ⟨h.1, envChecks_mono hA As h.2⟩⟩, h3⟩, h4⟩, h5⟩,
      ctCheck_mono hA U h6⟩
  | .PiType ps U, _, _, _, _, h => by
    simp only [ctCheck, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    refine h.imp id fun h => ?_
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨⟨⟨⟨⟨h1, h2.imp id fun h => ⟨h.1, envCheckP_mono hA ps h.2⟩⟩, h3⟩, h4⟩, h5⟩,
      ctCheck_mono hA U h6⟩
  | .SigmaType ps U, _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true] at h ⊢
    exact ⟨ctCheckP_mono hA ps h.1, ctCheck_mono hA U h.2⟩
  | .IntegerType, _, _, _, _, h | .BooleanType, _, _, _, _, h | .UnitType, _, _, _, _, h
  | .CharType, _, _, _, _, h | .RealType, _, _, _, _, h | .StringType, _, _, _, _, h
  | .BVType _ _, _, _, _, _, h | .FPType _ _, _, _, _, _, h | .RoundingModeType, _, _, _, _, h
  | .TypeParameter _, _, _, _, _, h | .SetType _, _, _, _, _, h | .BagType _, _, _, _, _, h
  | .MapType _ _, _, _, _, _, h | .ADTType _ _, _, _, _, _, h | .PropType, _, _, _, _, h => by
    simpa only [ctCheck] using h
theorem ctChecks_mono (hA : InstAgree GT GT') {total nf opn : Bool} : ∀ (Ts : List Ty)
    {er both same : Bool} {Γ : List (Id × Ty)}, ctChecks cs ss GT total nf er opn both same Γ Ts = true →
      ctChecks cs ss GT' total nf er opn both same Γ Ts = true
  | [], _, _, _, _, _ => by simp only [ctChecks]
  | T :: Ts, _, _, _, _, h => by
    simp only [ctChecks, Bool.and_eq_true] at h ⊢
    exact ⟨ctCheck_mono hA T h.1, ctChecks_mono hA Ts h.2⟩
theorem ctCheckP_mono (hA : InstAgree GT GT') {total nf opn : Bool} : ∀ (ps : List Param)
    {er both same : Bool} {Γ : List (Id × Ty)}, ctCheckP cs ss GT total nf er opn both same Γ ps = true →
      ctCheckP cs ss GT' total nf er opn both same Γ ps = true
  | [], _, _, _, _, _ => by simp only [ctCheckP]
  | .Param x T :: ps, _, _, _, _, h => by
    simp only [ctCheckP, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ctCheck_mono hA T h.1.1, h.1.2⟩, ctCheckP_mono hA ps h.2⟩
end

/-- `ctOk` accepts a type with any list of instances that has those of `GT`. -/
theorem ctOk_mono (hA : InstAgree GT GT') {total nf opn : Bool} {T : Ty}
    (h : ctOk cs ss GT total nf opn T = true) : ctOk cs ss GT' total nf opn T = true :=
  ctCheck_mono hA T h

mutual
/-- `deepOk` accepts a type with any list of instances that has those of `GT`. -/
theorem deepOk_mono (hA : InstAgree GT GT') {total nf opn : Bool} : ∀ (T : Ty),
    deepOk cs ss GT total nf opn T = true → deepOk cs ss GT' total nf opn T = true
  | .RefinementType x B p, h => by
    simp only [deepOk, Bool.and_eq_true] at h ⊢
    exact ⟨deepOk_mono hA B h.1, predCheck_mono hA h.2⟩
  | .TupleType Ts, h => by
    simp only [deepOk] at h ⊢
    exact deepOks_mono hA Ts h
  | .SetType A, h => by
    simp only [deepOk] at h ⊢
    exact deepOk_mono hA A h
  | .MapType A B, h => by
    simp only [deepOk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, deepOk_mono hA B h.2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by
    simp only [deepOk] at h ⊢
    exact ctOk_mono hA h
theorem deepOks_mono (hA : InstAgree GT GT') {total nf opn : Bool} : ∀ (Ts : List Ty),
    deepOks cs ss GT total nf opn Ts = true → deepOks cs ss GT' total nf opn Ts = true
  | [], _ => by simp only [deepOks]
  | T :: Ts, h => by
    simp only [deepOks, Bool.and_eq_true] at h ⊢
    exact ⟨deepOk_mono hA T h.1, deepOks_mono hA Ts h.2⟩
end

/-- The instances of a type that calls uninterpreted functions, at the types that the input declares,
whichever the classes go by. -/
def tyGtU (R : InputRead) (T : Ty) : List Inst := lamGtU R (.And (tyPreds T))

theorem ctOk_tyGtU {R : InputRead} (hX : InstsExt R) {T0 T : Ty} {total nf opn : Bool}
    (h : ctOk cs ss (instL (tyGtU R T0)) total nf opn T = true) :
    ∃ gt, instances_ok R.program gt gt = true ∧ ctOk cs ss (instL gt) total nf opn T = true := by
  obtain ⟨gt, h1, h2, -⟩ := hX _ (lamGtU_ok R _)
  exact ⟨gt, h1, ctOk_mono h2 h⟩

theorem deepOk_tyGtU {R : InputRead} (hX : InstsExt R) {T0 T : Ty} {total nf opn : Bool}
    (h : deepOk cs ss (instL (tyGtU R T0)) total nf opn T = true) :
    ∃ gt, instances_ok R.program gt gt = true ∧ deepOk cs ss (instL gt) total nf opn T = true := by
  obtain ⟨gt, h1, h2, -⟩ := hX _ (lamGtU_ok R _)
  exact ⟨gt, h1, deepOk_mono h2 _ h⟩

end Inox.Joined
