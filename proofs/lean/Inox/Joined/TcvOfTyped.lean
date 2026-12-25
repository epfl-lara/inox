/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Admissible
public import Inox.Joined.ElemTyped
public import Inox.Joined.ScopedTyping
public import Inox.PrimsDistinct
public import Inox.TypingClass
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
# The values that Inox gives a type are values of type-checked closures

A value that Inox types, by the definition of `has_type` with any answers that agree with
determination, is a value of type-checked closures (`tcv_of_parts`), at the types of a class that the
parts of values keep (`PartTypes`). `HasTyOk` are these types: all without propositions outside of
function types, of valid bit-vectors and floating-point numbers, and with data types of the arity of
their sorts, where the fields of the constructors are of such types and the data types with an equality
of their own have its typing (`hasTy_parts`). `tcvTy` are
those types where the fields of other sorts don't matter (`tcvTy_parts`), and `tcvTyC false` those of
them whose values keep no sets, bags or maps outside of functions.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
theorem bagTy_erase (ss : List ADTSort) : ∀ T : Ty, bagTy ss (erase T) = bagTy ss T
  | .TupleType Ts => by simp only [erase, bagTy]; exact bagTys_erase ss Ts
  | .SetType T | .BagType T => by simp only [erase, bagTy]; exact bagTy_erase ss T
  | .MapType K V => by simp only [erase, bagTy, bagTy_erase ss K, bagTy_erase ss V]
  | .RefinementType _ T _ => by simp only [erase, bagTy]; exact bagTy_erase ss T
  | .ADTType s Ts => by simp only [erase, bagTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .FunctionType _ _
  | .PiType _ _ | .PropType => by simp only [erase, bagTy]
  | .SigmaType ps U => by
    simp only [erase, bagTy, bagPs_erase, bagTys, bagTy_erase ss U, Bool.and_true]
theorem bagTys_erase (ss : List ADTSort) : ∀ Ts : List Ty, bagTys ss (erase_all Ts) = bagTys ss Ts
  | [] => by simp only [erase_all]
  | T :: Ts => by simp only [erase_all, bagTys, bagTy_erase ss T, bagTys_erase ss Ts]
theorem bagPs_erase (ss : List ADTSort) : ∀ (ps : List Param) (Us : List Ty),
    bagTys ss (append_types (erase_params ps) Us) = (bagPs ss ps && bagTys ss Us)
  | [], Us => by simp only [erase_params, append_types, bagPs, Bool.true_and]
  | .Param _ T :: ps, Us => by
    simp only [erase_params, append_types, bagTys, bagPs, bagTy_erase ss T, bagPs_erase ss ps Us,
      Bool.and_assoc]
end

mutual
/-- A type of `bagTy` has an equality, whatever its type parameters are bound to. -/
theorem eqTy_of_bagTy {ss : List ADTSort} (E : List Id) (tenv : List TypeBinding) : ∀ {T : Ty},
    bagTy ss T = true → eqTy ss E true (erase (Intended.resolveT tenv T)) = true
  | .TupleType Ts, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy]; exact eqTys_of_bagTys E tenv h
  | .SetType T, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy, Bool.true_and]; exact eqTy_of_bagTy E tenv h
  | .BagType T, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy]; exact eqTy_of_bagTy E tenv h
  | .MapType K V, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    rw [Intended.resolveT]
    simp only [erase, eqTy, Bool.true_and, eqTy_of_bagTy E tenv h.1, eqTy_of_bagTy E tenv h.2]
  | .RefinementType _ T _, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase]; exact eqTy_of_bagTy E tenv h
  | .ADTType s Ts, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy, h, Bool.true_and, Bool.true_or]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    unfold Intended.resolveT; simp only [erase, eqTy]
  | .SigmaType ps U, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    rw [Intended.resolveT]; simp only [erase, eqTy]
    exact eqTys_of_bagPs E tenv h.1 (by
      simp only [eqTys, eqTy_of_bagTy E tenv h.2, Bool.true_and])
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h
  | .PropType, h => by simp only [bagTy, Bool.false_eq_true] at h
theorem eqTys_of_bagTys {ss : List ADTSort} (E : List Id) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, bagTys ss Ts = true →
      eqTys ss E true (erase_all (Intended.resolveA tenv Ts)) = true
  | [], _ => by rw [Intended.resolveA]; simp only [erase_all, eqTys]
  | T :: Ts, h => by
    simp only [bagTys, Bool.and_eq_true] at h
    rw [Intended.resolveA]
    simp only [erase_all, eqTys, eqTy_of_bagTy E tenv h.1, eqTys_of_bagTys E tenv h.2, Bool.true_and]
theorem eqTys_of_bagPs {ss : List ADTSort} (E : List Id) (tenv : List TypeBinding) :
    ∀ {ps : List Param} {Us : List Ty}, bagPs ss ps = true → eqTys ss E true Us = true →
      eqTys ss E true (append_types (erase_params (Intended.resolveP tenv ps)) Us) = true
  | [], _, _, h => by rw [Intended.resolveP]; simpa only [erase_params, append_types] using h
  | .Param _ T :: ps, _, h, hU => by
    simp only [bagPs, Bool.and_eq_true] at h
    rw [Intended.resolveP]
    simp only [erase_params, append_types, eqTys, eqTy_of_bagTy E tenv h.1,
      eqTys_of_bagPs E tenv h.2 hU, Bool.true_and]
end

mutual
/-- `bagTy` types have no type parameters: they stay such where type parameters are bound. -/
theorem bagTy_tsubst {ss : List ADTSort} (σ : Id → Option Ty) : ∀ T, bagTy ss T = true →
    bagTy ss (Inox.Local.tsubst σ T) = true
  | .TupleType Ts, h => by
    simp only [bagTy] at h; simp only [Inox.Local.tsubst, bagTy]; exact bagTys_tsubsts σ Ts h
  | .SetType T, h | .BagType T, h => by
    simp only [bagTy] at h; simp only [Inox.Local.tsubst, bagTy]; exact bagTy_tsubst σ T h
  | .MapType K V, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, bagTy, Bool.and_eq_true]
    exact ⟨bagTy_tsubst σ K h.1, bagTy_tsubst σ V h.2⟩
  | .ADTType _ _, h => by simp only [bagTy] at h; simp only [Inox.Local.tsubst, bagTy]; exact h
  | .RefinementType _ _ _, h | .SigmaType _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by
    simp only [bagTy, Bool.false_eq_true] at h
/-- `bagTy_tsubst` of each type. -/
theorem bagTys_tsubsts {ss : List ADTSort} (σ : Id → Option Ty) : ∀ Ts, bagTys ss Ts = true →
    bagTys ss (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [bagTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, bagTys, Bool.and_eq_true]
    exact ⟨bagTy_tsubst σ T h.1, bagTys_tsubsts σ Ts h.2⟩
end

mutual
theorem bagTy_resolve {ss : List ADTSort} (tys : List TypeBinding) : ∀ {T}, bagTy ss T = true →
    bagTy ss (Intended.resolveT tys T) = true
  | .TupleType Ts, h => by
    simp only [bagTy] at h; simp only [Intended.resolveT, bagTy]; exact bagTys_resolve tys h
  | .SetType T, h | .BagType T, h | .RefinementType _ T _, h => by
    simp only [bagTy] at h; simp only [Intended.resolveT, bagTy]; exact bagTy_resolve tys h
  | .MapType K V, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    simp only [Intended.resolveT, bagTy, Bool.and_eq_true]
    exact ⟨bagTy_resolve tys h.1, bagTy_resolve tys h.2⟩
  | .ADTType _ _, h => by simp only [bagTy] at h; simp only [Intended.resolveT, bagTy]; exact h
  | .SigmaType ps U, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    simp only [Intended.resolveT, bagTy, Bool.and_eq_true]
    exact ⟨bagPs_resolve tys h.1, bagTy_resolve tys h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp only [Intended.resolveT, bagTy]
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by
    simp only [bagTy, Bool.false_eq_true] at h
theorem bagTys_resolve {ss : List ADTSort} (tys : List TypeBinding) : ∀ {Ts}, bagTys ss Ts = true →
    bagTys ss (Intended.resolveA tys Ts) = true
  | [], _ => by simp only [Intended.resolveA, bagTys]
  | T :: Ts, h => by
    simp only [bagTys, Bool.and_eq_true] at h
    simp only [Intended.resolveA, bagTys, Bool.and_eq_true]
    exact ⟨bagTy_resolve tys h.1, bagTys_resolve tys h.2⟩
theorem bagPs_resolve {ss : List ADTSort} (tys : List TypeBinding) : ∀ {ps}, bagPs ss ps = true →
    bagPs ss (Intended.resolveP tys ps) = true
  | [], _ => by simp only [Intended.resolveP, bagPs]
  | .Param _ T :: ps, h => by
    simp only [bagPs, Bool.and_eq_true] at h
    simp only [Intended.resolveP, bagPs, Bool.and_eq_true]
    exact ⟨bagTy_resolve tys h.1, bagPs_resolve tys h.2⟩
end

theorem tcvSorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ tcvSortsC b cs ss, sortFieldsTcv b cs ss (tcvSortsC b cs ss) s = true := by
  intro s hs
  unfold tcvSortsC at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

section
variable {ss : List ADTSort} {E : List Id}

theorem tcvTys_all : ∀ {Ts : List Ty},
    tcvTysC b ss E Ts = true ↔ ∀ T ∈ Ts, tcvTyC b ss E T = true
  | [] => by simp [tcvTysC]
  | T :: Ts => by simp [tcvTysC, tcvTys_all (Ts := Ts)]

mutual
theorem tcvTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → tcvTyC b ss E u = true) :
    ∀ T, tcvTyC b ss E T = true → tcvTyC b ss E (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [tcvTyC] at h; simp only [Inox.Local.tsubst, tcvTyC]; exact tcvTys_tsubsts hσ Ts h
  | .ADTType s tps, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true, Inox.Local.tsubsts_length]
    exact ⟨h.1, tcvTys_tsubsts hσ tps h.2⟩
  | .RefinementType _ _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [Inox.Local.tsubst, tcvTyC]
  | .BVType _ _, h | .FPType _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => rfl
  | .PropType, h | .SigmaType _ _, h => by simp [tcvTyC] at h
  | .SetType T, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true]
    exact ⟨h.1, tcvTy_tsubst hσ T h.2⟩
  | .BagType T, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true]
    exact ⟨h.1, tcvTy_tsubst hσ T h.2.1, bagTy_tsubst _ T h.2.2⟩
  | .MapType K V, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true]
    exact ⟨h.1, tcvTy_tsubst hσ K h.2.1, tcvTy_tsubst hσ V h.2.2⟩
theorem tcvTys_tsubsts {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tcvTyC b ss E u = true) :
    ∀ Ts, tcvTysC b ss E Ts = true → tcvTysC b ss E (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [tcvTysC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, tcvTysC, Bool.and_eq_true]
    exact ⟨tcvTy_tsubst hσ T h.1, tcvTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem tcvTy_erase : ∀ {T : Ty}, tcvTyC b ss E T = true → tcvTyC b ss E (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [tcvTyC, erase] at h ⊢; exact tcvTys_erase h
  | .ADTType s tps, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true, erase_all_len] at h ⊢; exact ⟨h.1, tcvTys_erase h.2⟩
  | .RefinementType _ T _, h => by simp only [tcvTyC, erase] at h ⊢; exact tcvTy_erase h
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase, tcvTyC]
  | .PropType, h | .SigmaType _ _, h => by simp [tcvTyC] at h
  | .SetType T, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tcvTy_erase h.2⟩
  | .BagType T, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true, bagTy_erase] at h ⊢
    exact ⟨h.1, tcvTy_erase h.2.1, h.2.2⟩
  | .MapType K V, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tcvTy_erase h.2.1, tcvTy_erase h.2.2⟩
theorem tcvTys_erase : ∀ {Ts : List Ty}, tcvTysC b ss E Ts = true →
    tcvTysC b ss E (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [tcvTysC, Bool.and_eq_true] at h
    simp only [tcvTysC, erase_all, Bool.and_eq_true]
    exact ⟨tcvTy_erase h.1, tcvTys_erase h.2⟩
end

theorem lookup_zip_tcvTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    tcvTysC b ss E tps = true → (tparams.zip tps).lookup x = some u → tcvTyC b ss E u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [tcvTysC, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_tcvTy ht.2 h

end

theorem mem_resolve {tenv : List TypeBinding} : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts →
    erase (Intended.resolveT tenv T) ∈ erase_all (Intended.resolveA tenv Ts)
  | _ :: _, _, .head _ => by simp only [Intended.resolveA, erase_all]; exact .head _
  | _ :: _, _, .tail _ h => by
    simp only [Intended.resolveA, erase_all]; exact .tail _ (mem_resolve h)

/-- The sort of a type of `tcvTy` has no equality of its own. -/
theorem tcvTy_noEq {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    (h : tcvTy ss (tcvSorts cs ss) (.ADTType s tps) = true) : sortEq ss s = false := by
  simp only [tcvTy, tcvTyC, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa using (Bool.and_eq_true_iff.mp (tcvSorts_fields cs ss s h.1.1)).1

/-! ## Types that the parts of the values keep -/

/-- The types of `ok`, which are without refinements, give the parts of their values types of `ok`,
and primitive values that `baseV` takes: no type of propositions is one of them. The elements of bags
are of types with an equality, and the datatypes with an equality of their own have one that evaluates
at their type arguments. -/
structure PartTypes (P : Program) (ok : Ty → Prop) : Prop where
  bv : ∀ {sg w}, ok (.BVType sg w) → 0 < w
  fp : ∀ {e s}, ok (.FPType e s) → 1 ≤ e ∧ 2 ≤ s
  prop : ¬ok .PropType
  tuple : ∀ {Ts}, ok (.TupleType Ts) → ∀ T ∈ Ts, ok T
  set : ∀ {T}, ok (.SetType T) → ok T
  bag : ∀ {T}, ok (.BagType T) → ok T
  bagEq : ∀ {T}, ok (.BagType T) → eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true
  map : ∀ {K V}, ok (.MapType K V) → ok K ∧ ok V
  adt : ∀ {s tps c c' fs s3 tparams inv eqf}, ok (.ADTType s tps) →
    lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs) →
    lookup_sort (pSs P) s = .Ok (.Sort s3 tparams inv eqf) →
    tparams.length = tps.length ∧
      ∀ T ∈ param_types fs, ok (erase (esubst (fun x => (tparams.zip tps).lookup x) T))
  adtEq : ∀ {s tps c Fs}, ok (.ADTType s tps) → ctorTys (pCs P) (pSs P) s tps c = some Fs →
    sortEq (pSs P) s = true → EqEv P s tps Fs

/-- A type of `bagTy` has an equality. -/
theorem eqTy_of_bagTy_nil {ss : List ADTSort} (E : List Id) {T : Ty} (h : bagTy ss T = true) :
    eqTy ss E true (erase T) = true := by
  have := eqTy_of_bagTy E [] h
  rwa [QEquiv.resolveT_nil] at this

theorem tcvTy_parts (P : Program) :
    PartTypes P fun T => tcvTyC b (pSs P) (tcvSortsC b (pCs P) (pSs P)) T = true where
  bv h := by simpa [tcvTyC] using h
  fp h := by simpa [tcvTyC] using h
  prop h := by simp [tcvTyC] at h
  tuple h := tcvTys_all.mp (by simpa only [tcvTyC] using h)
  set h := by simp only [tcvTyC, Bool.and_eq_true] at h; exact h.2
  bag h := by simp only [tcvTyC, Bool.and_eq_true] at h; exact h.2.1
  bagEq h := by simp only [tcvTyC, Bool.and_eq_true] at h; exact eqTy_of_bagTy_nil _ h.2.2
  map h := by simp only [tcvTyC, Bool.and_eq_true] at h; exact h.2
  adt h hc hs := by
    simp only [tcvTyC, hs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hE, hl⟩, ha⟩ := h
    refine ⟨hl, fun T hm => ?_⟩
    refine tcvTy_erase (tcvTy_tsubst (fun x u h => lookup_zip_tcvTy ha h) _ (tcvTy_erase ?_))
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (tcvSorts_fields (pCs P) (pSs P) _ hE)).2 _
      (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
    exact this T hm
  adtEq h _ hq := by
    simp only [tcvTyC, Bool.and_eq_true, decide_eq_true_eq] at h
    have := tcvSorts_fields (b := b) (pCs P) (pSs P) _ h.1.1
    simp [sortFieldsTcv, hq] at this

/-- The sort `s` takes as many type parameters as `ts` gives type arguments. -/
def sortArityEq (ss : List ADTSort) (s : Id) (ts : List Ty) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == ts.length
  | _ => false

mutual
/-- The type has, outside of function types, no type of propositions, bit-vectors of a positive
width, floating-point numbers of a valid format, datatypes of the arity of their sorts, and bags of
elements with an equality (`bagTy`). The datatypes whose sorts have an equality of their own also
need its typing at their type arguments, which `EqCov` asks of the resolved type. -/
def HasTyOk (ss : List ADTSort) : Ty → Bool
  | .PropType => false
  | .TupleType ts => HasTysOk ss ts
  | .SetType u => HasTyOk ss u
  | .BagType u => HasTyOk ss u && bagTy ss u
  | .MapType u w => HasTyOk ss u && HasTyOk ss w
  | .ADTType s ts => sortArityEq ss s ts && HasTysOk ss ts
  | .RefinementType _ u _ => HasTyOk ss u
  | .SigmaType ps u => HasPsOk ss ps && HasTyOk ss u
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | _ => true
/-- `HasTyOk` of each type. -/
def HasTysOk (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | t :: ts => HasTyOk ss t && HasTysOk ss ts
/-- `HasTyOk` of the type of each parameter. -/
def HasPsOk (ss : List ADTSort) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => HasTyOk ss t && HasPsOk ss ps
end

/-- The types of the fields of the constructors of the program are of `HasTyOk`. -/
def hasTyFieldsB (P : Program) : Bool :=
  (pCs P).all fun | .Constructor _ _ fs => HasPsOk (pSs P) fs

/-- The types of the fields of the constructors of the program are of `HasTyOk`. -/
def HasTyFields (P : Program) : Prop :=
  ∀ c c0 s fs, lookup_ctor (pCs P) c = .Ok (.Constructor c0 s fs) → HasPsOk (pSs P) fs = true

theorem hasTyFieldsB_ok {P : Program} (h : hasTyFieldsB P = true) : HasTyFields P := by
  intro c c0 s fs hl
  exact List.all_eq_true.mp h _ (Inox.Simplified.lookup_ctor_mem hl).1

mutual
/-- `HasTyOk` goes by the type without its refinements. -/
theorem hasTyOk_erase {ss : List ADTSort} : ∀ T : Ty, HasTyOk ss (erase T) = HasTyOk ss T
  | .TupleType Ts => by simp only [erase, HasTyOk]; exact hasTysOk_erase Ts
  | .SetType T | .RefinementType _ T _ => by
    simp only [erase, HasTyOk]; exact hasTyOk_erase T
  | .BagType T => by simp only [erase, HasTyOk, hasTyOk_erase T, bagTy_erase ss T]
  | .MapType K V => by simp only [erase, HasTyOk, hasTyOk_erase K, hasTyOk_erase V]
  | .ADTType s Ts => by
    simp only [erase, HasTyOk, hasTysOk_erase Ts, sortArityEq, Inox.QEquiv.erase_all_length']
  | .SigmaType ps U => by
    simp only [erase, HasTyOk, hasPsOk_erase, HasTysOk, hasTyOk_erase U, Bool.and_true]
  | .FunctionType _ _ | .PiType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .PropType => by simp only [erase, HasTyOk]
/-- `hasTyOk_erase` of each type. -/
theorem hasTysOk_erase {ss : List ADTSort} : ∀ Ts : List Ty,
    HasTysOk ss (erase_all Ts) = HasTysOk ss Ts
  | [] => rfl
  | T :: Ts => by simp only [erase_all, HasTysOk, hasTyOk_erase T, hasTysOk_erase Ts]
/-- `hasTyOk_erase` of the types of parameters, before other types. -/
theorem hasPsOk_erase {ss : List ADTSort} : ∀ (ps : List Param) (Us : List Ty),
    HasTysOk ss (append_types (erase_params ps) Us) = (HasPsOk ss ps && HasTysOk ss Us)
  | [], Us => by simp only [erase_params, append_types, HasPsOk, Bool.true_and]
  | .Param _ T :: ps, Us => by
    simp only [erase_params, append_types, HasTysOk, HasPsOk, hasTyOk_erase T, hasPsOk_erase ps Us,
      Bool.and_assoc]
end

section
variable {ss : List ADTSort}

theorem hasTysOk_mem : ∀ {ts : List Ty}, HasTysOk ss ts = true → ∀ t ∈ ts, HasTyOk ss t = true
  | [], _, _, ht => by cases ht
  | t :: ts, h, u, hu => by
    simp only [HasTysOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact hasTysOk_mem h.2 u hu

theorem hasPsOk_mem : ∀ {ps : List Param}, HasPsOk ss ps = true →
    ∀ T ∈ param_types ps, HasTyOk ss T = true
  | [], _, _, h => by cases h
  | .Param _ T :: ps, h, U, hU => by
    simp only [HasPsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact hasPsOk_mem h.2 U hU

theorem lookup_zip_hasTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    HasTysOk ss tps = true → (tparams.zip tps).lookup x = some u → HasTyOk ss u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [HasTysOk, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_hasTy ht.2 h

mutual
theorem hasTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → HasTyOk ss u = true) :
    ∀ T, HasTyOk ss T = true → HasTyOk ss (erase (Inox.Local.tsubst σ (erase T))) = true
  | .TypeParameter x, _ => by
    simp only [erase, Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact (hasTyOk_erase u).trans (hσ x u h)
  | .TupleType Ts, h => by
    simp only [HasTyOk] at h; simp only [erase, Inox.Local.tsubst, HasTyOk]
    exact hasTys_tsubst hσ Ts h
  | .SetType T, h => by
    simp only [HasTyOk] at h; simp only [erase, Inox.Local.tsubst, HasTyOk]
    exact hasTy_tsubst hσ T h
  | .BagType T, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [erase, Inox.Local.tsubst, HasTyOk, Bool.and_eq_true, bagTy_erase]
    exact ⟨hasTy_tsubst hσ T h.1, bagTy_tsubst _ _ (by rw [bagTy_erase]; exact h.2)⟩
  | .MapType K V, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [erase, Inox.Local.tsubst, HasTyOk, Bool.and_eq_true]
    exact ⟨hasTy_tsubst hσ K h.1, hasTy_tsubst hσ V h.2⟩
  | .ADTType s tps, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [erase, Inox.Local.tsubst, HasTyOk, Bool.and_eq_true]
    refine ⟨?_, hasTys_tsubst hσ tps h.2⟩
    simpa only [sortArityEq, erase_all_len, Inox.Local.tsubsts_length] using h.1
  | .RefinementType _ T _, h => by
    simp only [HasTyOk] at h; simp only [erase]; exact hasTy_tsubst hσ T h
  | .SigmaType ps U, h => by
    simp only [HasTyOk, Bool.and_eq_true] at h
    simp only [erase, Inox.Local.tsubst, HasTyOk]
    exact hasPs_tsubst hσ ps U h.1 h.2
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase, Inox.Local.tsubst, HasTyOk]
  | .BVType _ _, h | .FPType _ _, h => by simpa only [erase, Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => rfl
  | .PropType, h => by simp [HasTyOk] at h
termination_by T => sizeOf T
theorem hasTys_tsubst {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → HasTyOk ss u = true) :
    ∀ Ts, HasTysOk ss Ts = true →
      HasTysOk ss (erase_all (Inox.Local.tsubsts σ (erase_all Ts))) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [HasTysOk, Bool.and_eq_true] at h
    simp only [erase_all, Inox.Local.tsubsts, HasTysOk, Bool.and_eq_true]
    exact ⟨hasTy_tsubst hσ T h.1, hasTys_tsubst hσ Ts h.2⟩
termination_by Ts => sizeOf Ts
theorem hasPs_tsubst {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → HasTyOk ss u = true) :
    ∀ (ps : List Param) (U : Ty), HasPsOk ss ps = true → HasTyOk ss U = true →
      HasTysOk ss (erase_all (Inox.Local.tsubsts σ
        (append_types (erase_params ps) [erase U]))) = true
  | [], U, _, hU => by
    simp only [erase_params, append_types, Inox.Local.tsubsts, erase_all, HasTysOk, Bool.and_true]
    exact hasTy_tsubst hσ U hU
  | .Param _ T :: ps, U, h, hU => by
    simp only [HasPsOk, Bool.and_eq_true] at h
    simp only [erase_params, append_types, Inox.Local.tsubsts, erase_all, HasTysOk,
      Bool.and_eq_true]
    exact ⟨hasTy_tsubst hσ T h.1, hasPs_tsubst hσ ps U h.2 hU⟩
termination_by ps U => sizeOf ps + sizeOf U
end

end

/-- The types of the fields of a constructor, where the type parameters of its sort are bound to
type arguments: those of `ctorTys`, of `ok` if the type of the value is. -/
theorem PartTypes.fields {P : Program} {ok : Ty → Prop} (hok : PartTypes P ok) {s c c' s3 : Id}
    {args : List Ty} {tenv : List TypeBinding} {fs : List Param} {tparams : List Id}
    {inv eqf : Option Id}
    (hc : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort (pSs P) s = .Ok (.Sort s3 tparams inv eqf))
    (hT : ok (erase (Intended.resolveT tenv (.ADTType s args)))) :
    ∃ Fs, ctorTys (pCs P) (pSs P) s (erase_all (Intended.resolveA tenv args)) c = some Fs ∧
      erase_all (Intended.resolveA (bind_types tparams args tenv) (param_types fs)) =
        erase_all Fs ∧
      ∀ T ∈ param_types fs, ok (erase (Intended.resolveT (bind_types tparams args tenv) T)) := by
  simp only [Intended.resolveT, erase] at hT
  obtain ⟨hl, ha⟩ := hok.adt hT hc hs
  have hag := tyAgree_bind (tyAgree_tysOf tenv) tparams args
  rw [← tyAgree_map (tyAgree_tysOf tenv)] at hag
  refine ⟨_, by simp only [ctorTys, hc, hs, hl, beq_self_eq_true, Bool.and_self, ite_true],
    tyAgree_map hag _, fun T hm => ?_⟩
  rw [tyAgree_erase hag T]
  exact ha T hm

theorem lookup_ctor_name {c c' s : Id} {fs : List Param}
    (h : lookup_ctor (pCs P) c = .Ok (.Constructor c' s fs)) : c' = c := by
  obtain ⟨_, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem h
  cases he; rfl

/-- A primitive value of a restricted primitive type is a value of `baseV` there. -/
theorem baseV_of_hasTy {ss : List ADTSort} {v : Value} {T : Ty} (hT : HasTyOk ss T = true)
    (h : prim_has_type v T = true) : baseV T v = true := by
  cases T <;> cases v <;>
    simp only [prim_has_type, baseV, value_in_range, HasTyOk, Bool.false_eq_true] at h hT ⊢
  all_goals first
    | exact h
    | (simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hT ⊢
       obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
       exact ⟨⟨rfl, rfl⟩, hT, h1, h2⟩)
    | (simp only [fp_bits_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h hT ⊢
       obtain ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩ := h
       exact ⟨⟨rfl, rfl⟩, ⟨hT, h1, h2⟩, h3.symm⟩)

/-- A primitive value that Inox gives a type of `ok` is a value of it (`baseV`). -/
theorem PartTypes.base {P : Program} {ok : Ty → Prop} (hok : PartTypes P ok) {T : Ty} {v : Value} (hT : ok T)
    (h : prim_has_type v T = true) : baseV T v = true := by
  refine baseV_of_hasTy (ss := []) ?_ h
  cases T <;> cases v <;> simp only [prim_has_type, Bool.false_eq_true] at h <;>
    simp only [HasTyOk, fp_format, Bool.and_eq_true, decide_eq_true_eq]
  · exact hok.bv hT
  · exact hok.fp hT

/-- The answers `true` wherever determination doesn't determine `false`. -/
noncomputable def openAns (O : Oracle) (r : Question) : Bool :=
  @decide (¬O.DetC QEquiv.SQ r false) (Classical.propDecidable _)

theorem openAns_of {O : Oracle} {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {q : Question} (h : qa q = true) : openAns O q = true := by
  simp only [openAns, decide_eq_true_eq]
  intro hd
  rw [hqa.2 _ _ hd] at h; cases h

/-- The definition of a question of `openAns`, one that consults the answers only positively, holds
with these answers. -/
theorem openAns_rhs {O : Oracle} (hTW : O.Answered) {q : Question}
    (hm : ∀ qa qa' : Question → Bool, (∀ r, qa r = true → qa' r = true) →
      O.rhsWith qa q = true → O.rhsWith qa' q = true)
    (h : openAns O q = true) : O.rhsWith (openAns O) q = true := by
  simp only [openAns, decide_eq_true_eq] at h
  refine Classical.byContradiction fun hn => h (hTW.step fun qa hqa => ?_)
  cases hr : O.rhsWith qa q
  · rfl
  · exact absurd (hm _ _ (fun r => openAns_of hqa) hr) hn

section
variable {O : Oracle} {P Q : Program}

theorem open_type (hTW : O.Answered) : ∀ {env : Env} {v : Value} {T : Ty},
    openAns O (.has_type P env v T) = true →
      O.rhsWith (openAns O) (.has_type P env v T) = true := fun h =>
  openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_has_type_mono (fun r _ => hm r) h) h

theorem open_types (hTW : O.Answered) {env : Env} {vs : List Value} {Ts : List Ty}
    (h : openAns O (.have_types P env vs Ts) = true) :
    O.rhsWith (openAns O) (.have_types P env vs Ts) = true :=
  openAns_rhs hTW (fun _ _ hm h =>
    Oracle.rhs_list_mono (fun r _ => hm r) (.inl ⟨_, _, _, _, rfl⟩) h) h

theorem open_params (hTW : O.Answered) {env : Env} {vs : List Value} {ps : List Param}
    (h : openAns O (.params_have_types P env vs ps) = true) :
    O.rhsWith (openAns O) (.params_have_types P env vs ps) = true :=
  openAns_rhs hTW (fun _ _ hm h =>
    Oracle.rhs_list_mono (fun r _ => hm r) (.inr (.inl ⟨_, _, _, _, rfl⟩)) h) h

theorem open_sigma (hTW : O.Answered) {env : Env} {vs : List Value} {ps : List Param} {U : Ty}
    (h : openAns O (.sigma_has_type P env vs ps U) = true) :
    O.rhsWith (openAns O) (.sigma_has_type P env vs ps U) = true :=
  openAns_rhs hTW (fun qa qa' hm h => by
    simp only [Oracle.rhsWith] at h ⊢
    (repeat' split) <;> simp_all) h

end

theorem tcvl_of_types {A : Ask} {O : Oracle} {P : Program} (hTW : O.Answered)
    {tenv : List TypeBinding} {env : Env} : ∀ {xs : List Value} {Ts : List Ty},
      (∀ x ∈ xs, ∀ T ∈ Ts, openAns O (.has_type P env x T) = true →
        TCVA A P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.have_types P env xs Ts) = true →
        TCVLA A P (erase_all (Intended.resolveA tenv Ts)) xs
  | [], [], _, _ => by simp only [Intended.resolveA, erase_all]; exact .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h; cases h
  | x :: xs, T :: Ts, ih, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [Intended.resolveA, erase_all]
    exact .cons (ih x (.head _) T (.head _) h.1)
      (tcvl_of_types hTW (fun y hy U hU => ih y (.tail _ hy) U (.tail _ hU)) h.2)

theorem tcvl_of_params {A : Ask} {O : Oracle} {P : Program} (hTW : O.Answered)
    {tenv : List TypeBinding} : ∀ {xs : List Value} {ps : List Param} {vars : List Binding},
      (∀ x ∈ xs, ∀ T ∈ param_types ps, ∀ vars, openAns O (.has_type P (.Env tenv vars) x T) = true →
        TCVA A P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.params_have_types P (.Env tenv vars) xs ps) = true →
        TCVLA A P (erase_all (Intended.resolveA tenv (param_types ps))) xs
  | [], [], _, _, _ => by simp only [param_types, Intended.resolveA, erase_all]; exact .nil
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    replace h := open_params hTW h
    simp only [Oracle.rhsWith] at h; simp at h
  | x :: xs, .Param y T :: ps, _, ih, h => by
    replace h := open_params hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [param_types, Intended.resolveA, erase_all] at ih ⊢
    exact .cons (ih x (.head _) T (.head _) _ h.1)
      (tcvl_of_params hTW (fun y hy U hU => ih y (.tail _ hy) U (.tail _ hU)) h.2)

theorem tcvl_of_sigma {A : Ask} {O : Oracle} {P : Program} (hTW : O.Answered)
    {tenv : List TypeBinding} {U : Ty} : ∀ {ps : List Param} {xs : List Value}
      {vars : List Binding},
      (∀ x ∈ xs, ∀ T, T ∈ param_types ps ∨ T = U → ∀ vars,
        openAns O (.has_type P (.Env tenv vars) x T) = true →
        TCVA A P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.sigma_has_type P (.Env tenv vars) xs ps U) = true →
        TCVLA A P (append_types (erase_params (Intended.resolveP tenv ps))
          [erase (Intended.resolveT tenv U)]) xs
  | [], [x], vars, ih, h => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Intended.resolveP, erase_params, append_types]
    exact .cons (ih x (.head _) U (.inr rfl) vars h) .nil
  | [], [], _, _, h | [], _ :: _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h; simp at h
  | .Param y T :: ps, x :: xs, _, ih, h => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [Intended.resolveP, erase_params, append_types]
    exact .cons (ih x (.head _) T (.inl (.head _)) _ h.1)
      (tcvl_of_sigma hTW (fun y hy V hV => ih y (.tail _ hy) V (hV.imp_left (.tail _))) h.2)

theorem mem_append_l {T : Ty} (B : List Ty) : ∀ {A : List Ty}, T ∈ A → T ∈ append_types A B
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_append_l B h)

theorem mem_append_r {T : Ty} {B : List Ty} (h : T ∈ B) : ∀ A : List Ty, T ∈ append_types A B
  | [] => h
  | _ :: A => .tail _ (mem_append_r h A)

theorem mem_resolveP {tenv : List TypeBinding} : ∀ {ps : List Param} {T : Ty},
    T ∈ param_types ps → erase (Intended.resolveT tenv T) ∈
      erase_params (Intended.resolveP tenv ps)
  | .Param _ _ :: _, _, .head _ => by
    simp only [Intended.resolveP, erase_params]; exact .head _
  | .Param _ _ :: _, _, .tail _ h => by
    simp only [Intended.resolveP, erase_params]; exact .tail _ (mem_resolveP h)

section
variable {A : Ask} {O : Oracle} {P : Program}

theorem tcve_of_all (hTW : O.Answered) {env : Env} {T U : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, openAns O (.has_type P env x T) = true → TCVA A P U x) →
      openAns O (.all_have_type P env xs T) = true → TCVEA A P U xs
  | [], _, _ => .nil
  | x :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons (ih x (.head _) h.1) (tcve_of_all hTW (fun y hy => ih y (.tail _ hy)) h.2)

theorem tcvb_of_bag (hTW : O.Answered) {env : Env} {T U : Ty} : ∀ {xs : List BagEntry},
    (∀ x k, .BagEntry x k ∈ xs → openAns O (.has_type P env x T) = true → TCVA A P U x) →
      openAns O (.bag_has_type P env xs T) = true →
        TCVBA A P U xs ∧ ∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k
  | [], _, _ => ⟨.nil, fun _ _ h => by cases h⟩
  | .BagEntry x k :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := tcvb_of_bag hTW (fun y j hy => ih y j (.tail _ hy)) h.2
    refine ⟨.cons (ih x k (.head _) h.1.2) h1, fun y j hy => ?_⟩
    rcases List.mem_cons.mp hy with hy | hy
    · cases hy; exact h.1.1
    · exact h2 y j hy

theorem tcvm_of_map (hTW : O.Answered) {env : Env} {K V K' V' : Ty} : ∀ {xs : List MapEntry},
    (∀ x y, .MapEntry x y ∈ xs → (openAns O (.has_type P env x K) = true → TCVA A P K' x) ∧
      (openAns O (.has_type P env y V) = true → TCVA A P V' y)) →
      openAns O (.map_has_type P env xs K V) = true → TCVMA A P K' V' xs
  | [], _, _ => .nil
  | .MapEntry x y :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons ((ih x y (.head _)).1 h.1.1) ((ih x y (.head _)).2 h.1.2)
      (tcvm_of_map hTW (fun a b hy => ih a b (.tail _ hy)) h.2)

end

/-- The values that Inox gives a type of `ok`, which the parts of values keep (`PartTypes`), are
values of type-checked closures of it, those in sets, bags and maps included. -/
theorem tcv_of_parts {A : Ask} {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    [hC : AdmitsCaptured A O (.Program fs cs ss is eqs ft)] (hTW : O.Answered) {ok : Ty → Prop}
    (hok : PartTypes (.Program fs cs ss is eqs ft) ok) (v : Value)
    (tenv : List TypeBinding) (T : Ty) (vars : List Binding)
    (hT : ok (erase (Intended.resolveT tenv T)))
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    TCVA A (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v := by
  have prim : ∀ T, prim_has_type v T = true → ok T →
      TCVA A (.Program fs cs ss is eqs ft) T v := fun T h hT => .base (hok.base hT h)
  have hR := Intended.soundRest_resolve_eq hO.toSoundRest
  have fnc : ∀ t, admitted O (.Program fs cs ss is eqs ft) (O.resolve tenv t) v = true →
      (∃ ps b e, v = .ClosureV ps b e) →
      TCVA A (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv t)) v := by
    rintro t h ⟨ps, b, e, rfl⟩
    rw [hR] at h
    exact hC.tcv hO.toSoundRest h
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    simp only [Intended.resolveT, erase] at hT ⊢
    refine prim _ ?_ hT
    simp only [Oracle.rhsWith] at h; exact h
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [resolveT_tp_none hl]
      have : ∃ i, v = .GenericV x i := by
        rw [Oracle.rhsWith_tparam_none _ (by simpa only [env_types] using hl)] at h
        cases v <;> simp at h; subst h; exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := this
      exact .base (by simp [baseV, erase])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hT ⊢
      refine tcv_of_parts hO hTW hok v uenv u [] hT ?_
      rwa [Oracle.rhsWith_tparam _ (by simpa only [env_types] using hl)] at h
  | TupleType Ts =>
    simp only [Intended.resolveT, erase] at hT ⊢
    have hT' : ∀ T ∈ Ts, ok (erase (Intended.resolveT tenv T)) :=
      fun T hm => hok.tuple hT _ (mem_resolve hm)
    simp only [Oracle.rhsWith] at h
    cases v <;> simp at h
    rename_i xs
    exact .tuple (tcvl_of_types hTW (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_parts hO hTW hok x tenv T vars (hT' T hm) (open_type hTW hs)) h)
  | ADTType s args =>
    have key : ∃ c xs c' s3 fs' tparams inv eqf, v = .ADTV c (erase_all
        (Intended.resolveA tenv args)) xs ∧ lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) ∧
        openAns O (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types tparams args tenv) []) xs fs') = true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true] at h
      split at h <;> try cases h
      split at h <;> try cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
      obtain ⟨⟨rfl, ht⟩, h, -⟩ := h
      have ht := @of_decide_eq_true _ (@instDecidableEqList _
        (fun a b => Classical.propDecidable (a = b)) _ _) ht
      rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
      subst ht
      exact ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption, h⟩
    obtain ⟨c, xs, c', s3, fs', tparams, inv, eqf, rfl, hc, hs, h⟩ := key
    obtain ⟨Fs, hF, he, hTs⟩ := hok.fields hc hs hT
    have hT' := hT
    simp only [Intended.resolveT, erase] at hT'
    simp only [Intended.resolveT, erase]
    refine .adt (P := .Program fs cs ss is eqs ft) hF ?_ (hok.adtEq hT' hF) (hA := ⟨hC.data _ _ _ _ _⟩) rfl
    rw [← he]
    exact tcvl_of_params hTW (fun x hx T hm vars' hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_parts hO hTW hok x _ T vars' (hTs T hm) (open_type hTW hs)) h
  | RefinementType y U p =>
    simp only [Intended.resolveT, erase] at hT ⊢
    refine tcv_of_parts hO hTW hok v tenv U vars hT ?_
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h; exact open_type hTW h.1
  | FunctionType As U =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
  | PropType => exact absurd (by simpa only [Intended.resolveT, erase] using hT) hok.prop
  | SetType U =>
    simp only [Intended.resolveT, erase] at hT ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rename_i t xs
    obtain ⟨ht, ha, n, hd⟩ := h
    rw [env_types, hR] at ht
    exact .set (hA := ⟨hC.ask (by simp) ⟨n, hd⟩⟩) (tcve_of_all hTW (fun x hx hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_parts hO hTW hok x tenv U vars (hok.set hT) (open_type hTW hs)) ha)
      (storedOk_iff.mpr ⟨by rw [erase_erase]; exact ht, Inox.prims_distinct_of_values hO.toSoundRest hd⟩)
  | BagType U =>
    simp only [Intended.resolveT, erase] at hT ⊢
    have key : ∃ t xs, v = .BagV t xs ∧ erase t = erase (O.resolve tenv U) ∧
        openAns O (.bag_has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) xs U) = true ∧
        ∃ n, distinct_values O (.Program fs cs ss is eqs ft) n (bag_elems xs) = .Ok true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, _, rfl, h⟩
    obtain ⟨t, xs, rfl, ht, ha, n, hd⟩ := key
    rw [hR] at ht
    obtain ⟨hb, hk⟩ := tcvb_of_bag hTW (fun x k hx hs =>
      have : sizeOf x < sizeOf xs := by have := List.sizeOf_lt_of_mem hx; simp at this; omega
      tcv_of_parts (A := A) hO hTW hok x tenv U vars (hok.bag hT) (open_type hTW hs)) ha
    exact .bag (hA := ⟨hC.ask (by simp) ⟨hok.bagEq hT, hk, n, hd⟩⟩) hb (by rw [erase_erase]; exact ht)
  | MapType K V =>
    simp only [Intended.resolveT, erase] at hT ⊢
    have key : ∃ k t xs d, v = .MapV k t xs d ∧ (erase k = erase (O.resolve tenv K) ∧
        erase t = erase (O.resolve tenv V)) ∧
        openAns O (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) d V) = true ∧
        openAns O (.map_has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) xs K V) = true ∧
        ∃ n, distinct_values O (.Program fs cs ss is eqs ft) n (map_keys xs) = .Ok true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, _, _, _, rfl, h⟩
    obtain ⟨k, t, xs, d, rfl, ⟨hk, ht⟩, hd, ha, n, hn⟩ := key
    rw [hR] at hk ht
    exact .map (hA := ⟨hC.ask (by simp) ⟨n, hn⟩⟩) (tcvm_of_map hTW (fun x y hx =>
      have : sizeOf x < sizeOf xs ∧ sizeOf y < sizeOf xs := by
        have := List.sizeOf_lt_of_mem hx; simp at this; omega
      ⟨fun hs => tcv_of_parts hO hTW hok x tenv K vars (hok.map hT).1 (open_type hTW hs),
        fun hs => tcv_of_parts hO hTW hok y tenv V vars (hok.map hT).2 (open_type hTW hs)⟩) ha)
      (tcv_of_parts hO hTW hok d tenv V vars (hok.map hT).2 (open_type hTW hd))
      ⟨storedOk_iff.mpr ⟨by rw [erase_erase]; exact hk, Inox.prims_distinct_of_values hO.toSoundRest hn⟩,
        by rw [erase_erase]; exact ht⟩
  | SigmaType ps U =>
    simp only [Intended.resolveT, erase] at hT ⊢
    have hT' := hok.tuple hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i xs
    exact .tuple (tcvl_of_sigma hTW (fun x hx T hm vars' hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_parts hO hTW hok x tenv T vars' (by
        rcases hm with hm | rfl
        · exact hT' _ (mem_append_l _ (mem_resolveP hm))
        · exact hT' _ (mem_append_r (.head _) _)) (open_type hTW hs)) h)
  | _ =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
termination_by (sizeOf v, sizeOf tenv, sizeOf T)
decreasing_by all_goals first
  | decreasing_tactic
  | (apply Prod.Lex.left; subst_vars; simp; omega)

/-- `tcv_of_parts` of the types of `tcvTyC`. -/
theorem tcv_of_typed {A : Ask} {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    [hC : AdmitsCaptured A O (.Program fs cs ss is eqs ft)]
    (hTW : O.Answered) (v : Value) (tenv : List TypeBinding)
    (T : Ty) (vars : List Binding)
    (hT : tcvTyC b ss (tcvSortsC b cs ss) (erase (Intended.resolveT tenv T)) = true)
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    TCVA A (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v :=
  tcv_of_parts hO hTW (tcvTy_parts (.Program fs cs ss is eqs ft)) v tenv T vars hT h

end Inox.Joined
