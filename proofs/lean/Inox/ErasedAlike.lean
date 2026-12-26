/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Typing
import all Inox.Semantics

@[expose] public section

/-!
# Type parameters that are the same without their refinements

Two lists of types of type parameters that bind each one in both or in none, to types that are the same without
their refinements (`ErasedAlike`), resolve every type to types that are the same without their refinements
(`ErasedAlike.resolve`), and type arguments that resolve so bind type parameters so (`erasedAlike_bind`). Resolving
a type reads only its erasure, up to refinements (`erase_resolve_erase_all`).
-/

namespace Inox.TypeFree

open Inox.Semantics

variable {O : Oracle}

/-- Each type parameter is bound in both lists or in none, to types that are the same without their refinements. -/
def ErasedAlike (O : Oracle) (e1 e2 : List TypeBinding) : Prop :=
  ∀ x, (lookup_type e1 x = none ∧ lookup_type e2 x = none) ∨
    ∃ y t u y' t' u', lookup_type e1 x = some (.TypeBinding y t u) ∧
      lookup_type e2 x = some (.TypeBinding y' t' u') ∧ erase (O.resolve u t) = erase (O.resolve u' t')

mutual
theorem ErasedAlike.resolve (hO : O.Sound) {e1 e2 : List TypeBinding} (h : ErasedAlike O e1 e2) :
    ∀ T : Ty, erase (O.resolve e1 T) = erase (O.resolve e2 T)
  | .TypeParameter x => by
    rw [hO.resolve e1, hO.resolve e2]
    rcases h x with ⟨h1, h2⟩ | ⟨y, t, u, y', t', u', h1, h2, h3⟩ <;> simp only [h1, h2]
    exact h3
  | .TupleType ts => by rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve_all hO ts]
  | .SetType t => by rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve hO t]
  | .BagType t => by rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve hO t]
  | .MapType a b => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve hO a, h.resolve hO b]
  | .FunctionType ts t => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve_all hO ts, h.resolve hO t]
  | .ADTType s ts => by rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve_all hO ts]
  | .RefinementType x t p => by rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve hO t]
  | .PiType ps t => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve_params hO ps, h.resolve hO t]
  | .SigmaType ps t => by
    rw [hO.resolve e1, hO.resolve e2]; simp only [erase, h.resolve_params hO ps, h.resolve hO t]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve e1, hO.resolve e2]
theorem ErasedAlike.resolve_all (hO : O.Sound) {e1 e2 : List TypeBinding} (h : ErasedAlike O e1 e2) :
    ∀ ts : List Ty, erase_all (O.resolve_all e1 ts) = erase_all (O.resolve_all e2 ts)
  | [] => by rw [hO.resolve_all e1, hO.resolve_all e2]
  | t :: ts => by
    rw [hO.resolve_all e1, hO.resolve_all e2]; simp only [erase_all, h.resolve hO t, h.resolve_all hO ts]
theorem ErasedAlike.resolve_params (hO : O.Sound) {e1 e2 : List TypeBinding} (h : ErasedAlike O e1 e2) :
    ∀ ps : List Param, erase_params (O.resolve_params e1 ps) = erase_params (O.resolve_params e2 ps)
  | [] => by rw [hO.resolve_params e1, hO.resolve_params e2]
  | .Param x t :: ps => by
    rw [hO.resolve_params e1, hO.resolve_params e2]
    simp only [erase_params, h.resolve hO t, h.resolve_params hO ps]
end

theorem erasedAlike_bind (hO : O.Sound) {e1 e2 : List TypeBinding} : ∀ (ps : List Id) (ts1 ts2 : List Ty),
    erase_all (O.resolve_all e1 ts1) = erase_all (O.resolve_all e2 ts2) →
      ErasedAlike O (bind_types ps ts1 e1) (bind_types ps ts2 e2)
  | [], _, _, _ => fun x => .inl (by simp [bind_types, lookup_type])
  | _ :: _, [], [], _ => fun x => .inl (by simp [bind_types, lookup_type])
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by
    rw [hO.resolve_all e1, hO.resolve_all e2] at h
    simp [erase_all] at h
  | p :: ps, t1 :: ts1, t2 :: ts2, h => fun x => by
    rw [hO.resolve_all e1, hO.resolve_all e2] at h
    simp only [erase_all, List.cons.injEq] at h
    simp only [bind_types, lookup_type]
    split
    · exact .inr ⟨_, _, _, _, _, _, rfl, rfl, h.1⟩
    · exact erasedAlike_bind hO ps ts1 ts2 h.2 x

end Inox.TypeFree

namespace Inox.Encoded

open Inox.Semantics

/-! ## Resolving reads only the erasure of a type -/

theorem substE_append (s : List Param) : ∀ ts us : List Ty,
    subst_types s (append_types ts us) = append_types (subst_types s ts) (subst_types s us)
  | [], _ => by simp [append_types, subst_types]
  | t :: ts, us => by simp [append_types, subst_types, substE_append s ts us]

mutual
theorem substE (s : List Param) : ∀ t : Ty, subst_type s (erase t) = subst_type s t
  | .TupleType ts => by simp only [erase, subst_type, substE_all s ts]
  | .SetType u => by simp only [erase, subst_type, substE s u]
  | .BagType u => by simp only [erase, subst_type, substE s u]
  | .MapType u w => by simp only [erase, subst_type, substE s u, substE s w]
  | .FunctionType ts u => by simp only [erase, subst_type, substE_all s ts, substE s u]
  | .ADTType _ ts => by simp only [erase, subst_type, substE_all s ts]
  | .RefinementType _ u _ => by simp only [erase, subst_type]; exact substE s u
  | .PiType ps u => by simp only [erase, subst_type, substE_params s ps, substE s u]
  | .SigmaType ps u => by
    simp only [erase, subst_type, substE_append, substE_params s ps, subst_types,
      substE s u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp only [erase]
theorem substE_all (s : List Param) : ∀ ts : List Ty,
    subst_types s (erase_all ts) = subst_types s ts
  | [] => by simp [erase_all, subst_types]
  | t :: ts => by simp only [erase_all, subst_types, substE s t, substE_all s ts]
theorem substE_params (s : List Param) : ∀ ps : List Param,
    subst_types s (erase_params ps) = subst_params s ps
  | [] => by simp [erase_params, subst_types, subst_params]
  | .Param _ t :: ps => by
    simp only [erase_params, subst_types, subst_params, substE s t, substE_params s ps]
end

/-- Resolving types erases alike with or without their refinements. -/
theorem erase_resolve_erase_all {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) (ts : List Ty) :
    erase_all (O.resolve_all tys (erase_all ts)) = erase_all (O.resolve_all tys ts) := by
  rw [← erase_subst_resolve_all hO tys, ← erase_subst_resolve_all hO tys, substE_all]

end Inox.Encoded
