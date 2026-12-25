/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# Erasing the refinements of declared types

`declared_erase`: erasing the refinements of a declared type (`declared_type`) keeps it declared,
and `declared_subst`: so does substituting declared types for its type parameters.
-/

namespace Inox.Semantics

section
variable (ss : List ADTSort)

theorem declared_types_append : ∀ {ts us : List Ty}, declared_types ss ts = true →
    declared_types ss us = true → declared_types ss (append_types ts us) = true
  | [], _, _, hu => hu
  | t :: ts, us, ht, hu => by
    simp only [declared_types, Bool.and_eq_true] at ht
    show (declared_type ss t && declared_types ss (append_types ts us)) = true
    simp [ht.1, declared_types_append ht.2 hu]

theorem declared_types_mem : ∀ {ts : List Ty}, declared_types ss ts = true →
    ∀ t ∈ ts, declared_type ss t = true
  | [], _, _, h => by simp at h
  | u :: ts, h, t, ht => by
    simp only [declared_types, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact declared_types_mem h.2 t ht

theorem declared_types_of_mem : ∀ {ts : List Ty}, (∀ t ∈ ts, declared_type ss t = true) →
    declared_types ss ts = true
  | [], _ => rfl
  | u :: ts, h => by
    simp only [declared_types, Bool.and_eq_true]
    exact ⟨h u List.mem_cons_self, declared_types_of_mem fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

theorem declared_param_types : ∀ {ps : List Param}, declared_params ss ps = true →
    declared_types ss (param_types ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    show (declared_type ss t && declared_types ss (param_types ps)) = true
    simp [h.1, declared_param_types h.2]

theorem same_arity_erase : ∀ (xs : List Id) (ts : List Ty), same_arity xs (erase_all ts) = same_arity xs ts
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: xs, _ :: ts => same_arity_erase xs ts

theorem same_arity_subst (s : List Param) : ∀ (xs : List Id) (ts : List Ty),
    same_arity xs (subst_types s ts) = same_arity xs ts
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: xs, _ :: ts => same_arity_subst s xs ts

mutual
/-- Erasing the refinements of a declared type keeps it declared. -/
theorem declared_erase : ∀ (t : Ty), declared_type ss t = true → declared_type ss (erase t) = true
  | .TupleType ts, h => declared_erase_all ts h
  | .SetType u, h => declared_erase u h
  | .BagType u, h => declared_erase u h
  | .MapType u w, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_type ss (erase u) && declared_type ss (erase w)) = true
    simp [declared_erase u h.1, declared_erase w h.2]
  | .FunctionType ts u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_types ss (erase_all ts) && declared_type ss (erase u)) = true
    simp [declared_erase_all ts h.1, declared_erase u h.2]
  | .ADTType s ts, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    simp only [erase, declared_type, same_arity_erase, Bool.and_eq_true]
    exact ⟨h.1, declared_erase_all ts h.2⟩
  | .RefinementType _ u _, h => declared_erase u h
  | .PiType ps u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_types ss (erase_params ps) && declared_type ss (erase u)) = true
    simp [declared_erase_params ps h.1, declared_erase u h.2]
  | .SigmaType ps u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show declared_types ss (append_types (erase_params ps) [erase u]) = true
    exact declared_types_append ss (declared_erase_params ps h.1)
      (by simp [declared_types, declared_erase u h.2])
  | .PropType, h => h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl

theorem declared_erase_all : ∀ (ts : List Ty), declared_types ss ts = true →
    declared_types ss (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true] at h
    show (declared_type ss (erase t) && declared_types ss (erase_all ts)) = true
    simp [declared_erase t h.1, declared_erase_all ts h.2]

theorem declared_erase_params : ∀ (ps : List Param), declared_params ss ps = true →
    declared_types ss (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    show (declared_type ss (erase t) && declared_types ss (erase_params ps)) = true
    simp [declared_erase t h.1, declared_erase_params ps h.2]
end

end

section
variable {ss : List ADTSort} {s : List Param}

mutual
/-- Substituting declared types for the type parameters of a declared type keeps it declared. -/
theorem declared_subst (hs : ∀ x u, ctx_type s x = some u → declared_type ss u = true) :
    ∀ (t : Ty), declared_type ss t = true →
    declared_type ss (subst_type s t) = true
  | .TypeParameter x, _ => by
    show declared_type ss (match ctx_type s x with | some u => u | none => .TypeParameter x) = true
    cases hx : ctx_type s x with
    | none => rfl
    | some u => exact hs x u hx
  | .TupleType ts, h => declared_subst_types hs ts h
  | .SetType u, h => declared_subst hs u h
  | .BagType u, h => declared_subst hs u h
  | .MapType u w, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_type ss (subst_type s u) && declared_type ss (subst_type s w)) = true
    simp [declared_subst hs u h.1, declared_subst hs w h.2]
  | .FunctionType ts u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_types ss (subst_types s ts) && declared_type ss (subst_type s u)) = true
    simp [declared_subst_types hs ts h.1, declared_subst hs u h.2]
  | .ADTType srt ts, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    simp only [subst_type, declared_type, same_arity_subst, Bool.and_eq_true]
    exact ⟨h.1, declared_subst_types hs ts h.2⟩
  | .RefinementType _ u _, h => declared_subst hs u h
  | .PiType ps u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_types ss (subst_params s ps) && declared_type ss (subst_type s u)) = true
    simp [declared_subst_params hs ps h.1, declared_subst hs u h.2]
  | .SigmaType ps u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show declared_types ss (append_types (subst_params s ps) [subst_type s u]) = true
    exact declared_types_append ss (declared_subst_params hs ps h.1)
      (by simp [declared_types, declared_subst hs u h.2])
  | .PropType, h => h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl

theorem declared_subst_types (hs : ∀ x u, ctx_type s x = some u → declared_type ss u = true) :
    ∀ (ts : List Ty), declared_types ss ts = true →
    declared_types ss (subst_types s ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true] at h
    show (declared_type ss (subst_type s t) && declared_types ss (subst_types s ts)) = true
    simp [declared_subst hs t h.1, declared_subst_types hs ts h.2]

theorem declared_subst_params (hs : ∀ x u, ctx_type s x = some u → declared_type ss u = true) :
    ∀ (ps : List Param), declared_params ss ps = true →
    declared_types ss (subst_params s ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    show (declared_type ss (subst_type s t) && declared_types ss (subst_params s ps)) = true
    simp [declared_subst hs t h.1, declared_subst_params hs ps h.2]
end

end

end Inox.Semantics
