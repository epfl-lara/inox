/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeOfDeclared
import all Inox.Semantics

@[expose] public section


/-!
# Declared types

A type is declared (`declared_type`) when the sorts that it names are sorts of the program and it
has no proposition type. The encoder of bags keeps types declared, where the encoded program has
the sorts of the input and the sort of the encoded bags (`declared_encTy`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags


section Enc
variable {N : Names} {ss ss' : List ADTSort}
  (hS : ∀ s d, lookup_sort ss s = .Ok d → lookup_sort ss' s = .Ok d)
  (hW : ∃ s x i e, lookup_sort ss' N.wbag = .Ok (.Sort s [x] i e))

theorem same_arity_encTys (N : Names) : ∀ (xs : List Id) (ts : List Ty),
    same_arity xs (encTys N ts) = same_arity xs ts
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [same_arity, encTys]
  | _ :: xs, _ :: ts => by simp only [same_arity, encTys, same_arity_encTys N xs ts]

include hS in
theorem declared_sort {s : Id} {ts : List Ty}
    (h : (match lookup_sort ss s with | .Ok (.Sort _ ps _ _) => same_arity ps ts | _ => false) = true) :
    (match lookup_sort ss' s with
      | .Ok (.Sort _ ps _ _) => same_arity ps (encTys N ts) | _ => false) = true := by
  split at h
  · rename_i hd
    rw [hS s _ hd]
    simpa only [same_arity_encTys] using h
  · cases h

set_option linter.unusedSectionVars false

include hS hW in
mutual
/-- The encoding of a declared type is declared in the encoded program. -/
theorem declared_encTy : ∀ t : Ty, declared_type ss t = true →
    declared_type ss' (encTy N t) = true
  | .BagType t, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    obtain ⟨d, x, i, e, hd⟩ := hW
    simp only [hd, same_arity, declared_types, declared_encTy t h, Bool.and_self, and_self]
  | .TupleType ts, h => by
    simp only [declared_type, encTy] at h ⊢; exact declared_encTys ts h
  | .SetType t, h | .RefinementType _ t _, h => by
    simp only [declared_type, encTy] at h ⊢; exact declared_encTy t h
  | .MapType k w, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTy k h.1, declared_encTy w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTys ts h.1, declared_encTy u h.2⟩
  | .ADTType srt ts, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_sort hS h.1, declared_encTys ts h.2⟩
  | .PiType ps u, h | .SigmaType ps u, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encParams ps h.1, declared_encTy u h.2⟩
  | .PropType, h => by simp [declared_type] at h
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [declared_type, encTy]
theorem declared_encTys : ∀ ts : List Ty, declared_types ss ts = true →
    declared_types ss' (encTys N ts) = true
  | [], _ => by simp [encTys, declared_types]
  | t :: ts, h => by
    simp only [declared_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTy t h.1, declared_encTys ts h.2⟩
theorem declared_encParams : ∀ ps : List Param, declared_params ss ps = true →
    declared_params ss' (encParams N ps) = true
  | [], _ => by simp [encParams, declared_params]
  | .Param _ t :: ps, h => by
    simp only [declared_params, encParams, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTy t h.1, declared_encParams ps h.2⟩
end

end Enc

end Inox.Encoded
