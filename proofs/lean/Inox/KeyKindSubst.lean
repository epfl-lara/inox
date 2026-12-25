/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeyKindOf
import all Inox.Semantics

@[expose] public section

/-!
# The written types of map keys of `keyOkK` under erasure and substitution

`keyOkK_erase`: the erasure of a type of `keyOkK` is of `keyOkK`. `keyOkK_subst`: substituting, for the
type parameters of `tp`, types of `keyOkK` at the type parameters of `tp'` gives a type of `keyOkK` at
`tp'`; `keyOkK_subst_zip` is the case of `zip_params`, with the type arguments of a sort or a function.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section Lists

private theorem length_erase_all : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, length_erase_all ts]

private theorem length_subst_types (sub : List Param) : ∀ ts : List Ty, (subst_types sub ts).length = ts.length
  | [] => by simp [subst_types]
  | _ :: ts => by simp [subst_types, length_subst_types sub ts]

theorem isEmpty_erase_all (ts : List Ty) : (erase_all ts).isEmpty = ts.isEmpty := by
  cases ts <;> rfl

theorem isEmpty_subst_types (sub : List Param) (ts : List Ty) :
    (subst_types sub ts).isEmpty = ts.isEmpty := by
  cases ts <;> simp [subst_types]

theorem keyOkKs_append {K : EncCfg} {ar : Id → Option Nat} {pk : Kind} {tp : Id → Bool} :
    ∀ ts us : List Ty, keyOkKs K ar pk tp (append_types ts us) = (keyOkKs K ar pk tp ts && keyOkKs K ar pk tp us)
  | [], _ => by simp [append_types, keyOkKs]
  | t :: ts, us => by simp [append_types, keyOkKs, keyOkKs_append ts us, Bool.and_assoc]

theorem keyOkKs_iff {K : EncCfg} {ar : Id → Option Nat} {pk : Kind} {tp : Id → Bool} :
    ∀ ts : List Ty, keyOkKs K ar pk tp ts = true ↔ ∀ t ∈ ts, keyOkK K ar pk tp t = true
  | [] => by simp [keyOkKs]
  | t :: ts => by simp [keyOkKs, keyOkKs_iff ts]

theorem ctx_type_zip_mem_K : ∀ {xs : List Id} {ts : List Ty} {x : Id} {u : Ty},
    ctx_type (zip_params xs ts) x = some u → u ∈ ts
  | [], _, _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, _, h => by simp [zip_params, ctx_type] at h
  | y :: xs, t :: ts, x, u, h => by
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_zip_mem_K h)

end Lists

mutual
/-- The erasure of a type of `closedK` is of `closedK`. -/
theorem closedK_erase : ∀ {t : Ty}, closedK t = true → closedK (erase t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [erase, closedK]
  | .TupleType ts, h => by simp only [closedK, erase] at h ⊢; exact closedKs_erase h
  | .ADTType _ ts, h => by simp only [closedK, erase] at h ⊢; exact closedKs_erase h
  | .SetType t, h => by simp only [closedK, erase] at h ⊢; exact closedK_erase h
  | .BagType t, h => by simp only [closedK, erase] at h ⊢; exact closedK_erase h
  | .RefinementType _ t _, h => by simp only [closedK, erase] at h ⊢; exact closedK_erase h
  | .MapType k v, h => by
    simp only [closedK, erase, Bool.and_eq_true] at h ⊢; exact ⟨closedK_erase h.1, closedK_erase h.2⟩
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [closedK] at h
theorem closedKs_erase : ∀ {ts : List Ty}, closedKs ts = true → closedKs (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [closedKs, erase_all, Bool.and_eq_true] at h ⊢; exact ⟨closedK_erase h.1, closedKs_erase h.2⟩
end

mutual
/-- A substitution of a type of `closedK` is of `closedK`. -/
theorem closedK_subst (sub : List Param) : ∀ {t : Ty}, closedK t = true → closedK (subst_type sub t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [subst_type, closedK]
  | .TupleType ts, h => by simp only [closedK, subst_type] at h ⊢; exact closedKs_subst sub h
  | .ADTType _ ts, h => by simp only [closedK, subst_type] at h ⊢; exact closedKs_subst sub h
  | .SetType t, h => by simp only [closedK, subst_type] at h ⊢; exact closedK_subst sub h
  | .BagType t, h => by simp only [closedK, subst_type] at h ⊢; exact closedK_subst sub h
  | .RefinementType _ t _, h => by simp only [closedK, subst_type] at h ⊢; exact closedK_subst sub h
  | .MapType k v, h => by
    simp only [closedK, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨closedK_subst sub h.1, closedK_subst sub h.2⟩
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [closedK] at h
theorem closedKs_subst (sub : List Param) : ∀ {ts : List Ty}, closedKs ts = true →
    closedKs (subst_types sub ts) = true
  | [], _ => by simp [subst_types, closedKs]
  | t :: ts, h => by
    simp only [closedKs, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨closedK_subst sub h.1, closedKs_subst sub h.2⟩
end

section
variable {K : EncCfg} {ar : Id → Option Nat} {pk : Kind} {tp : Id → Bool}

mutual
/-- The erasure of a written type of keys of `keyOkK` is of `keyOkK`. -/
theorem keyOkK_erase : ∀ {t : Ty}, keyOkK K ar pk tp t = true → keyOkK K ar pk tp (erase t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [erase, keyOkK]
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp [erase, keyOkK]
  | .TypeParameter _, h => by simpa only [erase] using h
  | .TupleType ts, h => by simp only [keyOkK, erase] at h ⊢; exact keyOkKs_erase h
  | .SetType t, h => by simp only [keyOkK, erase] at h ⊢; exact keyOkK_erase h
  | .RefinementType _ t _, h => by simp only [keyOkK, erase] at h ⊢; exact keyOkK_erase h
  | .MapType k v, h => by
    simp only [keyOkK, erase, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_erase h.1, keyOkK_erase h.2⟩
  | .SigmaType ps t, h => by
    simp only [keyOkK, erase, Bool.and_eq_true] at h ⊢
    simp only [keyOkKs_append, keyOkKs, Bool.and_true, Bool.and_eq_true]
    exact ⟨keyOkKP_erase h.1, keyOkK_erase h.2⟩
  | .ADTType s ts, h => by
    simp only [keyOkK, erase, Bool.and_eq_true, length_erase_all, isEmpty_erase_all] at h ⊢
    refine ⟨h.1, ?_⟩
    by_cases hg : K.gen s
    · simp only [hg, ↓reduceIte] at h ⊢; exact keyOkKs_erase h.2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      exact h.2.imp id fun h => ⟨h.1, keyArgsK_erase h.2⟩
theorem keyOkKs_erase : ∀ {ts : List Ty}, keyOkKs K ar pk tp ts = true →
    keyOkKs K ar pk tp (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [keyOkKs, erase_all, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_erase h.1, keyOkKs_erase h.2⟩
theorem keyOkKP_erase : ∀ {ps : List Param}, keyOkKP K ar pk tp ps = true →
    keyOkKs K ar pk tp (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [keyOkKP, keyOkKs, erase_params, Bool.and_eq_true] at h ⊢
    exact ⟨keyOkK_erase h.1, keyOkKP_erase h.2⟩
theorem keyArgsK_erase : ∀ {ts : List Ty}, keyArgsK K ar pk tp ts = true →
    keyArgsK K ar pk tp (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [keyArgsK, erase_all, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨hc, hk⟩, ht⟩, hs⟩ := h
    exact ⟨⟨⟨closedK_erase hc, by rw [erase_erase]; exact hk⟩, keyOkK_erase ht⟩, keyArgsK_erase hs⟩
end

variable {tp' : Id → Bool} (sub : List Param)
  (htp : ∀ a, tp a = true → keyOkK K ar pk tp' (subst_type sub (.TypeParameter a)) = true)
include htp

set_option linter.unusedSectionVars false in
mutual
/-- Substituting, for the type parameters of `tp`, types of `keyOkK` at `tp'` keeps `keyOkK`, at `tp'`. -/
theorem keyOkK_subst : ∀ {t : Ty}, keyOkK K ar pk tp t = true →
    keyOkK K ar pk tp' (subst_type sub t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [subst_type, keyOkK]
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp [subst_type, keyOkK]
  | .TypeParameter a, h => htp a h
  | .TupleType ts, h => by simp only [keyOkK, subst_type] at h ⊢; exact keyOkKs_subst h
  | .SetType t, h => by simp only [keyOkK, subst_type] at h ⊢; exact keyOkK_subst h
  | .RefinementType _ t _, h => by simp only [keyOkK, subst_type] at h ⊢; exact keyOkK_subst h
  | .MapType k v, h => by
    simp only [keyOkK, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_subst h.1, keyOkK_subst h.2⟩
  | .SigmaType ps t, h => by
    simp only [keyOkK, subst_type, Bool.and_eq_true] at h ⊢
    simp only [keyOkKs_append, keyOkKs, Bool.and_true, Bool.and_eq_true]
    exact ⟨keyOkKP_subst h.1, keyOkK_subst h.2⟩
  | .ADTType s ts, h => by
    simp only [keyOkK, subst_type, Bool.and_eq_true, length_subst_types, isEmpty_subst_types] at h ⊢
    refine ⟨h.1, ?_⟩
    by_cases hg : K.gen s
    · simp only [hg, ↓reduceIte] at h ⊢; exact keyOkKs_subst h.2
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      exact h.2.imp id fun h => ⟨h.1, keyArgsK_subst h.2⟩
theorem keyOkKs_subst : ∀ {ts : List Ty}, keyOkKs K ar pk tp ts = true →
    keyOkKs K ar pk tp' (subst_types sub ts) = true
  | [], _ => by simp [subst_types, keyOkKs]
  | t :: ts, h => by
    simp only [keyOkKs, subst_types, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_subst h.1, keyOkKs_subst h.2⟩
theorem keyOkKP_subst : ∀ {ps : List Param}, keyOkKP K ar pk tp ps = true →
    keyOkKs K ar pk tp' (subst_params sub ps) = true
  | [], _ => by simp [subst_params, keyOkKs]
  | .Param _ t :: ps, h => by
    simp only [keyOkKP, keyOkKs, subst_params, Bool.and_eq_true] at h ⊢
    exact ⟨keyOkK_subst h.1, keyOkKP_subst h.2⟩
theorem keyArgsK_subst : ∀ {ts : List Ty}, keyArgsK K ar pk tp ts = true →
    keyArgsK K ar pk tp' (subst_types sub ts) = true
  | [], _ => by simp [subst_types, keyArgsK]
  | t :: ts, h => by
    simp only [keyArgsK, subst_types, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨hc, hk⟩, ht⟩, hs⟩ := h
    exact ⟨⟨⟨closedK_subst sub hc, by rw [erase_subst_closedK sub hc]; exact hk⟩, keyOkK_subst ht⟩,
      keyArgsK_subst hs⟩
end

end

/-- `keyOkK_subst` at `zip_params`: substituting types of `keyOkK` at `tp'` for the type parameters
`xs`, where the other type parameters of `tp` are of `tp'`. -/
theorem keyOkK_subst_zip {K : EncCfg} {ar : Id → Option Nat} {pk : Kind} {tp tp' : Id → Bool}
    {xs : List Id} {us : List Ty} (htp : ∀ a, tp a = true → tp' a = true)
    (hus : ∀ u ∈ us, keyOkK K ar pk tp' u = true) {t : Ty} (h : keyOkK K ar pk tp t = true) :
    keyOkK K ar pk tp' (subst_type (zip_params xs us) t) = true := by
  refine keyOkK_subst _ (fun a ha => ?_) h
  simp only [subst_type]
  split
  · rename_i u hu; exact hus u (ctx_type_zip_mem_K hu)
  · simpa only [keyOkK] using htp a ha

theorem keyOkKs_subst_zip {K : EncCfg} {ar : Id → Option Nat} {pk : Kind} {tp tp' : Id → Bool}
    {xs : List Id} {us : List Ty} (htp : ∀ a, tp a = true → tp' a = true)
    (hus : ∀ u ∈ us, keyOkK K ar pk tp' u = true) {ts : List Ty} (h : keyOkKs K ar pk tp ts = true) :
    keyOkKs K ar pk tp' (subst_types (zip_params xs us) ts) = true := by
  refine keyOkKs_subst _ (fun a ha => ?_) h
  simp only [subst_type]
  split
  · rename_i u hu; exact hus u (ctx_type_zip_mem_K hu)
  · simpa only [keyOkK] using htp a ha

section
variable {K K' : EncCfg} {ar : Id → Option Nat} {pk pk' : Kind} {tp : Id → Bool} (hg : K.gen = K'.gen)
  (hpk : foK pk = false)
include hg hpk

set_option linter.unusedSectionVars false in
mutual
/-- Where `pk` has functions, `keyOkK` asks no type arguments of the sorts whose kinds don't hold them, so it
holds at any configuration with the same sorts with type parameters and at any kind of type parameters. -/
theorem keyOkK_of_nonFo : ∀ {t : Ty}, keyOkK K ar pk tp t = true → keyOkK K' ar pk' tp t = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp [keyOkK]
  | .TypeParameter _, h => by simpa only [keyOkK] using h
  | .TupleType ts, h => by simp only [keyOkK] at h ⊢; exact keyOkKs_of_nonFo h
  | .SetType t, h => by simp only [keyOkK] at h ⊢; exact keyOkK_of_nonFo h
  | .RefinementType _ t _, h => by simp only [keyOkK] at h ⊢; exact keyOkK_of_nonFo h
  | .MapType k v, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_of_nonFo h.1, keyOkK_of_nonFo h.2⟩
  | .SigmaType ps t, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢; exact ⟨keyOkKP_of_nonFo h.1, keyOkK_of_nonFo h.2⟩
  | .ADTType s ts, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← hg]
    by_cases hs : K.gen s
    · simp only [hs, ↓reduceIte] at h ⊢; exact keyOkKs_of_nonFo h.2
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, hpk, Bool.false_and, Bool.or_false] at h ⊢
      simp only [h.2, Bool.true_or]
theorem keyOkKs_of_nonFo : ∀ {ts : List Ty}, keyOkKs K ar pk tp ts = true → keyOkKs K' ar pk' tp ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [keyOkKs, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_of_nonFo h.1, keyOkKs_of_nonFo h.2⟩
theorem keyOkKP_of_nonFo : ∀ {ps : List Param}, keyOkKP K ar pk tp ps = true → keyOkKP K' ar pk' tp ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [keyOkKP, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_of_nonFo h.1, keyOkKP_of_nonFo h.2⟩
end
end

section
variable {K K' : EncCfg} {ar : Id → Option Nat} {pk : Kind} {tp : Id → Bool} (hg : K.gen = K'.gen)
  (hk : ∀ t, closedK t = true → kindEq (kindOf K (erase t)) pk = true → kindOf K' (erase t) = kindOf K (erase t))
include hg hk

set_option linter.unusedSectionVars false in
mutual
/-- `keyOkK` at another configuration with the same sorts with type parameters, which gives the type
arguments of the other sorts the same kinds where they are of the kind `pk`. -/
theorem keyOkK_congr : ∀ {t : Ty}, keyOkK K ar pk tp t = true → keyOkK K' ar pk tp t = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp [keyOkK]
  | .TypeParameter _, h => by simpa only [keyOkK] using h
  | .TupleType ts, h => by simp only [keyOkK] at h ⊢; exact keyOkKs_congr h
  | .SetType t, h => by simp only [keyOkK] at h ⊢; exact keyOkK_congr h
  | .RefinementType _ t _, h => by simp only [keyOkK] at h ⊢; exact keyOkK_congr h
  | .MapType k v, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_congr h.1, keyOkK_congr h.2⟩
  | .SigmaType ps t, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢; exact ⟨keyOkKP_congr h.1, keyOkK_congr h.2⟩
  | .ADTType s ts, h => by
    simp only [keyOkK, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← hg]
    by_cases hs : K.gen s
    · simp only [hs, ↓reduceIte] at h ⊢; exact keyOkKs_congr h.2
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      exact h.2.imp id fun h => ⟨h.1, keyArgsK_congr h.2⟩
theorem keyOkKs_congr : ∀ {ts : List Ty}, keyOkKs K ar pk tp ts = true → keyOkKs K' ar pk tp ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [keyOkKs, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_congr h.1, keyOkKs_congr h.2⟩
theorem keyOkKP_congr : ∀ {ps : List Param}, keyOkKP K ar pk tp ps = true → keyOkKP K' ar pk tp ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [keyOkKP, Bool.and_eq_true] at h ⊢; exact ⟨keyOkK_congr h.1, keyOkKP_congr h.2⟩
theorem keyArgsK_congr : ∀ {ts : List Ty}, keyArgsK K ar pk tp ts = true → keyArgsK K' ar pk tp ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [keyArgsK, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨hc, he⟩, ht⟩, hs⟩ := h
    exact ⟨⟨⟨hc, by rw [hk t hc he]; exact he⟩, keyOkK_congr ht⟩, keyArgsK_congr hs⟩
end
end

end Inox.Encoded
