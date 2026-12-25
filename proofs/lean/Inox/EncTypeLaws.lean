/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncTypes
public import Inox.Typing
import all Inox.Semantics

@[expose] public section


/-!
# How the encoding of types meets the typing of expressions

The laws of `encTy` that the typing of encoded expressions needs: it commutes with the
substitution of type parameters (`subst_encTy`) and with the contexts of variables, it keeps the
types with an equality (`eq_type_encTy`), where the encoded program gives the sorts the
equalities of the input. Types with an equality stay so under erasure, and under substitutions of
types with an equality.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Lengths and contexts -/

theorem substTys_length (s : List Param) : ∀ ts : List Ty, (subst_types s ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [subst_types, substTys_length s ts]

theorem eraseAll_length : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, eraseAll_length ts]

theorem encTys_len (N : Names) : ∀ ts : List Ty, (encTys N ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [encTys, encTys_len N ts]

theorem ctx_type_encParams (N : Names) (x : Id) : ∀ ps : List Param,
    ctx_type (encParams N ps) x = (ctx_type ps x).map (encTy N)
  | [] => by simp [encParams, ctx_type]
  | .Param y t :: ps => by
    simp only [encParams, ctx_type]
    by_cases h : x = y
    · simp [h]
    · simp [h, ctx_type_encParams N x ps]

theorem param_types_encParams (N : Names) : ∀ ps : List Param,
    param_types (encParams N ps) = encTys N (param_types ps)
  | [] => by simp [encParams, param_types, encTys]
  | .Param _ _ :: ps => by simp [encParams, param_types, encTys, param_types_encParams N ps]

theorem encParams_zip (N : Names) : ∀ (ids : List Id) (ts : List Ty),
    encParams N (zip_params ids ts) = zip_params ids (encTys N ts)
  | [], _ => by simp [zip_params, encParams]
  | _ :: _, [] => by simp [zip_params, encParams, encTys]
  | x :: ids, t :: ts => by simp [zip_params, encParams, encTys, encParams_zip N ids ts]

theorem encParams_append (N : Names) : ∀ ps qs : List Param,
    encParams N (append_params ps qs) = append_params (encParams N ps) (encParams N qs)
  | [], _ => by simp [append_params, encParams]
  | .Param _ _ :: ps, qs => by simp [append_params, encParams, encParams_append N ps qs]

theorem type_at_encTys (N : Names) : ∀ (ts : List Ty) (i : Int),
    type_at (encTys N ts) i = (type_at ts i).map (encTy N)
  | [], _ => by simp [type_at, encTys]
  | t :: ts, i => by
    simp only [encTys, type_at]
    by_cases h : i = 1
    · simp [h]
    · simp [h, type_at_encTys N ts (i - 1)]

/-! ## Substitution -/

mutual
/-- Substituting the encodings of types for the type parameters of the encoding of a type gives
the encoding of the substitution. -/
theorem subst_encTy (N : Names) (s : List Param) : ∀ t : Ty,
    subst_type (encParams N s) (encTy N t) = encTy N (subst_type s t)
  | .TypeParameter x => by
    simp only [encTy, subst_type, ctx_type_encParams]
    cases ctx_type s x <;> simp [encTy]
  | .BagType t => by
    simp only [encTy, subst_type, subst_types, subst_encTy N s t]
  | .TupleType ts => by simp only [encTy, subst_type, subst_encTys N s ts]
  | .SetType t => by simp only [encTy, subst_type, subst_encTy N s t]
  | .MapType k v => by simp only [encTy, subst_type, subst_encTy N s k, subst_encTy N s v]
  | .FunctionType ts t => by
    simp only [encTy, subst_type, subst_encTys N s ts, subst_encTy N s t]
  | .ADTType _ ts => by simp only [encTy, subst_type, subst_encTys N s ts]
  | .RefinementType _ t _ => by simp only [encTy, subst_type, subst_encTy N s t]
  | .PiType ps t => by
    simp only [encTy, subst_type, subst_encParams N s ps, subst_encTy N s t]
  | .SigmaType ps t => by
    simp only [encTy, subst_type, subst_encParams N s ps, subst_encTy N s t, encTys_append, encTys]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp [encTy, subst_type]
theorem subst_encTys (N : Names) (s : List Param) : ∀ ts : List Ty,
    subst_types (encParams N s) (encTys N ts) = encTys N (subst_types s ts)
  | [] => by simp [encTys, subst_types]
  | t :: ts => by simp only [encTys, subst_types, subst_encTy N s t, subst_encTys N s ts]
theorem subst_encParams (N : Names) (s : List Param) : ∀ ps : List Param,
    subst_params (encParams N s) (encParams N ps) = encTys N (subst_params s ps)
  | [] => by simp [encParams, encTys, subst_params]
  | .Param _ t :: ps => by
    simp only [encParams, encTys, subst_params, subst_encTy N s t, subst_encParams N s ps]
end

/-- The type of the encoding of an annotation, after substitution and erasure. -/
theorem erase_subst_enc (N : Names) (s : List Param) (t : Ty) :
    erase (subst_type (encParams N s) (encTy N t)) = encTy N (erase (subst_type s t)) := by
  rw [subst_encTy, erase_enc]

theorem eraseAll_subst_enc (N : Names) (s : List Param) (ts : List Ty) :
    erase_all (subst_types (encParams N s) (encTys N ts)) = encTys N (erase_all (subst_types s ts)) := by
  rw [subst_encTys, erase_all_enc]

/-! ## Types with an equality -/

theorem ids_fit_congr : ∀ (xs : List Id) {ts us : List Ty}, ts.length = us.length →
    ids_fit xs ts = ids_fit xs us
  | [], _, _, _ => by simp [ids_fit]
  | _ :: _, [], [], _ => rfl
  | _ :: xs, _ :: ts, _ :: us, h => by simp only [ids_fit]; exact ids_fit_congr xs (by simpa using h)
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp at h

theorem arity_congr (ss : List ADTSort) (s : Id) {ts us : List Ty} (h : ts.length = us.length) :
    sort_arity_fits ss s ts = sort_arity_fits ss s us := by
  unfold sort_arity_fits; split
  · exact ids_fit_congr _ h
  · rfl

section EqType
variable {ss : List ADTSort} {es : List Id} {sets : Bool}

mutual
/-- A type with an equality has one after a substitution of types with an equality for its type
parameters. -/
theorem eq_type_subst (s : List Param) (hs : ∀ x u, ctx_type s x = some u → eq_type ss es sets u = true) :
    ∀ t : Ty, eq_type ss es sets t = true → eq_type ss es sets (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    split
    · rename_i u hu; exact hs x u hu
    · simp [eq_type]
  | .BagType t, h => by
    simp only [eq_type, subst_type] at h ⊢; exact eq_type_subst s hs t h
  | .SetType t, h => by
    simp only [eq_type, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨h.1, eq_type_subst s hs t h.2⟩
  | .MapType k w, h => by
    simp only [eq_type, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, eq_type_subst s hs k h.2.1, eq_type_subst s hs w h.2.2⟩
  | .TupleType ts, h => by
    simp only [eq_type, subst_type] at h ⊢; exact eq_types_subst s hs ts h
  | .ADTType srt ts, h => by
    simp only [eq_type, subst_type, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨hm, ha⟩, hts⟩
    · exact .inl h
    · exact .inr ⟨⟨hm, by rw [arity_congr ss srt (substTys_length s ts)]; exact ha⟩,
        eq_types_subst s hs ts hts⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [eq_type] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [eq_type, subst_type]
theorem eq_types_subst (s : List Param) (hs : ∀ x u, ctx_type s x = some u → eq_type ss es sets u = true) :
    ∀ ts : List Ty, eq_types ss es sets ts = true → eq_types ss es sets (subst_types s ts) = true
  | [], _ => by simp [eq_types, subst_types]
  | t :: ts, h => by
    simp only [eq_types, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨eq_type_subst s hs t h.1, eq_types_subst s hs ts h.2⟩
end

mutual
theorem eq_type_erase : ∀ t : Ty, eq_type ss es sets t = true → eq_type ss es sets (erase t) = true
  | .BagType t, h => by
    simp only [eq_type, erase] at h ⊢; exact eq_type_erase t h
  | .SetType t, h => by
    simp only [eq_type, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, eq_type_erase t h.2⟩
  | .MapType k w, h => by
    simp only [eq_type, erase, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, eq_type_erase k h.2.1, eq_type_erase w h.2.2⟩
  | .TupleType ts, h => by
    simp only [eq_type, erase] at h ⊢; exact eq_types_erase ts h
  | .ADTType srt ts, h => by
    simp only [eq_type, erase, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨hm, ha⟩, hts⟩
    · exact .inl h
    · exact .inr ⟨⟨hm, by rw [arity_congr ss srt (eraseAll_length ts)]; exact ha⟩, eq_types_erase ts hts⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [eq_type] at h
  | .TypeParameter _, h | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h => by
    simpa [erase] using h
theorem eq_types_erase : ∀ ts : List Ty, eq_types ss es sets ts = true →
    eq_types ss es sets (erase_all ts) = true
  | [], _ => by simp [eq_types, erase_all]
  | t :: ts, h => by
    simp only [eq_types, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨eq_type_erase t h.1, eq_types_erase ts h.2⟩
end

end EqType

section EqEnc
variable {N : Names} {ss ss' : List ADTSort} {es es' : List Id} {sets : Bool}

mutual
/-- The encoding of a type with an equality has one in the encoded program, where the sorts with
an equality, or with fields that have one, still do, of the same type parameters, and the sort of
the encoded bags has an equality. -/
theorem eq_type_encTy (hW : (sets && sort_has_equality ss' N.wbag) = true)
    (hE : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hA : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true) :
    ∀ t : Ty, eq_type ss es sets t = true → eq_type ss' es' sets (encTy N t) = true
  | .BagType _, _ => by simp only [encTy, eq_type, hW, Bool.true_or]
  | .SetType t, h => by
    simp only [eq_type, encTy, Bool.and_eq_true] at h ⊢; exact ⟨h.1, eq_type_encTy hW hE hM hA t h.2⟩
  | .MapType k w, h => by
    simp only [eq_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, eq_type_encTy hW hE hM hA k h.2.1, eq_type_encTy hW hE hM hA w h.2.2⟩
  | .TupleType ts, h => by
    simp only [eq_type, encTy] at h ⊢; exact eq_types_encTys hW hE hM hA ts h
  | .ADTType srt ts, h => by
    simp only [eq_type, encTy, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨hm, ha⟩, hts⟩
    · exact .inl ⟨h.1, hE _ h.2⟩
    · exact .inr ⟨⟨hM _ hm, hA _ _ ha⟩, eq_types_encTys hW hE hM hA ts hts⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [eq_type] at h
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [encTy, eq_type]
theorem eq_types_encTys (hW : (sets && sort_has_equality ss' N.wbag) = true)
    (hE : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hA : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true) :
    ∀ ts : List Ty, eq_types ss es sets ts = true → eq_types ss' es' sets (encTys N ts) = true
  | [], _ => by simp [eq_types, encTys]
  | t :: ts, h => by
    simp only [eq_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨eq_type_encTy hW hE hM hA t h.1, eq_types_encTys hW hE hM hA ts h.2⟩
end

mutual
/-- The encoding of a comparable type is comparable in the encoded program, where the comparable
sorts still are, and the sort of the encoded bags is. -/
theorem comparable_encTy (hW : mem_id N.wbag es' = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true) :
    ∀ t : Ty, comparable_type es t = true → comparable_type es' (encTy N t) = true
  | .BagType t, h => by
    simp only [comparable_type] at h
    simp only [encTy, comparable_type, comparable_types, hW, comparable_encTy hW hM t h, Bool.and_self]
  | .SetType t, h => by
    simp only [comparable_type, encTy] at h ⊢; exact comparable_encTy hW hM t h
  | .MapType k w, h => by
    simp only [comparable_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨comparable_encTy hW hM k h.1, comparable_encTy hW hM w h.2⟩
  | .TupleType ts, h => by
    simp only [comparable_type, encTy] at h ⊢; exact comparable_encTys hW hM ts h
  | .ADTType srt ts, h => by
    simp only [comparable_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨hM _ h.1, comparable_encTys hW hM ts h.2⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [comparable_type] at h
  | .PropType, _ | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _
  | .CharType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ => by simp [encTy, comparable_type]
theorem comparable_encTys (hW : mem_id N.wbag es' = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true) :
    ∀ ts : List Ty, comparable_types es ts = true → comparable_types es' (encTys N ts) = true
  | [], _ => by simp [comparable_types, encTys]
  | t :: ts, h => by
    simp only [comparable_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨comparable_encTy hW hM t h.1, comparable_encTys hW hM ts h.2⟩
end

mutual
/-- The encoding of a type that holds no bags nor data of a sort with an equality is one in the
encoded program, where the sorts of such data still are. -/
theorem fo_encTy (hM : ∀ s, sort_has_equality ss s = false → mem_id s es = true →
      sort_has_equality ss' s = false ∧ mem_id s es' = true) :
    ∀ t : Ty, fo_type ss es t = true → fo_type ss' es' (encTy N t) = true
  | .SetType t, h | .RefinementType _ t _, h => by
    simp only [fo_type, encTy] at h ⊢; exact fo_encTy hM t h
  | .MapType k w, h => by
    simp only [fo_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨fo_encTy hM k h.1, fo_encTy hM w h.2⟩
  | .TupleType ts, h => by
    simp only [fo_type, encTy] at h ⊢; exact fo_encTys hM ts h
  | .ADTType srt ts, h => by
    simp only [fo_type, encTy, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨hM _ h.1.1 h.1.2, fo_encTys hM ts h.2⟩
  | .BagType _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [fo_type] at h
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _
  | .CharType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ => by simp [encTy, fo_type]
theorem fo_encTys (hM : ∀ s, sort_has_equality ss s = false → mem_id s es = true →
      sort_has_equality ss' s = false ∧ mem_id s es' = true) :
    ∀ ts : List Ty, fo_types ss es ts = true → fo_types ss' es' (encTys N ts) = true
  | [], _ => by simp [fo_types, encTys]
  | t :: ts, h => by
    simp only [fo_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨fo_encTy hM t h.1, fo_encTys hM ts h.2⟩
end

mutual
/-- The values of a type with an equality hold no functions, if the sorts with an equality of their
own have no type parameters, and these and the sorts whose fields have an equality are comparable,
for a type whose encoding is declared. -/
theorem comparable_of_eq (hS : ∀ s d, lookup_sort ss s = .Ok d → lookup_sort ss' s = .Ok d)
    (hE : ∀ s n ps i e, lookup_sort ss s = .Ok (.Sort n ps i (some e)) → ps = [] ∧ mem_id s es' = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true) :
    ∀ t : Ty, eq_type ss es sets t = true → declared_type ss' (encTy N t) = true →
      comparable_type es' t = true
  | .BagType t, h, hd => by
    simp only [eq_type] at h
    simp only [encTy, declared_type, declared_types, Bool.and_true, Bool.and_eq_true] at hd
    simp only [comparable_type]; exact comparable_of_eq hS hE hM t h hd.2
  | .SetType t, h, hd => by
    simp only [eq_type, Bool.and_eq_true] at h
    simp only [encTy, declared_type] at hd
    simp only [comparable_type]; exact comparable_of_eq hS hE hM t h.2 hd
  | .MapType k w, h, hd => by
    simp only [eq_type, Bool.and_eq_true] at h
    simp only [encTy, declared_type, Bool.and_eq_true] at hd
    simp only [comparable_type, Bool.and_eq_true]
    exact ⟨comparable_of_eq hS hE hM k h.2.1 hd.1, comparable_of_eq hS hE hM w h.2.2 hd.2⟩
  | .TupleType ts, h, hd => by
    simp only [eq_type] at h
    simp only [encTy, declared_type] at hd
    simp only [comparable_type]; exact comparables_of_eq hS hE hM ts h hd
  | .ADTType s ts, h, hd => by
    simp only [eq_type, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [encTy, declared_type, Bool.and_eq_true] at hd
    simp only [comparable_type, Bool.and_eq_true]
    rcases h with ⟨-, h⟩ | ⟨⟨hm, -⟩, hts⟩
    · simp only [sort_has_equality] at h
      split at h
      · rename_i n ps i e hl
        split at h
        · obtain ⟨rfl, hm⟩ := hE _ _ _ _ _ hl
          have ha := hd.1
          rw [hS _ _ hl] at ha
          cases ts with
          | nil => exact ⟨hm, by simp [comparable_types]⟩
          | cons => simp [same_arity, encTys] at ha
        · cases h
      · cases h
    · exact ⟨hM _ hm, comparables_of_eq hS hE hM ts hts hd.2⟩
  | .FunctionType _ _, h, _ | .RefinementType _ _ _, h, _
  | .PiType _ _, h, _ | .SigmaType _ _, h, _ | .PropType, h, _ => by simp [eq_type] at h
  | .TypeParameter _, _, _ | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _
  | .CharType, _, _ | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ => by simp [comparable_type]
theorem comparables_of_eq (hS : ∀ s d, lookup_sort ss s = .Ok d → lookup_sort ss' s = .Ok d)
    (hE : ∀ s n ps i e, lookup_sort ss s = .Ok (.Sort n ps i (some e)) → ps = [] ∧ mem_id s es' = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true) :
    ∀ ts : List Ty, eq_types ss es sets ts = true → declared_types ss' (encTys N ts) = true →
      comparable_types es' ts = true
  | [], _, _ => by simp [comparable_types]
  | t :: ts, h, hd => by
    simp only [eq_types, Bool.and_eq_true] at h
    simp only [encTys, declared_types, Bool.and_eq_true] at hd
    simp only [comparable_types, Bool.and_eq_true]
    exact ⟨comparable_of_eq hS hE hM t h.1 hd.1, comparables_of_eq hS hE hM ts h.2 hd.2⟩
end

end EqEnc

/-! ## The types of the encoder's terms -/

section Blocks
variable {N : Names} {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt' : List Inst}
  {sub' c : List Param} {inv bi eq : Id} {A t : Ty}

/-- A leaf of the trees of the elements of the type `t`, of the type argument `A` that is `t` once
substituted. -/
theorem leaf_typed (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t)
    (hI : invariant_ok ss' gt' N.bag [encTy N t] = true) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.leaf [A] []) =
      some (.ADTType N.bag [encTy N t]) := by
  obtain ⟨_, hbag, hleaf⟩ := hS
  simp [type_of, subst_types, erase_all, hA, ctor_sort, hleaf, field_types, hbag, type_of_list, hI,
    sort_has_equality, param_types, equality_ok, same_arity]

theorem node_typed (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t) (he : erase (encTy N t) = encTy N t)
    (hI : invariant_ok ss' gt' N.bag [encTy N t] = true) {a l r : Expr}
    (ha : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c a = some .IntegerType)
    (hl : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c l = some (.ADTType N.bag [encTy N t]))
    (hr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c r = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.node [A] [a, l, r]) =
      some (.ADTType N.bag [encTy N t]) := by
  obtain ⟨_, hnode, _⟩ := hP
  obtain ⟨_, hbag, _⟩ := hS
  rw [type_of]
  simp [subst_types, erase_all, hA, ctor_sort, hnode, field_types, hbag, type_of_list, hI,
    sort_has_equality, param_types, subst_type, zip_params, ctx_type, erase, he, ha, hl, hr, equality_ok, same_arity]

theorem elem_typed (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t) (he : erase (encTy N t) = encTy N t)
    (hI : invariant_ok ss' gt' N.bag [encTy N t] = true) {k m : Expr}
    (hk : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c k = some (encTy N t))
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.elem [A] [k, m]) =
      some (.ADTType N.bag [encTy N t]) := by
  obtain ⟨_, _, helem⟩ := hP
  obtain ⟨_, hbag, _⟩ := hS
  rw [type_of]
  simp [subst_types, erase_all, hA, ctor_sort, helem, field_types, hbag, type_of_list, hI,
    sort_has_equality, param_types, subst_type, zip_params, ctx_type, erase, he, hk, hm, equality_ok, same_arity]

theorem wrap_typed (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t) (he : erase (encTy N t) = encTy N t)
    (hE : eq_type ss' (eq_sorts cs' ss' true) true (.ADTType N.bag [encTy N t]) = true)
    (hQ : equality_ok ss' gt' N.wbag [encTy N t] [.ADTType N.bag [encTy N t]] = true) {tr : Expr}
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.wrap [A] [tr]) =
      some (.ADTType N.wbag [encTy N t]) := by
  obtain ⟨hwrap, hwbag⟩ := hW
  rw [type_of]
  simp [subst_types, erase_all, hA, ctor_sort, hwrap, field_types, hwbag, type_of_list,
    sort_has_equality, param_types, subst_type, zip_params, ctx_type, erase, he, htr, invariant_ok,
    eq_types, hE, hQ, same_arity]

end Blocks

end Inox.Encoded
