/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountsEnc
public import Inox.CountBridge
import all Inox.Semantics

@[expose] public section

/-!
# The encoder of bags keeps the counts at a depth that is always deep enough

Where each sort is of `sortOk` and the encoded program has no count for the encoder's bags, the
input and the encoded program agree on which sorts `count_upto` may count (`noCount_enc`), on the
depths of these sorts (`sortDepths_enc`, as both iterations reach their fixed points), and so on
the depths of a type and of its encoding (`keyDepth_enc`). `boundedCount_enc` concludes that they
count the values of a type and of its encoding alike at these depths.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section
variable {N : Names} {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
  {cs' : List Constructor}

theorem countless_enc : ∀ t : Ty, countlessField (encTy N t) = countlessField t
  | .BagType _ | .TupleType _ | .SetType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [encTy, countlessField]

theorem any_countless_enc : ∀ ts : List Ty,
    (encTys N ts).any countlessField = ts.any countlessField
  | [] => rfl
  | t :: ts => by simp only [encTys, List.any_cons, countless_enc, any_countless_enc ts]

theorem noCount_any (Q : List ADTSort) (D : List Constructor) (s : Id) :
    noCount Q D s = ((countView Q s).isNone ||
      ((sortCtors D s).map ctorTypes).any fun ts => ts.any countlessField) := by
  simp [noCount, List.any_map, Function.comp_def]

/-- The two programs agree on the sorts that `count_upto` may count. -/
theorem noCount_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true) (s : Id) :
    noCount ss' cs' s = noCount ss cs s := by
  have hs := H s
  simp only [sortOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
  · rw [h0, h1]
  · rw [noCount_any, noCount_any, hv, tyssBeq_eq hc]
    simp only [List.any_map, Function.comp_def, any_countless_enc]

theorem ctorsDepth_filter {Q : List ADTSort} {C : List Constructor} {D : Id → Option Nat} {s : Id} :
    ∀ xs : List Constructor, ctorsDepth Q C D s xs = ctorsDepth Q C D s (sortCtors xs s)
  | [] => rfl
  | .Constructor i s2 fs :: xs => by
    by_cases hs : s2 = s
    · have hf : sortCtors (.Constructor i s2 fs :: xs) s = .Constructor i s2 fs :: sortCtors xs s := by
        simp [sortCtors, ctorSortId, hs]
      rw [hf]; simp only [ctorsDepth, hs, ↓reduceIte]; rw [ctorsDepth_filter xs]
    · have hf : sortCtors (.Constructor i s2 fs :: xs) s = sortCtors xs s := by
        simp [sortCtors, ctorSortId, hs]
      rw [hf]; simp only [ctorsDepth, hs, ↓reduceIte]; exact ctorsDepth_filter xs

variable {D D' : Id → Option Nat}

mutual
/-- The depth of the encoding of a type in the encoded program is that of the type in the input,
where the two agree on the depths of the sorts that may be counted. -/
theorem keyDepth_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true) (hw : noCount ss' cs' N.wbag = true)
    (hD : ∀ s, noCount ss cs s = false → D' s = D s) :
    ∀ t : Ty, Semantics.keyDepth ss' cs' D' (encTy N t) = Semantics.keyDepth ss cs D t
  | .TupleType ts => by simp only [encTy, Semantics.keyDepth]; exact keysDepth_enc H hw hD ts
  | .SetType u => by simp only [encTy, Semantics.keyDepth]; exact keyDepth_enc H hw hD u
  | .MapType u w => by
    simp only [encTy, Semantics.keyDepth]; rw [keyDepth_enc H hw hD u, keyDepth_enc H hw hD w]
  | .BagType u => by simp only [encTy, Semantics.keyDepth, hw, ↓reduceIte]
  | .ADTType s ts => by
    simp only [encTy, Semantics.keyDepth, noCount_enc H s]
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte, Bool.false_eq_true]
      rw [hD s (by simpa using hn), keysDepth_enc H hw hD ts]
  | .RefinementType _ u _ => by simp only [encTy, Semantics.keyDepth]; exact keyDepth_enc H hw hD u
  | .SigmaType ps u => by
    simp only [encTy, Semantics.keyDepth]; rw [paramsKeyDepth_enc H hw hD ps, keyDepth_enc H hw hD u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .FunctionType _ _ | .PropType | .PiType _ _ => by simp only [encTy, Semantics.keyDepth]
theorem keysDepth_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (hD : ∀ s, noCount ss cs s = false → D' s = D s) :
    ∀ ts : List Ty, Semantics.keysDepth ss' cs' D' (encTys N ts) = Semantics.keysDepth ss cs D ts
  | [] => by simp only [encTys, Semantics.keysDepth]
  | t :: ts => by
    simp only [encTys, Semantics.keysDepth]; rw [keyDepth_enc H hw hD t, keysDepth_enc H hw hD ts]
theorem paramsKeyDepth_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (hD : ∀ s, noCount ss cs s = false → D' s = D s) :
    ∀ ps : List Param, Semantics.paramsKeyDepth ss' cs' D' (encParams N ps) = Semantics.paramsKeyDepth ss cs D ps
  | [] => by simp only [encParams, Semantics.paramsKeyDepth]
  | .Param _ t :: ps => by
    simp only [encParams, Semantics.paramsKeyDepth]; rw [keyDepth_enc H hw hD t, paramsKeyDepth_enc H hw hD ps]
end

theorem ctorsDepth_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (hD : ∀ s, noCount ss cs s = false → D' s = D s)
    (s : Id) : ∀ (xs' xs : List Constructor),
      xs'.map ctorTypes = xs.map (fun x => encTys N (ctorTypes x)) →
      (∀ x ∈ xs', ctorSortId x = s) → (∀ x ∈ xs, ctorSortId x = s) →
      ctorsDepth ss' cs' D' s xs' = ctorsDepth ss cs D s xs
  | [], [], _, _, _ => rfl
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    simp only [ctorsDepth, e, e', ↓reduceIte]
    rw [hm.1, keysDepth_enc H hw hD, ctorsDepth_enc H hw hD s xs' xs hm.2
      (fun x hx => hs' x (List.mem_cons_of_mem _ hx)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
  | [], _ :: _, hm, _, _ | _ :: _, [], hm, _, _ => by simp at hm

/-- The two programs iterate the depths of the sorts that may be counted alike. -/
theorem iterDepths_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) :
    ∀ n s, noCount ss cs s = false → iterDepths ss' cs' n s = iterDepths ss cs n s
  | 0, _, _ => rfl
  | n + 1, s, hn => by
    simp only [iterDepths, stepDepths]
    have hs := H s
    simp only [sortOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hn,
      Bool.false_and, Bool.false_eq_true, false_or] at hs
    rw [ctorsDepth_filter, ctorsDepth_filter (Q := ss),
      ctorsDepth_enc H hw (iterDepths_enc H hw n) s _ _ (tyssBeq_eq hs.2)
        (fun x hx => by simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)
        (fun x hx => by simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2)]

/-- The two programs give the sorts that may be counted the same depths. -/
theorem sortDepths_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (s : Id) (hn : noCount ss cs s = false) :
    sortDepths ss' cs' s = sortDepths ss cs s := by
  have hn' : noCount ss' cs' s = false := by rw [noCount_enc H s, hn]
  rw [sortDepths_fixed (ss := ss') (cs := cs') (ss.length + ss'.length + 1) (by omega) s hn',
    iterDepths_enc H hw _ s hn,
    ← sortDepths_fixed (ss := ss) (cs := cs) (ss.length + ss'.length + 1) (by omega) s hn]

/-- The input and the encoded program count the values of a type and of its encoding alike, at the
depth that is always deep enough. -/
theorem boundedCount_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (c : Int) (t : Ty) :
    boundedCount ss' cs' c (encTy N t) = boundedCount ss cs c t := by
  simp only [boundedCount]
  rw [keyDepth_enc H hw (fun s hn => sortDepths_enc H hw s hn)]
  cases Semantics.keyDepth ss cs (sortDepths ss cs) t with
  | none => rfl
  | some d => exact count_enc H hw _ c t

end

/-- Where `countsCheck` holds, the input and the encoded program count the values of each type and
of its encoding alike at the depth that is always deep enough. -/
theorem countsCheck_bounded {N : Names} {ss : List ADTSort} {cs : List Constructor}
    {ss' : List ADTSort} {cs' : List Constructor} (h : countsCheck N ss cs ss' cs' = true)
    {t t' : Ty} (ht : erase t' = encTy N (erase t)) (c : Int) :
    boundedCount ss cs c (erase t) = boundedCount ss' cs' c (erase t') := by
  have hw : noCount ss' cs' N.wbag = true := by
    simp only [countsCheck, Bool.and_eq_true] at h; exact h.1
  rw [ht, boundedCount_enc (countsCheck_sortOk h) hw]

/-- Where `countsCheck` holds, the input and the encoded program count the values of each type and
of its encoding alike, as `keys_cover` counts them. -/
theorem countsCheck_count {N : Names} {ss : List ADTSort} {cs : List Constructor}
    {ss' : List ADTSort} {cs' : List Constructor} (h : countsCheck N ss cs ss' cs' = true)
    {t t' : Ty} (ht : erase t' = encTy N (erase t)) (c : Int) :
    bounded_count ss cs c (erase t) = bounded_count ss' cs' c (erase t') := by
  rw [bounded_count_eq, bounded_count_eq, countsCheck_bounded h ht]

/-- Where `countsCheckP` holds of the input `Ps` and the encoded program `P`, `keys_cover` counts
the keys of a type in `Ps` as it counts those of a type that encodes it in `P`. -/
theorem countsCheck_keys {N : Names} {Ps P : Program} (h : countsCheckP N Ps P = true)
    {t t' : Ty} (ht : erase t' = encTy N (erase t)) :
    match Ps, P with
    | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ =>
      ∀ c, bounded_count ss cs c (erase t) = bounded_count ss' cs' c (erase t') := by
  cases Ps; cases P
  exact fun c => countsCheck_count h ht c

end Inox.Encoded
