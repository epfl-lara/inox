/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountSorts
public import Inox.EncTypes
public import Inox.ExprEq
import all Inox.Semantics

@[expose] public section

/-!
# The encoder of bags keeps the counts of the values of types

`keys_cover` counts the values of the type of the keys of two maps (`bounded_count`). The encoder
of bags makes a bag a value of its datatype `wbag`, which has an equality, so that it is counted as
having no count, as bags are; it adds the sort of trees `bag`, whose constructors have fields of
integers, and keeps the other sorts, their constructors and the types of their fields up to
`encTy`. `countsCheck` decides this of the sorts and constructors of two programs, and `count_enc`
concludes that the input and the encoded program count the values of a type and of its encoding
alike at every depth (`countsCheck_count`, in `Inox.CountsEncBound`, at that of `keys_cover`).

Each sort of either program is one that neither program counts (`noCount`: the program doesn't
unfold it, as it has an equality or isn't a sort of the program, or one of its constructors has a
field of integers, reals, strings or functions, as the encoder's trees have), or one that both
unfold with the same type parameters, with the constructors of the sort in the same order and the
fields of the encoded program of the encoded types (`sortOk`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Substitutions commute with the encoding of types -/

theorem ctx_type_enc (N : Names) (x : Id) : ∀ σ : List Param,
    ctx_type (encParams N σ) x = (ctx_type σ x).map (encTy N)
  | [] => by simp [encParams, ctx_type]
  | .Param y t :: σ => by
    simp only [encParams, ctx_type]
    by_cases h : x = y
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact ctx_type_enc N x σ

mutual
theorem subst_enc (N : Names) (σ : List Param) : ∀ t : Ty,
    subst_type (encParams N σ) (encTy N t) = encTy N (subst_type σ t)
  | .BagType t => by simp [encTy, subst_type, subst_types, subst_enc N σ t]
  | .TupleType ts => by simp [encTy, subst_type, substs_enc N σ ts]
  | .SetType t => by simp [encTy, subst_type, subst_enc N σ t]
  | .MapType k v => by simp [encTy, subst_type, subst_enc N σ k, subst_enc N σ v]
  | .FunctionType ts t => by simp [encTy, subst_type, substs_enc N σ ts, subst_enc N σ t]
  | .ADTType s ts => by simp [encTy, subst_type, substs_enc N σ ts]
  | .RefinementType y t p => by simp [encTy, subst_type, subst_enc N σ t]
  | .PiType ps t => by simp [encTy, subst_type, substPs_enc N σ ps, subst_enc N σ t]
  | .SigmaType ps t => by
    simp [encTy, subst_type, substPs_enc N σ ps, subst_enc N σ t, encTys_append, encTys]
  | .TypeParameter x => by
    simp only [encTy, subst_type, ctx_type_enc]
    cases ctx_type σ x <;> simp [encTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by
    simp [encTy, subst_type]
theorem substs_enc (N : Names) (σ : List Param) : ∀ ts : List Ty,
    subst_types (encParams N σ) (encTys N ts) = encTys N (subst_types σ ts)
  | [] => by simp [encTys, subst_types]
  | t :: ts => by simp [encTys, subst_types, subst_enc N σ t, substs_enc N σ ts]
theorem substPs_enc (N : Names) (σ : List Param) : ∀ ps : List Param,
    subst_params (encParams N σ) (encParams N ps) = encTys N (subst_params σ ps)
  | [] => by simp [encParams, encTys, subst_params]
  | .Param x t :: ps => by
    simp [encParams, encTys, subst_params, subst_enc N σ t, substPs_enc N σ ps]
end

theorem zip_params_enc (N : Names) : ∀ (xs : List Id) (ts : List Ty),
    zip_params xs (encTys N ts) = encParams N (zip_params xs ts)
  | [], _ => by simp [zip_params, encParams]
  | _ :: _, [] => by simp [zip_params, encTys, encParams]
  | x :: xs, t :: ts => by simp [zip_params, encTys, encParams, zip_params_enc N xs ts]

/-- The types of the fields of the constructors of the encoded program, as `count_ctors` counts
them. -/
theorem fields_enc (N : Names) (σ : List Param) (pts : List Ty) :
    erase_all (subst_types (encParams N σ) (encTys N pts)) =
      encTys N (erase_all (subst_types σ pts)) := by
  rw [substs_enc, erase_all_enc]

/-! ## The check on the sorts of the two programs -/

/-- The types of the lists of lists of types are equal. -/
def tyssBeq : List (List Ty) → List (List Ty) → Bool
  | [], [] => true
  | ts :: tss, us :: uss => tysBeq ts us && tyssBeq tss uss
  | _, _ => false
where
  tysBeq : List Ty → List Ty → Bool
    | [], [] => true
    | t :: ts, u :: us => Inox.tyBeq t u && tysBeq ts us
    | _, _ => false

theorem tyssBeq_eq : ∀ {a b : List (List Ty)}, tyssBeq a b = true → a = b
  | [], [], _ => rfl
  | ts :: tss, us :: uss, h => by
    simp only [tyssBeq, Bool.and_eq_true] at h
    rw [tysBeq_eq h.1, tyssBeq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tyssBeq] at h
where
  tysBeq_eq : ∀ {a b : List Ty}, tyssBeq.tysBeq a b = true → a = b
    | [], [], _ => rfl
    | t :: ts, u :: us, h => by
      simp only [tyssBeq.tysBeq, Bool.and_eq_true] at h
      rw [Inox.tyBeq_eq t u h.1, tysBeq_eq h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [tyssBeq.tysBeq] at h

/-- The input of sorts `ss` and constructors `cs` and the encoded program of sorts `ss'` and
constructors `cs'` count the values of the sort `s` alike: neither counts them, or both unfold it
with the same type parameters, and its constructors in the encoded program have the encoded types
of those of the input. -/
def sortOk (N : Names) (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) (s : Id) : Bool :=
  (noCount ss cs s && noCount ss' cs' s) ||
    (decide (countView ss' s = countView ss s) &&
      tyssBeq ((sortCtors cs' s).map ctorTypes) ((sortCtors cs s).map fun x => encTys N (ctorTypes x)))

/-- The input of sorts `ss` and constructors `cs` and the encoded program of sorts `ss'` and
constructors `cs'` count the values of each type and of its encoding alike: they unfold their
sorts as many times, each of their sorts is of `sortOk`, and the encoded program doesn't count the
values of the encoder's bags. -/
def countsCheck (N : Names) (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) : Bool :=
  noCount ss' cs' N.wbag && (sort_ids ss ++ sort_ids ss').all (sortOk N ss cs ss' cs')

/-! ## Counts of sorts -/

/-- A sort that neither program unfolds is of `sortOk`. -/
theorem sortOk_of_not_mem {N : Names} {ss : List ADTSort} {cs : List Constructor}
    {ss' : List ADTSort} {cs' : List Constructor} {s : Id} (h : s ∉ sort_ids ss)
    (h' : s ∉ sort_ids ss') : sortOk N ss cs ss' cs' s = true := by
  simp [sortOk, noCount, countView_none h, countView_none h']

/-- Every sort is of `sortOk` where `countsCheck` holds. -/
theorem countsCheck_sortOk {N : Names} {ss : List ADTSort} {cs : List Constructor}
    {ss' : List ADTSort} {cs' : List Constructor} (h : countsCheck N ss cs ss' cs' = true) (s : Id) :
    sortOk N ss cs ss' cs' s = true := by
  simp only [countsCheck, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hs : s ∈ sort_ids ss
  · exact h.2 s (List.mem_append_left _ hs)
  by_cases hs' : s ∈ sort_ids ss'
  · exact h.2 s (List.mem_append_right _ hs')
  exact sortOk_of_not_mem hs hs'

/-! ## The simulation -/

section
variable {N : Names} {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
  {cs' : List Constructor}

mutual
/-- The encoded program counts the values of the encoding of a type as the input counts those of
the type, at every depth. -/
theorem count_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true) (hw : noCount ss' cs' N.wbag = true)
    (k c : Int) : ∀ t : Ty, count_upto ss' cs' k c (encTy N t) = count_upto ss cs k c t
  | .TupleType ts => by
    simp only [encTy]; rw [count_upto, count_upto]; exact count_product_enc H hw k c ts
  | .SetType u => by
    simp only [encTy]; rw [count_upto, count_upto, count_enc H hw k c u]
  | .MapType u w => by
    simp only [encTy]; rw [count_upto, count_upto, count_enc H hw k c u, count_enc H hw k c w]
  | .BagType u => by
    simp only [encTy]; rw [count_noCount hw]; simp [count_upto]
  | .ADTType s tps => by
    simp only [encTy]
    have hs := H s
    simp only [sortOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
    · rw [count_noCount h1, count_noCount h0]
    · rw [count_upto, count_upto]
      cases hl : lookup_sort ss s with
      | Ok srt =>
        obtain ⟨i, tparams, inv, eq⟩ := srt
        cases eq with
        | some q =>
          have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
          simp only [countView] at hv'
          split at hv' <;> simp_all
        | none =>
          have hv' : countView ss' s = some tparams := by rw [hv]; simp [countView, hl]
          simp only [countView] at hv'
          split at hv'
          · next i' tparams' inv' hl' =>
            cases hv'
            rw [hl']
            simp only
            rw [count_ctors_filter, count_ctors_filter (ss := ss), zip_params_enc]
            refine count_ctors_enc H hw k c s _ _ _ (tyssBeq_eq hc) ?_ ?_
            · intro x hx; simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
            · intro x hx; simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
          · cases hv'
      | Stuck =>
        have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'
        split at hv' <;> simp_all
      | OutOfFuel =>
        have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'
        split at hv' <;> simp_all
  | .RefinementType y u p => by simp only [encTy]; simp [count_upto]
  | .FunctionType ts u => by simp only [encTy]; simp [count_upto]
  | .PiType ps u => by simp only [encTy]; simp [count_upto]
  | .SigmaType ps u => by simp only [encTy]; simp [count_upto]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [encTy, count_upto]
termination_by t => (k.toNat, 2, sizeOf t)

theorem count_product_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (k c : Int) : ∀ ts : List Ty,
    count_product ss' cs' k c (encTys N ts) = count_product ss cs k c ts
  | [] => by simp only [encTys]; rw [count_product, count_product]
  | t :: ts => by
    simp only [encTys]
    rw [count_product, count_product, count_enc H hw k c t, count_product_enc H hw k c ts]
termination_by ts => (k.toNat, 2, sizeOf ts)

theorem count_ctors_enc (H : ∀ s, sortOk N ss cs ss' cs' s = true)
    (hw : noCount ss' cs' N.wbag = true) (k c : Int) (s : Id) (σ : List Param) :
    ∀ (xs' xs : List Constructor), xs'.map ctorTypes = xs.map (fun x => encTys N (ctorTypes x)) →
      (∀ x ∈ xs', ctorSortId x = s) → (∀ x ∈ xs, ctorSortId x = s) →
      count_ctors ss' cs' k c s (encParams N σ) xs' = count_ctors ss cs k c s σ xs
  | [], [], _, _, _ => by
    rw [count_ctors.eq_def, count_ctors.eq_def]
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: xs)]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte, e, e']
    rw [count_ctors_enc H hw k c s σ xs' xs hm.2 (fun x hx => hs' x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
    rw [hm.1, fields_enc, count_product_enc H hw (k - 1) c]
  | [], _ :: _, hm, _, _ | _ :: _, [], hm, _, _ => by simp at hm
termination_by xs' => (k.toNat, 1, sizeOf xs')
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
end

end

/-- `countsCheck` of the sorts and constructors of two programs. -/
def countsCheckP (N : Names) : Program → Program → Bool
  | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ => countsCheck N ss cs ss' cs'

end Inox.Encoded
