/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountBridge
public import Inox.ExprEq
public import Inox.KeysInf
public import Inox.KeyCount
import all Inox.Semantics

@[expose] public section

/-!
# Two programs with alike sorts count the values of every type alike

`keys_cover` counts the values of the type of the keys of two maps (`bounded_count`) with the
sorts and constructors of the program. Where a program is lowered to another one that keeps the
types of the values (the lowering of quotients keeps the key types of maps), the two count the
keys alike when they count each sort alike: `sameCounts` decides that each sort is one that
neither program counts (`noCount`), or one that both unfold with the same type parameters, with
the constructors of the sort of the same types of fields in the same order (`sameSort`). The names
of the constructors don't matter, as `count_upto` doesn't read them.

The counts are compared for a set `S` of sorts that are alike in both programs (`SameOn`) and
whose fields have types of sorts of `S` (`Closed`), at the types whose sorts are of `S` (`inS`):
the lowering of quotients keeps every sort but the quotients and the sorts that hold one.
`count_same` concludes that the two programs count the values of these types alike at every
depth, `bounded_count_same` at the depth that is always deep enough, and `keysInf_same` that
they count them as infinite alike. With every sort in `S`, `sameCounts` decides the premise
(`sameCounts_count`, `sameCounts_keysInf`).
-/

namespace Inox.CountsSame

open Inox.Semantics

/-- The lists of lists of types are equal. -/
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

/-- The programs of sorts `ss`, `ss'` and constructors `cs`, `cs'` count the values of the sort `s`
alike: neither counts them, or both unfold it with the same type parameters, and its constructors
have the same types of fields in the same order. -/
def sameSort (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) (s : Id) : Bool :=
  (noCount ss cs s && noCount ss' cs' s) ||
    (decide (countView ss' s = countView ss s) &&
      tyssBeq ((sortCtors cs' s).map ctorTypes) ((sortCtors cs s).map ctorTypes))

/-- Every sort of either program is of `sameSort`. -/
def sameCounts (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) : Bool :=
  (sort_ids ss ++ sort_ids ss').all (sameSort ss cs ss' cs')

/-- `sameCounts` of the sorts and constructors of two programs. -/
def sameCountsP : Program → Program → Bool
  | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ => sameCounts ss cs ss' cs'

theorem sameSort_of_not_mem {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
    {cs' : List Constructor} {s : Id} (h : s ∉ sort_ids ss) (h' : s ∉ sort_ids ss') :
    sameSort ss cs ss' cs' s = true := by
  simp [sameSort, noCount, countView_none h, countView_none h']

/-- Every sort is of `sameSort` where `sameCounts` holds. -/
theorem sameCounts_sameSort {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
    {cs' : List Constructor} (h : sameCounts ss cs ss' cs' = true) (s : Id) :
    sameSort ss cs ss' cs' s = true := by
  simp only [sameCounts, List.all_eq_true] at h
  by_cases hs : s ∈ sort_ids ss
  · exact h s (List.mem_append_left _ hs)
  by_cases hs' : s ∈ sort_ids ss'
  · exact h s (List.mem_append_right _ hs')
  exact sameSort_of_not_mem hs hs'

/-! ## Types whose sorts are of a set -/

mutual
/-- The sorts that `count_upto` and the depths of `bounded_count` reach in the type are of `S`. -/
def inS (S : Id → Bool) : Ty → Bool
  | .TupleType ts => inSs S ts
  | .SetType u => inS S u
  | .MapType u w => inS S u && inS S w
  | .ADTType s ts => S s && inSs S ts
  | .RefinementType _ u _ => inS S u
  | .SigmaType ps u => inSp S ps && inS S u
  | _ => true
def inSs (S : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => inS S t && inSs S ts
def inSp (S : Id → Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => inS S t && inSp S ps
end

mutual
theorem inS_true : ∀ t : Ty, inS (fun _ => true) t = true
  | .TupleType ts => by simp only [inS]; exact inSs_true ts
  | .SetType u => by simp only [inS]; exact inS_true u
  | .MapType u w => by simp only [inS, inS_true u, inS_true w, Bool.and_self]
  | .ADTType _ ts => by simp only [inS, inSs_true ts, Bool.and_self]
  | .RefinementType _ u _ => by simp only [inS]; exact inS_true u
  | .SigmaType ps u => by simp only [inS, inSp_true ps, inS_true u, Bool.and_self]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .FunctionType _ _ | .PropType | .PiType _ _ => by simp only [inS]
theorem inSs_true : ∀ ts : List Ty, inSs (fun _ => true) ts = true
  | [] => rfl
  | t :: ts => by simp only [inSs, inS_true t, inSs_true ts, Bool.and_self]
theorem inSp_true : ∀ ps : List Param, inSp (fun _ => true) ps = true
  | [] => rfl
  | .Param _ t :: ps => by simp only [inSp, inS_true t, inSp_true ps, Bool.and_self]
end

section
variable {S : Id → Bool}

theorem inSs_append : ∀ (a b : List Ty), inSs S (append_types a b) = (inSs S a && inSs S b)
  | [], b => by simp only [append_types, inSs, Bool.true_and]
  | t :: a, b => by simp only [append_types, inSs, inSs_append a b, Bool.and_assoc]

theorem inS_of_mem : ∀ {ts : List Ty} {u : Ty}, inSs S ts = true → u ∈ ts → inS S u = true
  | t :: ts, u, h, hm => by
    simp only [inSs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact inS_of_mem h.2 hm

theorem mem_zip_params : ∀ {xs : List Id} {ts : List Ty} {y : Id} {u : Ty},
    Param.Param y u ∈ zip_params xs ts → u ∈ ts
  | [], _, _, _, h => by simp [zip_params] at h
  | _ :: _, [], _, _, h => by simp [zip_params] at h
  | x :: xs, t :: ts, y, u, h => by
    simp only [zip_params, List.mem_cons, Param.Param.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_params h)

theorem ctx_type_mem : ∀ {σ : List Param} {x : Id} {u : Ty}, ctx_type σ x = some u →
    Param.Param x u ∈ σ
  | [], _, _, h => by simp [ctx_type] at h
  | .Param y t :: σ, x, u, h => by
    simp only [ctx_type] at h
    by_cases hx : x = y
    · simp only [hx, ↓reduceDIte, Option.some.injEq] at h; subst h hx; exact List.mem_cons_self
    · simp only [hx, ↓reduceDIte] at h; exact List.mem_cons_of_mem _ (ctx_type_mem h)

mutual
theorem inS_erase : ∀ {t : Ty}, inS S t = true → inS S (erase t) = true
  | .TupleType ts, h => by simp only [inS, erase] at h ⊢; exact inSs_erase h
  | .SetType u, h => by simp only [inS, erase] at h ⊢; exact inS_erase h
  | .MapType u w, h => by
    simp only [inS, erase, Bool.and_eq_true] at h ⊢; exact ⟨inS_erase h.1, inS_erase h.2⟩
  | .ADTType _ ts, h => by
    simp only [inS, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, inSs_erase h.2⟩
  | .RefinementType _ u _, h => by simp only [inS, erase] at h ⊢; exact inS_erase h
  | .SigmaType ps u, h => by
    simp only [inS, erase, Bool.and_eq_true] at h ⊢
    rw [inSs_append]; simp only [inSs, inS_erase h.2, Bool.and_true]
    exact inSp_erase h.1
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ => by simp only [inS, erase]
theorem inSs_erase : ∀ {ts : List Ty}, inSs S ts = true → inSs S (erase_all ts) = true
  | [], _ => by simp only [erase_all, inSs]
  | t :: ts, h => by
    simp only [inSs, erase_all, Bool.and_eq_true] at h ⊢; exact ⟨inS_erase h.1, inSs_erase h.2⟩
theorem inSp_erase : ∀ {ps : List Param}, inSp S ps = true → inSs S (erase_params ps) = true
  | [], _ => by simp only [erase_params, inSs]
  | .Param _ t :: ps, h => by
    simp only [inSp, erase_params, inSs, Bool.and_eq_true] at h ⊢; exact ⟨inS_erase h.1, inSp_erase h.2⟩
end

variable {σ : List Param}

mutual
theorem inS_subst (hσ : ∀ y u, Param.Param y u ∈ σ → inS S u = true) :
    ∀ {t : Ty}, inS S t = true → inS S (subst_type σ t) = true
  | .TupleType ts, h => by simp only [inS, subst_type] at h ⊢; exact inSs_subst hσ h
  | .SetType u, h => by simp only [inS, subst_type] at h ⊢; exact inS_subst hσ h
  | .MapType u w, h => by
    simp only [inS, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨inS_subst hσ h.1, inS_subst hσ h.2⟩
  | .ADTType _ ts, h => by
    simp only [inS, subst_type, Bool.and_eq_true] at h ⊢; exact ⟨h.1, inSs_subst hσ h.2⟩
  | .RefinementType _ u _, h => by simp only [inS, subst_type] at h ⊢; exact inS_subst hσ h
  | .SigmaType ps u, h => by
    simp only [inS, subst_type, Bool.and_eq_true] at h ⊢
    rw [inSs_append]; simp only [inSs, inS_subst hσ h.2, Bool.and_true]
    exact inSp_subst hσ h.1
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases hc : ctx_type σ x with
    | none => simp only [inS]
    | some u => exact hσ x u (ctx_type_mem hc)
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ => by
    simp only [inS, subst_type]
theorem inSs_subst (hσ : ∀ y u, Param.Param y u ∈ σ → inS S u = true) :
    ∀ {ts : List Ty}, inSs S ts = true → inSs S (subst_types σ ts) = true
  | [], _ => by simp only [subst_types, inSs]
  | t :: ts, h => by
    simp only [inSs, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨inS_subst hσ h.1, inSs_subst hσ h.2⟩
theorem inSp_subst (hσ : ∀ y u, Param.Param y u ∈ σ → inS S u = true) :
    ∀ {ps : List Param}, inSp S ps = true → inSs S (subst_params σ ps) = true
  | [], _ => by simp only [subst_params, inSs]
  | .Param _ t :: ps, h => by
    simp only [inSp, subst_params, inSs, Bool.and_eq_true] at h ⊢
    exact ⟨inS_subst hσ h.1, inSp_subst hσ h.2⟩
end

end

/-! ## The counts of the two programs -/

section
variable {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort} {cs' : List Constructor}
  {S : Id → Bool}

theorem mem_sortCtors {xs : List Constructor} {s : Id} {x : Constructor} (h : x ∈ sortCtors xs s) :
    ctorSortId x = s := by
  simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at h; exact h.2

/-- The sorts of `S` are alike in both programs. -/
abbrev SameOn (S : Id → Bool) (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) : Prop :=
  ∀ s, S s = true → sameSort ss cs ss' cs' s = true

/-- The fields of the constructors of the sorts of `S` have types whose sorts are of `S`. -/
abbrev Closed (S : Id → Bool) (cs : List Constructor) : Prop :=
  ∀ s, S s = true → ∀ x ∈ sortCtors cs s, inSs S (ctorTypes x) = true

mutual
/-- The two programs count the values of every type whose sorts are alike in both alike, at every
depth. -/
theorem count_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) (k c : Int) :
    ∀ t : Ty, inS S t = true → count_upto ss' cs' k c t = count_upto ss cs k c t
  | .TupleType ts, h => by
    simp only [inS] at h
    rw [count_upto, count_upto]; exact count_product_same H C k c ts h
  | .SetType u, h => by simp only [inS] at h; rw [count_upto, count_upto, count_same H C k c u h]
  | .MapType u w, h => by
    simp only [inS, Bool.and_eq_true] at h
    rw [count_upto, count_upto, count_same H C k c u h.1, count_same H C k c w h.2]
  | .ADTType s tps, h => by
    simp only [inS, Bool.and_eq_true] at h
    have hs := H s h.1
    simp only [sameSort, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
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
            rw [count_ctors_filter, count_ctors_filter (ss := ss)]
            exact count_ctors_same H C k c s _ _ _ (tyssBeq_eq hc) (fun _ hx => mem_sortCtors hx)
              (fun _ hx => mem_sortCtors hx) (C s h.1)
              (fun _ _ hm => inS_of_mem h.2 (mem_zip_params hm))
          · cases hv'
      | Stuck =>
        have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'
        split at hv' <;> simp_all
      | OutOfFuel =>
        have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'
        split at hv' <;> simp_all
  | .BagType _, _ | .RefinementType _ _ _, _ | .FunctionType _ _, _ | .PiType _ _, _
  | .SigmaType _ _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by
    simp [count_upto]
termination_by t => (k.toNat, 2, sizeOf t)

theorem count_product_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) (k c : Int) :
    ∀ ts : List Ty, inSs S ts = true → count_product ss' cs' k c ts = count_product ss cs k c ts
  | [], _ => by rw [count_product, count_product]
  | t :: ts, h => by
    simp only [inSs, Bool.and_eq_true] at h
    rw [count_product, count_product, count_same H C k c t h.1, count_product_same H C k c ts h.2]
termination_by ts => (k.toNat, 2, sizeOf ts)

theorem count_ctors_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) (k c : Int) (s : Id)
    (σ : List Param) : ∀ (xs' xs : List Constructor), xs'.map ctorTypes = xs.map ctorTypes →
      (∀ x ∈ xs', ctorSortId x = s) → (∀ x ∈ xs, ctorSortId x = s) →
      (∀ x ∈ xs, inSs S (ctorTypes x) = true) → (∀ y u, Param.Param y u ∈ σ → inS S u = true) →
      count_ctors ss' cs' k c s σ xs' = count_ctors ss cs k c s σ xs
  | [], [], _, _, _, _, _ => by
    rw [count_ctors.eq_def, count_ctors.eq_def]
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs, hx, hσ => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    have h0 : inSs S (param_types fs) = true := hx _ List.mem_cons_self
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: xs)]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte, e, e']
    rw [count_ctors_same H C k c s σ xs' xs hm.2 (fun x hx => hs' x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (fun x h => hx x (List.mem_cons_of_mem _ h)) hσ]
    rw [hm.1, count_product_same H C (k - 1) c _ (inSs_erase (inSs_subst hσ h0))]
  | [], _ :: _, hm, _, _, _, _ | _ :: _, [], hm, _, _, _, _ => by simp at hm
termination_by xs' => (k.toNat, 1, sizeOf xs')
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
end

theorem noCount_any (Q : List ADTSort) (D : List Constructor) (s : Id) :
    noCount Q D s = ((countView Q s).isNone ||
      ((sortCtors D s).map ctorTypes).any fun ts => ts.any countlessField) := by
  simp [noCount, List.any_map, Function.comp_def]

/-- The two programs agree on whether `count_upto` may count a sort of `S`. -/
theorem noCount_same (H : SameOn S ss cs ss' cs') {s : Id} (hS : S s = true) :
    noCount ss' cs' s = noCount ss cs s := by
  have hs := H s hS
  simp only [sameSort, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
  · rw [h0, h1]
  · rw [noCount_any, noCount_any, hv, tyssBeq_eq hc]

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
/-- The two programs give a type whose sorts are of `S` the same depth, where they agree on the
depths of the sorts of `S` that may be counted. -/
theorem keyDepth_same (H : SameOn S ss cs ss' cs')
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' s = D s) :
    ∀ t : Ty, inS S t = true → keyDepth ss' cs' D' t = keyDepth ss cs D t
  | .TupleType ts, h => by simp only [inS] at h; simp only [keyDepth]; exact keysDepth_same H hD ts h
  | .SetType u, h => by simp only [inS] at h; simp only [keyDepth]; exact keyDepth_same H hD u h
  | .MapType u w, h => by
    simp only [inS, Bool.and_eq_true] at h
    simp only [keyDepth]; rw [keyDepth_same H hD u h.1, keyDepth_same H hD w h.2]
  | .ADTType s ts, h => by
    simp only [inS, Bool.and_eq_true] at h
    simp only [keyDepth, noCount_same H h.1]
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte, Bool.false_eq_true]
      rw [hD s h.1 (by simpa using hn), keysDepth_same H hD ts h.2]
  | .RefinementType _ u _, h => by
    simp only [inS] at h; simp only [keyDepth]; exact keyDepth_same H hD u h
  | .SigmaType ps u, h => by
    simp only [inS, Bool.and_eq_true] at h
    simp only [keyDepth]; rw [paramsKeyDepth_same H hD ps h.1, keyDepth_same H hD u h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ => by simp only [keyDepth]
theorem keysDepth_same (H : SameOn S ss cs ss' cs')
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' s = D s) :
    ∀ ts : List Ty, inSs S ts = true → keysDepth ss' cs' D' ts = keysDepth ss cs D ts
  | [], _ => by simp only [keysDepth]
  | t :: ts, h => by
    simp only [inSs, Bool.and_eq_true] at h
    simp only [keysDepth]; rw [keyDepth_same H hD t h.1, keysDepth_same H hD ts h.2]
theorem paramsKeyDepth_same (H : SameOn S ss cs ss' cs')
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' s = D s) :
    ∀ ps : List Param, inSp S ps = true → paramsKeyDepth ss' cs' D' ps = paramsKeyDepth ss cs D ps
  | [], _ => by simp only [paramsKeyDepth]
  | .Param _ t :: ps, h => by
    simp only [inSp, Bool.and_eq_true] at h
    simp only [paramsKeyDepth]; rw [keyDepth_same H hD t h.1, paramsKeyDepth_same H hD ps h.2]
end

theorem ctorsDepth_same (H : SameOn S ss cs ss' cs')
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' s = D s) (s : Id) :
    ∀ (xs' xs : List Constructor), xs'.map ctorTypes = xs.map ctorTypes →
      (∀ x ∈ xs', ctorSortId x = s) → (∀ x ∈ xs, ctorSortId x = s) →
      (∀ x ∈ xs, inSs S (ctorTypes x) = true) →
      ctorsDepth ss' cs' D' s xs' = ctorsDepth ss cs D s xs
  | [], [], _, _, _, _ => rfl
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs, hx => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    simp only [ctorsDepth, e, e', ↓reduceIte]
    rw [hm.1, keysDepth_same H hD _ (by simpa only [ctorTypes] using hx _ List.mem_cons_self), ctorsDepth_same H hD s xs' xs hm.2
      (fun x hx => hs' x (List.mem_cons_of_mem _ hx)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x h => hx x (List.mem_cons_of_mem _ h))]
  | [], _ :: _, hm, _, _, _ | _ :: _, [], hm, _, _, _ => by simp at hm

/-- The two programs iterate the depths of the sorts of `S` that may be counted alike. -/
theorem iterDepths_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) :
    ∀ n s, S s = true → noCount ss cs s = false → iterDepths ss' cs' n s = iterDepths ss cs n s
  | 0, _, _, _ => rfl
  | n + 1, s, hS, hn => by
    simp only [iterDepths, stepDepths]
    have hs := H s hS
    simp only [sameSort, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hn,
      Bool.false_and, Bool.false_eq_true, false_or] at hs
    rw [ctorsDepth_filter, ctorsDepth_filter (Q := ss),
      ctorsDepth_same H (iterDepths_same H C n) s _ _ (tyssBeq_eq hs.2)
        (fun _ hx => mem_sortCtors hx) (fun _ hx => mem_sortCtors hx) (C s hS)]

/-- The two programs give the sorts of `S` that may be counted the same depths. -/
theorem sortDepths_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) (s : Id) (hS : S s = true)
    (hn : noCount ss cs s = false) : sortDepths ss' cs' s = sortDepths ss cs s := by
  have hn' : noCount ss' cs' s = false := by rw [noCount_same H hS, hn]
  rw [sortDepths_fixed (ss := ss') (cs := cs') (ss.length + ss'.length + 1) (by omega) s hn',
    iterDepths_same H C _ s hS hn,
    ← sortDepths_fixed (ss := ss) (cs := cs) (ss.length + ss'.length + 1) (by omega) s hn]

/-- The two programs count the values of a type whose sorts are of `S` alike at the depth that is
always deep enough. -/
theorem boundedCount_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) (c : Int) {t : Ty}
    (ht : inS S t = true) : boundedCount ss' cs' c t = boundedCount ss cs c t := by
  simp only [boundedCount]
  rw [keyDepth_same H (fun s hS hn => sortDepths_same H C s hS hn) t ht]
  cases keyDepth ss cs (sortDepths ss cs) t with
  | none => rfl
  | some d => exact count_same H C _ c t ht

/-- The two programs count the values of a type whose sorts are of `S` alike, as `keys_cover`
counts them. -/
theorem bounded_count_same (H : SameOn S ss cs ss' cs') (C : Closed S cs) (c : Int) {t : Ty}
    (ht : inS S t = true) : bounded_count ss' cs' c t = bounded_count ss cs c t := by
  rw [bounded_count_eq, bounded_count_eq, boundedCount_same H C c ht]

end

/-- The sorts and constructors of a program. -/
def progSorts : Program → List ADTSort
  | .Program _ _ ss _ _ _ => ss
def progCtors : Program → List Constructor
  | .Program _ cs _ _ _ _ => cs

/-- Where the sorts of `S` are alike in two programs and closed under the types of their fields,
the programs count a type whose sorts are of `S` as infinite alike. -/
theorem keysInf_same {S : Id → Bool} {Ps P : Program}
    (H : SameOn S (progSorts Ps) (progCtors Ps) (progSorts P) (progCtors P))
    (C : Closed S (progCtors Ps)) {t : Ty} (ht : inS S t = true) : keysInf P t = keysInf Ps t := by
  cases Ps; cases P
  simp only [progSorts, progCtors] at H C
  simp only [keysInf]
  rw [bounded_count_same H C 1 (inS_erase ht)]

/-- Where `sameCounts` holds, the two programs count the values of every type alike, as
`keys_cover` counts them. -/
theorem sameCounts_count {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
    {cs' : List Constructor} (h : sameCounts ss cs ss' cs' = true) (c : Int) (t : Ty) :
    bounded_count ss' cs' c t = bounded_count ss cs c t :=
  bounded_count_same (S := fun _ => true) (fun s _ => sameCounts_sameSort h s)
    (fun _ _ x _ => inSs_true (ctorTypes x)) c (inS_true t)

/-- Where `sameCountsP` holds of two programs, `keys_cover` counts the keys of every type alike in
both. -/
theorem sameCounts_keys {Ps P : Program} (h : sameCountsP Ps P = true) (t : Ty) :
    match Ps, P with
    | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ =>
      ∀ c, bounded_count ss' cs' c t = bounded_count ss cs c t := by
  cases Ps; cases P
  exact fun c => sameCounts_count h c t

/-- Where `sameCountsP` holds of two programs, they count a type as infinite alike. -/
theorem sameCounts_keysInf {Ps P : Program} (h : sameCountsP Ps P = true) (t : Ty) :
    keysInf P t = keysInf Ps t := by
  cases Ps; cases P
  simp only [keysInf]
  rw [sameCounts_count h]

mutual
/-- A type of `KeyCount.finKey` has no sorts. -/
theorem inS_of_finKey (S : Id → Bool) : ∀ (t : Ty), KeyCount.finKey t = true → inS S t = true
  | .TupleType ts, h => by
    simp only [KeyCount.finKey, inS] at h ⊢; exact inSs_of_finKeys S ts h
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ | .BVType _ _, _ => by
    simp only [inS]
  | .IntegerType, h | .RealType, h | .StringType, h | .FPType _ _, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [KeyCount.finKey] at h
theorem inSs_of_finKeys (S : Id → Bool) : ∀ (ts : List Ty), KeyCount.finKeys ts = true →
    inSs S ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [KeyCount.finKeys, Bool.and_eq_true] at h
    simp only [inSs, inS_of_finKey S t h.1, inSs_of_finKeys S ts h.2, Bool.and_self]
end

/-- A key type of `infKey` has no sorts. -/
theorem inS_of_infKey (S : Id → Bool) {t : Ty} (h : infKey t = true) : inS S (erase t) = true := by
  unfold infKey at h
  revert h
  cases erase t <;> simp [inS]

/-! ## Nonnegativity, constructor permutation, and all-types count bisimulation -/

theorem pow_upto_nonneg : ∀ (acc b e c : Int), 0 ≤ acc → 0 ≤ b → 0 ≤ c →
    0 ≤ pow_upto acc b e c := by
  intro acc b e c ha hb hc
  rw [pow_upto]
  split
  · exact hc
  · split
    · exact ha
    · split
      · exact Int.mul_nonneg ha hb
      · exact pow_upto_nonneg (acc * b) b (e - 1) c (Int.mul_nonneg ha hb) hb hc
termination_by _ _ e _ _ _ _ => e.toNat
decreasing_by omega

theorem pow_upto_pos : ∀ (acc b e c : Int), 1 ≤ acc → 1 ≤ b → 1 ≤ c →
    1 ≤ pow_upto acc b e c := by
  intro acc b e c ha hb hc
  rw [pow_upto]
  split
  · exact hc
  · split
    · exact ha
    · split
      · have := Int.mul_le_mul ha hb (by omega) (by omega); omega
      · have := Int.mul_le_mul ha hb (by omega) (by omega)
        exact pow_upto_pos (acc * b) b (e - 1) c (by omega) hb hc
termination_by _ _ e _ _ _ _ => e.toNat
decreasing_by omega

mutual
theorem count_upto_nonneg {ss : List ADTSort} {cs : List Constructor} {k c : Int} (hc : 1 ≤ c) :
    ∀ {t : Ty} {n : Int}, count_upto ss cs k c t = some n → 0 ≤ n
  | .BooleanType, n, h => by simp [count_upto] at h; subst h; unfold Semantics.min; split <;> omega
  | .UnitType, n, h => by simp [count_upto] at h; subst h; unfold Semantics.min; split <;> omega
  | .CharType, n, h => by simp [count_upto] at h; subst h; unfold Semantics.min; split <;> omega
  | .RoundingModeType, n, h => by simp [count_upto] at h; subst h; unfold Semantics.min; split <;> omega
  | .BVType _ w, n, h => by
    simp [count_upto] at h; subst h; exact pow_upto_nonneg 1 2 w c (by omega) (by omega) (by omega)
  | .FPType e s, n, h => by
    simp [count_upto] at h; subst h
    have he := pow_upto_pos 1 2 e c (by omega) (by omega) hc
    have hp := pow_upto_nonneg (pow_upto 1 2 e c - 1) 2 s c (by omega) (by omega) (by omega)
    unfold Semantics.min; split <;> omega
  | .TupleType ts, n, h => by
    rw [count_upto] at h; exact count_product_nonneg hc h
  | .SetType u, n, h => by
    rw [count_upto] at h
    cases hu : count_upto ss cs k c u with
    | none => rw [hu] at h; cases h
    | some m =>
      rw [hu] at h; cases h
      exact pow_upto_nonneg 1 2 m c (by omega) (by omega) (by omega)
  | .MapType u w, n, h => by
    rw [count_upto] at h
    cases hu : count_upto ss cs k c u with
    | none => rw [hu] at h; cases h
    | some m1 =>
      rw [hu] at h
      cases hw : count_upto ss cs k c w with
      | none => rw [hw] at h; cases h
      | some m2 =>
        rw [hw] at h; cases h
        exact pow_upto_nonneg 1 m2 m1 c (by omega) (count_upto_nonneg hc hw) (by omega)
  | .ADTType s tps, n, h => by
    rw [count_upto] at h
    split at h
    · exact count_ctors_nonneg hc _ _ _ h
    · cases h
  | .IntegerType, _, h | .RealType, _, h | .StringType, _, h | .TypeParameter _, _, h
  | .BagType _, _, h | .FunctionType _ _, _, h | .RefinementType _ _ _, _, h
  | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [count_upto] at h
termination_by t _ _ => (k.toNat, 2, sizeOf t)

theorem count_product_nonneg {ss : List ADTSort} {cs : List Constructor} {k c : Int} (hc : 1 ≤ c) :
    ∀ {ts : List Ty} {n : Int}, count_product ss cs k c ts = some n → 0 ≤ n
  | [], n, h => by simp [count_product] at h; subst h; unfold Semantics.min; split <;> omega
  | t :: ts, n, h => by
    rw [count_product] at h
    cases ht : count_upto ss cs k c t with
    | none => rw [ht] at h; cases h
    | some m1 =>
      rw [ht] at h
      cases hts : count_product ss cs k c ts with
      | none => rw [hts] at h; cases h
      | some m2 =>
        rw [hts] at h; cases h
        have h1 := count_upto_nonneg hc ht
        have h2 := count_product_nonneg hc hts
        have hm := Int.mul_nonneg h1 h2
        unfold Semantics.min; split <;> omega
termination_by ts _ _ => (k.toNat, 2, sizeOf ts)

theorem count_ctors_nonneg {ss : List ADTSort} {cs : List Constructor} {k c : Int} (hc : 1 ≤ c)
    (s : Id) (σ : List Param) :
    ∀ (xs : List Constructor) {n : Int}, count_ctors ss cs k c s σ xs = some n → 0 ≤ n
  | [], n, h => by
    rw [count_ctors.eq_def] at h
    by_cases hk : k ≤ 0
    · simp [hk] at h
    · simp only [hk, ↓reduceDIte, Option.some.injEq] at h; omega
  | .Constructor i s2 fs :: xs, n, h => by
    rw [count_ctors.eq_def] at h
    by_cases hk : k ≤ 0
    · simp [hk] at h
    simp only [hk, ↓reduceDIte] at h
    cases hxs : count_ctors ss cs k c s σ xs with
    | none => rw [hxs] at h; cases h
    | some m =>
      rw [hxs] at h
      have hm := count_ctors_nonneg hc s σ xs hxs
      by_cases hs : s2 = s
      · simp only [hs, ↓reduceDIte] at h
        cases hp : count_product ss cs (k - 1) c (erase_all (subst_types σ (param_types fs))) with
        | none => rw [hp] at h; cases h
        | some a =>
          rw [hp] at h; cases h
          have ha := count_product_nonneg hc hp
          unfold Semantics.min; split <;> omega
      · simp only [hs, ↓reduceDIte, Option.some.injEq] at h; subst h; exact hm
termination_by xs _ _ => (k.toNat, 1, sizeOf xs)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
end

/-- `count_ctors` does not depend on the order of the constructors. -/
theorem count_ctors_perm {ss : List ADTSort} {cs : List Constructor} {k c : Int} (hc : 1 ≤ c)
    (s : Id) (σ : List Param) {xs ys : List Constructor} (hp : xs.Perm ys) :
    count_ctors ss cs k c s σ xs = count_ctors ss cs k c s σ ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    cases x with | Constructor i s2 fs =>
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: _)]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte, ih]
  | swap x y l =>
    cases x with | Constructor ix sx fx =>
    cases y with | Constructor iy sy fy =>
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor ix sx fx :: _)]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte]
    rw [count_ctors.eq_def (xs := .Constructor iy sy fy :: l),
      count_ctors.eq_def (xs := .Constructor ix sx fx :: l)]
    simp only [hk, ↓reduceDIte]
    cases hl : count_ctors ss cs k c s σ l with
    | none => by_cases hsx : sx = s <;> by_cases hsy : sy = s <;> simp
    | some m =>
      have hm := count_ctors_nonneg hc s σ l hl
      by_cases hsx : sx = s <;> by_cases hsy : sy = s
      · simp only [hsx, hsy, ↓reduceDIte]
        cases ha : count_product ss cs (k - 1) c (erase_all (subst_types σ (param_types fy))) with
        | none =>
          cases hb : count_product ss cs (k - 1) c (erase_all (subst_types σ (param_types fx))) <;>
            simp
        | some a =>
          cases hb : count_product ss cs (k - 1) c (erase_all (subst_types σ (param_types fx))) with
          | none => simp
          | some b =>
            have ha0 := count_product_nonneg hc ha
            have hb0 := count_product_nonneg hc hb
            simp only [Option.some.injEq]
            unfold Semantics.min
            split <;> split <;> split <;> split <;> omega
      · simp only [hsx, hsy, ↓reduceDIte]
        cases hb : count_product ss cs (k - 1) c (erase_all (subst_types σ (param_types fx))) <;>
          simp
      · simp only [hsx, hsy, ↓reduceDIte]
        cases ha : count_product ss cs (k - 1) c (erase_all (subst_types σ (param_types fy))) <;>
          simp
      · simp [hsx, hsy]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `bounded_count` of a tuple equals `boundedProduct` unconditionally (both `some` and `none`). -/
def boundedProduct (ss : List ADTSort) (cs : List Constructor) (c : Int) : List Ty → Option Int
  | [] => some (Semantics.min 1 c)
  | t :: ts =>
    match bounded_count ss cs c t with
    | some n =>
      match boundedProduct ss cs c ts with
      | some m => some (Semantics.min (n * m) c)
      | none => none
    | none => none

theorem boundedProduct_none_of_keysDepth_none {ss : List ADTSort} {cs : List Constructor} {c : Int} :
    ∀ {ts : List Ty}, keysDepth ss cs (sortDepths ss cs) ts = none →
      boundedProduct ss cs c ts = none
  | [], h => by simp [keysDepth] at h
  | t :: ts, h => by
    simp only [keysDepth] at h
    cases ht : keyDepth ss cs (sortDepths ss cs) t with
    | none =>
      simp only [boundedProduct, bounded_count_eq, boundedCount, ht]
    | some a =>
      cases hts : keysDepth ss cs (sortDepths ss cs) ts with
      | none =>
        simp only [boundedProduct, boundedProduct_none_of_keysDepth_none hts]
        cases bounded_count ss cs c t <;> rfl
      | some b => rw [ht, hts] at h; cases h

theorem count_product_eq_boundedProduct {ss : List ADTSort} {cs : List Constructor} {c : Int}
    {k : Int} : ∀ {ts : List Ty} {d : Nat}, keysDepth ss cs (sortDepths ss cs) ts = some d →
      (d : Int) ≤ k → count_product ss cs k c ts = boundedProduct ss cs c ts
  | [], _, _, _ => by simp [count_product, boundedProduct]
  | t :: ts, d, h, hk => by
    simp only [keysDepth] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := omax_some h
    have h1 : count_upto ss cs k c t = bounded_count ss cs c t := by
      rw [bounded_count_eq, ← boundedCount_eq ha (k := k) (by omega)]
    have h2 : count_product ss cs k c ts = boundedProduct ss cs c ts :=
      count_product_eq_boundedProduct hb (by omega)
    rw [count_product, boundedProduct, h1, h2]
    cases bounded_count ss cs c t <;> cases boundedProduct ss cs c ts <;> rfl

theorem bounded_count_tuple (ss : List ADTSort) (cs : List Constructor) (c : Int) (ts : List Ty) :
    bounded_count ss cs c (.TupleType ts) = boundedProduct ss cs c ts := by
  rw [bounded_count_eq]
  cases h : keysDepth ss cs (sortDepths ss cs) ts with
  | none =>
    simp only [boundedCount, keyDepth, h, boundedProduct_none_of_keysDepth_none h]
  | some d =>
    simp only [boundedCount, keyDepth, h, count_upto]
    exact count_product_eq_boundedProduct h (Int.le_refl _)

theorem bounded_count_set (ss : List ADTSort) (cs : List Constructor) (c : Int) (u : Ty) :
    bounded_count ss cs c (.SetType u) = (bounded_count ss cs c u).map (fun n => pow_upto 1 2 n c) := by
  rw [bounded_count_eq, bounded_count_eq]
  cases h : keyDepth ss cs (sortDepths ss cs) u with
  | none => simp [boundedCount, keyDepth, h]
  | some d =>
    simp only [boundedCount, keyDepth, h, count_upto]
    cases count_upto ss cs d c u <;> rfl

theorem bounded_count_map (ss : List ADTSort) (cs : List Constructor) (c : Int) (u w : Ty) :
    bounded_count ss cs c (.MapType u w) =
      match bounded_count ss cs c u, bounded_count ss cs c w with
      | some n, some m => some (pow_upto 1 m n c)
      | _, _ => none := by
  rw [bounded_count_eq, bounded_count_eq, bounded_count_eq]
  cases hu : keyDepth ss cs (sortDepths ss cs) u with
  | none => simp [boundedCount, keyDepth, hu, omax]
  | some a =>
    cases hw : keyDepth ss cs (sortDepths ss cs) w with
    | none => simp [boundedCount, keyDepth, hu, hw, omax]
    | some b =>
      simp only [boundedCount, keyDepth, hu, hw, omax, count_upto]
      have eu : count_upto ss cs ((max a b : Nat) : Int) c u = count_upto ss cs a c u := by
        have h1 := boundedCount_eq (c := c) hu (k := ((max a b : Nat) : Int))
          (Int.ofNat_le.2 (Nat.le_max_left a b))
        simp only [boundedCount, hu] at h1
        exact h1.symm
      have ew : count_upto ss cs ((max a b : Nat) : Int) c w = count_upto ss cs b c w := by
        have h2 := boundedCount_eq (c := c) hw (k := ((max a b : Nat) : Int))
          (Int.ofNat_le.2 (Nat.le_max_right a b))
        simp only [boundedCount, hw] at h2
        exact h2.symm
      rw [eu, ew]
      cases count_upto ss cs a c u <;> cases count_upto ss cs b c w <;> rfl

/-- Pointwise relation between two lists (pure Lean 4 core, no Mathlib dependency). -/
inductive RelL {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : RelL R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → RelL R as bs → RelL R (a :: as) (b :: bs)

/-- All-types count bisimulation across two programs `(ss, cs)` and `(ss', cs')`.
Supports renamed sorts, monomorphized ADTs (different type parameters and nesting depths),
renamed and reordered constructors (`List.Perm`), recursive ADTs, quotient/uncounted sorts,
`Char` ↔ `BV s 16`, `BV s w` ↔ `BV s' w`, all primitive types, tuples, sets, and maps. -/
structure CountBisim (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) (R : Ty → Ty → Prop) : Prop where
  step : ∀ {t t'}, R t t' →
    (∀ c, 1 ≤ c → bounded_count ss cs c t = none ∧ bounded_count ss' cs' c t' = none) ∨
    (keyDepth ss cs (sortDepths ss cs) t = some 0 ∧
     keyDepth ss' cs' (sortDepths ss' cs') t' = some 0 ∧
     ∀ c, 1 ≤ c → count_upto ss cs 0 c t = count_upto ss' cs' 0 c t') ∨
    (∃ ts ts', t = .TupleType ts ∧ t' = .TupleType ts' ∧ RelL R ts ts') ∨
    (∃ u u', t = .SetType u ∧ t' = .SetType u' ∧ R u u') ∨
    (∃ u w u' w', t = .MapType u w ∧ t' = .MapType u' w' ∧ R u u' ∧ R w w') ∨
    (∃ s tps s' tps' tparams tparams' xs xs',
      t = .ADTType s tps ∧ t' = .ADTType s' tps' ∧
      noCount ss cs s = false ∧ noCount ss' cs' s' = false ∧
      countView ss s = some tparams ∧ countView ss' s' = some tparams' ∧
      (keyDepth ss cs (sortDepths ss cs) t = none ↔
       keyDepth ss' cs' (sortDepths ss' cs') t' = none) ∧
      xs.Perm (sortCtors cs s) ∧ xs'.Perm (sortCtors cs' s') ∧
      RelL (fun x x' =>
        RelL R
          (erase_all (subst_types (zip_params tparams tps) (ctorTypes x)))
          (erase_all (subst_types (zip_params tparams' tps') (ctorTypes x')))) xs xs')

section CountBisimProofs
variable {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort} {cs' : List Constructor}
  {R : Ty → Ty → Prop}

theorem countBisim_field_depth {s : Id} {tps : List Ty} {tparams : List Id} {d : Nat}
    (hn : noCount ss cs s = false)
    (hd : keyDepth ss cs (sortDepths ss cs) (.ADTType s tps) = some d)
    {x : Constructor} (hx : x ∈ sortCtors cs s) :
    1 ≤ d ∧ ∃ e, keyDepth ss cs (sortDepths ss cs) (.TupleType (erase_all (subst_types (zip_params tparams tps) (ctorTypes x)))) = some e ∧ e ≤ d - 1 := by
  simp only [keyDepth, hn, Bool.false_eq_true, ↓reduceIte] at hd
  cases hs : sortDepths ss cs s with
  | none => rw [hs] at hd; cases hd
  | some ds =>
    cases hts : keysDepth ss cs (sortDepths ss cs) tps with
    | none => rw [hs, hts] at hd; cases hd
    | some dtps =>
      rw [hs, hts] at hd
      simp only [Option.some.injEq] at hd
      obtain ⟨m, hm, hmds⟩ := sortDepths_ok ss cs s ds hs
      cases x with | Constructor xi xs xfs =>
      have hsort : xs = s := mem_sortCtors hx
      have hmem : Constructor.Constructor xi xs xfs ∈ cs := (List.mem_filter.1 hx).1
      obtain ⟨ex, hex, hexl⟩ := ctorsDepth_mem hm hmem hsort
      have hσ := zip_params_depth (xs := tparams) hts
      obtain ⟨es, hes, hesl⟩ := keysDepth_subst hσ (param_types xfs) hex
      obtain ⟨ee, hee, heel⟩ := keysDepth_erase _ hes
      exact ⟨by omega, ee, by simp only [keyDepth, ctorTypes]; exact hee, by omega⟩

theorem countBisim_lookup_of_countView {s : Id} {tparams : List Id}
    (hv : countView ss s = some tparams) :
    ∃ i inv, lookup_sort ss s = .Ok (.Sort i tparams inv none) := by
  simp only [countView] at hv
  split at hv
  · next i tparams' inv hl => cases hv; exact ⟨i, inv, hl⟩
  · cases hv

theorem countBisim_at (H : CountBisim ss cs ss' cs' R) {c : Int} (hc : 1 ≤ c) :
    ∀ (k : Nat) (t t' : Ty), R t t' →
      (∃ d, keyDepth ss cs (sortDepths ss cs) t = some d ∧ d ≤ k) →
      (∃ d', keyDepth ss' cs' (sortDepths ss' cs') t' = some d' ∧ d' ≤ k) →
      count_upto ss' cs' k c t' = count_upto ss cs k c t := by
  intro k t t' hR ⟨d, hd, hdk⟩ ⟨d', hd', hd'k⟩
  rcases H.step hR with h0 | ⟨h1, h2, heq⟩ | ⟨ts, ts', ht, ht', hts⟩ | ⟨u, u', ht, ht', hu⟩ |
      ⟨u, w, u', w', ht, ht', hu, hw⟩ |
      ⟨s, tps, s', tps', tparams, tparams', xs, xs', ht, ht', hn, hn', hv, hv', _, hp, hp', hxs⟩
  · obtain ⟨n1, n2⟩ := h0 c hc
    rw [← boundedCount_eq hd (Int.ofNat_le.2 hdk), ← boundedCount_eq hd' (Int.ofNat_le.2 hd'k),
      ← bounded_count_eq, ← bounded_count_eq, n1, n2]
  · rw [← boundedCount_eq hd (Int.ofNat_le.2 hdk), ← boundedCount_eq hd' (Int.ofNat_le.2 hd'k),
      boundedCount_eq h1 (k := 0) (by omega), boundedCount_eq h2 (k := 0) (by omega), heq c hc]
  · have hts_sz : ∀ x ∈ ts, sizeOf x < sizeOf t := fun x hx => by
      have := List.sizeOf_lt_of_mem hx; rw [ht]; simp; omega
    have h1 : keysDepth ss cs (sortDepths ss cs) ts = some d := by
      rw [ht] at hd; simpa only [keyDepth] using hd
    have h2 : keysDepth ss' cs' (sortDepths ss' cs') ts' = some d' := by
      rw [ht'] at hd'; simpa only [keyDepth] using hd'
    rw [ht, ht', count_upto, count_upto]
    have prod : ∀ {as bs : List Ty} {a b : Nat}, RelL R as bs →
        keysDepth ss cs (sortDepths ss cs) as = some a → a ≤ k →
        keysDepth ss' cs' (sortDepths ss' cs') bs = some b → b ≤ k →
        (∀ x ∈ as, sizeOf x < sizeOf t) →
        count_product ss' cs' k c bs = count_product ss cs k c as := by
      intro as bs a b hab
      induction hab generalizing a b with
      | nil => intro _ _ _ _ _; simp [count_product]
      | @cons x y as bs hxy _ ih =>
        intro ha hak hb hbk hsz
        simp only [keysDepth] at ha hb
        obtain ⟨xa, aa, hxa, haa, rfl⟩ := omax_some ha
        obtain ⟨yb, bb, hyb, hbb, rfl⟩ := omax_some hb
        have hxlt : sizeOf x < sizeOf t := hsz x (by simp)
        rw [count_product, count_product,
          countBisim_at H hc k x y hxy ⟨xa, hxa, by omega⟩ ⟨yb, hyb, by omega⟩,
          ih haa (by omega) hbb (by omega) (fun z hz => hsz z (List.mem_cons_of_mem _ hz))]
    exact prod hts h1 hdk h2 hd'k hts_sz
  · have hlt : sizeOf u < sizeOf t := by rw [ht]; simp
    have h1 : keyDepth ss cs (sortDepths ss cs) u = some d := by
      rw [ht] at hd; simpa only [keyDepth] using hd
    have h2 : keyDepth ss' cs' (sortDepths ss' cs') u' = some d' := by
      rw [ht'] at hd'; simpa only [keyDepth] using hd'
    rw [ht, ht', count_upto, count_upto, countBisim_at H hc k u u' hu ⟨d, h1, hdk⟩ ⟨d', h2, hd'k⟩]
  · have hlt1 : sizeOf u < sizeOf t := by rw [ht]; simp; omega
    have hlt2 : sizeOf w < sizeOf t := by rw [ht]; simp; omega
    have h1 : omax (keyDepth ss cs (sortDepths ss cs) u) (keyDepth ss cs (sortDepths ss cs) w) = some d := by
      rw [ht] at hd; simpa only [keyDepth] using hd
    have h2 : omax (keyDepth ss' cs' (sortDepths ss' cs') u') (keyDepth ss' cs' (sortDepths ss' cs') w') = some d' := by
      rw [ht'] at hd'; simpa only [keyDepth] using hd'
    obtain ⟨a, b, ha, hb, rfl⟩ := omax_some h1
    obtain ⟨a', b', ha', hb', rfl⟩ := omax_some h2
    rw [ht, ht', count_upto, count_upto,
      countBisim_at H hc k u u' hu ⟨a, ha, by omega⟩ ⟨a', ha', by omega⟩,
      countBisim_at H hc k w w' hw ⟨b, hb, by omega⟩ ⟨b', hb', by omega⟩]
  · subst ht ht'
    have hpos : 1 ≤ d := (by
      simp only [keyDepth, hn, Bool.false_eq_true, ↓reduceIte] at hd
      cases hs : sortDepths ss cs s with
      | none => rw [hs] at hd; cases hd
      | some ds =>
        cases hts : keysDepth ss cs (sortDepths ss cs) tps with
        | none => rw [hs, hts] at hd; cases hd
        | some dtps =>
          rw [hs, hts] at hd; simp only [Option.some.injEq] at hd
          obtain ⟨m, _, hmds⟩ := sortDepths_ok ss cs s ds hs; omega)
    obtain ⟨i, inv, hl⟩ := countBisim_lookup_of_countView hv
    obtain ⟨i', inv', hl'⟩ := countBisim_lookup_of_countView hv'
    rw [count_upto, count_upto, hl, hl']
    simp only
    rw [count_ctors_filter, count_ctors_filter (ss := ss),
      ← count_ctors_perm hc s' (zip_params tparams' tps') hp',
      ← count_ctors_perm hc s (zip_params tparams tps) hp]
    have ctors : ∀ {as bs : List Constructor},
        RelL (fun x x' =>
          RelL R
            (erase_all (subst_types (zip_params tparams tps) (ctorTypes x)))
            (erase_all (subst_types (zip_params tparams' tps') (ctorTypes x')))) as bs →
        (∀ x ∈ as, x ∈ sortCtors cs s) → (∀ x' ∈ bs, x' ∈ sortCtors cs' s') →
        count_ctors ss' cs' k c s' (zip_params tparams' tps') bs =
          count_ctors ss cs k c s (zip_params tparams tps) as := by
      intro as bs hab
      induction hab with
      | nil => intro _ _; rw [count_ctors.eq_def, count_ctors.eq_def]
      | @cons x x' as bs hxx' _ ih =>
        intro has hbs
        have hxm := has x List.mem_cons_self
        have hx'm := hbs x' List.mem_cons_self
        have hxs := mem_sortCtors hxm
        have hx's := mem_sortCtors hx'm
        cases x with | Constructor xi xs2 xfs =>
        cases x' with | Constructor xi' xs2' xfs' =>
        simp only [ctorSortId] at hxs hx's
        rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor xi xs2 xfs :: as)]
        have hk0 : ¬((k : Int) ≤ 0) := by omega
        simp only [hk0, ↓reduceDIte, hxs, hx's]
        rw [ih (fun z hz => has z (List.mem_cons_of_mem _ hz))
          (fun z hz => hbs z (List.mem_cons_of_mem _ hz))]
        obtain ⟨_, e, he, hek⟩ := countBisim_field_depth (tparams := tparams) hn hd hxm
        obtain ⟨_, e', he', he'k⟩ := countBisim_field_depth (tparams := tparams') hn' hd' hx'm
        simp only [keyDepth, ctorTypes] at he he'
        have hprod : ∀ {fs fs' : List Ty} {ef ef' : Nat}, RelL R fs fs' →
            keysDepth ss cs (sortDepths ss cs) fs = some ef → ef ≤ k - 1 →
            keysDepth ss' cs' (sortDepths ss' cs') fs' = some ef' → ef' ≤ k - 1 →
            count_product ss' cs' ((k : Int) - 1) c fs' =
              count_product ss cs ((k : Int) - 1) c fs := by
          intro fs fs' ef ef' hff'
          induction hff' generalizing ef ef' with
          | nil => intro _ _ _ _; simp [count_product]
          | @cons f f' fs fs' hff _ ihf =>
            intro hfa hfak hfb hfbk
            simp only [keysDepth] at hfa hfb
            obtain ⟨fa, ra, hfa1, hra, rfl⟩ := omax_some hfa
            obtain ⟨fb, rb, hfb1, hrb, rfl⟩ := omax_some hfb
            have hk_eq : ((k : Int) - 1) = ((k - 1 : Nat) : Int) := by omega
            rw [count_product, count_product, hk_eq,
              countBisim_at H hc (k - 1) f f' hff ⟨fa, hfa1, by omega⟩ ⟨fb, hfb1, by omega⟩,
              ← hk_eq, ihf hra (by omega) hrb (by omega)]
        rw [show param_types xfs = ctorTypes (.Constructor xi xs2 xfs) from rfl,
          show param_types xfs' = ctorTypes (.Constructor xi' xs2' xfs') from rfl,
          hprod hxx' he (by omega) he' (by omega)]
    exact ctors hxs (fun z hz => hp.subset hz) (fun z hz => hp'.subset hz)
termination_by k t _ _ _ => (k, sizeOf t)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; assumption)

/-- Under an all-types count bisimulation, both programs compute the exact same `bounded_count`
for every pair of related types (finite or infinite, including renamed/monomorphized/recursive ADTs). -/
theorem countBisim_bounded (H : CountBisim ss cs ss' cs' R) {c : Int} (hc : 1 ≤ c)
    {t t' : Ty} (hR : R t t') : bounded_count ss' cs' c t' = bounded_count ss cs c t := by
  rcases H.step hR with h0 | ⟨h1, h2, heq⟩ | ⟨ts, ts', ht, ht', hts⟩ | ⟨u, u', ht, ht', hu⟩ |
      ⟨u, w, u', w', ht, ht', hu, hw⟩ |
      ⟨s, tps, s', tps', _, _, _, _, ht, ht', _, _, _, _, hnone, _, _, _⟩
  · obtain ⟨n1, n2⟩ := h0 c hc; rw [n1, n2]
  · rw [bounded_count_eq, bounded_count_eq,
      boundedCount_eq h1 (k := 0) (by omega), boundedCount_eq h2 (k := 0) (by omega), heq c hc]
  · have hts_sz : ∀ x ∈ ts, sizeOf x < sizeOf t := fun x hx => by
      have := List.sizeOf_lt_of_mem hx; rw [ht]; simp; omega
    rw [ht, ht', bounded_count_tuple, bounded_count_tuple]
    have prod : ∀ {as bs : List Ty}, RelL R as bs →
        (∀ x ∈ as, sizeOf x < sizeOf t) →
        boundedProduct ss' cs' c bs = boundedProduct ss cs c as := by
      intro as bs hab
      induction hab with
      | nil => intro _; simp [boundedProduct]
      | @cons x y as bs hxy _ ih =>
        intro hsz
        have hxlt : sizeOf x < sizeOf t := hsz x (by simp)
        rw [boundedProduct, boundedProduct,
          countBisim_bounded H hc hxy,
          ih (fun z hz => hsz z (List.mem_cons_of_mem _ hz))]
    exact prod hts hts_sz
  · have hlt : sizeOf u < sizeOf t := by rw [ht]; simp
    rw [ht, ht', bounded_count_set, bounded_count_set, countBisim_bounded H hc hu]
  · have hlt1 : sizeOf u < sizeOf t := by rw [ht]; simp; omega
    have hlt2 : sizeOf w < sizeOf t := by rw [ht]; simp; omega
    rw [ht, ht', bounded_count_map, bounded_count_map, countBisim_bounded H hc hu,
      countBisim_bounded H hc hw]
  · subst ht ht'
    cases hd : keyDepth ss cs (sortDepths ss cs) (.ADTType s tps) with
    | none =>
      have hd' := hnone.1 hd
      rw [bounded_count_eq, bounded_count_eq]
      simp [boundedCount, hd, hd']
    | some d =>
      cases hd' : keyDepth ss' cs' (sortDepths ss' cs') (.ADTType s' tps') with
      | none => exact absurd (hnone.2 hd') (by simp [hd])
      | some d' =>
        rw [bounded_count_eq, bounded_count_eq,
          boundedCount_eq hd (k := ((max d d' : Nat) : Int)) (by omega),
          boundedCount_eq hd' (k := ((max d d' : Nat) : Int)) (by omega)]
        exact countBisim_at H hc (max d d') _ _ hR ⟨d, hd, Nat.le_max_left _ _⟩
          ⟨d', hd', Nat.le_max_right _ _⟩
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals assumption

/-- Under an all-types count bisimulation, both programs agree on `keysInf` for related erased types. -/
theorem countBisim_keysInf {Ps P : Program}
    (H : CountBisim (progSorts Ps) (progCtors Ps) (progSorts P) (progCtors P) R)
    {t t' : Ty} (hR : R (erase t) (erase t')) : keysInf P t' = keysInf Ps t := by
  cases Ps; cases P
  simp only [progSorts, progCtors] at H
  simp only [keysInf]
  rw [countBisim_bounded H (Int.le_refl 1) hR]

end CountBisimProofs

/-! ## Count preservation under sort renaming `ρ : Id → Id` -/

mutual
/-- Rename every ADT sort identifier occurring in a type by `ρ`. -/
def renameTy (ρ : Id → Id) : Ty → Ty
  | .TupleType ts => .TupleType (renameTys ρ ts)
  | .SetType u => .SetType (renameTy ρ u)
  | .BagType u => .BagType (renameTy ρ u)
  | .MapType u w => .MapType (renameTy ρ u) (renameTy ρ w)
  | .FunctionType ts u => .FunctionType (renameTys ρ ts) (renameTy ρ u)
  | .ADTType s ts => .ADTType (ρ s) (renameTys ρ ts)
  | .RefinementType x u p => .RefinementType x (renameTy ρ u) p
  | .PiType ps u => .PiType (renameParams ρ ps) (renameTy ρ u)
  | .SigmaType ps u => .SigmaType (renameParams ρ ps) (renameTy ρ u)
  | t => t
def renameTys (ρ : Id → Id) : List Ty → List Ty
  | [] => []
  | t :: ts => renameTy ρ t :: renameTys ρ ts
def renameParams (ρ : Id → Id) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (renameTy ρ t) :: renameParams ρ ps
end

theorem renameTys_append (ρ : Id → Id) : ∀ (a b : List Ty),
    renameTys ρ (append_types a b) = append_types (renameTys ρ a) (renameTys ρ b)
  | [], _ => rfl
  | t :: a, b => by simp only [append_types, renameTys, renameTys_append ρ a b]

theorem renameParams_zip (ρ : Id → Id) : ∀ (xs : List Id) (ts : List Ty),
    renameParams ρ (zip_params xs ts) = zip_params xs (renameTys ρ ts)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, t :: ts => by simp only [zip_params, renameParams, renameTys, renameParams_zip ρ xs ts]

theorem ctx_type_rename (ρ : Id → Id) (x : Id) : ∀ (σ : List Param),
    ctx_type (renameParams ρ σ) x = (ctx_type σ x).map (renameTy ρ)
  | [] => rfl
  | .Param y t :: σ => by
    simp only [renameParams, ctx_type]
    by_cases h : x = y
    · simp [h]
    · simp [h, ctx_type_rename ρ x σ]

mutual
theorem renameTy_erase (ρ : Id → Id) : ∀ (t : Ty), renameTy ρ (erase t) = erase (renameTy ρ t)
  | .TupleType ts => by simp only [erase, renameTy, renameTys_erase ρ ts]
  | .SetType u => by simp only [erase, renameTy, renameTy_erase ρ u]
  | .BagType u => by simp only [erase, renameTy, renameTy_erase ρ u]
  | .MapType u w => by simp only [erase, renameTy, renameTy_erase ρ u, renameTy_erase ρ w]
  | .FunctionType ts u => by simp only [erase, renameTy, renameTys_erase ρ ts, renameTy_erase ρ u]
  | .ADTType _ ts => by simp only [erase, renameTy, renameTys_erase ρ ts]
  | .RefinementType _ u _ => by simp only [erase, renameTy, renameTy_erase ρ u]
  | .PiType ps u => by simp only [erase, renameTy, renameParams_erase ρ ps, renameTy_erase ρ u]
  | .SigmaType ps u => by
    simp only [erase, renameTy, renameTys_append, renameParams_erase ρ ps, renameTys,
      renameTy_erase ρ u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => rfl
theorem renameTys_erase (ρ : Id → Id) : ∀ (ts : List Ty),
    renameTys ρ (erase_all ts) = erase_all (renameTys ρ ts)
  | [] => rfl
  | t :: ts => by simp only [erase_all, renameTys, renameTy_erase ρ t, renameTys_erase ρ ts]
theorem renameParams_erase (ρ : Id → Id) : ∀ (ps : List Param),
    renameTys ρ (erase_params ps) = erase_params (renameParams ρ ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [erase_params, renameTys, renameParams, renameTy_erase ρ t,
      renameParams_erase ρ ps]
end

mutual
theorem renameTy_subst (ρ : Id → Id) (σ : List Param) : ∀ (t : Ty),
    renameTy ρ (subst_type σ t) = subst_type (renameParams ρ σ) (renameTy ρ t)
  | .TupleType ts => by simp only [subst_type, renameTy, renameTys_subst ρ σ ts]
  | .SetType u => by simp only [subst_type, renameTy, renameTy_subst ρ σ u]
  | .BagType u => by simp only [subst_type, renameTy, renameTy_subst ρ σ u]
  | .MapType u w => by simp only [subst_type, renameTy, renameTy_subst ρ σ u, renameTy_subst ρ σ w]
  | .FunctionType ts u => by
    simp only [subst_type, renameTy, renameTys_subst ρ σ ts, renameTy_subst ρ σ u]
  | .ADTType _ ts => by simp only [subst_type, renameTy, renameTys_subst ρ σ ts]
  | .RefinementType _ u _ => by simp only [subst_type, renameTy, renameTy_subst ρ σ u]
  | .PiType ps u => by
    simp only [subst_type, renameTy, renameParams_subst ρ σ ps, renameTy_subst ρ σ u]
  | .SigmaType ps u => by
    simp only [subst_type, renameTy, renameTys_append, renameParams_subst ρ σ ps, renameTys,
      renameTy_subst ρ σ u]
  | .TypeParameter x => by
    simp only [subst_type, renameTy, ctx_type_rename]
    cases ctx_type σ x <;> rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem renameTys_subst (ρ : Id → Id) (σ : List Param) : ∀ (ts : List Ty),
    renameTys ρ (subst_types σ ts) = subst_types (renameParams ρ σ) (renameTys ρ ts)
  | [] => rfl
  | t :: ts => by simp only [subst_types, renameTys, renameTy_subst ρ σ t, renameTys_subst ρ σ ts]
theorem renameParams_subst (ρ : Id → Id) (σ : List Param) : ∀ (ps : List Param),
    renameTys ρ (subst_params σ ps) = subst_params (renameParams ρ σ) (renameParams ρ ps)
  | [] => rfl
  | .Param _ t :: ps => by simp only [subst_params, renameTys, renameParams, renameTy_subst ρ σ t,
      renameParams_subst ρ σ ps]
end

theorem countlessField_renameTy (ρ : Id → Id) : ∀ (t : Ty), countlessField (renameTy ρ t) = countlessField t
  | .IntegerType | .RealType | .StringType | .FunctionType _ _ | .BooleanType | .UnitType
  | .CharType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => rfl

theorem any_countlessField_renameTys (ρ : Id → Id) : ∀ (ts : List Ty),
    (renameTys ρ ts).any countlessField = ts.any countlessField
  | [] => rfl
  | t :: ts => by
    simp only [renameTys, List.any_cons, countlessField_renameTy, any_countlessField_renameTys ρ ts]

/-- Sort `s` in `(ss, cs)` has the same count structure as sort `ρ s` in `(ss', cs')`. -/
def sameSortBy (ρ : Id → Id) (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) (s : Id) : Bool :=
  (noCount ss cs s && noCount ss' cs' (ρ s)) ||
    (decide (countView ss' (ρ s) = countView ss s) &&
      tyssBeq ((sortCtors cs' (ρ s)).map ctorTypes)
        ((sortCtors cs s).map fun x => renameTys ρ (ctorTypes x)))

/-- The sorts of `S` in `(ss, cs)` match their images under `ρ` in `(ss', cs')`. -/
abbrev SameOnBy (ρ : Id → Id) (S : Id → Bool) (ss : List ADTSort) (cs : List Constructor)
    (ss' : List ADTSort) (cs' : List Constructor) : Prop :=
  ∀ s, S s = true → sameSortBy ρ ss cs ss' cs' s = true

section SameOnByProofs
variable {ρ : Id → Id} {S : Id → Bool} {ss : List ADTSort} {cs : List Constructor}
  {ss' : List ADTSort} {cs' : List Constructor}

theorem noCount_sameBy (H : SameOnBy ρ S ss cs ss' cs') {s : Id} (hS : S s = true) :
    noCount ss' cs' (ρ s) = noCount ss cs s := by
  have hs := H s hS
  simp only [sameSortBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
  · rw [h0, h1]
  · rw [noCount_any, noCount_any, hv, tyssBeq_eq hc]
    congr 1
    simp only [List.any_map, Function.comp_def, any_countlessField_renameTys]

mutual
theorem keyDepth_sameBy (H : SameOnBy ρ S ss cs ss' cs') {D D' : Id → Option Nat}
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' (ρ s) = D s) :
    ∀ t : Ty, inS S t = true → keyDepth ss' cs' D' (renameTy ρ t) = keyDepth ss cs D t
  | .TupleType ts, h => by
    simp only [inS] at h; simp only [renameTy, keyDepth]; exact keysDepth_sameBy H hD ts h
  | .SetType u, h => by
    simp only [inS] at h; simp only [renameTy, keyDepth]; exact keyDepth_sameBy H hD u h
  | .MapType u w, h => by
    simp only [inS, Bool.and_eq_true] at h
    simp only [renameTy, keyDepth]; rw [keyDepth_sameBy H hD u h.1, keyDepth_sameBy H hD w h.2]
  | .ADTType s ts, h => by
    simp only [inS, Bool.and_eq_true] at h
    simp only [renameTy, keyDepth, noCount_sameBy H h.1]
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte, Bool.false_eq_true]
      rw [hD s h.1 (by simpa using hn), keysDepth_sameBy H hD ts h.2]
  | .RefinementType _ u _, h => by
    simp only [inS] at h; simp only [renameTy, keyDepth]; exact keyDepth_sameBy H hD u h
  | .SigmaType ps u, h => by
    simp only [inS, Bool.and_eq_true] at h
    simp only [renameTy, keyDepth]; rw [paramsKeyDepth_sameBy H hD ps h.1, keyDepth_sameBy H hD u h.2]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ => by
    simp only [renameTy, keyDepth]
theorem keysDepth_sameBy (H : SameOnBy ρ S ss cs ss' cs') {D D' : Id → Option Nat}
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' (ρ s) = D s) :
    ∀ ts : List Ty, inSs S ts = true → keysDepth ss' cs' D' (renameTys ρ ts) = keysDepth ss cs D ts
  | [], _ => by simp only [renameTys, keysDepth]
  | t :: ts, h => by
    simp only [inSs, Bool.and_eq_true] at h
    simp only [renameTys, keysDepth]; rw [keyDepth_sameBy H hD t h.1, keysDepth_sameBy H hD ts h.2]
theorem paramsKeyDepth_sameBy (H : SameOnBy ρ S ss cs ss' cs') {D D' : Id → Option Nat}
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' (ρ s) = D s) :
    ∀ ps : List Param, inSp S ps = true →
      paramsKeyDepth ss' cs' D' (renameParams ρ ps) = paramsKeyDepth ss cs D ps
  | [], _ => by simp only [renameParams, paramsKeyDepth]
  | .Param _ t :: ps, h => by
    simp only [inSp, Bool.and_eq_true] at h
    simp only [renameParams, paramsKeyDepth]
    rw [keyDepth_sameBy H hD t h.1, paramsKeyDepth_sameBy H hD ps h.2]
end

theorem ctorsDepth_sameBy (H : SameOnBy ρ S ss cs ss' cs') {D D' : Id → Option Nat}
    (hD : ∀ s, S s = true → noCount ss cs s = false → D' (ρ s) = D s) (s : Id) :
    ∀ (xs' xs : List Constructor), xs'.map ctorTypes = xs.map (fun x => renameTys ρ (ctorTypes x)) →
      (∀ x ∈ xs', ctorSortId x = ρ s) → (∀ x ∈ xs, ctorSortId x = s) →
      (∀ x ∈ xs, inSs S (ctorTypes x) = true) →
      ctorsDepth ss' cs' D' (ρ s) xs' = ctorsDepth ss cs D s xs
  | [], [], _, _, _, _ => rfl
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs, hx => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = ρ s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    simp only [ctorsDepth, e, e', ↓reduceIte]
    rw [hm.1, keysDepth_sameBy H hD _ (by simpa only [ctorTypes] using hx _ List.mem_cons_self),
      ctorsDepth_sameBy H hD s xs' xs hm.2
        (fun x hx => hs' x (List.mem_cons_of_mem _ hx)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
        (fun x h => hx x (List.mem_cons_of_mem _ h))]
  | [], _ :: _, hm, _, _, _ | _ :: _, [], hm, _, _, _ => by simp at hm

theorem iterDepths_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) :
    ∀ n s, S s = true → noCount ss cs s = false → iterDepths ss' cs' n (ρ s) = iterDepths ss cs n s
  | 0, _, _, _ => rfl
  | n + 1, s, hS, hn => by
    simp only [iterDepths, stepDepths]
    have hs := H s hS
    simp only [sameSortBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hn,
      Bool.false_and, Bool.false_eq_true, false_or] at hs
    rw [ctorsDepth_filter, ctorsDepth_filter (Q := ss),
      ctorsDepth_sameBy H (iterDepths_sameBy H C n) s _ _ (tyssBeq_eq hs.2)
        (fun _ hx => mem_sortCtors hx) (fun _ hx => mem_sortCtors hx) (C s hS)]

theorem sortDepths_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) (s : Id)
    (hS : S s = true) (hn : noCount ss cs s = false) :
    sortDepths ss' cs' (ρ s) = sortDepths ss cs s := by
  have hn' : noCount ss' cs' (ρ s) = false := by rw [noCount_sameBy H hS, hn]
  rw [sortDepths_fixed (ss := ss') (cs := cs') (ss.length + ss'.length + 1) (by omega) (ρ s) hn',
    iterDepths_sameBy H C _ s hS hn,
    ← sortDepths_fixed (ss := ss) (cs := cs) (ss.length + ss'.length + 1) (by omega) s hn]

mutual
theorem count_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) (k c : Int) :
    ∀ t : Ty, inS S t = true → count_upto ss' cs' k c (renameTy ρ t) = count_upto ss cs k c t
  | .TupleType ts, h => by
    simp only [inS] at h; rw [renameTy, count_upto, count_upto]; exact count_product_sameBy H C k c ts h
  | .SetType u, h => by
    simp only [inS] at h; rw [renameTy, count_upto, count_upto, count_sameBy H C k c u h]
  | .MapType u w, h => by
    simp only [inS, Bool.and_eq_true] at h
    rw [renameTy, count_upto, count_upto, count_sameBy H C k c u h.1, count_sameBy H C k c w h.2]
  | .ADTType s tps, h => by
    simp only [inS, Bool.and_eq_true] at h
    have hs := H s h.1
    simp only [sameSortBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
    · rw [renameTy, count_noCount h1, count_noCount h0]
    · rw [renameTy, count_upto, count_upto]
      cases hl : lookup_sort ss s with
      | Ok srt =>
        obtain ⟨i, tparams, inv, eq⟩ := srt
        cases eq with
        | some q =>
          have hv' : countView ss' (ρ s) = none := by rw [hv]; simp [countView, hl]
          simp only [countView] at hv'; split at hv' <;> simp_all
        | none =>
          have hv' : countView ss' (ρ s) = some tparams := by rw [hv]; simp [countView, hl]
          simp only [countView] at hv'
          split at hv'
          · next i' tparams' inv' hl' =>
            cases hv'; rw [hl']; simp only
            rw [count_ctors_filter, count_ctors_filter (ss := ss), ← renameParams_zip]
            exact count_ctors_sameBy H C k c s _ _ _ (tyssBeq_eq hc) (fun _ hx => mem_sortCtors hx)
              (fun _ hx => mem_sortCtors hx) (C s h.1)
              (fun _ _ hm => inS_of_mem h.2 (mem_zip_params hm))
          · cases hv'
      | Stuck =>
        have hv' : countView ss' (ρ s) = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'; split at hv' <;> simp_all
      | OutOfFuel =>
        have hv' : countView ss' (ρ s) = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'; split at hv' <;> simp_all
  | .BagType _, _ | .RefinementType _ _ _, _ | .FunctionType _ _, _ | .PiType _ _, _
  | .SigmaType _ _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by
    simp [renameTy, count_upto]
termination_by t => (k.toNat, 2, sizeOf t)

theorem count_product_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) (k c : Int) :
    ∀ ts : List Ty, inSs S ts = true →
      count_product ss' cs' k c (renameTys ρ ts) = count_product ss cs k c ts
  | [], _ => by rw [renameTys, count_product, count_product]
  | t :: ts, h => by
    simp only [inSs, Bool.and_eq_true] at h
    rw [renameTys, count_product, count_product, count_sameBy H C k c t h.1,
      count_product_sameBy H C k c ts h.2]
termination_by ts => (k.toNat, 2, sizeOf ts)

theorem count_ctors_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) (k c : Int) (s : Id)
    (σ : List Param) : ∀ (xs' xs : List Constructor),
      xs'.map ctorTypes = xs.map (fun x => renameTys ρ (ctorTypes x)) →
      (∀ x ∈ xs', ctorSortId x = ρ s) → (∀ x ∈ xs, ctorSortId x = s) →
      (∀ x ∈ xs, inSs S (ctorTypes x) = true) → (∀ y u, Param.Param y u ∈ σ → inS S u = true) →
      count_ctors ss' cs' k c (ρ s) (renameParams ρ σ) xs' = count_ctors ss cs k c s σ xs
  | [], [], _, _, _, _, _ => by
    rw [count_ctors.eq_def, count_ctors.eq_def]
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs, hx, hσ => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = ρ s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    have h0 : inSs S (param_types fs) = true := hx _ List.mem_cons_self
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: xs)]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte, e, e']
    rw [count_ctors_sameBy H C k c s σ xs' xs hm.2 (fun x hx => hs' x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (fun x h => hx x (List.mem_cons_of_mem _ h)) hσ]
    rw [hm.1, ← renameTys_subst, ← renameTys_erase,
      count_product_sameBy H C (k - 1) c _ (inSs_erase (inSs_subst hσ h0))]
  | [], _ :: _, hm, _, _, _, _ | _ :: _, [], hm, _, _, _, _ => by simp at hm
termination_by xs' => (k.toNat, 1, sizeOf xs')
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
end

/-- Under sort renaming `ρ`, both programs compute the same `boundedCount` on `inS S` types. -/
theorem boundedCount_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) (c : Int) {t : Ty}
    (ht : inS S t = true) : boundedCount ss' cs' c (renameTy ρ t) = boundedCount ss cs c t := by
  simp only [boundedCount]
  rw [keyDepth_sameBy H (fun s hS hn => sortDepths_sameBy H C s hS hn) t ht]
  cases keyDepth ss cs (sortDepths ss cs) t with
  | none => rfl
  | some d => exact count_sameBy H C _ c t ht

/-- Under sort renaming `ρ`, both programs compute the same `bounded_count` on `inS S` types. -/
theorem bounded_count_sameBy (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) (c : Int) {t : Ty}
    (ht : inS S t = true) : bounded_count ss' cs' c (renameTy ρ t) = bounded_count ss cs c t := by
  rw [bounded_count_eq, bounded_count_eq, boundedCount_sameBy H C c ht]

/-- Under sort renaming `ρ`, a `SameOnBy` relation induces an all-types `CountBisim`. -/
theorem sameOnBy_countBisim (H : SameOnBy ρ S ss cs ss' cs') (C : Closed S cs) :
    CountBisim ss cs ss' cs' (fun t t' => inS S t = true ∧ t' = renameTy ρ t) := by
  refine ⟨fun {t t'} ⟨ht, he⟩ => ?_⟩
  subst he
  cases t with
  | TupleType ts =>
    simp only [inS] at ht
    refine .inr (.inr (.inl ⟨ts, renameTys ρ ts, rfl, rfl, ?_⟩))
    have pairTys : ∀ (us : List Ty), inSs S us = true →
        RelL (fun t t' => inS S t = true ∧ t' = renameTy ρ t) us (renameTys ρ us) := by
      intro us hus
      induction us with
      | nil => exact .nil
      | cons a as ih =>
        simp only [inSs, Bool.and_eq_true] at hus
        exact .cons ⟨hus.1, rfl⟩ (ih hus.2)
    exact pairTys ts ht
  | SetType u =>
    simp only [inS] at ht
    exact .inr (.inr (.inr (.inl ⟨u, renameTy ρ u, rfl, rfl, ht, rfl⟩)))
  | MapType u w =>
    simp only [inS, Bool.and_eq_true] at ht
    exact .inr (.inr (.inr (.inr (.inl ⟨u, w, renameTy ρ u, renameTy ρ w, rfl, rfl,
      ⟨ht.1, rfl⟩, ⟨ht.2, rfl⟩⟩))))
  | ADTType s tps =>
    simp only [inS, Bool.and_eq_true] at ht
    by_cases hn : noCount ss cs s = true
    · refine .inl fun c _ => ?_
      have hn' : noCount ss' cs' (ρ s) = true := by rw [noCount_sameBy H ht.1, hn]
      constructor
      · rw [bounded_count_eq]; unfold boundedCount; simp [keyDepth, hn, count_noCount hn]
      · rw [bounded_count_eq]; unfold boundedCount; dsimp only [renameTy]
        simp [keyDepth, hn', count_noCount hn']
    · have hnf : noCount ss cs s = false := by simpa using hn
      have hn' : noCount ss' cs' (ρ s) = false := by rw [noCount_sameBy H ht.1, hnf]
      have hs := H s ht.1
      simp only [sameSortBy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hnf,
        Bool.false_and, Bool.false_eq_true, false_or] at hs
      cases hv : countView ss s with
      | none =>
        have : noCount ss cs s = true := by simp [noCount, hv]
        rw [hnf] at this; cases this
      | some tparams =>
        have hv' : countView ss' (ρ s) = some tparams := hs.1.trans hv
        have hd_eq : keyDepth ss' cs' (sortDepths ss' cs') (renameTy ρ (.ADTType s tps)) =
            keyDepth ss cs (sortDepths ss cs) (.ADTType s tps) :=
          keyDepth_sameBy H (fun s hS hn => sortDepths_sameBy H C s hS hn) (.ADTType s tps)
            (by simp [inS, ht.1, ht.2])
        refine .inr (.inr (.inr (.inr (.inr ⟨s, tps, ρ s, renameTys ρ tps, tparams, tparams,
          sortCtors cs s, sortCtors cs' (ρ s), rfl, rfl, hnf, hn', hv, hv',
          by rw [hd_eq], .refl _, .refl _, ?_⟩))))
        have hmap := tyssBeq_eq hs.2
        have hσ : ∀ y u, Param.Param y u ∈ zip_params tparams tps → inS S u = true :=
          fun _ _ hm => inS_of_mem ht.2 (mem_zip_params hm)
        have pair : ∀ (xs' xs : List Constructor),
            xs'.map ctorTypes = xs.map (fun x => renameTys ρ (ctorTypes x)) →
            (∀ x ∈ xs, inSs S (ctorTypes x) = true) →
            RelL (fun x x' =>
              RelL (fun t t' => inS S t = true ∧ t' = renameTy ρ t)
                (erase_all (subst_types (zip_params tparams tps) (ctorTypes x)))
                (erase_all (subst_types (zip_params tparams (renameTys ρ tps)) (ctorTypes x'))))
              xs xs' := by
          intro xs' xs hm hx
          induction xs generalizing xs' with
          | nil =>
            cases xs' with
            | nil => exact .nil
            | cons _ _ => simp at hm
          | cons a as ih =>
            cases xs' with
            | nil => simp at hm
            | cons b bs =>
              simp only [List.map_cons, List.cons.injEq] at hm
              refine .cons ?_ (ih bs hm.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz)))
              rw [hm.1, ← renameParams_zip, ← renameTys_subst, ← renameTys_erase]
              have hin := inSs_erase (inSs_subst hσ (hx a List.mem_cons_self))
              generalize erase_all (subst_types (zip_params tparams tps) (ctorTypes a)) = fs at hin ⊢
              induction fs with
              | nil => exact .nil
              | cons f fs ihf =>
                simp only [inSs, Bool.and_eq_true] at hin
                exact .cons ⟨hin.1, rfl⟩ (ihf hin.2)
        exact pair (sortCtors cs' (ρ s)) (sortCtors cs s) hmap (C s ht.1)
  | BooleanType | UnitType | CharType | RoundingModeType | BVType _ _ | FPType _ _ =>
    exact .inr (.inl ⟨by simp [keyDepth], by dsimp only [renameTy]; simp [keyDepth],
      fun _ _ => by dsimp only [renameTy]; simp [count_upto]⟩)
  | IntegerType | RealType | StringType | TypeParameter _ | PropType =>
    refine .inl fun c _ => ?_
    constructor
    · rw [bounded_count_eq]; unfold boundedCount; simp [keyDepth, count_upto]
    · rw [bounded_count_eq]; unfold boundedCount; dsimp only [renameTy]; simp [keyDepth, count_upto]
  | BagType _ | FunctionType _ _ | RefinementType _ _ _ | PiType _ _ | SigmaType _ _ =>
    refine .inl fun c _ => ?_
    constructor
    · rw [bounded_count_eq]; unfold boundedCount; split <;> simp [count_upto]
    · rw [bounded_count_eq]; unfold boundedCount; dsimp only [renameTy]; split <;> simp [count_upto]

end SameOnByProofs

/-- Under sort renaming `ρ`, both programs agree on `keysInf` on `inS S` types. -/
theorem keysInf_sameBy {ρ : Id → Id} {S : Id → Bool} {Ps P : Program}
    (H : SameOnBy ρ S (progSorts Ps) (progCtors Ps) (progSorts P) (progCtors P))
    (C : Closed S (progCtors Ps)) {t : Ty} (ht : inS S t = true) :
    keysInf P (renameTy ρ t) = keysInf Ps t := by
  cases Ps; cases P
  simp only [progSorts, progCtors] at H C
  simp only [keysInf]
  rw [← renameTy_erase, bounded_count_sameBy H C 1 (inS_erase ht)]

/-- Any ADT type that `count_upto` counts has a sort with no equality. -/
theorem count_upto_adt_no_eq {ss : List ADTSort} {cs : List Constructor} {k c m : Int}
    {s : Id} {tps : List Ty} (h : count_upto ss cs k c (.ADTType s tps) = some m) :
    ∃ n tparams inv, lookup_sort ss s = .Ok (.Sort n tparams inv none) := by
  rw [count_upto] at h
  cases hl : lookup_sort ss s with
  | Stuck => rw [hl] at h; cases h
  | OutOfFuel => rw [hl] at h; cases h
  | Ok sd =>
    obtain ⟨n, tparams, inv, eqv⟩ := sd
    cases eqv with
    | none => exact ⟨n, tparams, inv, rfl⟩
    | some f => rw [hl] at h; cases h

/-- Any ADT type that `bounded_count` counts has a sort with no equality. -/
theorem bounded_count_adt_no_eq {ss : List ADTSort} {cs : List Constructor} {c m : Int}
    {s : Id} {tps : List Ty} (h : bounded_count ss cs c (.ADTType s tps) = some m) :
    ∃ n tparams inv, lookup_sort ss s = .Ok (.Sort n tparams inv none) := by
  rw [bounded_count_eq] at h
  unfold boundedCount at h
  cases hd : keyDepth ss cs (sortDepths ss cs) (.ADTType s tps) with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    exact count_upto_adt_no_eq h

/-- Any constructor of a counted ADT type has `sort_equality P cid = none`. -/
theorem bounded_count_ctor_no_eq {P : Program} {c m : Int} {s cid c' : Id}
    {tps : List Ty} {fields : List Param}
    (h : bounded_count (progSorts P) (progCtors P) c (.ADTType s tps) = some m)
    (hc : lookup_ctor (progCtors P) cid = .Ok (.Constructor c' s fields)) :
    sort_equality P cid = none := by
  cases P with
  | Program fs cs ss is eqm ft =>
    simp only [progSorts, progCtors] at h hc
    obtain ⟨n, tparams, inv, hs⟩ := bounded_count_adt_no_eq h
    simp only [sort_equality, hc, hs]

end Inox.CountsSame
