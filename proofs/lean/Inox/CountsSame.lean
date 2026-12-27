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

end Inox.CountsSame
