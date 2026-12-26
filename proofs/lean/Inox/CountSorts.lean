/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountStable
import all Inox.Semantics

@[expose] public section

/-!
# The sorts whose values `count_upto` doesn't count

`count_upto` unfolds a sort that has no equality (`countView`), and counts the constructors of the
sort among those of the program (`count_ctors_filter`). It counts no value of a sort that it doesn't
unfold, nor of a sort with a constructor that has a field of integers, reals, strings or functions,
whatever the type arguments (`noCount`, `count_noCount`).
-/

namespace Inox.Semantics

/-- The sort of a constructor. -/
def ctorSortId : Constructor → Id
  | .Constructor _ s _ => s

/-- The types of the fields of a constructor. -/
def ctorTypes : Constructor → List Ty
  | .Constructor _ _ fs => param_types fs

/-- The constructors of `cs` of the sort `s`. -/
def sortCtors (cs : List Constructor) (s : Id) : List Constructor :=
  cs.filter fun x => decide (ctorSortId x = s)

/-- The type parameters of the sort `s` of `ss`, where `count_upto` unfolds it: it has no
equality. -/
def countView (ss : List ADTSort) (s : Id) : Option (List Id) :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tps _ none) => some tps
  | _ => none

/-- A type of fields that has no count, whatever the type arguments. -/
def countlessField : Ty → Bool
  | .IntegerType | .RealType | .StringType | .FunctionType _ _ => true
  | _ => false

/-- `count_upto` counts no value of the sort `s`: it doesn't unfold it, or one of its
constructors has a field without a count. -/
def noCount (ss : List ADTSort) (cs : List Constructor) (s : Id) : Bool :=
  (countView ss s).isNone || (sortCtors cs s).any fun x => (ctorTypes x).any countlessField

theorem lookup_sort_stuck {s : Id} : ∀ {ss : List ADTSort}, s ∉ sort_ids ss →
    lookup_sort ss s = .Stuck
  | [], _ => by simp [lookup_sort]
  | .Sort t tps inv eq :: ss, h => by
    simp only [sort_ids, List.mem_cons, not_or] at h
    rw [lookup_sort]
    simp only [h.1, ↓reduceDIte]
    exact lookup_sort_stuck h.2

theorem countView_none {ss : List ADTSort} {s : Id} (h : s ∉ sort_ids ss) : countView ss s = none := by
  simp [countView, lookup_sort_stuck h]

/-- `count_ctors` only counts the constructors of the sort. -/
theorem count_ctors_filter {ss : List ADTSort} {cs : List Constructor} {k c : Int} {s : Id}
    {targs : List Param} : ∀ xs : List Constructor,
    count_ctors ss cs k c s targs xs = count_ctors ss cs k c s targs (sortCtors xs s)
  | [] => rfl
  | .Constructor i s2 fs :: xs => by
    have ih := count_ctors_filter (ss := ss) (cs := cs) (k := k) (c := c) (s := s) (targs := targs) xs
    by_cases hs : s2 = s
    · have hf : sortCtors (.Constructor i s2 fs :: xs) s = .Constructor i s2 fs :: sortCtors xs s := by
        simp [sortCtors, ctorSortId, hs]
      rw [hf, count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: sortCtors xs s)]
      simp only [ih]
    · have hf : sortCtors (.Constructor i s2 fs :: xs) s = sortCtors xs s := by
        simp [sortCtors, ctorSortId, hs]
      rw [hf, count_ctors.eq_def]
      by_cases hk : k ≤ 0
      · simp only [hk, ↓reduceDIte]
        rw [count_ctors.eq_def]; simp [hk]
      · simp only [hk, ↓reduceDIte, hs]
        rw [ih]
        cases count_ctors ss cs k c s targs (sortCtors xs s) <;> rfl

theorem countlessField_none {ss : List ADTSort} {cs : List Constructor} {k c : Int} {σ : List Param} :
    ∀ {t : Ty}, countlessField t = true → count_upto ss cs k c (erase (subst_type σ t)) = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .FunctionType _ _, _ => by
    simp [subst_type, erase, count_upto]

theorem count_product_none' {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {ts : List Ty}, (∃ t ∈ ts, count_upto ss cs k c t = none) →
    count_product ss cs k c ts = none
  | [], ⟨_, h, _⟩ => by cases h
  | t :: ts, ⟨u, hu, h⟩ => by
    rw [count_product]
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [h]
    · cases count_upto ss cs k c t with
      | none => rfl
      | some _ => simp only [count_product_none' ⟨u, hu, h⟩]

theorem mem_erase_subst_types {σ : List Param} {t : Ty} : ∀ {ts : List Ty}, t ∈ ts →
    erase (subst_type σ t) ∈ erase_all (subst_types σ ts)
  | [], h => by cases h
  | u :: us, h => by
    simp only [subst_types, erase_all, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_erase_subst_types h)

/-- `count_ctors` counts no value where one of the constructors of the sort has a field without a
count. -/
theorem count_ctors_countless {ss : List ADTSort} {cs : List Constructor} {k c : Int} {s : Id}
    {targs : List Param} : ∀ {xs : List Constructor},
    (∃ x ∈ xs, ctorSortId x = s ∧ (ctorTypes x).any countlessField = true) →
    count_ctors ss cs k c s targs xs = none
  | [], ⟨_, h, _⟩ => by cases h
  | .Constructor i s2 fs :: xs, ⟨x, hx, hs, hf⟩ => by
    rw [count_ctors.eq_def]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [ctorSortId] at hs
      cases count_ctors ss cs k c s targs xs with
      | none => rfl
      | some m =>
        simp only [hs, ↓reduceDIte]
        simp only [ctorTypes, List.any_eq_true] at hf
        obtain ⟨t, ht, htc⟩ := hf
        rw [count_product_none' ⟨_, mem_erase_subst_types ht, countlessField_none htc⟩]
    · rw [count_ctors_countless ⟨x, hx, hs, hf⟩]

/-- A sort of `noCount` has no count. -/
theorem count_noCount {ss : List ADTSort} {cs : List Constructor} {k c : Int} {s : Id}
    {tps : List Ty} (h : noCount ss cs s = true) : count_upto ss cs k c (.ADTType s tps) = none := by
  simp only [noCount, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  rw [count_upto]
  split
  · next tparams inv hl =>
    rcases h with h | h
    · simp [countView, hl] at h
    · rw [count_ctors_filter]
      apply count_ctors_countless
      simp only [List.any_eq_true] at h
      obtain ⟨x, hx, hf⟩ := h
      exact ⟨x, hx, by simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2,
        List.any_eq_true.2 hf⟩
  · rfl

end Inox.Semantics
