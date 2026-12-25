/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountBound
import all Inox.Semantics

@[expose] public section

/-!
# The count of the semantics is the count at a depth that is always deep enough

`keys_cover` counts the values of the type of the keys with `bounded_count`, which computes the
depths of the sorts as a list (`sort_depths`) and the depth of the type from it (`key_depth`). These
are the depths of `Inox.CountBound` (`sortDepths`, `keyDepth`) on the sorts that `count_upto` may
count, so that `bounded_count` is `boundedCount` (`bounded_count_eq`): the count of `count_upto` at
every depth above that of the type (`boundedCount_eq`).
-/

namespace Inox.Semantics

theorem countless_field_eq : ∀ t : Ty, countless_field t = countlessField t
  | .IntegerType | .RealType | .StringType | .FunctionType _ _ => by
    simp [countless_field, countlessField]
  | .BooleanType | .UnitType | .CharType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [countless_field, countlessField]

theorem any_countless_field_eq : ∀ ts : List Ty, any_countless_field ts = ts.any countlessField
  | [] => rfl
  | t :: ts => by simp [any_countless_field, countless_field_eq, any_countless_field_eq ts]

theorem ctors_countless_eq (s : Id) : ∀ cs : List Constructor,
    ctors_countless s cs = (sortCtors cs s).any fun x => (ctorTypes x).any countlessField
  | [] => rfl
  | .Constructor i s2 fs :: cs => by
    by_cases h : s2 = s
    · simp [ctors_countless, sortCtors, ctorSortId, ctorTypes, h, any_countless_field_eq,
        ctors_countless_eq s cs]
    · simp [ctors_countless, sortCtors, ctorSortId, h, ctors_countless_eq s cs]

/-- `sort_uncounted` is `noCount`. -/
theorem sort_uncounted_eq (ss : List ADTSort) (cs : List Constructor) (s : Id) :
    sort_uncounted ss cs s = noCount ss cs s := by
  unfold sort_uncounted noCount countView
  split
  · next i tps inv hl => simp [hl, ctors_countless_eq]
  · next hl =>
    split
    · next i tps inv hl' => exact absurd hl' (hl i tps inv)
    · rfl

/-! ## Depths as lists and as functions -/

/-- The depths of a list of depths. -/
def depthFn (ds : List SortDepth) (s : Id) : Option Nat := (lookup_depth ds s).map Int.toNat

/-- The depths of the list are not negative. -/
def DepthsNN (ds : List SortDepth) : Prop := ∀ s d, lookup_depth ds s = some d → 0 ≤ d

theorem depth_max_eq : ∀ a b : Option Nat,
    depth_max (a.map Int.ofNat) (b.map Int.ofNat) = (omax a b).map Int.ofNat
  | none, _ => rfl
  | some _, none => rfl
  | some x, some y => by
    simp only [Option.map, depth_max, omax]
    by_cases h : (Int.ofNat x) ≤ Int.ofNat y
    · simp only [h, ↓reduceDIte, Option.some.injEq]; simp only [Int.ofNat_eq_natCast] at *; omega
    · simp only [h, ↓reduceDIte, Option.some.injEq]; simp only [Int.ofNat_eq_natCast] at *; omega

section
variable {ss : List ADTSort} {cs : List Constructor} {ds : List SortDepth}

theorem lookup_depthFn (hn : DepthsNN ds) (s : Id) :
    lookup_depth ds s = (depthFn ds s).map Int.ofNat := by
  unfold depthFn
  cases h : lookup_depth ds s with
  | none => rfl
  | some d =>
    have := hn s d h
    simp only [Option.map, Option.some.injEq, Int.ofNat_eq_natCast]; omega

mutual
theorem key_depth_eq (hn : DepthsNN ds) : ∀ t : Ty,
    key_depth ss cs ds t = (keyDepth ss cs (depthFn ds) t).map Int.ofNat
  | .TupleType ts => by rw [key_depth, keyDepth]; exact keys_depth_eq hn ts
  | .SetType u => by rw [key_depth, keyDepth]; exact key_depth_eq hn u
  | .MapType u w => by
    rw [key_depth, keyDepth, key_depth_eq hn u, key_depth_eq hn w, depth_max_eq]
  | .ADTType s ts => by
    rw [key_depth, keyDepth, sort_uncounted_eq]
    by_cases h : noCount ss cs s = true
    · simp [h]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]
      rw [lookup_depthFn hn s, keys_depth_eq hn ts]
      cases depthFn ds s <;> cases keysDepth ss cs (depthFn ds) ts <;> simp
  | .RefinementType _ u _ => by rw [key_depth, keyDepth]; exact key_depth_eq hn u
  | .SigmaType ps u => by
    rw [key_depth, keyDepth, params_key_depth_eq hn ps, key_depth_eq hn u, depth_max_eq]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .FunctionType _ _ | .PropType | .PiType _ _ => by simp [key_depth, keyDepth]
theorem keys_depth_eq (hn : DepthsNN ds) : ∀ ts : List Ty,
    keys_depth ss cs ds ts = (keysDepth ss cs (depthFn ds) ts).map Int.ofNat
  | [] => by simp [keys_depth, keysDepth]
  | t :: ts => by rw [keys_depth, keysDepth, key_depth_eq hn t, keys_depth_eq hn ts, depth_max_eq]
theorem params_key_depth_eq (hn : DepthsNN ds) : ∀ ps : List Param,
    params_key_depth ss cs ds ps = (paramsKeyDepth ss cs (depthFn ds) ps).map Int.ofNat
  | [] => by simp [params_key_depth, paramsKeyDepth]
  | .Param _ t :: ps => by
    rw [params_key_depth, paramsKeyDepth, key_depth_eq hn t, params_key_depth_eq hn ps,
      depth_max_eq]
end

theorem ctors_depth_eq (hn : DepthsNN ds) (s : Id) : ∀ xs : List Constructor,
    ctors_depth ss cs ds s xs = (ctorsDepth ss cs (depthFn ds) s xs).map Int.ofNat
  | [] => by simp [ctors_depth, ctorsDepth]
  | .Constructor _ s2 fs :: xs => by
    by_cases h : s2 = s
    · simp only [ctors_depth, ctorsDepth, h, ↓reduceDIte, ↓reduceIte]
      rw [keys_depth_eq hn, ctors_depth_eq hn s xs, depth_max_eq]
    · simp only [ctors_depth, ctorsDepth, h, ↓reduceDIte, ↓reduceIte]
      exact ctors_depth_eq hn s xs

theorem lookup_step (ds : List SortDepth) (s : Id) : ∀ ids : List Id,
    lookup_depth (step_depths ss cs ds ids) s =
      if s ∈ ids then (ctors_depth ss cs ds s cs).map (· + 1) else none
  | [] => by simp [step_depths, lookup_depth]
  | x :: ids => by
    rw [step_depths]
    have ih := lookup_step ds s ids
    by_cases hx : x = s
    · subst hx
      cases h : ctors_depth ss cs ds x cs with
      | none => simp only [ih, h]; simp
      | some d => simp [lookup_depth]
    · cases h : ctors_depth ss cs ds x cs with
      | none => simp only [ih]; simp [Ne.symm hx]
      | some d =>
        simp only [lookup_depth, hx, ↓reduceDIte, ih]
        simp [Ne.symm hx]

theorem step_nn (hn : DepthsNN ds) (ids : List Id) : DepthsNN (step_depths ss cs ds ids) := by
  intro s d h
  rw [lookup_step] at h
  split at h
  · rw [ctors_depth_eq hn] at h
    simp only [Option.map_map, Option.map_eq_some_iff, Function.comp] at h
    obtain ⟨m, _, rfl⟩ := h
    simp only [Int.ofNat_eq_natCast]; omega
  · cases h

theorem step_eq (hn : DepthsNN ds) :
    DepthsEq ss cs (depthFn (step_depths ss cs ds (sort_ids ss))) (stepDepths ss cs (depthFn ds)) := by
  intro s hs
  show (lookup_depth (step_depths ss cs ds (sort_ids ss)) s).map Int.toNat =
    stepDepths ss cs (depthFn ds) s
  rw [lookup_step]
  simp only [mem_of_noCount hs, ↓reduceIte, ctors_depth_eq hn, stepDepths, Option.map_map,
    Function.comp_def]
  cases ctorsDepth ss cs (depthFn ds) s cs with
  | none => rfl
  | some a => simp only [Option.map, Int.ofNat_eq_natCast, Option.some.injEq]; omega

end

theorem DepthsEq.trans {ss : List ADTSort} {cs : List Constructor} {D E F : Id → Option Nat}
    (h1 : DepthsEq ss cs D E) (h2 : DepthsEq ss cs E F) : DepthsEq ss cs D F :=
  fun s hs => (h1 s hs).trans (h2 s hs)

/-- `n` steps of the depths, from `D`. -/
def stepsFrom (ss : List ADTSort) (cs : List Constructor) : Nat → (Id → Option Nat) → Id → Option Nat
  | 0, D => D
  | n + 1, D => stepsFrom ss cs n (stepDepths ss cs D)

theorem stepsFrom_congr {ss : List ADTSort} {cs : List Constructor} :
    ∀ (n : Nat) {D E : Id → Option Nat}, DepthsEq ss cs D E →
      DepthsEq ss cs (stepsFrom ss cs n D) (stepsFrom ss cs n E)
  | 0, _, _, h => h
  | n + 1, _, _, h => stepsFrom_congr n (fun s _ => stepDepths_congr h s)

theorem stepsFrom_succ {ss : List ADTSort} {cs : List Constructor} :
    ∀ (n : Nat) (D : Id → Option Nat),
      stepsFrom ss cs n (stepDepths ss cs D) = stepDepths ss cs (stepsFrom ss cs n D)
  | 0, _ => rfl
  | n + 1, D => stepsFrom_succ n (stepDepths ss cs D)

theorem iterDepths_stepsFrom {ss : List ADTSort} {cs : List Constructor} :
    ∀ n : Nat, iterDepths ss cs n = stepsFrom ss cs n (fun _ => none)
  | 0 => rfl
  | n + 1 => by
    show stepDepths ss cs (iterDepths ss cs n) = stepsFrom ss cs n (stepDepths ss cs fun _ => none)
    rw [stepsFrom_succ, iterDepths_stepsFrom n]

theorem iter_depths_eq {ss : List ADTSort} {cs : List Constructor} :
    ∀ (n : Nat) (ds : List SortDepth), DepthsNN ds →
      DepthsNN (iter_depths ss cs n ds) ∧
        DepthsEq ss cs (depthFn (iter_depths ss cs n ds)) (stepsFrom ss cs n (depthFn ds))
  | 0, ds, hn => by
    rw [iter_depths]; simp only [↓reduceDIte, show ((0 : Nat) : Int) ≤ 0 by omega]
    exact ⟨hn, fun _ _ => rfl⟩
  | n + 1, ds, hn => by
    rw [iter_depths]
    simp only [show ¬(((n + 1 : Nat) : Int) ≤ 0) by omega, ↓reduceDIte,
      show ((n + 1 : Nat) : Int) - 1 = ((n : Nat) : Int) by omega]
    obtain ⟨h1, h2⟩ := iter_depths_eq n _ (step_nn hn (sort_ids ss))
    exact ⟨h1, h2.trans (stepsFrom_congr n (step_eq hn))⟩

theorem sort_count_length : ∀ ss : List ADTSort, sort_count ss = (ss.length : Int)
  | [] => rfl
  | _ :: ss => by simp only [sort_count, List.length_cons, sort_count_length ss]; omega

/-- The depths of `sort_depths` are those of `sortDepths`, on the sorts that may be counted. -/
theorem sort_depths_eq (ss : List ADTSort) (cs : List Constructor) :
    DepthsNN (sort_depths ss cs) ∧ DepthsEq ss cs (depthFn (sort_depths ss cs)) (sortDepths ss cs) := by
  unfold sort_depths
  rw [sort_count_length, show (ss.length : Int) + 1 = ((ss.length + 1 : Nat) : Int) by omega]
  obtain ⟨h1, h2⟩ := iter_depths_eq (ss := ss) (cs := cs) (ss.length + 1) [] (by
    intro s d h; simp [lookup_depth] at h)
  refine ⟨h1, h2.trans ?_⟩
  have e : depthFn [] = fun _ => none := by funext s; simp [depthFn, lookup_depth]
  rw [e, ← iterDepths_stepsFrom]
  intro s _; rfl

/-- The count of the semantics is the count at a depth that is always deep enough. -/
theorem bounded_count_eq (ss : List ADTSort) (cs : List Constructor) (c : Int) (t : Ty) :
    bounded_count ss cs c t = boundedCount ss cs c t := by
  obtain ⟨hn, he⟩ := sort_depths_eq ss cs
  unfold bounded_count boundedCount
  rw [key_depth_eq hn, keyDepth_congr he]
  cases keyDepth ss cs (sortDepths ss cs) t <;> rfl

/-- A type with a count has it at some depth. -/
theorem count_of_bounded {ss : List ADTSort} {cs : List Constructor} {c : Int} {t : Ty} {m : Int}
    (h : bounded_count ss cs c t = some m) : ∃ k, count_upto ss cs k c t = some m := by
  rw [bounded_count_eq] at h; unfold boundedCount at h
  cases e : keyDepth ss cs (sortDepths ss cs) t with
  | none => rw [e] at h; cases h
  | some d => rw [e] at h; exact ⟨d, h⟩

/-- A type that `count_upto` doesn't count at any depth has no count. -/
theorem bounded_count_none {ss : List ADTSort} {cs : List Constructor} {c : Int} {t : Ty}
    (h : ∀ k, count_upto ss cs k c t = none) : bounded_count ss cs c t = none := by
  rw [bounded_count_eq]; unfold boundedCount
  cases keyDepth ss cs (sortDepths ss cs) t <;> simp [h]

/-- A type of a depth that `count_upto` counts alike at every depth has that count. -/
theorem bounded_count_all {ss : List ADTSort} {cs : List Constructor} {c : Int} {t : Ty}
    {v : Option Int} (hd : keyDepth ss cs (sortDepths ss cs) t ≠ none)
    (h : ∀ k, count_upto ss cs k c t = v) : bounded_count ss cs c t = v := by
  rw [bounded_count_eq]; unfold boundedCount
  cases e : keyDepth ss cs (sortDepths ss cs) t with
  | none => exact absurd e hd
  | some d => exact h _

end Inox.Semantics
