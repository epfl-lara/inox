/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehHowe
public import Inox.Joined.SoundBnd
public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section


/-!
# A sound oracle compares related values alike

The fuel-indexed answers of a sound oracle (`Oracle.SoundRest`) on values related by Howe's closure
are eventually the same (`hrespN_of_sound`): equality of values recurses into components, and the
custom equality of a sort runs its function unguarded, which keeps the closure one fuel lower.
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Equivalent (RR scalar)

variable {O : Oracle} {P : Program}

/-- `value_eq` at fuel `n` on `a` and `b` is eventually the same on related values. -/
def VE (O : Oracle) (P : Program) (n : Int) (a b : Value) : Prop :=
  ∀ a' b', HV O P a a' → HV O P b b' → ER2 Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b')

theorem er2_rfl {α : Type} (r : Result α) : ER2 Eq r (fun _ => r) := er2_const (RR.refl (fun _ => rfl) r)

theorem hm_append : ∀ {xs xs' ys ys' : List MapEntry}, HM O P xs xs' → HM O P ys ys' →
    HM O P (append_entries xs ys) (append_entries xs' ys')
  | _, _, _, _, .nil, hy => by simpa [append_entries] using hy
  | _, _, _, _, .cons hk hv hxs, hy => by
    simp only [append_entries]; exact .cons hk hv (hm_append hxs hy)

theorem distinct_keys_bnd (O : Oracle) (P : Program) (n : Int) (acc : List Value) (k w : Value)
    (rest : List MapEntry) :
    distinct_keys O P n acc (.MapEntry k w :: rest) =
      bnd (O.set_contains P n acc k) fun c =>
        if _h : c = true then distinct_keys O P n acc rest
        else bnd (distinct_keys O P n (k :: acc) rest) fun m => .Ok (m + 1) := by
  rw [distinct_keys]
  rcases O.set_contains P n acc k with _ | _ | _ <;> simp only [bnd]
  split
  · rfl
  · rcases distinct_keys O P n (k :: acc) rest with _ | _ | _ <;> rfl

theorem keys_cover_bnd (O : Oracle) (fs cs ss is eq ft) (n : Int) (t : Ty) (xs ys : List MapEntry) :
    keys_cover O (.Program fs cs ss is eq ft) n t xs ys =
      match bounded_count ss cs 1 (erase t) with
      | none => .Ok false
      | some _ => bnd (distinct_keys O (.Program fs cs ss is eq ft) n [] (append_entries xs ys))
          fun k => match bounded_count ss cs (k + 1) (erase t) with
            | some c => .Ok (decide (c ≤ k))
            | none => .Ok false := by
  rw [keys_cover]
  rcases bounded_count ss cs 1 (erase t) with _ | _
  · rfl
  · dsimp only
    rcases distinct_keys O (.Program fs cs ss is eq ft) n [] (append_entries xs ys) with _ | _ | _ <;>
      rfl

section
variable (hS : O.SoundRest) {n : Int} {Q : Value → Prop} (H : ∀ x y, Q x → Q y → VE O P n x y)
include hS H

theorem er2_values_eq : ∀ {xs xs' ys ys' : List Value}, HL O P xs xs' → HL O P ys ys' →
    (∀ x ∈ xs, Q x) → (∀ y ∈ ys, Q y) →
    ER2 Eq (O.values_eq P n xs ys) (fun m => O.values_eq P m xs' ys')
  | [], [], [], [], .nil, .nil, _, _ => by
    simp (config := {singlePass := true}) only [values_eq_sbnd hS]; exact er2_rfl _
  | [], [], _ :: _, _ :: _, .nil, .cons _ _, _, _ => by
    simp (config := {singlePass := true}) only [values_eq_sbnd hS]; exact er2_rfl _
  | _ :: _, _ :: _, [], [], .cons _ _, .nil, _, _ => by
    simp (config := {singlePass := true}) only [values_eq_sbnd hS]; exact er2_rfl _
  | x :: xr, _ :: _, y :: yr, _ :: _, .cons hx tx, .cons hy ty, qx, qy => by
    simp (config := {singlePass := true}) only [values_eq_sbnd hS]
    refine er2_eq_bnd (H x y (qx x (by simp)) (qy y (by simp)) _ _ hx hy) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]
      exact er2_values_eq tx ty (fun a ha => qx a (by simp [ha])) (fun a ha => qy a (by simp [ha]))
    · simp only [hs]; exact er2_rfl _


theorem er2_set_contains {v v' : Value} (hv : HV O P v v') (qv : Q v) :
    ∀ {xs xs' : List Value}, HL O P xs xs' → (∀ x ∈ xs, Q x) →
    ER2 Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v')
  | [], [], .nil, _ => by
    simp (config := {singlePass := true}) only [set_contains_sbnd hS]; exact er2_rfl _
  | x :: xr, _ :: _, .cons hx tx, qx => by
    simp (config := {singlePass := true}) only [set_contains_sbnd hS]
    refine er2_eq_bnd (H x v (qx x (by simp)) qv _ _ hx hv) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]; exact er2_rfl _
    · simp only [hs]
      exact er2_set_contains hv qv tx (fun a ha => qx a (by simp [ha]))

theorem er2_subset {ys ys' : List Value} (hy : HL O P ys ys') (qy : ∀ y ∈ ys, Q y) :
    ∀ {xs xs' : List Value}, HL O P xs xs' → (∀ x ∈ xs, Q x) →
    ER2 Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys')
  | [], [], .nil, _ => by
    simp (config := {singlePass := true}) only [subset_sbnd hS]; exact er2_rfl _
  | x :: xr, _ :: _, .cons hx tx, qx => by
    simp (config := {singlePass := true}) only [subset_sbnd hS]
    refine er2_eq_bnd (er2_set_contains hS H hx (qx x (by simp)) hy qy) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]
      exact er2_subset hy qy tx (fun a ha => qx a (by simp [ha]))
    · simp only [hs]; exact er2_rfl _

theorem er2_bag_get {v v' : Value} (hv : HV O P v v') (qv : Q v) :
    ∀ {xs xs' : List BagEntry}, HB O P xs xs' → (∀ x k, BagEntry.BagEntry x k ∈ xs → Q x) →
    ER2 Eq (O.bag_get P n xs v) (fun m => O.bag_get P m xs' v')
  | [], [], .nil, _ => by
    simp (config := {singlePass := true}) only [bag_get_sbnd hS]; exact er2_rfl _
  | .BagEntry x k :: xr, _ :: _, .cons hx tx, qx => by
    simp (config := {singlePass := true}) only [bag_get_sbnd hS]
    refine er2_eq_bnd (H x v (qx x k (by simp)) qv _ _ hx hv) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]; exact er2_rfl _
    · simp only [hs]
      exact er2_bag_get hv qv tx (fun a j ha => qx a j (by simp [ha]))

theorem er2_sub_bag {ys ys' : List BagEntry} (hy : HB O P ys ys')
    (qy : ∀ y k, BagEntry.BagEntry y k ∈ ys → Q y) :
    ∀ {xs xs' : List BagEntry}, HB O P xs xs' → (∀ x k, BagEntry.BagEntry x k ∈ xs → Q x) →
    ER2 Eq (O.sub_bag P n xs ys) (fun m => O.sub_bag P m xs' ys')
  | [], [], .nil, _ => by
    simp (config := {singlePass := true}) only [sub_bag_sbnd hS]; exact er2_rfl _
  | .BagEntry x k :: xr, _ :: _, .cons hx tx, qx => by
    simp (config := {singlePass := true}) only [sub_bag_sbnd hS]
    refine er2_eq_bnd (er2_bag_get hS H hx (qx x k (by simp)) hy qy) fun j => ?_
    by_cases hs : k = j
    · simp only [hs, dite_true]
      exact er2_sub_bag hy qy tx (fun a j ha => qx a j (by simp [ha]))
    · simp only [hs]; exact er2_rfl _

/-- Map lookups give related values, which are the default or values of the entries. -/
theorem er2_map_get {k k' d d' : Value} (hk : HV O P k k') (qk : Q k) (hd : HV O P d d') :
    ∀ {xs xs' : List MapEntry}, HM O P xs xs' → (∀ x v, MapEntry.MapEntry x v ∈ xs → Q x) →
    ER2 (fun v v' => HV O P v v' ∧ (v = d ∨ ∃ x, MapEntry.MapEntry x v ∈ xs))
      (O.map_get P n xs k d) (fun m => O.map_get P m xs' k' d')
  | [], [], .nil, _ => by
    simp (config := {singlePass := true}) only [map_get_sbnd hS]
    exact er2_const ⟨hd, .inl rfl⟩
  | .MapEntry x v :: xr, _ :: _, .cons hx hv tx, qx => by
    simp (config := {singlePass := true}) only [map_get_sbnd hS]
    refine er2_eq_bnd (H x k (qx x v (by simp)) qk _ _ hx hk) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]; exact er2_const ⟨hv, .inr ⟨x, by simp⟩⟩
    · simp only [hs]
      refine er2_mono ?_ (er2_map_get hk qk hd tx (fun a j ha => qx a j (by simp [ha])))
      rintro a b ⟨hab, h | ⟨y, hy⟩⟩
      · exact ⟨hab, .inl h⟩
      · exact ⟨hab, .inr ⟨y, by simp [hy]⟩⟩

theorem er2_same_entries {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hx : HM O P xs xs') (hd : HV O P d d') (hy : HM O P ys ys') (he : HV O P e e')
    (qx : ∀ x v, MapEntry.MapEntry x v ∈ xs → Q x ∧ Q v) (qd : Q d)
    (qy : ∀ x v, MapEntry.MapEntry x v ∈ ys → Q x ∧ Q v) (qe : Q e) :
    ∀ {ks ks' : List MapEntry}, HM O P ks ks' → (∀ x v, MapEntry.MapEntry x v ∈ ks → Q x) →
    ER2 Eq (O.same_entries P n ks xs d ys e) (fun m => O.same_entries P m ks' xs' d' ys' e')
  | [], [], .nil, _ => by
    simp (config := {singlePass := true}) only [same_entries_sbnd hS]; exact er2_rfl _
  | .MapEntry k v :: kr, _ :: _, .cons hk _ tk, qk => by
    simp (config := {singlePass := true}) only [same_entries_sbnd hS]
    have qk0 := qk k v (by simp)
    refine er2_bnd (er2_map_get hS H hk qk0 hd hx (fun a b h => (qx a b h).1)) ?_
    rintro a a' ⟨haa, qa⟩
    refine er2_bnd (er2_map_get hS H hk qk0 he hy (fun a b h => (qy a b h).1)) ?_
    rintro b b' ⟨hbb, qb⟩
    have qa' : Q a := by
      rcases qa with rfl | ⟨x, hm⟩
      · exact qd
      · exact (qx _ _ hm).2
    have qb' : Q b := by
      rcases qb with rfl | ⟨x, hm⟩
      · exact qe
      · exact (qy _ _ hm).2
    refine er2_eq_bnd (H a b qa' qb' _ _ haa hbb) fun s => ?_
    refine er2_eq_bnd (er2_same_entries hx hd hy he qx qd qy qe tk (fun a j ha => qk a j (by simp [ha])))
      fun t => er2_rfl _

theorem er2_distinct_keys : ∀ {es es' : List MapEntry} {acc acc' : List Value},
    HM O P es es' → HL O P acc acc' → (∀ x ∈ acc, Q x) → (∀ x v, MapEntry.MapEntry x v ∈ es → Q x) →
    ER2 Eq (distinct_keys O P n acc es) (fun m => distinct_keys O P m acc' es')
  | [], [], _, _, .nil, _, _, _ => by simp only [distinct_keys]; exact er2_rfl _
  | .MapEntry k w :: rest, _ :: _, acc, acc', .cons hk _ tk, ha, qa, qk => by
    simp only [distinct_keys_bnd]
    have qk0 := qk k w (by simp)
    refine er2_eq_bnd (er2_set_contains hS H hk qk0 ha qa) fun c => ?_
    by_cases hc : c = true
    · simp only [hc, dite_true]
      exact er2_distinct_keys tk ha qa fun x v h => qk x v (by simp [h])
    · simp only [hc]
      refine er2_eq_bnd (er2_distinct_keys tk (.cons hk ha) ?_ fun x v h => qk x v (by simp [h]))
        fun _ => er2_rfl _
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact qk0
      · exact qa x hx

theorem er2_keys_cover {t : Ty} {xs xs' ys ys' : List MapEntry} (hx : HM O P xs xs')
    (hy : HM O P ys ys') (qx : ∀ x v, MapEntry.MapEntry x v ∈ xs → Q x)
    (qy : ∀ x v, MapEntry.MapEntry x v ∈ ys → Q x) :
    ER2 Eq (keys_cover O P n t xs ys) (fun m => keys_cover O P m t xs' ys') := by
  cases P with
  | Program fs cs ss is eq ft =>
  simp only [keys_cover_bnd]
  rcases bounded_count ss cs 1 (erase t) with _ | _
  · exact er2_rfl _
  · refine er2_eq_bnd (er2_distinct_keys hS H (hm_append hx hy) .nil (by simp) fun x v h => ?_)
      fun _ => er2_rfl _
    rcases mem_append_entries.mp h with h | h
    · exact qx x v h
    · exact qy x v h

end


/-! ## Equality of related values -/

section
variable (hS : O.SoundRest)
include hS

theorem value_eq_kind {a b : Value} (h : vkind a ≠ vkind b) (m : Int) :
    O.value_eq P m a b = .Stuck := by
  rw [value_eq_sbnd hS]; cases a <;> cases b <;> simp_all [vkind]

theorem value_eq_scalar_fuel {a : Value} (ha : scalar a = true) (b : Value) (m m' : Int) :
    O.value_eq P m a b = O.value_eq P m' a b := by
  rw [value_eq_sbnd hS, value_eq_sbnd hS]; cases a <;> simp [scalar] at ha <;> rfl

theorem value_eq_scalar_strict {a : Value} (ha : scalar a = true) (b : Value)
    (hb : scalar b = false) (m : Int) : O.value_eq P m a b = .Stuck :=
  value_eq_kind hS (by cases a <;> cases b <;> simp_all [scalar, vkind]) m

variable {n : Int} (hpred : 0 < n → HvEval O P false (n - 1))
include hpred

theorem ve_all_step (k : Nat) (IH : ∀ x y : Value, sizeOf x < k → sizeOf y < k → VE O P n x y)
    (a b : Value) (ha : sizeOf a ≤ k) (hb : sizeOf b ≤ k) : VE O P n a b := by
  intro a' b' haa hbb
  by_cases hsa : scalar a = true
  · rcases hv_scalar_or haa with rfl | ⟨h1, _⟩
    · exact er2_tail 0 (fun m _ => value_eq_scalar_fuel hS hsa b' m n)
        (er2_const (hv_strict1 (fun _ => rfl) (fun b => O.value_eq P n a b)
          (fun b hb => value_eq_scalar_strict hS hsa b hb n) hbb))
    · simp [h1] at hsa
  by_cases hk : vkind a ≠ vkind b
  · have hk' : vkind a' ≠ vkind b' := by rw [hv_kind haa, hv_kind hbb]; exact hk
    rw [value_eq_kind hS hk n]
    exact er2_tail 0 (fun m _ => value_eq_kind hS hk' m) (er2_rfl _)
  simp only [ne_eq, Decidable.not_not] at hk
  cases a with
  | TupleV xs =>
    cases b <;> simp [vkind] at hk
    rename_i ys
    obtain ⟨xs', rfl, hx⟩ := hv_tuple haa
    obtain ⟨ys', rfl, hy⟩ := hv_tuple hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    simp at ha hb
    exact er2_values_eq hS (Q := fun x => sizeOf x < k) IH hx hy
      (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega)
      (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega)
  | SetV t xs =>
    cases b <;> simp [vkind] at hk
    rename_i u ys
    obtain ⟨xs', rfl, hx⟩ := hv_set haa
    obtain ⟨ys', rfl, hy⟩ := hv_set hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    simp at ha hb
    have qx : ∀ x ∈ xs, sizeOf x < k := fun x hm => by have := List.sizeOf_lt_of_mem hm; omega
    have qy : ∀ x ∈ ys, sizeOf x < k := fun x hm => by have := List.sizeOf_lt_of_mem hm; omega
    refine er2_eq_bnd (er2_subset hS (Q := fun x => sizeOf x < k) IH hy qy hx qx) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]; exact er2_subset hS (Q := fun x => sizeOf x < k) IH hx qx hy qy
    · simp only [hs]; exact er2_rfl _
  | BagV t xs =>
    cases b <;> simp [vkind] at hk
    rename_i u ys
    obtain ⟨xs', rfl, hx⟩ := hv_bag haa
    obtain ⟨ys', rfl, hy⟩ := hv_bag hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    simp at ha hb
    have qx : ∀ x j, BagEntry.BagEntry x j ∈ xs → sizeOf x < k := fun x j hm => by
      have := List.sizeOf_lt_of_mem hm; simp at this; omega
    have qy : ∀ x j, BagEntry.BagEntry x j ∈ ys → sizeOf x < k := fun x j hm => by
      have := List.sizeOf_lt_of_mem hm; simp at this; omega
    refine er2_eq_bnd (er2_sub_bag hS (Q := fun x => sizeOf x < k) IH hy qy hx qx) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]; exact er2_sub_bag hS (Q := fun x => sizeOf x < k) IH hx qx hy qy
    · simp only [hs]; exact er2_rfl _
  | MapV kt vt xs d =>
    cases b <;> simp [vkind] at hk
    rename_i kt2 vt2 ys e
    obtain ⟨xs', d', rfl, hx, hd⟩ := hv_map haa
    obtain ⟨ys', e', rfl, hy, he⟩ := hv_map hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    simp at ha hb
    have qx : ∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < k ∧ sizeOf v < k := fun x v hm => by
      have := List.sizeOf_lt_of_mem hm; simp at this; omega
    have qy : ∀ x v, MapEntry.MapEntry x v ∈ ys → sizeOf x < k ∧ sizeOf v < k := fun x v hm => by
      have := List.sizeOf_lt_of_mem hm; simp at this; omega
    refine er2_eq_bnd (IH d e (by omega) (by omega) _ _ hd he) fun s => ?_
    by_cases hs : s = true
    · simp only [hs, dite_true]
      refine er2_eq_bnd (er2_same_entries hS (Q := fun x => sizeOf x < k) IH hx hd hy he qx
        (by omega) qy (by omega) hx (fun x v h => (qx x v h).1)) fun l => ?_
      by_cases hl : l = true
      · simp only [hl, dite_true]
        exact er2_same_entries hS (Q := fun x => sizeOf x < k) IH hx hd hy he qx
          (by omega) qy (by omega) hy (fun x v h => (qy x v h).1)
      · simp only [hl]; exact er2_rfl _
    · have hs' : s = false := by simpa using hs
      subst hs'
      simp only [Bool.false_eq_true, ↓reduceDIte]
      refine er2_eq_bnd (er2_keys_cover hS (Q := fun x => sizeOf x < k) IH hx hy
        (fun x v h => (qx x v h).1) (fun x v h => (qy x v h).1)) fun all => ?_
      by_cases hall : all = true
      · simp only [hall, dite_true]
        refine er2_eq_bnd (er2_same_entries hS (Q := fun x => sizeOf x < k) IH hx hd hy he qx
          (by omega) qy (by omega) hx (fun x v h => (qx x v h).1)) fun l => ?_
        by_cases hl : l = true
        · simp only [hl, dite_true]
          exact er2_same_entries hS (Q := fun x => sizeOf x < k) IH hx hd hy he qx
            (by omega) qy (by omega) hy (fun x v h => (qy x v h).1)
        · simp only [hl]; exact er2_rfl _
      · simp only [hall]; exact er2_rfl _
  | ADTV c tps xs =>
    cases b <;> simp [vkind] at hk
    rename_i c2 tps2 ys
    obtain ⟨xs', rfl, hx⟩ := hv_adt haa
    obtain ⟨ys', rfl, hy⟩ := hv_adt hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    simp at ha hb
    dsimp only
    generalize sort_equality P c = so
    cases so with
    | some f =>
      dsimp only
      cases hx with
      | nil => exact er2_rfl _
      | cons hx0 hxs =>
        cases hxs with
        | cons _ _ => exact er2_rfl _
        | nil =>
          cases hy with
          | nil => exact er2_rfl _
          | cons hy0 hys =>
            cases hys with
            | cons _ _ => exact er2_rfl _
            | nil =>
              dsimp only
              refine er2_bnd (hv_call hpred f tps [] (.cons hx0 (.cons hy0 .nil))) fun r r' hr => ?_
              exact er2_const (hv_strict1 (fun _ => rfl)
                (fun r => match r with | .BoolV same => Result.Ok same | _ => Result.Stuck)
                (fun r h => by cases r <;> simp_all [scalar]) hr)
    | none =>
      by_cases hc : c = c2
      · simp only [hc, dite_true]
        exact er2_values_eq hS (Q := fun x => sizeOf x < k) IH hx hy
          (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega)
          (fun x hm => by have := List.sizeOf_lt_of_mem hm; omega)
      · simp only [hc, dite_false]; exact er2_rfl _
  | ClosureV ps body env =>
    cases b <;> simp [vkind] at hk
    rename_i ps2 body2 env2
    cases env; cases env2
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hv_clo haa
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hv_clo hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    exact er2_rfl _
  | PropV e env =>
    cases b <;> simp [vkind] at hk
    rename_i e2 env2
    cases env; cases env2
    obtain ⟨_, rfl, _⟩ := hv_prop haa
    obtain ⟨_, rfl, _⟩ := hv_prop hbb
    simp (config := {singlePass := true}) only [value_eq_sbnd hS]
    exact er2_rfl _
  | _ => simp [scalar] at hsa

theorem ve_all : ∀ k : Nat, ∀ x y : Value, sizeOf x < k → sizeOf y < k → VE O P n x y
  | 0 => fun _ _ h => absurd h (by omega)
  | k + 1 => fun x y hx hy => ve_all_step hS hpred k (ve_all k) x y (by omega) (by omega)

/-- A sound oracle's equality is eventually the same on related values. -/
theorem ve (a b : Value) : VE O P n a b :=
  ve_all hS hpred (sizeOf a + sizeOf b + 1) a b (by omega) (by omega)

end

end Inox.Joined
