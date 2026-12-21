/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehHowe
import Inox.Joined.SoundBnd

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

theorem ve_step (k : Nat) (IH : ∀ x y : Value, sizeOf x < k → sizeOf y < k → VE O P n x y)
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
    · simp only [hs]; exact er2_rfl _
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
  | k + 1 => fun x y hx hy => ve_step hS hpred k (ve_all k) x y (by omega) (by omega)

/-- A sound oracle's equality is eventually the same on related values. -/
theorem ve (a b : Value) : VE O P n a b :=
  ve_all hS hpred (sizeOf a + sizeOf b + 1) a b (by omega) (by omega)

/-- A sound oracle answers alike at fuel `n` on related values, given that unguarded evaluation one
step lower keeps Howe's closure. -/
theorem hrespN_of_sound (hB : HRespB O P) : HRespN O P n where
  toHRespB := hB
  value_eq a a' b b' ha hb := ve hS hpred a b a' b' ha hb
  set_contains _xs _ys _v _w hl hv :=
    er2_set_contains hS (Q := fun _ => True) (fun x y _ _ => ve hS hpred x y) hv trivial hl
      (fun _ _ => trivial)
  subset _xs _xs' _ys _ys' hx hy :=
    er2_subset hS (Q := fun _ => True) (fun x y _ _ => ve hS hpred x y) hy (fun _ _ => trivial) hx
      (fun _ _ => trivial)
  bag_get _xs _ys _v _w hl hv :=
    er2_bag_get hS (Q := fun _ => True) (fun x y _ _ => ve hS hpred x y) hv trivial hl
      (fun _ _ _ => trivial)
  map_get _xs _ys _k _k' _d _d' hm hk hd :=
    er2_mono (fun _ _ h => h.1) (er2_map_get hS (Q := fun _ => True)
      (fun x y _ _ => ve hS hpred x y) hk trivial hd hm (fun _ _ _ => trivial))

end

/-- A sound oracle answers alike on related values at every fuel, where its assumptions do. -/
theorem hresp_of_sound (hS : O.SoundRest) (hB : HRespB O P) : HResp O P :=
  fun _ hpred => hrespN_of_sound hS hpred hB


/-- Bisimilarity is a congruence for evaluation under a sound oracle whose assumptions have the same
truth in related environments. -/
theorem bisim_eval_of_sound (hO : O.Sound) (hB : HRespB O P) (gd : Bool) (n : Int)
    (tys : List TypeBinding) {vs ws : List Binding} (h : BindRel (Bisim O P) vs ws) (e : Expr) :
    ER2 (Bisim O P) (eval O P gd n (.Env tys vs) e) (fun m => eval O P gd m (.Env tys ws) e) :=
  bisim_eval hO (hresp_of_sound hO.toSoundRest hB) gd n tys h e

/-- Bisimilarity is a congruence for application under a sound oracle whose assumptions have the
same truth in related environments. -/
theorem bisim_apply_of_sound (hO : O.Sound) (hB : HRespB O P) (gd : Bool) (n : Int) {f g : Value}
    {xs ys : List Value} (hf : Bisim O P f g) (hl : LRel (Bisim O P) xs ys) :
    ER2 (Bisim O P) (apply O P gd n f xs) (fun m => apply O P gd m g ys) :=
  bisim_apply hO (hresp_of_sound hO.toSoundRest hB) gd n hf hl

end Inox.Joined
