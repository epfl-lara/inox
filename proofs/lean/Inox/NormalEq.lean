/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.NormalForm
public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section


/-!
# The equality of the semantics by normal forms

Where the equality of the semantics compares the components of sets, maps and lists by their normal
forms (`canonD`), so do membership, inclusion and lookups, and so does it compare the sets, the maps
and the lists.
-/

namespace Inox

open Inox.Semantics
open Classical

section Ops
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where the equality compares an element and a value by their normal forms, so does
membership. -/
theorem set_contains_c {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P n x v = .Ok (decide (canonD x = canonD v))) →
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: xs, h => by
    rw [hO.set_contains]; dsimp only
    rw [h x List.mem_cons_self]
    by_cases hx : canonD x = canonD v
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      rw [set_contains_c fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem subset_c {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x))) →
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    rw [hO.subset]; dsimp only
    rw [set_contains_c hO (h x List.mem_cons_self)]
    by_cases hx : ∃ y ∈ ys, canonD y = canonD x
    · simp only [hx, decide_true, dite_true]
      rw [subset_c fun z hz => h z (List.mem_cons_of_mem _ hz)]
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, dite_false]
      simp [hx]

end Ops

section MapOps
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where the equality compares the keys of the entries and the key looked up by their normal
forms, a lookup finds the value that `lookupC` finds in the normal forms. -/
theorem map_get_c {k d : Value} : ∀ {es : List MapEntry},
    (∀ x ∈ es, O.value_eq P n (entryKey x) k = .Ok (decide (canonD (entryKey x) = canonD k))) →
    ∃ r, O.map_get P n es k d = .Ok r ∧ canonD r = lookupC (canonDE es) (canonD k) (canonD d) ∧
      (r = d ∨ ∃ x ∈ es, r = entryVal x)
  | [], _ => ⟨d, by rw [hO.map_get], by simp [canonDE, lookupC], .inl rfl⟩
  | .MapEntry x v :: es, h => by
    have hx := h _ List.mem_cons_self
    simp only [entryKey] at hx
    by_cases hk : canonD x = canonD k
    · refine ⟨v, ?_, ?_, .inr ⟨_, List.mem_cons_self, rfl⟩⟩
      · rw [hO.map_get]; dsimp only; rw [hx]; simp [hk]
      · simp [canonDE, lookupC, hk]
    · obtain ⟨r, hr, hc, hm⟩ := map_get_c (k := k) (d := d) (es := es)
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨r, ?_, ?_, ?_⟩
      · rw [hO.map_get]; dsimp only; rw [hx]; simp [hk, hr]
      · simp [canonDE, lookupC, hk, hc]
      · rcases hm with hm | ⟨y, hy, rfl⟩
        · exact .inl hm
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem same_entries_c {xs ys : List MapEntry} {d e : Value}
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey k) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey k)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey k) =
        .Ok (decide (canonD (entryKey y) = canonD (entryKey k))))) →
    O.same_entries P n ks xs d ys e = .Ok (decide (∀ k ∈ ks,
      lookupC (canonDE xs) (canonD (entryKey k)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey k)) (canonD e)))
  | [], _ => by rw [hO.same_entries]; simp
  | .MapEntry k w :: ks, h => by
    obtain ⟨hx, hy⟩ := h _ List.mem_cons_self
    obtain ⟨a, ha, hca, hma⟩ := map_get_c hO (d := d) hx
    obtain ⟨b, hb, hcb, hmb⟩ := map_get_c hO (d := e) hy
    have hab := hv a b hma hmb
    rw [hO.same_entries]; dsimp only
    simp only [entryKey] at ha hb hca hcb
    rw [ha, hb]; dsimp only; rw [hab]; dsimp only
    rw [same_entries_c hv fun z hz => h z (List.mem_cons_of_mem _ hz)]; dsimp only
    rw [hca, hcb]
    congr 1
    simp only [List.forall_mem_cons, entryKey]
    exact (Bool.decide_and _ _).symm

end MapOps

theorem values_eq_c {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (canonDs xs = canonDs ys))
  | [], [], .nil => by rw [hO.values_eq]; simp [canonDs]
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : canonD x = canonD y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_c hO t]; simp [canonDs, hc]
    · simp [hc, canonDs]

section Coll
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

theorem value_eq_set_c {t t' : Ty} {xs ys : List Value}
    (hc : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x)) ∧
      O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) :
    O.value_eq P n (.SetV t xs) (.SetV t' ys) =
      .Ok (decide (canonD (.SetV t xs) = canonD (.SetV t' ys))) := by
  rw [hO.value_eq]; dsimp only
  rw [subset_c hO fun x hx y hy => (hc x hx y hy).1]
  dsimp only
  by_cases h1 : ∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x
  · rw [dite_eq_left (decide_eq_true h1)]
    rw [subset_c hO fun y hy x hx => (hc x hx y hy).2]
    congr 1; rw [decide_eq_decide, canonD_set_eq]
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
    congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_set_eq]; simp [h1]

/-- Where the program counts the type of keys as infinite (`keysInf`), the semantics compares two
maps by their defaults and their entries, and so by their normal forms. -/
theorem value_eq_map_c {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : keysInf P k = true)
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  have hkk : ∀ ks : List MapEntry, (∀ z ∈ ks, z ∈ xs ++ ys) → ∀ z ∈ ks,
      (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey z) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey z)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey z) =
        .Ok (decide (canonD (entryKey y) = canonD (entryKey z)))) := by
    intro ks hks' z hz
    exact ⟨fun x hx => hks x (List.mem_append_left _ hx) z (hks' z hz),
      fun y hy => hks y (List.mem_append_right _ hy) z (hks' z hz)⟩
  rw [hO.value_eq]; dsimp only
  rw [hvs d e (.inl rfl) (.inl rfl)]
  dsimp only
  by_cases hd : canonD d = canonD e
  · rw [dite_eq_left (decide_eq_true hd)]
    rw [same_entries_c hO hvs (hkk xs fun z hz => List.mem_append_left _ hz)]
    dsimp only
    by_cases h1 : ∀ k ∈ xs, lookupC (canonDE xs) (canonD (entryKey k)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey k)) (canonD e)
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [same_entries_c hO hvs (hkk ys fun z hz => List.mem_append_right _ hz)]
      congr 1; rw [decide_eq_decide, canonD_map_eq]
      constructor
      · intro h; exact ⟨hd, h1, fun y hy => (h y hy).symm⟩
      · intro h y hy; exact (h.2.2 y hy).symm
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
      exact fun h => h1 h.2.1
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
    rw [keys_cover_keysInf hk]; dsimp only
    rw [dite_eq_right Bool.false_ne_true]
    congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
    exact fun h => hd h.1

end Coll

/-! ## All key types (infinite and finite) via `distinctCountC` and `keysCoverC` -/

theorem append_entries_eq : ∀ xs ys : List MapEntry, append_entries xs ys = xs ++ ys
  | [], _ => rfl
  | e :: xs, ys => by simp only [append_entries, List.cons_append, append_entries_eq xs ys]

theorem dedup_length_cons_not_mem {α : Type} {a : α} {xs : List α} (ha : a ∉ xs) :
    (a :: xs).dedup.length = xs.dedup.length + 1 := by
  have hp : (a :: xs).dedup.Perm (a :: xs.dedup) :=
    (List.perm_ext_iff_of_nodup (List.nodup_dedup _)
      (List.nodup_cons.mpr ⟨by simpa only [List.mem_dedup] using ha, List.nodup_dedup _⟩)).mpr
      fun x => by simp only [List.mem_dedup, List.mem_cons]
  rw [hp.length_eq, List.length_cons]

theorem nodup_length_le_of_subset {α : Type} : ∀ {K U : List α},
    K.Nodup → (∀ a ∈ K, a ∈ U) → K.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
  | a :: K, U, hnd, hsub => by
    have haU := hsub a List.mem_cons_self
    have hK := List.nodup_cons.mp hnd
    have h1 := List.length_erase_of_mem haU
    have h2 := List.length_pos_of_mem haU
    have ih := nodup_length_le_of_subset hK.2 (U := U.erase a) fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact hK.1 hx)).mpr (hsub x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]
    omega

theorem subset_of_nodup_subset_le {α : Type} {K U : List α}
    (hK : K.Nodup) (hsub : ∀ a ∈ K, a ∈ U) (hle : U.length ≤ K.length) :
    ∀ a ∈ U, a ∈ K := by
  intro a ha
  by_contra hna
  have h1 := nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hna, hK⟩) (U := U) fun x hx =>
    (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hsub x)
  simp only [List.length_cons] at h1
  omega

/-- Whether the distinct normal-form keys of `xs` and `ys` reach the count that `P` computes for
the key type `k`, matching `keys_cover` when `O.value_eq` compares keys by `canonD`. -/
noncomputable def keysCoverC (P : Program) (k : Ty) (xs ys : List MapEntry) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    match bounded_count ss cs 1 (erase k) with
    | none => false
    | some _ =>
      let m : Int := Int.ofNat (distinctCountC xs ys)
      match bounded_count ss cs (m + 1) (erase k) with
      | some c => decide (c ≤ m)
      | none => false

theorem keysCoverC_symm (P : Program) (k : Ty) (xs ys : List MapEntry) :
    keysCoverC P k xs ys = keysCoverC P k ys xs := by
  cases P; simp only [keysCoverC, distinctCountC_symm]

theorem keysCoverC_erase {P : Program} {k k' : Ty} (h : erase k = erase k')
    (xs ys : List MapEntry) : keysCoverC P k xs ys = keysCoverC P k' xs ys := by
  cases P; simp only [keysCoverC, h]

theorem keysCoverC_keysInf {P : Program} {k : Ty} (hk : keysInf P k = true)
    (xs ys : List MapEntry) : keysCoverC P k xs ys = false := by
  cases P
  simp only [keysInf, Option.isNone_iff_eq_none] at hk
  simp only [keysCoverC, hk]

/-- Exact semantic map equality in terms of normal forms for all key types (infinite and finite):
either the defaults have equal normal forms or the distinct normal-form keys cover `bounded_count`,
and lookups agree on all keys occurring in `xs` or `ys`. -/
def mapEqC (P : Program) (k : Ty) (xs : List MapEntry) (d : Value)
    (ys : List MapEntry) (e : Value) : Prop :=
  (canonD d = canonD e ∨ keysCoverC P k xs ys = true) ∧ mapEntriesEqC d e xs ys

theorem mapEqC_refl (P : Program) (k : Ty) (xs : List MapEntry) (d : Value) :
    mapEqC P k xs d xs d :=
  ⟨.inl rfl, mapEntriesEqC_refl d xs⟩

theorem mapEqC_symm {P : Program} {k : Ty} {xs ys : List MapEntry} {d e : Value}
    (h : mapEqC P k xs d ys e) : mapEqC P k ys e xs d :=
  ⟨h.1.imp Eq.symm (by rw [keysCoverC_symm]; exact id), mapEntriesEqC_symm h.2⟩

theorem mapEqC_erase {P : Program} {k k' : Ty} (h : erase k = erase k')
    {xs ys : List MapEntry} {d e : Value} :
    mapEqC P k xs d ys e ↔ mapEqC P k' xs d ys e := by
  simp only [mapEqC, keysCoverC_erase h]

theorem mapEqC_of_canonD {P : Program} {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (h : canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e)) : mapEqC P k xs d ys e := by
  obtain ⟨hd, hm⟩ := canonD_map_eq_entries.mp h
  exact ⟨.inl hd, hm⟩

theorem mapEqC_iff_canonD_of_uncovered {P : Program} {k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value} (hcov : keysCoverC P k xs ys = false) :
    mapEqC P k xs d ys e ↔ canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e) := by
  simp only [mapEqC, hcov, Bool.false_eq_true, or_false, canonD_map_eq_entries]

theorem mapEqC_iff_canonD_of_keysInf {P : Program} {k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value} (hk : keysInf P k = true) :
    mapEqC P k xs d ys e ↔ canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e) :=
  mapEqC_iff_canonD_of_uncovered (keysCoverC_keysInf hk xs ys)

theorem mapEqC_iff_entries_of_cover {P : Program} {k : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = true) : mapEqC P k xs d ys e ↔ mapEntriesEqC d e xs ys := by
  simp only [mapEqC, hcov, or_true, true_and]

/-- For a finite key type whose exact universe of normal-form keys is `U` (without duplicates) and
where `keysCoverC` fires iff `distinctCountC` reaches `U.length`, `mapEqC` coincides with
extensional lookup agreement on every key in `U`. -/
theorem mapEqC_iff_ext_of_card {P : Program} {k : Ty} {U : List Value}
    {xs ys : List MapEntry} {d e : Value}
    (hU_nodup : U.Nodup)
    (hU_sub : ∀ x ∈ xs ++ ys, canonD (entryKey x) ∈ U)
    (hcov_iff : keysCoverC P k xs ys = true ↔ U.length ≤ distinctCountC xs ys) :
    mapEqC P k xs d ys e ↔
      ∀ κ ∈ U, lookupC (canonDE xs) κ (canonD d) = lookupC (canonDE ys) κ (canonD e) := by
  let K := ((canonDE (xs ++ ys)).map entryKey).dedup
  have hK_nd : K.Nodup := List.nodup_dedup _
  have hK_sub : ∀ κ ∈ K, κ ∈ U := by
    intro κ hκ
    rw [List.mem_dedup, canonDE_keys] at hκ
    obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hκ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
    exact hU_sub x hx
  by_cases hc : keysCoverC P k xs ys = true
  · rw [mapEqC_iff_entries_of_cover hc]
    refine mapEntriesEqC_iff_forall_of_cover hU_sub fun κ hκ => ?_
    have hmemK := subset_of_nodup_subset_le hK_nd hK_sub (hcov_iff.mp hc) κ hκ
    exact List.mem_dedup.mp hmemK
  · have hcf : keysCoverC P k xs ys = false := Bool.eq_false_iff.mpr hc
    rw [mapEqC_iff_canonD_of_uncovered (t := .UnitType) (k' := k) (t' := .UnitType) hcf,
      canonD_map_eq_entries]
    constructor
    · rintro ⟨hd, hm⟩ κ _
      by_cases hx : κ ∈ (canonDE (xs ++ ys)).map entryKey
      · exact mapEntriesEqC_iff_forall_mem.mp hm κ hx
      · simp only [canonDE_append, List.map_append, List.mem_append, not_or] at hx
        rw [lookupC_not_mem hx.1, lookupC_not_mem hx.2, hd]
    · intro h
      refine ⟨?_, mapEntriesEqC_of_forall_keys hU_sub h⟩
      have hlt : ¬ (U.length ≤ K.length) := fun hle => hc (hcov_iff.mpr hle)
      have hex : ∃ κ ∈ U, κ ∉ K := by
        by_contra hall
        exact hlt (nodup_length_le_of_subset hU_nodup fun κ hκ => by
          by_contra hκn
          exact hall ⟨κ, hκ, hκn⟩)
      obtain ⟨κ, hκU, hκnK⟩ := hex
      have hκn : κ ∉ (canonDE (xs ++ ys)).map entryKey := by
        simpa only [K, List.mem_dedup] using hκnK
      simp only [canonDE_append, List.map_append, List.mem_append, not_or] at hκn
      have := h κ hκU
      rwa [lookupC_not_mem hκn.1, lookupC_not_mem hκn.2] at this

theorem mapEqC_trans_of_card {P : Program} {k : Ty} {U : List Value}
    {xs ys zs : List MapEntry} {d e f : Value}
    (hU_nodup : U.Nodup)
    (hx : ∀ x ∈ xs, canonD (entryKey x) ∈ U)
    (hy : ∀ y ∈ ys, canonD (entryKey y) ∈ U)
    (hz : ∀ z ∈ zs, canonD (entryKey z) ∈ U)
    (hcov_xy : keysCoverC P k xs ys = true ↔ U.length ≤ distinctCountC xs ys)
    (hcov_yz : keysCoverC P k ys zs = true ↔ U.length ≤ distinctCountC ys zs)
    (hcov_xz : keysCoverC P k xs zs = true ↔ U.length ≤ distinctCountC xs zs)
    (h1 : mapEqC P k xs d ys e) (h2 : mapEqC P k ys e zs f) :
    mapEqC P k xs d zs f := by
  have sub2 : ∀ {a b : List MapEntry}, (∀ u ∈ a, canonD (entryKey u) ∈ U) →
      (∀ u ∈ b, canonD (entryKey u) ∈ U) → ∀ u ∈ a ++ b, canonD (entryKey u) ∈ U :=
    fun ha hb u hu => (List.mem_append.mp hu).elim (ha u) (hb u)
  rw [mapEqC_iff_ext_of_card hU_nodup (sub2 hx hy) hcov_xy] at h1
  rw [mapEqC_iff_ext_of_card hU_nodup (sub2 hy hz) hcov_yz] at h2
  rw [mapEqC_iff_ext_of_card hU_nodup (sub2 hx hz) hcov_xz]
  exact fun κ hκ => (h1 κ hκ).trans (h2 κ hκ)

section AllMaps
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

/-- Where `O.value_eq` compares keys by `canonD`, `distinct_keys` counts the new distinct
normal-form keys added to `acc`. -/
theorem distinct_keys_c : ∀ {es : List MapEntry} {acc : List Value},
    (∀ x ∈ es, ∀ y ∈ acc, O.value_eq P n y (entryKey x) =
      .Ok (decide (canonD y = canonD (entryKey x)))) →
    (∀ x ∈ es, ∀ y ∈ es, O.value_eq P n (entryKey y) (entryKey x) =
      .Ok (decide (canonD (entryKey y) = canonD (entryKey x)))) →
    ∃ m : Nat, distinct_keys O P n acc es = .Ok (Int.ofNat m) ∧
      m + (canonDs acc).dedup.length = (canonDs acc ++ (canonDE es).map entryKey).dedup.length
  | [], acc, _, _ => ⟨0, by simp [distinct_keys], by simp [canonDE, Nat.zero_add]⟩
  | .MapEntry k v :: es, acc, hacc, hes => by
    have hs := set_contains_c hO (xs := acc) (v := k) fun y hy =>
      hacc (.MapEntry k v) List.mem_cons_self y hy
    by_cases hk : ∃ y ∈ acc, canonD y = canonD k
    · obtain ⟨m, hm, hlen⟩ := distinct_keys_c
        (fun x hx y hy => hacc x (List.mem_cons_of_mem _ hx) y hy)
        (fun x hx y hy => hes x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have hk' : canonD k ∈ canonDs acc := by
        rw [canonDs_eq_map]; obtain ⟨y, hy, hyk⟩ := hk; exact List.mem_map.mpr ⟨y, hy, hyk⟩
      refine ⟨m, by simp only [distinct_keys, hs, decide_eq_true hk, dite_true, hm], ?_⟩
      rw [hlen]
      refine dedup_length_eq_of_mem_iff fun a => ?_
      simp only [canonDE, List.map_cons, entryKey, List.mem_append, List.mem_cons]
      constructor
      · intro ha
        rcases ha with ha | ha
        · exact .inl ha
        · exact .inr (.inr ha)
      · rintro (ha | rfl | ha)
        · exact .inl ha
        · exact .inl hk'
        · exact .inr ha
    · obtain ⟨m, hm, hlen⟩ := distinct_keys_c (acc := k :: acc)
        (fun x hx y hy => (List.mem_cons.mp hy).elim
          (fun hy' => hy' ▸ hes x (List.mem_cons_of_mem _ hx) (.MapEntry k v) List.mem_cons_self)
          (hacc x (List.mem_cons_of_mem _ hx) y))
        (fun x hx y hy => hes x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have hnk : canonD k ∉ canonDs acc := by
        rw [canonDs_eq_map]; rintro hmem
        obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hmem
        exact hk ⟨y, hy, hyk⟩
      refine ⟨m + 1, ?_, ?_⟩
      · simp only [distinct_keys, hs, decide_eq_false hk, Bool.false_eq_true, dite_false, hm]
        rfl
      · have hstep : (canonDs (k :: acc)).dedup.length = (canonDs acc).dedup.length + 1 := by
          simp only [canonDs]; exact dedup_length_cons_not_mem hnk
        have hperm : (canonDs (k :: acc) ++ (canonDE es).map entryKey).dedup.length =
            (canonDs acc ++ (canonDE (.MapEntry k v :: es)).map entryKey).dedup.length := by
          refine dedup_length_eq_of_mem_iff fun a => ?_
          simp only [canonDs, canonDE, List.map_cons, entryKey, List.cons_append,
            List.mem_append, List.mem_cons]
          constructor
          · rintro (rfl | ha | ha)
            · exact .inr (.inl rfl)
            · exact .inl ha
            · exact .inr (.inr ha)
          · rintro (ha | rfl | ha)
            · exact .inr (.inl ha)
            · exact .inl rfl
            · exact .inr (.inr ha)
        omega

theorem distinct_keys_c_append {xs ys : List MapEntry}
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y)))) :
    distinct_keys O P n [] (append_entries xs ys) = .Ok (Int.ofNat (distinctCountC xs ys)) := by
  rw [append_entries_eq]
  obtain ⟨m, hm, hlen⟩ := distinct_keys_c hO (es := xs ++ ys) (acc := [])
    (fun _ _ _ hy => by cases hy) (fun x hx y hy => hks y hy x hx)
  simp only [canonDs, List.dedup_nil, List.length_nil, Nat.add_zero, List.nil_append] at hlen
  rwa [show m = distinctCountC xs ys from hlen] at hm

/-- Where `O.value_eq` compares keys by `canonD`, `keys_cover` agrees with `keysCoverC`. -/
theorem keys_cover_c {k : Ty} {xs ys : List MapEntry}
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y)))) :
    keys_cover O P n k xs ys = .Ok (keysCoverC P k xs ys) := by
  have hd := distinct_keys_c_append hO (n := n) hks
  cases P with
  | Program _ cs ss _ _ _ =>
    simp only [keys_cover, keysCoverC]
    cases bounded_count ss cs 1 (erase k) with
    | none => rfl
    | some _ =>
      dsimp only
      rw [hd]
      dsimp only
      cases bounded_count ss cs (Int.ofNat (distinctCountC xs ys) + 1) (erase k) <;> rfl

/-- **All-types canonical map equality**: for ANY key type `k` (infinite primitives, infinite ADTs
like `List`, and finite key types alike), where `O.value_eq` compares keys and values by their
normal forms, `O.value_eq` on maps equals `mapEqC`. -/
theorem value_eq_map_c_all {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEqC P k xs d ys e)) := by
  have hkk : ∀ ks : List MapEntry, (∀ z ∈ ks, z ∈ xs ++ ys) → ∀ z ∈ ks,
      (∀ x ∈ xs, O.value_eq P n (entryKey x) (entryKey z) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey z)))) ∧
      (∀ y ∈ ys, O.value_eq P n (entryKey y) (entryKey z) =
        .Ok (decide (canonD (entryKey y) = canonD (entryKey z)))) := by
    intro ks hks' z hz
    exact ⟨fun x hx => hks x (List.mem_append_left _ hx) z (hks' z hz),
      fun y hy => hks y (List.mem_append_right _ hy) z (hks' z hz)⟩
  have hEntries : ∀ (hc : canonD d = canonD e ∨ keysCoverC P k xs ys = true),
      (match O.same_entries P n xs xs d ys e with
       | .Ok l => if _ : l = true then O.same_entries P n ys xs d ys e else .Ok false
       | .Stuck => .Stuck
       | .OutOfFuel => .OutOfFuel) =
        .Ok (decide (mapEqC P k xs d ys e)) := by
    intro hc
    rw [same_entries_c hO hvs (hkk xs fun z hz => List.mem_append_left _ hz)]
    dsimp only
    by_cases h1 : ∀ x ∈ xs, lookupC (canonDE xs) (canonD (entryKey x)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e)
    · rw [dite_eq_left (decide_eq_true h1)]
      rw [same_entries_c hO hvs (hkk ys fun z hz => List.mem_append_right _ hz)]
      congr 1; rw [decide_eq_decide]
      constructor
      · intro h2; exact ⟨hc, h1, fun y hy => (h2 y hy).symm⟩
      · intro h y hy; exact (h.2.2 y hy).symm
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h1)]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      exact fun h => h1 h.2.1
  rw [hO.value_eq]; dsimp only
  rw [hvs d e (.inl rfl) (.inl rfl)]; dsimp only
  by_cases hd : canonD d = canonD e
  · rw [dite_eq_left (decide_eq_true hd)]
    exact hEntries (.inl hd)
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
    rw [keys_cover_c hO hks]; dsimp only
    by_cases hcov : keysCoverC P k xs ys = true
    · rw [dite_eq_left hcov]
      exact hEntries (.inr hcov)
    · rw [dite_eq_right hcov]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      exact fun h => h.1.elim hd hcov

/-- Canonical map equality for any key type `k` with `keysInf P k = true` (including infinite
ADTs such as `List`). -/
theorem map_eq_canonD_keysInf {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : keysInf P k = true)
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  rw [value_eq_map_c_all hO hks hvs,
    decide_eq_decide.mpr (mapEqC_iff_canonD_of_keysInf hk)]

/-- Canonical map equality for any key type `k` (including finite key types) when the keys of
`xs` and `ys` do not cover `bounded_count`. -/
theorem map_eq_canonD_uncovered {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = false)
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  rw [value_eq_map_c_all hO hks hvs,
    decide_eq_decide.mpr (mapEqC_iff_canonD_of_uncovered hcov)]

/-- Canonical key-by-key map equality for finite key types when the keys of `xs` and `ys` cover
`bounded_count`: defaults are ignored and lookups are compared on all keys in `xs ++ ys`. -/
theorem map_eq_canonD_count {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = true)
    (hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))))
    (hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEntriesEqC d e xs ys)) := by
  rw [value_eq_map_c_all hO hks hvs,
    decide_eq_decide.mpr (mapEqC_iff_entries_of_cover hcov)]

end AllMaps


/-! ## Results of the operations

Where the equality gives a result on the values it compares, so do the operations on collections,
whatever the types of the keys: the comparisons of maps over finite keys count the keys
(`keys_cover`) by memberships. -/

section Total
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int}
include hO

theorem set_contains_ok {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ r, O.value_eq P n x v = .Ok r) → ∃ r, O.set_contains P n xs v = .Ok r
  | [], _ => ⟨false, by rw [hO.set_contains]⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := h x List.mem_cons_self
    obtain ⟨r', hr'⟩ := set_contains_ok (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [hO.set_contains]; dsimp only; rw [hr]; dsimp only
    by_cases hc : r = true
    · exact ⟨true, by rw [dite_eq_left hc]⟩
    · exact ⟨r', by rw [dite_eq_right hc, hr']⟩

theorem subset_ok {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, ∃ r, O.value_eq P n y x = .Ok r) → ∃ r, O.subset P n xs ys = .Ok r
  | [], _ => ⟨true, by rw [hO.subset]⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := set_contains_ok hO (h x List.mem_cons_self)
    obtain ⟨r', hr'⟩ := subset_ok (xs := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [hO.subset]; dsimp only; rw [hr]; dsimp only
    by_cases hc : r = true
    · exact ⟨r', by rw [dite_eq_left hc, hr']⟩
    · exact ⟨false, by rw [dite_eq_right hc]⟩

theorem map_get_ok {k d : Value} : ∀ {es : List MapEntry},
    (∀ x ∈ es, ∃ r, O.value_eq P n (entryKey x) k = .Ok r) →
    ∃ r, O.map_get P n es k d = .Ok r ∧ (r = d ∨ ∃ x ∈ es, r = entryVal x)
  | [], _ => ⟨d, by rw [hO.map_get], .inl rfl⟩
  | .MapEntry x v :: es, h => by
    obtain ⟨r, hr⟩ := h _ List.mem_cons_self
    simp only [entryKey] at hr
    obtain ⟨r', hr', hm⟩ := map_get_ok (k := k) (d := d) (es := es)
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hc : r = true
    · exact ⟨v, by rw [hO.map_get]; dsimp only; rw [hr]; dsimp only; rw [dite_eq_left hc],
        .inr ⟨_, List.mem_cons_self, rfl⟩⟩
    · refine ⟨r', by rw [hO.map_get]; dsimp only; rw [hr]; dsimp only; rw [dite_eq_right hc, hr'], ?_⟩
      rcases hm with hm | ⟨y, hy, rfl⟩
      · exact .inl hm
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem same_entries_ok {xs ys : List MapEntry} {d e : Value}
    (hv : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
      ∃ r, O.value_eq P n a b = .Ok r) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, (∀ x ∈ xs, ∃ r, O.value_eq P n (entryKey x) (entryKey k) = .Ok r) ∧
      (∀ y ∈ ys, ∃ r, O.value_eq P n (entryKey y) (entryKey k) = .Ok r)) →
    ∃ r, O.same_entries P n ks xs d ys e = .Ok r
  | [], _ => ⟨true, by rw [hO.same_entries]⟩
  | .MapEntry k w :: ks, h => by
    obtain ⟨hx, hy⟩ := h _ List.mem_cons_self
    obtain ⟨a, ha, hma⟩ := map_get_ok hO (d := d) hx
    obtain ⟨b, hb, hmb⟩ := map_get_ok hO (d := e) hy
    obtain ⟨r, hr⟩ := hv a b hma hmb
    obtain ⟨r', hr'⟩ := same_entries_ok hv (ks := ks) fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [entryKey] at ha hb
    exact ⟨_, by rw [hO.same_entries]; dsimp only; rw [ha, hb]; dsimp only; rw [hr]; dsimp only; rw [hr']⟩

theorem distinct_keys_ok {S : List Value}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∃ r, O.value_eq P n a b = .Ok r) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ x ∈ acc, x ∈ S) → (∀ e ∈ es, entryKey e ∈ S) → ∃ m, distinct_keys O P n acc es = .Ok m
  | [], _, _, _ => ⟨0, by simp [distinct_keys]⟩
  | .MapEntry k w :: es, acc, ha, he => by
    have hk : k ∈ S := he _ List.mem_cons_self
    have he' : ∀ e ∈ es, entryKey e ∈ S := fun e hm => he e (List.mem_cons_of_mem _ hm)
    obtain ⟨r, hr⟩ := set_contains_ok hO (xs := acc) (v := k) fun x hx => h x (ha x hx) k hk
    by_cases hc : r = true
    · obtain ⟨m, hm⟩ := distinct_keys_ok h ha he'
      exact ⟨m, by simp only [distinct_keys, hr, dite_eq_left hc, hm]⟩
    · obtain ⟨m, hm⟩ := distinct_keys_ok h (acc := k :: acc)
        (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hk) (ha x)) he'
      exact ⟨m + 1, by simp only [distinct_keys, hr, dite_eq_right hc, hm]⟩

theorem keys_cover_ok {t : Ty} {xs ys : List MapEntry}
    (h : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, ∃ r, O.value_eq P n (entryKey x) (entryKey y) = .Ok r) :
    ∃ r, keys_cover O P n t xs ys = .Ok r := by
  have hS : ∀ a ∈ (xs ++ ys).map entryKey, ∀ b ∈ (xs ++ ys).map entryKey,
      ∃ r, O.value_eq P n a b = .Ok r := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact h x hx y hy
  obtain ⟨m, hm⟩ := distinct_keys_ok hO hS (es := append_entries xs ys) (acc := [])
    (fun _ hx => by cases hx) fun e he => List.mem_map.mpr ⟨e, List.mem_append.mpr (Semantics.mem_append_entries.mp he), rfl⟩
  cases P
  simp only [keys_cover]
  split
  · exact ⟨_, rfl⟩
  · rw [hm]; dsimp only; split <;> exact ⟨_, rfl⟩

theorem values_eq_ok : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => ∃ r, O.value_eq P n x y = .Ok r) xs ys → ∃ r, O.values_eq P n xs ys = .Ok r
  | [], [], .nil => ⟨true, by rw [hO.values_eq]⟩
  | x :: xs, y :: ys, .cons ⟨r, hr⟩ t => by
    obtain ⟨r', hr'⟩ := values_eq_ok t
    rw [hO.values_eq]; dsimp only; rw [hr]; dsimp only
    by_cases hc : r = true
    · exact ⟨r', by rw [dite_eq_left hc, hr']⟩
    · exact ⟨false, by rw [dite_eq_right hc]⟩

end Total

end Inox
