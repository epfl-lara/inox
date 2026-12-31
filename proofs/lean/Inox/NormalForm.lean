/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ContainsFunction
public import Inox.Countable
import all Inox.Semantics

@[expose] public section


/-!
# The normal form of a value for the equality of the semantics

The equality of the semantics finds two sets the same that have the same elements, whatever order
they list them in and however often, and two maps that look up the same values, and it doesn't
look at the types that data values, sets and maps store. The normal form `canonD` of a value
drops what the equality doesn't look at: first-order values are equal exactly when their normal
forms are the same.
-/

namespace Inox

open Inox.Semantics
open Classical

/-- Values in the order of their codes. -/
noncomputable def sortV (xs : List Value) : List Value :=
  xs.mergeSort fun a b => decide (Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b)

/-- The key of a map entry. -/
def entryKey : MapEntry → Value
  | .MapEntry k _ => k

/-- The value of a map entry. -/
def entryVal : MapEntry → Value
  | .MapEntry _ v => v

/-- Map entries in the order of the codes of their keys. -/
noncomputable def sortE (es : List MapEntry) : List MapEntry :=
  es.mergeSort fun a b =>
    decide (Inox.Countable.valueCode (entryKey a) ≤ Inox.Countable.valueCode (entryKey b))

/-- The entries whose key no earlier entry has: those that a lookup finds. -/
noncomputable def firstKeys : List MapEntry → List MapEntry
  | [] => []
  | e :: es => e :: (firstKeys es).filter fun f => entryKey f ≠ entryKey e

mutual
/-- The normal form of a first-order value for the equality of the semantics: sets as their sorted
elements without repeats, maps as their default and the sorted entries that a lookup finds and
that differ from the default, without the types that the equality doesn't look at. -/
noncomputable def canonD : Value → Value
  | .TupleV xs => .TupleV (canonDs xs)
  | .ADTV c _ xs => .ADTV c [] (canonDs xs)
  | .SetV _ xs => .SetV .UnitType (sortV (canonDs xs).dedup)
  | .MapV _ _ es d =>
    .MapV .UnitType .UnitType
      (sortE ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ canonD d)) (canonD d)
  | v => v

noncomputable def canonDs : List Value → List Value
  | [] => []
  | x :: xs => canonD x :: canonDs xs

noncomputable def canonDE : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => .MapEntry (canonD k) (canonD v) :: canonDE es
end

/-- The code of the normal form of a value for the equality: values that the equality finds the
same have the same key. -/
noncomputable def eqKey (v : Value) : Int := Inox.Countable.valueCode (canonD v)

/-- The entries whose key is of the class `κ` of the equality. -/
noncomputable def clsE (κ : Int) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => decide (eqKey (entryKey e) = κ)

/-! ## Sorting by codes -/

theorem code_antisymm {a b : Value}
    (h1 : Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b)
    (h2 : Inox.Countable.valueCode b ≤ Inox.Countable.valueCode a) : a = b :=
  Inox.Countable.valueCode_inj (le_antisymm h1 h2)

theorem sortV_perm (xs : List Value) : (sortV xs).Perm xs := List.mergeSort_perm _ _

theorem sortV_pairwise (xs : List Value) :
    (sortV xs).Pairwise fun a b => Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b := by
  have := List.pairwise_mergeSort
    (le := fun a b => decide (Inox.Countable.valueCode a ≤ Inox.Countable.valueCode b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  simpa [sortV] using this

/-- Lists with the same elements, as many times each, sort alike. -/
theorem sortV_eq_of_perm {xs ys : List Value} (h : xs.Perm ys) : sortV xs = sortV ys :=
  List.Perm.eq_of_pairwise (fun _a _b _ _ h1 h2 => code_antisymm h1 h2)
    (sortV_pairwise xs) (sortV_pairwise ys) (((sortV_perm xs).trans h).trans (sortV_perm ys).symm)

theorem mem_sortV {xs : List Value} {x : Value} : x ∈ sortV xs ↔ x ∈ xs := (sortV_perm xs).mem_iff

/-- Lists without repeats with the same elements sort alike. -/
theorem sortV_eq_of_mem_iff {xs ys : List Value} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : sortV xs = sortV ys :=
  sortV_eq_of_perm ((List.perm_ext_iff_of_nodup hx hy).mpr h)

theorem sortE_perm (es : List MapEntry) : (sortE es).Perm es := List.mergeSort_perm _ _

theorem sortE_pairwise (es : List MapEntry) :
    (sortE es).Pairwise fun a b =>
      Inox.Countable.valueCode (entryKey a) ≤ Inox.Countable.valueCode (entryKey b) := by
  have := List.pairwise_mergeSort
    (le := fun a b =>
      decide (Inox.Countable.valueCode (entryKey a) ≤ Inox.Countable.valueCode (entryKey b)))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) es
  simpa [sortE] using this

/-- Entries with different keys, the same in both lists, sort alike. -/
theorem sortE_eq_of_perm {es fs : List MapEntry} (hk : (es.map entryKey).Nodup) (h : es.Perm fs) :
    sortE es = sortE fs := by
  refine List.Perm.eq_of_pairwise (fun a b ha hb h1 h2 => ?_) (sortE_pairwise es)
    (sortE_pairwise fs) (((sortE_perm es).trans h).trans (sortE_perm fs).symm)
  have hka := code_antisymm h1 h2
  have ha' := (sortE_perm es).mem_iff.mp ha
  have hb' := h.mem_iff.mpr ((sortE_perm fs).mem_iff.mp hb)
  exact List.inj_on_of_nodup_map hk ha' hb' hka

/-! ## Maps as the values that a lookup finds -/

/-- The value that a lookup finds in the entries `es` at the key `κ`, or the default `δ`. -/
noncomputable def lookupC : List MapEntry → Value → Value → Value
  | [], _, δ => δ
  | .MapEntry k v :: es, κ, δ => if k = κ then v else lookupC es κ δ

theorem lookupC_not_mem {κ δ : Value} : ∀ {es : List MapEntry}, κ ∉ es.map entryKey →
    lookupC es κ δ = δ
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    simp only [List.map_cons, entryKey, List.mem_cons, not_or] at h
    simp only [lookupC, ite_eq_right (Ne.symm h.1)]
    exact lookupC_not_mem h.2

theorem firstKeys_nodup : ∀ es : List MapEntry, ((firstKeys es).map entryKey).Nodup
  | [] => List.nodup_nil
  | e :: es => by
    simp only [firstKeys, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter,
      decide_eq_true_eq, not_exists, not_and]
    refine ⟨fun f hf => hf.2, ?_⟩
    exact (firstKeys_nodup es).sublist ((List.filter_sublist).map _)

theorem mem_firstKeys {δ : Value} : ∀ {es : List MapEntry} {κ w : Value},
    MapEntry.MapEntry κ w ∈ firstKeys es ↔ κ ∈ es.map entryKey ∧ lookupC es κ δ = w
  | [], _, _ => by simp [firstKeys]
  | .MapEntry k v :: es, κ, w => by
    simp only [firstKeys, List.mem_cons, List.mem_filter, entryKey,       List.map_cons, lookupC, MapEntry.MapEntry.injEq]
    by_cases hk : k = κ
    · subst hk; simp [eq_comm]
    · rw [mem_firstKeys (δ := δ)]; simp [hk, Ne.symm hk]

/-- Entries of normal forms that a lookup finds and that differ from the default. -/
noncomputable def mapNF (es : List MapEntry) (δ : Value) : List MapEntry :=
  (firstKeys es).filter fun e => entryVal e ≠ δ

theorem mem_mapNF {es : List MapEntry} {δ κ w : Value} :
    MapEntry.MapEntry κ w ∈ mapNF es δ ↔ lookupC es κ δ = w ∧ w ≠ δ := by
  simp only [mapNF, List.mem_filter, entryVal, mem_firstKeys (δ := δ)]
  constructor
  · rintro ⟨⟨-, h⟩, hw⟩; exact ⟨h, of_decide_eq_true hw⟩
  · rintro ⟨h, hw⟩
    refine ⟨⟨?_, h⟩, decide_eq_true hw⟩
    by_contra hk
    exact hw (h ▸ lookupC_not_mem hk)

theorem mapNF_nodup (es : List MapEntry) (δ : Value) : ((mapNF es δ).map entryKey).Nodup :=
  (firstKeys_nodup es).sublist ((List.filter_sublist).map _)

theorem nodup_of_map_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    l.Nodup := List.Nodup.of_map f h

theorem mapEntry_eta (e : MapEntry) : e = .MapEntry (entryKey e) (entryVal e) := by
  cases e; rfl

/-- Two maps of normal forms with the same default have the same normal form where they look up
the same values. -/
theorem sortE_mapNF_eq {xs ys : List MapEntry} {δ : Value} :
    sortE (mapNF xs δ) = sortE (mapNF ys δ) ↔ ∀ κ, lookupC xs κ δ = lookupC ys κ δ := by
  constructor
  · intro h κ
    by_contra hne
    by_cases hx : lookupC xs κ δ = δ
    · have hm : MapEntry.MapEntry κ (lookupC ys κ δ) ∈ mapNF ys δ :=
        mem_mapNF.mpr ⟨rfl, fun h' => hne (hx.trans h'.symm)⟩
      rw [← (sortE_perm _).mem_iff, ← h, (sortE_perm _).mem_iff, mem_mapNF] at hm
      exact hne hm.1
    · have hm : MapEntry.MapEntry κ (lookupC xs κ δ) ∈ mapNF xs δ := mem_mapNF.mpr ⟨rfl, hx⟩
      rw [← (sortE_perm _).mem_iff, h, (sortE_perm _).mem_iff, mem_mapNF] at hm
      exact hne hm.1.symm
  · intro h
    refine sortE_eq_of_perm (mapNF_nodup xs δ) ?_
    refine (List.perm_ext_iff_of_nodup (nodup_of_map_nodup (mapNF_nodup xs δ))
      (nodup_of_map_nodup (mapNF_nodup ys δ))).mpr fun e => ?_
    rw [mapEntry_eta e, mem_mapNF, mem_mapNF, h]

/-! ## Normal forms of sets and maps -/

theorem canonDs_eq_map : ∀ xs : List Value, canonDs xs = xs.map canonD
  | [] => rfl
  | x :: xs => by simp [canonDs, canonDs_eq_map xs]

theorem canonDE_keys : ∀ es : List MapEntry,
    (canonDE es).map entryKey = (es.map entryKey).map canonD
  | [] => rfl
  | .MapEntry k v :: es => by simp [canonDE, entryKey, canonDE_keys es]

theorem sortV_dedup_eq_iff {L1 L2 : List Value} :
    sortV L1.dedup = sortV L2.dedup ↔ ∀ v, v ∈ L1 ↔ v ∈ L2 := by
  constructor
  · intro h v
    have h1 : v ∈ sortV L1.dedup ↔ v ∈ sortV L2.dedup := by rw [h]
    simpa [mem_sortV, List.mem_dedup] using h1
  · intro h
    exact sortV_eq_of_mem_iff (List.nodup_dedup _) (List.nodup_dedup _)
      (by simpa [List.mem_dedup] using h)

theorem canonD_set_eq {t t' : Ty} {xs ys : List Value} :
    canonD (.SetV t xs) = canonD (.SetV t' ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x) ∧ (∀ y ∈ ys, ∃ x ∈ xs, canonD x = canonD y) := by
  simp only [canonD, Value.SetV.injEq, true_and, sortV_dedup_eq_iff, canonDs_eq_map, List.mem_map]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, he⟩ := (h (canonD x)).mp ⟨x, hx, rfl⟩; exact ⟨y, hy, he⟩
    · obtain ⟨x, hx, he⟩ := (h (canonD y)).mpr ⟨y, hy, rfl⟩; exact ⟨x, hx, he⟩
  · rintro ⟨h1, h2⟩ v
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨y, hy, he⟩ := h1 x hx; exact ⟨y, hy, he⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨x, hx, he⟩ := h2 y hy; exact ⟨x, hx, he⟩

theorem canonD_map_eq {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value} :
    canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e) ↔ canonD d = canonD e ∧
      (∀ x ∈ xs, lookupC (canonDE xs) (canonD (entryKey x)) (canonD d) =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e)) ∧
      (∀ y ∈ ys, lookupC (canonDE ys) (canonD (entryKey y)) (canonD e) =
        lookupC (canonDE xs) (canonD (entryKey y)) (canonD d)) := by
  have hn : ∀ es δ, ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ δ) =
      mapNF (canonDE es) δ := fun _ _ => rfl
  simp only [canonD, Value.MapV.injEq, true_and, hn]
  constructor
  · rintro ⟨hs, hd⟩
    rw [← hd] at hs ⊢
    have h := sortE_mapNF_eq.mp hs
    exact ⟨rfl, fun x _ => h _, fun y _ => (h _).symm⟩
  · rintro ⟨hd, h1, h2⟩
    refine ⟨?_, hd⟩
    rw [← hd] at h1 h2 ⊢
    refine sortE_mapNF_eq.mpr fun κ => ?_
    by_cases hx : κ ∈ (canonDE xs).map entryKey
    · rw [canonDE_keys] at hx
      obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hx
      obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hk
      exact h1 x hx'
    · by_cases hy : κ ∈ (canonDE ys).map entryKey
      · rw [canonDE_keys] at hy
        obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hy
        obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hk
        exact (h2 y hy').symm
      · rw [lookupC_not_mem hx, lookupC_not_mem hy]

/-! ## Normal-form key counts and entry equality for all key types -/

/-- The number of distinct normal-form keys occurring in `xs` and `ys`. -/
noncomputable def distinctCountC (xs ys : List MapEntry) : Nat :=
  ((canonDE (xs ++ ys)).map entryKey).dedup.length

theorem dedup_length_eq_of_mem_iff {α : Type} {xs ys : List α} (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.dedup.length = ys.dedup.length :=
  ((List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr
    (by simpa only [List.mem_dedup] using h)).length_eq

theorem distinctCountC_eq_of_mem_iff {xs ys xs' ys' : List MapEntry}
    (h : ∀ κ, κ ∈ (canonDE (xs ++ ys)).map entryKey ↔ κ ∈ (canonDE (xs' ++ ys')).map entryKey) :
    distinctCountC xs ys = distinctCountC xs' ys' :=
  dedup_length_eq_of_mem_iff h

theorem canonDE_append : ∀ xs ys : List MapEntry, canonDE (xs ++ ys) = canonDE xs ++ canonDE ys
  | [], _ => rfl
  | .MapEntry k v :: xs, ys => by simp only [List.cons_append, canonDE, canonDE_append xs ys]

theorem distinctCountC_symm (xs ys : List MapEntry) :
    distinctCountC xs ys = distinctCountC ys xs :=
  distinctCountC_eq_of_mem_iff fun κ => by
    simp only [canonDE_append, List.map_append, List.mem_append, or_comm]

theorem distinctCountC_self (xs : List MapEntry) :
    distinctCountC xs xs = ((canonDE xs).map entryKey).dedup.length :=
  dedup_length_eq_of_mem_iff fun κ => by
    simp only [canonDE_append, List.map_append, List.mem_append, or_self]

/-- Lookup agreement on all normal-form keys occurring in `xs` or `ys`, without comparing
defaults (used when keys cover a finite key type, and together with default equality otherwise). -/
def mapEntriesEqC (d e : Value) (xs ys : List MapEntry) : Prop :=
  (∀ x ∈ xs, lookupC (canonDE xs) (canonD (entryKey x)) (canonD d) =
    lookupC (canonDE ys) (canonD (entryKey x)) (canonD e)) ∧
  (∀ y ∈ ys, lookupC (canonDE ys) (canonD (entryKey y)) (canonD e) =
    lookupC (canonDE xs) (canonD (entryKey y)) (canonD d))

theorem mapEntriesEqC_refl (d : Value) (xs : List MapEntry) : mapEntriesEqC d d xs xs :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem mapEntriesEqC_symm {d e : Value} {xs ys : List MapEntry} (h : mapEntriesEqC d e xs ys) :
    mapEntriesEqC e d ys xs :=
  ⟨h.2, h.1⟩

theorem mapEntriesEqC_iff_forall_mem {d e : Value} {xs ys : List MapEntry} :
    mapEntriesEqC d e xs ys ↔
      ∀ κ ∈ (canonDE (xs ++ ys)).map entryKey,
        lookupC (canonDE xs) κ (canonD d) = lookupC (canonDE ys) κ (canonD e) := by
  simp only [mapEntriesEqC, canonDE_append, List.map_append, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩ κ (hκ | hκ)
    · rw [canonDE_keys] at hκ
      obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hκ
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact h1 x hx
    · rw [canonDE_keys] at hκ
      obtain ⟨_, hk, rfl⟩ := List.mem_map.mp hκ
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
      exact (h2 y hy).symm
  · intro h
    refine ⟨fun x hx => h _ (.inl ?_), fun y hy => (h _ (.inr ?_)).symm⟩
    · rw [canonDE_keys]; exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
    · rw [canonDE_keys]; exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩

theorem canonD_map_eq_entries {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value} :
    canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e) ↔
      canonD d = canonD e ∧ mapEntriesEqC d e xs ys :=
  canonD_map_eq

theorem mapEntriesEqC_of_forall_keys {U : List Value} {d e : Value} {xs ys : List MapEntry}
    (hU : ∀ x ∈ xs ++ ys, canonD (entryKey x) ∈ U)
    (h : ∀ κ ∈ U, lookupC (canonDE xs) κ (canonD d) = lookupC (canonDE ys) κ (canonD e)) :
    mapEntriesEqC d e xs ys :=
  ⟨fun x hx => h _ (hU x (List.mem_append_left _ hx)),
   fun y hy => (h _ (hU y (List.mem_append_right _ hy))).symm⟩

theorem mapEntriesEqC_iff_forall_of_cover {U : List Value} {d e : Value} {xs ys : List MapEntry}
    (hsub : ∀ x ∈ xs ++ ys, canonD (entryKey x) ∈ U)
    (hcov : ∀ κ ∈ U, κ ∈ (canonDE (xs ++ ys)).map entryKey) :
    mapEntriesEqC d e xs ys ↔
      ∀ κ ∈ U, lookupC (canonDE xs) κ (canonD d) = lookupC (canonDE ys) κ (canonD e) :=
  ⟨fun h κ hκ => mapEntriesEqC_iff_forall_mem.mp h κ (hcov κ hκ),
   mapEntriesEqC_of_forall_keys hsub⟩

end Inox
