import Inox.Joined.LamTR

/-!
# The equality of first-order values

At a first-order type (`foTy`), the semantics compares values without getting stuck, by their
normal forms (`value_eq_canonD`): sets by their elements and maps by the values that a lookup
finds, whatever order they list them in. Values with the same normal form up to that order
(`canonP`) thus compare alike (`canonD_canonP`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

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

/-! ## Stable sorting by a key -/

section SortBy
variable {α : Type} (f : α → Int)

theorem sortBy_perm (l : List α) : (sortBy f l).Perm l := List.mergeSort_perm _ _

theorem sortBy_pairwise (l : List α) : (sortBy f l).Pairwise fun a b => f a ≤ f b := by
  have := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  simpa [sortBy] using this

/-- Sorting keeps the order of the values of each key. -/
theorem filter_sortBy (l : List α) (κ : Int) :
    (sortBy f l).filter (fun a => decide (f a = κ)) = l.filter (fun a => decide (f a = κ)) := by
  have hc : (l.filter fun a => decide (f a = κ)).Pairwise fun a b => decide (f a ≤ f b) = true := by
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    simp [ha.2, hb.2]
  have hs := List.sublist_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) hc List.filter_sublist
  have hs' := hs.filter (fun a => decide (f a = κ))
  rw [List.filter_filter] at hs'
  simp only [Bool.and_self] at hs'
  refine (hs'.eq_of_length ?_).symm
  exact ((sortBy_perm f l).filter _).length_eq.symm

theorem eq_of_pairwise_filter : ∀ {l1 l2 : List α}, l1.Pairwise (fun a b => f a ≤ f b) →
    l2.Pairwise (fun a b => f a ≤ f b) →
    (∀ κ, l1.filter (fun a => decide (f a = κ)) = l2.filter (fun a => decide (f a = κ))) →
    l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: l2, _, _, h => by have := h (f b); simp at this
  | a :: l1, [], _, _, h => by have := h (f a); simp at this
  | a :: l1, b :: l2, h1, h2, h => by
    have hab : f a = f b := by
      have ha : a ∈ b :: l2 := by
        have hm : a ∈ (a :: l1).filter fun x => decide (f x = f a) := by simp
        rw [h (f a)] at hm
        exact (List.mem_filter.mp hm).1
      have hb : b ∈ a :: l1 := by
        have hm : b ∈ (b :: l2).filter fun x => decide (f x = f b) := by simp
        rw [← h (f b)] at hm
        exact (List.mem_filter.mp hm).1
      have e1 : f a ≤ f b := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_refl _
        · exact List.rel_of_pairwise_cons h1 hb
      have e2 : f b ≤ f a := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_refl _
        · exact List.rel_of_pairwise_cons h2 ha
      omega
    have heq : a = b := by
      have := h (f a)
      simp only [List.filter_cons, decide_true, ite_true, hab] at this
      exact (List.cons.inj this).1
    subst heq
    congr 1
    refine eq_of_pairwise_filter h1.of_cons h2.of_cons fun κ => ?_
    have := h κ
    simp only [List.filter_cons] at this
    split at this
    · exact (List.cons.inj this).2
    · exact this

theorem sortBy_eq_iff {l1 l2 : List α} : sortBy f l1 = sortBy f l2 ↔
    ∀ κ, l1.filter (fun a => decide (f a = κ)) = l2.filter (fun a => decide (f a = κ)) := by
  constructor
  · intro h κ; rw [← filter_sortBy f l1, h, filter_sortBy]
  · intro h
    exact eq_of_pairwise_filter f (sortBy_pairwise f l1) (sortBy_pairwise f l2) fun κ => by
      rw [filter_sortBy, filter_sortBy, h]

theorem sortBy_eq_of_perm {l1 l2 : List α} (hk : (l1.map f).Nodup) (h : l1.Perm l2) :
    sortBy f l1 = sortBy f l2 := by
  refine List.Perm.eq_of_pairwise (fun a b ha hb h1 h2 => ?_) (sortBy_pairwise f l1)
    (sortBy_pairwise f l2) (((sortBy_perm f l1).trans h).trans (sortBy_perm f l2).symm)
  exact List.inj_on_of_nodup_map hk ((sortBy_perm f l1).mem_iff.mp ha)
    (h.mem_iff.mpr ((sortBy_perm f l2).mem_iff.mp hb)) (le_antisymm h1 h2)

end SortBy

/-- A constructor with a custom equality belongs to a sort with a custom equality. -/
theorem sortEq_of_ctorTys {P : Program} {s : Id} {tps : List Ty} {c f : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hf : sort_equality P c = some f) :
    sortEq (pSs P) s = true := by
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [pCs, pSs] at hF ⊢
    simp only [sort_equality] at hf
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [ctorTys, hk, hsr] at hF
      split at hF
      · rename_i hss
        simp only [beq_iff_eq] at hss
        simp only [hk, hss, hsr] at hf
        simp [sortEq, hsr, hf]
      · cases hF
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- A data value of a first-order type has no custom equality. -/
theorem sort_equality_none_of_fo {P : Program} {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = true) :
    sort_equality P c = none := by
  cases hf : sort_equality P c with
  | none => rfl
  | some f =>
    have := sortEq_of_ctorTys hF hf
    simp [foTy, this] at hT

/-! ## The collection operations at comparisons by normal forms -/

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

theorem valAll_iff {cs : List Constructor} {ss : List ADTSort} {T : Ty} :
    ∀ {xs : List Value}, valAll cs ss T xs = true ↔ ∀ x ∈ xs, valTy cs ss T x = true
  | [] => by simp [valAll]
  | x :: xs => by simp [valAll, valAll_iff (xs := xs)]

theorem valMap_iff {cs : List Constructor} {ss : List ADTSort} {K V : Ty} :
    ∀ {es : List MapEntry}, valMap cs ss K V es = true ↔
      ∀ e ∈ es, valTy cs ss K (entryKey e) = true ∧ valTy cs ss V (entryVal e) = true
  | [] => by simp [valMap]
  | .MapEntry k v :: es => by simp [valMap, valMap_iff (es := es), entryKey, entryVal]

theorem values_eq_c {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys →
    O.values_eq P n xs ys = .Ok (decide (canonDs xs = canonDs ys))
  | [], [], .nil => by rw [hO.values_eq]; simp [canonDs]
  | x :: xs, y :: ys, .cons h t => by
    rw [hO.values_eq]; dsimp only; rw [h]
    by_cases hc : canonD x = canonD y
    · simp only [hc, decide_true, dite_true]; rw [values_eq_c hO t]; simp [canonDs, hc]
    · simp [hc, canonDs]

/-! ## The equality at first-order types -/

section Main
variable {O : Oracle} {P : Program} {n : Int}

theorem valTy_refine {cs : List Constructor} {ss : List ADTSort} {x : Id} {T : Ty} {p : Expr}
    (v : Value) : valTy cs ss (.RefinementType x T p) v = valTy cs ss T v := by
  cases v <;> simp [valTy]

/-- Values related by `IH` at the types of `Ts`, position by position. -/
theorem forall2_of_valTys {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys
  | [], [], [], _, _, _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hT, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    exact .cons (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
      hT.1 hx.1 hy.1) (forall2_of_valTys IH hT.2 hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz)) (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, hx, _, _, _ | _ :: _, _, [], _, _, hy, _, _ => by simp [valTys] at *

theorem ve_step (hO : O.SoundRest) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb => by
    simp only [foTy] at hT
    rw [valTy_refine] at ha hb
    exact ve_step hO IH U a b hs hT ha hb
  | .IntegerType, a, b, _, _, ha, hb | .BooleanType, a, b, _, _, ha, hb
  | .UnitType, a, b, _, _, ha, hb | .CharType, a, b, _, _, ha, hb
  | .RealType, a, b, _, _, ha, hb | .StringType, a, b, _, _, ha, hb
  | .BVType _ _, a, b, _, _, ha, hb | .FPType _ _, a, b, _, _, ha, hb
  | .RoundingModeType, a, b, _, _, ha, hb | .TypeParameter _, a, b, _, _, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonD]
  | .TupleType Ts, a, b, hs, hT, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [hO.value_eq]; dsimp only
    rw [values_eq_c hO (forall2_of_valTys IH hT ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
    simp [canonD]
  | .ADTType sn tps, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_fo hF hT]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_c hO (forall2_of_valTys IH (ctorTys_foTys hF hT) ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
          simp [canonD]
        · rw [dite_eq_right hcd]; simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i t' ys
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    have hc : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n y x = .Ok (decide (canonD y = canonD x)) ∧
        O.value_eq P n x y = .Ok (decide (canonD x = canonD y)) := fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx), IH U x y (by omega) hT (ha x hx) (hb y hy)⟩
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
  | .MapType K V, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey y))) := fun x hx y hy => by
      have sz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s ∧
          valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).1⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).1⟩
      exact IH K _ _ (max_lt (sz x hx).1 (sz y hy).1) hT.1 (sz x hx).2 (sz y hy).2
    have hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
        O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := fun a b ha' hb' => by
      have sa : sizeOf a < s ∧ valTy (pCs P) (pSs P) V a = true := by
        rcases ha' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, ha.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).2⟩
      have sb : sizeOf b < s ∧ valTy (pCs P) (pSs P) V b = true := by
        rcases hb' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, hb.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).2⟩
      exact IH V a b (max_lt sa.1 sb.1) hT.2 sa.2 sb.2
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
      congr 1; rw [eq_comm, decide_eq_false_iff_not, canonD_map_eq]
      exact fun h => hd h.1
  | .BagType _, _, _, _, hT, _, _ | .FunctionType _ _, _, _, _, hT, _, _
  | .PropType, _, _, _, hT, _, _ | .PiType _ _, _, _, _, hT, _, _
  | .SigmaType _ _, _, _, _, hT, _, _ => by simp [foTy] at hT

/-- At a first-order type, the semantics compares values by their normal forms. -/
theorem value_eq_canonD (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_step hO ih

end Main

/-! ## Normal forms up to order -/

theorem canonDE_eq_map : ∀ es : List MapEntry,
    canonDE es = es.map fun e => .MapEntry (canonD (entryKey e)) (canonD (entryVal e))
  | [] => rfl
  | .MapEntry k v :: es => by simp [canonDE, entryKey, entryVal, canonDE_eq_map es]

theorem canonDE_perm {es fs : List MapEntry} (h : es.Perm fs) : (canonDE es).Perm (canonDE fs) := by
  rw [canonDE_eq_map, canonDE_eq_map]; exact h.map _

theorem firstKeys_of_nodup : ∀ {es : List MapEntry}, (es.map entryKey).Nodup → firstKeys es = es
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [firstKeys, firstKeys_of_nodup h.2, List.cons.injEq, true_and]
    refine List.filter_eq_self.mpr fun f hf => ?_
    simp only [decide_eq_true_eq]
    intro he; exact h.1 (he ▸ List.mem_map_of_mem hf)

theorem mapNF_perm {es fs : List MapEntry} (hk : (es.map entryKey).Nodup) (h : es.Perm fs)
    (δ : Value) : (mapNF es δ).Perm (mapNF fs δ) := by
  have hk' : (fs.map entryKey).Nodup := (h.map entryKey).nodup_iff.mp hk
  simp only [mapNF, firstKeys_of_nodup hk, firstKeys_of_nodup hk']
  exact h.filter _

theorem eqKey_eq_iff {a b : Value} : eqKey a = eqKey b ↔ canonD a = canonD b :=
  ⟨fun h => Inox.Countable.valueCode_inj h, fun h => by simp [eqKey, h]⟩

/-- A lookup in normal forms finds the first entry of the key's class. -/
theorem lookupC_filter (κ δ : Value) : ∀ es : List MapEntry, lookupC (canonDE es) (canonD κ) δ =
    ((es.filter fun e => decide (eqKey (entryKey e) = eqKey κ)).head?.map
      (fun e => canonD (entryVal e))).getD δ
  | [] => rfl
  | .MapEntry k v :: es => by
    simp only [canonDE, lookupC, List.filter_cons, entryKey, entryVal]
    by_cases hk : canonD k = canonD κ
    · simp [hk, eqKey_eq_iff.mpr hk]
    · have : ¬eqKey k = eqKey κ := fun h => hk (eqKey_eq_iff.mp h)
      simp only [hk, ite_false, this, decide_false, Bool.false_eq_true]
      exact lookupC_filter κ δ es

theorem canonDE_keys_canonD (es : List MapEntry) :
    ∀ κ ∈ (canonDE es).map entryKey, ∃ k, κ = canonD k := by
  intro κ hκ
  rw [canonDE_keys] at hκ
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hκ
  exact ⟨k, rfl⟩

/-- The entries of a class of keys after dropping lone entries of the value `δ`. -/
theorem clsE_dropD (δ : Value) (κ : Int) (L : List MapEntry) :
    clsE κ (dropD δ L) = dropC δ (clsE κ L) := by
  have h : clsE κ (dropD δ L) =
      (clsE κ L).filter fun e => !decide ((clsE κ L).length = 1 ∧ entryVal e = δ ∧
        scalarK (entryKey e) = true) := by
    unfold dropD clsE
    rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    by_cases he : eqKey (entryKey e) = κ <;> simp [he]
  rw [h]
  generalize clsE κ L = l
  match l with
  | [] => rfl
  | [x] =>
    by_cases hx : entryVal x = δ ∧ scalarK (entryKey x) = true
    · simp [dropC, hx.1, hx.2]
    · have : (!decide (entryVal x = δ) || !scalarK (entryKey x)) = true := by
        by_cases h1 : entryVal x = δ
        · have h2 : scalarK (entryKey x) = false := by simpa [h1] using hx
          simp [h2]
        · simp [h1]
      simp [dropC, ite_eq_right hx, this]
  | x :: y :: r => simp [dropC]

theorem dropC_of_ne_single {δ : Value} {l : List MapEntry} (h : ∀ x, l ≠ [x]) : dropC δ l = l := by
  match l with
  | [] => rfl
  | [x] => exact absurd rfl (h x)
  | x :: y :: r => rfl

/-- A lookup in a class finds `δ`'s image whether or not a lone entry of the value `δ` is
dropped. -/
theorem head_dropC (δ D : Value) (g : Value → Value) (hg : g δ = D) (l : List MapEntry) :
    ((dropC δ l).head?.map (fun e => g (entryVal e))).getD D =
      (l.head?.map (fun e => g (entryVal e))).getD D := by
  match l with
  | [] => rfl
  | [x] =>
    by_cases hx : entryVal x = δ ∧ scalarK (entryKey x) = true
    · simp only [dropC, ite_eq_left hx]; simp [hx.1, hg]
    · simp only [dropC, ite_eq_right hx]
  | x :: y :: r => rfl

/-- Classes with the same entries once lone entries of `δ` are dropped have the same entries
after their first. -/
theorem dropC_tail {δ : Value} : ∀ {l l' : List MapEntry}, dropC δ l = dropC δ l' → l.tail = l'.tail
  | [], [], _ | [_], [], _ | [], [_], _ | [_], [_], _ => rfl
  | [], _ :: _ :: _, h => by simp [dropC] at h
  | _ :: _ :: _, [], h => by simp [dropC] at h
  | [x], y :: z :: r, h => by
    simp only [dropC] at h; split at h <;> simp at h
  | y :: z :: r, [x], h => by
    simp only [dropC] at h; split at h <;> simp at h
  | _ :: _ :: _, _ :: _ :: _, h => by simp only [dropC] at h; rw [h]

mutual
theorem canonD_canonP : ∀ v : Value, canonD (canonP v) = canonD v
  | .TupleV xs => by simp only [canonP, canonD, canonDs_canonPs]
  | .ADTV c t xs => by simp only [canonP, canonD, canonDs_canonPs]
  | .SetV t xs => by
    simp only [canonP, canonD, Value.SetV.injEq, true_and]
    refine sortV_eq_of_perm ?_
    rw [← canonDs_canonPs xs]
    refine List.Perm.dedup ?_
    rw [canonDs_eq_map, canonDs_eq_map]
    exact (sortBy_perm _ _).map _
  | .MapV k t es d => by
    have hn : ∀ fs δ, ((firstKeys (canonDE fs)).filter fun e => entryVal e ≠ δ) =
        mapNF (canonDE fs) δ := fun _ _ => rfl
    simp only [canonP, canonD, canonD_canonP d, Value.MapV.injEq, true_and, and_true, hn]
    refine sortE_mapNF_eq.mpr fun κ => ?_
    rw [← canonDE_canonPE es]
    by_cases hκ : ∃ k, κ = canonD k
    · obtain ⟨k, rfl⟩ := hκ
      rw [lookupC_filter, lookupC_filter, filter_sortBy]
      change ((clsE (eqKey k) (dropD _ _)).head?.map _).getD _ = ((clsE (eqKey k) _).head?.map _).getD _
      rw [clsE_dropD]
      exact head_dropC _ _ canonD (canonD_canonP d) _
    · have h1 : κ ∉ (canonDE (sortBy (fun e => eqKey (entryKey e))
          (dropD (canonP d) (canonPE es)))).map entryKey :=
        fun h => hκ (canonDE_keys_canonD _ κ h)
      have h2 : κ ∉ (canonDE (canonPE es)).map entryKey :=
        fun h => hκ (canonDE_keys_canonD _ κ h)
      rw [lookupC_not_mem h1, lookupC_not_mem h2]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .ClosureV _ _ _ | .BagV _ _ | .PropV _ _ => by simp [canonP, canonD]

theorem canonDs_canonPs : ∀ xs : List Value, canonDs (canonPs xs) = canonDs xs
  | [] => rfl
  | x :: xs => by simp only [canonPs, canonDs, canonD_canonP x, canonDs_canonPs xs]

theorem canonDE_canonPE : ∀ es : List MapEntry, canonDE (canonPE es) = canonDE es
  | [] => rfl
  | .MapEntry k v :: es => by
    simp only [canonPE, canonDE, canonD_canonP k, canonD_canonP v, canonDE_canonPE es]
end

/-- Values with the same normal form up to order have the same normal form. -/
theorem canonD_of_canonP {a b : Value} (h : canonP a = canonP b) : canonD a = canonD b := by
  rw [← canonD_canonP a, h, canonD_canonP]

/-! ## Closures -/

mutual
theorem has_closure_canonP : ∀ v : Value, has_closure (canonP v) = has_closure v
  | .TupleV xs => by simp only [canonP, has_closure, any_has_closure_canonPs]
  | .ADTV c t xs => by simp only [canonP, has_closure, any_has_closure_canonPs]
  | .SetV _ _ | .MapV _ _ _ _ => by simp [canonP, has_closure]
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .ClosureV _ _ _ | .BagV _ _ | .PropV _ _ => by simp [canonP]

theorem any_has_closure_canonPs : ∀ xs : List Value,
    any_has_closure (canonPs xs) = any_has_closure xs
  | [] => rfl
  | x :: xs => by
    simp only [canonPs, any_has_closure, has_closure_canonP x, any_has_closure_canonPs xs]
end

theorem has_closure_of_canonP {a b : Value} (h : canonP a = canonP b) :
    has_closure a = has_closure b := by
  rw [← has_closure_canonP a, h, has_closure_canonP]

section NoClosure
variable {cs : List Constructor} {ss : List ADTSort}

theorem any_no_closure {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      has_closure v = false) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      foTys ss (foSorts cs ss) Ts = true → valTys cs ss Ts xs = true → any_has_closure xs = false
  | [], [], _, _, _ => rfl
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hv
    simp only [any_has_closure, Bool.or_eq_false_iff]
    exact ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      any_no_closure IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem no_closure_step {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      has_closure v = false) :
    ∀ T v, sizeOf v < s + 1 → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      has_closure v = false
  | .RefinementType _ U _, v, hs, hT, hv => by
    simp only [foTy] at hT; rw [valTy_refine] at hv
    exact no_closure_step IH U v hs hT hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i xs
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [has_closure]
    exact any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i c t xs
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [has_closure]
      simp only [Bool.and_eq_true] at hv
      exact any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (ctorTys_foTys hF hT) hv.2
    · simp at hv
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv | .SetType _, v, _, _, hv | .MapType _ _, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, has_closure]
  | .BagType _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _ | .PropType, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [foTy] at hT

/-- Values of first-order types hold no closures. -/
theorem fo_no_closure {T : Ty} {v : Value} (hT : foTy ss (foSorts cs ss) T = true)
    (hv : valTy cs ss T v = true) : has_closure v = false := by
  suffices h : ∀ s T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true →
      valTy cs ss T v = true → has_closure v = false from h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact no_closure_step ih

end NoClosure

/-! ## Sets up to the order of the classes of their elements -/

/-- The elements of the class `κ` of the equality. -/
noncomputable def cls (κ : Int) (xs : List Value) : List Value :=
  xs.filter fun x => decide (eqKey x = κ)

/-- Lists with the same elements of each class of the equality, in the same order, up to order. -/
def ClassEq (xs ys : List Value) : Prop := ∀ κ, canonPs (cls κ xs) = canonPs (cls κ ys)

theorem canonPs_eq_map : ∀ xs : List Value, canonPs xs = xs.map canonP
  | [] => rfl
  | x :: xs => by simp [canonPs, canonPs_eq_map xs]

theorem eqKey_canonP (v : Value) : eqKey (canonP v) = eqKey v := by
  simp [eqKey, canonD_canonP]

theorem eqKey_of_canonP {a b : Value} (h : canonP a = canonP b) : eqKey a = eqKey b := by
  rw [← eqKey_canonP a, h, eqKey_canonP]

theorem filter_canonPs (κ : Int) (xs : List Value) :
    (canonPs xs).filter (fun y => decide (eqKey y = κ)) = canonPs (cls κ xs) := by
  simp only [canonPs_eq_map, cls, List.filter_map, Function.comp_def, eqKey_canonP]

theorem canonP_set_iff {t t' : Ty} {xs ys : List Value} :
    canonP (.SetV t xs) = canonP (.SetV t' ys) ↔ erase t = erase t' ∧ ClassEq xs ys := by
  simp only [canonP, Value.SetV.injEq, sortBy_eq_iff, filter_canonPs, ClassEq]

theorem cls_cons (κ : Int) (v : Value) (xs : List Value) :
    cls κ (v :: xs) = if eqKey v = κ then v :: cls κ xs else cls κ xs := by
  simp only [cls, List.filter_cons, decide_eq_true_eq]

theorem classEq_refl (xs : List Value) : ClassEq xs xs := fun _ => rfl

theorem classEq_symm {xs ys : List Value} (h : ClassEq xs ys) : ClassEq ys xs := fun κ => (h κ).symm

/-- Lists of values with the same normal forms up to order, position by position, have the same
classes. -/
theorem classEq_of_forall2 : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => canonP x = canonP y) xs ys → ClassEq xs ys
  | [], [], .nil => classEq_refl []
  | x :: xs, y :: ys, .cons h t => fun κ => by
    rw [cls_cons, cls_cons, eqKey_of_canonP h]
    split
    · simp only [canonPs, h, classEq_of_forall2 t κ]
    · exact classEq_of_forall2 t κ

theorem exists_iff_cls {xs : List Value} {v : Value} :
    (∃ x ∈ xs, canonD x = canonD v) ↔ cls (eqKey v) xs ≠ [] := by
  simp only [cls, ne_eq, List.filter_eq_nil_iff, decide_eq_true_eq, not_forall, not_not,
    eqKey_eq_iff]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

theorem cls_nil_iff {xs ys : List Value} (h : ClassEq xs ys) (κ : Int) :
    cls κ xs = [] ↔ cls κ ys = [] := by
  have := congrArg List.length (h κ)
  rw [canonPs_eq_map, canonPs_eq_map, List.length_map, List.length_map] at this
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, this]

theorem classEq_exists {xs ys : List Value} {v v' : Value} (h : ClassEq xs ys)
    (hv : eqKey v = eqKey v') :
    (∃ x ∈ xs, canonD x = canonD v) ↔ (∃ y ∈ ys, canonD y = canonD v') := by
  rw [exists_iff_cls, exists_iff_cls, hv]; exact not_congr (cls_nil_iff h _)

theorem classEq_cons {xs ys : List Value} {v v' : Value} (h : ClassEq xs ys)
    (hv : canonP v = canonP v') : ClassEq (v :: xs) (v' :: ys) := fun κ => by
  rw [cls_cons, cls_cons, eqKey_of_canonP hv]
  split
  · simp only [canonPs, hv, h κ]
  · exact h κ

theorem classEq_perm_of {xs ys : List Value} (h : ClassEq xs ys) :
    (canonPs xs).Perm (canonPs ys) := by
  have h1 := (sortBy_perm eqKey (canonPs xs)).symm
  have h2 := sortBy_perm eqKey (canonPs ys)
  have he : sortBy eqKey (canonPs xs) = sortBy eqKey (canonPs ys) :=
    ((sortBy_eq_iff eqKey).mpr fun κ => by rw [filter_canonPs, filter_canonPs, h κ])
  rw [he] at h1
  exact h1.trans h2

theorem classEq_mem {xs ys : List Value} (h : ClassEq xs ys) {x : Value} (hx : x ∈ xs) :
    ∃ y ∈ ys, canonP y = canonP x := by
  have hm : canonP x ∈ canonPs ys := (classEq_perm_of h).mem_iff.mp
    (by rw [canonPs_eq_map]; exact List.mem_map_of_mem hx)
  rw [canonPs_eq_map] at hm
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
  exact ⟨y, hy, he⟩

section FoSets
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {T : Ty}
  (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
include hO hT

theorem set_contains_fo {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v)) :=
  set_contains_c hO fun x hx' => value_eq_canonD hO hT (hx x hx') hv

theorem subset_fo {xs ys : List Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true) :
    O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, ∃ y ∈ ys, canonD y = canonD x)) :=
  subset_c hO fun x hx' y hy' => value_eq_canonD hO hT (hy y hy') (hx x hx')

theorem set_insert_fo {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    set_insert O P n xs v = .Ok (if ∃ x ∈ xs, canonD x = canonD v then xs else v :: xs) := by
  unfold set_insert
  rw [dite_eq_right (by rw [fo_no_closure hT hv]; simp), set_contains_fo hO hT hx hv]
  dsimp only
  by_cases h : ∃ x ∈ xs, canonD x = canonD v
  · rw [dite_eq_left (decide_eq_true h), ite_eq_left h]
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h), ite_eq_right h]

theorem set_insert_all_fo : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ v ∈ vs, valTy (pCs P) (pSs P) T v = true) →
    ∃ r, set_insert_all O P n xs vs = .Ok r ∧ (∀ z ∈ r, valTy (pCs P) (pSs P) T z = true) ∧
      ∀ κ, cls κ r = if cls κ xs = [] then (cls κ vs).take 1 else cls κ xs
  | [], xs, hx, _ => ⟨xs, by unfold set_insert_all; rfl, hx, fun κ => by
      by_cases h : cls κ xs = [] <;> simp [cls]⟩
  | v :: vs, xs, hx, hv => by
    have hv0 := hv v List.mem_cons_self
    have hx1 : ∀ z ∈ (if ∃ x ∈ xs, canonD x = canonD v then xs else v :: xs),
        valTy (pCs P) (pSs P) T z = true := by
      split
      · exact hx
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hv0
        · exact hx z hz
    obtain ⟨r, hr, hrv, hrc⟩ := set_insert_all_fo (vs := vs) hx1
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    refine ⟨r, ?_, hrv, fun κ => ?_⟩
    · unfold set_insert_all; rw [set_insert_fo hO hT hx hv0]; exact hr
    · rw [hrc κ, cls_cons]
      by_cases he : ∃ x ∈ xs, canonD x = canonD v
      · rw [ite_eq_left he]
        by_cases hk : eqKey v = κ
        · subst hk
          have hne := exists_iff_cls.mp he
          simp [hne]
        · simp [hk]
      · rw [ite_eq_right he, cls_cons]
        by_cases hk : eqKey v = κ
        · subst hk
          have hn : cls (eqKey v) xs = [] := by simpa using (not_congr exists_iff_cls).mp he
          simp [hn]
        · simp [hk]

/-- The insertion of elements of first-order types doesn't depend on the fuel. -/
theorem set_insert_all_fuel {m : Int} : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ v ∈ vs, valTy (pCs P) (pSs P) T v = true) →
    set_insert_all O P m xs vs = set_insert_all O P n xs vs
  | [], xs, _, _ => by rw [set_insert_all, set_insert_all]
  | v :: vs, xs, hx, hv => by
    have hv0 := hv v List.mem_cons_self
    rw [set_insert_all, set_insert_all, set_insert_fo hO hT hx hv0, set_insert_fo hO hT hx hv0]
    dsimp only
    refine set_insert_all_fuel ?_ (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    split
    · exact hx
    · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · exact hv0
      · exact hx z hz

omit hO hT in
theorem classEq_insert_all {xs ys vs ws r r' : List Value} (hxy : ClassEq xs ys) (hvw : ClassEq vs ws)
    (hr : ∀ κ, cls κ r = if cls κ xs = [] then (cls κ vs).take 1 else cls κ xs)
    (hr' : ∀ κ, cls κ r' = if cls κ ys = [] then (cls κ ws).take 1 else cls κ ys) :
    ClassEq r r' := fun κ => by
  rw [hr κ, hr' κ]
  by_cases h : cls κ xs = []
  · rw [ite_eq_left h, ite_eq_left ((cls_nil_iff hxy κ).mp h), canonPs_eq_map, canonPs_eq_map,
      List.map_take, List.map_take, ← canonPs_eq_map, ← canonPs_eq_map, hvw κ]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((cls_nil_iff hxy κ).mpr h')), hxy κ]

theorem set_filter_fo {ys : List Value} (keep : Bool)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true) : ∀ {xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
    set_filter O P n xs ys keep =
      .Ok (xs.filter fun x => decide (∃ y ∈ ys, canonD y = canonD x) == keep)
  | [], _ => by unfold set_filter; rfl
  | x :: xs, hx => by
    unfold set_filter
    rw [set_contains_fo hO hT hy (hx x List.mem_cons_self)]
    dsimp only
    rw [set_filter_fo keep hy (fun z hz => hx z (List.mem_cons_of_mem _ hz))]
    dsimp only
    rw [List.filter_cons]
    by_cases h : decide (∃ y ∈ ys, canonD y = canonD x) = keep
    · rw [dite_eq_left h]; simp [h]
    · rw [dite_eq_right h]; simp [h]

end FoSets

theorem canonPs_eq_iff : ∀ {xs ys : List Value},
    canonPs xs = canonPs ys ↔ List.Forall₂ (fun x y => canonP x = canonP y) xs ys
  | [], [] => by simp [canonPs]
  | [], _ :: _ | _ :: _, [] => by simp [canonPs]
  | x :: xs, y :: ys => by
    simp only [canonPs, List.cons.injEq, List.forall₂_cons, canonPs_eq_iff (xs := xs)]

theorem forall2_filter {R : Value → Value → Prop} {p p' : Value → Bool} :
    ∀ {l l' : List Value}, List.Forall₂ R l l' → (∀ a ∈ l, ∀ b ∈ l', p a = p' b) →
      List.Forall₂ R (l.filter p) (l'.filter p')
  | [], [], .nil, _ => .nil
  | a :: l, b :: l', .cons h t, hp => by
    have ht := forall2_filter t fun x hx y hy =>
      hp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.filter_cons, List.filter_cons, hp a List.mem_cons_self b List.mem_cons_self]
    split
    · exact .cons h ht
    · exact ht

theorem cls_filter (κ : Int) (xs : List Value) (p : Value → Bool) :
    cls κ (xs.filter p) = (cls κ xs).filter p := by
  simp only [cls, List.filter_filter, Bool.and_comm]

theorem mem_cls {κ : Int} {xs : List Value} {x : Value} : x ∈ cls κ xs ↔ x ∈ xs ∧ eqKey x = κ := by
  simp [cls]

theorem classEq_filter {xs xs' ys ys' : List Value} (keep : Bool) (hx : ClassEq xs xs')
    (hy : ClassEq ys ys') :
    ClassEq (xs.filter fun x => decide (∃ y ∈ ys, canonD y = canonD x) == keep)
      (xs'.filter fun x => decide (∃ y ∈ ys', canonD y = canonD x) == keep) := fun κ => by
  rw [cls_filter, cls_filter]
  refine canonPs_eq_iff.mpr (forall2_filter (canonPs_eq_iff.mp (hx κ)) fun a ha b hb => ?_)
  have hab : eqKey a = eqKey b := (mem_cls.mp ha).2.trans (mem_cls.mp hb).2.symm
  have he : (∃ y ∈ ys, canonD y = canonD a) ↔ (∃ y ∈ ys', canonD y = canonD b) := by
    have h1 := classEq_exists hy hab
    exact h1
  by_cases h : ∃ y ∈ ys, canonD y = canonD a
  · simp [h, he.mp h]
  · have h' : ¬∃ y ∈ ys', canonD y = canonD b := fun h' => h (he.mpr h')
    simp only [h, h', decide_false]

/-! ## Maps up to the order of the classes of their keys -/


/-- Entries with the same entries of each class of keys, in the same order, up to order. -/
def MapClassEqX (es fs : List MapEntry) : Prop := ∀ κ, canonPE (clsE κ es) = canonPE (clsE κ fs)

/-- Entries with the same entries of each class of keys, in the same order, up to order and up to
a lone entry of the default `δ` of a class (`dropC`), which a lookup can't tell from none. -/
def MapClassEq (δ : Value) (es fs : List MapEntry) : Prop :=
  ∀ κ, dropC δ (canonPE (clsE κ es)) = dropC δ (canonPE (clsE κ fs))

theorem MapClassEqX.drop {es fs : List MapEntry} (h : MapClassEqX es fs) (δ : Value) :
    MapClassEq δ es fs := fun κ => by rw [h κ]

theorem canonPE_eq_map : ∀ es : List MapEntry,
    canonPE es = es.map fun e => .MapEntry (canonP (entryKey e)) (canonP (entryVal e))
  | [] => rfl
  | .MapEntry k v :: es => by simp [canonPE, entryKey, entryVal, canonPE_eq_map es]

theorem entryKey_mk (a b : Value) : entryKey (.MapEntry a b) = a := rfl
theorem entryVal_mk (a b : Value) : entryVal (.MapEntry a b) = b := rfl

theorem filter_canonPE (κ : Int) (es : List MapEntry) :
    (canonPE es).filter (fun e => decide (eqKey (entryKey e) = κ)) = canonPE (clsE κ es) := by
  simp only [canonPE_eq_map, clsE, List.filter_map, Function.comp_def, entryKey_mk, eqKey_canonP]

theorem canonPE_tail (es : List MapEntry) : canonPE es.tail = (canonPE es).tail := by
  cases es with
  | nil => rfl
  | cons e es => cases e; rfl

theorem clsE_canonPE (κ : Int) (es : List MapEntry) : clsE κ (canonPE es) = canonPE (clsE κ es) :=
  filter_canonPE κ es

theorem canonP_map_iff {k t k' t' : Ty} {es fs : List MapEntry} {d e : Value} :
    canonP (.MapV k t es d) = canonP (.MapV k' t' fs e) ↔
      erase k = erase k' ∧ erase t = erase t' ∧ MapClassEq (canonP d) es fs ∧ canonP d = canonP e := by
  simp only [canonP, Value.MapV.injEq, sortBy_eq_iff]
  constructor
  · rintro ⟨hk, ht, hs, hd⟩
    refine ⟨hk, ht, fun κ => ?_, hd⟩
    have h1 := hs κ
    rw [← hd] at h1
    change clsE κ _ = clsE κ _ at h1
    rwa [clsE_dropD, clsE_dropD, clsE_canonPE, clsE_canonPE] at h1
  · rintro ⟨hk, ht, hc, hd⟩
    refine ⟨hk, ht, fun κ => ?_, hd⟩
    change clsE κ _ = clsE κ _
    rw [← hd, clsE_dropD, clsE_dropD, clsE_canonPE, clsE_canonPE]
    exact hc κ

theorem clsE_cons (κ : Int) (x : MapEntry) (es : List MapEntry) :
    clsE κ (x :: es) = if eqKey (entryKey x) = κ then x :: clsE κ es else clsE κ es := by
  simp only [clsE, List.filter_cons, decide_eq_true_eq]

theorem canonPE_eq_iff : ∀ {es fs : List MapEntry},
    canonPE es = canonPE fs ↔ List.Forall₂ (fun x y => canonP (entryKey x) = canonP (entryKey y) ∧
      canonP (entryVal x) = canonP (entryVal y)) es fs
  | [], [] => by simp [canonPE]
  | [], _ :: _ | _ :: _, [] => by simp [canonPE_eq_map]
  | .MapEntry a b :: es, .MapEntry c d :: fs => by
    simp only [canonPE, List.cons.injEq, MapEntry.MapEntry.injEq, List.forall₂_cons, entryKey,
      entryVal, canonPE_eq_iff (es := es)]

theorem mapClassEq_of_forall2 : ∀ {es fs : List MapEntry},
    List.Forall₂ (fun x y => canonP (entryKey x) = canonP (entryKey y) ∧
      canonP (entryVal x) = canonP (entryVal y)) es fs → MapClassEqX es fs
  | [], [], .nil => fun _ => rfl
  | x :: es, y :: fs, .cons h t => fun κ => by
    rw [clsE_cons, clsE_cons, eqKey_of_canonP h.1]
    split
    · exact canonPE_eq_iff.mpr (.cons h (canonPE_eq_iff.mp (mapClassEq_of_forall2 t κ)))
    · exact mapClassEq_of_forall2 t κ

section FoMaps
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {K : Ty}
  (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
include hO hK

/-- A lookup finds the value of the first entry of the class of the key. -/
theorem map_get_fo {k d : Value} (hk : valTy (pCs P) (pSs P) K k = true) : ∀ {es : List MapEntry},
    (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    O.map_get P n es k d = .Ok (((clsE (eqKey k) es).head?.map entryVal).getD d)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [hO.map_get]; dsimp only
    rw [value_eq_canonD hO hK hx0 hk, clsE_cons]
    dsimp only
    by_cases h : canonD x = canonD k
    · rw [dite_eq_left (decide_eq_true h),
        ite_eq_left (show eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from eqKey_eq_iff.mpr h)]
      rfl
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h),
        ite_eq_right (show ¬eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from
          fun h' => h (eqKey_eq_iff.mp h'))]
      exact map_get_fo hk fun z hz => hx z (List.mem_cons_of_mem _ hz)

/-- Removing a key of a first-order type doesn't depend on the fuel. -/
theorem map_remove_fuel {k : Value} {m : Int} (hk : valTy (pCs P) (pSs P) K k = true) :
    ∀ {es : List MapEntry}, (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    map_remove O P m es k = map_remove O P n es k
  | [], _ => by rw [map_remove, map_remove]
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [map_remove, map_remove, value_eq_canonD hO hK hx0 hk, value_eq_canonD hO hK hx0 hk]
    dsimp only
    rw [map_remove_fuel hk fun z hz => hx z (List.mem_cons_of_mem _ hz)]

/-- Removing a key removes the first entry of its class. -/
theorem map_remove_fo {k : Value} (hk : valTy (pCs P) (pSs P) K k = true) : ∀ {es : List MapEntry},
    (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    ∃ r, map_remove O P n es k = .Ok r ∧ r.Sublist es ∧
      ∀ κ, clsE κ r = if κ = eqKey k then (clsE κ es).tail else clsE κ es
  | [], _ => ⟨[], by unfold map_remove; rfl, List.Sublist.slnil, fun κ => by
      split <;> rfl⟩
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    by_cases h : canonD x = canonD k
    · refine ⟨es, ?_, List.sublist_cons_self _ _, fun κ => ?_⟩
      · unfold map_remove; rw [value_eq_canonD hO hK hx0 hk]; dsimp only
        rw [dite_eq_left (decide_eq_true h)]
      · rw [clsE_cons]; simp only [entryKey]
        have hxk := eqKey_eq_iff.mpr h
        by_cases hκ : κ = eqKey k
        · subst hκ; simp [hxk]
        · simp [hκ, hxk, Ne.symm hκ]
    · obtain ⟨r, hr, hs, hc⟩ := map_remove_fo (es := es) hk fun z hz => hx z (List.mem_cons_of_mem _ hz)
      refine ⟨.MapEntry x v :: r, ?_, hs.cons_cons _, fun κ => ?_⟩
      · unfold map_remove; rw [value_eq_canonD hO hK hx0 hk]; dsimp only
        rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h), hr]
      · rw [clsE_cons, clsE_cons, hc κ]; simp only [entryKey]
        have hxk : eqKey x ≠ eqKey k := fun h' => h (eqKey_eq_iff.mp h')
        by_cases hκ : κ = eqKey k
        · subst hκ; simp [hxk]
        · by_cases hxκ : eqKey x = κ <;> simp [hκ, hxκ]

end FoMaps

theorem mapClassEq_remove {δ : Value} {es fs r r' : List MapEntry} {k k' : Value}
    (h : MapClassEq δ es fs) (hk : eqKey k = eqKey k')
    (hr : ∀ κ, clsE κ r = if κ = eqKey k then (clsE κ es).tail else clsE κ es)
    (hr' : ∀ κ, clsE κ r' = if κ = eqKey k' then (clsE κ fs).tail else clsE κ fs) :
    MapClassEq δ r r' ∧ canonPE (clsE (eqKey k) r) = canonPE (clsE (eqKey k) r') := by
  have ht : canonPE (clsE (eqKey k) es).tail = canonPE (clsE (eqKey k) fs).tail := by
    rw [canonPE_tail, canonPE_tail]; exact dropC_tail (h _)
  refine ⟨fun κ => ?_, ?_⟩
  · rw [hr κ, hr' κ, ← hk]
    split
    · rename_i hκ; subst hκ; rw [ht]
    · exact h κ
  · rw [hr, hr', ← hk, ite_eq_left rfl, ite_eq_left rfl, ht]

theorem mapClassEq_cons {δ : Value} {es fs : List MapEntry} {x y : MapEntry} (h : MapClassEq δ es fs)
    (hx : canonPE (clsE (eqKey (entryKey x)) es) = canonPE (clsE (eqKey (entryKey x)) fs))
    (hk : canonP (entryKey x) = canonP (entryKey y)) (hv : canonP (entryVal x) = canonP (entryVal y)) :
    MapClassEq δ (x :: es) (y :: fs) := fun κ => by
  rw [clsE_cons, clsE_cons, ← eqKey_of_canonP hk]
  split
  · rename_i hκ; subst hκ
    rw [canonPE_eq_iff.mpr (.cons ⟨hk, hv⟩ (canonPE_eq_iff.mp hx))]
  · exact h κ

/-- The value that a lookup finds in a class, in normal form. -/
theorem canonP_head (l : List MapEntry) (d : Value) :
    canonP ((l.head?.map entryVal).getD d) = ((canonPE l).head?.map entryVal).getD (canonP d) := by
  cases l with
  | nil => rfl
  | cons e l => cases e; rfl

/-- Lookups in maps with the same entries of each class find values with the same normal forms
up to order. -/
theorem lookup_mapClassEq {es fs : List MapEntry} {d e : Value} (h : MapClassEq (canonP d) es fs)
    (κ : Int) (hd : canonP d = canonP e) :
    canonP (((clsE κ es).head?.map entryVal).getD d) = canonP (((clsE κ fs).head?.map entryVal).getD e) := by
  rw [canonP_head, canonP_head, ← hd]
  have h1 := head_dropC (canonP d) (canonP d) id rfl (canonPE (clsE κ es))
  have h2 := head_dropC (canonP d) (canonP d) id rfl (canonPE (clsE κ fs))
  simp only [id] at h1 h2
  rw [← h1, ← h2, h κ]

/-! ## Merges of maps -/

/-- The entries whose keys are not in `ks`. -/
noncomputable def withoutC (ks : List Value) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => !decide (∃ x ∈ ks, canonD x = canonD (entryKey e))

/-- The value that a lookup finds in the class `κ` of keys. -/
noncomputable def lookupK (κ : Int) (xs : List MapEntry) (d : Value) : Value :=
  ((clsE κ xs).head?.map entryVal).getD d

/-- The entries of the class `κ` after putting the keys `ks` of that class with their values in
`xs`, starting from the entries `A` of that class. -/
noncomputable def takeK (κ : Int) (xs : List MapEntry) (d : Value) : List MapEntry → List Value → List MapEntry
  | A, [] => A
  | A, k :: ks => takeK κ xs d (.MapEntry k (lookupK κ xs d) :: A.tail) ks

theorem clsE_without (κ : Int) (ks : List Value) (es : List MapEntry) :
    clsE κ (withoutC ks es) = if cls κ ks = [] then clsE κ es else [] := by
  have hf : clsE κ (withoutC ks es) =
      (clsE κ es).filter fun e => !decide (∃ x ∈ ks, canonD x = canonD (entryKey e)) := by
    simp only [clsE, withoutC, List.filter_filter, Bool.and_comm]
  rw [hf]
  have hp : ∀ e ∈ clsE κ es, (∃ x ∈ ks, canonD x = canonD (entryKey e)) ↔ cls κ ks ≠ [] := by
    intro e he
    have hk : eqKey (entryKey e) = κ := by simpa [clsE] using (List.mem_filter.mp he).2
    rw [exists_iff_cls, hk]
  split
  · rename_i h
    exact List.filter_eq_self.mpr fun e he => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun h' => (hp e he).mp h' h
  · rename_i h
    exact List.filter_eq_nil_iff.mpr fun e he => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact (hp e he).mpr h

theorem mapClassEq_without {δ : Value} {es fs : List MapEntry} {ks ks' : List Value}
    (h : MapClassEq δ es fs) (hk : ClassEq ks ks') :
    MapClassEq δ (withoutC ks es) (withoutC ks' fs) := fun κ => by
  rw [clsE_without, clsE_without]
  by_cases hc : cls κ ks = []
  · rw [ite_eq_left hc, ite_eq_left ((cls_nil_iff hk κ).mp hc)]; exact h κ
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ((cls_nil_iff hk κ).mpr h'))]

theorem takeK_congr {δ : Value} {κ : Int} {xs xs' : List MapEntry} {d d' : Value}
    (hl : canonP (lookupK κ xs d) = canonP (lookupK κ xs' d')) :
    ∀ {ks ks' : List Value} {A A' : List MapEntry}, canonPs ks = canonPs ks' →
      dropC δ (canonPE A) = dropC δ (canonPE A') →
      dropC δ (canonPE (takeK κ xs d A ks)) = dropC δ (canonPE (takeK κ xs' d' A' ks'))
  | [], [], _, _, _, hA => hA
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [canonPs] at h
  | k :: ks, k' :: ks', A, A', h, hA => by
    simp only [canonPs, List.cons.injEq] at h
    simp only [takeK]
    refine takeK_congr hl h.2 ?_
    have ht : canonPE A.tail = canonPE A'.tail := by
      rw [canonPE_tail, canonPE_tail]; exact dropC_tail hA
    simp only [canonPE, h.1, hl, ht]

section FoMerge
variable {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {K : Ty}
  (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
include hO hK

theorem map_without_fo {ks : List Value} (hks : ∀ x ∈ ks, valTy (pCs P) (pSs P) K x = true) :
    ∀ {es : List MapEntry}, (∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    map_without O P n es ks = .Ok (withoutC ks es)
  | [], _ => by rw [map_without]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [map_without]
    rw [set_contains_fo hO hK hks hx0]; dsimp only
    rw [map_without_fo hks fun z hz => hx z (List.mem_cons_of_mem _ hz)]; dsimp only
    simp only [withoutC, List.filter_cons, entryKey]
    by_cases h : ∃ y ∈ ks, canonD y = canonD x
    · rw [dite_eq_left (decide_eq_true h)]; simp [h]
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h)]; simp [h]

/-- Putting the keys `ks` with their values in `xs` puts them class by class. -/
theorem map_take_fo {xs : List MapEntry} {d : Value}
    (hxs : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) : ∀ {ks : List Value} {acc : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
    (∀ e ∈ acc, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    ∃ r, map_take O P n acc ks xs d = .Ok r ∧
      (∀ e ∈ r, e ∈ acc ∨ ∃ k ∈ ks, e = .MapEntry k (lookupK (eqKey k) xs d)) ∧
      ∀ κ, clsE κ r = takeK κ xs d (clsE κ acc) (cls κ ks)
  | [], acc, _, _ => ⟨acc, by rw [map_take], fun e he => .inl he, fun κ => by simp [cls, takeK]⟩
  | k :: ks, acc, hks, hacc => by
    have hk := hks k List.mem_cons_self
    obtain ⟨r0, hr0, hs0, hc0⟩ := map_remove_fo hO hK (n := n) hk hacc
    have hacc2 : ∀ e ∈ MapEntry.MapEntry k (lookupK (eqKey k) xs d) :: r0,
        valTy (pCs P) (pSs P) K (entryKey e) = true := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hk
      · exact hacc e (hs0.subset he)
    obtain ⟨r, hr, hm, hc⟩ := map_take_fo hxs (ks := ks) (fun z hz => hks z (List.mem_cons_of_mem _ hz)) hacc2
    refine ⟨r, ?_, fun e he => ?_, fun κ => ?_⟩
    · rw [map_take, map_get_fo hO hK hk hxs]; dsimp only
      rw [map_put, hr0]; dsimp only
      exact hr
    · rcases hm e he with he | ⟨k', hk', rfl⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact .inr ⟨k, List.mem_cons_self, rfl⟩
        · exact .inl (hs0.subset he)
      · exact .inr ⟨k', List.mem_cons_of_mem _ hk', rfl⟩
    · rw [hc κ, clsE_cons, hc0 κ, cls_cons]
      simp only [entryKey]
      by_cases hκ : eqKey k = κ
      · subst hκ; simp [takeK, lookupK]
      · simp [hκ, Ne.symm hκ]

theorem map_take_fuel {xs : List MapEntry} {d : Value} {m : Int}
    (hxs : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) : ∀ {ks : List Value} {acc : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
    (∀ e ∈ acc, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    map_take O P m acc ks xs d = map_take O P n acc ks xs d
  | [], acc, _, _ => by rw [map_take, map_take]
  | k :: ks, acc, hks, hacc => by
    have hk := hks k List.mem_cons_self
    obtain ⟨r0, hr0, hs0, -⟩ := map_remove_fo hO hK (n := n) hk hacc
    rw [map_take, map_take, map_get_fo hO hK hk hxs, map_get_fo hO hK hk hxs]; dsimp only
    rw [map_put, map_put, map_remove_fuel hO hK (n := n) hk hacc, hr0]; dsimp only
    refine map_take_fuel hxs (fun z hz => hks z (List.mem_cons_of_mem _ hz)) ?_
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact hacc e (hs0.subset he)

end FoMerge

theorem mapClassEq_take {δ : Value} {xs xs' acc acc' r r' : List MapEntry} {ks ks' : List Value}
    {d d' : Value} (hx : MapClassEq (canonP d) xs xs') (hd : canonP d = canonP d') (hk : ClassEq ks ks')
    (ha : MapClassEq δ acc acc')
    (hr : ∀ κ, clsE κ r = takeK κ xs d (clsE κ acc) (cls κ ks))
    (hr' : ∀ κ, clsE κ r' = takeK κ xs' d' (clsE κ acc') (cls κ ks')) : MapClassEq δ r r' := fun κ => by
  rw [hr κ, hr' κ]
  exact takeK_congr (lookup_mapClassEq hx κ hd) (hk κ) (ha κ)

/-! ## Related values of first-order types -/

section
variable {O : Oracle} {P : Program}

mutual
/-- At a first-order type, related values have the same normal form up to order. -/
theorem tr_fo : ∀ {T : Ty} {a b : Value}, TR O P T a b →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → canonP a = canonP b
  | _, _, _, .base _, _ => rfl
  | _, _, _, .tuple h, hT => by simp only [canonP]; rw [trl_fo h (by simpa only [foTy] using hT)]
  | _, _, _, .adt hF h _ _, hT => by simp only [canonP]; rw [trl_fo h (ctorTys_foTys hF hT)]
  | _, _, _, .set h, hT => by simp only [canonP]; rw [tre_fo h (by simpa only [foTy] using hT)]
  | _, _, _, .map h hd, hT => by
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [canonP]; rw [trm_fo h hT.1 hT.2, tr_fo hd hT.2]
  | _, _, _, .refine h, hT => tr_fo h (by simpa only [foTy] using hT)
  | _, _, _, .perm _ _ _ h, _ => h
  | _, _, _, .mapS _ h hd, hT => by
    simp only [foTy, Bool.and_eq_true] at hT
    exact canonP_map_iff.mpr ⟨rfl, rfl, fun κ => by rw [trm_fo (h κ) hT.1 hT.2], tr_fo hd hT.2⟩
  | _, _, _, .bag _, hT | _, _, _, .fo .., hT | _, _, _, .clo .., hT | _, _, _, .prop .., hT => by
    simp [foTy] at hT

theorem trl_fo : ∀ {Ts : List Ty} {xs ys : List Value}, TRL O P Ts xs ys →
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → canonPs xs = canonPs ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by
    simp only [foTys, Bool.and_eq_true] at hT
    simp only [canonPs]; rw [tr_fo h hT.1, trl_fo t hT.2]

theorem tre_fo : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → canonPs xs = canonPs ys
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons h t, hT => by simp only [canonPs]; rw [tr_fo h hT, tre_fo t hT]

theorem trm_fo : ∀ {K V : Ty} {xs ys : List MapEntry}, TRM O P K V xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true → canonPE xs = canonPE ys
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons h hv t, hK, hV => by
    simp only [canonPE]; rw [tr_fo h hK, tr_fo hv hV, trm_fo t hK hV]
end

end

end Inox.Joined
