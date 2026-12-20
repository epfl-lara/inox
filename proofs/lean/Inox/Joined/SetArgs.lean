/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FoEq
import Inox.Simplified

/-!
# Sets with the same elements

Typed sets of distinct elements, which the equality tells apart by their keys, with the same
elements have the same elements of each class (`classEq_of_members`): the arguments of function
variables of set types that are lowered to the same SMT set are related up to order.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified

/-- Lists without duplicates of the same elements, where elements of one key are one element,
are the same list once they keep only the elements of one key. -/
theorem cls_eq_of_members {κ : Int} {xs ys : List Value} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ v, v ∈ xs ↔ v ∈ ys) (hk : ∀ a ∈ xs, ∀ b ∈ xs, eqKey a = eqKey b → a = b) :
    cls κ xs = cls κ ys := by
  have hx' : (cls κ xs).Nodup := hx.filter _
  have hy' : (cls κ ys).Nodup := hy.filter _
  have hm : ∀ v, v ∈ cls κ xs ↔ v ∈ cls κ ys := fun v => by
    rw [mem_cls, mem_cls, h]
  have hone : ∀ {l : List Value}, l.Nodup → (∀ v, v ∈ l → v ∈ xs ∧ eqKey v = κ) →
      l = [] ∨ ∃ a, l = [a] := by
    intro l hl hs
    match l, hl with
    | [], _ => exact .inl rfl
    | [a], _ => exact .inr ⟨a, rfl⟩
    | a :: b :: l, hl =>
      exfalso
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      have := hk a ha.1 b hb.1 (ha.2.trans hb.2.symm)
      subst this
      simp at hl
  have hsx : ∀ v, v ∈ cls κ xs → v ∈ xs ∧ eqKey v = κ := fun v hv => mem_cls.mp hv
  have hsy : ∀ v, v ∈ cls κ ys → v ∈ xs ∧ eqKey v = κ := fun v hv => by
    have := mem_cls.mp hv; exact ⟨(h v).mpr this.1, this.2⟩
  rcases hone hx' hsx with h1 | ⟨a, h1⟩ <;> rcases hone hy' hsy with h2 | ⟨b, h2⟩
  · rw [h1, h2]
  · have := (hm b).mpr (by rw [h2]; simp); rw [h1] at this; simp at this
  · have := (hm a).mp (by rw [h1]; simp); rw [h2] at this; simp at this
  · have := (hm a).mp (by rw [h1]; simp); rw [h2] at this; simp at this; rw [h1, h2, this]

/-- Sets of distinct elements, told apart by their keys, with the same elements have the same
elements of each class. -/
theorem classEq_of_members {xs ys : List Value} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ v, v ∈ xs ↔ v ∈ ys) (hk : ∀ a ∈ xs, ∀ b ∈ xs, eqKey a = eqKey b → a = b) :
    ClassEq xs ys := fun κ => by rw [cls_eq_of_members hx hy h hk]

/-- Primitive values are told apart by their keys. -/
theorem eqKey_inj_prim {a b : Value} (ha : eqPrim a = true) (hb : eqPrim b = true)
    (h : eqKey a = eqKey b) : a = b := by
  have h' := Inox.Countable.valueCode_inj h
  cases a <;> cases b <;> simp_all [eqPrim, canonD]

/-- Sets of distinct primitive elements, each related to itself, with the same elements and stored
types of one erasure are related. -/
theorem tr_set_members {O : Oracle} {P : Program} {E t t0 : Ty} {xs ys : List Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.SetType E) = true)
    (h1 : TR O P (.SetType E) (.SetV t xs) (.SetV t xs))
    (h2 : TR O P (.SetType E) (.SetV t0 ys) (.SetV t0 ys)) (ht : erase t = erase t0)
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ v, v ∈ xs ↔ v ∈ ys) (hp : ∀ v ∈ xs, eqPrim v = true) :
    TR O P (.SetType E) (.SetV t xs) (.SetV t0 ys) :=
  .perm hT (tr_valTy h1) (tr_valTy h2) (canonP_set_iff.mpr ⟨ht, classEq_of_members hx hy hm
    (fun a ha b hb => eqKey_inj_prim (hp a ha) (hp b hb))⟩)

/-! ## Maps with the same lookups -/

theorem canonP_prim {v : Value} (h : eqPrim v = true) : canonP v = v := by
  cases v <;> simp_all [eqPrim, canonP]

theorem canonPE_prim : ∀ {es : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ es → eqPrim k = true ∧ eqPrim w = true) → canonPE es = es
  | [], _ => by simp [canonPE]
  | .MapEntry k w :: es, h => by
    have hk := h k w List.mem_cons_self
    simp only [canonPE, canonP_prim hk.1, canonP_prim hk.2,
      canonPE_prim (fun k w hm => h k w (List.mem_cons_of_mem _ hm))]

/-- A lookup at a key of an entry of a map of distinct keys finds the value of the entry. -/
theorem lookupC_mem {k v d : Value} : ∀ {es : List MapEntry}, (es.map entryKey).Nodup →
    MapEntry.MapEntry k v ∈ es → lookupC es k d = v
  | [], _, h => by cases h
  | .MapEntry k' v' :: es, hn, h => by
    simp only [List.map_cons, entryKey, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with he | he
    · cases he; simp [lookupC]
    · have hk : k' ≠ k := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨_, he, rfl⟩)
      simp only [lookupC, hk, ite_false]
      exact lookupC_mem hn.2 he

/-- The entries of a class of keys of a map of distinct primitive keys: none or one. -/
theorem clsE_prim {κ : Int} {xs : List MapEntry} (hn : (xs.map entryKey).Nodup)
    (hp : ∀ e ∈ xs, eqPrim (entryKey e) = true) :
    clsE κ xs = [] ∨ ∃ k w, clsE κ xs = [.MapEntry k w] := by
  have hn' : ((clsE κ xs).map entryKey).Nodup :=
    (List.filter_sublist.map entryKey).nodup hn
  have hs : ∀ e ∈ clsE κ xs, e ∈ xs ∧ eqKey (entryKey e) = κ := fun e he => by
    simpa [clsE] using he
  generalize clsE κ xs = l at hn' hs
  match l, hn', hs with
  | [], _, _ => exact .inl rfl
  | [.MapEntry k w], _, _ => exact .inr ⟨k, w, rfl⟩
  | a :: b :: l, hn', hs =>
    exfalso
    have ha := hs a (by simp)
    have hb := hs b (by simp)
    have := eqKey_inj_prim (hp a ha.1) (hp b hb.1) (ha.2.trans hb.2.symm)
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hn'
    exact hn'.1 (.inl this)

theorem scalarK_of_eqPrim {v : Value} (h : eqPrim v = true) : scalarK v = true := by
  cases v <;> simp_all [eqPrim, scalarK]

/-- Maps of distinct primitive keys, of primitive values, with the same lookups at a default have
the same entries of each class of keys but for lone entries of the default. -/
theorem mapClassEq_of_lookups {d : Value} {xs ys : List MapEntry}
    (hx : (xs.map entryKey).Nodup) (hy : (ys.map entryKey).Nodup)
    (hpx : ∀ k w, MapEntry.MapEntry k w ∈ xs → eqPrim k = true ∧ eqPrim w = true)
    (hpy : ∀ k w, MapEntry.MapEntry k w ∈ ys → eqPrim k = true ∧ eqPrim w = true)
    (hl : ∀ k, lookupC xs k d = lookupC ys k d) : MapClassEq d xs ys := by
  intro κ
  have sub : ∀ {l : List MapEntry},
      (∀ k w, MapEntry.MapEntry k w ∈ l → eqPrim k = true ∧ eqPrim w = true) →
      ∀ k w, MapEntry.MapEntry k w ∈ clsE κ l → eqPrim k = true ∧ eqPrim w = true :=
    fun h k w hm => h k w (List.mem_of_mem_filter hm)
  rw [canonPE_prim (sub hpx), canonPE_prim (sub hpy)]
  have hkx : ∀ e ∈ xs, eqPrim (entryKey e) = true := fun e he => by
    cases e; exact (hpx _ _ he).1
  have hky : ∀ e ∈ ys, eqPrim (entryKey e) = true := fun e he => by
    cases e; exact (hpy _ _ he).1
  have mem : ∀ {l : List MapEntry} {k w : Value}, clsE κ l = [.MapEntry k w] →
      MapEntry.MapEntry k w ∈ l ∧ eqKey k = κ := fun h => by
    have : MapEntry.MapEntry _ _ ∈ clsE κ _ := h ▸ List.mem_singleton_self _
    simp only [clsE, entryKey, List.mem_filter] at this
    exact ⟨this.1, of_decide_eq_true this.2⟩
  have none : ∀ {l : List MapEntry} {k : Value}, clsE κ l = [] → eqKey k = κ →
      k ∉ l.map entryKey := fun h hk hm => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have : e ∈ clsE κ _ := List.mem_filter.mpr ⟨he, by simp [hk]⟩
    rw [h] at this; cases this
  have lone : ∀ {k w : Value}, eqPrim k = true → w = d →
      dropC d [MapEntry.MapEntry k w] = [] := fun hk hw => by
    simp [dropC, entryVal, entryKey, hw, scalarK_of_eqPrim hk]
  rcases clsE_prim (κ := κ) hx hkx with h1 | ⟨k, w, h1⟩ <;>
    rcases clsE_prim (κ := κ) hy hky with h2 | ⟨k', w', h2⟩
  · rw [h1, h2]
  · obtain ⟨hm, hk⟩ := mem h2
    have e := hl k'
    rw [lookupC_not_mem (none h1 hk), lookupC_mem hy hm] at e
    rw [h1, h2, lone (hpy _ _ hm).1 e.symm]; rfl
  · obtain ⟨hm, hk⟩ := mem h1
    have e := hl k
    rw [lookupC_not_mem (none h2 hk), lookupC_mem hx hm] at e
    rw [h1, h2, lone (hpx _ _ hm).1 e]; rfl
  · obtain ⟨hm, hk⟩ := mem h1
    obtain ⟨hm', hk'⟩ := mem h2
    obtain rfl := eqKey_inj_prim (hpx _ _ hm).1 (hpy _ _ hm').1 (hk.trans hk'.symm)
    have e := hl k
    rw [lookupC_mem hx hm, lookupC_mem hy hm'] at e
    rw [h1, h2, e]

/-- Maps of distinct primitive keys and values and of a primitive default, each related to itself,
with the same lookups and stored types of one erasure are related. -/
theorem tr_map_lookups {O : Oracle} {P : Program} {A B k t k0 t0 : Ty} {xs ys : List MapEntry}
    {d : Value} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType A B) = true)
    (h1 : TR O P (.MapType A B) (.MapV k t xs d) (.MapV k t xs d))
    (h2 : TR O P (.MapType A B) (.MapV k0 t0 ys d) (.MapV k0 t0 ys d))
    (hk : erase k = erase k0) (ht : erase t = erase t0) (hd : eqPrim d = true)
    (hx : (xs.map entryKey).Nodup) (hy : (ys.map entryKey).Nodup)
    (hpx : ∀ a b, MapEntry.MapEntry a b ∈ xs → eqPrim a = true ∧ eqPrim b = true)
    (hpy : ∀ a b, MapEntry.MapEntry a b ∈ ys → eqPrim a = true ∧ eqPrim b = true)
    (hl : ∀ a, lookupC xs a d = lookupC ys a d) :
    TR O P (.MapType A B) (.MapV k t xs d) (.MapV k0 t0 ys d) :=
  .perm hT (tr_valTy h1) (tr_valTy h2) (canonP_map_iff.mpr ⟨hk, ht,
    by rw [canonP_prim hd]; exact mapClassEq_of_lookups hx hy hpx hpy hl, rfl⟩)

end Inox.Joined
