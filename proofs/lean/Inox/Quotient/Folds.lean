/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Eventually
import all Inox.Semantics

@[expose] public section


/-!
# The comparisons of collections, of an equivalence of their elements

The comparisons of sets, bags, maps and lists of values fold a comparison `e` of their elements
(`Inox/Quotient/Eventually.lean`). Where `e` is an equivalence on the elements (`EquivOn`), they
are equivalences too: two sets are equal when they have the same classes of elements
(`setEqB_iff`), two bags whose elements are distinct when they give each class the same
multiplicity (`bagEqB_iff`), and two maps when their defaults are equal and they give each class
of keys equal values (`mapEqB_iff`). Each of them is reflexive, symmetric and has the euclidean
property (`x ~ y → (x ~ z ↔ y ~ z)`), which with symmetry makes it transitive.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- `e` is an equivalence on the values of `C`: reflexive, symmetric and euclidean. -/
structure EquivOn (C : Value → Prop) (e : Value → Value → Bool) : Prop where
  refl : ∀ x, C x → e x x = true
  symm : ∀ x y, C x → C y → e x y = e y x
  eucl : ∀ x y z, C x → C y → C z → e x y = true → e x z = e y z

namespace EquivOn
variable {C : Value → Prop} {e : Value → Value → Bool} (h : EquivOn C e)
include h

theorem trans {x y z : Value} (hx : C x) (hy : C y) (hz : C z) (hxy : e x y = true)
    (hyz : e y z = true) : e x z = true := by
  rw [h.eucl x y z hx hy hz hxy]; exact hyz

/-- Equal values compare alike to every value. -/
theorem right {x y z : Value} (hx : C x) (hy : C y) (hz : C z) (hxy : e x y = true) :
    e z x = e z y := by
  rw [h.symm z x hz hx, h.symm z y hz hy]; exact h.eucl x y z hx hy hz hxy

end EquivOn

section Sets
variable {C : Value → Prop} {e : Value → Value → Bool}

/-- `v` is equal to an element of `xs`. -/
def memB (e : Value → Value → Bool) (xs : List Value) (v : Value) : Bool := xs.any fun x => e x v

/-- The comparison of two sets: each is a subset of the other. -/
def setEqB (e : Value → Value → Bool) (xs ys : List Value) : Bool :=
  (xs.all fun x => ys.any fun y => e y x) && (ys.all fun y => xs.any fun x => e x y)

theorem memB_congr (h : EquivOn C e) {xs : List Value} (hxs : ∀ x ∈ xs, C x) {v w : Value}
    (hv : C v) (hw : C w) (hvw : e v w = true) : memB e xs v = memB e xs w := by
  unfold memB
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hxv⟩; exact ⟨x, hx, h.trans (hxs x hx) hv hw hxv hvw⟩
  · rintro ⟨x, hx, hxw⟩
    exact ⟨x, hx, h.trans (hxs x hx) hw hv hxw (by rw [h.symm w v hw hv]; exact hvw)⟩

/-- Two sets are equal when they have the same classes of elements. -/
theorem setEqB_iff (h : EquivOn C e) {xs ys : List Value} (hxs : ∀ x ∈ xs, C x)
    (hys : ∀ y ∈ ys, C y) : setEqB e xs ys = true ↔ ∀ v, C v → memB e xs v = memB e ys v := by
  have half : ∀ {xs ys : List Value}, (∀ x ∈ xs, C x) → (∀ y ∈ ys, C y) →
      (xs.all fun x => ys.any fun y => e y x) = true → ∀ v, C v → memB e xs v = true →
        memB e ys v = true := by
    intro xs ys hxs hys hs v hv hm
    simp only [memB, List.all_eq_true, List.any_eq_true] at hs hm ⊢
    obtain ⟨x, hx, hxv⟩ := hm
    obtain ⟨y, hy, hyx⟩ := hs x hx
    exact ⟨y, hy, h.trans (hys y hy) (hxs x hx) hv hyx hxv⟩
  constructor
  · intro hs v hv
    simp only [setEqB, Bool.and_eq_true] at hs
    rw [Bool.eq_iff_iff]
    exact ⟨half hxs hys hs.1 v hv, half hys hxs hs.2 v hv⟩
  · intro hm
    simp only [setEqB, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have : memB e xs x = true := List.any_eq_true.2 ⟨x, hx, h.refl x (hxs x hx)⟩
      rw [hm x (hxs x hx)] at this; exact this
    · have : memB e ys y = true := List.any_eq_true.2 ⟨y, hy, h.refl y (hys y hy)⟩
      rw [← hm y (hys y hy)] at this; exact this

theorem setEqB_refl (h : EquivOn C e) {xs : List Value} (hxs : ∀ x ∈ xs, C x) :
    setEqB e xs xs = true := (setEqB_iff h hxs hxs).2 fun _ _ => rfl

theorem setEqB_symm (xs ys : List Value) : setEqB e xs ys = setEqB e ys xs := by
  unfold setEqB; rw [Bool.and_comm]

theorem setEqB_eucl (h : EquivOn C e) {xs ys zs : List Value} (hxs : ∀ x ∈ xs, C x)
    (hys : ∀ y ∈ ys, C y) (hzs : ∀ z ∈ zs, C z) (hxy : setEqB e xs ys = true) :
    setEqB e xs zs = setEqB e ys zs := by
  have hm := (setEqB_iff h hxs hys).1 hxy
  rw [Bool.eq_iff_iff, setEqB_iff h hxs hzs, setEqB_iff h hys hzs]
  exact ⟨fun h' v hv => (hm v hv).symm.trans (h' v hv), fun h' v hv => (hm v hv).trans (h' v hv)⟩

end Sets

section Bags
variable {C : Value → Prop} {e : Value → Value → Bool}

/-- The comparison of two bags: each has the multiplicities of the other. -/
def bagEqB (e : Value → Value → Bool) (xs ys : List BagEntry) : Bool :=
  subBagB e ys xs && subBagB e xs ys

/-- The elements of the entries are of `C`. -/
def BagIn (C : Value → Prop) (xs : List BagEntry) : Prop := ∀ x n, BagEntry.BagEntry x n ∈ xs → C x

/-- The elements of distinct entries differ. -/
def BagDistinct (e : Value → Value → Bool) (xs : List BagEntry) : Prop :=
  List.Pairwise (fun a b => e a b = false) (bag_elems xs)

theorem mem_bag_elems {x : Value} {n : Int} : ∀ {xs : List BagEntry},
    BagEntry.BagEntry x n ∈ xs → x ∈ bag_elems xs
  | .BagEntry y k :: rest, hm => by
    rw [bag_elems]
    rcases List.mem_cons.1 hm with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_bag_elems h)

theorem bagGetB_congr (h : EquivOn C e) {v w : Value} (hv : C v) (hw : C w)
    (hvw : e v w = true) : ∀ {xs : List BagEntry}, BagIn C xs → bagGetB e v xs = bagGetB e w xs
  | [], _ => rfl
  | .BagEntry x n :: rest, hxs => by
    simp only [bagGetB]
    have hx := hxs x n List.mem_cons_self
    have hxe : e x v = e x w := h.right hv hw hx hvw
    rw [hxe]
    rw [bagGetB_congr h hv hw hvw (xs := rest) fun y k hy => hxs y k (List.mem_cons_of_mem _ hy)]

theorem bagGetB_zero {v : Value} : ∀ {xs : List BagEntry},
    (∀ x n, BagEntry.BagEntry x n ∈ xs → e x v = false) → bagGetB e v xs = 0
  | [], _ => rfl
  | .BagEntry x n :: rest, hn => by
    simp only [bagGetB, hn x n List.mem_cons_self, Bool.false_eq_true, ite_false]
    exact bagGetB_zero fun y k hy => hn y k (List.mem_cons_of_mem _ hy)

/-- The multiplicity of the element of an entry, in a bag of distinct elements, is that of the
entry. -/
theorem bagGetB_mem (h : EquivOn C e) {x : Value} {n : Int} : ∀ {xs : List BagEntry}, BagIn C xs →
    BagDistinct e xs → BagEntry.BagEntry x n ∈ xs → bagGetB e x xs = n
  | .BagEntry y k :: rest, hxs, hd, hm => by
    simp only [BagDistinct, bag_elems, List.pairwise_cons] at hd
    simp only [bagGetB]
    rcases List.mem_cons.1 hm with he | he
    · cases he; simp [h.refl x (hxs x n List.mem_cons_self)]
    · have hx := hxs x n (List.mem_cons_of_mem _ he)
      have hy := hxs y k List.mem_cons_self
      have hyx := hd.1 x (mem_bag_elems he)
      simp only [hyx, Bool.false_eq_true, ite_false]
      exact bagGetB_mem h (fun z j hz => hxs z j (List.mem_cons_of_mem _ hz)) hd.2 he

theorem subBagB_iff {ys : List BagEntry} : ∀ {xs : List BagEntry},
    subBagB e ys xs = true ↔ ∀ x n, BagEntry.BagEntry x n ∈ xs → n = bagGetB e x ys
  | [] => by simp [subBagB]
  | .BagEntry x n :: rest => by
    simp only [subBagB, Bool.and_eq_true, decide_eq_true_eq, subBagB_iff (xs := rest),
      List.mem_cons, BagEntry.BagEntry.injEq]
    constructor
    · rintro ⟨h1, h2⟩ y k (⟨rfl, rfl⟩ | hy)
      · exact h1
      · exact h2 y k hy
    · intro h'; exact ⟨h' x n (.inl ⟨rfl, rfl⟩), fun y k hy => h' y k (.inr hy)⟩

/-- An element that is equal to the element of an entry has its multiplicity, if that
multiplicity is the one of its element. -/
theorem bagGetB_of_some (h : EquivOn C e) {v : Value} (hv : C v) : ∀ {xs : List BagEntry},
    BagIn C xs → (∃ x n, BagEntry.BagEntry x n ∈ xs ∧ e x v = true) →
      ∃ x n, BagEntry.BagEntry x n ∈ xs ∧ e x v = true ∧ bagGetB e v xs = n
  | [], _, ⟨_, _, hm, _⟩ => by cases hm
  | .BagEntry x n :: rest, hxs, hex => by
    simp only [bagGetB]
    cases hxv : e x v
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨y, k, hy, hyv⟩ := hex
      rcases List.mem_cons.1 hy with he | he
      · cases he; rw [hxv] at hyv; cases hyv
      · obtain ⟨z, j, hz, hzv, hg⟩ := bagGetB_of_some h hv
          (fun y k hy => hxs y k (List.mem_cons_of_mem _ hy)) ⟨y, k, he, hyv⟩
        exact ⟨z, j, List.mem_cons_of_mem _ hz, hzv, hg⟩
    · exact ⟨x, n, List.mem_cons_self, hxv, by simp⟩

/-- Two bags of distinct elements are equal when they give each class the same multiplicity. -/
theorem bagEqB_iff (h : EquivOn C e) {xs ys : List BagEntry} (hxs : BagIn C xs) (hys : BagIn C ys)
    (hdx : BagDistinct e xs) (hdy : BagDistinct e ys) :
    bagEqB e xs ys = true ↔ ∀ v, C v → bagGetB e v xs = bagGetB e v ys := by
  simp only [bagEqB, Bool.and_eq_true, subBagB_iff]
  constructor
  · rintro ⟨h1, h2⟩ v hv
    by_cases hx : ∃ x n, BagEntry.BagEntry x n ∈ xs ∧ e x v = true
    · obtain ⟨x, n, hm, hxv, hg⟩ := bagGetB_of_some h hv hxs hx
      rw [hg, h1 x n hm, bagGetB_congr h (hxs x n hm) hv hxv hys]
    · have hx0 : bagGetB e v xs = 0 := bagGetB_zero fun x n hm => by
        cases hb : e x v
        · rfl
        · exact absurd ⟨x, n, hm, hb⟩ hx
      rw [hx0]
      by_cases hy : ∃ y m, BagEntry.BagEntry y m ∈ ys ∧ e y v = true
      · obtain ⟨y, m, hm, hyv, hg⟩ := bagGetB_of_some h hv hys hy
        rw [hg, h2 y m hm, bagGetB_congr h (hys y m hm) hv hyv hxs, hx0]
      · exact (bagGetB_zero fun y m hm => by
          cases hb : e y v
          · rfl
          · exact absurd ⟨y, m, hm, hb⟩ hy).symm
  · intro hg
    exact ⟨fun x n hm => by rw [← hg x (hxs x n hm), bagGetB_mem h hxs hdx hm],
      fun y m hm => by rw [hg y (hys y m hm), bagGetB_mem h hys hdy hm]⟩

theorem bagEqB_refl (h : EquivOn C e) {xs : List BagEntry} (hxs : BagIn C xs)
    (hd : BagDistinct e xs) : bagEqB e xs xs = true := (bagEqB_iff h hxs hxs hd hd).2 fun _ _ => rfl

theorem bagEqB_symm (xs ys : List BagEntry) : bagEqB e xs ys = bagEqB e ys xs := by
  unfold bagEqB; rw [Bool.and_comm]

theorem bagEqB_eucl (h : EquivOn C e) {xs ys zs : List BagEntry} (hxs : BagIn C xs)
    (hys : BagIn C ys) (hzs : BagIn C zs) (hdx : BagDistinct e xs) (hdy : BagDistinct e ys)
    (hdz : BagDistinct e zs) (hxy : bagEqB e xs ys = true) :
    bagEqB e xs zs = bagEqB e ys zs := by
  have hm := (bagEqB_iff h hxs hys hdx hdy).1 hxy
  rw [Bool.eq_iff_iff, bagEqB_iff h hxs hzs hdx hdz, bagEqB_iff h hys hzs hdy hdz]
  exact ⟨fun h' v hv => (hm v hv).symm.trans (h' v hv), fun h' v hv => (hm v hv).trans (h' v hv)⟩

end Bags

section Maps
variable {CK CV : Value → Prop} {e : Value → Value → Bool}

/-- The comparison of two maps: their defaults are equal, and so are their values at the keys
of each. -/
def mapEqB (e : Value → Value → Bool) (xs : List MapEntry) (d : Value) (ys : List MapEntry)
    (d' : Value) : Bool :=
  e d d' && (sameEntriesB e xs d ys d' xs && sameEntriesB e xs d ys d' ys)

/-- The keys of the entries are of `CK` and their values of `CV`. -/
def MapIn (CK CV : Value → Prop) (xs : List MapEntry) : Prop :=
  ∀ x v, MapEntry.MapEntry x v ∈ xs → CK x ∧ CV v

theorem mapGetB_congr (h : EquivOn CK e) {k k' d : Value} (hk : CK k) (hk' : CK k')
    (hkk : e k k' = true) : ∀ {xs : List MapEntry}, MapIn CK CV xs →
      mapGetB e k d xs = mapGetB e k' d xs
  | [], _ => rfl
  | .MapEntry x v :: rest, hxs => by
    simp only [mapGetB]
    have hx := (hxs x v List.mem_cons_self).1
    have hxe : e x k = e x k' := h.right hk hk' hx hkk
    rw [hxe, mapGetB_congr h hk hk' hkk (xs := rest) fun y w hy => hxs y w (List.mem_cons_of_mem _ hy)]

theorem mapGetB_none {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → e x k = false) → mapGetB e k d xs = d
  | [], _ => rfl
  | .MapEntry x v :: rest, hn => by
    simp only [mapGetB, hn x v List.mem_cons_self, Bool.false_eq_true, ite_false]
    exact mapGetB_none fun y w hy => hn y w (List.mem_cons_of_mem _ hy)

theorem mapGetB_in {k d : Value} (hd : CV d) : ∀ {xs : List MapEntry}, MapIn CK CV xs →
    CV (mapGetB e k d xs)
  | [], _ => hd
  | .MapEntry x v :: rest, hxs => by
    simp only [mapGetB]
    split
    · exact (hxs x v List.mem_cons_self).2
    · exact mapGetB_in hd fun y w hy => hxs y w (List.mem_cons_of_mem _ hy)

theorem sameEntriesB_iff {xs ys : List MapEntry} {d d' : Value} : ∀ {ks : List MapEntry},
    sameEntriesB e xs d ys d' ks = true ↔
      ∀ k w, MapEntry.MapEntry k w ∈ ks → e (mapGetB e k d xs) (mapGetB e k d' ys) = true
  | [] => by simp [sameEntriesB]
  | .MapEntry k w :: rest => by
    simp only [sameEntriesB, Bool.and_eq_true, sameEntriesB_iff (ks := rest), List.mem_cons,
      MapEntry.MapEntry.injEq]
    constructor
    · rintro ⟨h1, h2⟩ y v (⟨rfl, rfl⟩ | hy)
      · exact h1
      · exact h2 y v hy
    · intro h'; exact ⟨h' k w (.inl ⟨rfl, rfl⟩), fun y v hy => h' y v (.inr hy)⟩

/-- Two maps are equal when their defaults are, and they give each class of keys equal
values. -/
theorem mapEqB_iff (hK : EquivOn CK e) {xs ys : List MapEntry} {d d' : Value}
    (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) :
    mapEqB e xs d ys d' = true ↔
      e d d' = true ∧ ∀ k, CK k → e (mapGetB e k d xs) (mapGetB e k d' ys) = true := by
  simp only [mapEqB, Bool.and_eq_true, sameEntriesB_iff]
  constructor
  · rintro ⟨hdd, h1, h2⟩
    refine ⟨hdd, fun k hk => ?_⟩
    by_cases hx : ∃ x v, MapEntry.MapEntry x v ∈ xs ∧ e x k = true
    · obtain ⟨x, v, hm, hxk⟩ := hx
      have hx := (hxs x v hm).1
      rw [← mapGetB_congr hK hx hk hxk hxs, ← mapGetB_congr hK hx hk hxk hys]
      exact h1 x v hm
    · by_cases hy : ∃ y v, MapEntry.MapEntry y v ∈ ys ∧ e y k = true
      · obtain ⟨y, v, hm, hyk⟩ := hy
        have hy := (hys y v hm).1
        rw [← mapGetB_congr hK hy hk hyk hxs, ← mapGetB_congr hK hy hk hyk hys]
        exact h2 y v hm
      · rw [mapGetB_none fun x v hm => by
            cases hb : e x k
            · rfl
            · exact absurd ⟨x, v, hm, hb⟩ hx,
          mapGetB_none fun y v hm => by
            cases hb : e y k
            · rfl
            · exact absurd ⟨y, v, hm, hb⟩ hy]
        exact hdd
  · rintro ⟨hdd, hk⟩
    exact ⟨hdd, fun k w hm => hk k (hxs k w hm).1, fun k w hm => hk k (hys k w hm).1⟩

theorem mapEqB_refl (hK : EquivOn CK e) (hV : EquivOn CV e) {xs : List MapEntry} {d : Value}
    (hxs : MapIn CK CV xs) (hd : CV d) : mapEqB e xs d xs d = true :=
  (mapEqB_iff hK hxs hxs).2
    ⟨hV.refl d hd, fun _ _ => hV.refl _ (mapGetB_in hd hxs)⟩

theorem mapEqB_symm (hK : EquivOn CK e) (hV : EquivOn CV e) {xs ys : List MapEntry} {d d' : Value}
    (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) (hd : CV d) (hd' : CV d') :
    mapEqB e xs d ys d' = mapEqB e ys d' xs d := by
  rw [Bool.eq_iff_iff, mapEqB_iff hK hxs hys, mapEqB_iff hK hys hxs,
    hV.symm d d' hd hd']
  refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [hV.symm _ _ (mapGetB_in hd hxs) (mapGetB_in hd' hys)]

theorem mapEqB_eucl (hK : EquivOn CK e) (hV : EquivOn CV e) {xs ys zs : List MapEntry}
    {d d' d'' : Value} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) (hzs : MapIn CK CV zs)
    (hd : CV d) (hd' : CV d') (hd'' : CV d'') (hxy : mapEqB e xs d ys d' = true) :
    mapEqB e xs d zs d'' = mapEqB e ys d' zs d'' := by
  obtain ⟨hdd, hk⟩ := (mapEqB_iff hK hxs hys).1 hxy
  rw [Bool.eq_iff_iff, mapEqB_iff hK hxs hzs, mapEqB_iff hK hys hzs,
    hV.eucl d d' d'' hd hd' hd'' hdd]
  refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun hkk => ?_
  rw [hV.eucl _ _ _ (mapGetB_in hd hxs) (mapGetB_in hd' hys) (mapGetB_in hd'' hzs) (hk k hkk)]

end Maps

section Lists
variable {e : Value → Value → Bool}

/-- The comparison of two lists of values position by position. -/
def listEqB (e : Value → Value → Bool) (xs ys : List Value) : Bool :=
  (xs.zip ys).all fun p => e p.1 p.2

theorem listEqB_refl : ∀ {xs : List Value}, (∀ x ∈ xs, e x x = true) → listEqB e xs xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [listEqB, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, listEqB_refl fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem listEqB_symm : ∀ {xs ys : List Value}, (∀ p ∈ xs.zip ys, e p.1 p.2 = e p.2 p.1) →
    listEqB e xs ys = listEqB e ys xs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listEqB, List.zip_cons_cons, List.all_cons] at h ⊢
    have h0 := h (x, y) List.mem_cons_self
    dsimp only at h0 ⊢
    rw [h0]
    have := listEqB_symm (xs := xs) (ys := ys) fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [listEqB] at this
    rw [this]

theorem listEqB_eucl : ∀ {xs ys zs : List Value}, xs.length = ys.length → ys.length = zs.length →
    (∀ p ∈ xs.zip (ys.zip zs), e p.1 p.2.1 = true → e p.1 p.2.2 = e p.2.1 p.2.2) →
    listEqB e xs ys = true → listEqB e xs zs = listEqB e ys zs
  | [], [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2, h, hxy => by
    simp only [listEqB, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h hxy ⊢
    have h0 := h (x, y, z) List.mem_cons_self hxy.1
    dsimp only at h0 ⊢
    rw [h0]
    have := listEqB_eucl (xs := xs) (ys := ys) (zs := zs) (by simpa using h1)
      (by simpa using h2) (fun p hp => h p (List.mem_cons_of_mem _ hp)) hxy.2
    simp only [listEqB] at this
    rw [this]

end Lists

end Inox.Quotient
