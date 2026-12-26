/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Folds
import all Inox.Semantics

@[expose] public section


/-!
# The comparison of maps whose keys may cover their type

Two maps of different defaults are equal when their keys cover the type of the keys, counted by
`N`, and they give equal values at each key (`mapEqC`). The keys of both maps are counted as the
semantics counts them, one for each class of equal keys (`countB`). Where no list of distinct keys
is longer than the count (`Bound`), the comparison holds exactly when the maps give equal values
at each key, and either their defaults are equal or their keys reach the count (`mapEqC_iff`). So
it is reflexive, symmetric and euclidean. Without a count (`N = none`) it is the comparison by the
defaults and entries, `mapEqB`.
-/

namespace Inox.Quotient
open Inox.Semantics

section MapCount
variable {CK CV : Value → Prop} {e : Value → Value → Bool}

/-- The keys of `L` that are not equal to one of `acc` or to an earlier one: one of each class
of keys that `acc` has none of. -/
def reps (e : Value → Value → Bool) : List Value → List Value → List Value
  | _, [] => []
  | acc, k :: rest =>
    if acc.any (fun x => e x k) = true then reps e acc rest else k :: reps e (k :: acc) rest

/-- The number of classes of the keys of the entries, as the semantics counts them. -/
def countB (e : Value → Value → Bool) (xs : List MapEntry) : Int := (reps e [] (map_keys xs)).length

/-- The keys of the two maps, counted up to equality, reach the count `N`. -/
def coverB (e : Value → Value → Bool) (N : Option Int) (xs ys : List MapEntry) : Bool :=
  match N with
  | none => false
  | some n => decide (n ≤ countB e (xs ++ ys))

/-- The comparison of two maps: their defaults are equal or their keys cover the count, and
their values at the keys of each are equal. -/
def mapEqC (e : Value → Value → Bool) (N : Option Int) (xs : List MapEntry) (d : Value)
    (ys : List MapEntry) (d' : Value) : Bool :=
  (e d d' || coverB e N xs ys) && (sameEntriesB e xs d ys d' xs && sameEntriesB e xs d ys d' ys)

theorem mapEqC_none {xs ys : List MapEntry} {d d' : Value} :
    mapEqC e none xs d ys d' = mapEqB e xs d ys d' := by
  simp [mapEqC, mapEqB, coverB]

/-- No list of pairwise distinct values of `CK` is longer than the count. -/
def Bound (CK : Value → Prop) (e : Value → Value → Bool) (N : Option Int) : Prop :=
  ∀ n, N = some n → ∀ L : List Value, (∀ x ∈ L, CK x) → L.Pairwise (fun a b => e a b = false) →
    (L.length : Int) ≤ n

theorem mem_map_keys {x : Value} : ∀ {xs : List MapEntry}, x ∈ map_keys xs ↔
    ∃ v, MapEntry.MapEntry x v ∈ xs
  | [] => by simp [map_keys]
  | .MapEntry k v :: rest => by
    simp only [map_keys, List.mem_cons, mem_map_keys (xs := rest), MapEntry.MapEntry.injEq]
    constructor
    · rintro (rfl | ⟨w, hw⟩)
      · exact ⟨v, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨w, .inr hw⟩
    · rintro ⟨w, ⟨rfl, rfl⟩ | hw⟩
      · exact .inl rfl
      · exact .inr ⟨w, hw⟩

theorem mem_reps {x : Value} : ∀ {acc L : List Value}, x ∈ reps e acc L → x ∈ L
  | _, [], h => by simp [reps] at h
  | acc, k :: rest, h => by
    simp only [reps] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_reps h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_reps h)

/-- The keys of `reps` are distinct from those of `acc` and from each other. -/
theorem reps_distinct : ∀ {acc L : List Value}, (∀ r ∈ reps e acc L, ∀ a ∈ acc, e a r = false) ∧
    (reps e acc L).Pairwise fun a b => e a b = false
  | _, [] => by simp [reps]
  | acc, k :: rest => by
    simp only [reps]
    split
    · exact reps_distinct
    · next h =>
      obtain ⟨h1, h2⟩ := reps_distinct (acc := k :: acc) (L := rest)
      refine ⟨fun r hr a ha => ?_, List.pairwise_cons.2 ⟨fun r hr => h1 r hr k List.mem_cons_self, h2⟩⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · cases hb : e a r
        · rfl
        · exact absurd (List.any_eq_true.2 ⟨a, ha, hb⟩) h
      · exact h1 r hr a (List.mem_cons_of_mem _ ha)

/-- Each key of `L` is equal to one of `acc` or of `reps`. -/
theorem reps_cover (hK : EquivOn CK e) : ∀ {acc L : List Value}, (∀ x ∈ L, CK x) → ∀ x ∈ L,
    (∃ a ∈ acc, e a x = true) ∨ ∃ r ∈ reps e acc L, e r x = true
  | _, [], _, x, hx => by simp at hx
  | acc, k :: rest, hL, x, hx => by
    have hk := hL k List.mem_cons_self
    have hr : ∀ x ∈ rest, CK x := fun x h => hL x (List.mem_cons_of_mem _ h)
    simp only [reps]
    split
    · next h =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl (List.any_eq_true.1 h)
      · exact reps_cover hK hr x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr ⟨x, List.mem_cons_self, hK.refl x hk⟩
      · rcases reps_cover hK (acc := k :: acc) hr x hx with ⟨a, ha, hax⟩ | ⟨r, hr', hrx⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact .inr ⟨a, List.mem_cons_self, hax⟩
          · exact .inl ⟨a, ha, hax⟩
        · exact .inr ⟨r, List.mem_cons_of_mem _ hr', hrx⟩

open Classical in
/-- A list of pairwise distinct values each equal to one of `B` is not longer than `B`. -/
theorem length_le_of_sub (hK : EquivOn CK e) : ∀ {A B : List Value}, (∀ x ∈ A, CK x) →
    (∀ x ∈ B, CK x) → A.Pairwise (fun a b => e a b = false) → (∀ a ∈ A, ∃ b ∈ B, e a b = true) →
    A.length ≤ B.length
  | [], _, _, _, _, _ => Nat.zero_le _
  | a :: A, B, ha, hb, hd, hs => by
    obtain ⟨b, hbB, hab⟩ := hs a List.mem_cons_self
    have hca := ha a List.mem_cons_self
    have hcb := hb b hbB
    have h1 : (B.erase b).length = B.length - 1 := List.length_erase_of_mem hbB
    have h2 : 0 < B.length := List.length_pos_of_mem hbB
    have ih := length_le_of_sub hK (A := A) (B := B.erase b)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_of_mem_erase hx)) (List.pairwise_cons.1 hd).2
      fun x hx => by
        obtain ⟨c, hcB, hxc⟩ := hs x (List.mem_cons_of_mem _ hx)
        refine ⟨c, ?_, hxc⟩
        by_cases hcb' : c = b
        · subst hcb'
          have hcx := ha x (List.mem_cons_of_mem _ hx)
          have : e a x = true :=
            hK.trans hca hcb hcx hab (by rw [hK.symm c x hcb hcx]; exact hxc)
          rw [(List.pairwise_cons.1 hd).1 x hx] at this; cases this
        · exact (List.mem_erase_of_ne hcb').2 hcB
    simp only [List.length_cons]; omega

theorem keys_in {xs : List MapEntry} (hxs : MapIn CK CV xs) : ∀ x ∈ map_keys xs, CK x :=
  fun x hx => let ⟨v, hv⟩ := mem_map_keys.1 hx; (hxs x v hv).1

/-- Where each key of `xs` is equal to a key of `ys`, the keys of `xs` have no more classes. -/
theorem countB_le (hK : EquivOn CK e) {xs ys : List MapEntry} (hxs : MapIn CK CV xs)
    (hys : MapIn CK CV ys)
    (h : ∀ x, (∃ v, MapEntry.MapEntry x v ∈ xs) → ∃ y, (∃ v, MapEntry.MapEntry y v ∈ ys) ∧
      e x y = true) :
    countB e xs ≤ countB e ys := by
  unfold countB
  have kx := keys_in hxs
  have ky := keys_in hys
  have := length_le_of_sub hK (A := reps e [] (map_keys xs)) (B := reps e [] (map_keys ys))
    (fun x hx => kx x (mem_reps hx)) (fun x hx => ky x (mem_reps hx))
    reps_distinct.2 fun a ha => by
      have ha' := mem_reps ha
      obtain ⟨y, hy, hay⟩ := h a (mem_map_keys.1 ha')
      have hy' := mem_map_keys.2 hy
      rcases reps_cover hK (acc := []) ky y hy' with ⟨_, hn, _⟩ | ⟨r, hr, hry⟩
      · cases hn
      · exact ⟨r, hr, hK.trans (kx a ha') (ky y hy') (ky r (mem_reps hr)) hay
          (by rw [hK.symm y r (ky y hy') (ky r (mem_reps hr))]; exact hry)⟩
  omega

theorem mapIn_append {xs ys : List MapEntry} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) :
    MapIn CK CV (xs ++ ys) := fun x v h =>
  (List.mem_append.1 h).elim (hxs x v) (hys x v)

/-- The keys of the maps cover the count. -/
def Cov (e : Value → Value → Bool) (N : Option Int) (xs ys : List MapEntry) : Prop :=
  ∃ n, N = some n ∧ n ≤ countB e (xs ++ ys)

theorem coverB_iff {N : Option Int} {xs ys : List MapEntry} : coverB e N xs ys = true ↔ Cov e N xs ys := by
  cases N <;> simp [coverB, Cov]

/-- Where each key of the first maps is equal to one of the others, the others cover the count if
the first do. -/
theorem cov_mono (hK : EquivOn CK e) {N : Option Int} {xs ys zs ws : List MapEntry}
    (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) (hzs : MapIn CK CV zs) (hws : MapIn CK CV ws)
    (h : ∀ x, (∃ v, MapEntry.MapEntry x v ∈ xs) ∨ (∃ v, MapEntry.MapEntry x v ∈ ys) →
      ∃ y, ((∃ v, MapEntry.MapEntry y v ∈ zs) ∨ (∃ v, MapEntry.MapEntry y v ∈ ws)) ∧
        e x y = true)
    (hc : Cov e N xs ys) : Cov e N zs ws := by
  obtain ⟨n, hn, hle⟩ := hc
  refine ⟨n, hn, Int.le_trans hle (countB_le hK (mapIn_append hxs hys) (mapIn_append hzs hws)
    fun x ⟨v, hv⟩ => ?_)⟩
  obtain ⟨y, hy, hxy⟩ := h x ((List.mem_append.1 hv).elim (fun h => .inl ⟨v, h⟩) (fun h => .inr ⟨v, h⟩))
  exact ⟨y, hy.elim (fun ⟨w, hw⟩ => ⟨w, List.mem_append_left _ hw⟩)
    (fun ⟨w, hw⟩ => ⟨w, List.mem_append_right _ hw⟩), hxy⟩

theorem cov_symm (hK : EquivOn CK e) {N : Option Int} {xs ys : List MapEntry}
    (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) (h : Cov e N xs ys) : Cov e N ys xs :=
  cov_mono hK hxs hys hys hxs (fun x hx => ⟨x, hx.symm, hK.refl x (hx.elim
    (fun ⟨w, hw⟩ => (hxs x w hw).1) (fun ⟨w, hw⟩ => (hys x w hw).1))⟩) h

/-- Two maps are equal when they give each class of keys equal values, and their defaults are
equal or their keys cover the count. -/
theorem mapEqC_iff (hK : EquivOn CK e) {N : Option Int} (hB : Bound CK e N) {xs ys : List MapEntry}
    {d d' : Value} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) :
    mapEqC e N xs d ys d' = true ↔
      (e d d' = true ∨ Cov e N xs ys) ∧
        ∀ k, CK k → e (mapGetB e k d xs) (mapGetB e k d' ys) = true := by
  simp only [mapEqC, Bool.and_eq_true, Bool.or_eq_true, sameEntriesB_iff, coverB_iff]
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
      · have nx : ∀ x v, MapEntry.MapEntry x v ∈ xs → e x k = false := fun x v hm => by
          cases hb : e x k
          · rfl
          · exact absurd ⟨x, v, hm, hb⟩ hx
        have ny : ∀ y v, MapEntry.MapEntry y v ∈ ys → e y k = false := fun y v hm => by
          cases hb : e y k
          · rfl
          · exact absurd ⟨y, v, hm, hb⟩ hy
        rw [mapGetB_none nx, mapGetB_none ny]
        rcases hdd with hdd | ⟨n, hn, hle⟩
        · exact hdd
        · exfalso
          have ka := keys_in (mapIn_append hxs hys)
          have hL := hB n hn (reps e [] (map_keys (xs ++ ys)) ++ [k])
            (fun x hx => (List.mem_append.1 hx).elim (fun h => ka x (mem_reps h))
              (fun h => by rw [List.mem_singleton.1 h]; exact hk))
            (List.pairwise_append.2 ⟨reps_distinct.2, List.pairwise_singleton _ _,
              fun a ha b hb => by
                rw [List.mem_singleton.1 hb]
                obtain ⟨v, hv⟩ := mem_map_keys.1 (mem_reps ha)
                exact (List.mem_append.1 hv).elim (nx a v) (ny a v)⟩)
          rw [List.length_append, List.length_singleton, Int.natCast_add] at hL
          unfold countB at hle
          omega
  · rintro ⟨hdd, hk⟩
    exact ⟨hdd, fun k w hm => hk k (hxs k w hm).1, fun k w hm => hk k (hys k w hm).1⟩

theorem mapEqC_refl (hV : EquivOn CV e) {N : Option Int} {xs : List MapEntry}
    {d : Value} (hxs : MapIn CK CV xs) (hd : CV d) : mapEqC e N xs d xs d = true := by
  simp only [mapEqC, hV.refl d hd, Bool.true_or, Bool.true_and, Bool.and_eq_true, sameEntriesB_iff]
  exact ⟨fun k _ _ => hV.refl _ (mapGetB_in hd hxs), fun k _ _ => hV.refl _ (mapGetB_in hd hxs)⟩

/-- The keys of a map that the other gives its default at are equal to keys of a third, when the
defaults of the second and third maps differ and the first gives equal values to both. -/
theorem keys_in_of (hK : EquivOn CK e) (hV : EquivOn CV e) {xs ys zs : List MapEntry}
    {d d' d'' : Value} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys) (hzs : MapIn CK CV zs)
    (hd : CV d) (hd' : CV d') (hd'' : CV d'') (hne : e d' d'' = false)
    (h1 : ∀ k, CK k → e (mapGetB e k d xs) (mapGetB e k d' ys) = true)
    (h2 : ∀ k, CK k → e (mapGetB e k d xs) (mapGetB e k d'' zs) = true) {x : Value}
    (hx : CK x) :
    ∃ y, ((∃ v, MapEntry.MapEntry y v ∈ ys) ∨ (∃ v, MapEntry.MapEntry y v ∈ zs)) ∧
      e x y = true := by
  by_cases hy : ∃ y v, MapEntry.MapEntry y v ∈ ys ∧ e y x = true
  · obtain ⟨y, v, hm, hyx⟩ := hy
    exact ⟨y, .inl ⟨v, hm⟩, by rw [hK.symm x y hx (hys y v hm).1]; exact hyx⟩
  · by_cases hz : ∃ y v, MapEntry.MapEntry y v ∈ zs ∧ e y x = true
    · obtain ⟨y, v, hm, hyx⟩ := hz
      exact ⟨y, .inr ⟨v, hm⟩, by rw [hK.symm x y hx (hzs y v hm).1]; exact hyx⟩
    · exfalso
      have g1 : mapGetB e x d' ys = d' := mapGetB_none fun y v hm => by
        cases hb : e y x
        · rfl
        · exact absurd ⟨y, v, hm, hb⟩ hy
      have g2 : mapGetB e x d'' zs = d'' := mapGetB_none fun y v hm => by
        cases hb : e y x
        · rfl
        · exact absurd ⟨y, v, hm, hb⟩ hz
      have a1 := h1 x hx
      have a2 := h2 x hx
      rw [g1] at a1
      rw [g2] at a2
      have := hV.eucl _ _ _ (mapGetB_in hd hxs) hd' hd'' a1
      rw [a2, hne] at this; cases this

theorem mapEqC_symm (hK : EquivOn CK e) (hV : EquivOn CV e) {N : Option Int} (hB : Bound CK e N)
    {xs ys : List MapEntry} {d d' : Value} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys)
    (hd : CV d) (hd' : CV d') :
    mapEqC e N xs d ys d' = mapEqC e N ys d' xs d := by
  have sw : ∀ {us vs : List MapEntry}, MapIn CK CV us → MapIn CK CV vs → Cov e N us vs →
      Cov e N vs us := fun hu hv =>
    cov_mono hK hu hv hv hu fun x hx => ⟨x, hx.symm, hK.refl x (hx.elim
      (fun ⟨w, hw⟩ => (hu x w hw).1) (fun ⟨w, hw⟩ => (hv x w hw).1))⟩
  rw [Bool.eq_iff_iff, mapEqC_iff hK hB hxs hys, mapEqC_iff hK hB hys hxs,
    hV.symm d d' hd hd']
  refine and_congr (or_congr Iff.rfl ⟨sw hxs hys, sw hys hxs⟩)
    (forall_congr' fun k => imp_congr_right fun _ => ?_)
  rw [hV.symm _ _ (mapGetB_in hd hxs) (mapGetB_in hd' hys)]

theorem mapEqC_eucl (hK : EquivOn CK e) (hV : EquivOn CV e) {N : Option Int} (hB : Bound CK e N)
    {xs ys zs : List MapEntry} {d d' d'' : Value} (hxs : MapIn CK CV xs) (hys : MapIn CK CV ys)
    (hzs : MapIn CK CV zs) (hd : CV d)
    (hd' : CV d') (hd'' : CV d'') (hxy : mapEqC e N xs d ys d' = true) :
    mapEqC e N xs d zs d'' = mapEqC e N ys d' zs d'' := by
  obtain ⟨hdd, hk⟩ := (mapEqC_iff hK hB hxs hys).1 hxy
  have gx : ∀ k, CK k → CV (mapGetB e k d xs) := fun _ _ => mapGetB_in hd hxs
  have gy : ∀ k, CK k → CV (mapGetB e k d' ys) := fun _ _ => mapGetB_in hd' hys
  have gz : ∀ k, CK k → CV (mapGetB e k d'' zs) := fun _ _ => mapGetB_in hd'' hzs
  have pt : ∀ k, CK k → e (mapGetB e k d xs) (mapGetB e k d'' zs) =
      e (mapGetB e k d' ys) (mapGetB e k d'' zs) := fun k hc =>
    hV.eucl _ _ _ (gx k hc) (gy k hc) (gz k hc) (hk k hc)
  have kx : ∀ {x}, (∃ v, MapEntry.MapEntry x v ∈ xs) → CK x := fun ⟨v, hv⟩ => (hxs _ v hv).1
  have ky : ∀ {x}, (∃ v, MapEntry.MapEntry x v ∈ ys) → CK x := fun ⟨v, hv⟩ => (hys _ v hv).1
  have kz : ∀ {x}, (∃ v, MapEntry.MapEntry x v ∈ zs) → CK x := fun ⟨v, hv⟩ => (hzs _ v hv).1
  have selfZ : ∀ {x}, (∃ v, MapEntry.MapEntry x v ∈ zs) → ∀ (us : List MapEntry),
      ∃ y, ((∃ v, MapEntry.MapEntry y v ∈ us) ∨ (∃ v, MapEntry.MapEntry y v ∈ zs)) ∧
        e x y = true := fun hx _ => ⟨_, .inr hx, hK.refl _ (kz hx)⟩
  rw [Bool.eq_iff_iff, mapEqC_iff hK hB hxs hzs, mapEqC_iff hK hB hys hzs]
  have hpt : (∀ k, CK k → e (mapGetB e k d xs) (mapGetB e k d'' zs) = true) ↔
      (∀ k, CK k → e (mapGetB e k d' ys) (mapGetB e k d'' zs) = true) :=
    forall_congr' fun k => imp_congr_right fun hc => by rw [pt k hc]
  constructor
  · rintro ⟨h13, p13⟩
    refine ⟨?_, hpt.1 p13⟩
    cases h23 : e d' d''
    · right
      -- each key of `xs` is equal to a key of `ys` or `zs`
      have sx : ∀ {x}, (∃ v, MapEntry.MapEntry x v ∈ xs) → ∃ y,
          ((∃ v, MapEntry.MapEntry y v ∈ ys) ∨ (∃ v, MapEntry.MapEntry y v ∈ zs)) ∧
            e x y = true := fun hx =>
        keys_in_of hK hV hxs hys hzs hd hd' hd'' h23 hk p13 (kx hx)
      have hdd' : e d d' = true → e d d'' = false := fun h => by
        rw [hV.eucl d d' d'' hd hd' hd'' h, h23]
      rcases hdd with h12 | c12
      · rcases h13 with h13 | c13
        · rw [hdd' h12] at h13; cases h13
        · refine cov_mono hK hxs hzs hys hzs (fun x hx => hx.elim sx
            (fun h => selfZ h ys)) c13
      · refine cov_mono hK hxs hys hys hzs (fun x hx => hx.elim sx
          (fun h => ⟨x, .inl h, hK.refl x (ky h)⟩)) c12
    · exact .inl rfl
  · rintro ⟨h23, p23⟩
    have p13 := hpt.2 p23
    refine ⟨?_, p13⟩
    cases h13 : e d d''
    · right
      have hk' : ∀ k, CK k → e (mapGetB e k d' ys) (mapGetB e k d xs) = true := fun k hc => by
        rw [hV.symm _ _ (gy k hc) (gx k hc)]; exact hk k hc
      have sy : ∀ {x}, (∃ v, MapEntry.MapEntry x v ∈ ys) → ∃ y,
          ((∃ v, MapEntry.MapEntry y v ∈ xs) ∨ (∃ v, MapEntry.MapEntry y v ∈ zs)) ∧
            e x y = true := fun hx =>
        keys_in_of hK hV hys hxs hzs hd' hd hd'' h13 hk' p23 (ky hx)
      rcases hdd with h12 | c12
      · rcases h23 with h23 | c23
        · rw [hV.eucl d d' d'' hd hd' hd'' h12, h23] at h13; cases h13
        · exact cov_mono hK hys hzs hxs hzs (fun x hx => hx.elim sy
            (fun h => selfZ h xs)) c23
      · exact cov_mono hK hxs hys hxs hzs (fun x hx => hx.elim
          (fun h => ⟨x, .inl h, hK.refl x (kx h)⟩) sy) c12
    · exact .inl rfl

end MapCount

end Inox.Quotient
