/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.ValueEq
public import Inox.SetOps
import all Inox.Semantics

@[expose] public section

/-!
# The operations on sets, bags and maps, of an equivalence of their elements

Where the comparisons of the elements of some collections have results `e` with enough fuel
(`Cmp`), and `e` is an equivalence, the operations on sets, bags and maps have results too, which
`insB` to `takeB` give (`ev_set_insert` to `ev_map_take`). What such a result holds, as `memB`,
`bagGetB` and `mapGetB` read it, is a function of what the operands hold (`memB_insB` to
`mapGetB_takeB`): the operations have equal results on equal sets, bags of positive
multiplicities, and maps, in whatever order these list their elements.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The comparisons of the values of `C` have the results `e` with enough fuel, an
equivalence. -/
structure Cmp (O : Oracle) (P : Program) (C : Value → Prop) (e : Value → Value → Bool) : Prop where
  ev : ∀ a b, C a → C b → Ev (fun n => O.value_eq P n a b) (e a b)
  equiv : EquivOn C e

section Pure
variable (e : Value → Value → Bool)

/-- The result of `set_insert`. -/
def insB (xs : List Value) (v : Value) : List Value :=
  if contains_function v then v :: xs else if memB e (without_functions xs) v then xs else v :: xs

/-- The result of `set_insert_all`. -/
def insAllB (xs : List Value) : List Value → List Value
  | [] => xs
  | v :: vs => insAllB (insB e xs v) vs

/-- The result of `set_filter`. -/
def filterB (ys : List Value) (keep : Bool) : List Value → List Value
  | [] => []
  | x :: xs => if memB e ys x = keep then x :: filterB ys keep xs else filterB ys keep xs

/-- The result of `bag_remove`. -/
def bagRemB (v : Value) : List BagEntry → List BagEntry
  | [] => []
  | .BagEntry x n :: rest => if e x v then rest else .BagEntry x n :: bagRemB v rest

/-- The result of `bag_set`. -/
def bagSetB (xs : List BagEntry) (v : Value) (n : Int) : List BagEntry :=
  if 0 < n then .BagEntry v n :: bagRemB e v xs else bagRemB e v xs

/-- The result of `bag_merge`. -/
def bagMergeB (op : BagOp) (ys : List BagEntry) : List BagEntry → List BagEntry → List BagEntry
  | acc, [] => acc
  | acc, .BagEntry x n :: rest =>
    bagMergeB op ys (bagSetB e acc x (bag_combine op n (bagGetB e x ys))) rest

/-- The result of `bag_add_all`. -/
def bagAddB : List BagEntry → List BagEntry → List BagEntry
  | acc, [] => acc
  | acc, .BagEntry x n :: rest => bagAddB (bagSetB e acc x (bagGetB e x acc + n)) rest

/-- The result of `map_remove`. -/
def mapRemB (k : Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry x v :: rest => if e x k then rest else .MapEntry x v :: mapRemB k rest

/-- The result of `map_put`. -/
def mapPutB (xs : List MapEntry) (k v : Value) : List MapEntry := .MapEntry k v :: mapRemB e k xs

/-- The result of `map_without`. -/
def withoutB (ks : List Value) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: rest =>
    if memB e ks k then withoutB ks rest else .MapEntry k v :: withoutB ks rest

/-- The result of `map_take`. -/
def takeB (xs : List MapEntry) (d : Value) : List MapEntry → List Value → List MapEntry
  | acc, [] => acc
  | acc, k :: ks => takeB xs d (mapPutB e acc k (mapGetB e k d xs)) ks

end Pure

/-! ## The operations have these results -/

section Ev
variable {O : Oracle} {P : Program} {C : Value → Prop} {e : Value → Value → Bool}

theorem insB_in {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, C x) (hv : C v) :
    ∀ x ∈ insB e xs v, C x := by
  unfold insB
  repeat' split
  all_goals first | exact hx | exact List.forall_mem_cons.2 ⟨hv, hx⟩

theorem insAllB_in : ∀ {vs xs : List Value}, (∀ x ∈ xs, C x) → (∀ v ∈ vs, C v) →
    ∀ x ∈ insAllB e xs vs, C x
  | [], _, hx, _ => hx
  | v :: vs, _, hx, hv =>
    insAllB_in (vs := vs) (insB_in hx (hv v List.mem_cons_self))
      fun w hw => hv w (List.mem_cons_of_mem _ hw)

theorem filterB_in {ys : List Value} {keep : Bool} : ∀ {xs : List Value}, (∀ x ∈ xs, C x) →
    ∀ x ∈ filterB e ys keep xs, C x
  | [], hx => hx
  | x :: xs, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    rw [filterB]
    split
    · exact List.forall_mem_cons.2 ⟨h1, filterB_in h2⟩
    · exact filterB_in h2

theorem bagRemB_sub {v : Value} : ∀ {xs : List BagEntry}, ∀ b ∈ bagRemB e v xs, b ∈ xs
  | [], _, h => h
  | .BagEntry x n :: rest, b, h => by
    rw [bagRemB] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (bagRemB_sub b h)

theorem bagSetB_in {xs : List BagEntry} {v : Value} {n : Int} (hx : BagIn C xs) (hv : C v) :
    BagIn C (bagSetB e xs v n) := by
  intro x k h
  rw [bagSetB] at h
  split at h
  · rcases List.mem_cons.1 h with h | h
    · cases h; exact hv
    · exact hx x k (bagRemB_sub _ h)
  · exact hx x k (bagRemB_sub _ h)

theorem mapRemB_sub {k : Value} : ∀ {xs : List MapEntry}, ∀ b ∈ mapRemB e k xs, b ∈ xs
  | [], _, h => h
  | .MapEntry x n :: rest, b, h => by
    rw [mapRemB] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mapRemB_sub b h)

variable {CV : Value → Prop}

theorem mapPutB_in {xs : List MapEntry} {k v : Value} (hx : MapIn C CV xs) (hk : C k)
    (hv : CV v) : MapIn C CV (mapPutB e xs k v) := by
  intro x w h
  rcases List.mem_cons.1 h with h | h
  · cases h; exact ⟨hk, hv⟩
  · exact hx x w (mapRemB_sub _ h)

theorem withoutB_sub {ks : List Value} : ∀ {xs : List MapEntry}, ∀ b ∈ withoutB e ks xs, b ∈ xs
  | [], _, h => h
  | .MapEntry x n :: rest, b, h => by
    rw [withoutB] at h
    split at h
    · exact List.mem_cons_of_mem _ (withoutB_sub b h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (withoutB_sub b h)

theorem takeB_in {xs : List MapEntry} {d : Value} (hx : MapIn C CV xs) (hd : CV d) :
    ∀ {ks : List Value} {acc : List MapEntry}, MapIn C CV acc → (∀ k ∈ ks, C k) →
      MapIn C CV (takeB e xs d acc ks)
  | [], _, ha, _ => ha
  | k :: ks, _, ha, hk =>
    takeB_in hx hd (ks := ks) (mapPutB_in ha (hk k List.mem_cons_self) (mapGetB_in hd hx))
      fun k h => hk k (List.mem_cons_of_mem _ h)

variable (hO : O.SoundRest) (h : Cmp O P C e)
include hO h

theorem ev_contains {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, C x) (hv : C v) :
    Ev (fun n => O.set_contains P n xs v) (memB e xs v) :=
  ev_set_contains hO e fun x hm => h.ev x v (hx x hm) hv

theorem ev_bagGet {xs : List BagEntry} {v : Value} (hx : BagIn C xs) (hv : C v) :
    Ev (fun n => O.bag_get P n xs v) (bagGetB e v xs) :=
  ev_bag_get hO e fun x n hm => h.ev x v (hx x n hm) hv

theorem ev_mapGet {xs : List MapEntry} {k d : Value} (hx : MapIn C CV xs) (hk : C k) :
    Ev (fun n => O.map_get P n xs k d) (mapGetB e k d xs) :=
  ev_map_get hO e fun x n hm => h.ev x k (hx x n hm).1 hk

theorem ev_set_insert {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, C x) (hv : C v) :
    Ev (fun n => set_insert O P n xs v) (insB e xs v) := by
  obtain ⟨N, hN⟩ := ev_contains hO h (fun x hm => hx x (mem_without_functions.1 hm).1) hv
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  dsimp only at h1 ⊢
  rw [set_insert, h1, insB]
  repeat' split
  all_goals simp_all

theorem ev_set_insert_all : ∀ {vs xs : List Value}, (∀ x ∈ xs, C x) → (∀ v ∈ vs, C v) →
    Ev (fun n => set_insert_all O P n xs vs) (insAllB e xs vs)
  | [], _, _, _ => ev_const fun m => by rw [set_insert_all]; rfl
  | v :: vs, xs, hx, hv => by
    have hv1 := hv v List.mem_cons_self
    obtain ⟨N, hN⟩ := (ev_set_insert hO h hx hv1).and
      (ev_set_insert_all (vs := vs) (insB_in (e := e) hx hv1)
        fun w hw => hv w (List.mem_cons_of_mem _ hw))
    refine ⟨N, fun m hm => ?_⟩
    dsimp only
    rw [set_insert_all, (hN m hm).1, insAllB]
    exact (hN m hm).2

theorem ev_set_filter {ys : List Value} {keep : Bool} (hy : ∀ y ∈ ys, C y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, C x) →
      Ev (fun n => set_filter O P n xs ys keep) (filterB e ys keep xs)
  | [], _ => ev_const fun m => by rw [set_filter]; rfl
  | x :: xs, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    obtain ⟨N, hN⟩ := (ev_contains hO h hy h1).and (ev_set_filter hy h2)
    refine ⟨N, fun m hm => ?_⟩
    dsimp only
    rw [set_filter, (hN m hm).1]
    dsimp only
    rw [(hN m hm).2, filterB]
    dsimp only
    split <;> rfl

omit hO in
theorem ev_bag_remove {v : Value} (hv : C v) : ∀ {xs : List BagEntry}, BagIn C xs →
    Ev (fun n => bag_remove O P n xs v) (bagRemB e v xs)
  | [], _ => ev_const fun m => by rw [bag_remove]; rfl
  | .BagEntry x n :: xs, hx => by
    obtain ⟨N, hN⟩ := (h.ev x v (hx x n List.mem_cons_self) hv).and
      (ev_bag_remove hv (xs := xs) fun y k hy => hx y k (List.mem_cons_of_mem _ hy))
    refine ⟨N, fun m hm => ?_⟩
    dsimp only
    rw [bag_remove, (hN m hm).1]
    dsimp only
    rw [(hN m hm).2, bagRemB]
    split <;> rfl

omit hO in
theorem ev_bag_set {xs : List BagEntry} {v : Value} {k : Int} (hx : BagIn C xs) (hv : C v) :
    Ev (fun n => bag_set O P n xs v k) (bagSetB e xs v k) := by
  obtain ⟨N, hN⟩ := ev_bag_remove h hv hx
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  dsimp only at h1 ⊢
  rw [bag_set, h1, bagSetB]
  dsimp only
  split <;> rfl

theorem ev_bag_merge {op : BagOp} {ys : List BagEntry} (hy : BagIn C ys) :
    ∀ {xs acc : List BagEntry}, BagIn C acc → BagIn C xs →
      Ev (fun n => bag_merge O P n op acc xs ys) (bagMergeB e op ys acc xs)
  | [], _, _, _ => ev_const fun m => by rw [bag_merge, bagMergeB]
  | .BagEntry x n :: xs, acc, ha, hx => by
    have hx1 := hx x n List.mem_cons_self
    obtain ⟨N, hN⟩ := ((ev_bagGet hO h hy hx1).and (ev_bag_set h
      (k := bag_combine op n (bagGetB e x ys)) ha hx1))
    obtain ⟨N', hN'⟩ := ev_bag_merge (op := op) hy (xs := xs)
      (bagSetB_in (e := e) (n := bag_combine op n (bagGetB e x ys)) ha hx1)
      fun y k hy => hx y k (List.mem_cons_of_mem _ hy)
    refine ⟨max N N', fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
    have e3 := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
    dsimp only at e3 ⊢
    rw [bag_merge, e1]
    dsimp only
    rw [e2, bagMergeB]
    exact e3

theorem ev_bag_add_all : ∀ {xs acc : List BagEntry}, BagIn C acc → BagIn C xs →
      Ev (fun n => bag_add_all O P n acc xs) (bagAddB e acc xs)
  | [], _, _, _ => ev_const fun m => by rw [bag_add_all, bagAddB]
  | .BagEntry x n :: xs, acc, ha, hx => by
    have hx1 := hx x n List.mem_cons_self
    obtain ⟨N, hN⟩ := ((ev_bagGet hO h ha hx1).and (ev_bag_set h
      (k := bagGetB e x acc + n) ha hx1))
    obtain ⟨N', hN'⟩ := ev_bag_add_all (xs := xs)
      (bagSetB_in (e := e) (n := bagGetB e x acc + n) ha hx1)
      fun y k hy => hx y k (List.mem_cons_of_mem _ hy)
    refine ⟨max N N', fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
    have e3 := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
    dsimp only at e3 ⊢
    rw [bag_add_all, e1]
    dsimp only
    rw [e2, bagAddB]
    exact e3

omit hO in
theorem ev_map_remove {k : Value} (hk : C k) : ∀ {xs : List MapEntry}, MapIn C CV xs →
    Ev (fun n => map_remove O P n xs k) (mapRemB e k xs)
  | [], _ => ev_const fun m => by rw [map_remove]; rfl
  | .MapEntry x v :: xs, hx => by
    obtain ⟨N, hN⟩ := (h.ev x k (hx x v List.mem_cons_self).1 hk).and
      (ev_map_remove hk (xs := xs) fun y w hy => hx y w (List.mem_cons_of_mem _ hy))
    refine ⟨N, fun m hm => ?_⟩
    dsimp only
    rw [map_remove, (hN m hm).1]
    dsimp only
    rw [(hN m hm).2, mapRemB]
    split <;> rfl

omit hO in
theorem ev_map_put {xs : List MapEntry} {k v : Value} (hx : MapIn C CV xs) (hk : C k) :
    Ev (fun n => map_put O P n xs k v) (mapPutB e xs k v) := by
  obtain ⟨N, hN⟩ := ev_map_remove h hk hx
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  dsimp only at h1 ⊢
  rw [map_put, h1, mapPutB]

theorem ev_map_without {ks : List Value} (hk : ∀ k ∈ ks, C k) : ∀ {xs : List MapEntry},
    MapIn C CV xs → Ev (fun n => map_without O P n xs ks) (withoutB e ks xs)
  | [], _ => ev_const fun m => by rw [map_without]; rfl
  | .MapEntry x v :: xs, hx => by
    obtain ⟨N, hN⟩ := (ev_contains hO h hk (hx x v List.mem_cons_self).1).and
      (ev_map_without hk (xs := xs) fun y w hy => hx y w (List.mem_cons_of_mem _ hy))
    refine ⟨N, fun m hm => ?_⟩
    dsimp only
    rw [map_without, (hN m hm).1]
    dsimp only
    rw [(hN m hm).2, withoutB]
    dsimp only
    split <;> rfl

theorem ev_map_take {xs : List MapEntry} {d : Value} (hx : MapIn C CV xs) (hd : CV d) :
    ∀ {ks : List Value} {acc : List MapEntry}, MapIn C CV acc → (∀ k ∈ ks, C k) →
      Ev (fun n => map_take O P n acc ks xs d) (takeB e xs d acc ks)
  | [], _, _, _ => ev_const fun m => by rw [map_take, takeB]
  | k :: ks, acc, ha, hk => by
    have hk1 := hk k List.mem_cons_self
    obtain ⟨N, hN⟩ := (ev_mapGet hO h (d := d) hx hk1).and
      (ev_map_put h (v := mapGetB e k d xs) ha hk1)
    obtain ⟨N', hN'⟩ := ev_map_take hx hd (ks := ks)
      (mapPutB_in (e := e) ha hk1 (mapGetB_in hd hx)) fun y hy => hk y (List.mem_cons_of_mem _ hy)
    refine ⟨max N N', fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
    have e3 := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
    dsimp only at e3 ⊢
    rw [map_take, e1]
    dsimp only
    rw [e2, takeB]
    exact e3

end Ev

/-! ## What the results hold -/

section Contents
variable {C CV : Value → Prop} {e : Value → Value → Bool} (h : EquivOn C e)
include h

theorem memB_insB {xs : List Value} {v w : Value} (hx : ∀ x ∈ xs, C x) (hv : C v) (hw : C w) :
    memB e (insB e xs v) w = (e v w || memB e xs w) := by
  unfold insB
  repeat' split
  · simp [memB]
  · rename_i hm
    cases hvw : e v w
    · simp
    · obtain ⟨x, hx1, hxv⟩ := List.any_eq_true.1 hm
      have : memB e xs v = true := List.any_eq_true.2 ⟨x, (mem_without_functions.1 hx1).1, hxv⟩
      rw [← memB_congr h hx hv hw hvw, this]; rfl
  · simp [memB]

theorem memB_insAllB {w : Value} (hw : C w) : ∀ {vs xs : List Value}, (∀ x ∈ xs, C x) →
    (∀ v ∈ vs, C v) → memB e (insAllB e xs vs) w = (memB e vs w || memB e xs w)
  | [], xs, _, _ => by simp [insAllB, memB]
  | v :: vs, xs, hx, hv => by
    have hv1 := hv v List.mem_cons_self
    rw [insAllB, memB_insAllB hw (insB_in hx hv1) fun w hw => hv w (List.mem_cons_of_mem _ hw),
      memB_insB h hx hv1 hw]
    simp only [memB, List.any_cons]
    cases e v w <;> simp

theorem memB_filterB {ys : List Value} {keep : Bool} {w : Value} (hy : ∀ y ∈ ys, C y)
    (hw : C w) : ∀ {xs : List Value}, (∀ x ∈ xs, C x) →
      memB e (filterB e ys keep xs) w = (memB e xs w && decide (memB e ys w = keep))
  | [], _ => by simp [filterB, memB]
  | x :: xs, hx => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hx
    have ih := memB_filterB (keep := keep) hy hw h2
    have hc : e x w = true → memB e ys x = memB e ys w := memB_congr h hy h1 hw
    rw [filterB]
    have hcons : ∀ zs, memB e (x :: zs) w = (e x w || memB e zs w) := fun zs => by
      simp [memB]
    split
    · next hk =>
      rw [hcons, hcons, ih]
      cases hxw : e x w
      · simp
      · rw [← hc hxw]; simp [hk]
    · next hk =>
      rw [hcons, ih]
      cases hxw : e x w
      · simp
      · rw [← hc hxw]; simp [hk]

/-- The positive part of an integer: the multiplicity that a bag keeps. -/
def posI (n : Int) : Int := if 0 < n then n else 0

omit h in
theorem bagRemB_distinct {v : Value} : ∀ {xs : List BagEntry}, BagDistinct e xs →
    BagDistinct e (bagRemB e v xs)
  | [], hd => hd
  | .BagEntry x n :: rest, hd => by
    simp only [BagDistinct, bag_elems, List.pairwise_cons] at hd
    rw [bagRemB]
    split
    · exact hd.2
    · simp only [BagDistinct, bag_elems, List.pairwise_cons]
      refine ⟨fun a ha => ?_, bagRemB_distinct hd.2⟩
      obtain ⟨k, hk⟩ := mem_bag_elems' ha
      exact hd.1 a (mem_bag_elems (bagRemB_sub _ hk))

theorem bagGetB_bagRemB {v w : Value} (hv : C v) (hw : C w) : ∀ {xs : List BagEntry},
    BagIn C xs → BagDistinct e xs →
      bagGetB e w (bagRemB e v xs) = if e v w then 0 else bagGetB e w xs
  | [], _, _ => by simp [bagRemB, bagGetB]
  | .BagEntry x n :: rest, hx, hd => by
    have hx1 := hx x n List.mem_cons_self
    have hx2 : BagIn C rest := fun y k hy => hx y k (List.mem_cons_of_mem _ hy)
    simp only [BagDistinct, bag_elems, List.pairwise_cons] at hd
    have ih := bagGetB_bagRemB hv hw hx2 hd.2
    rw [bagRemB]
    split
    · next hxv =>
      have hc := h.eucl x v w hx1 hv hw hxv
      simp only [bagGetB]
      split
      · next hvw =>
        refine bagGetB_zero fun y k hy => ?_
        have hy1 := hx2 y k hy
        have hxy := hd.1 y (mem_bag_elems hy)
        have hxw := hc.trans hvw
        rw [h.symm y w hy1 hw, ← h.eucl x w y hx1 hw hy1 hxw]; exact hxy
      · next hvw => rw [hc]; simp [hvw]
    · next hxv =>
      simp only [bagGetB, ih]
      cases hvw : e v w
      · simp
      · have : e x w = false := by
          have := h.right hv hw hx1 hvw
          rw [← this]; simpa using hxv
        simp [this]

theorem bagGetB_bagSetB {v w : Value} {n : Int} (hv : C v) (hw : C w) {xs : List BagEntry}
    (hx : BagIn C xs) (hd : BagDistinct e xs) :
    bagGetB e w (bagSetB e xs v n) = if e v w then posI n else bagGetB e w xs := by
  have hr := bagGetB_bagRemB h hv hw hx hd
  rw [bagSetB, posI]
  split
  · simp only [bagGetB, hr]; split <;> simp_all
  · rw [hr]

theorem bagSetB_distinct {v : Value} {n : Int} (hv : C v) {xs : List BagEntry}
    (hx : BagIn C xs) (hd : BagDistinct e xs) : BagDistinct e (bagSetB e xs v n) := by
  have hr : BagDistinct e (bagRemB e v xs) := bagRemB_distinct hd
  rw [bagSetB]
  split
  · simp only [BagDistinct, bag_elems, List.pairwise_cons]
    refine ⟨fun a ha => ?_, hr⟩
    -- an element equal to `v` would be left once the first one is removed
    have key : ∀ {xs : List BagEntry}, BagIn C xs → BagDistinct e xs →
        ∀ a k, BagEntry.BagEntry a k ∈ bagRemB e v xs → e v a = false := by
      intro xs
      induction xs with
      | nil => intro _ _ a k hm; cases hm
      | cons b rest ih =>
        obtain ⟨x, n⟩ := b
        intro hx hd a k hm
        have hx1 := hx x n List.mem_cons_self
        have hx2 : BagIn C rest := fun y k hy => hx y k (List.mem_cons_of_mem _ hy)
        simp only [BagDistinct, bag_elems, List.pairwise_cons] at hd
        rw [bagRemB] at hm
        split at hm
        · next hxv =>
          rw [← h.eucl x v a hx1 hv (hx2 a k hm) hxv]
          exact hd.1 a (mem_bag_elems hm)
        · next hxv =>
          rcases List.mem_cons.1 hm with hm | hm
          · cases hm; rw [h.symm v _ hv hx1]; simpa using hxv
          · exact ih hx2 hd.2 a k hm
    obtain ⟨k, hk⟩ := mem_bag_elems' ha
    exact key hx hd a k hk
  · exact hr

/-- `w` is equal to an element of the bag. -/
def bagMemB (e : Value → Value → Bool) (xs : List BagEntry) (w : Value) : Bool :=
  memB e (bag_elems xs) w

omit h in
theorem bagMemB_false {xs : List BagEntry} {w : Value} (hm : bagMemB e xs w = false) :
    bagGetB e w xs = 0 := by
  refine bagGetB_zero fun x n hx => ?_
  simp only [bagMemB, memB, List.any_eq_false] at hm
  simpa using hm x (mem_bag_elems hx)

theorem bagMergeB_spec {op : BagOp} {ys : List BagEntry} (hy : BagIn C ys) :
    ∀ {xs acc : List BagEntry}, BagIn C acc → BagIn C xs → BagDistinct e acc → BagDistinct e xs →
      BagIn C (bagMergeB e op ys acc xs) ∧ BagDistinct e (bagMergeB e op ys acc xs) ∧
      ∀ w, C w → bagGetB e w (bagMergeB e op ys acc xs) =
        if bagMemB e xs w then posI (bag_combine op (bagGetB e w xs) (bagGetB e w ys))
        else bagGetB e w acc
  | [], acc, ha, _, hda, _ => by
    simp only [bagMergeB]
    exact ⟨ha, hda, fun w _ => by simp [bagMemB, memB, bag_elems]⟩
  | .BagEntry x n :: xs, acc, ha, hx, hda, hdx => by
    have hx1 := hx x n List.mem_cons_self
    have hx2 : BagIn C xs := fun y k hy => hx y k (List.mem_cons_of_mem _ hy)
    simp only [BagDistinct, bag_elems, List.pairwise_cons] at hdx
    obtain ⟨i1, i2, i3⟩ := bagMergeB_spec (op := op) hy
      (bagSetB_in (e := e) (n := bag_combine op n (bagGetB e x ys)) ha hx1) hx2
      (bagSetB_distinct h hx1 ha hda) hdx.2
    rw [bagMergeB]
    refine ⟨i1, i2, fun w hw => ?_⟩
    rw [i3 w hw, bagGetB_bagSetB h hx1 hw ha hda]
    have hm : bagMemB e (.BagEntry x n :: xs) w = (e x w || bagMemB e xs w) := by
      simp [bagMemB, bag_elems, memB]
    rw [hm]
    simp only [bagGetB]
    cases hxw : e x w
    · simp
    · have : bagMemB e xs w = false := by
        simp only [bagMemB, memB, List.any_eq_false]
        intro y hy'
        obtain ⟨k, hk⟩ := mem_bag_elems' hy'
        have hy1 := hx2 y k hk
        rw [h.symm y w hy1 hw, ← h.eucl x w y hx1 hw hy1 hxw]
        simpa using hdx.1 y hy'
      simp [this, bagGetB_congr h hx1 hw hxw hy]

theorem bagAddB_spec : ∀ {xs acc : List BagEntry}, BagIn C acc → BagIn C xs →
    BagDistinct e acc → BagDistinct e xs →
      BagIn C (bagAddB e acc xs) ∧ BagDistinct e (bagAddB e acc xs) ∧
      ∀ w, C w → bagGetB e w (bagAddB e acc xs) =
        if bagMemB e xs w then posI (bagGetB e w acc + bagGetB e w xs) else bagGetB e w acc
  | [], acc, ha, _, hda, _ => by
    simp only [bagAddB]
    exact ⟨ha, hda, fun w _ => by simp [bagMemB, memB, bag_elems]⟩
  | .BagEntry x n :: xs, acc, ha, hx, hda, hdx => by
    have hx1 := hx x n List.mem_cons_self
    have hx2 : BagIn C xs := fun y k hy => hx y k (List.mem_cons_of_mem _ hy)
    simp only [BagDistinct, bag_elems, List.pairwise_cons] at hdx
    obtain ⟨i1, i2, i3⟩ := bagAddB_spec
      (bagSetB_in (e := e) (n := bagGetB e x acc + n) ha hx1) hx2
      (bagSetB_distinct h hx1 ha hda) hdx.2
    rw [bagAddB]
    refine ⟨i1, i2, fun w hw => ?_⟩
    rw [i3 w hw, bagGetB_bagSetB h hx1 hw ha hda]
    have hm : bagMemB e (.BagEntry x n :: xs) w = (e x w || bagMemB e xs w) := by
      simp [bagMemB, bag_elems, memB]
    rw [hm]
    simp only [bagGetB]
    cases hxw : e x w
    · simp
    · have : bagMemB e xs w = false := by
        simp only [bagMemB, memB, List.any_eq_false]
        intro y hy'
        obtain ⟨k, hk⟩ := mem_bag_elems' hy'
        have hy1 := hx2 y k hk
        rw [h.symm y w hy1 hw, ← h.eucl x w y hx1 hw hy1 hxw]
        simpa using hdx.1 y hy'
      simp [this, bagGetB_congr h hx1 hw hxw ha]

omit h in
/-- The multiplicities of the entries are positive, as those of the bags of the semantics. -/
def BagPos (xs : List BagEntry) : Prop := ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n

omit h in
theorem bagGetB_nonneg {w : Value} : ∀ {xs : List BagEntry}, BagPos xs → 0 ≤ bagGetB e w xs
  | [], _ => Int.le_refl _
  | .BagEntry x n :: xs, hp => by
    simp only [bagGetB]
    split
    · exact Int.le_of_lt (hp x n List.mem_cons_self)
    · exact bagGetB_nonneg fun y k hy => hp y k (List.mem_cons_of_mem _ hy)

omit h in
theorem bagSetB_pos {xs : List BagEntry} {v : Value} {n : Int} (hp : BagPos xs) :
    BagPos (bagSetB e xs v n) := by
  intro x k hm
  rw [bagSetB] at hm
  split at hm
  · rcases List.mem_cons.1 hm with hm | hm
    · cases hm; assumption
    · exact hp x k (bagRemB_sub _ hm)
  · exact hp x k (bagRemB_sub _ hm)

omit h in
theorem bagMergeB_pos {op : BagOp} {ys : List BagEntry} : ∀ {xs acc : List BagEntry}, BagPos acc →
    BagPos (bagMergeB e op ys acc xs)
  | [], _, ha => by rw [bagMergeB]; exact ha
  | .BagEntry _ _ :: _, _, ha => by rw [bagMergeB]; exact bagMergeB_pos (bagSetB_pos ha)

omit h in
theorem bagAddB_pos : ∀ {xs acc : List BagEntry}, BagPos acc → BagPos (bagAddB e acc xs)
  | [], _, ha => by rw [bagAddB]; exact ha
  | .BagEntry _ _ :: _, _, ha => by rw [bagAddB]; exact bagAddB_pos (bagSetB_pos ha)

/-- The intersection and the difference of bags of positive multiplicities. -/
theorem bagGetB_merge {op : BagOp} (hop : op ≠ .UnionOp) {xs ys : List BagEntry}
    (hx : BagIn C xs) (hy : BagIn C ys) (hd : BagDistinct e xs) (py : BagPos ys)
    {w : Value} (hw : C w) : bagGetB e w (bagMergeB e op ys [] xs) =
      posI (bag_combine op (bagGetB e w xs) (bagGetB e w ys)) := by
  rw [(bagMergeB_spec h hy (acc := []) (fun _ _ h => by cases h) hx List.Pairwise.nil hd).2.2 w hw]
  split
  · rfl
  · next hm =>
    rw [bagMemB_false (xs := xs) (by simpa using hm)]
    have := bagGetB_nonneg (e := e) (w := w) py
    simp only [bagGetB, posI]
    cases op with
    | UnionOp => exact absurd rfl hop
    | IntersectionOp =>
      simp only [bag_combine, Semantics.min]
      repeat' split
      all_goals omega
    | DifferenceOp => simp only [bag_combine]; exact (ite_eq_right (by omega)).symm

/-- The union of bags of positive multiplicities. -/
theorem bagGetB_add {xs ys : List BagEntry} (hx : BagIn C xs) (hy : BagIn C ys)
    (hdx : BagDistinct e xs) (hdy : BagDistinct e ys) (px : BagPos xs)
    {w : Value} (hw : C w) : bagGetB e w (bagAddB e xs ys) =
      posI (bagGetB e w xs + bagGetB e w ys) := by
  rw [(bagAddB_spec h hx hy hdx hdy).2.2 w hw]
  split
  · rfl
  · next hm =>
    rw [bagMemB_false (xs := ys) (by simpa using hm)]
    have := bagGetB_nonneg (e := e) (w := w) px
    simp only [posI]; split <;> omega

theorem mapGetB_mapRemB {k w d : Value} (hk : C k) (hw : C w) (hkw : e k w = false) :
    ∀ {xs : List MapEntry}, MapIn C CV xs → mapGetB e w d (mapRemB e k xs) = mapGetB e w d xs
  | [], _ => rfl
  | .MapEntry x v :: rest, hx => by
    have hx1 := (hx x v List.mem_cons_self).1
    have ih := mapGetB_mapRemB (d := d) hk hw hkw (xs := rest)
      fun y u hy => hx y u (List.mem_cons_of_mem _ hy)
    rw [mapRemB]
    split
    · next hxk =>
      have := h.eucl x k w hx1 hk hw hxk
      simp [mapGetB, this, hkw]
    · simp only [mapGetB, ih]

theorem mapGetB_mapPutB {k w v d : Value} (hk : C k) (hw : C w) {xs : List MapEntry}
    (hx : MapIn C CV xs) :
    mapGetB e w d (mapPutB e xs k v) = if e k w then v else mapGetB e w d xs := by
  rw [mapPutB, mapGetB]
  split
  · rfl
  · next hkw => exact mapGetB_mapRemB h hk hw (by simpa using hkw) hx

theorem mapGetB_withoutB {ks : List Value} {w d : Value} (hk : ∀ k ∈ ks, C k) (hw : C w) :
    ∀ {xs : List MapEntry}, MapIn C CV xs →
      mapGetB e w d (withoutB e ks xs) = if memB e ks w then d else mapGetB e w d xs
  | [], _ => by simp [withoutB, mapGetB]
  | .MapEntry x v :: rest, hx => by
    have hx1 := (hx x v List.mem_cons_self).1
    have ih := mapGetB_withoutB (d := d) hk hw (xs := rest)
      fun y u hy => hx y u (List.mem_cons_of_mem _ hy)
    have hc : e x w = true → memB e ks x = memB e ks w := memB_congr h hk hx1 hw
    rw [withoutB]
    split
    · next hm =>
      rw [ih]
      simp only [mapGetB]
      cases hxw : e x w
      · simp
      · rw [← hc hxw, hm]; simp
    · next hm =>
      simp only [mapGetB, ih]
      cases hxw : e x w
      · simp
      · rw [← hc hxw]; simp [hm]

theorem mapGetB_takeB {xs : List MapEntry} {d d' w : Value} (hx : MapIn C CV xs) (hd : CV d)
    (hw : C w) : ∀ {ks : List Value} {acc : List MapEntry}, MapIn C CV acc → (∀ k ∈ ks, C k) →
      mapGetB e w d' (takeB e xs d acc ks) =
        if memB e ks w then mapGetB e w d xs else mapGetB e w d' acc
  | [], _, _, _ => by simp [takeB, memB]
  | k :: ks, acc, ha, hk => by
    have hk1 := hk k List.mem_cons_self
    rw [takeB, mapGetB_takeB hx hd hw (mapPutB_in ha hk1 (mapGetB_in hd hx))
      fun y hy => hk y (List.mem_cons_of_mem _ hy), mapGetB_mapPutB h hk1 hw ha]
    have : memB e (k :: ks) w = (e k w || memB e ks w) := by simp [memB]
    rw [this]
    cases hkw : e k w
    · simp
    · simp [mapGetB_congr h hk1 hw hkw hx]

end Contents

end Inox.Quotient
