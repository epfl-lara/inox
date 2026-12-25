/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MonoAll
import all Inox.Semantics

@[expose] public section


/-!
# The results that a computation has with enough fuel

`Ev f r` says that the computation `f`, a function of its fuel, gives `r` with any fuel from
some point on. Where `f` is monotone in its fuel, as the comparisons of values and the calls of
functions are under a sound oracle (`Inox/MonoAll.lean`), this is that some fuel gives `r`
(`ev_iff_mono`), and a result that `f` has is its only one (`Ev.unique`). The comparisons of
sets, bags, maps and lists of values are folds of the comparisons of their elements: given the
result of each comparison of elements, each of them has the result of the fold of these
(`ev_set_contains` to `ev_same_entries`), with the fuel of all of them.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- `f` gives `r` with any fuel from some point on. -/
def Ev {α : Type} (f : Int → Result α) (r : α) : Prop := ∃ N : Int, ∀ m, N ≤ m → f m = .Ok r

theorem Ev.unique {α : Type} {f : Int → Result α} {r r' : α} (h : Ev f r) (h' : Ev f r') :
    r = r' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  have e := hN (max N N') (Int.le_max_left _ _)
  rw [hN' (max N N') (Int.le_max_right _ _)] at e
  cases e; rfl

theorem Ev.at {α : Type} {f : Int → Result α} {r : α} (h : Ev f r) : ∃ n, f n = .Ok r :=
  let ⟨N, hN⟩ := h; ⟨N, hN N (Int.le_refl _)⟩

/-- A result that a computation monotone in its fuel has with some fuel, it has from then on. -/
theorem ev_of_mono {α : Type} {f : Int → Result α}
    (hm : ∀ n m, n ≤ m → Le (f n) (f m)) {r : α} {n : Int} (h : f n = .Ok r) : Ev f r :=
  ⟨n, fun m hm' => (hm n m hm').ok h⟩

theorem ev_iff_mono {α : Type} {f : Int → Result α}
    (hm : ∀ n m, n ≤ m → Le (f n) (f m)) {r : α} : Ev f r ↔ ∃ n, f n = .Ok r :=
  ⟨Ev.at, fun ⟨_, h⟩ => ev_of_mono hm h⟩

theorem Ev.and {α β : Type} {f : Int → Result α} {g : Int → Result β} {r : α} {s : β}
    (h : Ev f r) (h' : Ev g s) : ∃ N : Int, ∀ m, N ≤ m → f m = .Ok r ∧ g m = .Ok s := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  exact ⟨max N N', fun m hm => ⟨hN m (Int.le_trans (Int.le_max_left _ _) hm),
    hN' m (Int.le_trans (Int.le_max_right _ _) hm)⟩⟩

theorem Ev.of_eq {α : Type} {f g : Int → Result α} {r : α} (h : Ev f r)
    (e : ∃ N : Int, ∀ m, N ≤ m → f m = .Ok r → g m = .Ok r) : Ev g r := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := e
  exact ⟨max N N', fun m hm => hN' m (Int.le_trans (Int.le_max_right _ _) hm)
    (hN m (Int.le_trans (Int.le_max_left _ _) hm))⟩

theorem ev_const {α : Type} {f : Int → Result α} {r : α} (h : ∀ m, f m = .Ok r) : Ev f r :=
  ⟨0, fun m _ => h m⟩

/-- `f` has a result for each element of a list from some fuel on: from some fuel on, it has
them all. -/
theorem ev_all {β α : Type} (F : β → Int → Result α) (R : β → α) :
    ∀ xs : List β, (∀ x ∈ xs, Ev (F x) (R x)) → ∃ N : Int, ∀ m, N ≤ m → ∀ x ∈ xs, F x m = .Ok (R x)
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨N, hN⟩ := h x List.mem_cons_self
    obtain ⟨N', hN'⟩ := ev_all F R xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨max N N', fun m hm y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hN m (Int.le_trans (Int.le_max_left _ _) hm)
    · exact hN' m (Int.le_trans (Int.le_max_right _ _) hm) y hy

/-! The folds of the comparisons of elements, given a Boolean `e` that compares two values. -/

section Folds
variable (e : Value → Value → Bool)

/-- The multiplicity of `v` in the entries of a bag: that of the first equal element. -/
def bagGetB (v : Value) : List BagEntry → Int
  | [] => 0
  | .BagEntry x n :: rest => if e x v then n else bagGetB v rest

/-- Each entry of `xs` has its multiplicity in `ys`. -/
def subBagB (ys : List BagEntry) : List BagEntry → Bool
  | [] => true
  | .BagEntry x n :: rest => decide (n = bagGetB e x ys) && subBagB ys rest

/-- The value of the first entry of `xs` whose key is equal to `k`, or `d`. -/
def mapGetB (k d : Value) : List MapEntry → Value
  | [] => d
  | .MapEntry x v :: rest => if e x k then v else mapGetB k d rest

/-- The maps of entries `xs` and `ys`, of defaults `d` and `d'`, have equal values at each key of
`ks`. -/
def sameEntriesB (xs : List MapEntry) (d : Value) (ys : List MapEntry) (d' : Value) :
    List MapEntry → Bool
  | [] => true
  | .MapEntry k _ :: rest =>
    e (mapGetB e k d xs) (mapGetB e k d' ys) && sameEntriesB xs d ys d' rest

end Folds

section Oracle
variable {O : Oracle} {P : Program} (hO : O.SoundRest) (e : Value → Value → Bool)
include hO

theorem ev_values_eq : ∀ {xs ys : List Value}, xs.length = ys.length →
    (∀ p ∈ xs.zip ys, Ev (fun n => O.value_eq P n p.1 p.2) (e p.1 p.2)) →
    Ev (fun n => O.values_eq P n xs ys) ((xs.zip ys).all fun p => e p.1 p.2)
  | [], [], _, _ => ev_const fun m => by rw [hO.values_eq]; rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, hl, h => by
    have h1 := h (x, y) List.mem_cons_self
    have h2 := ev_values_eq (xs := xs) (ys := ys) (by simpa using hl)
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    dsimp only; rw [hO.values_eq]
    simp only [List.zip_cons_cons, List.all_cons]
    simp only at e1
    rw [e1]
    cases hb : e x y
    · simp
    · simpa using e2

theorem ev_set_contains {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, Ev (fun n => O.value_eq P n x v) (e x v)) →
    Ev (fun n => O.set_contains P n xs v) (xs.any fun x => e x v)
  | [], _ => ev_const fun m => by rw [hO.set_contains]; rfl
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := ev_set_contains (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    dsimp only; rw [hO.set_contains]
    simp only [List.any_cons]
    rw [e1]
    cases hb : e x v
    · simpa using e2
    · simp

theorem ev_subset {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, Ev (fun n => O.value_eq P n y x) (e y x)) →
    Ev (fun n => O.subset P n xs ys) (xs.all fun x => ys.any fun y => e y x)
  | [], _ => ev_const fun m => by rw [hO.subset]; rfl
  | x :: xs, h => by
    have h1 := ev_set_contains hO e (v := x) (xs := ys) fun y hy => h x List.mem_cons_self y hy
    have h2 := ev_subset (xs := xs) fun x' hx y hy => h x' (List.mem_cons_of_mem _ hx) y hy
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    dsimp only; rw [hO.subset]
    simp only [List.all_cons]
    rw [e1]
    cases hb : ys.any fun y => e y x
    · simp
    · simpa using e2

theorem ev_bag_get {v : Value} : ∀ {xs : List BagEntry},
    (∀ x n, BagEntry.BagEntry x n ∈ xs → Ev (fun f => O.value_eq P f x v) (e x v)) →
    Ev (fun f => O.bag_get P f xs v) (bagGetB e v xs)
  | [], _ => ev_const fun m => by rw [hO.bag_get]; rfl
  | .BagEntry x n :: xs, h => by
    have h1 := h x n List.mem_cons_self
    have h2 := ev_bag_get (xs := xs) fun y k hy => h y k (List.mem_cons_of_mem _ hy)
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    dsimp only; rw [hO.bag_get]
    simp only [bagGetB]
    rw [e1]
    cases hb : e x v
    · simpa using e2
    · simp

theorem ev_sub_bag {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x n, BagEntry.BagEntry x n ∈ xs → ∀ y k, BagEntry.BagEntry y k ∈ ys →
      Ev (fun f => O.value_eq P f y x) (e y x)) →
    Ev (fun f => O.sub_bag P f xs ys) (subBagB e ys xs)
  | [], _ => ev_const fun m => by rw [hO.sub_bag]; rfl
  | .BagEntry x n :: xs, h => by
    have h1 := ev_bag_get hO e (v := x) (xs := ys) fun y k hy => h x n List.mem_cons_self y k hy
    have h2 := ev_sub_bag (xs := xs) fun x' n' hx y k hy => h x' n' (List.mem_cons_of_mem _ hx) y k hy
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    dsimp only; rw [hO.sub_bag]
    simp only [subBagB]
    rw [e1]
    by_cases hb : n = bagGetB e x ys
    · simpa [hb] using e2
    · simp [hb]

theorem ev_map_get {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → Ev (fun f => O.value_eq P f x k) (e x k)) →
    Ev (fun f => O.map_get P f xs k d) (mapGetB e k d xs)
  | [], _ => ev_const fun m => by rw [hO.map_get]; rfl
  | .MapEntry x v :: xs, h => by
    have h1 := h x v List.mem_cons_self
    have h2 := ev_map_get (d := d) (xs := xs) fun y w hy => h y w (List.mem_cons_of_mem _ hy)
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    dsimp only; rw [hO.map_get]
    simp only [mapGetB]
    rw [e1]
    cases hb : e x k
    · simpa using e2
    · simp

omit hO in
/-- A value that `mapGetB` gives: the default or the value of an entry. -/
theorem mapGetB_val {k d : Value} : ∀ {xs : List MapEntry}, MapVal xs d (mapGetB e k d xs)
  | [] => .inl rfl
  | .MapEntry x v :: xs => by
    simp only [mapGetB]
    split
    · exact .inr ⟨x, List.mem_cons_self⟩
    · rcases mapGetB_val (k := k) (d := d) (xs := xs) with h | ⟨y, hy⟩
      · exact .inl h
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy⟩

theorem ev_same_entries {xs ys : List MapEntry} {d d' : Value} : ∀ {ks : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ ks →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → Ev (fun f => O.value_eq P f x k) (e x k)) ∧
      (∀ x v, MapEntry.MapEntry x v ∈ ys → Ev (fun f => O.value_eq P f x k) (e x k))) →
    (∀ a b, MapVal xs d a → MapVal ys d' b → Ev (fun f => O.value_eq P f a b) (e a b)) →
    Ev (fun f => O.same_entries P f ks xs d ys d') (sameEntriesB e xs d ys d' ks)
  | [], _, _ => ev_const fun m => by rw [hO.same_entries]; rfl
  | .MapEntry k w :: ks, h, hv => by
    obtain ⟨hx, hy⟩ := h k w List.mem_cons_self
    have h1 := ev_map_get hO e (d := d) hx
    have h2 := ev_map_get hO e (d := d') hy
    have h3 := hv _ _ (mapGetB_val e (k := k)) (mapGetB_val e (k := k))
    have h4 := ev_same_entries (ks := ks) (fun k' w' hk => h k' w' (List.mem_cons_of_mem _ hk)) hv
    obtain ⟨N, hN⟩ := h1.and h2
    obtain ⟨N', hN'⟩ := h3.and h4
    refine ⟨max N N', fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m (Int.le_trans (Int.le_max_left _ _) hm)
    obtain ⟨e3, e4⟩ := hN' m (Int.le_trans (Int.le_max_right _ _) hm)
    show O.same_entries P m _ _ _ _ _ = _
    rw [hO.same_entries]
    simp only [sameEntriesB, e1, e2, e3, e4]

end Oracle

/-- A computation has a result where two others have theirs. -/
theorem Ev.step2 {α β γ : Type} {f : Int → Result α} {g : Int → Result β} {h : Int → Result γ}
    {r : α} {s : β} {t : γ} (hf : Ev f r) (hg : Ev g s)
    (e : ∀ m, f m = .Ok r → g m = .Ok s → h m = .Ok t) : Ev h t :=
  let ⟨N, hN⟩ := hf.and hg; ⟨N, fun m hm => e m (hN m hm).1 (hN m hm).2⟩

theorem Ev.step1 {α γ : Type} {f : Int → Result α} {h : Int → Result γ} {r : α} {t : γ}
    (hf : Ev f r) (e : ∀ m, f m = .Ok r → h m = .Ok t) : Ev h t :=
  let ⟨N, hN⟩ := hf; ⟨N, fun m hm => e m (hN m hm)⟩

theorem Ev.step3 {α β δ γ : Type} {f : Int → Result α} {g : Int → Result β} {k : Int → Result δ}
    {h : Int → Result γ} {r : α} {s : β} {u : δ} {t : γ} (hf : Ev f r) (hg : Ev g s) (hk : Ev k u)
    (e : ∀ m, f m = .Ok r → g m = .Ok s → k m = .Ok u → h m = .Ok t) : Ev h t :=
  let ⟨N, hN⟩ := hf.and hg
  let ⟨N', hN'⟩ := hk
  ⟨max N N', fun m hm => e m (hN m (Int.le_trans (Int.le_max_left _ _) hm)).1
    (hN m (Int.le_trans (Int.le_max_left _ _) hm)).2
    (hN' m (Int.le_trans (Int.le_max_right _ _) hm))⟩

end Inox.Quotient
