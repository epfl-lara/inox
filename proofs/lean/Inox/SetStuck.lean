/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SetOps
public import Inox.MapKeysEq
import all Inox.Semantics

@[expose] public section


/-!
# Sets and maps of values that relate, where an operation is stuck

`Inox/SetOps.lean` for the operations of sets and maps that are stuck in the first program: where
the values that relate are equal in the second program when they are in the first, and that
equality is stuck in the second, with enough fuel, when it is in the first (`StUp`), an operation
that is stuck in the first program is stuck in the second.
-/

namespace Inox.SetOps

open Inox.Semantics

/-- Where values that relate by `R` have an equality that is stuck in `Ps` with `fuel`, it is
stuck for the others in `P`, with enough fuel. -/
def StUp (O : Oracle) (Ps P : Program) (b : Prop) (fuel : Int) (R : Value → Value → Prop) : Prop :=
  ∀ x x' y y', R x x' → R y y' → O.value_eq Ps fuel x y = .Stuck →
    Up b fuel fun f => O.value_eq P f x' y' = .Stuck

variable {O : Oracle} (hO : O.Sound) {Ps P : Program} {b : Prop} {fuel : Int}
  {R R' : Value → Value → Prop}
include hO

theorem contains_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {v v' : Value}
    (hv : R v v') {xs xs' : List Value} (h : Each R xs xs')
    (hr : O.set_contains Ps fuel xs v = .Stuck) :
    Up b fuel fun f => O.set_contains P f xs' v' = .Stuck := by
  induction h with
  | nil => rw [hO.set_contains] at hr; cases hr
  | @cons x x' xs xs' hx _ ih =>
    rw [hO.set_contains] at hr
    simp only [] at hr
    split at hr
    · next c hc =>
      have h1 := he _ _ _ _ _ hx hv hc
      split at hr
      · cases hr
      · next hct =>
        exact (h1.and (ih hr)).mono fun f e => by
          rw [hO.set_contains]; simp only [e.1, hct]; exact e.2
    · next hc =>
      exact (hs _ _ _ _ hx hv hc).mono fun f e => by rw [hO.set_contains]; simp only [e]
    · cases hr

theorem insert_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) (hc : SameClosure R)
    {v v' : Value} (hv : R v v') {xs xs' : List Value} (h : Each R xs xs')
    (hr : set_insert O Ps fuel xs v = .Stuck) :
    Up b fuel fun f => set_insert O P f xs' v' = .Stuck := by
  simp only [set_insert] at hr ⊢
  rw [← hc v v' hv]
  split at hr
  · cases hr
  · next hn =>
    simp only [hn]
    split at hr
    · split at hr <;> cases hr
    · next h1 => exact (contains_st hO he hs hv (h.without hc) h1).mono fun f e => by simp [e]
    · cases hr

theorem insert_all_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) (hc : SameClosure R)
    {vs vs' : List Value} (hv : Each R vs vs') : ∀ {xs xs' : List Value}, Each R xs xs' →
      set_insert_all O Ps fuel xs vs = .Stuck →
      Up b fuel fun f => set_insert_all O P f xs' vs' = .Stuck := by
  induction hv with
  | nil => intro xs xs' h hr; simp only [set_insert_all] at hr; cases hr
  | cons hv _ ih =>
    intro xs xs' h hr
    simp only [set_insert_all] at hr ⊢
    split at hr
    · next zs hz =>
      obtain ⟨zs', h1, e1⟩ := insert_up hO he hc hv h hz
      exact (e1.and (ih h1 hr)).mono fun f e => by simp only [e.1, e.2]
    · next hz => exact (insert_st hO he hs hc hv h hz).mono fun f e => by simp only [e]
    · cases hr

theorem filter_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {ys ys' : List Value}
    (hy : Each R ys ys') (keep : Bool) {xs xs' : List Value} (h : Each R xs xs') :
    set_filter O Ps fuel xs ys keep = .Stuck →
      Up b fuel fun f => set_filter O P f xs' ys' keep = .Stuck := by
  induction h with
  | nil => intro hr; simp only [set_filter] at hr; cases hr
  | cons hx _ ih =>
    intro hr
    simp only [set_filter] at hr ⊢
    split at hr
    · next c h1 =>
      have e1 := contains_up hO he hx hy h1
      split at hr
      · split at hr <;> cases hr
      · next hw => exact (e1.and (ih hw)).mono fun f e => by simp only [e.1, e.2]
      · cases hr
    · next h1 => exact (contains_st hO he hs hx hy h1).mono fun f e => by simp only [e]
    · cases hr

theorem subset_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {ys ys' : List Value}
    (hy : Each R ys ys') {xs xs' : List Value} (h : Each R xs xs')
    (hr : O.subset Ps fuel xs ys = .Stuck) :
    Up b fuel fun f => O.subset P f xs' ys' = .Stuck := by
  induction h with
  | nil => rw [hO.subset] at hr; cases hr
  | cons hx _ ih =>
    rw [hO.subset] at hr
    simp only [] at hr
    split at hr
    · next c h1 =>
      have e1 := contains_up hO he hx hy h1
      split at hr
      · next hc =>
        exact (e1.and (ih hr)).mono fun f e => by
          rw [hO.subset]; simp only [e.1, hc, dite_true]; exact e.2
      · cases hr
    · next h1 =>
      exact (contains_st hO he hs hx hy h1).mono fun f e => by rw [hO.subset]; simp only [e]
    · cases hr

/-- Sets whose elements relate have an equality that is stuck in `P` where it is in `Ps`. -/
theorem set_eq_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R)
    {xs xs' ys ys' : List Value} (hx : Each R xs xs') (hy : Each R ys ys') (t t' u u' : Ty)
    (hr : O.value_eq Ps fuel (.SetV t xs) (.SetV u ys) = .Stuck) :
    Up b fuel fun f => O.value_eq P f (.SetV t' xs') (.SetV u' ys') = .Stuck := by
  rw [hO.value_eq] at hr
  simp only [] at hr
  split at hr
  · next c h1 =>
    have e1 := subset_up hO he hy hx h1
    split at hr
    · next hc =>
      exact (e1.and (subset_st hO he hs hx hy hr)).mono fun f e => by
        rw [hO.value_eq]; simp only [e.1, hc, dite_true]; exact e.2
    · cases hr
  · next h1 =>
    exact (subset_st hO he hs hy hx h1).mono fun f e => by rw [hO.value_eq]; simp only [e]
  · cases hr

theorem map_get_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {k k' d d' : Value}
    (hk : R k k') {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs')
    (hr : O.map_get Ps fuel xs k d = .Stuck) :
    Up b fuel fun f => O.map_get P f xs' k' d' = .Stuck := by
  induction h with
  | nil => rw [hO.map_get] at hr; cases hr
  | @cons e e' xs xs' hx _ ih =>
    cases e with
    | MapEntry x v =>
    cases e' with
    | MapEntry x' v' =>
    rw [hO.map_get] at hr
    simp only [] at hr
    split at hr
    · next c h1 =>
      have e1 := he _ _ _ _ _ hx.1 hk h1
      split at hr
      · cases hr
      · next hc =>
        exact (e1.and (ih hr)).mono fun f e => by
          rw [hO.map_get]; simp only [e.1, hc]; exact e.2
    · next h1 =>
      exact (hs _ _ _ _ hx.1 hk h1).mono fun f e => by rw [hO.map_get]; simp only [e]
    · cases hr

omit hO in
theorem map_remove_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {k k' : Value}
    (hk : R k k') {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') :
    map_remove O Ps fuel xs k = .Stuck → Up b fuel fun f => map_remove O P f xs' k' = .Stuck := by
  induction h with
  | nil => intro hr; simp only [map_remove] at hr; cases hr
  | @cons e e' xs xs' hx hxs ih =>
    cases e with
    | MapEntry x v =>
    cases e' with
    | MapEntry x' v' =>
    intro hr
    simp only [map_remove] at hr ⊢
    split at hr
    · next c h1 =>
      have e1 := he _ _ _ _ _ hx.1 hk h1
      split at hr
      · next hc => exact (e1.and (ih hr)).mono fun f e => by simp [e.1, hc, e.2]
      · next hc =>
        split at hr
        · cases hr
        · next h2 => exact (e1.and (ih h2)).mono fun f e => by simp [e.1, hc, e.2]
        · cases hr
    · next h1 => exact (hs _ _ _ _ hx.1 hk h1).mono fun f e => by simp only [e]
    · cases hr

omit hO in
theorem map_put_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {k k' w w' : Value}
    (hk : R k k') {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs')
    (hr : map_put O Ps fuel xs k w = .Stuck) :
    Up b fuel fun f => map_put O P f xs' k' w' = .Stuck := by
  simp only [map_put] at hr ⊢
  split at hr
  · cases hr
  · next h1 => exact (map_remove_st he hs hk h h1).mono fun f e => by simp only [e]
  · cases hr

omit hO in
theorem putAll_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {ks ks' : List Value}
    (hk : Each R ks ks') :
    ∀ {ws ws' : List Value}, Each R' ws ws' → ∀ {xs xs' : List MapEntry},
      Each (EntryRel R R') xs xs' → putAll O Ps fuel xs ks ws = .Stuck →
      Up b fuel fun f => putAll O P f xs' ks' ws' = .Stuck := by
  induction hk with
  | nil => intro ws ws' _ xs xs' h hr; simp only [putAll] at hr; cases hr
  | cons hx _ ih =>
    intro ws ws' hw xs xs' h hr
    cases hw with
    | nil => simp only [putAll] at hr; cases hr
    | @cons w w' _ _ hw1 hw2 =>
      simp only [putAll] at hr ⊢
      split at hr
      · next zs hz =>
        obtain ⟨zs', h1, e1⟩ := map_put_up he hx hw1 h hz
        exact (e1.and (ih hw2 h1 hr)).mono fun f e => by simp only [e.1, e.2]
      · next hz => exact (map_put_st (w' := w') he hs hx h hz).mono fun f e => by simp only [e]
      · cases hr

theorem map_without_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R)
    {ks ks' : List Value} (hk : Each R ks ks') {xs xs' : List MapEntry}
    (h : Each (EntryRel R R') xs xs') :
    map_without O Ps fuel xs ks = .Stuck → Up b fuel fun f => map_without O P f xs' ks' = .Stuck := by
  induction h with
  | nil => intro hr; simp only [map_without] at hr; cases hr
  | @cons e e' xs xs' hx hxs ih =>
    cases e with
    | MapEntry x v =>
    cases e' with
    | MapEntry x' v' =>
    intro hr
    simp only [map_without] at hr ⊢
    split at hr
    · next c h1 =>
      have e1 := contains_up hO he hx.1 hk h1
      split at hr
      · split at hr <;> cases hr
      · next h2 => exact (e1.and (ih h2)).mono fun f e => by simp only [e.1, e.2]
      · cases hr
    · next h1 => exact (contains_st hO he hs hx.1 hk h1).mono fun f e => by simp only [e]
    · cases hr

theorem map_take_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {d d' : Value}
    (hd : R' d d') {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') {ks ks' : List Value}
    (hk : Each R ks ks') : ∀ {acc acc' : List MapEntry}, Each (EntryRel R R') acc acc' →
      map_take O Ps fuel acc ks xs d = .Stuck →
      Up b fuel fun f => map_take O P f acc' ks' xs' d' = .Stuck := by
  induction hk with
  | nil => intro acc acc' ha hr; simp only [map_take] at hr; cases hr
  | cons hk _ ih =>
    intro acc acc' ha hr
    simp only [map_take] at hr ⊢
    split at hr
    · next w h1 =>
      obtain ⟨w', hw, e1⟩ := map_get_up hO he hk hd h h1
      split at hr
      · next acc2 h2 =>
        obtain ⟨acc2', h3, e2⟩ := map_put_up he hk hw ha h2
        exact ((e1.and e2).and (ih h3 hr)).mono fun f e => by simp only [e.1.1, e.1.2, e.2]
      · next h2 =>
        exact (e1.and (map_put_st (w' := w') he hs hk ha h2)).mono fun f e => by simp only [e.1, e.2]
      · cases hr
    · next h1 => exact (map_get_st (d' := d') hO he hs hk h h1).mono fun f e => by simp only [e]
    · cases hr

theorem same_entries_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R)
    (he' : EqUp O Ps P b fuel R') (hs' : StUp O Ps P b fuel R')
    {d d' u u' : Value} (hd : R' d d') (hu : R' u u') {xs xs' ys ys' : List MapEntry}
    (hx : Each (EntryRel R R') xs xs') (hy : Each (EntryRel R R') ys ys')
    {ks ks' : List MapEntry} (hk : Each (EntryRel R R') ks ks') :
      O.same_entries Ps fuel ks xs d ys u = .Stuck →
      Up b fuel fun f => O.same_entries P f ks' xs' d' ys' u' = .Stuck := by
  induction hk with
  | nil => intro hr; rw [hO.same_entries] at hr; cases hr
  | @cons e e' ks ks' hk _ ih =>
    cases e with
    | MapEntry k v =>
    cases e' with
    | MapEntry k' v' =>
    intro hr
    rw [hO.same_entries] at hr
    simp only [] at hr
    split at hr
    · next a h1 =>
      obtain ⟨a', ha, e1⟩ := map_get_up hO he hk.1 hd hx h1
      split at hr
      · next c h2 =>
        obtain ⟨c', hc, e2⟩ := map_get_up hO he hk.1 hu hy h2
        split at hr
        · next s h3 =>
          have e3 := he' _ _ _ _ _ ha hc h3
          split at hr
          · cases hr
          · next h4 =>
            exact (((e1.and e2).and e3).and (ih h4)).mono fun f e => by
              rw [hO.same_entries]; simp only [e.1.1.1, e.1.1.2, e.1.2, e.2]
          · cases hr
        · next h3 =>
          exact ((e1.and e2).and (hs' _ _ _ _ ha hc h3)).mono fun f e => by
            rw [hO.same_entries]; simp only [e.1.1, e.1.2, e.2]
        · cases hr
      · next h2 =>
        exact (e1.and (map_get_st (d' := u') hO he hs hk.1 hy h2)).mono fun f e => by
          rw [hO.same_entries]; simp only [e.1, e.2]
      · cases hr
    · next h1 =>
      exact (map_get_st (d' := d') hO he hs hk.1 hx h1).mono fun f e => by
        rw [hO.same_entries]; simp only [e]
    · cases hr

theorem distinct_keys_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R)
    {es es' : List MapEntry} (hy : Each (EntryRel R R') es es') : ∀ {acc acc' : List Value},
    Each R acc acc' → distinct_keys O Ps fuel acc es = .Stuck →
      Up b fuel fun f => distinct_keys O P f acc' es' = .Stuck := by
  induction hy with
  | nil => intro acc acc' _ hr; rw [distinct_keys] at hr; cases hr
  | @cons e e' es es' hy _ ih =>
    cases e with
    | MapEntry k v =>
    cases e' with
    | MapEntry k' v' =>
    intro acc acc' hacc hr
    rw [distinct_keys] at hr
    split at hr
    · next c hc =>
      have e1 := contains_up hO he hy.1 hacc hc
      split at hr
      · next hct =>
        exact (e1.and (ih hacc hr)).mono fun f e => by
          rw [distinct_keys]; simp only [e.1, hct, dite_true]; exact e.2
      · next hct =>
        split at hr
        · cases hr
        · next hm =>
          exact (e1.and (ih (.cons hy.1 hacc) hm)).mono fun f e => by
            rw [distinct_keys]; simp [e.1, hct, e.2]
        · cases hr
    · next hc =>
      exact (contains_st hO he hs hy.1 hacc hc).mono fun f e => by rw [distinct_keys]; simp only [e]
    · cases hr

/-- Where the programs count the key types alike, the keys of maps that relate are stuck covering
them in `P` when they are in `Ps`. -/
theorem keys_cover_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R) {t t' : Ty}
    (hc : sameCount Ps P t t') {xs xs' ys ys' : List MapEntry} (hx : Each (EntryRel R R') xs xs')
    (hy : Each (EntryRel R R') ys ys') (hr : keys_cover O Ps fuel t xs ys = .Stuck) :
    Up b fuel fun f => keys_cover O P f t' xs' ys' = .Stuck := by
  cases Ps with
  | Program fs cs ss is fe ft =>
  cases P with
  | Program fs' cs' ss' is' fe' ft' =>
  simp only [sameCount] at hc
  simp only [keys_cover] at hr ⊢
  simp only [← hc]
  split at hr
  · cases hr
  · next n _ =>
    split at hr
    · next m hm => split at hr <;> cases hr
    · next hm =>
      exact (distinct_keys_st hO he hs (hx.append hy) .nil hm).mono fun f e => by simp only [e]
    · cases hr

/-- Maps whose keys and values relate have an equality that is stuck in `P` where it is in `Ps`. -/
theorem map_eq_st (he : EqUp O Ps P b fuel R) (hs : StUp O Ps P b fuel R)
    (he' : EqUp O Ps P b fuel R') (hs' : StUp O Ps P b fuel R')
    {d d' u u' : Value} (hd : R' d d') (hu : R' u u') {xs xs' ys ys' : List MapEntry}
    (hx : Each (EntryRel R R') xs xs') (hy : Each (EntryRel R R') ys ys')
    (t t1 t' t1' s s1 s' s1' : Ty) (hsc : sameCount Ps P t t')
    (hr : O.value_eq Ps fuel (.MapV t t1 xs d) (.MapV s s1 ys u) = .Stuck) :
    Up b fuel fun f => O.value_eq P f (.MapV t' t1' xs' d') (.MapV s' s1' ys' u') = .Stuck := by
  rw [hO.value_eq] at hr
  simp only [] at hr
  split at hr
  · next c h1 =>
    have e1 := he' _ _ _ _ _ hd hu h1
    split at hr
    · next hc =>
      split at hr
      · next l h2 =>
        have e2 := same_entries_up hO he he' hd hu hx hy hx h2
        split at hr
        · next hl =>
          exact ((e1.and e2).and (same_entries_st hO he hs he' hs' hd hu hx hy hy hr)).mono
            fun f e => by
              rw [hO.value_eq]; simp only [e.1.1, hc, dite_true, e.1.2, hl]; exact e.2
        · cases hr
      · next h2 =>
        exact (e1.and (same_entries_st hO he hs he' hs' hd hu hx hy hx h2)).mono fun f e => by
          rw [hO.value_eq]; simp only [e.1, hc, dite_true, e.2]
      · cases hr
    · next hc =>
      split at hr
      · next a h2 =>
        have e2 := keys_cover_up hO he hsc hx hy h2
        split at hr
        · next ha =>
          split at hr
          · next l h3 =>
            have e3 := same_entries_up hO he he' hd hu hx hy hx h3
            split at hr
            · next hl =>
              exact (((e1.and e2).and e3).and (same_entries_st hO he hs he' hs' hd hu hx hy hy hr)).mono
                fun f e => by
                  rw [hO.value_eq]; simp only [e.1.1.1, hc, e.1.1.2, ha, e.1.2, hl, dite_true]
                  exact e.2
            · cases hr
          · next h3 =>
            exact ((e1.and e2).and (same_entries_st hO he hs he' hs' hd hu hx hy hx h3)).mono
              fun f e => by rw [hO.value_eq]; simp [e.1.1, hc, e.1.2, ha, e.2]
          · cases hr
        · cases hr
      · next h2 =>
        exact (e1.and (keys_cover_st hO he hs hsc hx hy h2)).mono fun f e => by
          rw [hO.value_eq]; simp [e.1, hc, e.2]
      · cases hr
  · next h1 =>
    exact (hs' _ _ _ _ hd hu h1).mono fun f e => by rw [hO.value_eq]; simp only [e]
  · cases hr

end Inox.SetOps
