/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section


/-!
# Membership and inclusion in terms of the comparisons of the elements

What the results of `set_contains` and `subset` say of the comparisons of the elements, whether or
not the equality compares all of them.
-/

namespace Inox

open Inox.Semantics
open Classical

variable {O : Oracle} {P : Program} {n : Int} (hO : O.SoundRest)
include hO

/-- What membership says of the comparisons with the elements. -/
theorem contains_inv {v : Value} : ∀ {xs : List Value} {r : Bool}, O.set_contains P n xs v = .Ok r →
    (r = true → ∃ x ∈ xs, O.value_eq P n x v = .Ok true) ∧
      (r = false → ∀ x ∈ xs, O.value_eq P n x v = .Ok false)
  | [], r, h => by rw [hO.set_contains] at h; cases h; simp
  | x :: xs, r, h => by
    rw [hO.set_contains] at h; dsimp only at h
    split at h
    · rename_i b hb
      by_cases hbt : b = true
      · subst hbt
        rw [dite_eq_left rfl] at h; cases h
        exact ⟨fun _ => ⟨x, .head _, hb⟩, fun h => by cases h⟩
      · rw [dite_eq_right hbt] at h
        obtain ⟨h1, h2⟩ := contains_inv h
        refine ⟨fun hr => ?_, fun hr y hy => ?_⟩
        · obtain ⟨y, hy, h⟩ := h1 hr; exact ⟨y, .tail _ hy, h⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · rw [hb, Bool.eq_false_iff.mpr hbt]
          · exact h2 hr y hy
    · cases h
    · cases h

/-- What inclusion says of the elements: all are in the other set, or one isn't. -/
theorem subset_cases {ys : List Value} : ∀ {xs : List Value} {r : Bool}, O.subset P n xs ys = .Ok r →
    r = true ∧ (∀ x ∈ xs, O.set_contains P n ys x = .Ok true) ∨
      r = false ∧ ∃ x ∈ xs, O.set_contains P n ys x = .Ok false
  | [], r, h => by rw [hO.subset] at h; cases h; simp
  | x :: xs, r, h => by
    rw [hO.subset] at h; dsimp only at h
    split at h
    · rename_i b hb
      by_cases hbt : b = true
      · subst hbt
        rw [dite_eq_left rfl] at h
        rcases subset_cases h with ⟨hr, h⟩ | ⟨hr, y, hy, h⟩
        · exact .inl ⟨hr, List.forall_mem_cons.mpr ⟨hb, h⟩⟩
        · exact .inr ⟨hr, y, .tail _ hy, h⟩
      · rw [dite_eq_right hbt] at h; cases h
        exact .inr ⟨rfl, x, .head _, by rw [hb, Bool.eq_false_iff.mpr hbt]⟩
    · cases h
    · cases h

/-- Inclusion has a result where the membership of every element has one. -/
theorem subset_of_ok {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∃ b, O.set_contains P n ys x = .Ok b) →
      O.subset P n xs ys = .Ok (decide (∀ x ∈ xs, O.set_contains P n ys x = .Ok true))
  | [], _ => by rw [hO.subset]; simp
  | x :: xs, h => by
    obtain ⟨⟨b, hb⟩, h⟩ := List.forall_mem_cons.mp h
    rw [hO.subset]; dsimp only
    cases b <;> simp [hb, subset_of_ok h]

omit hO in
/-- Keeping the elements of a set that are, or are not, in another. -/
theorem set_filter_iff {ys : List Value} {keep : Bool} : ∀ {xs r : List Value},
    set_filter O P n xs ys keep = .Ok r ↔ (∀ x ∈ xs, ∃ b, O.set_contains P n ys x = .Ok b) ∧
      r = xs.filter fun x => decide (O.set_contains P n ys x = .Ok keep)
  | [], r => by rw [set_filter]; simp [eq_comm]
  | x :: xs, r => by
    rw [set_filter]
    cases hc : O.set_contains P n ys x with
    | Ok b =>
      cases hf : set_filter O P n xs ys keep with
      | Ok zs =>
        obtain ⟨h1, h2⟩ := set_filter_iff.mp hf
        by_cases hb : b = keep
        · subst hb h2
          rw [List.filter_cons_of_pos (by simp [hc])]
          dsimp only; rw [dite_eq_left rfl, Result.Ok.injEq]
          exact ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨⟨_, hc⟩, h1⟩, h.symm⟩, fun h => h.2.symm⟩
        · subst h2
          rw [List.filter_cons_of_neg (by simp [hc, hb])]
          dsimp only; rw [dite_eq_right hb, Result.Ok.injEq]
          exact ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨⟨_, hc⟩, h1⟩, h.symm⟩, fun h => h.2.symm⟩
      | Stuck | OutOfFuel =>
        simp only [reduceCtorEq, List.forall_mem_cons, false_iff, not_and]
        intro h _
        rw [set_filter_iff.mpr ⟨h.2, rfl⟩] at hf; cases hf
    | Stuck | OutOfFuel => simp [hc]

end Inox


/-!
# Sets and maps of values that relate

The operations of sets and maps compare their elements and keys only by `value_eq`. Where the
values of two programs relate, and two of them are equal in the second program, with enough fuel,
when they are in the first (`EqUp`), an operation gives values that relate: that of the first
program on sets and maps of the ones, and that of the second on those of the others.
-/

namespace Inox.SetOps

open Inox.Semantics


/-- `p` holds with enough fuel, and with `fuel` where `b` holds. -/
def Up (b : Prop) (fuel : Int) (p : Int → Prop) : Prop :=
  ∃ m : Int, (b → m ≤ fuel) ∧ ∀ f, m ≤ f → p f

section
variable {b : Prop} {fuel : Int}

theorem Up.pure {p : Int → Prop} (h : ∀ f, p f) : Up b fuel p :=
  ⟨fuel, fun _ => Int.le_refl _, fun f _ => h f⟩

theorem Up.mono {p q : Int → Prop} (h : ∀ f, p f → q f) : Up b fuel p → Up b fuel q
  | ⟨m, h1, h2⟩ => ⟨m, h1, fun f hf => h f (h2 f hf)⟩

theorem Up.weaken {b' : Prop} {p : Int → Prop} (h : b' → b) : Up b fuel p → Up b' fuel p
  | ⟨m, h1, h2⟩ => ⟨m, fun h' => h1 (h h'), h2⟩

theorem Up.and {p q : Int → Prop} : Up b fuel p → Up b fuel q → Up b fuel fun f => p f ∧ q f
  | ⟨m, h1, h2⟩, ⟨n, h3, h4⟩ =>
    ⟨max m n, fun h => by have := h1 h; have := h3 h; omega,
      fun f hf => ⟨h2 f (by omega), h4 f (by omega)⟩⟩

/-- What holds with enough fuel holds with some. -/
theorem Up.at {p : Int → Prop} : Up True fuel p → p fuel
  | ⟨_, h1, h2⟩ => h2 _ (h1 trivial)
end

/-- The lists have the same length and their elements relate one by one. -/
inductive Each {α : Type} (R : α → α → Prop) : List α → List α → Prop where
  | nil : Each R [] []
  | cons {x x' : α} {xs xs' : List α} (h : R x x') (hr : Each R xs xs') :
      Each R (x :: xs) (x' :: xs')

/-- The keys and the values of entries relate. -/
def EntryRel (R R' : Value → Value → Prop) : MapEntry → MapEntry → Prop
  | .MapEntry k w, .MapEntry k' w' => R k k' ∧ R' w w'

section
variable {α : Type} {R : α → α → Prop}

/-- Lists whose elements relate one by one are as long as each other, and those at the same position
relate. -/
theorem each_iff : ∀ {xs xs' : List α},
    Each R xs xs' ↔ xs.length = xs'.length ∧ ∀ x x', (x, x') ∈ xs.zip xs' → R x x'
  | [], [] => ⟨fun _ => ⟨rfl, fun _ _ h => by cases h⟩, fun _ => .nil⟩
  | [], _ :: _ => ⟨fun h => (nomatch h), fun h => by cases h.1⟩
  | _ :: _, [] => ⟨fun h => (nomatch h), fun h => by cases h.1⟩
  | y :: ys, y' :: ys' => by
    constructor
    · intro h
      cases h with
      | cons h hr =>
        obtain ⟨h1, h2⟩ := each_iff.1 hr
        refine ⟨by simp [h1], fun x x' hm => ?_⟩
        rcases List.mem_cons.1 hm with e | hm
        · cases e; exact h
        · exact h2 x x' hm
    · intro ⟨h1, h2⟩
      exact .cons (h2 y y' (by simp)) (each_iff.2 ⟨by simpa using h1,
        fun x x' hm => h2 x x' (List.mem_cons_of_mem _ hm)⟩)

theorem Each.imp {R' : α → α → Prop} (h : ∀ x x', R x x' → R' x x') {xs xs' : List α}
    (hx : Each R xs xs') : Each R' xs xs' := by
  induction hx with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h _ _ h1) ih

theorem Each.symm {xs xs' : List α} (h : Each R xs xs') : Each (fun x y => R y x) xs' xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem Each.of_mem {xs : List α} (h : ∀ x ∈ xs, R x x) : Each R xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
end

theorem EntryRel.symm {R R' : Value → Value → Prop} : ∀ {e e' : MapEntry}, EntryRel R R' e e' →
    EntryRel (fun x y => R y x) (fun x y => R' y x) e' e
  | .MapEntry _ _, .MapEntry _ _, h => h

/-- Where values that relate by `R` are equal in `Ps` with `fuel`, or are not, so are the others in
`P`, with enough fuel. -/
def EqUp (O : Oracle) (Ps P : Program) (b : Prop) (fuel : Int) (R : Value → Value → Prop) : Prop :=
  ∀ x x' y y' r, R x x' → R y y' → O.value_eq Ps fuel x y = .Ok r →
    Up b fuel fun f => O.value_eq P f x' y' = .Ok r

/-- Related values have functions in them both, or neither. -/
def SameClosure (R : Value → Value → Prop) : Prop := ∀ v v', R v v' → contains_function v = contains_function v'

section
variable {O : Oracle} {fuel : Int}

theorem map_remove_sub {Q : Program} {key : Value} :
    ∀ {xs ys : List MapEntry}, map_remove O Q fuel xs key = .Ok ys → ∀ e ∈ ys, e ∈ xs
  | [], ys, h => by simp only [map_remove] at h; cases h; simp
  | .MapEntry x w :: xs, ys, h => by
    simp only [map_remove] at h
    split at h
    · split at h
      · intro e he; exact List.mem_cons_of_mem _ (map_remove_sub h e he)
      · split at h
        · next zs hzs =>
          cases h
          intro e he
          cases List.mem_cons.1 he with
          | inl e1 => subst e1; exact List.mem_cons_self
          | inr e1 => exact List.mem_cons_of_mem _ (map_remove_sub hzs e e1)
        · cases h
        · cases h
    · cases h
    · cases h

theorem map_put_sub {Q : Program} {key w : Value} {xs ys : List MapEntry}
    (h : map_put O Q fuel xs key w = .Ok ys) : ∀ e ∈ ys, e = .MapEntry key w ∨ e ∈ xs := by
  simp only [map_put] at h
  split at h
  · next zs hzs =>
    cases h
    intro e he
    cases List.mem_cons.1 he with
    | inl e1 => exact .inl e1
    | inr e1 => exact .inr (map_remove_sub hzs e e1)
  · cases h
  · cases h

end

variable {O : Oracle} (hO : O.Sound) {Ps P : Program} {b : Prop} {fuel : Int}
  {R R' : Value → Value → Prop}
include hO

theorem contains_up (he : EqUp O Ps P b fuel R) {v v' : Value} (hv : R v v') {xs xs' : List Value}
    (h : Each R xs xs') {r : Bool} (hr : O.set_contains Ps fuel xs v = .Ok r) :
    Up b fuel fun f => O.set_contains P f xs' v' = .Ok r := by
  induction h with
  | nil => rw [hO.set_contains] at hr; exact .pure fun f => by rw [hO.set_contains]; exact hr
  | @cons x x' xs xs' hx _ ih =>
    rw [hO.set_contains] at hr
    simp only [] at hr
    split at hr
    · next c hc =>
      have h1 := he _ _ _ _ _ hx hv hc
      split at hr
      · next hct =>
        exact h1.mono fun f e => by rw [hO.set_contains]; simp only [e, hct]; exact hr
      · next hct =>
        exact (h1.and (ih hr)).mono fun f e => by
          rw [hO.set_contains]; simp only [e.1, hct]; exact e.2
    · cases hr
    · cases hr

omit hO in
/-- Lists that relate one by one, without the values that hold functions. -/
theorem Each.without (hc : SameClosure R) {xs xs' : List Value} (h : Each R xs xs') :
    Each R (without_functions xs) (without_functions xs') := by
  induction h with
  | nil => exact .nil
  | @cons x x' _ _ hx _ ih =>
    rw [without_functions, without_functions, ← hc x x' hx]
    split
    · exact ih
    · exact .cons hx ih

theorem insert_up (he : EqUp O Ps P b fuel R) (hc : SameClosure R) {v v' : Value} (hv : R v v')
    {xs xs' : List Value} (h : Each R xs xs') {ys : List Value}
    (hr : set_insert O Ps fuel xs v = .Ok ys) :
    ∃ ys', Each R ys ys' ∧ Up b fuel fun f => set_insert O P f xs' v' = .Ok ys' := by
  simp only [set_insert] at hr ⊢
  rw [← hc v v' hv]
  split at hr
  · next hn => cases hr; exact ⟨_, .cons hv h, .pure fun f => by simp only [hn, dite_true]⟩
  · next hn =>
    simp only [hn]
    split at hr
    · next c h1 =>
      have e := contains_up hO he hv (h.without hc) h1
      split at hr
      · next hct => cases hr; exact ⟨_, h, e.mono fun f e => by simp [e, hct]⟩
      · next hct => cases hr; exact ⟨_, .cons hv h, e.mono fun f e => by simp [e, hct]⟩
    · cases hr
    · cases hr

theorem insert_all_up (he : EqUp O Ps P b fuel R) (hc : SameClosure R) {vs vs' : List Value}
    (hv : Each R vs vs') : ∀ {xs xs' : List Value}, Each R xs xs' → ∀ {ys : List Value},
      set_insert_all O Ps fuel xs vs = .Ok ys →
      ∃ ys', Each R ys ys' ∧ Up b fuel fun f => set_insert_all O P f xs' vs' = .Ok ys' := by
  induction hv with
  | nil =>
    intro xs xs' h ys hr
    simp only [set_insert_all] at hr ⊢
    cases hr
    exact ⟨_, h, .pure fun _ => rfl⟩
  | cons hv _ ih =>
    intro xs xs' h ys hr
    simp only [set_insert_all] at hr ⊢
    split at hr
    · next zs hz =>
      obtain ⟨zs', h1, e1⟩ := insert_up hO he hc hv h hz
      obtain ⟨ys', h2, e2⟩ := ih h1 hr
      exact ⟨ys', h2, (e1.and e2).mono fun f e => by simp only [e.1, e.2]⟩
    · cases hr
    · cases hr

theorem filter_up (he : EqUp O Ps P b fuel R) {ys ys' : List Value} (hy : Each R ys ys') (keep : Bool)
    {xs xs' : List Value} (h : Each R xs xs') : ∀ {zs : List Value},
      set_filter O Ps fuel xs ys keep = .Ok zs →
      ∃ zs', Each R zs zs' ∧ Up b fuel fun f => set_filter O P f xs' ys' keep = .Ok zs' := by
  induction h with
  | nil =>
    intro zs hr
    simp only [set_filter] at hr ⊢
    cases hr
    exact ⟨_, .nil, .pure fun _ => rfl⟩
  | cons hx _ ih =>
    intro zs hr
    simp only [set_filter] at hr ⊢
    split at hr
    · next c h1 =>
      have e1 := contains_up hO he hx hy h1
      split at hr
      · next ws hw =>
        obtain ⟨ws', h2, e2⟩ := ih hw
        split at hr
        · next hk =>
          cases hr
          exact ⟨_, .cons hx h2, (e1.and e2).mono fun f e => by simp only [e.1, e.2, hk, dite_true]⟩
        · next hk => cases hr; exact ⟨_, h2, (e1.and e2).mono fun f e => by simp [e.1, e.2, hk]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr

theorem subset_up (he : EqUp O Ps P b fuel R) {ys ys' : List Value} (hy : Each R ys ys')
    {xs xs' : List Value} (h : Each R xs xs') {r : Bool} (hr : O.subset Ps fuel xs ys = .Ok r) :
    Up b fuel fun f => O.subset P f xs' ys' = .Ok r := by
  induction h with
  | nil => rw [hO.subset] at hr; exact .pure fun f => by rw [hO.subset]; exact hr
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
      · next hc => exact e1.mono fun f e => by rw [hO.subset]; simp only [e, hc]; exact hr
    · cases hr
    · cases hr

/-- Sets whose elements relate are equal in `P` when they are in `Ps`. -/
theorem set_eq_up (he : EqUp O Ps P b fuel R) {xs xs' ys ys' : List Value} (hx : Each R xs xs')
    (hy : Each R ys ys') (t t' u u' : Ty) {r : Bool}
    (hr : O.value_eq Ps fuel (.SetV t xs) (.SetV u ys) = .Ok r) :
    Up b fuel fun f => O.value_eq P f (.SetV t' xs') (.SetV u' ys') = .Ok r := by
  rw [hO.value_eq] at hr
  simp only [] at hr
  split at hr
  · next c h1 =>
    have e1 := subset_up hO he hy hx h1
    split at hr
    · next hc =>
      exact (e1.and (subset_up hO he hx hy hr)).mono fun f e => by
        rw [hO.value_eq]; simp only [e.1, hc, dite_true]; exact e.2
    · next hc => exact e1.mono fun f e => by rw [hO.value_eq]; simp only [e, hc]; exact hr
  · cases hr
  · cases hr

theorem map_get_up (he : EqUp O Ps P b fuel R) {k k' d d' : Value} (hk : R k k') (hd : R' d d')
    {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') {w : Value}
    (hr : O.map_get Ps fuel xs k d = .Ok w) :
    ∃ w', R' w w' ∧ Up b fuel fun f => O.map_get P f xs' k' d' = .Ok w' := by
  induction h with
  | nil =>
    rw [hO.map_get] at hr
    cases hr
    exact ⟨_, hd, .pure fun f => by rw [hO.map_get]⟩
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
      · next hc =>
        cases hr
        exact ⟨_, hx.2, e1.mono fun f e => by rw [hO.map_get]; simp only [e, hc, dite_true]⟩
      · next hc =>
        obtain ⟨w', h2, e2⟩ := ih hr
        exact ⟨w', h2, (e1.and e2).mono fun f e => by
          rw [hO.map_get]; simp only [e.1, hc]; exact e.2⟩
    · cases hr
    · cases hr

omit hO in
theorem map_remove_up (he : EqUp O Ps P b fuel R) {k k' : Value} (hk : R k k')
    {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') : ∀ {ys : List MapEntry},
      map_remove O Ps fuel xs k = .Ok ys →
      ∃ ys', Each (EntryRel R R') ys ys' ∧ Up b fuel fun f => map_remove O P f xs' k' = .Ok ys' := by
  induction h with
  | nil =>
    intro ys hr
    simp only [map_remove] at hr ⊢
    cases hr
    exact ⟨_, .nil, .pure fun _ => rfl⟩
  | @cons e e' xs xs' hx hxs ih =>
    cases e with
    | MapEntry x v =>
    cases e' with
    | MapEntry x' v' =>
    intro ys hr
    simp only [map_remove] at hr ⊢
    split at hr
    · next c h1 =>
      have e1 := he _ _ _ _ _ hx.1 hk h1
      split at hr
      · next hc =>
        obtain ⟨zs', h3, e2⟩ := ih hr
        exact ⟨_, h3, (e1.and e2).mono fun f e => by simp only [e.1, hc, dite_true, e.2]⟩
      · next hc =>
        split at hr
        · next zs h2 =>
          cases hr
          obtain ⟨zs', h3, e2⟩ := ih h2
          exact ⟨_, .cons hx h3, (e1.and e2).mono fun f e => by simp [e.1, hc, e.2]⟩
        · cases hr
        · cases hr
    · cases hr
    · cases hr

omit hO in
theorem map_put_up (he : EqUp O Ps P b fuel R) {k k' w w' : Value} (hk : R k k') (hw : R' w w')
    {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') {ys : List MapEntry}
    (hr : map_put O Ps fuel xs k w = .Ok ys) :
    ∃ ys', Each (EntryRel R R') ys ys' ∧ Up b fuel fun f => map_put O P f xs' k' w' = .Ok ys' := by
  simp only [map_put] at hr ⊢
  split at hr
  · next zs h1 =>
    cases hr
    obtain ⟨zs', h2, e⟩ := map_remove_up he hk h h1
    exact ⟨_, .cons (x := .MapEntry k w) (x' := .MapEntry k' w') ⟨hk, hw⟩ h2,
      e.mono fun f e => by simp only [e]⟩
  · cases hr
  · cases hr

/-- The entries put in turn into the map `acc`, the keys `ks` with the values `ws`, as the entries
of a literal of a map put them. -/
def putAll (O : Oracle) (P : Program) (fuel : Int) :
    List MapEntry → List Value → List Value → Result (List MapEntry)
  | acc, k :: ks, w :: ws =>
    match map_put O P fuel acc k w with
    | .Ok acc2 => putAll O P fuel acc2 ks ws
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel
  | acc, _, _ => .Ok acc

omit hO in
theorem putAll_up (he : EqUp O Ps P b fuel R) {ks ks' : List Value} (hk : Each R ks ks') :
    ∀ {ws ws' : List Value}, Each R' ws ws' → ∀ {xs xs' : List MapEntry},
      Each (EntryRel R R') xs xs' → ∀ {ys : List MapEntry}, putAll O Ps fuel xs ks ws = .Ok ys →
      ∃ ys', Each (EntryRel R R') ys ys' ∧ Up b fuel fun f => putAll O P f xs' ks' ws' = .Ok ys' := by
  induction hk with
  | nil =>
    intro ws ws' _ xs xs' h ys hr
    simp only [putAll] at hr ⊢
    cases hr
    exact ⟨_, h, .pure fun _ => rfl⟩
  | cons hx _ ih =>
    intro ws ws' hw xs xs' h ys hr
    cases hw with
    | nil =>
      simp only [putAll] at hr ⊢
      cases hr
      exact ⟨_, h, .pure fun _ => rfl⟩
    | cons hw1 hw2 =>
      simp only [putAll] at hr ⊢
      split at hr
      · next zs hz =>
        obtain ⟨zs', h1, e1⟩ := map_put_up he hx hw1 h hz
        obtain ⟨ys', h2, e2⟩ := ih hw2 h1 hr
        exact ⟨ys', h2, (e1.and e2).mono fun f e => by simp only [e.1, e.2]⟩
      · cases hr
      · cases hr

theorem map_without_up (he : EqUp O Ps P b fuel R) {ks ks' : List Value} (hk : Each R ks ks')
    {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') : ∀ {ys : List MapEntry},
      map_without O Ps fuel xs ks = .Ok ys →
      ∃ ys', Each (EntryRel R R') ys ys' ∧
        Up b fuel fun f => map_without O P f xs' ks' = .Ok ys' := by
  induction h with
  | nil =>
    intro ys hr
    simp only [map_without] at hr ⊢
    cases hr
    exact ⟨_, .nil, .pure fun _ => rfl⟩
  | @cons e e' xs xs' hx hxs ih =>
    cases e with
    | MapEntry x v =>
    cases e' with
    | MapEntry x' v' =>
    intro ys hr
    simp only [map_without] at hr ⊢
    split at hr
    · next c h1 =>
      have e1 := contains_up hO he hx.1 hk h1
      split at hr
      · next zs h2 =>
        obtain ⟨zs', h3, e2⟩ := ih h2
        split at hr
        · next hc =>
          cases hr
          exact ⟨_, h3, (e1.and e2).mono fun f e => by simp only [e.1, e.2, hc, dite_true]⟩
        · next hc =>
          cases hr
          exact ⟨_, .cons hx h3, (e1.and e2).mono fun f e => by simp [e.1, e.2, hc]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr

theorem map_take_up (he : EqUp O Ps P b fuel R) {d d' : Value} (hd : R' d d')
    {xs xs' : List MapEntry} (h : Each (EntryRel R R') xs xs') {ks ks' : List Value}
    (hk : Each R ks ks') : ∀ {acc acc' ys : List MapEntry}, Each (EntryRel R R') acc acc' →
      map_take O Ps fuel acc ks xs d = .Ok ys →
      ∃ ys', Each (EntryRel R R') ys ys' ∧
        Up b fuel fun f => map_take O P f acc' ks' xs' d' = .Ok ys' := by
  induction hk with
  | nil =>
    intro acc acc' ys ha hr
    simp only [map_take] at hr ⊢
    cases hr
    exact ⟨_, ha, .pure fun _ => rfl⟩
  | cons hk _ ih =>
    intro acc acc' ys ha hr
    simp only [map_take] at hr ⊢
    split at hr
    · next w h1 =>
      obtain ⟨w', hw, e1⟩ := map_get_up hO he hk hd h h1
      split at hr
      · next acc2 h2 =>
        obtain ⟨acc2', h3, e2⟩ := map_put_up he hk hw ha h2
        obtain ⟨ys', h4, e3⟩ := ih h3 hr
        exact ⟨ys', h4, ((e1.and e2).and e3).mono fun f e => by simp only [e.1.1, e.1.2, e.2]⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr

theorem same_entries_up (he : EqUp O Ps P b fuel R) (he' : EqUp O Ps P b fuel R')
    {d d' u u' : Value} (hd : R' d d') (hu : R' u u') {xs xs' ys ys' : List MapEntry}
    (hx : Each (EntryRel R R') xs xs') (hy : Each (EntryRel R R') ys ys')
    {ks ks' : List MapEntry} (hk : Each (EntryRel R R') ks ks') : ∀ {r : Bool},
      O.same_entries Ps fuel ks xs d ys u = .Ok r →
      Up b fuel fun f => O.same_entries P f ks' xs' d' ys' u' = .Ok r := by
  induction hk with
  | nil =>
    intro r hr
    rw [hO.same_entries] at hr
    exact .pure fun f => by rw [hO.same_entries]; exact hr
  | @cons e e' ks ks' hk _ ih =>
    cases e with
    | MapEntry k v =>
    cases e' with
    | MapEntry k' v' =>
    intro r hr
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
          · next o h4 =>
            exact (((e1.and e2).and e3).and (ih h4)).mono fun f e => by
              rw [hO.same_entries]; simp only [e.1.1.1, e.1.1.2, e.1.2, e.2]; exact hr
          · cases hr
          · cases hr
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr

/-- Maps whose keys and values relate are equal in `P` when they are in `Ps`. -/
theorem map_eq_up (he : EqUp O Ps P b fuel R) (he' : EqUp O Ps P b fuel R')
    {d d' u u' : Value} (hd : R' d d') (hu : R' u u') {xs xs' ys ys' : List MapEntry}
    (hx : Each (EntryRel R R') xs xs') (hy : Each (EntryRel R R') ys ys')
    (t t1 t' t1' s s1 s' s1' : Ty) (hk : keysInf Ps t = true) (hk' : keysInf P t' = true)
    {r : Bool} (hr : O.value_eq Ps fuel (.MapV t t1 xs d) (.MapV s s1 ys u) = .Ok r) :
    Up b fuel fun f => O.value_eq P f (.MapV t' t1' xs' d') (.MapV s' s1' ys' u') = .Ok r := by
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
          exact ((e1.and e2).and (same_entries_up hO he he' hd hu hx hy hy hr)).mono fun f e => by
            rw [hO.value_eq]; simp only [e.1.1, hc, dite_true, e.1.2, hl]; exact e.2
        · next hl =>
          exact (e1.and e2).mono fun f e => by
            rw [hO.value_eq]; simp only [e.1, hc, dite_true, e.2, hl]; exact hr
      · cases hr
      · cases hr
    · next hc =>
      rw [keys_cover_keysInf hk] at hr
      exact e1.mono fun f e => by
        rw [hO.value_eq]; simp only [e, hc, keys_cover_keysInf hk']; exact hr
  · cases hr
  · cases hr

end Inox.SetOps
