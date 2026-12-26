/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The different subterms of terms

`(ts.flatMap subterms).eraseDups` compares each subterm of the terms `ts` with all different ones, and
goes through a subterm as often as it occurs. `subtermsOf ts` is the same list, but it keeps the
terms in a table, and skips the subterms of a term that it has. The compiler uses it for
`distinctSubterms` (`distinctSubterms_eq`).
-/

namespace Inox.Fresh

open Eo SmtEval Smtm Inox.Extend

/-- The different subterms of the terms `ts`, in the order of their first occurrences. -/
@[reducible] def distinctSubterms (ts : List SmtTerm) : List SmtTerm := (ts.flatMap subterms).eraseDups

/-- The terms so far, the last one first, with a table of them. -/
structure Seen where
  tab : LitMap := ∅
  list : List SmtTerm := []

/-- The table of `s` has the terms of its list. -/
def Seen.Ok (s : Seen) : Prop := ∀ t, s.tab[t]?.isSome = s.list.contains t

/-- `s` with the subterms of `t` that it doesn't have. -/
def addSubterms (t : SmtTerm) (s : Seen) : Seen :=
  if s.tab[t]?.isSome then s else
    (argsOf t).attach.foldl (fun s ⟨a, _⟩ => addSubterms a s) ⟨s.tab.insert t true, t :: s.list⟩
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-- `distinctSubterms`, with the terms in a table. -/
def subtermsOf (ts : List SmtTerm) : List SmtTerm :=
  (ts.foldl (fun s t => addSubterms t s) {}).list.reverse

/-- The terms of `ts` that `acc` doesn't have, each once, before `acc`, the last one first. -/
def insNew (acc ts : List SmtTerm) : List SmtTerm :=
  ts.foldl (fun acc t => if acc.contains t then acc else t :: acc) acc

theorem eraseDups_loop : ∀ (ts acc : List SmtTerm),
    List.eraseDupsBy.loop (· == ·) ts acc = (insNew acc ts).reverse
  | [], _ => rfl
  | t :: ts, acc => by
    unfold List.eraseDupsBy.loop
    rw [insNew, List.foldl_cons, ← List.contains_eq_any_beq]
    cases h : acc.contains t
    · exact eraseDups_loop ts (t :: acc)
    · exact eraseDups_loop ts acc

theorem insNew_append (acc ts us : List SmtTerm) : insNew acc (ts ++ us) = insNew (insNew acc ts) us :=
  List.foldl_append

theorem mem_insNew : ∀ {ts acc : List SmtTerm} {x : SmtTerm}, x ∈ insNew acc ts ↔ x ∈ acc ∨ x ∈ ts
  | [], _, _ => by simp [insNew]
  | t :: ts, acc, x => by
    have h := @mem_insNew ts (if acc.contains t then acc else t :: acc) x
    rw [insNew, List.foldl_cons]
    refine h.trans ?_
    by_cases ht : t ∈ acc
    · simp only [List.contains_iff_mem.mpr ht, ite_true, List.mem_cons]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | rfl | h) <;> simp [*]
    · simp only [List.contains_iff_mem, ht, ite_false, List.mem_cons]
      tauto

theorem insNew_of_subset : ∀ {ts acc : List SmtTerm}, (∀ x ∈ ts, x ∈ acc) → insNew acc ts = acc
  | [], _, _ => rfl
  | t :: ts, acc, h => by
    rw [insNew, List.foldl_cons, List.contains_iff_mem.mpr (h t List.mem_cons_self)]
    exact insNew_of_subset fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem mem_subterms_self (t : SmtTerm) : t ∈ subterms t := by
  unfold subterms; exact List.mem_cons_self

theorem subterms_eq (t : SmtTerm) : subterms t = t :: (argsOf t).flatMap subterms := by
  rw [subterms]
  congr 1
  exact List.flatMap_subtype (g := subterms) (fun _ _ => rfl) |>.trans (by simp)

theorem subterms_trans {t : SmtTerm} : ∀ {x y : SmtTerm}, x ∈ subterms t → y ∈ subterms x →
    y ∈ subterms t := by
  induction h : sizeOf t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    intro x y hx hy
    rw [subterms_eq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      rw [subterms_eq]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨a, ha, ih (sizeOf a) (h ▸ argsOf_lt ha) rfl hx hy⟩)

/-- `acc` has the subterms of its terms that are not larger than `n`. -/
def ClosedTo (n : Nat) (acc : List SmtTerm) : Prop :=
  ∀ x ∈ acc, sizeOf x ≤ n → ∀ y ∈ subterms x, y ∈ acc

theorem ClosedTo.insNew {n : Nat} {acc : List SmtTerm} (h : ClosedTo n acc) (t : SmtTerm) :
    ClosedTo n (insNew acc (subterms t)) := fun x hx hn y hy =>
  mem_insNew.mpr ((mem_insNew.mp hx).imp (fun hx => h x hx hn y hy) fun hx => subterms_trans hx hy)

theorem addSubterms_spec (t : SmtTerm) : ∀ {s : Seen}, s.Ok → ClosedTo (sizeOf t) s.list →
    (addSubterms t s).Ok ∧ (addSubterms t s).list = insNew s.list (subterms t) := by
  induction h : sizeOf t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    intro s hs hc
    unfold addSubterms
    split
    · next ht =>
      rw [hs, List.contains_iff_mem] at ht
      exact ⟨hs, (insNew_of_subset (hc t ht (le_of_eq h))).symm⟩
    · next ht =>
      rw [hs, Bool.not_eq_true] at ht
      have hfold : ∀ (as : List SmtTerm), (∀ a ∈ as, sizeOf a < n) → ∀ {s : Seen}, s.Ok →
          (∀ m < n, ClosedTo m s.list) →
          (as.foldl (fun s a => addSubterms a s) s).Ok ∧
            (as.foldl (fun s a => addSubterms a s) s).list = insNew s.list (as.flatMap subterms) := by
        intro as
        induction as with
        | nil => exact fun _ _ hs _ => ⟨hs, rfl⟩
        | cons a as iha =>
          intro ha s hs hc
          obtain ⟨h1, h2⟩ := ih (sizeOf a) (ha a List.mem_cons_self) a rfl hs
            (hc _ (ha a List.mem_cons_self))
          obtain ⟨h3, h4⟩ := iha (fun x hx => ha x (List.mem_cons_of_mem _ hx)) h1
            (fun m hm => h2 ▸ (hc m hm).insNew a)
          refine ⟨h3, ?_⟩
          rw [List.foldl_cons, h4, h2, List.flatMap_cons, insNew_append]
      have hs' : Seen.Ok ⟨s.tab.insert t true, t :: s.list⟩ := fun x => by
        have := hs x
        rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _]
        by_cases hx : t = x
        · subst hx; simp
        · have h1 : (@BEq.beq _ smtBEq t x) = false := by
            rw [Bool.eq_false_iff, ne_eq, smtBEq_iff]; exact hx
          have h2 : ¬ x = t := fun e => hx e.symm
          simp [h1, h2, this]
      have := hfold (argsOf t) (fun a ha => h ▸ argsOf_lt ha) hs' fun m hm x hx hxm y hy => by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact List.mem_cons_of_mem _ (hc x hx (by omega) y hy)
      rw [List.foldl_subtype (g := fun s a => addSubterms a s) (fun _ _ _ => rfl),
        List.unattach_attach, subterms_eq, insNew, List.foldl_cons, ht]
      exact this

theorem foldl_addSubterms : ∀ (ts : List SmtTerm) {s : Seen}, s.Ok → (∀ n, ClosedTo n s.list) →
    (ts.foldl (fun s t => addSubterms t s) s).Ok ∧
      (ts.foldl (fun s t => addSubterms t s) s).list = insNew s.list (ts.flatMap subterms)
  | [], _, h, _ => ⟨h, rfl⟩
  | t :: ts, s, hs, hc => by
    obtain ⟨h1, h2⟩ := addSubterms_spec t hs (hc _)
    obtain ⟨h3, h4⟩ := foldl_addSubterms ts h1 fun n => h2 ▸ (hc n).insNew t
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, List.flatMap_cons, insNew_append]

theorem foldl_addSubterms_nil (ts : List SmtTerm) : (ts.foldl (fun s t => addSubterms t s) {}).Ok ∧
    (ts.foldl (fun s t => addSubterms t s) {}).list = insNew [] (ts.flatMap subterms) :=
  foldl_addSubterms ts (fun t => by simp) fun _ _ hx => absurd hx List.not_mem_nil

@[csimp] theorem distinctSubterms_eq : @distinctSubterms = @subtermsOf := by
  funext ts
  rw [subtermsOf, (foldl_addSubterms_nil ts).2]
  exact eraseDups_loop _ _

/-- The table of the subterms of the terms `ts`. -/
def subtermTab (ts : List SmtTerm) : LitMap := (ts.foldl (fun s t => addSubterms t s) {}).tab

theorem subtermTab_get (ts : List SmtTerm) (t : SmtTerm) :
    (subtermTab ts)[t]?.isSome = (ts.flatMap subterms).contains t := by
  obtain ⟨h1, h2⟩ := foldl_addSubterms_nil ts
  rw [subtermTab, h1 t, h2, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_insNew]
  simp

theorem insNew_reverse : ∀ (ts acc b : List SmtTerm),
    insNew acc (insNew b ts).reverse = insNew (insNew acc b.reverse) ts
  | [], _, _ => rfl
  | t :: ts, acc, b => by
    have h1 : insNew b (t :: ts) = insNew (if b.contains t then b else t :: b) ts := rfl
    have h2 : insNew (insNew acc b.reverse) (t :: ts) =
        insNew (insNew (insNew acc b.reverse) [t]) ts := insNew_append _ [t] ts
    rw [h1, h2]
    split
    · next h =>
      rw [insNew_reverse ts, insNew_of_subset (ts := [t])]
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact mem_insNew.mpr (.inr (List.mem_reverse.mpr (List.contains_iff_mem.mp h)))
    · rw [insNew_reverse ts, List.reverse_cons, insNew_append]

theorem eraseDups_filter (p : SmtTerm → Bool) (ts : List SmtTerm) :
    (ts.filter p).eraseDups = ts.eraseDups.filter p := by
  have h : ∀ (ts acc : List SmtTerm), insNew (acc.filter p) (ts.filter p) = (insNew acc ts).filter p := by
    intro ts
    induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro acc
      have h1 : insNew acc (t :: ts) = insNew (if acc.contains t then acc else t :: acc) ts := rfl
      rw [h1, ← ih, List.filter_cons]
      cases hp : p t
      · rw [ite_eq_right (by simp)]
        congr 1
        by_cases ht : t ∈ acc <;> simp [ht, hp]
      · have h2 : ∀ (b : List SmtTerm), insNew b (t :: ts.filter p) =
            insNew (if b.contains t then b else t :: b) (ts.filter p) := fun _ => rfl
        rw [ite_eq_left rfl, h2]
        congr 1
        by_cases ht : t ∈ acc <;> simp [ht, hp]
  exact (eraseDups_loop _ _).trans ((congrArg List.reverse (h ts [])).trans
    (List.filter_reverse.symm.trans (congrArg _ (eraseDups_loop _ _).symm)))

/-- The different subterms of terms, those of each made different first. -/
theorem eraseDups_flatMap_subterms (ts : List SmtTerm) :
    (ts.flatMap fun t => (subterms t).eraseDups).eraseDups = distinctSubterms ts := by
  have h : ∀ (ts acc : List SmtTerm), insNew acc (ts.flatMap fun t => (subterms t).eraseDups) =
      insNew acc (ts.flatMap subterms) := by
    intro ts
    induction ts with
    | nil => exact fun _ => rfl
    | cons t ts ih =>
      intro acc
      have h1 : (subterms t).eraseDups = (insNew [] (subterms t)).reverse := eraseDups_loop _ _
      rw [List.flatMap_cons, List.flatMap_cons, insNew_append, insNew_append, h1, insNew_reverse, ih]
      rfl
  exact (eraseDups_loop _ _).trans ((congrArg List.reverse (h ts [])).trans (eraseDups_loop _ _).symm)

end Inox.Fresh
