/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.CycleBlock
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The terms that equalities make the same, by numbers

`eqCloseLoop` follows the equalities among some literals from a term, and compares the terms of all of these
with those that it has reached, at each step. `NumTab.same` does so with a number for each term. A `NumTab`
keeps the numbers that it has given when it gets more terms, so that those of the pairs that many searches
share are given once.
-/

namespace Inox.Rules

open Eo SmtEval Smtm

section
variable {α β : Type} [BEq α] [BEq β]

/-- `eqStepTerms` for any type. -/
def eqStepG (pairs : List (α × α)) (acc : List α) : List α :=
  (acc ++ pairs.flatMap fun p =>
    if acc.contains p.1 then [p.2] else if acc.contains p.2 then [p.1] else []).eraseDups

/-- `eqCloseLoop` for any type. -/
def eqCloseG (pairs : List (α × α)) : Nat → List α → List α
  | 0, acc => acc
  | n + 1, acc =>
    let next := eqStepG pairs acc
    if next.length == acc.length then acc else eqCloseG pairs n next

variable [LawfulBEq α] [LawfulBEq β]

theorem contains_map_of {f : α → β} {l : List α} {x : α} (h : ∀ y ∈ l, f y = f x → y = x) :
    (l.map f).contains (f x) = l.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨y, hy, he⟩ => h y hy he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem eraseDups_map {f : α → β} : ∀ (n : Nat) (l : List α), l.length ≤ n →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).eraseDups = l.eraseDups.map f
  | _, [], _, _ => rfl
  | n + 1, a :: l, hn, h => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map]
    have hp : l.filter ((fun b => !b == f a) ∘ f) = l.filter fun b => !b == a := by
      refine List.filter_congr fun x hx => ?_
      simp only [Function.comp_apply]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨h x (List.mem_cons_of_mem _ hx) a List.mem_cons_self, fun e => e ▸ rfl⟩
    rw [hp, eraseDups_map n _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hn))
      fun x hx y hy => h x (List.mem_cons_of_mem _ (List.mem_of_mem_filter hx)) y
        (List.mem_cons_of_mem _ (List.mem_of_mem_filter hy))]

theorem mem_eqStepG {pairs : List (α × α)} {acc : List α} {x : α} (h : x ∈ eqStepG pairs acc) :
    x ∈ acc ∨ ∃ p ∈ pairs, x = p.1 ∨ x = p.2 := by
  rcases List.mem_append.mp (List.mem_eraseDups.mp h) with h | h
  · exact .inl h
  · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
    split at h
    · exact .inr ⟨p, hp, .inr (List.mem_singleton.mp h)⟩
    · split at h
      · exact .inr ⟨p, hp, .inl (List.mem_singleton.mp h)⟩
      · cases h

/-- Numbering the terms by `f`, which `g` undoes on those of `P`, doesn't change what is reached. -/
theorem eqCloseG_map {f : α → β} {g : β → α} {P : α → Prop} (hg : ∀ x, P x → g (f x) = x)
    {pairs : List (α × α)} (hp : ∀ p ∈ pairs, P p.1 ∧ P p.2) : ∀ (n : Nat) {acc : List α}, (∀ x ∈ acc, P x) →
      (eqCloseG (pairs.map fun p => (f p.1, f p.2)) n (acc.map f)).map g = eqCloseG pairs n acc
  | 0, acc, ha => by
    simp only [eqCloseG, List.map_map]
    exact (List.map_congr_left fun x hx => hg x (ha x hx)).trans (List.map_id _)
  | n + 1, acc, ha => by
    have inj : ∀ {x y}, P x → P y → f x = f y → x = y := fun hx hy e => by rw [← hg _ hx, e, hg _ hy]
    have hs : eqStepG (pairs.map fun p => (f p.1, f p.2)) (acc.map f) = (eqStepG pairs acc).map f := by
      unfold eqStepG
      rw [← eraseDups_map _ _ (Nat.le_refl _) ?_]
      · rw [List.map_append, List.flatMap_map, List.map_flatMap]
        refine congrArg _ (congrArg _ (List.flatMap_congr fun p hpm => ?_))
        simp only [contains_map_of fun y hy => inj (ha y hy) (hp p hpm).1,
          contains_map_of fun y hy => inj (ha y hy) (hp p hpm).2]
        split
        · rfl
        · split <;> rfl
      · have hm : ∀ x ∈ acc ++ pairs.flatMap (fun p => if acc.contains p.1 then [p.2] else
            if acc.contains p.2 then [p.1] else []), P x := fun x hx => by
          rcases mem_eqStepG (List.mem_eraseDups.mpr hx) with h | ⟨p, hpm, rfl | rfl⟩
          · exact ha x h
          · exact (hp p hpm).1
          · exact (hp p hpm).2
        exact fun x hx y hy => inj (hm x hx) (hm y hy)
    unfold eqCloseG
    simp only [hs, List.length_map]
    split
    · rw [List.map_map]
      exact (List.map_congr_left fun x hx => hg x (ha x hx)).trans (List.map_id _)
    · refine eqCloseG_map hg hp n fun x hx => ?_
      rcases mem_eqStepG hx with h | ⟨p, hpm, rfl | rfl⟩
      · exact ha x h
      · exact (hp p hpm).1
      · exact (hp p hpm).2

end

theorem eqCloseLoop_eq_G (pairs : List (SmtTerm × SmtTerm)) : ∀ n acc,
    eqCloseLoop pairs n acc = eqCloseG pairs n acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [eqCloseLoop, eqCloseG, eqCloseLoop_eq_G pairs n]
    rfl

/-- A term that is in none of the pairs is only the same as itself. -/
theorem eqCloseG_none {α : Type} [BEq α] [LawfulBEq α] {pairs : List (α × α)} {t : α}
    (h : ∀ p ∈ pairs, p.1 ≠ t ∧ p.2 ≠ t) : ∀ n, eqCloseG pairs n [t] = [t]
  | 0 => rfl
  | n + 1 => by
    have hs : eqStepG pairs [t] = [t] := by
      unfold eqStepG
      rw [List.flatMap_eq_nil_iff.mpr fun p hp => ?_]
      · simp [List.eraseDups_cons]
      · have h1 : [t].contains p.1 = false := by simpa using (h p hp).1
        have h2 : [t].contains p.2 = false := by simpa using (h p hp).2
        simp only [h1, h2, Bool.false_eq_true, ite_false]
    simp only [eqCloseG, hs, List.length_singleton, BEq.rfl, ite_true]

/-- Numbers for some terms, with the term of each. -/
structure NumTab where
  terms : Array SmtTerm
  num : @Std.HashMap SmtTerm Nat smtBEq _
  ok : ∀ (t : SmtTerm) (i : Nat), num[t]? = some i → terms[i]? = some t

namespace NumTab

/-- No terms. -/
def empty : NumTab := ⟨#[], ∅, by simp⟩

theorem ok_insert (T : NumTab) (t u : SmtTerm) (i : Nat)
    (hu : (T.num.insert t T.terms.size)[u]? = some i) : (T.terms.push t)[i]? = some u := by
  rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
    (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)] at hu
  split at hu
  · next he =>
    cases hu
    rw [← (smtBEq_iff _ _).mp he]
    simp
  · have := T.ok u i hu
    rw [Array.getElem?_push, this]
    split
    · next hi =>
      rw [hi] at this
      simp at this
    · rfl

/-- `T` with a number for `t`, and this number. -/
def add (T : NumTab) (t : SmtTerm) : NumTab × Nat :=
  match T.num[t]? with
  | some i => (T, i)
  | none => (⟨T.terms.push t, T.num.insert t T.terms.size, T.ok_insert t⟩, T.terms.size)

/-- `T'` has the numbers of `T`. -/
def Le (T T' : NumTab) : Prop := ∀ (t : SmtTerm) (i : Nat), T.num[t]? = some i → T'.num[t]? = some i

theorem Le.refl (T : NumTab) : T.Le T := fun _ _ h => h

theorem Le.trans {T T' T'' : NumTab} (h : T.Le T') (h' : T'.Le T'') : T.Le T'' := fun t i hi => h' t i (h t i hi)

theorem add_spec (T : NumTab) (t : SmtTerm) : T.Le (T.add t).1 ∧ (T.add t).1.num[t]? = some (T.add t).2 := by
  unfold add
  split
  · next i h => exact ⟨.refl T, h⟩
  · next h =>
    refine ⟨fun u i hu => ?_, ?_⟩
    · show (T.num.insert t T.terms.size)[u]? = some i
      rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
        (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
      split
      · next he => rw [← (smtBEq_iff _ _).mp he, h] at hu; cases hu
      · exact hu
    · show (T.num.insert t T.terms.size)[t]? = some T.terms.size
      rw [@Std.HashMap.getElem?_insert _ _ smtBEq _ _ (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
        (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful)]
      simp

/-- `T` with numbers for the terms of the pairs `ps`, and these numbers. -/
def addPairs (T : NumTab) : List (SmtTerm × SmtTerm) → NumTab × List (Nat × Nat)
  | [] => (T, [])
  | p :: ps =>
    let a := T.add p.1
    let b := a.1.add p.2
    let r := b.1.addPairs ps
    (r.1, (a.2, b.2) :: r.2)

/-- `ns` are the numbers of the pairs `ps`. -/
def Of (T : NumTab) : List (SmtTerm × SmtTerm) → List (Nat × Nat) → Prop
  | [], [] => True
  | p :: ps, n :: ns => (T.num[p.1]? = some n.1 ∧ T.num[p.2]? = some n.2) ∧ T.Of ps ns
  | _, _ => False

theorem Of.mono {T T' : NumTab} (h : T.Le T') : ∀ {ps ns}, T.Of ps ns → T'.Of ps ns
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h _ _ h1, h _ _ h2⟩, h3.mono h⟩

theorem Of.append {T : NumTab} : ∀ {ps ns ps' ns'}, T.Of ps ns → T.Of ps' ns' → T.Of (ps ++ ps') (ns ++ ns')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h1, h2⟩, h => ⟨h1, h2.append h⟩

theorem Of.length {T : NumTab} : ∀ {ps ns}, T.Of ps ns → ns.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) h.length

theorem addPairs_spec (T : NumTab) : ∀ (ps : List (SmtTerm × SmtTerm)),
    T.Le (T.addPairs ps).1 ∧ (T.addPairs ps).1.Of ps (T.addPairs ps).2
  | [] => ⟨.refl T, trivial⟩
  | p :: ps => by
    have ha := T.add_spec p.1
    have hb := (T.add p.1).1.add_spec p.2
    have hr := ((T.add p.1).1.add p.2).1.addPairs_spec ps
    exact ⟨ha.1.trans (hb.1.trans hr.1), ⟨hr.1 _ _ (hb.1 _ _ ha.2), hr.1 _ _ hb.2⟩, hr.2⟩

/-- `eqCloseLoop` from the term `t`, where `ns` are the numbers of the pairs. -/
def same (T : NumTab) (ns : List (Nat × Nat)) (n : Nat) (t : SmtTerm) : List SmtTerm :=
  match T.num[t]? with
  | some i => (eqCloseG ns n [i]).map fun i => T.terms.getD i .None
  | none => [t]

theorem Of.same {T : NumTab} {ps : List (SmtTerm × SmtTerm)} {ns : List (Nat × Nat)} (h : T.Of ps ns) (n : Nat)
    (t : SmtTerm) : T.same ns n t = eqCloseLoop ps n [t] := by
  let f : SmtTerm → Nat := fun t => (T.num[t]?).getD 0
  have hp : ∀ {ps ns}, T.Of ps ns →
      ns = ps.map (fun p => (f p.1, f p.2)) ∧
        ∀ p ∈ ps, (∃ i, T.num[p.1]? = some i) ∧ ∃ i, T.num[p.2]? = some i := by
    intro ps
    induction ps with
    | nil =>
      intro ns h
      cases ns with
      | nil => simp
      | cons => cases h
    | cons p ps ih =>
      intro ns h
      cases ns with
      | nil => cases h
      | cons n ns =>
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨h4, h5⟩ := ih h3
        refine ⟨?_, fun q hq => ?_⟩
        · rw [List.map_cons, ← h4]
          simp [f, h1, h2]
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨⟨_, h1⟩, _, h2⟩
          · exact h5 q hq
  obtain ⟨hns, hps⟩ := hp h
  rw [eqCloseLoop_eq_G]
  unfold NumTab.same
  split
  · next i hi =>
    have hf : f t = i := by simp [f, hi]
    subst hns
    rw [← hf]
    refine eqCloseG_map (f := f) (g := fun i => T.terms.getD i .None) (P := fun x => ∃ i, T.num[x]? = some i)
      (fun x ⟨i, hx⟩ => ?_) hps n (acc := [t]) fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨i, hi⟩
    simp [f, hx, Array.getD_eq_getD_getElem?, T.ok x i hx]
  · next hn =>
    refine (eqCloseG_none (fun p hpm => ⟨fun e => ?_, fun e => ?_⟩) n).symm
    · obtain ⟨i, hi⟩ := (hps p hpm).1
      rw [e, hn] at hi
      cases hi
    · obtain ⟨i, hi⟩ := (hps p hpm).2
      rw [e, hn] at hi
      cases hi

end NumTab

end Inox.Rules
