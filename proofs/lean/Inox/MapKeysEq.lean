/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MapKeys
public import Inox.SetOps
public import Inox.EncTypes
import all Inox.Semantics

@[expose] public section

/-!
# Maps whose key types the input and the encoded program count alike

Maps whose keys and values relate are equal in the encoded program when they are in the input,
where the programs count the types of their keys alike (`map_eq_count`), as they do where the
encoder keeps the counts of all types (`CountsKept`).
-/

namespace Inox.Semantics

open Inox.Bags Inox.Encoded

/-- The encoded program `P` counts what the encoder makes of every type as the input `Ps` counts the
type, so that maps whose keys and values relate compare alike in both (`map_eq_count`). -/
def CountsKept (N : Names) (Ps P : Program) : Prop :=
  ∀ t t', erase t' = encTy N (erase t) → sameCount Ps P t t'

end Inox.Semantics

namespace Inox.SetOps

open Inox.Semantics

section
variable {α : Type} {R R' : Value → Value → Prop}

theorem Each.append : ∀ {xs xs' ys ys' : List MapEntry}, Each (EntryRel R R') xs xs' →
    Each (EntryRel R R') ys ys' →
    Each (EntryRel R R') (append_entries xs ys) (append_entries xs' ys')
  | _, _, _, _, .nil, hy => by simp only [append_entries]; exact hy
  | _ :: _, _ :: _, _, _, .cons h hr, hy => by
    simp only [append_entries]; exact .cons h (Each.append hr hy)
end

variable {O : Oracle} (hO : O.Sound) {Ps P : Program} {b : Prop} {fuel : Int}
  {R R' : Value → Value → Prop}
include hO

theorem distinct_keys_up (he : EqUp O Ps P b fuel R) {es es' : List MapEntry}
    (hy : Each (EntryRel R R') es es') : ∀ {acc acc' : List Value}, Each R acc acc' →
    ∀ {m : Int}, distinct_keys O Ps fuel acc es = .Ok m →
      Up b fuel fun f => distinct_keys O P f acc' es' = .Ok m := by
  induction hy with
  | nil =>
    intro acc acc' _ m hm
    rw [distinct_keys] at hm; exact .pure fun f => by rw [distinct_keys]; exact hm
  | @cons e e' es es' hy _ ih =>
    cases e with
    | MapEntry k v =>
    cases e' with
    | MapEntry k' v' =>
    intro acc acc' hacc m hm
    rw [distinct_keys] at hm
    split at hm
    · next c hc =>
      have e1 := contains_up hO he hy.1 hacc hc
      split at hm
      · next hct =>
        exact (e1.and (ih hacc hm)).mono fun f e => by
          rw [distinct_keys]; simp only [e.1, hct, dite_true]; exact e.2
      · next hct =>
        split at hm
        · next m' hm' =>
          exact (e1.and (ih (.cons hy.1 hacc) hm')).mono fun f e => by
            rw [distinct_keys]; simp only [e.1, hct, e.2]; exact hm
        · cases hm
        · cases hm
    · cases hm
    · cases hm

/-- Where the programs count the key types alike, the keys of maps that relate cover them in `P`
when they do in `Ps`. -/
theorem keys_cover_up (he : EqUp O Ps P b fuel R) {t t' : Ty} (hs : sameCount Ps P t t')
    {xs xs' ys ys' : List MapEntry} (hx : Each (EntryRel R R') xs xs')
    (hy : Each (EntryRel R R') ys ys') {r : Bool} (hr : keys_cover O Ps fuel t xs ys = .Ok r) :
    Up b fuel fun f => keys_cover O P f t' xs' ys' = .Ok r := by
  cases Ps with
  | Program fs cs ss is fe ft =>
  cases P with
  | Program fs' cs' ss' is' fe' ft' =>
  simp only [sameCount] at hs
  simp only [keys_cover] at hr ⊢
  simp only [← hs]
  split at hr
  · exact .pure fun _ => hr
  · next n _ =>
    split at hr
    · next m hm =>
      exact (distinct_keys_up hO he (hx.append hy) .nil hm).mono fun f e => by simp only [e]; exact hr
    · cases hr
    · cases hr

/-- Maps whose keys and values relate are equal in `P` when they are in `Ps`, where the programs count
the types of their keys alike. -/
theorem map_eq_count (he : EqUp O Ps P b fuel R) (he' : EqUp O Ps P b fuel R')
    {d d' u u' : Value} (hd : R' d d') (hu : R' u u') {xs xs' ys ys' : List MapEntry}
    (hx : Each (EntryRel R R') xs xs') (hy : Each (EntryRel R R') ys ys')
    (t t1 t' t1' s s1 s' s1' : Ty) (hs : sameCount Ps P t t')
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
      split at hr
      · next a h2 =>
        have e2 := keys_cover_up hO he hs hx hy h2
        split at hr
        · next ha =>
          split at hr
          · next l h3 =>
            have e3 := same_entries_up hO he he' hd hu hx hy hx h3
            split at hr
            · next hl =>
              exact (((e1.and e2).and e3).and (same_entries_up hO he he' hd hu hx hy hy hr)).mono
                fun f e => by
                  rw [hO.value_eq]; simp only [e.1.1.1, hc, e.1.1.2, ha, e.1.2, hl, dite_true]
                  exact e.2
            · next hl =>
              exact ((e1.and e2).and e3).mono fun f e => by
                rw [hO.value_eq]; simp only [e.1.1, hc, e.1.2, ha, e.2, hl, dite_true]; exact hr
          · cases hr
          · cases hr
        · next ha =>
          exact (e1.and e2).mono fun f e => by
            rw [hO.value_eq]; simp only [e.1, hc, e.2, ha]; exact hr
      · cases hr
      · cases hr
  · cases hr
  · cases hr

end Inox.SetOps
