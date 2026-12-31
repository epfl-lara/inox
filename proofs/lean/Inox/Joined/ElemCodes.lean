/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.CanonK
import all Inox.Semantics

@[expose] public section


/-!
# What elements are lowered to reads no codes

The values of a kind of elements hold no function values, so what they are lowered to doesn't depend
on the codes of these (`vk_elK_codes`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

section Own
open Own
variable {K : CMap} {C C' : Codes} {CT CT' : DCodes} {E : Id → Bool}

theorem rels_elK {R R' : LK → Value → Value → Prop}
    (h : ∀ k v v', elK E k = true → R k v v' → R' k v v') :
    ∀ {ks : List LK} {vs vs' : List Value}, elKs E ks = true → Own.Rels R ks vs vs' → Own.Rels R' ks vs vs'
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, hk, hr => by
    simp only [elKs, Bool.and_eq_true] at hk
    exact ⟨h _ _ _ hk.1 hr.1, rels_elK h hk.2 hr.2⟩
  | [], [], _ :: _, _, hs | [], _ :: _, _, _, hs | _ :: _, [], _, _, hs
  | _ :: _, _ :: _, [], _, hs => hs.elim

/-- `vk_elK_codes` for the relation of constructions to those of their own fields. -/
theorem own_elK_codes (hE : ElCtors E K.kinds) {k : LK} (hk : elK E k = true) {v v' : Value}
    (h : Own.VK K C k v v' CT) : Own.VK K C' k v v' CT' := by
  refine Own.vk_ind (M := fun k v v' => elK E k = true → Own.VK K C' k v v' CT') ?_ h hk
  intro k v v' h hk
  cases k <;> simp only [elK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case data s =>
    cases h with
    | mk hc hks hr =>
      exact Own.vk_data.mpr (.mk hc hks (rels_elK (fun _ _ _ hk h => h.2 hk) (hE.2 _ _ _ _ hks hk) hr))
  case tuple ks =>
    cases v <;> cases v' <;> try exact h.elim
    exact Own.vks_rels.mpr (rels_elK (fun _ _ _ hk h => h.2 hk) hk h)
  case mset A e =>
    cases v <;> cases v' <;> try exact h.elim
    exact pm_mono (fun _ _ h => h.2 hk) h
  case mmap A B k w =>
    cases v <;> cases v' <;> try exact h.elim
    simp only [Own.VKF] at h
    simp only [Own.VK]
    exact ⟨h.1, mapLooks_mono (fun _ _ h => h.2 hk.1.1) (fun _ _ h => h.2 hk.2) h.2⟩
  all_goals exact h

end Own

/-- **What a value of a kind of elements is lowered to is that at any codes of function values**
with the same representatives of the constructions of quotients. -/
theorem vk_elK_codes {K : CMap} {C C' : Codes} {CT CT' : DCodes} {E : Id → Bool}
    (hE : ElCtors E K.kinds) (hrep : C.rep = C'.rep) {k : LK} (hk : elK E k = true) {v v' : Value}
    (h : VK K C k v v' CT) : VK K C' k v v' CT' :=
  let ⟨w, r, h⟩ := vk_rep.mp h
  vk_rep.mpr ⟨w, hrep ▸ r, own_elK_codes hE hk h⟩

end Inox.Joined
