/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientTypes
public import Inox.Simplified
import all Inox.Semantics

@[expose] public section


/-!
# A check of the kinds of quotients

The lowering of quotients asks that the datatypes whose equality is kept are read as sorts of the
input (`QuotKinds`), at the types of their fields (`KindTys`). `quotKindsB` checks this of the
finitely many constructors at type arguments that have a kind (`tab`) and of the kinds whose
equality is kept (`es`), and is sound for both (`quotKinds_of_check`, `kindTys_of_check`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (ctorSort fieldTys)

/-- The names of the constructors of a program. -/
def ctorNames : Program → List Id
  | .Program _ cs _ _ _ _ => cs.map fun | .Constructor c _ _ => c

/-- The constructors at type arguments that have a kind, with their instances and the kinds of their
fields, are those of `tab`. -/
def InTab (T : Id → List Ty → Option (Id × List LK)) (tab : List (Id × List Ty × Id × List LK)) :
    Prop :=
  ∀ c tps s ks, T c tps = some (s, ks) → (c, tps, s, ks) ∈ tab

/-- The check of an entry of the table of kinds: its instance is of the sort of its constructor, a
quotient is of `E` and has one field, and the constructors of the instances of `E` are at the type
arguments `D` of these, with fields of the kinds of `repKind`, that have the types of their kinds, whose sets say the types of their elements. -/
def quotEntryB (Ps : Program) (E : Id → Bool) (D : Id → List Ty) (σ : Id → Id) :
    Id × List Ty × Id × List LK → Bool
  | (c, tps, s, ks) =>
    (match ctorSort Ps c with | some s' => s' == σ s | none => false) &&
    ((sort_equality Ps c).isNone || (ks.length == 1 && E s)) &&
    (!E s || (match fieldTys Ps c tps with
        | some ts => tysEqB ts (ks.map (kindTy σ D))
        | none => false) && tysEqB tps (D s) && ks.all (repKind E) &&
      ks.all (setTags σ D))

/-- The check that an instance has all the constructors of its sort. -/
def quotAllB (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (D : Id → List Ty)
    (σ : Id → Id) (s : Id) : Bool :=
  (ctorNames Ps).all fun c => (match ctorSort Ps c with | some s' => s' != σ s | none => true) ||
    match T c (D s) with | some (s', _) => s' == s | none => false

/-- The check that constructors of different quotients have different equivalences. -/
def quotInjB (Ps : Program) : Bool :=
  (ctorNames Ps).all fun c => (ctorNames Ps).all fun d => c == d ||
    match sort_equality Ps c, sort_equality Ps d with
    | some f, some g => f != g
    | _, _ => true

/-- The check of the kinds of the quotients of the input. -/
def quotKindsB (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) (tab : List (Id × List Ty × Id × List LK)) (es : List Id) :
    Bool :=
  tab.all (quotEntryB Ps E D σ) && es.all (quotAllB Ps T D σ) && quotInjB Ps

theorem ctorNames_of_sort {Ps : Program} {c s : Id} (h : ctorSort Ps c = some s) :
    c ∈ ctorNames Ps := by
  cases Ps with
  | Program fs cs ss is eqm ft =>
  simp only [ctorSort] at h
  split at h
  · next hc =>
    obtain ⟨hm, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
    cases hk
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · cases h

theorem ctorNames_of_eq {Ps : Program} {c f : Id} (h : sort_equality Ps c = some f) :
    c ∈ ctorNames Ps := by
  cases Ps with
  | Program fs cs ss is eqm ft =>
  simp only [sort_equality] at h
  split at h
  · next hc =>
    obtain ⟨hm, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hc
    cases hk
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · cases h

section
variable {Ps : Program} {T : Id → List Ty → Option (Id × List LK)} {E : Id → Bool}
  {D : Id → List Ty} {σ : Id → Id} {tab : List (Id × List Ty × Id × List LK)} {es : List Id}

theorem quotKinds_of_check (hT : InTab T tab)
    (h : quotKindsB Ps T E D σ tab es = true) : QuotKinds Ps T E D σ := by
  simp only [quotKindsB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  refine ⟨fun c s tps ks hc hs => ?_, fun hc => ?_, fun {c f s tps ks} hf hc => ?_,
    fun {c f s tps ks} hf hc => ?_, fun {c d f} hc hd => ?_⟩
  · have := h1 _ (hT _ _ _ _ hc)
    simp only [quotEntryB, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    exact ⟨this.2.1.2, (tysEqB_eq this.2.1.1.2).symm⟩
  · have := h1 _ (hT _ _ _ _ hc)
    simp only [quotEntryB, Bool.and_eq_true] at this
    have h := this.1.1
    split at h
    · next h' => rw [h', eq_of_beq h]
    · cases h
  · have := h1 _ (hT _ _ _ _ hc)
    simp only [quotEntryB, Bool.and_eq_true, hf, Option.isNone_some, Bool.false_or, beq_iff_eq]
      at this
    exact this.1.2.1
  · have := h1 _ (hT _ _ _ _ hc)
    simp only [quotEntryB, Bool.and_eq_true, hf, Option.isNone_some, Bool.false_or, beq_iff_eq]
      at this
    exact this.1.2.2
  · simp only [quotInjB, List.all_eq_true] at h3
    have := h3 c (ctorNames_of_eq hc) d (ctorNames_of_eq hd)
    simp only [hc, hd, bne_self_eq_false, Bool.or_false, beq_iff_eq] at this
    exact this

theorem kindTys_of_check (hT : InTab T tab) (hes : ∀ s, E s = true → s ∈ es)
    (h : quotKindsB Ps T E D σ tab es = true) : KindTys Ps T E D σ := by
  simp only [quotKindsB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  refine ⟨fun hc hs => ?_, fun hc hs => ?_, fun {c s} hs hc => ?_⟩
  · have := h1 _ (hT _ _ _ _ hc)
    simp only [quotEntryB, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    have h := this.2.1.1.1
    split at h
    · next h' => rw [h', tysEqB_eq h]
    · cases h
  · have := h1 _ (hT _ _ _ _ hc)
    simp only [quotEntryB, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    exact this.2.2
  · have := h2 s (hes s hs)
    simp only [quotAllB, List.all_eq_true] at this
    have h := this c (ctorNames_of_sort hc)
    simp only [hc, bne_self_eq_false, Bool.false_or] at h
    split at h
    · next s' ks h' => exact ⟨ks, by rw [h', eq_of_beq h]⟩
    · cases h
end

end Inox.Lowered
