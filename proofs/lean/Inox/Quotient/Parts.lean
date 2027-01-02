/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Entries
import all Inox.Semantics

@[expose] public section


/-!
# The quotients of a program, one by one

The quotients of a program come from different places: those of its own, and those that the encoders
of sets, bags and reals make. Their values hold each other, as a bag of sets does, so that the
representations of each depend on those of the others. A `QuotientPart` is one of them: it gives its
representations from those of all quotients, which it only asks of smaller values, and proves the
laws of its equivalence from the laws of all. The representations of a program are then a fixpoint
(`RepOf`, `repOf_iff`), which exists as those of a value ask for smaller ones only, and satisfy what
the check asks of them: the laws (`laws_of_parts`), that they hold the representations of all typed
values (`typed_of_parts`) and that equal representations are of one class (`equal_of_parts`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The representations of quotients, of each equivalence at type arguments. -/
abbrev Reps := Id → List Ty → Value → Prop

section
variable {O : Oracle} {P : Program}

/-- The representations in a value of a shape are smaller than the value. -/
theorem hasS_reps {F : Id → List Ty → Option (List Shape)} {R R' : Reps} {S : Shape} {v : Value}
    (h : HasS O P F R S v) : (∀ f θ y, R f θ y → sizeOf y < sizeOf v → R' f θ y) →
      HasS O P F R' S v := by
  induction h with
  | base h hr_ => exact fun _ => .base h hr_
  | tuple hl _ ih =>
    exact fun hR => .tuple hl fun p hp => ih p hp fun f θ y h hs =>
      hR f θ y h (Nat.lt_trans hs (size_tuple (List.of_mem_zip (a := p.1) (b := p.2) hp).1))
  | set _ ih =>
    exact fun hR => .set fun x hx => ih x hx fun f θ y h hs =>
      hR f θ y h (Nat.lt_trans hs (size_set hx))
  | bag _ hd ih =>
    exact fun hR => .bag (fun x n hx => ih x n hx fun f θ y h hs =>
      hR f θ y h (Nat.lt_trans hs (size_bag hx))) hd
  | map _ _ _ ik hC tx ih1 ih2 ih3 =>
    exact fun hR => .map
      (fun x v hx => ih1 x v hx fun f θ y h hs => hR f θ y h (Nat.lt_trans hs (size_map_key hx)))
      (fun x v hx => ih2 x v hx fun f θ y h hs => hR f θ y h (Nat.lt_trans hs (size_map_val hx)))
      (ih3 fun f θ y h hs => hR f θ y h (Nat.lt_trans hs size_map_default)) ik hC tx
  | adt h1 h2 h3 h4 _ ih =>
    exact fun hR => .adt h1 h2 h3 h4 fun p hp => ih p hp fun f θ y h hs =>
      hR f θ y h (Nat.lt_trans hs (size_adt (List.of_mem_zip (a := p.1) (b := p.2) hp).1))
  | quot h1 h2 hx =>
    exact fun hR => .quot h1 h2 (hR _ _ _ hx (size_adt (by simp)))

end

/-! ## The elements of a sort of one type parameter -/

open Inox.Semantics.Intended (resolveT resolveA) in
/-- The type that the type parameter `a` of a sort has at its type arguments. -/
def argTy (a : Id) (θ : List Ty) : Ty := erase (resolveT (bind_types [a] θ []) (.TypeParameter a))

theorem argTy_one (a : Id) (t : Ty) : argTy a [t] = erase t := by
  rw [argTy, bind_types, Semantics.Intended.resolveT_tp_some
    (by simp [lookup_type]; exact ⟨rfl, rfl, rfl⟩), QEquiv.resolveT_nil]

theorem argTy_arg (a : Id) (θ : List Ty) : argTy a [argTy a θ] = argTy a θ := by
  rw [argTy_one, argTy, erase_erase]

open Inox.Semantics.Intended (resolveT resolveA) in
/-- The type of a field of the sort `s` at the type parameter. -/
theorem argTy_sort (a s : Id) (θ : List Ty) :
    erase (resolveT (bind_types [a] θ []) (.ADTType s [.TypeParameter a])) =
      .ADTType s [argTy a θ] := by
  rw [argTy]
  generalize e : resolveT (bind_types [a] θ []) (.TypeParameter a) = u
  rw [resolveT]; simp only [resolveA, e, erase, erase_all]

theorem argTy_cmp {E : Bool → Id → Bool} (hE : ∀ s, E true s = true → E false s = true) (a : Id)
    {θ : List Ty} (h : CmpArgs E θ) : cmpT E false (argTy a θ) = true :=
  cmpT_weak hE (cmpT_bind (E := E) hE [a] h (t := .TypeParameter a) (b := true) rfl) false

/-! ## The quotients of a program -/

/-- A quotient of a program, of the equivalence `eq`. -/
structure QuotientPart (O : Oracle) (P : Program) (E : Bool → Id → Bool) where
  eq : Id
  /-- Its representations, from those of all quotients. -/
  reps : Reps → List Ty → Value → Prop
  /-- A representation asks for smaller ones only. -/
  small : ∀ {R R' : Reps} {θ x}, reps R θ x → (∀ f θ y, R f θ y → sizeOf y < sizeOf x → R' f θ y) →
    reps R' θ x
  laws : ∀ {R : Reps}, Laws O P R → LawsAt O P eq (reps R)
  /-- The representations of the typed values are among them. -/
  typed : ∀ {R : Reps} {θ x}, Laws O P R →
    (∀ f θ y, TypedRep (CmpArgs E) O P f θ y → sizeOf y < sizeOf x → R f θ y) →
      TypedRep (CmpArgs E) O P eq θ x → reps R θ x
  equal : ∀ {R : Reps} {θ x y}, Laws O P R → reps R θ x → reps R θ y → Veq O P x y true →
    ∃ n, call O P false n eq θ [] [x, y] = .Ok (.BoolV true)

section
variable {O : Oracle} {P : Program} {E : Bool → Id → Bool} (ps : List (QuotientPart O P E))

/-- The representations of a program of the quotients `ps`. -/
def RepOf (f : Id) (θ : List Ty) (x : Value) : Prop :=
  ∃ p ∈ ps, p.eq = f ∧ p.reps (fun g η y => ∃ _ : sizeOf y < sizeOf x, RepOf g η y) θ x
termination_by sizeOf x

variable {ps}

/-- The equivalences of the quotients differ. -/
def Apart (ps : List (QuotientPart O P E)) : Prop := ∀ p ∈ ps, ∀ q ∈ ps, p.eq = q.eq → p = q

theorem apart_of_nodup : ∀ {ps : List (QuotientPart O P E)}, (ps.map (·.eq)).Nodup → Apart ps
  | [], _, _, h, _, _, _ => by cases h
  | r :: rs, hn, p, hp, q, hq, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact (hn.1 (List.mem_map.2 ⟨q, hq', e.symm⟩)).elim
    · exact (hn.1 (List.mem_map.2 ⟨p, hp', e⟩)).elim
    · exact apart_of_nodup hn.2 p hp' q hq' e

theorem repOf_iff (ha : Apart ps) {p : QuotientPart O P E} (hp : p ∈ ps) {θ : List Ty} {x : Value} :
    RepOf ps p.eq θ x ↔ p.reps (RepOf ps) θ x := by
  rw [RepOf]
  constructor
  · rintro ⟨q, hq, e, h⟩
    cases ha q hq p hp e
    exact p.small h fun _ _ _ h _ => h.2
  · exact fun h => ⟨p, hp, rfl, p.small h fun _ _ _ h hs => ⟨hs, h⟩⟩

/-- The representations are those of equivalences of the program, if the quotients are. -/
theorem repOf_sort (h : ∀ p ∈ ps, ∃ c, sort_equality P c = some p.eq) {f : Id} {θ : List Ty}
    {x : Value} (hx : RepOf ps f θ x) : ∃ c, sort_equality P c = some f := by
  rw [RepOf] at hx
  obtain ⟨p, hp, rfl, -⟩ := hx
  exact h p hp

/-- What holds of the representations of each quotient holds of those of the program. -/
theorem repOf_all {Q : Value → Prop} (h : ∀ p ∈ ps, ∀ R θ x, p.reps R θ x → Q x) (f : Id) (θ : List Ty)
    (x : Value) (hx : RepOf ps f θ x) : Q x := by
  rw [RepOf] at hx
  obtain ⟨p, hp, -, h'⟩ := hx
  exact h p hp _ _ _ h'

/-- The representations of quotients that are the same for two oracles are the same. -/
theorem repOf_same {O' : Oracle} {ps' : List (QuotientPart O' P E)}
    (h : List.Forall₂ (fun p q => p.eq = q.eq ∧ p.reps = q.reps) ps ps') : RepOf ps = RepOf ps' := by
  have mem : ∀ {ps ps'}, List.Forall₂ (fun (p : QuotientPart O P E) (q : QuotientPart O' P E) =>
      p.eq = q.eq ∧ p.reps = q.reps) ps ps' →
      (∀ p ∈ ps, ∃ q ∈ ps', p.eq = q.eq ∧ p.reps = q.reps) ∧
        ∀ q ∈ ps', ∃ p ∈ ps, p.eq = q.eq ∧ p.reps = q.reps := by
    intro ps ps' h
    induction h with
    | nil => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
    | @cons p q _ _ hpq _ ih =>
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;> rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨q, .head _, hpq⟩
      · obtain ⟨q', h1, h2⟩ := ih.1 r hr; exact ⟨q', .tail _ h1, h2⟩
      · exact ⟨p, .head _, hpq⟩
      · obtain ⟨p', h1, h2⟩ := ih.2 r hr; exact ⟨p', .tail _ h1, h2⟩
  have key : ∀ k f θ x, sizeOf x < k → (RepOf ps f θ x ↔ RepOf ps' f θ x) := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro f θ x hk
      have e : (fun g η y => ∃ _ : sizeOf y < sizeOf x, RepOf ps g η y) =
          fun g η y => ∃ _ : sizeOf y < sizeOf x, RepOf ps' g η y := by
        funext g η y
        exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, (ih g η y (by omega)).1 h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, (ih g η y (by omega)).2 h2⟩⟩
      rw [RepOf, RepOf, e]
      constructor
      · rintro ⟨p, hp, rfl, h2⟩
        obtain ⟨q, hq, e1, e2⟩ := (mem h).1 p hp
        exact ⟨q, hq, e1.symm, e2 ▸ h2⟩
      · rintro ⟨q, hq, rfl, h2⟩
        obtain ⟨p, hp, e1, e2⟩ := (mem h).2 q hq
        exact ⟨p, hp, e1, e2 ▸ h2⟩
  funext f θ x
  exact propext (key _ f θ x (Nat.lt_succ_self _))

/-- Equivalent values are representations of the program alike, where they are of each quotient from
representations that they are alike. -/
theorem repOf_resp (ha : Apart ps) (h : ∀ p ∈ ps, ∃ c, sort_equality P c = some p.eq)
    (hr : ∀ p ∈ ps, ∀ {R : Reps} {θ x y}, RespRep P R → equiv_value x y = true →
      p.reps R θ x → p.reps R θ y) : RespRep P (RepOf ps) where
  sort := repOf_sort h
  rep := by
    have key : ∀ k f θ x y, sizeOf x < k → Classes.Same x y → RepOf ps f θ x → RepOf ps f θ y := by
      intro k
      induction k with
      | zero => intro _ _ _ _ h; omega
      | succ k ih =>
        intro f θ x y hk hs hx
        obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ps, p.eq = f := by
          rw [RepOf] at hx; obtain ⟨p, hp, e, -⟩ := hx; exact ⟨p, hp, e⟩
        rw [repOf_iff ha hp] at hx ⊢
        -- the values of the classes of the representations that `x` asks for
        let R : Reps := fun g η z' => ∃ z, Classes.Same z z' ∧ RepOf ps g η z ∧ sizeOf z < sizeOf x
        have hR : RespRep P R :=
          ⟨fun e ⟨z, h1, h2⟩ => ⟨z, h1.trans (.step e), h2⟩, fun ⟨_, _, h2, _⟩ => repOf_sort h h2⟩
        have h1 : p.reps R θ x := p.small hx fun g η z hz hs => ⟨z, .refl _, hz, hs⟩
        have h2 : ∀ {u v}, Classes.Same u v → (p.reps R θ u ↔ p.reps R θ v) := fun hs => by
          induction hs with
          | step e => exact ⟨hr p hp hR e, hr p hp hR (Equivalent.eqv_symm e)⟩
          | symm _ ih => exact ih.symm
          | trans _ _ i1 i2 => exact i1.trans i2
        exact p.small ((h2 hs).1 h1) fun g η z ⟨w, e1, e2, e3⟩ _ => ih g η w z (by omega) e1 e2
    exact fun {_ _ _ _} he hx => key _ _ _ _ _ (Nat.lt_succ_self _) (.step he) hx

variable (ha : Apart ps) (hs : ∀ c f, sort_equality P c = some f → ∃ p ∈ ps, p.eq = f)
include ha hs

/-- The laws of a program are those of its quotients. -/
theorem laws_of_parts : Laws O P (RepOf ps) :=
  laws_of_steps fun k c f hc hL => by
    obtain ⟨p, hp, rfl⟩ := hs c f hc
    exact (p.laws hL).mono fun θ x hx => p.small ((repOf_iff ha hp).1 hx.1)
      fun _ _ _ h hs => ⟨h, by have := hx.2; omega⟩

/-- The representations of the typed values are among those of the program. -/
theorem typed_of_parts {f : Id} {θ : List Ty} {x : Value} (h : TypedRep (CmpArgs E) O P f θ x) :
    RepOf ps f θ x := by
  have key : ∀ k f θ x, sizeOf x < k → TypedRep (CmpArgs E) O P f θ x → RepOf ps f θ x := by
    intro k
    induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro f θ x hk h
      have h' := h
      obtain ⟨-, c, -, -, -, hc, -⟩ := h'
      obtain ⟨p, hp, rfl⟩ := hs c f hc
      exact (repOf_iff ha hp).2 (p.typed (laws_of_parts ha hs)
        (fun f θ y hy hs => ih f θ y (by omega) hy) h)
  exact key _ _ _ _ (Nat.lt_succ_self _) h

/-- Equal representations are of one class. -/
theorem equal_of_parts {c f : Id} {θ : List Ty} {x y : Value} (hc : sort_equality P c = some f)
    (hx : RepOf ps f θ x) (hy : RepOf ps f θ y) (h : Veq O P x y true) :
    ∃ n, call O P false n f θ [] [x, y] = .Ok (.BoolV true) := by
  obtain ⟨p, hp, rfl⟩ := hs c f hc
  exact p.equal (laws_of_parts ha hs) ((repOf_iff ha hp).1 hx) ((repOf_iff ha hp).1 hy) h

end

/-- A quotient whose representations don't depend on those of the others, as one that is proved
apart. -/
def QuotientPart.const {O : Oracle} {P : Program} {E : Bool → Id → Bool} (eq : Id)
    (R : List Ty → Value → Prop) (hL : LawsAt O P eq R)
    (hT : ∀ θ x, TypedRep (CmpArgs E) O P eq θ x → R θ x)
    (hE : ∀ θ x y, R θ x → R θ y → Veq O P x y true →
      ∃ n, call O P false n eq θ [] [x, y] = .Ok (.BoolV true)) : QuotientPart O P E where
  eq := eq
  reps _ := R
  small h _ := h
  laws _ := hL
  typed _ _ h := hT _ _ h
  equal _ hx hy h := hE _ _ _ hx hy h

end Inox.Quotient
