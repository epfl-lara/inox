import Inox.Equivalent
import Inox.Countable

/-!
# Classes of equivalent values

`Equivalent.lean` proves that evaluation can't tell equivalent values apart. Here the values are
gathered into classes: `Same` is the least equivalence relation that holds of equivalent values,
`rep` chooses one value of each class and `classCode` is an integer per class, the same for two
values exactly when they are in the same class. Applying values of one class to arguments of one
class gives results of one class (`apply_same`), and a result that holds no other value is then
the same result (`SameR.scalar`).

A model of the query of the solver gives a function value an integer. With `classCode` for it,
two lambdas that are the same up to the names they bind and capture equivalent values are equal
in the model, as Inox has them.
-/

namespace Inox.Classes

open Inox.Semantics
open Inox.Equivalent

/-- The least equivalence relation that holds where `R` does. -/
inductive Gen {α : Type} (R : α → α → Prop) : α → α → Prop
  | step {a b : α} : R a b → Gen R a b
  | symm {a b : α} : Gen R a b → Gen R b a
  | trans {a b c : α} : Gen R a b → Gen R b c → Gen R a c

/-- A function that takes `R` to `S` takes the equivalence of `R` to that of `S`. -/
theorem Gen.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ a b, R a b → S (f a) (f b)) {a b : α} (h : Gen R a b) : Gen S (f a) (f b) := by
  induction h with
  | step h => exact .step (hf _ _ h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Values of the same class. -/
abbrev Same : Value → Value → Prop := Gen EV

/-- Lists of values of the same class. -/
abbrev Sames : List Value → List Value → Prop := Gen EVs

/-- Results of the same class. -/
abbrev SameR : Result Value → Result Value → Prop :=
  Gen (fun r s => equiv_result r s = true)

theorem Same.refl (v : Value) : Same v v := .step (eqv_refl v)

theorem Sames.refl (vs : List Value) : Sames vs vs := .step (values_refl' vs)

theorem Sames.nil : Sames [] [] := Sames.refl []

theorem Sames.cons {v w : Value} {vs ws : List Value} (h : Same v w) (hs : Sames vs ws) :
    Sames (v :: vs) (w :: ws) := by
  have h1 : Sames (v :: vs) (w :: vs) :=
    Gen.map (fun a => a :: vs) (fun a b hab => by
      show equiv_values (a :: vs) (b :: vs) = true
      rw [equiv_values]; simp only [Bool.and_eq_true]; exact ⟨hab, values_refl' vs⟩) h
  have h2 : Sames (w :: vs) (w :: ws) :=
    Gen.map (fun a => w :: a) (fun a b hab => by
      show equiv_values (w :: a) (w :: b) = true
      rw [equiv_values]; simp only [Bool.and_eq_true]; exact ⟨eqv_refl w, hab⟩) hs
  exact .trans h1 h2

/-- Values of the same class are the same value, or both hold other values. -/
theorem Same.scalar_or {v w : Value} (h : Same v w) :
    v = w ∨ (scalar v = false ∧ scalar w = false) := by
  induction h with
  | step h => exact eqv_scalar_or h
  | symm _ ih => rcases ih with rfl | ⟨h1, h2⟩
                 · exact .inl rfl
                 · exact .inr ⟨h2, h1⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨h1, h2⟩
    · exact ih2
    · rcases ih2 with rfl | ⟨_, h4⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inr ⟨h1, h4⟩

/-- A value that holds no other value is alone in its class. -/
theorem Same.scalar {v w : Value} (h : Same v w) (hv : scalar v = true) : w = v := by
  rcases h.scalar_or with rfl | ⟨h1, _⟩
  · rfl
  · rw [hv] at h1; cases h1

theorem rr_same_of {r s : Result Value} (h : RR EV r s) : RR Same r s := by
  cases r <;> cases s <;> simp only [RR] at h ⊢
  exact .step h

theorem rr_same_symm {r s : Result Value} (h : RR Same r s) : RR Same s r := by
  cases r <;> cases s <;> simp only [RR] at h ⊢
  exact .symm h

theorem rr_same_trans {r s t : Result Value} (h1 : RR Same r s) (h2 : RR Same s t) :
    RR Same r t := by
  cases r <;> cases s <;> simp only [RR] at h1 <;> cases t <;> simp only [RR] at h2 ⊢
  exact .trans h1 h2

/-- Results of the same class are values of the same class, or the same failure. -/
theorem SameR.rr {r s : Result Value} (h : SameR r s) : RR Same r s := by
  induction h with
  | step h => exact rr_same_of ((eqr_iff _ _).1 h)
  | symm _ ih => exact rr_same_symm ih
  | trans _ _ ih1 ih2 => exact rr_same_trans ih1 ih2

/-- A result that holds no other value is alone in its class. -/
theorem SameR.scalar {r s : Result Value} (h : SameR r s) {v : Value} (hr : r = .Ok v)
    (hv : scalar v = true) : s = .Ok v := by
  obtain ⟨w, rfl, hw⟩ := h.rr.ok hr
  rw [hw.scalar hv]

/-- Applying values of one class to arguments of one class gives results of one class. -/
theorem apply_same {O : Oracle} {P : Program} (hR : O.Respects) (n : Int) {f g : Value}
    {vs ws : List Value} (hf : Same f g) (hv : Sames vs ws) :
    SameR (apply O P n f vs) (apply O P n g ws) :=
  .trans
    (Gen.map (fun a => apply O P n a vs)
      (fun _ _ hab => apply_respects hR n hab (values_refl' vs)) hf)
    (Gen.map (fun a => apply O P n g a)
      (fun _ _ hab => apply_respects hR n (eqv_refl g) hab) hv)

/-- Calling a function on arguments of one class gives results of one class. -/
theorem call_same {O : Oracle} {P : Program} (hR : O.Respects) (n : Int) (f : Id)
    (tps : List Ty) (tenv : List TypeBinding) {vs ws : List Value} (hv : Sames vs ws) :
    SameR (call O P n f tps tenv vs) (call O P n f tps tenv ws) :=
  Gen.map (fun a => call O P n f tps tenv a)
    (fun _ _ hab => call_respects hR n f tps tenv hab) hv

/-! ## One value and one integer per class -/

theorem choose_congr {p q : Value → Prop} (h : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    Classical.choose hp = Classical.choose hq := by
  subst h; rfl

/-- The value chosen in the class of `v`. -/
noncomputable def rep (v : Value) : Value :=
  Classical.choose (⟨v, Same.refl v⟩ : ∃ w, Same v w)

theorem rep_same (v : Value) : Same v (rep v) :=
  Classical.choose_spec (⟨v, Same.refl v⟩ : ∃ w, Same v w)

theorem rep_eq {v w : Value} (h : Same v w) : rep v = rep w :=
  choose_congr (funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩) _ _

/-- The integer of the class of `v`. -/
noncomputable def classCode (v : Value) : Int := Inox.Countable.valueCode (rep v)

/-- Two values have the same integer exactly when they are in the same class. -/
theorem classCode_eq_iff {v w : Value} : classCode v = classCode w ↔ Same v w := by
  constructor
  · intro h
    have := Inox.Countable.valueCode_inj h
    exact .trans (rep_same v) (this ▸ .symm (rep_same w))
  · intro h; simp only [classCode, rep_eq h]

/-- A value that holds no other value has the integer of no other value. -/
theorem classCode_scalar {v w : Value} (h : classCode v = classCode w) (hv : scalar v = true) :
    w = v :=
  (classCode_eq_iff.1 h).scalar hv

end Inox.Classes
