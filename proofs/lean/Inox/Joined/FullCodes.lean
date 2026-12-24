/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Countable
import all Inox.Semantics

@[expose] public section


/-!
# Codes that every integer is one of

The query has integers where the input has function values, and compares function values by these
integers. Where it also quantifies over the function values of a type, it quantifies over all
integers, so each of them has to be the code of a function value of the type, of one class only.
There are such codes for the types with infinitely many classes (`exists_onto`), and for no other
type: the query then has more function values than the input.

The integers are then the codes of function values of several types, so a code doesn't tell its type.
Yet a function value has one type (`tcv_uniq`), and its code is the one at this type, whatever the
type that it is taken at (`fullCode`). So two function values of a type that have one code, taken at any
types, are of one class of their type (`fullCode_inv`).

The classes are here those of any relation `E` at the types `ι`, whose values are those related to
themselves.
-/

namespace Inox.Joined.Full

variable {ι α : Type} {E : ι → α → α → Prop}

/-- The relation at each type is symmetric and transitive. -/
structure Per (E : ι → α → α → Prop) : Prop where
  symm : ∀ {T a b}, E T a b → E T b a
  trans : ∀ {T a b c}, E T a b → E T b c → E T a c

theorem Per.left (h : Per E) {T : ι} {a b : α} (e : E T a b) : E T a a := h.trans e (h.symm e)
theorem Per.right (h : Per E) {T : ι} {a b : α} (e : E T a b) : E T b b := h.trans (h.symm e) e

/-- There are infinitely many classes at `T`. -/
def InfAt (E : ι → α → α → Prop) (T : ι) : Prop :=
  ∃ g : Nat → α, (∀ n, E T (g n) (g n)) ∧ ∀ m n, E T (g m) (g n) → m = n

/-- `f` gives the classes at `T` one integer each, and every integer to one of them. -/
def Onto (E : ι → α → α → Prop) (T : ι) (f : α → Int) : Prop :=
  (∀ v w, E T v v → E T w w → (f v = f w ↔ E T v w)) ∧ ∀ j, ∃ w, E T w w ∧ f w = j

/-- Where there are infinitely many classes, there are as many as integers. -/
theorem exists_onto [Countable α] (hE : Per E) {T : ι} (h : InfAt E T) :
    ∃ f, Onto E T f := by
  classical
  let S : Setoid {v : α // E T v v} := ⟨fun a b => E T a b, fun a => a.2, hE.symm, hE.trans⟩
  obtain ⟨g, hg, hi⟩ := h
  have : Infinite (Quotient S) := Infinite.of_injective
    (fun n : Nat => Quotient.mk S ⟨g n, hg n⟩) fun m n h => hi m n (Quotient.exact h)
  obtain ⟨d⟩ := nonempty_denumerable (Quotient S)
  let e : Quotient S ≃ Int := (Denumerable.eqv _).trans (Denumerable.eqv Int).symm
  refine ⟨fun v => if h : E T v v then e (Quotient.mk S ⟨v, h⟩) else 0, fun v w hv hw => ?_, fun j => ?_⟩
  · simp only [hv, hw, dite_true, e.apply_eq_iff_eq]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  · obtain ⟨q, hq⟩ := e.surjective j
    obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep q
    exact ⟨w, hw, by simp only [hw, dite_true, hq]⟩

/-- Every integer is the code of a class at `T`, which `F` asks for: there are enough classes. -/
def FullAt (E : ι → α → α → Prop) (F : ι → Prop) (T : ι) : Prop := F T ∧ ∃ f, Onto E T f

open Classical in
/-- A representative of the class of `v` at `T`, the same for every value of the class. -/
noncomputable def rep (E : ι → α → α → Prop) (T : ι) (v : α) : α :=
  @Classical.epsilon α ⟨v⟩ (E T v)

theorem rep_same {T : ι} {v : α} (hv : E T v v) : E T v (rep E T v) :=
  @Classical.epsilon_spec α (E T v) ⟨v, hv⟩

theorem rep_eq (hE : Per E) {T : ι} {v w : α} (h : E T v w) : rep E T v = rep E T w := by
  have : E T v = E T w := funext fun _ => propext ⟨fun a => hE.trans (hE.symm h) a, fun a => hE.trans h a⟩
  unfold rep
  rw [this]

variable (E) (F : ι → Prop) (n : α → Int)

open Classical in
/-- The code of the class of `v` at its type `T`: any integer where they all are codes (`FullAt`), and
an odd one otherwise. -/
noncomputable def classCode (T : ι) (v : α) : Int :=
  if h : FullAt E F T then h.2.choose v else 2 * n (rep E T v) + 1

open Classical in
/-- The code of `v` taken at the type `T`: that of its class at `T`, or at the type that it has where it
is no value of `T`; and an even integer where it has none. -/
noncomputable def fullCode (T : ι) (v : α) : Int :=
  if E T v v then classCode E F n T v
  else if h : ∃ A, E A v v then classCode E F n h.choose v else 2 * n v

variable {E F n}

theorem classCode_eq (hE : Per E) {T : ι} {v w : α} (h : E T v w) : classCode E F n T v = classCode E F n T w := by
  unfold classCode
  split
  · next hf => exact (hf.2.choose_spec.1 v w (hE.left h) (hE.right h)).2 h
  · rw [rep_eq hE h]

/-- Values of one class have one code. -/
theorem fullCode_eq (hE : Per E) {T : ι} {v w : α} (h : E T v w) : fullCode E F n T v = fullCode E F n T w := by
  have hv : E T v v := hE.left h
  have hw : E T w w := hE.right h
  simp only [fullCode, hv, hw, ite_true]
  exact classCode_eq hE h

theorem classCode_inv (hE : Per E) (hn : Function.Injective n) {T : ι} {v w : α} (hv : E T v v) (hw : E T w w)
    (h : classCode E F n T v = classCode E F n T w) : E T v w := by
  unfold classCode at h
  split at h
  · next hf => exact (hf.2.choose_spec.1 v w hv hw).1 h
  · have h : rep E T v = rep E T w := hn (by omega)
    exact hE.trans (rep_same hv) (h ▸ hE.symm (rep_same hw))

/-- The code of a value of the type `A`, taken at any type, is the one at `A`: it has no other type. -/
theorem fullCode_at (hu : ∀ {T T' v}, E T v v → E T' v v → T = T') {T A : ι} {v : α} (hv : E A v v) :
    fullCode E F n T v = classCode E F n A v := by
  unfold fullCode
  split
  · next h => rw [hu h hv]
  · have h : ∃ A, E A v v := ⟨A, hv⟩
    rw [dite_eq_left h, hu h.choose_spec hv]

/-- Two values of a type that have one code, taken at any types, are of one class of their type. -/
theorem fullCode_inv (hE : Per E) (hu : ∀ {T T' v}, E T v v → E T' v v → T = T') (hn : Function.Injective n) {T T' A : ι} {v w : α}
    (h : fullCode E F n T v = fullCode E F n T' w) (hv : E A v v) (hw : E A w w) : E A v w := by
  rw [fullCode_at hu hv, fullCode_at hu hw] at h
  exact classCode_inv hE hn hv hw h

/-- A value of the code of one of the type `A` has a type, unless every integer is a code at `A`. -/
theorem fullCode_typed (hu : ∀ {T T' v}, E T v v → E T' v v → T = T') {T T' A : ι} {v w : α}
    (h : fullCode E F n T v = fullCode E F n T' w) (hw : E A w w) (hA : ¬ FullAt E F A) :
    ∃ B, E B v v := by
  rw [fullCode_at hu hw] at h
  by_cases hv : ∃ B, E B v v
  · exact hv
  · have : ¬ E T v v := fun h => hv ⟨T, h⟩
    unfold fullCode classCode at h
    rw [ite_eq_right this, dite_eq_right hv, dite_eq_right hA] at h
    omega

/-- Every integer is the code of a value of a type of `F` with infinitely many classes. -/
theorem fullCode_onto [Countable α] (hE : Per E) {T : ι} (hF : F T) (hi : InfAt E T) (j : Int) :
    ∃ w, E T w w ∧ fullCode E F n T w = j := by
  have hf : FullAt E F T := ⟨hF, exists_onto hE hi⟩
  obtain ⟨w, hw, hj⟩ := hf.2.choose_spec.2 j
  exact ⟨w, hw, by simp only [fullCode, classCode, hw, ite_true, dite_eq_left hf, hj]⟩

end Inox.Joined.Full
