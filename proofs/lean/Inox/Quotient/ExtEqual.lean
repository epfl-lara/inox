/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.ValueEq
public import Inox.Mono
import all Inox.Semantics
import all Inox.Founded

@[expose] public section

/-!
# Extensional equality on values without functions

On the values of a shape (`HasS`), which hold no functions and no propositions, the extensional
equality of the semantics (`ext_equal`) is the equality of values (`value_eq`) with enough fuel
(`eqB`): `ext_equal_eqB`. Both compare data as data, tuples and values of sorts without
equivalences component by component, sets by their elements, and bags, maps and values of
quotients as `value_eq` does. So where the reader reads an extensional equality, membership or
inclusion of such values as a Boolean one, or a Boolean one as extensional, its truth is the
same, as far as `value_eq` has enough fuel. The question of their extensional equality is
well-founded (`wf_ext_equal`), so that the oracle answers it as the semantics defines it.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {P : Program}

private theorem all_ext_equal_with_agree' {qa : Question → Bool} (hqa : O.Consistent qa) :
    ∀ {xs ys : List Value}, (∀ p ∈ xs.zip ys, O.WF (.ext_equal P p.1 p.2)) →
      all_ext_equal_with O qa P xs ys = all_ext_equal_with O O.detAnswer P xs ys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, hwf => by
    simp only [all_ext_equal_with]
    rw [(hwf (x, y) (by simp)).agree hqa Oracle.consistent_detAnswer,
      all_ext_equal_with_agree' hqa fun p hp => hwf p (by simp [hp])]

private theorem ext_member_with_agree' {qa : Question → Bool} (hqa : O.Consistent qa) {v : Value} :
    ∀ {ys : List Value}, (∀ y ∈ ys, O.WF (.ext_equal P v y)) →
      ext_member_with O qa P ys v = ext_member_with O O.detAnswer P ys v
  | [], _ => rfl
  | y :: ys, hwf => by
    simp only [ext_member_with]
    rw [(hwf y (by simp)).agree hqa Oracle.consistent_detAnswer,
      ext_member_with_agree' hqa fun y' hy' => hwf y' (by simp [hy'])]

private theorem ext_subset_with_agree' {qa : Question → Bool} (hqa : O.Consistent qa)
    {ys : List Value} : ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, O.WF (.ext_equal P x y)) →
      ext_subset_with O qa P xs ys = ext_subset_with O O.detAnswer P xs ys
  | [], _ => rfl
  | x :: xs, hwf => by
    simp only [ext_subset_with]
    rw [ext_member_with_agree' hqa fun y hy => hwf x (by simp) y hy,
      ext_subset_with_agree' hqa fun x' hx' y hy => hwf x' (by simp [hx']) y hy]

/-- Some fuel makes `value_eq` give `true` exactly where it gives `true` from some fuel on. -/
theorem exists_veq (hO : O.Sound) {a b : Value} {r : Bool} (h : Veq O P a b r) :
    (∃ n, O.value_eq P n a b = .Ok true) ↔ r = true := by
  obtain ⟨N, hN⟩ := h
  constructor
  · rintro ⟨n, hn⟩
    have hle := value_eq_mono_all (P := P) hO (Int.le_max_left n N) a b
    have h2 : O.value_eq P (max n N) a b = .Ok r := hN _ (Int.le_max_right n N)
    rw [hn, h2] at hle
    cases r
    · rcases hle with h | h <;> cases h
    · rfl
  · rintro rfl
    exact ⟨N, hN N (Int.le_refl N)⟩
end

/-- The extensional inclusion of sets is that each element of the first is extensionally equal to
some element of the second. -/
theorem ext_subset_all (O : Oracle) (P : Program) (ys : List Value) : ∀ xs : List Value,
    ext_subset O P xs ys = xs.all fun x => ys.any fun y => O.ext_equal P x y
  | [] => rfl
  | x :: xs => by
    have hm : ∀ zs : List Value, ext_member O P zs x = zs.any fun y => O.ext_equal P x y := by
      intro zs; induction zs with
      | nil => rfl
      | cons z zs ih => simp only [ext_member, ih, List.any_cons]
    simp only [ext_subset, hm, ext_subset_all O P ys xs, List.all_cons]

theorem all_any_congr {xs ys : List Value} {f g : Value → Value → Bool}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y = g x y) :
    (xs.all fun x => ys.any fun y => f x y) = (xs.all fun x => ys.any fun y => g x y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (ys.any fun y => f x y) = (ys.any fun y => g x y) := by
      clear ih
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.any_cons]
        rw [h x (by simp) y (by simp), ihy fun x' hx' y' hy' => h x' hx' y' (by simp [hy'])]
    simp only [List.all_cons, hx, ih fun x' hx' y hy => h x' (by simp [hx']) y hy]

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} (hO : O.Sound) (hL : Laws O P Rep)
include hO hL

omit hO hL in
private theorem zip_shape {us vs : List Value} {ss : List Shape}
    (hu : us.length = ss.length) (hv : vs.length = ss.length)
    (hus : ∀ p ∈ us.zip ss, HasS O P F Rep p.2 p.1) (hvs : ∀ p ∈ vs.zip ss, HasS O P F Rep p.2 p.1) :
    ∀ p ∈ us.zip vs, ∃ S, HasS O P F Rep S p.1 ∧ HasS O P F Rep S p.2 :=
  fun p hp => zip_common hu hv hus hvs p hp

omit hO hL in
/-- The extensional equality of two lists of values of the same shapes, position by position, is
their comparison position by position, where each is. -/
private theorem all_ext_listEqB {us vs : List Value} (hl : us.length = vs.length)
    (h : ∀ p ∈ us.zip vs, O.ext_equal P p.1 p.2 = eqB O P p.1 p.2) :
    all_ext_equal O P us vs = listEqB (eqB O P) us vs := by
  induction us generalizing vs with
  | nil => cases vs with
    | nil => rfl
    | cons _ _ => cases hl
  | cons x us ih => cases vs with
    | nil => cases hl
    | cons y vs =>
      simp only [all_ext_equal, listEqB, List.zip_cons_cons, List.all_cons]
      rw [h (x, y) (by simp), ih (by simpa using hl) fun p hp => h p (by simp [hp])]
      rfl

/-- On the values of a shape, the question of their extensional equality is well-founded, and the
oracle answers it as the comparison of the values with enough fuel. -/
theorem ext_equal_eqB_lt : ∀ (N : Nat) (T : Shape) (a b : Value), sizeOf a + sizeOf b < N →
    HasS O P F Rep T a → HasS O P F Rep T b →
      O.WF (.ext_equal P a b) ∧ O.ext_equal P a b = eqB O P a b
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, T, a, b, hs, ha, hb => by
    have ih := ext_equal_eqB_lt N
    have veq : ∀ {S x y}, HasS O P F Rep S x → HasS O P F Rep S y → Veq O P x y (eqB O P x y) :=
      fun hx hy => veq_eqB (veq_total hO hL hx hy)
    have other : O.WF (.ext_equal P a b) → (O.ext_equal P a b = true ↔
        ∃ n, O.value_eq P n a b = .Ok true) →
        O.WF (.ext_equal P a b) ∧ O.ext_equal P a b = eqB O P a b := fun hw he => by
      refine ⟨hw, ?_⟩
      have := he.trans (exists_veq hO (veq ha hb))
      revert this
      cases O.ext_equal P a b <;> cases eqB O P a b <;> simp
    cases ha with
    | base hk =>
      cases hb with
      | base hk' =>
        have hw : O.WF (.ext_equal P a b) := by
          cases a <;> simp only [baseKind, reduceCtorEq] at hk <;> wf_leaf
        refine other hw ?_
        rw [hO.ext_equal _ _ _ hw]
        cases a <;> simp only [baseKind, reduceCtorEq] at hk <;> simp
    | tuple hl hxs =>
      cases hb with
      | tuple hl' hys =>
        rename_i ss xs ys
        have hz := zip_shape hl hl' hxs hys
        have hih : ∀ p ∈ xs.zip ys, O.WF (.ext_equal P p.1 p.2) ∧
            O.ext_equal P p.1 p.2 = eqB O P p.1 p.2 := fun p hp => by
          obtain ⟨S, h1, h2⟩ := hz p hp
          have m := List.of_mem_zip hp
          have := size_tuple m.1; have := size_tuple m.2
          exact ih S p.1 p.2 (by omega) h1 h2
        have hw : O.WF (.ext_equal P (.TupleV xs) (.TupleV ys)) :=
          Oracle.WF.intro fun qa hqa => all_ext_equal_with_agree' hqa fun p hp => (hih p hp).1
        refine ⟨hw, ?_⟩
        rw [hO.ext_equal _ _ _ hw]
        show all_ext_equal O P xs ys = _
        rw [all_ext_listEqB (hl.trans hl'.symm) fun p hp => (hih p hp).2]
        refine (eqB_of_veq ?_).symm
        obtain ⟨M, hM⟩ := ev_values_eq hO.toSoundRest (eqB O P) (hl.trans hl'.symm) fun p hp => by
          obtain ⟨S, h1, h2⟩ := hz p hp
          exact veq h1 h2
        exact ⟨M, fun m hm => by dsimp only at hM ⊢; rw [ve_tuple hO.toSoundRest]; exact hM m hm⟩
    | set hxs =>
      cases hb with
      | set hys =>
        rename_i S t xs u ys
        have hsh : ∀ x ∈ xs ++ ys, HasS O P F Rep S x := fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · exact hxs x hx
          · exact hys x hx
        have hcross : ∀ x ∈ xs, ∀ y ∈ ys, (O.WF (.ext_equal P x y) ∧
            O.ext_equal P x y = eqB O P x y) ∧ (O.WF (.ext_equal P y x) ∧
            O.ext_equal P y x = eqB O P y x) ∧ eqB O P y x = eqB O P x y := fun x hx y hy => by
          have := size_set (b := t) hx; have := size_set (b := u) hy
          refine ⟨ih S x y (by omega) (hxs x hx) (hys y hy),
            ih S y x (by omega) (hys y hy) (hxs x hx), ?_⟩
          exact eqB_of_veq (veq_symm hO hL (hxs x hx) (hys y hy) (veq (hxs x hx) (hys y hy)))
        have hw : O.WF (.ext_equal P (.SetV t xs) (.SetV u ys)) := by
          refine Oracle.WF.intro fun qa hqa => ?_
          simp only [Oracle.rhsWith]
          rw [ext_subset_with_agree' hqa fun x hx y hy => (hcross x hx y hy).1.1,
            ext_subset_with_agree' hqa fun y hy x hx => (hcross x hx y hy).2.1.1]
        refine ⟨hw, ?_⟩
        rw [hO.ext_equal _ _ _ hw]
        show (ext_subset O P xs ys && ext_subset O P ys xs) = _
        rw [ext_subset_all, ext_subset_all,
          all_any_congr (g := fun x y => eqB O P y x) fun x hx y hy =>
            (hcross x hx y hy).1.2.trans (hcross x hx y hy).2.2.symm,
          all_any_congr (g := fun y x => eqB O P x y) fun y hy x hx =>
            (hcross x hx y hy).2.1.2.trans (hcross x hx y hy).2.2]
        refine (eqB_of_veq ?_).symm
        exact veq_set hO.toSoundRest (eqB O P) fun x hx y hy => veq (hsh x hx) (hsh y hy)
    | bag _ _ =>
      cases hb with
      | bag _ _ => exact other (by wf_leaf) (by rw [hO.ext_equal _ _ _ (by wf_leaf)]; simp)
    | map _ _ _ =>
      cases hb with
      | map _ _ _ => exact other (by wf_leaf) (by rw [hO.ext_equal _ _ _ (by wf_leaf)]; simp)
    | adt hc he hF hl hvs =>
      rename_i s c tps ss xs
      cases hb with
      | quot hc' he' _ =>
        rw [sort_equality_same hc hc', he'] at he; cases he
      | adt hc' he' hF' hl' hys =>
        rename_i d ss' ys
        by_cases hcd : c = d
        · subst hcd
          rw [hF] at hF'; cases hF'
          have hz := zip_shape hl hl' hvs hys
          have hih : ∀ p ∈ xs.zip ys, O.WF (.ext_equal P p.1 p.2) ∧
              O.ext_equal P p.1 p.2 = eqB O P p.1 p.2 := fun p hp => by
            obtain ⟨S, h1, h2⟩ := hz p hp
            have m := List.of_mem_zip hp
            have := size_adt (c := c) (tps := tps) m.1; have := size_adt (c := c) (tps := tps) m.2
            exact ih S p.1 p.2 (by omega) h1 h2
          have hw : O.WF (.ext_equal P (.ADTV c tps xs) (.ADTV c tps ys)) := by
            refine Oracle.WF.intro fun qa hqa => ?_
            simp only [Oracle.rhsWith, he]
            rw [all_ext_equal_with_agree' hqa fun p hp => (hih p hp).1]
          refine ⟨hw, ?_⟩
          rw [hO.ext_equal _ _ _ hw]
          simp only [he, decide_true, Bool.true_and]
          rw [all_ext_listEqB (hl.trans hl'.symm) fun p hp => (hih p hp).2]
          refine (eqB_of_veq ?_).symm
          obtain ⟨M, hM⟩ := ev_values_eq hO.toSoundRest (eqB O P) (hl.trans hl'.symm) fun p hp => by
            obtain ⟨S, h1, h2⟩ := hz p hp
            exact veq h1 h2
          exact ⟨M, fun m hm => by
            dsimp only at hM ⊢; simp only [ve_adt_none hO.toSoundRest he, ite_true]
            exact hM m hm⟩
        · have hw : O.WF (.ext_equal P (.ADTV c tps xs) (.ADTV d tps ys)) :=
            Oracle.WF.leaf fun _ _ => by simp [Oracle.rhsWith, he, hcd]
          refine ⟨hw, ?_⟩
          rw [hO.ext_equal _ _ _ hw]
          simp only [he, hcd, decide_false, Bool.false_and]
          refine (eqB_of_veq ?_).symm
          exact ev_const fun m => by
            simp [ve_adt_none hO.toSoundRest he, hcd]
    | quot hc he hr =>
      rename_i s c f tps x
      cases hb with
      | adt hc' he' _ _ _ =>
        rw [sort_equality_same hc hc', he'] at he; cases he
      | quot hc' he' hr' =>
        rename_i d f' y
        rw [← sort_equality_same hc hc', he] at he'
        cases he'
        obtain ⟨n0, bv, hcall⟩ := hL.total c f tps x y he hr hr'
        have noProp : ∀ m t cenv, ¬ call O P false m f tps [] [x, y] = .Ok (.PropV t cenv) := by
          intro m t cenv hm
          have hle := call_mono_all (P := P) (g := false) hO (Int.le_max_left m n0) f tps [] [x, y]
          have hle' := call_mono_all (P := P) (g := false) hO (Int.le_max_right m n0) f tps [] [x, y]
          rw [hm] at hle
          rw [hcall] at hle'
          rcases hle with h1 | h1
          · cases h1
          rcases hle' with h2 | h2
          · cases h2
          rw [h1] at h2; cases h2
        have hw : O.WF (.ext_equal P (.ADTV c tps [x]) (.ADTV d tps [y])) :=
          Oracle.WF.leaf fun _ _ => by simp [Oracle.rhsWith, he, noProp]
        refine other hw ?_
        rw [hO.ext_equal _ _ _ hw]
        simp [he, noProp]

/-- On two values of a shape, the question of their extensional equality is well-founded. -/
theorem wf_ext_equal {T : Shape} {a b : Value} (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) :
    O.WF (.ext_equal P a b) :=
  (ext_equal_eqB_lt hO hL _ T a b (Nat.lt_succ_self _) ha hb).1

/-- On two values of a shape, extensional equality is the comparison of values with enough fuel. -/
theorem ext_equal_eqB {T : Shape} {a b : Value} (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) :
    O.ext_equal P a b = eqB O P a b :=
  (ext_equal_eqB_lt hO hL _ T a b (Nat.lt_succ_self _) ha hb).2

/-- On two values of a shape, `value_eq` gives their extensional equality from some fuel on. -/
theorem veq_ext_equal {T : Shape} {a b : Value} (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) :
    Veq O P a b (O.ext_equal P a b) := by
  rw [ext_equal_eqB hO hL ha hb]
  exact veq_eqB (veq_total hO hL ha hb)

/-- On two values of a shape, extensional equality is symmetric. -/
theorem ext_equal_symm {T : Shape} {a b : Value} (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) :
    O.ext_equal P b a = O.ext_equal P a b :=
  Ev.unique (veq_ext_equal hO hL hb ha) (veq_symm hO hL ha hb (veq_ext_equal hO hL ha hb))

/-- Where no sort has an equality of its own, `value_eq` gives the extensional equality of two
values of a shape at every fuel. -/
theorem value_eq_ext_equal (hEq : ∀ c, sort_equality P c = none) {T : Shape} {a b : Value}
    (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) (fuel : Int) :
    O.value_eq P fuel a b = .Ok (O.ext_equal P a b) := by
  obtain ⟨N, hN⟩ := veq_ext_equal hO hL ha hb
  rw [value_eq_fuel hO hEq fuel (max N fuel) a b]
  exact hN _ (Int.le_max_left _ _)
end

section
variable {O : Oracle} {P : Program}

/-- Membership in a set by `value_eq` is extensional membership, where `value_eq` compares each
element with the value as their extensional equality does. -/
theorem set_contains_ext (hO : O.SoundRest) {fuel : Int} {v : Value} : ∀ (xs : List Value),
    (∀ x ∈ xs, O.value_eq P fuel x v = .Ok (O.ext_equal P v x)) →
    O.set_contains P fuel xs v = .Ok (ext_member O P xs v)
  | [], _ => by rw [hO.set_contains]; rfl
  | x :: xs, h => by
    rw [hO.set_contains]
    simp only [h x List.mem_cons_self, ext_member]
    by_cases e : O.ext_equal P v x = true
    · simp [e]
    · simp [e, set_contains_ext hO xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Inclusion of sets by `value_eq` is extensional inclusion, likewise. -/
theorem subset_ext (hO : O.SoundRest) {fuel : Int} {ys : List Value} : ∀ (xs : List Value),
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P fuel y x = .Ok (O.ext_equal P x y)) →
    O.subset P fuel xs ys = .Ok (ext_subset O P xs ys)
  | [], _ => by rw [hO.subset]; rfl
  | x :: xs, h => by
    rw [hO.subset]
    simp only [set_contains_ext hO ys (fun y hy => h x List.mem_cons_self y hy), ext_subset]
    by_cases e : ext_member O P ys x = true
    · simp [e, subset_ext hO xs (fun x' hx' y hy => h x' (List.mem_cons_of_mem _ hx') y hy)]
    · simp [e]
end

end Inox.Quotient

