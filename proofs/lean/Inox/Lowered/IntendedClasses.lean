/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.IntendedTyped
import Inox.Classes
import Inox.ClassCodes

namespace Inox.Lowered

open Inox.Semantics
open Inox.Equivalent (EV EVs eqv_iff eqv_elim scalar values_cons)
open Inox.Classes (Gen Same Sames)
open Inox.Encoded (IsPrim)

/-!
# The coding by classes is a congruence for application

Where the codes of function values are their classes of equivalent values (`ClassCoded`), two
function values of one code are in one class, and so are arguments that are lowered to the same
values, where they are of kinds whose lowering keeps them apart (`FK`): applying them gives
results of one class (`Inox.Classes.apply_same`), which have the same lowerings. So the codes are
a congruence for the applications through the dispatchers (`appCongr_classes`), the hypothesis
`AppCongr` of `intended_hApp`.

The kinds of `FK` leave out the kinds whose lowering forgets part of the value: `any`, which
relates any two propositions, sets compared by their members (`mset`), whose order the lowering
forgets, and the closures of `fn`, which the lowering to codes replaces.

The lowering of sets and maps compared position by position forgets the types of their elements,
keys and values, which the equivalence compares up to their refinements. So arguments of these
kinds are kept apart where their bases have one erasure (`BA`), as they have where they are of one
type of the parameters of the dispatchers (`kbs_ba`).
-/

/-! ## Classes of values of a shape -/

section Shapes

theorem forall₂_symm {R : Value → Value → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {xs ys : List Value}, List.Forall₂ R xs ys → List.Forall₂ R ys xs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (hR _ _ h) (forall₂_symm hR hs)

theorem forall₂_trans {R : Value → Value → Prop} (hR : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs ys zs : List Value}, List.Forall₂ R xs ys → List.Forall₂ R ys zs →
      List.Forall₂ R xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h hs, .cons h' hs' =>
    .cons (hR _ _ _ h h') (forall₂_trans hR hs hs')

theorem forall₂_refl : ∀ xs : List Value, List.Forall₂ Same xs xs
  | [] => .nil
  | x :: xs => .cons (.refl x) (forall₂_refl xs)

theorem evs_forall₂ : ∀ {vs ws : List Value}, EVs vs ws → List.Forall₂ Same vs ws
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | _ :: _, _ :: _, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    exact .cons (.step h.1) (evs_forall₂ h.2)

/-- Lists of values of one class, position by position, are of one class. -/
theorem sames_of_forall₂ : ∀ {vs ws : List Value}, List.Forall₂ Same vs ws → Sames vs ws
  | [], [], .nil => Inox.Classes.Sames.nil
  | _ :: _, _ :: _, .cons h hs => Inox.Classes.Sames.cons h (sames_of_forall₂ hs)

/-- Lists of values of one class are of one class position by position. -/
theorem forall₂_of_sames {vs ws : List Value} (h : Sames vs ws) : List.Forall₂ Same vs ws := by
  induction h with
  | step h => exact evs_forall₂ h
  | symm _ ih => exact forall₂_symm (fun _ _ h => .symm h) ih
  | trans _ _ ih1 ih2 => exact forall₂_trans (fun _ _ _ h h' => .trans h h') ih1 ih2

theorem ev_tuple {vs ws : List Value} : EV (.TupleV vs) (.TupleV ws) ↔ EVs vs ws := by
  rw [EV, eqv_iff]
  simp [Inox.Equivalent.Inv, EVs]

theorem ev_adt {c : Id} {tps : List Ty} {vs ws : List Value} :
    EV (.ADTV c tps vs) (.ADTV c tps ws) ↔ EVs vs ws := by
  rw [EV, eqv_iff]
  simp [Inox.Equivalent.Inv, EVs]

/-- Tuples of components of one class are of one class. -/
theorem same_tuple_of {vs ws : List Value} (h : List.Forall₂ Same vs ws) :
    Same (.TupleV vs) (.TupleV ws) :=
  Gen.map (R := EVs) (S := EV) (fun a => Value.TupleV a) (fun _ _ hab => ev_tuple.2 hab) (sames_of_forall₂ h)

/-- Values of a constructor of fields of one class are of one class. -/
theorem same_adt_of {c : Id} {tps : List Ty} {vs ws : List Value}
    (h : List.Forall₂ Same vs ws) : Same (.ADTV c tps vs) (.ADTV c tps ws) :=
  Gen.map (R := EVs) (S := EV) (fun a => Value.ADTV c tps a) (fun _ _ hab => ev_adt.2 hab) (sames_of_forall₂ h)

/-- What `Same v w` says of the shapes of `v` and `w`, both ways. -/
abbrev ShapeSame (v w : Value) : Prop :=
  (∀ vs, v = .TupleV vs → ∃ ws, w = .TupleV ws ∧ List.Forall₂ Same vs ws) ∧
  (∀ ws, w = .TupleV ws → ∃ vs, v = .TupleV vs ∧ List.Forall₂ Same vs ws) ∧
  (∀ c tps vs, v = .ADTV c tps vs → ∃ ws, w = .ADTV c tps ws ∧ List.Forall₂ Same vs ws) ∧
  (∀ c tps ws, w = .ADTV c tps ws → ∃ vs, v = .ADTV c tps vs ∧ List.Forall₂ Same vs ws) ∧
  ((∃ ps b env, v = .ClosureV ps b env) ↔ (∃ ps b env, w = .ClosureV ps b env))

theorem shapeSame_ev {v w : Value} (h : EV v w) : ShapeSame v w := by
  apply eqv_elim (motive := ShapeSame) v w h <;> unfold ShapeSame
  · intro v hv
    refine ⟨fun vs e => ⟨vs, e, forall₂_refl _⟩,
      fun ws e => ⟨ws, e, forall₂_refl _⟩,
      fun c tps vs e => ⟨vs, e, forall₂_refl _⟩,
      fun c tps ws e => ⟨ws, e, forall₂_refl _⟩, Iff.rfl⟩
  · intro vs ws h
    refine ⟨fun vs' e => ?_, fun ws' e => ?_, fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), ?_⟩
    · cases e; exact ⟨ws, rfl, evs_forall₂ h⟩
    · cases e; exact ⟨vs, rfl, evs_forall₂ h⟩
    · simp
  · intro ps b tys vars qs c tys2 vars2 pairs _ _
    refine ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), ?_⟩
    exact ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩
  · intro t u xs ys _ _
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), by simp⟩
  · intro t u xs ys _ _
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), by simp⟩
  · intro k t k2 t2 xs ys d e _ _ _ _
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), by simp⟩
  · intro c tps vs ws h
    refine ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun c' tps' vs' e => ?_,
      fun c' tps' ws' e => ?_, by simp⟩
    · cases e; exact ⟨ws, rfl, evs_forall₂ h⟩
    · cases e; exact ⟨vs, rfl, evs_forall₂ h⟩
  · intro t tys vars u tys2 vars2 pairs _ _
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e),
      fun _ _ _ e => (by cases e), by simp⟩

theorem shapeSame {v w : Value} (h : Same v w) : ShapeSame v w := by
  induction h with
  | step h => exact shapeSame_ev h
  | symm _ ih =>
    unfold ShapeSame at ih ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨fun vs e => ?_, fun ws e => ?_, fun c tps vs e => ?_, fun c tps ws e => ?_, h5.symm⟩
    · obtain ⟨ws, e', hs⟩ := h2 vs e
      exact ⟨ws, e', forall₂_symm (fun _ _ h => .symm h) hs⟩
    · obtain ⟨vs, e', hs⟩ := h1 ws e
      exact ⟨vs, e', forall₂_symm (fun _ _ h => .symm h) hs⟩
    · obtain ⟨ws, e', hs⟩ := h4 c tps vs e
      exact ⟨ws, e', forall₂_symm (fun _ _ h => .symm h) hs⟩
    · obtain ⟨vs, e', hs⟩ := h3 c tps ws e
      exact ⟨vs, e', forall₂_symm (fun _ _ h => .symm h) hs⟩
  | trans _ _ ih1 ih2 =>
    unfold ShapeSame at ih1 ih2 ⊢
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih1
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih2
    have tr : ∀ {xs ys zs : List Value}, List.Forall₂ Same xs ys → List.Forall₂ Same ys zs →
        List.Forall₂ Same xs zs := forall₂_trans (fun _ _ _ h h' => .trans h h')
    refine ⟨fun vs e => ?_, fun ws e => ?_, fun c tps vs e => ?_, fun c tps ws e => ?_,
      a5.trans b5⟩
    · obtain ⟨us, e1, hs1⟩ := a1 vs e
      obtain ⟨ws, e2, hs2⟩ := b1 us e1
      exact ⟨ws, e2, tr hs1 hs2⟩
    · obtain ⟨us, e1, hs1⟩ := b2 ws e
      obtain ⟨vs, e2, hs2⟩ := a2 us e1
      exact ⟨vs, e2, tr hs2 hs1⟩
    · obtain ⟨us, e1, hs1⟩ := a3 c tps vs e
      obtain ⟨ws, e2, hs2⟩ := b3 c tps us e1
      exact ⟨ws, e2, tr hs1 hs2⟩
    · obtain ⟨us, e1, hs1⟩ := b4 c tps ws e
      obtain ⟨vs, e2, hs2⟩ := a4 c tps us e1
      exact ⟨vs, e2, tr hs2 hs1⟩

/-- Sets of elements of one class, position by position, with bases of one erasure are of one
class. -/
theorem same_set_of {A B : Ty} {xs ys : List Value} (hb : erase A = erase B)
    (h : List.Forall₂ Same xs ys) : Same (.SetV A xs) (.SetV B ys) :=
  .trans (Gen.map (R := EVs) (S := EV) (fun a => Value.SetV A a)
      (fun _ _ hab => Inox.Equivalent.ev_set' rfl hab) (sames_of_forall₂ h))
    (.step (Inox.Equivalent.ev_set' hb (Inox.Equivalent.values_refl' ys)))

/-- What `Same v w` says of sets, both ways. -/
abbrev SetShape (v w : Value) : Prop :=
  (∀ A xs, v = .SetV A xs → ∃ B ys, w = .SetV B ys ∧ erase A = erase B ∧
    List.Forall₂ Same xs ys) ∧
  (∀ B ys, w = .SetV B ys → ∃ A xs, v = .SetV A xs ∧ erase A = erase B ∧
    List.Forall₂ Same xs ys)

theorem setShape_ev {v w : Value} (h : EV v w) : SetShape v w := by
  apply eqv_elim (motive := SetShape) v w h <;> unfold SetShape
  · intro v _
    exact ⟨fun A xs e => ⟨A, xs, e, rfl, forall₂_refl _⟩,
      fun B ys e => ⟨B, ys, e, rfl, forall₂_refl _⟩⟩
  · intros; exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
  · intros; exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
  · intro t u xs ys hb h
    exact ⟨fun _ _ e => by cases e; exact ⟨u, ys, rfl, hb, evs_forall₂ h⟩,
      fun _ _ e => by cases e; exact ⟨t, xs, rfl, hb, evs_forall₂ h⟩⟩
  all_goals (intros; exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩)

theorem setShape {v w : Value} (h : Same v w) : SetShape v w := by
  induction h with
  | step h => exact setShape_ev h
  | symm _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun A xs e => ?_, fun B ys e => ?_⟩
    · obtain ⟨B, ys, e', hb, hs⟩ := h2 A xs e
      exact ⟨B, ys, e', hb.symm, forall₂_symm (fun _ _ h => .symm h) hs⟩
    · obtain ⟨A, xs, e', hb, hs⟩ := h1 B ys e
      exact ⟨A, xs, e', hb.symm, forall₂_symm (fun _ _ h => .symm h) hs⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨a1, a2⟩ := ih1
    obtain ⟨b1, b2⟩ := ih2
    have tr : ∀ {xs ys zs : List Value}, List.Forall₂ Same xs ys → List.Forall₂ Same ys zs →
        List.Forall₂ Same xs zs := forall₂_trans (fun _ _ _ h h' => .trans h h')
    refine ⟨fun A xs e => ?_, fun B ys e => ?_⟩
    · obtain ⟨_, us, e1, hb1, hs1⟩ := a1 A xs e
      obtain ⟨C, ws, e2, hb2, hs2⟩ := b1 _ us e1
      exact ⟨C, ws, e2, hb1.trans hb2, tr hs1 hs2⟩
    · obtain ⟨_, us, e1, hb1, hs1⟩ := b2 B ys e
      obtain ⟨C, vs, e2, hb2, hs2⟩ := a2 _ us e1
      exact ⟨C, vs, e2, hb2.trans hb1, tr hs2 hs1⟩

/-- The keys and the values of the entries of a map, in order. -/
def flatE : List MapEntry → List Value
  | [] => []
  | .MapEntry a b :: xs => a :: b :: flatE xs

/-- The entries of keys and values in order. -/
def entE : List Value → List MapEntry
  | a :: b :: vs => .MapEntry a b :: entE vs
  | _ => []

theorem entE_flatE : ∀ xs : List MapEntry, entE (flatE xs) = xs
  | [] => rfl
  | .MapEntry a b :: xs => by simp [flatE, entE, entE_flatE xs]

theorem em_entE : ∀ {vs ws : List Value}, EVs vs ws → Inox.Equivalent.EM (entE vs) (entE ws)
  | [], [], _ => by simp [entE, Inox.Equivalent.EM]
  | [_], [_], _ => by simp [entE, Inox.Equivalent.EM]
  | a :: b :: vs, c :: d :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [entE, Inox.Equivalent.EM, Inox.Equivalent.map_cons, h.1, h.2.1, Bool.and_self,
      Bool.true_and]
    exact em_entE h.2.2
  | [], _ :: _, h | _ :: _, [], h => by simp [EVs] at h
  | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => by simp [EVs, values_cons] at h

theorem em_forall₂ : ∀ {xs ys : List MapEntry}, Inox.Equivalent.EM xs ys →
    List.Forall₂ Same (flatE xs) (flatE ys)
  | [], [], _ => .nil
  | .MapEntry a b :: xs, .MapEntry c d :: ys, h => by
    simp only [Inox.Equivalent.EM, Inox.Equivalent.map_cons, Bool.and_eq_true] at h
    exact .cons (.step h.1.1) (.cons (.step h.1.2) (em_forall₂ h.2))
  | [], _ :: _, h | _ :: _, [], h => by simp [Inox.Equivalent.EM] at h

/-- Maps of keys and values of one class, position by position, defaults of one class and bases
of one erasure are of one class. -/
theorem same_map_of {A B A' B' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hA : erase A = erase A') (hB : erase B = erase B')
    (h : List.Forall₂ Same (flatE xs) (flatE ys)) (hd : Same d e) :
    Same (.MapV A B xs d) (.MapV A' B' ys e) := by
  have h1 : Same (.MapV A B xs d) (.MapV A B ys d) := by
    have := Gen.map (R := EVs) (S := EV) (fun vs => Value.MapV A B (entE vs) d)
      (fun _ _ hab => Inox.Equivalent.ev_map (em_entE hab) (Inox.Equivalent.eqv_refl d))
      (sames_of_forall₂ h)
    simpa [entE_flatE] using this
  have h2 : Same (.MapV A B ys d) (.MapV A B ys e) :=
    Gen.map (R := EV) (S := EV) (fun x => Value.MapV A B ys x)
      (fun _ _ hab => Inox.Equivalent.ev_map (Inox.Equivalent.map_refl' ys) hab) hd
  exact .trans h1 (.trans h2 (.step (Inox.Equivalent.ev_map' hA hB
    (Inox.Equivalent.map_refl' ys) (Inox.Equivalent.eqv_refl e))))

/-- What `Same v w` says of maps, both ways. -/
abbrev MapShape (v w : Value) : Prop :=
  (∀ A B xs d, v = .MapV A B xs d → ∃ A' B' ys e, w = .MapV A' B' ys e ∧
    erase A = erase A' ∧ erase B = erase B' ∧ List.Forall₂ Same (flatE xs) (flatE ys) ∧
    Same d e) ∧
  (∀ A' B' ys e, w = .MapV A' B' ys e → ∃ A B xs d, v = .MapV A B xs d ∧
    erase A = erase A' ∧ erase B = erase B' ∧ List.Forall₂ Same (flatE xs) (flatE ys) ∧
    Same d e)

theorem mapShape_ev {v w : Value} (h : EV v w) : MapShape v w := by
  apply eqv_elim (motive := MapShape) v w h <;> unfold MapShape
  · intro v _
    exact ⟨fun A B xs d e => ⟨A, B, xs, d, e, rfl, rfl, forall₂_refl _, .refl _⟩,
      fun A B ys d e => ⟨A, B, ys, d, e, rfl, rfl, forall₂_refl _, .refl _⟩⟩
  · intros; exact ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  · intros; exact ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  · intros; exact ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  · intros; exact ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  · intro k t k2 t2 xs ys d1 d2 hk ht h hd
    exact ⟨fun _ _ _ _ e => by
        cases e; exact ⟨k2, t2, ys, d2, rfl, hk, ht, em_forall₂ h, .step hd⟩,
      fun _ _ _ _ e => by cases e; exact ⟨k, t, xs, d1, rfl, hk, ht, em_forall₂ h, .step hd⟩⟩
  all_goals (intros; exact ⟨fun _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e)⟩)

theorem mapShape {v w : Value} (h : Same v w) : MapShape v w := by
  induction h with
  | step h => exact mapShape_ev h
  | symm _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun A B xs d e => ?_, fun A B ys d e => ?_⟩
    · obtain ⟨A', B', ys, d', e', ha, hb, hs, hd⟩ := h2 A B xs d e
      exact ⟨A', B', ys, d', e', ha.symm, hb.symm, forall₂_symm (fun _ _ h => .symm h) hs,
        .symm hd⟩
    · obtain ⟨A', B', xs, d', e', ha, hb, hs, hd⟩ := h1 A B ys d e
      exact ⟨A', B', xs, d', e', ha.symm, hb.symm, forall₂_symm (fun _ _ h => .symm h) hs,
        .symm hd⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨a1, a2⟩ := ih1
    obtain ⟨b1, b2⟩ := ih2
    have tr : ∀ {xs ys zs : List Value}, List.Forall₂ Same xs ys → List.Forall₂ Same ys zs →
        List.Forall₂ Same xs zs := forall₂_trans (fun _ _ _ h h' => .trans h h')
    refine ⟨fun A B xs d e => ?_, fun A B ys d e => ?_⟩
    · obtain ⟨_, _, us, u, e1, ha1, hb1, hs1, hd1⟩ := a1 A B xs d e
      obtain ⟨A', B', ws, w, e2, ha2, hb2, hs2, hd2⟩ := b1 _ _ us u e1
      exact ⟨A', B', ws, w, e2, ha1.trans ha2, hb1.trans hb2, tr hs1 hs2, .trans hd1 hd2⟩
    · obtain ⟨_, _, us, u, e1, ha1, hb1, hs1, hd1⟩ := b2 A B ys d e
      obtain ⟨A', B', vs, w, e2, ha2, hb2, hs2, hd2⟩ := a2 _ _ us u e1
      exact ⟨A', B', vs, w, e2, ha2.trans ha1, hb2.trans hb1, tr hs2 hs1, .trans hd2 hd1⟩

mutual
/-- The bases of the sets of the kinds of `k` in `v` and `w` have one erasure: what the
lowering of the kinds forgets of a set. -/
def BA : LK → Value → Value → Prop
  | .set _, v, w => match v, w with
    | .SetV A _, .SetV B _ => erase A = erase B
    | _, _ => True
  | .map _ _, v, w => match v, w with
    | .MapV A B _ _, .MapV A' B' _ _ => erase A = erase A' ∧ erase B = erase B'
    | _, _ => True
  | .tuple ks, v, w => match v, w with
    | .TupleV vs, .TupleV ws => BAs ks vs ws
    | _, _ => True
  | _, _, _ => True
/-- `BA` of each component. -/
def BAs : List LK → List Value → List Value → Prop
  | k :: ks, v :: vs, w :: ws => BA k v w ∧ BAs ks vs ws
  | _, _, _ => True
end

end Shapes

/-! ## The kinds whose lowering keeps values of different classes apart -/


mutual
/-- The kinds whose lowering keeps values of different classes apart, and whose lowerings are
kept by values of one class. -/
def FK : LK → Bool
  | .int | .prim | .bool | .bv _ _ | .real | .char | .unit | .sbv _ | .fp _ _ | .rm | .wrap _
  | .code _ | .data _ => true
  | .set e => e.noSet
  | .map a b => a.noSet && b.noSet
  | .tuple ks => FKs ks
  | _ => false
/-- `FK` of each kind. -/
def FKs : List LK → Bool
  | [] => true
  | k :: ks => FK k && FKs ks
end

/-- The codes stand for classes of equivalent values: the function values of a code are those of
the class of any of them. -/
def ClassCoded (C : Codes) : Prop :=
  ∀ j B, C j = some B → ∀ u w, B u → (B w ↔ Same u w)

open Classical in
/-- The codes of the classes of equivalent values (`Inox.Classes.classCode`): the function values
of a code are those of its class. It is `Inox.Joined.codes Inox.Classes.classCode`. -/
noncomputable def classCodes (j : Int) : Option (Value → Prop) :=
  if ∃ v, Inox.Classes.classCode v = j then some fun u => Inox.Classes.classCode u = j else none

/-- The codes of the classes stand for classes. -/
theorem classCoded_classCodes : ClassCoded classCodes := by
  intro j B hj u w hu
  simp only [classCodes] at hj
  split at hj
  · cases hj
    constructor
    · intro hw; exact Inox.Classes.classCode_eq_iff.1 (hu.trans hw.symm)
    · intro hs; exact (Inox.Classes.classCode_eq_iff.2 hs).symm.trans hu
  · cases hj

/-- Every closure has the code of its class. -/
theorem codesAll_classCodes : CodesAll classCodes := by
  intro ps b e
  refine ⟨Inox.Classes.classCode (.ClosureV ps b e),
    fun u => Inox.Classes.classCode u = Inox.Classes.classCode (.ClosureV ps b e), ?_, rfl⟩
  simp [classCodes]

section Lowerings

variable {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
  {K : Id → Option Id} {C : Codes}

/-- What the lowering of `T`, `Cd`, `K` and `C` needs to keep values of different classes apart:
the codes stand for classes, the values of the code kinds are closures, the constructors are
lowered to distinct constructors, and the fields of the constructors are of the kinds of `FK`. -/
structure Faithful (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop)
    (K : Id → Option Id) (C : Codes) : Prop where
  classes : ClassCoded C
  closures : ∀ g v, Cd g v → ∃ ps b env, v = .ClosureV ps b env
  ctorInj : ∀ c1 c2 c', K c1 = some c' → K c2 = some c' → c1 = c2
  fields : ∀ c s tps ks, T c = some (s, tps, ks) → FKs ks = true

theorem has_prim_of {k : LK} {v : Value} (h : Has T Cd k v)
    (hk : k = .int ∨ k = .prim ∨ k = .bool ∨ (∃ s w, k = .bv s w) ∨ k = .real ∨ k = .char ∨
      k = .unit ∨ (∃ w, k = .sbv w) ∨ (∃ e s, k = .fp e s) ∨ k = .rm ∨ ∃ c, k = .wrap c) :
    IsPrim v = true := by
  cases h <;> simp_all [IsPrim]

/-- Lists of primitive values of one class, position by position, are equal. -/
theorem forall₂_same_prims : ∀ {xs ys : List Value}, (∀ x ∈ xs, IsPrim x = true) →
    List.Forall₂ Same xs ys → ys = xs
  | [], [], _, .nil => rfl
  | x :: xs, y :: ys, hp, .cons h hs => by
    have hx := hp x (by simp)
    rw [forall₂_same_prims (fun z hz => hp z (by simp [hz])) hs,
      h.scalar (by cases x <;> simp_all [IsPrim, scalar])]

/-- Lists of entries of primitive keys and values of one class, position by position, are equal. -/
theorem entries_same_prims : ∀ {xs ys : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → IsPrim a = true ∧ IsPrim b = true) →
    List.Forall₂ Same (flatE xs) (flatE ys) → ys = xs
  | [], [], _, _ => rfl
  | [], .MapEntry _ _ :: _, _, h => by simp [flatE] at h
  | .MapEntry _ _ :: _, [], _, h => by simp [flatE] at h
  | .MapEntry a b :: xs, .MapEntry c d :: ys, hp, h => by
    simp only [flatE, List.forall₂_cons] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hab := hp a b (by simp)
    rw [entries_same_prims (fun a' b' hm => hp a' b' (List.mem_cons_of_mem _ hm)) h3,
      h1.scalar (by cases a <;> simp_all [IsPrim, scalar]),
      h2.scalar (by cases b <;> simp_all [IsPrim, scalar])]

theorem vr_closure {v v' : Value} (h : VR K C v v') {ps : List Param} {b : Expr} {env : Env}
    (hv : v = .ClosureV ps b env) : ∃ j B, v' = .IntV j ∧ C j = some B ∧ B v := by
  cases h with
  | prim hp => subst hv; simp [IsPrim] at hp
  | code hC hB => cases hv; exact ⟨_, _, rfl, hC, hB⟩
  | adt _ _ => cases hv
  | tuple _ => cases hv
  | prop _ _ _ _ => cases hv
  | set _ _ => cases hv
  | map _ _ _ _ => cases hv

theorem vrs_forall₂ : ∀ {vs vs' : List Value}, VRs K C vs vs' → List.Forall₂ (VR K C) vs vs'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (vrs_forall₂ hs)

theorem vrs_of_forall₂ : ∀ {vs vs' : List Value}, List.Forall₂ (VR K C) vs vs' → VRs K C vs vs'
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (vrs_of_forall₂ hs)

/-- Values of a kind of `FK` that are lowered to the same value are of one class. -/
theorem vr_inj (hF : Faithful T Cd K C) {k : LK} {v1 : Value} (h1 : Has T Cd k v1) :
    FK k = true → ∀ {v2 v' : Value}, Has T Cd k v2 → VR K C v1 v' → VR K C v2 v' →
      Same v1 v2 := by
  induction h1 with
  | int n =>
    intro _ v2 v' h2 r1 r2
    rw [vr_prim r1 rfl] at r2
    rw [vr_prim r2 (has_prim_of h2 (by simp))]; exact .refl _
  | @prim v hp =>
    intro _ v2 v' h2 r1 r2
    rw [vr_prim r1 hp] at r2
    rw [vr_prim r2 (has_prim_of h2 (by simp))]; exact .refl _
  | any _ => intro hk; simp [FK] at hk
  | tupleNil =>
    intro _ v2 v' h2 r1 r2
    cases h2; exact .refl _
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 r1 r2
    simp only [FK, FKs, Bool.and_eq_true] at hk
    cases h2 with
    | tupleCons h2a h2r =>
    rename_i w ws
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | tuple hs1 =>
    cases r2 with
    | prim hp => simp [IsPrim] at hp
    | tuple hs2 =>
    cases hs1 with
    | cons ra ras =>
    cases hs2 with
    | cons rb rbs =>
    have e1 := ih hk.1 h2a ra rb
    have e2 := ihr (by simpa [FK] using hk.2) h2r (.tuple ras) (.tuple rbs)
    obtain ⟨us, eu, hus⟩ := (shapeSame e2).1 vs rfl
    cases eu
    exact same_tuple_of (.cons e1 hus)
  | @data s c tps ks vs hc h ih =>
    intro _ v2 v' h2 r1 r2
    cases h2 with
    | data hc2 h2 =>
    rename_i c2 tps2 ks2 vs2
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | adt hK1 hs1 =>
    cases r2 with
    | prim hp => simp [IsPrim] at hp
    | adt hK2 hs2 =>
    obtain rfl := hF.ctorInj _ _ _ hK1 hK2
    rw [hc] at hc2
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    obtain ⟨-, rfl, rfl⟩ := hc2
    have e := ih (by simpa [FK] using hF.fields _ _ _ _ hc) h2 (.tuple hs1) (.tuple hs2)
    obtain ⟨us, eu, hus⟩ := (shapeSame e).1 vs rfl
    cases eu
    exact same_adt_of hus
  | @code g v hcd =>
    intro _ v2 v' h2 r1 r2
    cases h2 with
    | code hcd2 =>
    obtain ⟨ps, b, env, rfl⟩ := hF.closures _ _ hcd
    obtain ⟨ps2, b2, env2, rfl⟩ := hF.closures _ _ hcd2
    obtain ⟨j, B, rfl, hj, hB⟩ := vr_closure r1 rfl
    obtain ⟨j2, B2, e, hj2, hB2⟩ := vr_closure r2 rfl
    cases e
    rw [hj] at hj2
    cases hj2
    exact (hF.classes _ _ hj _ _ hB).1 hB2
  | set _ =>
    intro _ v2 v' h2 r1 r2
    cases h2
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | set he1 _ =>
    cases r2 with
    | prim hp => simp [IsPrim] at hp
    | set he2 _ => exact same_set_of (he1.trans he2.symm) (forall₂_refl _)
  | map _ _ _ =>
    intro _ v2 v' _ r1 r2
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | map hA1 hB1 _ _ =>
    cases r2 with
    | prim hp => simp [IsPrim] at hp
    | map hA2 hB2 _ _ =>
      exact same_map_of (hA1.trans hA2.symm) (hB1.trans hB2.symm) (forall₂_refl _) (.refl _)
  | wrap i | bool _ | mset _ | bv _ | char _ | unit | real _ | sbv _ | fp _ _
  | rm _ | str _ | fn _ | mmap =>
    first
      | (intro hk; simp [FK] at hk; done)
      | (intro _ v2 v' h2 r1 r2
         rw [vr_prim r1 (by simp [IsPrim])] at r2
         rw [vr_prim r2 (has_prim_of h2 (by simp))]; exact .refl _)

/-- Values of one class of a kind of `FK` have the same lowerings. -/
theorem vr_same (hF : Faithful T Cd K C) {k : LK} {v1 : Value} (h1 : Has T Cd k v1) :
    FK k = true → ∀ {v2 v' : Value}, Has T Cd k v2 → Same v1 v2 → VR K C v1 v' →
      VR K C v2 v' := by
  induction h1 with
  | int n =>
    intro _ v2 v' _ hs r1
    rw [hs.scalar rfl]; exact r1
  | @prim v hp =>
    intro _ v2 v' _ hs r1
    rw [hs.scalar (by cases v <;> simp_all [IsPrim, scalar])]; exact r1
  | any _ => intro hk; simp [FK] at hk
  | tupleNil =>
    intro _ v2 v' h2 _ r1
    cases h2; exact r1
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 hs r1
    simp only [FK, FKs, Bool.and_eq_true] at hk
    obtain ⟨ws, rfl, hws⟩ := (shapeSame hs).1 _ rfl
    cases hws with
    | cons hw hws =>
    cases h2 with
    | tupleCons h2a h2r =>
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | tuple hs1 =>
    cases hs1 with
    | cons ra ras =>
    have e1 := ih hk.1 h2a hw ra
    have e2 := ihr (by simpa [FK] using hk.2) h2r (same_tuple_of hws) (.tuple ras)
    cases e2 with
    | prim hp => simp [IsPrim] at hp
    | tuple hs2 => exact .tuple (.cons e1 hs2)
  | @data s c tps ks vs hc h ih =>
    intro _ v2 v' h2 hs r1
    obtain ⟨ws, rfl, hws⟩ := (shapeSame hs).2.2.1 _ _ _ rfl
    cases h2 with
    | data hc2 h2 =>
    rw [hc] at hc2
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    obtain ⟨-, -, rfl⟩ := hc2
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | adt hK1 hs1 =>
    have e := ih (by simpa [FK] using hF.fields _ _ _ _ hc) h2 (same_tuple_of hws) (.tuple hs1)
    cases e with
    | prim hp => simp [IsPrim] at hp
    | tuple hs2 => exact .adt hK1 hs2
  | @code g v hcd =>
    intro _ v2 v' h2 hs r1
    cases h2 with
    | code hcd2 =>
    obtain ⟨ps, b, env, rfl⟩ := hF.closures _ _ hcd
    obtain ⟨ps2, b2, env2, rfl⟩ := hF.closures _ _ hcd2
    obtain ⟨j, B, rfl, hj, hB⟩ := vr_closure r1 rfl
    exact .code hj ((hF.classes _ _ hj _ _ hB).2 hs)
  | @set e A xs h =>
    intro _ v2 v' _ hs r1
    obtain ⟨B, ys, rfl, hb, hys⟩ := (setShape hs).1 A xs rfl
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | set he1 hp =>
    obtain rfl := forall₂_same_prims hp hys
    exact .set (hb.symm.trans he1) hp
  | @map a b A B xs d hk hw hd =>
    intro _ v2 v' _ hs r1
    obtain ⟨A2, B2, ys, d2, rfl, hA, hB, hys, hd'⟩ := (mapShape hs).1 A B xs d rfl
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | map hA1 hB1 hp hdp =>
    obtain rfl := entries_same_prims hp hys
    obtain rfl := hd'.scalar (by cases d <;> simp_all [IsPrim, scalar])
    exact .map (hA.symm.trans hA1) (hB.symm.trans hB1) hp hdp
  | wrap i | bool _ | mset _ | bv _ | char _ | unit | real _ | sbv _ | fp _ _
  | rm _ | str _ | fn _ | mmap =>
    first
      | (intro hk; simp [FK] at hk; done)
      | (intro _ v2 v' _ hs r1
         rw [hs.scalar (by simp [scalar])]; exact r1)

theorem rmCode_inj {m m' : RoundingMode} (h : rmCode m = rmCode m') : m = m' := by
  cases m <;> cases m' <;> simp_all [rmCode]

/-- Elements of a kind (not a set) that are lowered to the same value are of one class. -/
theorem ve_inj (hF : Faithful T Cd K C) {e : EK} (he : e.noSet = true) {x y x' : Value}
    (hx : Has T Cd e.lk x) (hy : Has T Cd e.lk y) (r1 : VE K C e x x') (r2 : VE K C e y x') :
    Same x y := by
  cases e with
  | prim p =>
    obtain ⟨-, rfl⟩ := r1
    obtain ⟨-, rfl⟩ := r2
    exact .refl _
  | wrap c =>
    obtain ⟨i, tps, rfl, rfl⟩ := r1
    obtain ⟨j, tps2, rfl, e⟩ := r2
    cases e
    exact .refl _
  | data s => exact vr_inj hF hx (by simp [EK.lk, FK]) hy r1 r2
  | set _ => simp [EK.noSet] at he

/-- Elements of a kind (not a set) of one class have the same lowerings. -/
theorem ve_same (hF : Faithful T Cd K C) {e : EK} (he : e.noSet = true) {x y x' : Value}
    (hx : Has T Cd e.lk x) (hy : Has T Cd e.lk y) (hs : Same x y) (r1 : VE K C e x x') :
    VE K C e y x' := by
  cases e with
  | prim p =>
    obtain ⟨hp, e⟩ := r1
    have hsc : scalar x = true := by
      cases p <;> simp only [PK.ofV] at hp <;>
        first | (obtain ⟨_, rfl⟩ := hp; rfl) | (obtain ⟨_, _, rfl⟩ := hp; rfl)
    have ey := hs.scalar hsc
    subst ey
    exact ⟨hp, e⟩
  | wrap c =>
    obtain ⟨i, tps, rfl, rfl⟩ := r1
    obtain rfl := hs.scalar rfl
    exact ⟨i, tps, rfl, rfl⟩
  | data s => exact vr_same hF hx (by simp [EK.lk, FK]) hy hs r1
  | set _ => simp [EK.noSet] at he

/-- `ve_inj` of each element. -/
theorem ves_inj (hF : Faithful T Cd K C) {e : EK} (he : e.noSet = true) :
    ∀ {xs ys zs : List Value}, (∀ x ∈ xs, Has T Cd e.lk x) → (∀ y ∈ ys, Has T Cd e.lk y) →
      Pw (VE K C e) xs zs → Pw (VE K C e) ys zs → List.Forall₂ Same xs ys
  | [], [], [], _, _, _, _ => .nil
  | x :: xs, y :: ys, z :: zs, hx, hy, r1, r2 =>
    .cons (ve_inj hF he (hx x (.head _)) (hy y (.head _)) r1.1 r2.1)
      (ves_inj hF he (fun a h => hx a (.tail _ h)) (fun a h => hy a (.tail _ h)) r1.2 r2.2)
  | [], _, _ :: _, _, _, r1, _ | _ :: _, _, [], _, _, r1, _ => by simp [Pw] at r1
  | _, [], _ :: _, _, _, _, r2 | _, _ :: _, [], _, _, _, r2 => by simp [Pw] at r2

/-- `ve_same` of each element. -/
theorem ves_same (hF : Faithful T Cd K C) {e : EK} (he : e.noSet = true) :
    ∀ {xs ys zs : List Value}, List.Forall₂ Same xs ys → (∀ x ∈ xs, Has T Cd e.lk x) →
      (∀ y ∈ ys, Has T Cd e.lk y) → Pw (VE K C e) xs zs → Pw (VE K C e) ys zs
  | [], [], zs, .nil, _, _, r1 => r1
  | x :: xs, y :: ys, z :: zs, .cons h hs, hx, hy, r1 =>
    ⟨ve_same hF he (hx x (.head _)) (hy y (.head _)) h r1.1,
      ves_same hF he hs (fun a h => hx a (.tail _ h)) (fun a h => hy a (.tail _ h)) r1.2⟩
  | _ :: _, _ :: _, [], _, _, _, r1 => by simp [Pw] at r1

/-- `ve_inj` of the keys and the values of each entry. -/
theorem ents_inj (hF : Faithful T Cd K C) {a b : EK} (ha : a.noSet = true) (hb : b.noSet = true) :
    ∀ {xs ys zs : List MapEntry},
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Has T Cd a.lk x) →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Has T Cd b.lk y) →
      (∀ x y, MapEntry.MapEntry x y ∈ ys → Has T Cd a.lk x) →
      (∀ x y, MapEntry.MapEntry x y ∈ ys → Has T Cd b.lk y) →
      PwE (VE K C a) (VE K C b) xs zs → PwE (VE K C a) (VE K C b) ys zs →
      List.Forall₂ Same (flatE xs) (flatE ys) := by
  intro xs
  induction xs with
  | nil =>
    intro ys zs _ _ _ _ r1 r2
    cases zs with
    | nil =>
      cases ys with
      | nil => exact .nil
      | cons => simp [PwE] at r2
    | cons => simp [PwE] at r1
  | cons x xs ih =>
    intro ys zs hk1 hw1 hk2 hw2 r1 r2
    obtain ⟨x1, x2⟩ := x
    cases zs with
    | nil => simp [PwE] at r1
    | cons z zs =>
      obtain ⟨z1, z2⟩ := z
      cases ys with
      | nil => simp [PwE] at r2
      | cons y ys =>
        obtain ⟨y1, y2⟩ := y
        simp only [PwE] at r1 r2
        show List.Forall₂ Same (x1 :: x2 :: flatE xs) (y1 :: y2 :: flatE ys)
        exact .cons (ve_inj hF ha (hk1 _ _ (.head _)) (hk2 _ _ (.head _)) r1.1 r2.1)
          (.cons (ve_inj hF hb (hw1 _ _ (.head _)) (hw2 _ _ (.head _)) r1.2.1 r2.2.1)
            (ih (fun _ _ h => hk1 _ _ (.tail _ h)) (fun _ _ h => hw1 _ _ (.tail _ h))
              (fun _ _ h => hk2 _ _ (.tail _ h)) (fun _ _ h => hw2 _ _ (.tail _ h)) r1.2.2 r2.2.2))

/-- `ve_same` of the keys and the values of each entry. -/
theorem ents_same (hF : Faithful T Cd K C) {a b : EK} (ha : a.noSet = true) (hb : b.noSet = true) :
    ∀ {xs ys zs : List MapEntry}, List.Forall₂ Same (flatE xs) (flatE ys) →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Has T Cd a.lk x) →
      (∀ x y, MapEntry.MapEntry x y ∈ xs → Has T Cd b.lk y) →
      (∀ x y, MapEntry.MapEntry x y ∈ ys → Has T Cd a.lk x) →
      (∀ x y, MapEntry.MapEntry x y ∈ ys → Has T Cd b.lk y) →
      PwE (VE K C a) (VE K C b) xs zs → PwE (VE K C a) (VE K C b) ys zs := by
  intro xs
  induction xs with
  | nil =>
    intro ys zs hs _ _ _ _ r1
    cases ys with
    | nil => exact r1
    | cons y ys => obtain ⟨y1, y2⟩ := y; cases hs
  | cons x xs ih =>
    intro ys zs hs hk1 hw1 hk2 hw2 r1
    obtain ⟨x1, x2⟩ := x
    cases ys with
    | nil => cases hs
    | cons y ys =>
      obtain ⟨y1, y2⟩ := y
      cases zs with
      | nil => simp [PwE] at r1
      | cons z zs =>
        obtain ⟨z1, z2⟩ := z
        simp only [PwE] at r1 ⊢
        have hs' : List.Forall₂ Same (x1 :: x2 :: flatE xs) (y1 :: y2 :: flatE ys) := hs
        cases hs' with
        | cons h1 hs' =>
        cases hs' with
        | cons h2 hs' =>
        exact ⟨ve_same hF ha (hk1 _ _ (.head _)) (hk2 _ _ (.head _)) h1 r1.1,
          ve_same hF hb (hw1 _ _ (.head _)) (hw2 _ _ (.head _)) h2 r1.2.1,
          ih hs' (fun _ _ h => hk1 _ _ (.tail _ h)) (fun _ _ h => hw1 _ _ (.tail _ h))
            (fun _ _ h => hk2 _ _ (.tail _ h)) (fun _ _ h => hw2 _ _ (.tail _ h)) r1.2.2⟩

/-- Values of a kind of `FK` that are lowered to the same value are of one class. -/
theorem vk_inj (hF : Faithful T Cd K C) {k : LK} {v1 : Value} (h1 : Has T Cd k v1) :
    FK k = true → ∀ {v2 v' : Value}, Has T Cd k v2 → BA k v1 v2 → VK K C k v1 v' →
      VK K C k v2 v' →
      Same v1 v2 := by
  induction h1 with
  | int n => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.int n) hk h2 r1 r2
  | prim hp => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.prim hp) hk h2 r1 r2
  | any _ => intro hk; simp [FK] at hk
  | bool b => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.bool b) hk h2 r1 r2
  | bv h => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.bv h) hk h2 r1 r2
  | real h => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.real h) hk h2 r1 r2
  | str _ => intro hk; simp [FK] at hk
  | data hc h => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.data hc h) hk h2 r1 r2
  | code hcd => intro hk v2 v' h2 _ r1 r2; exact vr_inj hF (.code hcd) hk h2 r1 r2
  | tupleNil => intro _ v2 v' h2 _ _ _; cases h2; exact .refl _
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 hb r1 r2
    simp only [FK, FKs, Bool.and_eq_true] at hk
    cases h2 with
    | tupleCons h2a h2r =>
    rename_i w ws
    simp only [BA, BAs] at hb
    cases v' with
    | TupleV us =>
      cases us with
      | nil => simp [VK, VKs] at r1
      | cons u us =>
        simp only [VK, VKs] at r1 r2
        have e1 := ih hk.1 h2a hb.1 r1.1 r2.1
        have e2 := ihr (by simpa [FK] using hk.2) h2r (v' := .TupleV us) (by simpa [BA] using hb.2)
          (by simpa [VK] using r1.2) (by simpa [VK] using r2.2)
        obtain ⟨us', eu, hus⟩ := (shapeSame e2).1 vs rfl
        cases eu
        exact same_tuple_of (.cons e1 hus)
    | _ => simp [VK] at r1
  | wrap i =>
    intro _ v2 v' h2 _ r1 r2
    cases h2
    obtain ⟨i1, t1, e1, rfl⟩ := r1
    obtain ⟨i2, t2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq, and_true] at e3
    rw [e3.2.2]; exact .refl _
  | char _ =>
    intro _ v2 v' h2 _ r1 r2
    cases h2
    obtain ⟨c1, e1, rfl⟩ := r1
    obtain ⟨c2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [e3]; exact .refl _
  | unit => intro _ v2 v' h2 _ _ _; cases h2; exact .refl _
  | sbv _ =>
    intro _ v2 v' h2 _ r1 r2
    cases h2
    obtain ⟨x1, e1, rfl⟩ := r1
    obtain ⟨x2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [e3]; exact .refl _
  | fp _ _ =>
    intro _ v2 v' h2 _ r1 r2
    cases h2
    obtain ⟨x1, e1, rfl⟩ := r1
    obtain ⟨x2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [e3]; exact .refl _
  | rm m =>
    intro _ v2 v' h2 _ r1 r2
    cases h2
    obtain ⟨m1, e1, rfl⟩ := r1
    obtain ⟨m2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [rmCode_inj e3]; exact .refl _
  | @set e A xs h =>
    intro hfk v2 v' h2 hb r1 r2
    simp only [FK] at hfk
    cases h2 with
    | set h2 =>
    simp only [BA] at hb
    cases v' with
    | SetV _ zs =>
      simp only [VK] at r1 r2
      exact same_set_of hb (ves_inj hF hfk h h2 r1 r2)
    | _ => simp [VK] at r1
  | @map a b A B xs d hk hw hd =>
    intro hfk v2 v' h2 hb r1 r2
    simp only [FK, Bool.and_eq_true] at hfk
    cases h2 with
    | map hk2 hw2 hd2 =>
    simp only [BA] at hb
    cases v' with
    | MapV _ _ zs d' =>
      simp only [VK] at r1 r2
      exact same_map_of hb.1 hb.2 (ents_inj hF hfk.1 hfk.2 hk hw hk2 hw2 r1.1 r2.1)
        (ve_inj hF hfk.2 hd hd2 r1.2 r2.2)
    | _ => simp [VK] at r1
  | mset _ | fn _ | mmap => intro hk; simp [FK] at hk

/-- Values of one class of a kind of `FK` have the same lowerings. -/
theorem vk_same (hF : Faithful T Cd K C) {k : LK} {v1 : Value} (h1 : Has T Cd k v1) :
    FK k = true → ∀ {v2 v' : Value}, Has T Cd k v2 → Same v1 v2 → VK K C k v1 v' →
      VK K C k v2 v' := by
  induction h1 with
  | int n => intro hk v2 v' h2 hs r1; exact vr_same hF (.int n) hk h2 hs r1
  | prim hp => intro hk v2 v' h2 hs r1; exact vr_same hF (.prim hp) hk h2 hs r1
  | any _ => intro hk; simp [FK] at hk
  | bool b => intro hk v2 v' h2 hs r1; exact vr_same hF (.bool b) hk h2 hs r1
  | bv h => intro hk v2 v' h2 hs r1; exact vr_same hF (.bv h) hk h2 hs r1
  | real h => intro hk v2 v' h2 hs r1; exact vr_same hF (.real h) hk h2 hs r1
  | str _ => intro hk; simp [FK] at hk
  | data hc h => intro hk v2 v' h2 hs r1; exact vr_same hF (.data hc h) hk h2 hs r1
  | code hcd => intro hk v2 v' h2 hs r1; exact vr_same hF (.code hcd) hk h2 hs r1
  | tupleNil => intro _ v2 v' h2 _ r1; cases h2; exact r1
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 hs r1
    simp only [FK, FKs, Bool.and_eq_true] at hk
    obtain ⟨ws, rfl, hws⟩ := (shapeSame hs).1 _ rfl
    cases hws with
    | cons hw hws =>
    cases h2 with
    | tupleCons h2a h2r =>
    cases v' with
    | TupleV us =>
      cases us with
      | nil => simp [VK, VKs] at r1
      | cons u us =>
        simp only [VK, VKs] at r1 ⊢
        exact ⟨ih hk.1 h2a hw r1.1, by
          simpa [VK] using ihr (by simpa [FK] using hk.2) h2r (same_tuple_of hws)
            (v' := .TupleV us) (by simpa [VK] using r1.2)⟩
    | _ => simp [VK] at r1
  | wrap _ | char _ | unit | sbv _ | fp _ _ | rm _ =>
    intro _ v2 v' _ hs r1
    rw [hs.scalar (by simp [scalar])]; exact r1
  | @set e A xs h =>
    intro hfk v2 v' h2 hs r1
    simp only [FK] at hfk
    obtain ⟨B, ys, rfl, -, hys⟩ := (setShape hs).1 A xs rfl
    cases h2 with
    | set h2 =>
    cases v' with
    | SetV _ zs =>
      simp only [VK] at r1 ⊢
      exact ves_same hF hfk hys h h2 r1
    | _ => simp [VK] at r1
  | @map a b A B xs d hk hw hd =>
    intro hfk v2 v' h2 hs r1
    simp only [FK, Bool.and_eq_true] at hfk
    obtain ⟨A', B', ys, d2, rfl, -, -, hys, hd'⟩ := (mapShape hs).1 A B xs d rfl
    cases h2 with
    | map hk2 hw2 hd2 =>
    cases v' with
    | MapV _ _ zs d' =>
      simp only [VK] at r1 ⊢
      exact ⟨ents_same hF hfk.1 hfk.2 hys hk hw hk2 hw2 r1.1, ve_same hF hfk.2 hd hd2 hd' r1.2⟩
    | _ => simp [VK] at r1
  | mset _ | fn _ | mmap => intro hk; simp [FK] at hk

/-- `vk_inj` of each argument. -/
theorem vks_inj (hF : Faithful T Cd K C) {ks : List LK} {vs1 : List Value}
    (h1 : Has T Cd (.tuple ks) (.TupleV vs1)) (hk : FKs ks = true) {vs2 vs' : List Value}
    (h2 : Has T Cd (.tuple ks) (.TupleV vs2)) (hb : BAs ks vs1 vs2) (r1 : VKs K C ks vs1 vs')
    (r2 : VKs K C ks vs2 vs') : Sames vs1 vs2 := by
  have e := vk_inj hF h1 (by simpa [FK] using hk) h2 (by simpa [BA] using hb) (v' := .TupleV vs')
    (by simpa [VK] using r1)
    (by simpa [VK] using r2)
  obtain ⟨us, eu, hus⟩ := (shapeSame e).1 vs1 rfl
  cases eu
  exact sames_of_forall₂ hus

end Lowerings

/-! ## The congruence -/

section Congruence

variable {O : Oracle} {Ps : Program} {S : LSig} {C : Codes} {Cd : Id → Value → Prop}
  {Dm : Id → List Value → Prop}

/-- Where the codes are classes and the dispatchers are of arguments and results of the kinds of `FK`, the codes
are a congruence for the applications through the dispatchers. -/
theorem appCongr_classes (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hR : O.Respects) (hF : Faithful S.kinds Cd S.ctors C)
    (hT : AppTyped O Ps S C Cd Dm)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true)
    (hB : ∀ g ks k, S.apps g = some (ks, k) → ∀ vs1 vs2, Dm g vs1 → Dm g vs2 → BAs ks vs1 vs2) :
    AppCongr O Ps S C Cd Dm := by
  intro g ks k hg j B hj w1 w2 vs1 vs2 vs' fuel1 fuel2 r1 r2 hw1 hw2 hB1 hB2 hvs1 hvs2 hd1 hd2
    hvk1 hvk2 hr1 hr2 r' hrr
  obtain ⟨hks, hkk⟩ := hK g ks k hg
  have hw : Same w1 w2 := (hF.classes _ _ hj _ _ hB1).1 hB2
  have hv : Sames vs1 vs2 := vks_inj hF hvs1 hks hvs2 (hB g ks k hg vs1 vs2 hd1 hd2) hvk1 hvk2
  have m1 : fapply noGraph O Ps (max fuel1 fuel2) w1 vs1 = .Ok r1 :=
    (Inox.FMono.fapply_mono_all hO (Int.le_max_left _ _) w1 vs1).ok hr1
  have m2 : fapply noGraph O Ps (max fuel1 fuel2) w2 vs2 = .Ok r2 :=
    (Inox.FMono.fapply_mono_all hO (Int.le_max_right _ _) w2 vs2).ok hr2
  replace m1 := Inox.Truth.fapply_sound_guarded hO hTW m1
  replace m2 := Inox.Truth.fapply_sound_guarded hO hTW m2
  have hs := (Inox.Classes.apply_same (P := Ps) hR (max fuel1 fuel2) hw hv).rr
  rw [m1, m2] at hs
  have hs' : Same r1 r2 := hs
  exact vk_same hF (hT g ks k hg w1 hw1 vs1 hvs1 hd1 fuel1 r1 hr1).1 hkk
    (hT g ks k hg w2 hw2 vs2 hvs2 hd2 fuel2 r2 hr2).1 hs' hrr

end Congruence

section Faithfulness

variable {O : Oracle} {Ps : Program} {S : LSig} {D : Id → Prop} {Ta : Id → List Ty}
  {Tg : Id → Option Ty}

mutual
/-- The kinds of values without function values are kept apart by their lowering. -/
theorem fk_of_kp : ∀ {σ : Id → Option Ty} {k : LK} {T : Ty}, KP Tg D Ta σ k T → FK k = true
  | _, _, _, .int | _, _, _, .bool | _, _, _, .unit | _, _, _, .char | _, _, _, .real
  | _, _, _, .bv _ | _, _, _, .rm | _, _, _, .data _ _ _ | _, _, _, .code _ _ _ => by simp [FK]
  | _, _, _, .tuple hs => by simpa [FK] using fks_of_kps hs
  | _, _, _, .ref hk => fk_of_kp hk
  | _, _, _, .tparam _ hk => fk_of_kp hk
/-- `fk_of_kp` of each kind. -/
theorem fks_of_kps : ∀ {σ : Id → Option Ty} {ks : List LK} {Ts : List Ty}, KPs Tg D Ta σ ks Ts →
    FKs ks = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hk hs => by simp [FKs, fk_of_kp hk, fks_of_kps hs]
end

/-- `fk_of_kp` of the kind of each field. -/
theorem fks_of_kpf {σ : Id → Option Ty} : ∀ {ks : List LK} {fs : List Param}, KPf Tg D Ta σ ks fs →
    FKs ks = true
  | [], [], _ => rfl
  | _ :: _, .Param _ _ :: _, ⟨hk, hs⟩ => by simp [FKs, fk_of_kp hk, fks_of_kpf hs]

/-- The constructors of `S.kinds` are constructors of the input of datatypes of `D`. -/
def KindsIn (Ps : Program) (S : LSig) (D : Id → Prop) : Prop :=
  match Ps with
  | .Program _ cs _ _ _ _ => ∀ c s tps ks, S.kinds c = some (s, tps, ks) →
      ∃ c1 s0 fs, lookup_ctor cs c = .Ok (.Constructor c1 s0 fs) ∧ D s0

/-- The fields of the constructors of `S.kinds` are of the kinds of `FK`, where these are
constructors of datatypes of `D`, whose fields hold no function values. -/
theorem kinds_fk (hD : DataKinds Ps S Tg D Ta) (hK : KindsIn Ps S D) :
    ∀ c s tps ks, S.kinds c = some (s, tps, ks) → FKs ks = true := by
  intro c s tps ks hc
  cases Ps with
  | Program fs cs ss is eq ft =>
  obtain ⟨c1, s0, fields, hl, hs0⟩ := hK c s tps ks hc
  obtain ⟨_, _, _, _, _, hD'⟩ := hD s0 hs0
  obtain ⟨ks', c', hc', -, hf⟩ := hD' c c1 fields hl
  rw [hc] at hc'
  cases hc'
  exact fks_of_kpf hf

/-- The coding by classes, with the function values of the code kinds of the dispatchers the
closures of their types, is faithful, where the constructors are lowered to distinct
constructors (as `Ctors` asks) and are those of datatypes of `D`. -/
theorem faithful_typed (hO : O.Sound) {env : Env} (hF : FunTys Tg)
    (hI : ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d)
    (hD : DataKinds Ps S Tg D Ta) (hK : KindsIn Ps S D) :
    Faithful S.kinds (TypedCd O Ps env Tg) S.ctors classCodes where
  classes := classCoded_classCodes
  closures := by
    intro g v ⟨T, hT, hv⟩
    obtain ⟨As, B, rfl⟩ := hF g T hT
    exact typed_fn_closure hO hv
  ctorInj := hI
  fields := kinds_fk hD hK

/-! ## The bases of the sets of the arguments -/

mutual
/-- The kinds of `k` with no sets nor maps. -/
def BaseFree : LK → Bool
  | .set _ | .map _ _ => false
  | .tuple ks => BaseFrees ks
  | _ => true
/-- `BaseFree` of each kind. -/
def BaseFrees : List LK → Bool
  | [] => true
  | k :: ks => BaseFree k && BaseFrees ks
end

mutual
/-- The sets and maps of the kind `k` are at set and map types of `T`, whose bases fix the erasure
of the bases of the sets and maps of the type. -/
inductive KB : LK → Ty → Prop where
  | free {k : LK} {T : Ty} (h : BaseFree k = true) : KB k T
  | set {e : EK} {U : Ty} : KB (.set e) (.SetType U)
  | map {a b : EK} {U W : Ty} : KB (.map a b) (.MapType U W)
  | tuple {ks : List LK} {Ts : List Ty} (h : KBs ks Ts) : KB (.tuple ks) (.TupleType Ts)
  | ref {k : LK} {U : Ty} {x : Id} {p : Expr} (h : KB k U) : KB k (.RefinementType x U p)
/-- `KB` of each kind. -/
inductive KBs : List LK → List Ty → Prop where
  | nil : KBs [] []
  | cons {k : LK} {T : Ty} {ks : List LK} {Ts : List Ty} (h : KB k T) (hs : KBs ks Ts) :
      KBs (k :: ks) (T :: Ts)
end

mutual
theorem ba_free : ∀ {k : LK}, BaseFree k = true → ∀ v w, BA k v w
  | .tuple ks, h, v, w => by
    simp only [BA]
    split
    · exact bas_free (by simpa [BaseFree] using h) _ _
    · trivial
  | .set _, h, _, _ | .map _ _, h, _, _ => by simp [BaseFree] at h
  | .int, _, _, _ | .prim, _, _, _ | .any, _, _, _ | .data _, _, _, _ | .code _, _, _, _
  | .wrap _, _, _, _ | .bool, _, _, _ | .mset _, _, _, _ | .mmap _ _, _, _, _
  | .bv _ _, _, _, _ | .char, _, _, _ | .real, _, _, _ | .unit, _, _, _ | .sbv _, _, _, _
  | .fn _ _, _, _, _ | .fp _ _, _, _, _ | .rm, _, _, _ | .str, _, _, _ => by simp [BA]
theorem bas_free : ∀ {k : List LK}, BaseFrees k = true → ∀ vs ws, BAs k vs ws
  | [], _, _, _ => by simp [BAs]
  | k :: ks, h, v :: vs, w :: ws => by
    simp only [BaseFrees, Bool.and_eq_true] at h
    exact ⟨ba_free h.1 v w, bas_free h.2 vs ws⟩
  | _ :: _, _, [], _ | _ :: _, _, _ :: _, [] => by simp [BAs]
end

section
variable (hO : O.Sound)
include hO

mutual
/-- Values of one type, in one environment, have sets of bases of one erasure where the kind `k`
has sets. -/
theorem kb_ba {env : Env} : ∀ {k : LK} {T : Ty}, KB k T → ∀ {v w : Value},
    Typed O Ps env v T → Typed O Ps env w T → BA k v w
  | _, _, .free h, v, w, _, _ => ba_free h v w
  | _, _, .set, v, w, ⟨hw1, ht1⟩, ⟨hw2, ht2⟩ => by
    rw [hO.has_type _ _ _ _ hw1] at ht1
    rw [hO.has_type _ _ _ _ hw2] at ht2
    cases v <;> simp at ht1
    cases w <;> simp at ht2
    simp only [BA]
    exact ht1.1.trans ht2.1.symm
  | _, _, .map, v, w, ⟨hw1, ht1⟩, ⟨hw2, ht2⟩ => by
    rw [hO.has_type _ _ _ _ hw1] at ht1
    rw [hO.has_type _ _ _ _ hw2] at ht2
    cases v <;> simp at ht1
    cases w <;> simp at ht2
    simp only [BA]
    exact ⟨ht1.1.1.trans ht2.1.1.symm, ht1.1.2.trans ht2.1.2.symm⟩
  | _, _, .tuple hs, v, w, h1, h2 => by
    obtain ⟨vs, rfl, hw1, ht1⟩ := typed_tuple hO h1
    obtain ⟨ws, rfl, hw2, ht2⟩ := typed_tuple hO h2
    simpa [BA] using kbs_ba hs hw1 ht1 hw2 ht2
  | _, _, .ref hk, v, w, h1, h2 =>
    kb_ba hk (typed_refinement hO h1).1 (typed_refinement hO h2).1
/-- `kb_ba` of each component. -/
theorem kbs_ba {env : Env} : ∀ {ks : List LK} {Ts : List Ty}, KBs ks Ts → ∀ {vs ws : List Value},
    O.WF (.have_types Ps env vs Ts) → O.have_types Ps env vs Ts = true →
    O.WF (.have_types Ps env ws Ts) → O.have_types Ps env ws Ts = true → BAs ks vs ws
  | _, _, .nil, _, _, _, _, _, _ => by simp [BAs]
  | _, _, .cons hk hs, v :: vs, w :: ws, hw1, ht1, hw2, ht2 => by
    have hh1 := hO.wf_have_types_head hw1 ht1
    have hl1 := hO.wf_have_types_tail hw1 ht1
    have hh2 := hO.wf_have_types_head hw2 ht2
    have hl2 := hO.wf_have_types_tail hw2 ht2
    have e1 := ht1
    have e2 := ht2
    rw [hO.have_types _ _ _ _ hw1, Bool.and_eq_true] at e1
    rw [hO.have_types _ _ _ _ hw2, Bool.and_eq_true] at e2
    exact ⟨kb_ba hk ⟨hh1, e1.1⟩ ⟨hh2, e2.1⟩, kbs_ba hs hl1 e1.2 hl2 e2.2⟩
  | _, _, .cons _ _, [], _, _, _, _, _ | _, _, .cons _ _, _ :: _, [], _, _, _, _ => by simp [BAs]
end

end

section
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

mutual
/-- `kb_ba`, for the true answers of an oracle of `Oracle.TypingWF`. -/
theorem kb_baC {env : Env} : ∀ {k : LK} {T : Ty}, KB k T → ∀ {v w : Value},
    O.has_type Ps env v T = true → O.has_type Ps env w T = true → BA k v w
  | _, _, .free h, v, w, _, _ => ba_free h v w
  | _, _, .set, v, w, ht1, ht2 => by
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht1)] at ht1
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht2)] at ht2
    cases v <;> simp at ht1
    cases w <;> simp at ht2
    simp only [BA]
    exact ht1.1.trans ht2.1.symm
  | _, _, .map, v, w, ht1, ht2 => by
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht1)] at ht1
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht2)] at ht2
    cases v <;> simp at ht1
    cases w <;> simp at ht2
    simp only [BA]
    exact ⟨ht1.1.1.trans ht2.1.1.symm, ht1.1.2.trans ht2.1.2.symm⟩
  | _, _, .tuple hs, v, w, ht1, ht2 => by
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht1)] at ht1
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht2)] at ht2
    cases v <;> simp at ht1
    cases w <;> simp at ht2
    simpa [BA] using kbs_baC hs ht1 ht2
  | _, _, .ref hk, v, w, ht1, ht2 => by
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht1),
      Bool.and_eq_true] at ht1
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) ht2),
      Bool.and_eq_true] at ht2
    exact kb_baC hk ht1.1 ht2.1
/-- `kb_baC` of each component. -/
theorem kbs_baC {env : Env} : ∀ {ks : List LK} {Ts : List Ty}, KBs ks Ts → ∀ {vs ws : List Value},
    O.have_types Ps env vs Ts = true → O.have_types Ps env ws Ts = true → BAs ks vs ws
  | _, _, .nil, _, _, _, _ => by simp [BAs]
  | _, _, .cons hk hs, v :: vs, w :: ws, ht1, ht2 => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (q := .have_types _ _ _ _) ht1),
      Bool.and_eq_true] at ht1
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (q := .have_types _ _ _ _) ht2),
      Bool.and_eq_true] at ht2
    exact ⟨kb_baC hk ht1.1 ht2.1, kbs_baC hs ht1.2 ht2.2⟩
  | _, _, .cons _ _, [], _, _, _ | _, _, .cons _ _, _ :: _, [], _, _ => by simp [BAs]
end

end

/-- The coding by classes is a congruence for the applications through the dispatchers of the
closures of their types, on the arguments of the types of their parameters: `AppCongr` with no
hypothesis on the codes left but the input's. -/
theorem appCongr_typed (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps) {env : Env}
    (hF : FunTys Tg) (hA : CodesAll classCodes)
    (hI : ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d)
    (hD : DataKinds Ps S Tg D Ta) (hK : KindsIn Ps S D)
    (hKT : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg D Ta k B)
    (hFK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true)
    (hKB : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KBs ks As) :
    AppCongr O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg) := by
  refine appCongr_classes hO hTW hR (faithful_typed hO hF hI hD hK) (appTyped_dom hO hF hA hTW hD hKT)
    hFK ?_
  intro g ks k hg vs1 vs2 ⟨As, B, hT, h1⟩ ⟨As2, B2, hT2, h2⟩
  rw [hT] at hT2
  cases hT2
  exact kbs_baC hO hTW (hKB g ks k hg As B hT) h1 h2

/-- `lowers_eval`'s `hApp`, for the coding by classes and the closures of the dispatchers' types,
on the arguments of the types of their parameters, with no hypothesis on the graph but that it
is the intended one. -/
theorem hApp_classes {G : Graph} (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps)
    {env : Env} (hG : DispGraph G O Ps S classCodes (TypedCd O Ps env Tg)
      (typedDom O Ps env Tg))
    (hF : FunTys Tg) (hA : CodesAll classCodes)
    (hI : ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d)
    (hD : DataKinds Ps S Tg D Ta) (hK : KindsIn Ps S D)
    (hKT : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg D Ta k B)
    (hFK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true)
    (hKB : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KBs ks As) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, TypedCd O Ps env Tg g w →
      ∀ j B, classCodes j = some B → B w →
      ∀ vs vs', Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
        (∃ As U, Tg g = some (.FunctionType As U) ∧ O.have_types Ps env vs As = true) →
        VKs S.ctors classCodes ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r →
          Has S.kinds (TypedCd O Ps env Tg) k r ∧ ∃ r', VK S.ctors classCodes k r r' ∧
            ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
  intended_hApp_dom hG (appTyped_dom hO hF hA hTW hD hKT)
    (appCongr_typed hO hR hTW hF hA hI hD hK hKT hFK hKB)

end Faithfulness

end Inox.Lowered
