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
forgets, and the closures of `fn`, which the lowering to codes replaces. Sets and maps compared
position by position are left for later.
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
  · intro ps b tys vars qs c vars2 pairs _ _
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
  · intro t tys vars u vars2 pairs _ _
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

end Shapes

/-! ## The kinds whose lowering keeps values of different classes apart -/

mutual
/-- The kinds whose lowering keeps values of different classes apart, and whose lowerings are
kept by values of one class. -/
def FK : LK → Bool
  | .int | .prim | .bool | .bv _ _ | .real | .char | .unit | .sbv _ | .fp _ _ | .rm | .wrap _
  | .code _ | .data _ => true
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

theorem vr_closure {v v' : Value} (h : VR K C v v') {ps : List Param} {b : Expr} {env : Env}
    (hv : v = .ClosureV ps b env) : ∃ j B, v' = .IntV j ∧ C j = some B ∧ B v := by
  cases h with
  | prim hp => subst hv; simp [IsPrim] at hp
  | code hC hB => cases hv; exact ⟨_, _, rfl, hC, hB⟩
  | adt _ _ => cases hv
  | tuple _ => cases hv
  | prop _ _ _ _ => cases hv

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
  | wrap i | bool _ | set _ | map _ _ _ | mset _ | bv _ | char _ | unit | real _ | sbv _ | fp _
  | rm _ | fn _ =>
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
  | wrap i | bool _ | set _ | map _ _ _ | mset _ | bv _ | char _ | unit | real _ | sbv _ | fp _
  | rm _ | fn _ =>
    first
      | (intro hk; simp [FK] at hk; done)
      | (intro _ v2 v' _ hs r1
         rw [hs.scalar (by simp [scalar])]; exact r1)

theorem rmCode_inj {m m' : RoundingMode} (h : rmCode m = rmCode m') : m = m' := by
  cases m <;> cases m' <;> simp_all [rmCode]

/-- Values of a kind of `FK` that are lowered to the same value are of one class. -/
theorem vk_inj (hF : Faithful T Cd K C) {k : LK} {v1 : Value} (h1 : Has T Cd k v1) :
    FK k = true → ∀ {v2 v' : Value}, Has T Cd k v2 → VK K C k v1 v' → VK K C k v2 v' →
      Same v1 v2 := by
  induction h1 with
  | int n => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.int n) hk h2 r1 r2
  | prim hp => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.prim hp) hk h2 r1 r2
  | any _ => intro hk; simp [FK] at hk
  | bool b => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.bool b) hk h2 r1 r2
  | bv h => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.bv h) hk h2 r1 r2
  | real h => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.real h) hk h2 r1 r2
  | data hc h => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.data hc h) hk h2 r1 r2
  | code hcd => intro hk v2 v' h2 r1 r2; exact vr_inj hF (.code hcd) hk h2 r1 r2
  | tupleNil => intro _ v2 v' h2 _ _; cases h2; exact .refl _
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 r1 r2
    simp only [FK, FKs, Bool.and_eq_true] at hk
    cases h2 with
    | tupleCons h2a h2r =>
    rename_i w ws
    cases v' with
    | TupleV us =>
      cases us with
      | nil => simp [VK, VKs] at r1
      | cons u us =>
        simp only [VK, VKs] at r1 r2
        have e1 := ih hk.1 h2a r1.1 r2.1
        have e2 := ihr (by simpa [FK] using hk.2) h2r (v' := .TupleV us) (by simpa [VK] using r1.2)
          (by simpa [VK] using r2.2)
        obtain ⟨us', eu, hus⟩ := (shapeSame e2).1 vs rfl
        cases eu
        exact same_tuple_of (.cons e1 hus)
    | _ => simp [VK] at r1
  | wrap i =>
    intro _ v2 v' h2 r1 r2
    cases h2
    obtain ⟨i1, t1, e1, rfl⟩ := r1
    obtain ⟨i2, t2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq, and_true] at e3
    rw [e3.2.2]; exact .refl _
  | char _ =>
    intro _ v2 v' h2 r1 r2
    cases h2
    obtain ⟨c1, e1, rfl⟩ := r1
    obtain ⟨c2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [e3]; exact .refl _
  | unit => intro _ v2 v' h2 _ _; cases h2; exact .refl _
  | sbv _ =>
    intro _ v2 v' h2 r1 r2
    cases h2
    obtain ⟨x1, e1, rfl⟩ := r1
    obtain ⟨x2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [e3]; exact .refl _
  | fp _ =>
    intro _ v2 v' h2 r1 r2
    cases h2
    obtain ⟨x1, e1, rfl⟩ := r1
    obtain ⟨x2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [e3]; exact .refl _
  | rm m =>
    intro _ v2 v' h2 r1 r2
    cases h2
    obtain ⟨m1, e1, rfl⟩ := r1
    obtain ⟨m2, e2, e3⟩ := r2
    cases e1; cases e2
    simp only [Value.BVV.injEq, true_and] at e3
    rw [rmCode_inj e3]; exact .refl _
  | set _ | map _ _ _ | mset _ | fn _ => intro hk; simp [FK] at hk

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
  | wrap _ | char _ | unit | sbv _ | fp _ | rm _ =>
    intro _ v2 v' _ hs r1
    rw [hs.scalar (by simp [scalar])]; exact r1
  | set _ | map _ _ _ | mset _ | fn _ => intro hk; simp [FK] at hk

/-- `vk_inj` of each argument. -/
theorem vks_inj (hF : Faithful T Cd K C) {ks : List LK} {vs1 : List Value}
    (h1 : Has T Cd (.tuple ks) (.TupleV vs1)) (hk : FKs ks = true) {vs2 vs' : List Value}
    (h2 : Has T Cd (.tuple ks) (.TupleV vs2)) (r1 : VKs K C ks vs1 vs')
    (r2 : VKs K C ks vs2 vs') : Sames vs1 vs2 := by
  have e := vk_inj hF h1 (by simpa [FK] using hk) h2 (v' := .TupleV vs') (by simpa [VK] using r1)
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
theorem appCongr_classes (hO : O.Sound) (hR : O.Respects) (hF : Faithful S.kinds Cd S.ctors C)
    (hT : AppTyped O Ps S C Cd Dm)
    (hK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true) :
    AppCongr O Ps S C Cd Dm := by
  intro g ks k hg j B hj w1 w2 vs1 vs2 vs' fuel1 fuel2 r1 r2 hw1 hw2 hB1 hB2 hvs1 hvs2 hd1 hd2
    hvk1 hvk2 hr1 hr2 r' hrr
  obtain ⟨hks, hkk⟩ := hK g ks k hg
  have hw : Same w1 w2 := (hF.classes _ _ hj _ _ hB1).1 hB2
  have hv : Sames vs1 vs2 := vks_inj hF hvs1 hks hvs2 hvk1 hvk2
  have m1 : fapply noGraph O Ps (max fuel1 fuel2) w1 vs1 = .Ok r1 :=
    (Inox.FMono.fapply_mono_all hO (Int.le_max_left _ _) w1 vs1).ok hr1
  have m2 : fapply noGraph O Ps (max fuel1 fuel2) w2 vs2 = .Ok r2 :=
    (Inox.FMono.fapply_mono_all hO (Int.le_max_right _ _) w2 vs2).ok hr2
  replace m1 := Inox.FMono.fapply_sound m1
  replace m2 := Inox.FMono.fapply_sound m2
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

/-- The coding by classes is a congruence for the applications through the dispatchers of the
closures of their types, on the arguments of the types of their parameters: `AppCongr` with no
hypothesis on the codes left but the input's. -/
theorem appCongr_typed (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF Ps) {env : Env}
    (hF : FunTys Tg) (hA : CodesAll classCodes)
    (hI : ∀ c d c', S.ctors c = some c' → S.ctors d = some c' → c = d)
    (hD : DataKinds Ps S Tg D Ta) (hK : KindsIn Ps S D)
    (hKT : ∀ g ks k, S.apps g = some (ks, k) → ∀ As B, Tg g = some (.FunctionType As B) →
      KT Tg D Ta k B)
    (hFK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true) :
    AppCongr O Ps S classCodes (TypedCd O Ps env Tg) (typedDom O Ps env Tg) :=
  appCongr_classes hO hR (faithful_typed hO hF hI hD hK) (appTyped_dom hO hF hA hTW hD hKT) hFK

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
    (hFK : ∀ g ks k, S.apps g = some (ks, k) → FKs ks = true ∧ FK k = true) :
    ∀ g ks k, S.apps g = some (ks, k) → ∀ w, TypedCd O Ps env Tg g w →
      ∀ j B, classCodes j = some B → B w →
      ∀ vs vs', Has S.kinds (TypedCd O Ps env Tg) (.tuple ks) (.TupleV vs) →
        (∃ As U, Tg g = some (.FunctionType As U) ∧ O.have_types Ps env vs As = true) →
        VKs S.ctors classCodes ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r →
          Has S.kinds (TypedCd O Ps env Tg) k r ∧ ∃ r', VK S.ctors classCodes k r r' ∧
            ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r' :=
  intended_hApp_dom hG (appTyped_dom hO hF hA hTW hD hKT)
    (appCongr_typed hO hR hTW hF hA hI hD hK hKT hFK)

end Faithfulness

end Inox.Lowered
