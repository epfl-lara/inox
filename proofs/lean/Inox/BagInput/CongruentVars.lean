/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.ReadForm
public import Inox.SameAlike
public import Inox.RefBack
public import Inox.Joined.Held
public import Inox.Joined.TcvEquiv
public import Inox.Joined.Admissible
public import Inox.Quotient.Ground
public import Inox.Quotient.Reflexive
public import Inox.Quotient.StoredTyped
public import Inox.Quotient.Congruent
public import Inox.ApplyTyping
public import Inox.Truth
public import Inox.SameFo
public import Inox.FnApply
public import Inox.MonoAll
public import Inox.CheckEquiv
public import Inox.ExprEq
public import Inox.Quotient.Bound
public import Inox.Joined.PerKnown
public import Inox.Joined.RepTyped
public import Inox.Joined.TypedEval
public import Inox.Lowered.TypingOf
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.NoStuckQ
public import Inox.Joined.SetUnfold
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.EqCov
public import Inox.Joined.ClosedEnv
import all Inox.Semantics

@[expose] public section

/-!
# The function values of a solution are congruent

Inox types a closure at a type of functions only where it is congruent (`Question.congruent`): on
arguments of the types of its parameters that are the same at every depth (`same_upto`), it has results
that are the same at every depth. The values of a type of functions that a solution gives its variables
are therefore congruent as `CongruentAt` asks (`congruentAt_of_typed`), where

- the closure is admitted at one type only, up to erasure (`admitted_erase_eq`), so that the types that
  `CongruentAt` quantifies over are its declared one;
- its arguments and its result are of flat types (`flatTyS`), whose values `same_upto` compares by the
  equality of the semantics, whatever the depth: integers, Booleans, the unit, characters, bit-vectors,
  rounding modes, quotients, tuples of flat types, and data types without an invariant or an equality
  whose fields are of flat types; and its arguments are of types without refinements, so that their
  values of the shape of the type are of the type (`flatIn_typed`): for quotients, where the
  representations of `LinkRep` make values of the type in the empty environment (`RepsClosed`).

A function value of any type whose erasure is between flat types without quotients is congruent as well
(`congruentAt_exact`), whatever its type refines: two arguments alike at such shapes are the same value
(`exact_eq`), and the semantics types its results from their erasures (`Inox.Joined.apply_tcv`).

A closure whose type refines arguments of flat types, quotients included, is congruent as well
(`congruentAt_of_refined`): `Question.congruent` asks `same_upto` on arguments of the erased types of
its parameters, which hold the arguments that the refinements rule out, and the semantics types its
results on them from the erasure of its type (`refinedFnB`: the type mentions no variable, and the
values of its erased parameter types are type-checked closures, with typed equalities,
`tcva_of_has_type_nil`).

The values of the other variables, of types of data that the program compares, hold no function value
(`noFn_not_holds`). `congruentValues_of_solution` derives `InputRead.CongruentValues` of the values of a
solution whose variables are of these types (`congruentTysB`).
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Quotient

variable {O : Oracle}

/-! ## The type of a closure -/

/-- A value admitted at two types is admitted at types of the same erasure. -/
theorem admitted_erase_eq (hO : O.SoundRest) {P : Program} {T T' : Ty} {f : Value}
    (h : admitted O P T f = true) (h' : admitted O P T' f = true) : erase T = erase T' := by
  obtain ⟨_, _, h1⟩ := Inox.Joined.tcv_of_admissible hO (admissible_of_admitted h)
  obtain ⟨_, _, h2⟩ := Inox.Joined.tcv_of_admissible hO (admissible_of_admitted h')
  simpa only [erase_erase] using Inox.Joined.tcv_type_ev hO h1 h2 (Inox.Equivalent.eqv_refl f)

/-! ## Flat types

The types of the arguments and of the results of the function values that are known to be congruent:
the types whose values `same_upto` compares by the equality of the semantics at every depth. They are
integers, Booleans, the unit, rounding modes (and, with `q`, characters and bit-vectors), tuples of
flat types, sets of flat types that hold no function (with `q`), quotients (with `q`), and the data types of a list `E` whose sorts have neither an
invariant nor an equality, and whose fields, at the type arguments, are of flat types (`plainDataS`).
The data types may be recursive: `flatTyS` collects those that a type reaches (`plainReach`), and
checks each once.

With `q`, a value of the shape of a flat type without refinements is of the type (`flatIn_typed`).
Without `q`, two values of the shape of a flat type that the semantics finds equal are the same
(`exact_eq`), so that a function value has equal results on them, whatever its type says of its
arguments. -/

/-- The sort has an equality: its values are values of a quotient. -/
def quotSortS (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ _ (some _)) => true
  | _ => false

/-- The sort has neither an invariant nor an equality. -/
def plainSortS (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ none none) => true
  | _ => false

/-- The constructors of the sort give their fields types without refinements. -/
def erasedFieldsS (cs : List Constructor) (s : Id) : Bool :=
  cs.all fun | .Constructor _ s' fs => s' != s || Inox.Joined.erasedBs (param_types fs)

/-- The sort of a constructor. -/
def ctorSortS (cs : List Constructor) (c : Id) : Option Id :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => some s
  | _ => none

/-- `fieldTys`, of the constructors and the sorts. -/
def fieldTysS (cs : List Constructor) (ss : List ADTSort) (c : Id) (tps : List Ty) : Option (List Ty) :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s fields) =>
    match lookup_sort ss s with
    | .Ok (.Sort _ tparams _ _) =>
      some (erase_all (Intended.resolveA (bind_types tparams tps []) (param_types fields)))
    | _ => none
  | _ => none

mutual
/-- The flat types, given the data types `E`. -/
def flatIn (ss : List ADTSort) (C : Bool → Id → Bool) (E : List Ty) (q : Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .RoundingModeType => true
  | .CharType | .BVType _ _ => q
  | .TupleType ts => flatsIn ss C E q ts
  | .SetType t => q && cmpT C true t && flatIn ss C E q t
  | .ADTType s tps => (q && quotSortS ss s && cmpT C false (.ADTType s tps)) ||
      E.any (tyBeq (.ADTType s tps))
  | _ => false
/-- `flatIn` of each type. -/
def flatsIn (ss : List ADTSort) (C : Bool → Id → Bool) (E : List Ty) (q : Bool) : List Ty → Bool
  | [] => true
  | t :: ts => flatIn ss C E q t && flatsIn ss C E q ts
end

/-- A data type whose sort has neither an invariant nor an equality, and whose constructors have
fields of types of `flatIn`, at its type arguments; with `q`, without refinements. -/
def plainDataS (cs : List Constructor) (ss : List ADTSort) (C : Bool → Id → Bool) (E : List Ty)
    (q : Bool) : Ty → Bool
  | .ADTType s tps => plainSortS ss s && Inox.Joined.sortArityEq ss s tps &&
      (!q || erasedFieldsS cs s) &&
      cs.all fun k => ctorSortS cs (ctorId k) != some s ||
        match fieldTysS cs ss (ctorId k) tps with
        | some ts => flatsIn ss C E q ts
        | none => false
  | _ => false

/-- The data types without an equality that the types `W` hold, through tuples and fields, `n` steps
deep, added to `E`. -/
def plainReach (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty → List Ty
  | 0, _, E => E
  | _ + 1, [], E => E
  | n + 1, T :: W, E =>
    match T with
    | .TupleType ts => plainReach cs ss n (ts ++ W) E
    | .SetType t => plainReach cs ss n (t :: W) E
    | .ADTType s tps =>
      if quotSortS ss s || E.any (tyBeq T) then plainReach cs ss n W E
      else plainReach cs ss n ((cs.filterMap fun k =>
          if ctorSortS cs (ctorId k) == some s then fieldTysS cs ss (ctorId k) tps else none).flatten ++ W)
        (T :: E)
    | _ => plainReach cs ss n W E

/-- The type is flat, given the data types that it reaches, and its values are compared. -/
def flatTyS (cs : List Constructor) (ss : List ADTSort) (C : Bool → Id → Bool) (q : Bool) (t : Ty) :
    Bool :=
  let E := plainReach cs ss 1000 [t] []
  E.all (plainDataS cs ss C E q) && flatIn ss C E q t && cmpT C false t

theorem flatTy_parts {cs : List Constructor} {ss : List ADTSort} {C : Bool → Id → Bool} {q : Bool}
    {t : Ty} (h : flatTyS cs ss C q t = true) :
    ∃ E, E.all (plainDataS cs ss C E q) = true ∧ flatIn ss C E q t = true ∧ cmpT C false t = true := by
  simp only [flatTyS, Bool.and_eq_true] at h
  exact ⟨_, h.1.1, h.1.2, h.2⟩

theorem sortAr_of {ss : List ADTSort} {s : Id} {tps : List Ty}
    (h : Inox.Joined.sortArityEq ss s tps = true) : Inox.Joined.sortAr ss s tps.length = true := by
  unfold Inox.Joined.sortArityEq at h
  unfold Inox.Joined.sortAr
  split at h <;> simp_all

theorem flatsIn_mem {ss : List ADTSort} {C : Bool → Id → Bool} {E : List Ty} {q : Bool} :
    ∀ {ts : List Ty}, flatsIn ss C E q ts = true → ∀ t ∈ ts, flatIn ss C E q t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [flatsIn, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact flatsIn_mem h.2 u hu

theorem cmpA_of {C : Bool → Id → Bool} {b : Bool} : ∀ {ts : List Ty}, (∀ t ∈ ts, cmpT C b t = true) →
    cmpA C b ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpA, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self, cmpA_of fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-! ### The sorts of the program -/

section Sorts
variable {P : Program}

theorem ctorSort_S (P : Program) (c : Id) : ctorSort P c = ctorSortS (ctors P) c := by cases P; rfl

theorem fieldTys_S (P : Program) (c : Id) (tps : List Ty) :
    fieldTys P c tps = fieldTysS (ctors P) (sorts P) c tps := by cases P; rfl

theorem pSs_eq (P : Program) : Inox.Joined.pSs P = sorts P := by cases P; rfl

theorem pCs_eq (P : Program) : Inox.Joined.pCs P = ctors P := by cases P; rfl

theorem quotSort_eq {c s : Id} (hc : ctorSort P c = some s) (hq : quotSortS (sorts P) s = true) :
    ∃ f, sort_equality P c = some f := by
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [ctorSort] at hc
  simp only [quotSortS, sorts] at hq
  simp only [sort_equality]
  split at hc
  · next k s' fs' hk =>
    cases hc
    rw [hk]
    split at hq
    · next n ys inv f hl => exact ⟨f, by simp only [hl]⟩
    · cases hq
  · cases hc

theorem plainSort_eq {c s : Id} (hc : ctorSort P c = some s) (hp : plainSortS (sorts P) s = true) :
    sort_equality P c = none := by
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [ctorSort] at hc
  simp only [plainSortS, sorts] at hp
  simp only [sort_equality]
  split at hc
  · next k s' fs' hk =>
    cases hc
    rw [hk]
    split at hp
    · next n ys hl => simp only [hl]
    · cases hp
  · cases hc

/-- The invariant of a sort without one holds. -/
theorem plainSort_inv {O : Oracle} {c s : Id} (hc : ctorSort P c = some s)
    (hp : plainSortS (sorts P) s = true) (θ : List Ty) (xs : List Value) : InvHolds O P c θ xs := by
  intro k s' fs n tparams inv eq hk hl
  obtain ⟨fs0, cs, ss, is, eqm, ft⟩ := P
  simp only [ctorSort, ctors] at hc hk
  rw [hk] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  simp only [sorts] at hl
  simp only [plainSortS, sorts, hl] at hp
  cases hp

theorem plainSort_sortEq {s : Id} (hp : plainSortS (sorts P) s = true) :
    Inox.Joined.sortEq (Inox.Joined.pSs P) s = false := by
  rw [pSs_eq]
  simp only [plainSortS] at hp
  simp only [Inox.Joined.sortEq]
  split at hp
  · next n ys hl => simp only [hl, Option.isSome_none]
  · cases hp

theorem erasedSort_of {s : Id} (hp : plainSortS (sorts P) s = true)
    (he : erasedFieldsS (ctors P) s = true) :
    Inox.Joined.ErasedSort (Inox.Joined.pCs P) (Inox.Joined.pSs P) s := by
  intro c c0 fs hc
  rw [pCs_eq] at hc
  rw [pSs_eq]
  simp only [plainSortS] at hp
  split at hp
  · next s0 tparams hl =>
    refine ⟨s0, tparams, hl, fun F hF => ?_⟩
    have := List.all_eq_true.1 he _ (lookup_ctor_spec hc).1
    simp only [bne_self_eq_false, Bool.false_or] at this
    exact Inox.Joined.erasedBs_iff.1 this F hF
  · cases hp

theorem ctorSort_mem {c s : Id} (hc : ctorSort P c = some s) : ∃ k ∈ ctors P, ctorId k = c := by
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [ctorSort] at hc
  split at hc
  · next k s' fs' hk => exact ⟨_, (lookup_ctor_spec hk).1, (lookup_ctor_spec hk).2⟩
  · cases hc

/-- A constructor of the erased fields `ctorTys` gives is of its sort, and these are those of
`fieldTys`. -/
theorem fieldTys_of_ctorTys {s c : Id} {tps Fs : List Ty}
    (h : Inox.Joined.ctorTys (Inox.Joined.pCs P) (Inox.Joined.pSs P) s tps c = some Fs) :
    ctorSort P c = some s ∧ fieldTys P c tps = some (erase_all Fs) := by
  have key : ctorSort P c = some s ∧ Inox.Joined.sortArityEq (Inox.Joined.pSs P) s tps = true ∧
      ∃ ts, fieldTys P c tps = some ts := by
    obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
    simp only [Inox.Joined.pCs, Inox.Joined.pSs, Inox.Joined.ctorTys] at h
    simp only [ctorSort, fieldTys, Inox.Joined.sortArityEq, Inox.Joined.pSs]
    match hk : lookup_ctor cs c, hl : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [hk, hl] at h
      split at h
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        obtain ⟨rfl, hl'⟩ := hss
        simp [hl, hl']
      · cases h
    | .Ok (.Constructor _ _ _), .Stuck | .Ok (.Constructor _ _ _), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [hk, hl] at h
  obtain ⟨h1, h2, ts, h3⟩ := key
  obtain ⟨Fs', h4, h5⟩ := Inox.Joined.ctorTys_of_fieldTys h1 h3 h2
  rw [h] at h4
  cases h4
  exact ⟨h1, h3.trans (congrArg some h5.symm)⟩

theorem plainData_adt {C : Bool → Id → Bool} {E : List Ty} {q : Bool} {s : Id} {tps : List Ty}
    (h : plainDataS (ctors P) (sorts P) C E q (.ADTType s tps) = true) :
    plainSortS (sorts P) s = true ∧ Inox.Joined.sortArityEq (Inox.Joined.pSs P) s tps = true ∧
      (q = true → erasedFieldsS (ctors P) s = true) ∧
      ∀ c, ctorSort P c = some s → ∃ ts, fieldTys P c tps = some ts ∧
        ∀ t ∈ ts, flatIn (sorts P) C E q t = true := by
  simp only [plainDataS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, by rw [pSs_eq]; exact h2, fun hq => ?_, fun c hc => ?_⟩
  · subst hq
    rcases h3 with h3 | h3
    · cases h3
    · exact h3
  · obtain ⟨k, hk, rfl⟩ := ctorSort_mem hc
    have := h4 k hk
    rw [← ctorSort_S, hc, ← fieldTys_S] at this
    simp only [bne_self_eq_false, Bool.false_eq_true, false_or] at this
    split at this
    · next ts hts => exact ⟨ts, hts, flatsIn_mem this⟩
    · cases this

theorem flatIn_adt {C : Bool → Id → Bool} {E : List Ty} {q : Bool}
    (hD : E.all (plainDataS (ctors P) (sorts P) C E q) = true) {s : Id} {tps : List Ty}
    (h : flatIn (sorts P) C E q (.ADTType s tps) = true) :
    (q = true ∧ quotSortS (sorts P) s = true ∧ cmpT C false (.ADTType s tps) = true) ∨
      plainDataS (ctors P) (sorts P) C E q (.ADTType s tps) = true := by
  simp only [flatIn, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨D, hD', he⟩
  · exact .inl ⟨h1, h2, h3⟩
  · cases tyBeq_eq _ _ he
    exact .inr (List.all_eq_true.1 hD _ hD')

end Sorts

theorem shapeT_adt {t : Ty} {s : Id} {tps : List Ty} (h : shapeT t = .adt s tps) :
    t = .ADTType s tps := by
  cases t <;> simp only [shapeT, reduceCtorEq, Shape.adt.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-! ### Lists -/

theorem forall₂_zip_shapeA {R : Value → Ty → Prop} : ∀ {xs : List Value} {ts : List Ty},
    xs.length = (shapeA ts).length →
    (∀ p ∈ xs.zip (shapeA ts), ∀ t, shapeT t = p.2 → t ∈ ts → R p.1 t) → List.Forall₂ R xs ts
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [shapeA] at h
  | x :: xs, t :: ts, hl, h =>
    .cons (h (x, shapeT t) (by simp [shapeA]) t rfl List.mem_cons_self)
      (forall₂_zip_shapeA (by simpa [shapeA] using hl) fun p hp t' hs hm =>
        h p (by simp only [shapeA, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp) t' hs
          (List.mem_cons_of_mem _ hm))

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], _, _, h => by cases h
  | _ :: _, y :: _, .cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨y', hy, h'⟩ := forall₂_mem_left hs x hx
      exact ⟨y', List.mem_cons_of_mem _ hy, h'⟩

theorem forall₂_zip {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ p ∈ xs.zip ys, R p.1 p.2
  | [], [], _, _, h => by cases h
  | _ :: _, _ :: _, .cons h hs, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · exact forall₂_zip hs p hp

theorem forall₂_self {α β : Type} {R : α → α → Prop} : ∀ {xs : List α} {ts : List β},
    List.Forall₂ (fun x _ => R x x) xs ts → List.Forall₂ R xs xs
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall₂_self hs)

theorem shapeA_getElem? : ∀ (ts : List Ty) (i : Nat), (shapeA ts)[i]? = ts[i]?.map shapeT
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => shapeA_getElem? ts i

theorem tcvla_of_forall₂ {A : Inox.Joined.Ask} {P : Program} : ∀ {xs : List Value} {ts : List Ty},
    List.Forall₂ (fun x t => Inox.Joined.TCVA A P t x) xs ts → Inox.Joined.TCVLA A P ts xs
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (tcvla_of_forall₂ hs)

theorem forall₂_of_tcvla {A : Inox.Joined.Ask} {P : Program} : ∀ {xs : List Value} {ts : List Ty},
    Inox.Joined.TCVLA A P ts xs → List.Forall₂ (fun x t => Inox.Joined.TCVA A P t x) xs ts
  | [], [], _ => .nil
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | cons h hs => exact .cons h (forall₂_of_tcvla hs)

/-! ### The comparison of lists of values -/

section Compare
variable {O : Oracle} {P : Program} (hO : O.Sound)
include hO

theorem ev_values_nil : Ev (fun n => O.values_eq P n [] []) true :=
  ev_const fun m => by rw [hO.toSoundRest.values_eq]

/-- Two lists of values compare as equal from some fuel on where their heads and tails do. -/
theorem ev_values_cons {x y : Value} {xs ys : List Value} :
    Ev (fun n => O.values_eq P n (x :: xs) (y :: ys)) true ↔
      Veq O P x y true ∧ Ev (fun n => O.values_eq P n xs ys) true := by
  constructor
  · rintro ⟨N, hN⟩
    have key : ∀ m, N ≤ m → O.value_eq P m x y = .Ok true ∧ O.values_eq P m xs ys = .Ok true := by
      intro m hm
      have h := hN m hm
      dsimp only at h
      rw [hO.toSoundRest.values_eq] at h
      dsimp only at h
      split at h
      · next same hs =>
        split at h
        · next ht => subst ht; exact ⟨hs, h⟩
        · cases h
      · cases h
      · cases h
    exact ⟨⟨N, fun m hm => (key m hm).1⟩, ⟨N, fun m hm => (key m hm).2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨N, hN⟩ := h1.and h2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hN m hm
    show O.values_eq P m (x :: xs) (y :: ys) = _
    rw [hO.toSoundRest.values_eq]
    dsimp only
    rw [e1]
    simpa using e2

/-- Lists of values that are pairwise equal compare as equal. -/
theorem ev_values_of : ∀ {xs ys : List Value}, List.Forall₂ (fun x y => Veq O P x y true) xs ys →
    Ev (fun n => O.values_eq P n xs ys) true
  | [], [], _ => ev_values_nil hO
  | _ :: _, _ :: _, .cons h hs => (ev_values_cons hO).2 ⟨h, ev_values_of hs⟩

/-- Lists of values that compare as equal, and whose pairs are the same where they compare as equal,
are the same. -/
theorem list_eq_of : ∀ {xs ys : List Value}, List.Forall₂ (fun x y => Veq O P x y true → x = y) xs ys →
    Ev (fun n => O.values_eq P n xs ys) true → xs = ys
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, .cons h hs, hv => by
    obtain ⟨h1, h2⟩ := (ev_values_cons hO).1 hv
    rw [h h1, list_eq_of hs h2]

end Compare

/-! ### Values of flat types with quotients: their typing and their comparison -/

/-- The representations of `LinkRep` make values of the quotients of the program in the empty
environment. -/
def RepsClosed (O : Oracle) (P : Program) : Prop :=
  ∀ c s f tps x, ctorSort P c = some s → sort_equality P c = some f →
    Inox.Joined.LinkRep (cmpSorts P) O P f tps x →
      O.has_type P (.Env [] []) (.ADTV c tps [x]) (.ADTType s tps) = true

/-- What the congruence of the function values of the variables asks of the representations of
`LinkRep`: they make values of the quotients, and the equalities are equivalences on them. -/
structure RepsOk (O : Oracle) (P : Program) : Prop where
  closed : RepsClosed O P
  laws : Laws O P (Inox.Joined.LinkRep (cmpSorts P) O P)

section Quot
variable {O : Oracle} {P : Program}

/-- The parts of a value of `Pos` that is a tuple. -/
theorem pos_tuple {F : Id → List Ty → Option (List Shape)} {ss : List Shape} {xs : List Value}
    (h : Pos O P F (.tuple ss) (.TupleV xs)) : ∀ p ∈ xs.zip ss, Pos O P F p.2 p.1 := by
  cases h with
  | base hk => cases hk
  | tuple h => exact h

/-- The fields of a value of `Pos` of a sort without an equality. -/
theorem pos_adt {F : Id → List Ty → Option (List Shape)} {S : Shape} {c : Id} {θ : List Ty} {ss : List Shape}
    {xs : List Value} (he : sort_equality P c = none) (hF : F c θ = some ss)
    (h : Pos O P F S (.ADTV c θ xs)) : ∀ p ∈ xs.zip ss, Pos O P F p.2 p.1 := by
  cases h with
  | base hk => cases hk
  | adt _ h => exact h ss hF
  | quot h => rw [he] at h; cases h

mutual
/-- A type of the shape of a flat type is that type. -/
theorem shapeT_flat {ss : List ADTSort} {C : Bool → Id → Bool} {E : List Ty} {q : Bool} : ∀ {t t' : Ty},
    flatIn ss C E q t = true → shapeT t' = shapeT t → t' = t
  | .IntegerType, t', _, h | .BooleanType, t', _, h | .UnitType, t', _, h | .RoundingModeType, t', _, h
  | .CharType, t', _, h | .BVType _ _, t', _, h | .ADTType _ _, t', _, h => by
    cases t' <;> simp_all [shapeT]
  | .TupleType ts, t', ht, h => by
    simp only [flatIn] at ht
    cases t' <;> simp only [shapeT, reduceCtorEq, Shape.tuple.injEq] at h
    rw [shapeA_flat ht h]
  | .SetType t, t', ht, h => by
    simp only [flatIn, Bool.and_eq_true] at ht
    cases t' <;> simp only [shapeT, reduceCtorEq, Shape.set.injEq] at h
    rw [shapeT_flat ht.2 h]
  | .RealType, _, h, _ | .StringType, _, h, _ | .FPType _ _, _, h, _ | .TypeParameter _, _, h, _
  | .BagType _, _, h, _ | .MapType _ _, _, h, _ | .FunctionType _ _, _, h, _ | .RefinementType _ _ _, _, h, _
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ | .PropType, _, h, _ => by simp [flatIn] at h
theorem shapeA_flat {ss : List ADTSort} {C : Bool → Id → Bool} {E : List Ty} {q : Bool} : ∀ {ts ts' : List Ty},
    flatsIn ss C E q ts = true → shapeA ts' = shapeA ts → ts' = ts
  | [], ts', _, h => by cases ts' <;> simp_all [shapeA]
  | t :: ts, ts', ht, h => by
    simp only [flatsIn, Bool.and_eq_true] at ht
    cases ts' <;> simp only [shapeA, reduceCtorEq, List.cons.injEq] at h
    rw [shapeT_flat ht.1 h.1, shapeA_flat ht.2 h.2]
end

/-- The values of the shape of a flat type without refinements are of the type. -/
theorem flatIn_typed (hO : O.Sound) (hTW : O.TypingWF P) (hC : SortsCmp (cmpSorts P) P)
    (hRC : RepsClosed O P) {E : List Ty}
    (hD : E.all (plainDataS (ctors P) (sorts P) (cmpSorts P) E true) = true) {S : Shape} {a : Value}
    (h : HasS O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) S a) :
    Pos O P (fieldShapes P) S a → ∀ {t : Ty}, shapeT t = S → flatIn (sorts P) (cmpSorts P) E true t = true → Inox.Joined.erasedB t = true →
      O.has_type P (.Env [] []) a t = true := by
  induction h with
  | @base k v hk hr =>
    intro _ t hS ht _
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.base.injEq] at ht hS
    all_goals
      subst hS
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      clear hD hRC
      cases v <;> simp_all [baseKind, inRange, prim_has_type]
  | tuple hl _ ih =>
    intro hpos t hS ht he
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.tuple.injEq] at ht hS
    rename_i ts
    subst hS
    simp only [Inox.Joined.erasedB] at he
    rw [Inox.Lowered.has_type_tuple hO hTW.toAnswered]
    exact ⟨_, rfl, forall₂_zip_shapeA hl fun p hp t' hs hm =>
      ih p hp (pos_tuple hpos p hp) hs (flatsIn_mem ht t' hm) (Inox.Joined.erasedBs_iff.1 he t' hm)⟩
  | @set s b xs _ ih =>
    intro hpos t hS ht he
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.set.injEq] at ht hS
    rename_i u
    subst hS
    simp only [Bool.and_eq_true] at ht
    simp only [Inox.Joined.erasedB] at he
    cases hpos with
    | base hk => cases hk
    | set hb hd hpos =>
    have ty : ∀ x ∈ xs, O.has_type P (.Env [] []) x u = true := fun x hx => ih x hx (hpos x hx) rfl ht.2 he
    refine (Inox.Lowered.has_type_set hO hTW.toAnswered).2 ⟨_, _, rfl, ?_, ty, ?_⟩
    · rw [shapeT_flat ht.2 hb, Inox.Semantics.Intended.soundRest_resolve_eq hO.toSoundRest, env_types,
        Inox.QEquiv.resolveT_nil, Inox.Joined.erase_of_erasedB he]
    · refine (distinct_of_free hO (fun x hx => no_closure (O := O) hC (T := erase u) ?_ ?_) hd).at
      · have hE := hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) (ty x hx)
        rwa [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil] at hE
      · rw [Inox.Joined.erase_of_erasedB he]; exact ht.1.2
  | bag | map =>
    intro _ t hS ht _
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq] at ht hS
  | @adt s c tps ss vs hs he hF hl _ ih =>
    intro hpos t hS ht het
    obtain rfl := shapeT_adt hS
    rcases flatIn_adt hD ht with ⟨-, hq, -⟩ | hd
    · obtain ⟨f, hf⟩ := quotSort_eq hs hq
      rw [hf] at he; cases he
    · obtain ⟨hp, har, hqe, hfl⟩ := plainData_adt hd
      have hef := hqe rfl
      simp only [Inox.Joined.erasedB] at het
      have hF0 := hF
      simp only [fieldShapes, Option.map_eq_some_iff] at hF
      obtain ⟨ts, hts, rfl⟩ := hF
      obtain ⟨ts', hts', hfl'⟩ := hfl _ hs
      rw [hts] at hts'
      cases hts'
      obtain ⟨Fs, hFs, heF⟩ := Inox.Joined.ctorTys_of_fieldTys hs hts har
      rw [Inox.Joined.has_type_erasedS hO hTW (erasedSort_of hp hef) (sortAr_of har) het]
      refine ⟨c, vs, Fs, rfl, hFs, ?_⟩
      rw [heF]
      exact forall₂_zip_shapeA hl fun p hp t' hs' hm => ih p hp (pos_adt he hF0 hpos p hp) hs' (hfl' t' hm)
        (by rw [← heF] at hm; exact Inox.Joined.erasedBs_iff.1 (Inox.Joined.erasedBs_erase_all Fs) t' hm)
  | quot hs he hr =>
    intro _ t hS ht _
    obtain rfl := shapeT_adt hS
    rcases flatIn_adt hD ht with - | hd
    · exact hRC _ _ _ _ _ hs he hr
    · rw [plainSort_eq hs (plainData_adt hd).1] at he; cases he

/-- The sort has an equality, in the program. -/
def quotSortB (P : Program) (s : Id) : Bool := quotSortS (sorts P) s

/-- The flat types of `flatIn` without tuples nor data types without an equality, and the abstract types: the types
of the elements of the bags whose trees of one element are known to be typed (`flat_typed`). -/
def flatArgB (P : Program) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .BVType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .ADTType s tps => quotSortB P s && cmpT (cmpSorts P) false (.ADTType s tps)
  | _ => false

theorem flat_cmpT {P : Program} {t : Ty} (h : flatArgB P t = true) : cmpT (cmpSorts P) false t = true := by
  cases t <;> simp only [flatArgB, Bool.false_eq_true, Bool.and_eq_true] at h <;> first
    | rfl | exact h.2

/-- The values of the shape of a type of `flatArgB` are of the type. -/
theorem flat_typed (hO : O.Sound) (hTW : O.Answered) (hRC : RepsClosed O P) {t : Ty} (ht : flatArgB P t = true)
    {a : Value}
    (h : HasS O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) :
    O.has_type P (.Env [] []) a t = true := by
  cases t <;> simp only [flatArgB, Bool.false_eq_true, Bool.and_eq_true] at ht
  case ADTType s tps =>
    simp only [shapeT] at h
    cases h with
    | adt hs he _ _ _ =>
      obtain ⟨f, hf⟩ := quotSort_eq hs ht.1
      rw [hf] at he; cases he
    | quot hs he hr => exact hRC _ _ _ _ _ hs he hr
  case TypeParameter x =>
    simp only [shapeT] at h
    cases h with
    | base hk _ =>
      cases a <;> simp only [baseKind, reduceCtorEq, Option.some.injEq, Kind.generic.injEq] at hk
      subst hk
      exact (Inox.Lowered.has_type_tparam_free hO hTW (by simp [env_types, lookup_type])).2 ⟨_, rfl⟩
  all_goals
    simp only [shapeT] at h
    cases h with
    | base hk hr =>
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      cases a <;> simp_all [baseKind, inRange, prim_has_type]

/-- A value of the erasure of a flat type is of its shape. -/
theorem flatIn_hasS {E : List Ty} (hD : E.all (plainDataS (ctors P) (sorts P) (cmpSorts P) E true) = true)
    (hC : SortsCmp (cmpSorts P) P) {T : Ty} {r : Value} (h : HasE O P T r) :
    flatIn (sorts P) (cmpSorts P) E true T = true →
      HasS O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT T) r := by
  induction h with
  | @prim T v h =>
    intro ht
    cases T <;> simp only [flatIn, Bool.false_eq_true] at ht
    case TupleType => simp [prim_has_type] at h
    case SetType => simp [prim_has_type] at h
    case ADTType => simp [prim_has_type] at h
    all_goals
      simp only [prim_has_type] at h
      split at h <;> first
        | exact .base rfl rfl
        | exact .base rfl h
        | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
           obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
           exact .base rfl (by simp [inRange, h1, h2]))
        | cases h
  | generic | bag | map | clo | prop => intro ht; simp [flatIn] at ht
  | set _ _ _ ih =>
    intro ht
    simp only [flatIn, Bool.and_eq_true] at ht
    exact .set fun x hx => ih x hx ht.2
  | tuple hl _ ih =>
    intro ht
    simp only [flatIn] at ht
    exact .tuple (by rw [shapeA_length, hl]) (zip_shapeA fun p hp =>
      ih p hp (flatsIn_mem ht _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2))
  | @adt s c tps ts vs hs hf hl _ ht' ih =>
    intro ht
    rcases flatIn_adt hD ht with ⟨-, hq, h2⟩ | hd
    · obtain ⟨f, he⟩ := quotSort_eq hs hq
      have h1 := hl.trans (hC.one _ _ _ _ he hf)
      obtain ⟨env, args, hty⟩ := ht'
      match vs, h1, hty with
      | [x], _, hty =>
        simp only [cmpT, Bool.and_eq_true] at h2
        exact .quot hs he ⟨h2.2, c, env, s, args, he, hty⟩
    · obtain ⟨hp, -, -, hfl⟩ := plainData_adt hd
      obtain ⟨ts', hts', hfl'⟩ := hfl _ hs
      rw [hf] at hts'
      cases hts'
      exact .adt hs (plainSort_eq hs hp) (by simp only [fieldShapes, hf, Option.map_some])
        (by rw [shapeA_length, hl])
        (zip_shapeA fun p hp => ih p hp (hfl' _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2))

/-- A typed value of a flat type is of the shape of its erasure, and its bags have positive
multiplicities. -/
theorem flatIn_good {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {E : List Ty}
    (hD : E.all (plainDataS (ctors P) (sorts P) (cmpSorts P) E true) = true)
    (hC : SortsCmp (cmpSorts P) P) {t : Ty} (ht : flatIn (sorts P) (cmpSorts P) E true (erase t) = true)
    (hc : cmpT (cmpSorts P) false (erase t) = true) {vars : List Binding} {r : Value}
    (h : O.has_type P (.Env [] vars) r t = true) :
    Inox.Quotient.Good O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT (erase t)) r := by
  have hE := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
  rw [show env_types (.Env [] vars) = [] from rfl, Inox.QEquiv.resolveT_nil] at hE
  have hs := stored_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
  rw [show env_types (.Env [] vars) = [] from rfl, Inox.QEquiv.resolveT_nil] at hs
  exact ⟨flatIn_hasS hD hC hE ht, pos_of_hasE hT hO hC hE hc hs⟩

/-- Lists of values are the same at a depth where they pairwise are, and compare as equal where they
pairwise do. -/
theorem all_same_nil {qa : Question → Bool} (n : Int) : all_same_upto_with O qa P n [] [] = true := by
  rw [all_same_upto_with.eq_def]

theorem all_same_cons {qa : Question → Bool} (n : Int) (x y : Value) (xs ys : List Value) :
    all_same_upto_with O qa P n (x :: xs) (y :: ys) =
      (same_upto_with O qa P n x y && all_same_upto_with O qa P n xs ys) := by
  rw [all_same_upto_with.eq_def]

theorem all_same_iff (hO : O.Sound) {qa : Question → Bool} {n : Int} : ∀ {xs ys : List Value},
    List.Forall₂ (fun x y => same_upto_with O qa P n x y = true ↔ Veq O P x y true) xs ys →
      (all_same_upto_with O qa P n xs ys = true ↔ Ev (fun n => O.values_eq P n xs ys) true)
  | [], [], _ => by
    simp only [all_same_nil, true_iff]
    exact ev_values_nil hO
  | x :: xs, y :: ys, .cons h hs => by
    rw [ev_values_cons hO, ← h, ← all_same_iff hO hs, all_same_cons, Bool.and_eq_true]

theorem same_member_iff {qa : Question → Bool} {n : Int} {x : Value} : ∀ {ys : List Value},
    same_member_with O qa P n ys x = true ↔ ∃ y ∈ ys, same_upto_with O qa P n x y = true
  | [] => by simp [same_member_with]
  | y :: ys => by simp [same_member_with, same_member_iff (ys := ys)]

theorem same_subset_iff {qa : Question → Bool} {n : Int} {ys : List Value} : ∀ {xs : List Value},
    same_subset_with O qa P n xs ys = true ↔ ∀ x ∈ xs, ∃ y ∈ ys, same_upto_with O qa P n x y = true
  | [] => by simp [same_subset_with]
  | x :: xs => by simp [same_subset_with, same_member_iff, same_subset_iff (xs := xs)]

/-- Two lists of values of the shapes of types, each pair compared by `R`. -/
theorem forall₂_pairs {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop}
    {R : Value → Value → Prop} {K : Value → Ty → Prop} :
    ∀ {xs ys : List Value} {ts : List Ty}, List.Forall₂ K xs ts →
      List.Forall₂ (fun y t => HasS O P F Rep (shapeT t) y) ys ts →
      (∀ x y t, K x t → HasS O P F Rep (shapeT t) y → R x y) → List.Forall₂ R xs ys
  | [], [], [], _, _, _ => .nil
  | [], _ :: _, _, h1, h2, _ => by cases h1; cases h2
  | _ :: _, [], _, h1, h2, _ => by cases h1; cases h2
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2, h => .cons (h _ _ _ h1 h2) (forall₂_pairs hs1 hs2 h)

open Classical in
theorem same_iff_at (hO : O.Sound) {qa : Question → Bool} {n : Int} {a b : Value}
    (h : same_upto_with O qa P n a b = decide (∃ fuel, O.value_eq P fuel a b = .Ok true)) :
    same_upto_with O qa P n a b = true ↔ Veq O P a b true := by
  rw [veq_iff hO, h, decide_eq_true_iff]

/-- Values of the shape of a flat type are the same at a positive depth where the semantics finds them
equal, in either order. -/
theorem flatIn_same_at (hO : O.Sound) {Rep : Id → List Ty → Value → Prop} (hL : Laws O P Rep)
    {C : Bool → Id → Bool} {E : List Ty} {q : Bool}
    (hD : E.all (plainDataS (ctors P) (sorts P) C E q) = true) {qa : Question → Bool} {n : Int} (hn : 0 < n)
    {S : Shape} {a : Value} (h : HasS O P (fieldShapes P) Rep S a) :
    ∀ {t : Ty} {b : Value}, shapeT t = S → flatIn (sorts P) C E q t = true → HasS O P (fieldShapes P) Rep S b →
      (same_upto_with O qa P n a b = true ↔ Veq O P a b true) ∧
        (same_upto_with O qa P n b a = true ↔ Veq O P b a true) := by
  have leaf : ∀ {k : Kind} {v : Value}, baseKind v = some k → Inox.Encoded.LeafV v := fun {_ v} hk => by
    cases v <;> simp_all [baseKind, Inox.Encoded.LeafV]
  have tup : ∀ {xs ys : List Value}, List.Forall₂ (fun x y =>
      (same_upto_with O qa P n x y = true ↔ Veq O P x y true) ∧
        (same_upto_with O qa P n y x = true ↔ Veq O P y x true)) xs ys →
      (all_same_upto_with O qa P n xs ys = true ↔ Ev (fun n => O.values_eq P n xs ys) true) ∧
        (all_same_upto_with O qa P n ys xs = true ↔ Ev (fun n => O.values_eq P n ys xs) true) := fun h =>
    ⟨all_same_iff hO (h.imp fun _ _ h => h.1), all_same_iff hO (h.flip.imp fun _ _ h => h.2)⟩
  induction h with
  | @base k v hk _ =>
    intro t b _ _ hb
    cases hb with
    | base hk' _ =>
    exact ⟨same_iff_at hO (Inox.Encoded.same_upto_leaf hn (leaf hk) b),
      same_iff_at hO (Inox.Encoded.same_upto_leaf hn (leaf hk') v)⟩
  | quot hs he _ =>
    intro t b _ _ hb
    cases hb with
    | adt hd he' _ _ _ => rw [sort_equality_same hs hd, he'] at he; cases he
    | quot hd he' _ =>
    exact ⟨same_iff_at hO (Inox.Encoded.same_upto_eq_adt hn he _ _ _),
      same_iff_at hO (Inox.Encoded.same_upto_eq_adt hn he' _ _ _)⟩
  | bag | map =>
    intro t b hS ht _
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq] at ht hS
  | @set s b0 xs hx ih =>
    intro t b hS ht hb
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.set.injEq] at ht hS
    rename_i u
    subst hS
    simp only [Bool.and_eq_true] at ht
    cases hb with
    | @set _ b1 ys hy =>
    have hC := cmp_shape (F := fieldShapes P) hO hL (shapeT u)
    have ev : ∀ {x y : Value}, HasS O P (fieldShapes P) Rep (shapeT u) x →
        HasS O P (fieldShapes P) Rep (shapeT u) y → (Veq O P x y true ↔ eqB O P x y = true) := fun hx hy =>
      ⟨eqB_of_veq, fun h => h ▸ hC.ev _ _ hx hy⟩
    have hs : ∀ x ∈ xs, ∀ y ∈ ys, (same_upto_with O qa P n x y = true ↔ eqB O P x y = true) ∧
        (same_upto_with O qa P n y x = true ↔ eqB O P y x = true) := fun x hx' y hy' =>
      ⟨(ih x hx' rfl ht.2 (hy y hy')).1.trans (ev (hx x hx') (hy y hy')),
        (ih x hx' rfl ht.2 (hy y hy')).2.trans (ev (hy y hy') (hx x hx'))⟩
    have sub : (∀ x ∈ xs, ∃ y ∈ ys, same_upto_with O qa P n x y = true) ↔
        ∀ x ∈ xs, ∃ y ∈ ys, eqB O P x y = true :=
      forall₂_congr fun x hx' => exists_congr fun y => and_congr_right fun hy' => (hs x hx' y hy').1
    have sub' : (∀ y ∈ ys, ∃ x ∈ xs, same_upto_with O qa P n y x = true) ↔
        ∀ y ∈ ys, ∃ x ∈ xs, eqB O P y x = true :=
      forall₂_congr fun y hy' => exists_congr fun x => and_congr_right fun hx' => (hs x hx' y hy').2
    have sets : ∀ {c c' : Ty} {us ws : List Value}, (∀ x ∈ us, HasS O P (fieldShapes P) Rep (shapeT u) x) →
        (∀ x ∈ ws, HasS O P (fieldShapes P) Rep (shapeT u) x) →
        (Veq O P (.SetV c us) (.SetV c' ws) true ↔ (∀ x ∈ us, ∃ y ∈ ws, eqB O P x y = true) ∧
          ∀ y ∈ ws, ∃ x ∈ us, eqB O P y x = true) := by
      intro c c' us ws h1 h2
      have h0 := Inox.Quotient.veq_set hO.toSoundRest (P := P) (eqB O P) (b := c) (b' := c') (xs := us) (ys := ws)
        fun x hx' y hy' => hC.ev x y ((List.mem_append.1 hx').elim (h1 x) (h2 x))
          ((List.mem_append.1 hy').elim (h1 y) (h2 y))
      have e : setEqB (eqB O P) us ws = true ↔ (∀ x ∈ us, ∃ y ∈ ws, eqB O P x y = true) ∧
          ∀ y ∈ ws, ∃ x ∈ us, eqB O P y x = true := by
        simp only [setEqB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine and_congr (forall₂_congr fun x hx' => exists_congr fun y => and_congr_right fun hy' => ?_)
          (forall₂_congr fun y hy' => exists_congr fun x => and_congr_right fun hx' => ?_)
        · rw [hC.equiv.symm x y (h1 x hx') (h2 y hy')]
        · rw [hC.equiv.symm x y (h1 x hx') (h2 y hy')]
      rw [← e]
      exact ⟨fun h => veq_unique h0 h, fun h => by rwa [h] at h0⟩
    rw [Inox.Encoded.same_upto_set hn, Inox.Encoded.same_upto_set hn, Bool.and_eq_true, Bool.and_eq_true,
      same_subset_iff, same_subset_iff, sub, sub', sets hx hy, sets hy hx]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | @tuple ss xs hl _ ih =>
    intro t b hS ht hb
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.tuple.injEq] at ht hS
    rename_i ts
    subst hS
    cases hb with
    | @tuple _ ys hl' hz' =>
    have hp := forall₂_pairs (R := fun x y => (same_upto_with O qa P n x y = true ↔ Veq O P x y true) ∧
        (same_upto_with O qa P n y x = true ↔ Veq O P y x true))
      (K := fun x t => (x, shapeT t) ∈ xs.zip (shapeA ts) ∧ flatIn (sorts P) C E q t = true)
      (forall₂_zip_shapeA hl fun p hp t' hs hm => ⟨by rw [hs]; exact hp, flatsIn_mem ht t' hm⟩)
      (forall₂_zip_shapeA hl' fun p hp t' hs hm => by rw [hs]; exact hz' p hp)
      fun x y t' hk hy => ih _ hk.1 rfl hk.2 hy
    have e : ∀ us ws, (fun n => O.value_eq P n (.TupleV us) (.TupleV ws)) = fun n => O.values_eq P n us ws :=
      fun us ws => funext fun n => ve_tuple hO.toSoundRest us ws n
    rw [Veq, Veq, e, e, Inox.Encoded.same_upto_tuple hn, Inox.Encoded.same_upto_tuple hn]
    exact tup hp
  | @adt s c tps ss xs hs he hF hl _ ih =>
    intro t b hS ht hb
    obtain rfl := shapeT_adt hS
    cases hb with
    | quot hd he' _ => rw [sort_equality_same hs hd, he'] at he; cases he
    | @adt _ d _ ss' ys hd he' hF' hl' hz' =>
    rw [Inox.Encoded.same_upto_adt hn he, Inox.Encoded.same_upto_adt hn he']
    by_cases hcd : c = d
    · subst hcd
      have e : ∀ us ws, (fun n => O.value_eq P n (.ADTV c tps us) (.ADTV c tps ws)) =
          fun n => O.values_eq P n us ws :=
        fun us ws => funext fun n => by rw [ve_adt_none hO.toSoundRest he n]; simp
      rw [Veq, Veq, e, e]
      rw [hF] at hF'
      cases hF'
      rcases flatIn_adt hD ht with ⟨-, hq, -⟩ | hdt
      · obtain ⟨f, hf⟩ := quotSort_eq hs hq; rw [hf] at he; cases he
      obtain ⟨-, -, -, hfl⟩ := plainData_adt hdt
      obtain ⟨ts, hts, hfl'⟩ := hfl _ hs
      simp only [fieldShapes, hts, Option.map_some, Option.some.injEq] at hF
      subst hF
      have hp := forall₂_pairs (R := fun x y => (same_upto_with O qa P n x y = true ↔ Veq O P x y true) ∧
          (same_upto_with O qa P n y x = true ↔ Veq O P y x true))
        (K := fun x t => (x, shapeT t) ∈ xs.zip (shapeA ts) ∧ flatIn (sorts P) C E q t = true)
        (forall₂_zip_shapeA hl fun p hp t' hs hm => ⟨by rw [hs]; exact hp, hfl' t' hm⟩)
        (forall₂_zip_shapeA hl' fun p hp t' hs hm => by rw [hs]; exact hz' p hp)
        fun x y t' hk hy => ih _ hk.1 rfl hk.2 hy
      simpa using tup hp
    · have no : ∀ {c d : Id} {us ws : List Value}, sort_equality P c = none → c ≠ d →
          ¬ Veq O P (.ADTV c tps us) (.ADTV d tps ws) true := by
        rintro c d us ws he hcd ⟨N, hN⟩
        have := hN N (Int.le_refl _)
        dsimp only at this
        rw [ve_adt_none hO.toSoundRest he N] at this
        simp [hcd] at this
      simp [hcd, Ne.symm hcd, no he hcd, no he' (Ne.symm hcd)]

/-- Values of the shape of a flat type are the same at every depth where the semantics finds them
equal. -/
theorem flatIn_same (hO : O.Sound) {Rep : Id → List Ty → Value → Prop} (hL : Laws O P Rep)
    {C : Bool → Id → Bool} {E : List Ty} {q : Bool}
    (hD : E.all (plainDataS (ctors P) (sorts P) C E q) = true) {S : Shape} {a : Value}
    (h : HasS O P (fieldShapes P) Rep S a) {t : Ty} {b : Value} (hS : shapeT t = S)
    (ht : flatIn (sorts P) C E q t = true) (hb : HasS O P (fieldShapes P) Rep S b) (qa : Question → Bool) :
    (∀ n, same_upto_with O qa P n a b = true) ↔ Veq O P a b true := by
  have H := fun n (hn : 0 < n) => (flatIn_same_at hO hL hD (qa := qa) hn h hS ht hb).1
  refine ⟨fun h => (H 1 (by omega)).1 (h 1), fun h n => ?_⟩
  by_cases hn : n ≤ 0
  · exact Inox.Encoded.same_upto_nonpos hn _ _
  · exact (H n (by omega)).2 h

end Quot

/-! ### Values of flat types without quotients: their equality is that of the values -/

section Exact
variable {O : Oracle} {P : Program} {C : Bool → Id → Bool} {E : List Ty}
  {Rep : Id → List Ty → Value → Prop}

/-- A value of the shape of a flat type without quotients is a value of `TCW` at the type. -/
theorem exact_tcw (hD : E.all (plainDataS (ctors P) (sorts P) C E false) = true) {S : Shape} {a : Value}
    (h : HasS O P (fieldShapes P) Rep S a) :
    ∀ {t : Ty}, shapeT t = S → flatIn (sorts P) C E false t = true → Inox.Joined.TCW O P t a := by
  induction h with
  | @base k v hk _ =>
    intro t hS ht
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.base.injEq] at ht hS
    all_goals
      subst hS
      exact .base (by cases v <;> simp_all [baseKind, Inox.Joined.baseV])
  | tuple hl _ ih =>
    intro t hS ht
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.tuple.injEq] at ht hS
    rename_i ts
    subst hS
    exact .tuple (tcvla_of_forall₂ (forall₂_zip_shapeA hl fun p hp t' hs hm =>
      ih p hp hs (flatsIn_mem ht t' hm)))
  | set | bag | map =>
    intro t hS ht
    cases t <;> simp only [flatIn, shapeT, Bool.false_and, Bool.false_eq_true, reduceCtorEq] at ht hS
  | @adt s c tps ss vs hs he hF hl _ ih =>
    intro t hS ht
    obtain rfl := shapeT_adt hS
    rcases flatIn_adt hD ht with ⟨h, -⟩ | hd
    · cases h
    · obtain ⟨hp, har, -, hfl⟩ := plainData_adt hd
      simp only [fieldShapes, Option.map_eq_some_iff] at hF
      obtain ⟨ts, hts, rfl⟩ := hF
      obtain ⟨ts', hts', hfl'⟩ := hfl _ hs
      rw [hts] at hts'
      cases hts'
      obtain ⟨Fs, hFs, heF⟩ := Inox.Joined.ctorTys_of_fieldTys hs hts har
      refine .adt hFs ?_ (fun h => by rw [plainSort_sortEq hp] at h; cases h) rfl
      rw [heF]
      exact tcvla_of_forall₂ (forall₂_zip_shapeA hl fun p hp t' hs' hm => ih p hp hs' (hfl' t' hm))
  | quot hs he _ =>
    intro t hS ht
    obtain rfl := shapeT_adt hS
    rcases flatIn_adt hD ht with ⟨h, -⟩ | hd
    · cases h
    · rw [plainSort_eq hs (plainData_adt hd).1] at he; cases he

/-- A value of `TCW` at a flat type without quotients is of its shape, and its bags have positive
multiplicities: it holds none. -/
theorem exact_good (hD : E.all (plainDataS (ctors P) (sorts P) C E false) = true) :
    ∀ (n : Nat) {t : Ty} {r : Value}, sizeOf r < n → flatIn (sorts P) C E false t = true →
      Inox.Joined.TCW O P t r → HasS O P (fieldShapes P) Rep (shapeT t) r ∧ Pos O P (fieldShapes P) (shapeT t) r
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, r, hs, ht0, h => by
    have ht := ht0
    cases t <;> simp only [flatIn, Bool.false_and, Bool.false_eq_true] at ht
    case TupleType ts =>
      cases h with
      | base h => simp [Inox.Joined.baseV] at h
      | @tuple _ xs h =>
        have hz := forall₂_of_tcvla h
        have ih : ∀ x t, x ∈ xs → t ∈ ts → Inox.Joined.TCW O P t x →
            HasS O P (fieldShapes P) Rep (shapeT t) x ∧ Pos O P (fieldShapes P) (shapeT t) x := fun x t hx ht' hxt =>
          exact_good hD n (by have := size_tuple hx; omega) (flatsIn_mem ht t ht') hxt
        refine ⟨.tuple (by rw [shapeA_length, hz.length_eq]) (zip_shapeA fun p hp =>
          (ih p.1 p.2 (List.of_mem_zip hp).1 (List.of_mem_zip hp).2 (forall₂_zip hz p hp)).1),
          .tuple (zip_shapeA fun p hp =>
          (ih p.1 p.2 (List.of_mem_zip hp).1 (List.of_mem_zip hp).2 (forall₂_zip hz p hp)).2)⟩
    case ADTType s tps =>
      cases h with
      | base h => simp [Inox.Joined.baseV] at h
      | @adt _ _ c tv xs Fs hF h _ hta =>
        have hsz : ∀ x ∈ xs, sizeOf x < n := fun x hx => by
          have := size_adt (c := c) (tps := tv) hx; omega
        subst hta
        rcases flatIn_adt hD ht0 with ⟨h, -⟩ | hd
        · cases h
        obtain ⟨hp, -, -, hfl⟩ := plainData_adt hd
        obtain ⟨hcs, hft⟩ := fieldTys_of_ctorTys hF
        obtain ⟨ts, hts, hfl'⟩ := hfl _ hcs
        rw [hft] at hts
        cases hts
        have hz := forall₂_of_tcvla h
        have ih : ∀ x t, x ∈ xs → t ∈ erase_all Fs → Inox.Joined.TCW O P t x →
            HasS O P (fieldShapes P) Rep (shapeT t) x ∧ Pos O P (fieldShapes P) (shapeT t) x := fun x t hx ht' hxt =>
          exact_good hD n (hsz x hx) (hfl' t ht') hxt
        refine ⟨.adt hcs (plainSort_eq hcs hp) (by simp only [fieldShapes, hft, Option.map_some])
          (by rw [shapeA_length, hz.length_eq]) (zip_shapeA fun p hp =>
            (ih p.1 p.2 (List.of_mem_zip hp).1 (List.of_mem_zip hp).2 (forall₂_zip hz p hp)).1),
          .adt (.inv (plainSort_inv hcs hp _ _)) fun ss hss => ?_⟩
        simp only [fieldShapes, hft, Option.map_some, Option.some.injEq] at hss
        subst hss
        exact zip_shapeA fun p hp =>
          (ih p.1 p.2 (List.of_mem_zip hp).1 (List.of_mem_zip hp).2 (forall₂_zip hz p hp)).2
    all_goals
      cases h with
      | base h =>
        cases r <;> simp only [Inox.Joined.baseV, Bool.false_eq_true] at h
        exact ⟨.base rfl rfl, .base rfl⟩

/-- Two values of the shape of a flat type without quotients that the semantics finds equal are the
same. -/
theorem exact_eq (hO : O.Sound) (hD : E.all (plainDataS (ctors P) (sorts P) C E false) = true)
    {S : Shape} {a : Value} (h : HasS O P (fieldShapes P) Rep S a) :
    ∀ {t : Ty} {b : Value}, shapeT t = S → flatIn (sorts P) C E false t = true →
      HasS O P (fieldShapes P) Rep S b → Veq O P a b true → a = b := by
  induction h with
  | @base k v hk _ =>
    intro t b _ _ hb hv
    cases hb with
    | base hk' _ =>
    obtain ⟨N, hN⟩ := hv
    have := hN N (Int.le_refl _)
    dsimp only at this
    rw [ve_base hO.toSoundRest hk hk'] at this
    simp only [Result.Ok.injEq, decide_eq_true_eq] at this
    exact this
  | set | bag | map =>
    intro t b hS ht _ _
    cases t <;> simp only [flatIn, shapeT, Bool.false_and, Bool.false_eq_true, reduceCtorEq] at ht hS
  | quot hs he _ =>
    intro t b hS ht _ _
    obtain rfl := shapeT_adt hS
    rcases flatIn_adt hD ht with ⟨h, -⟩ | hd
    · cases h
    · rw [plainSort_eq hs (plainData_adt hd).1] at he; cases he
  | @tuple ss xs hl _ ih =>
    intro t b hS ht hb hv
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.tuple.injEq] at ht hS
    rename_i ts
    subst hS
    cases hb with
    | @tuple _ ys hl' hz' =>
    have e : (fun n => O.value_eq P n (.TupleV xs) (.TupleV ys)) = fun n => O.values_eq P n xs ys :=
      funext fun n => ve_tuple hO.toSoundRest xs ys n
    rw [Veq, e] at hv
    have hp := forall₂_pairs (R := fun x y => Veq O P x y true → x = y)
      (K := fun x t => (x, shapeT t) ∈ xs.zip (shapeA ts) ∧ flatIn (sorts P) C E false t = true)
      (forall₂_zip_shapeA hl fun p hp t' hs hm => ⟨by rw [hs]; exact hp, flatsIn_mem ht t' hm⟩)
      (forall₂_zip_shapeA hl' fun p hp t' hs hm => by rw [hs]; exact hz' p hp)
      fun x y t' hk hy => ih _ hk.1 rfl hk.2 hy
    rw [list_eq_of hO hp hv]
  | @adt s c tps ss xs hs he hF hl _ ih =>
    intro t b hS ht hb hv
    obtain rfl := shapeT_adt hS
    cases hb with
    | quot hd he' _ => rw [sort_equality_same hs hd, he'] at he; cases he
    | @adt _ d _ ss' ys hd _ hF' hl' hz' =>
    by_cases hcd : c = d
    · subst hcd
      have e : (fun n => O.value_eq P n (.ADTV c tps xs) (.ADTV c tps ys)) =
          fun n => O.values_eq P n xs ys :=
        funext fun n => by rw [ve_adt_none hO.toSoundRest he n]; simp
      rw [Veq, e] at hv
      rw [hF] at hF'
      cases hF'
      rcases flatIn_adt hD ht with ⟨h, -⟩ | hdt
      · cases h
      obtain ⟨-, -, -, hfl⟩ := plainData_adt hdt
      obtain ⟨ts, hts, hfl'⟩ := hfl _ hs
      simp only [fieldShapes, hts, Option.map_some, Option.some.injEq] at hF
      subst hF
      have hp := forall₂_pairs (R := fun x y => Veq O P x y true → x = y)
        (K := fun x t => (x, shapeT t) ∈ xs.zip (shapeA ts) ∧ flatIn (sorts P) C E false t = true)
        (forall₂_zip_shapeA hl fun p hp t' hs hm => ⟨by rw [hs]; exact hp, hfl' t' hm⟩)
        (forall₂_zip_shapeA hl' fun p hp t' hs hm => by rw [hs]; exact hz' p hp)
        fun x y t' hk hy => ih _ hk.1 rfl hk.2 hy
      rw [list_eq_of hO hp hv]
    · have e : (fun n => O.value_eq P n (.ADTV c tps xs) (.ADTV d tps ys)) = fun _ => .Ok false :=
        funext fun n => by rw [ve_adt_none hO.toSoundRest he n]; simp [hcd]
      rw [Veq, e] at hv
      obtain ⟨N, hN⟩ := hv
      cases hN N (Int.le_refl _)

/-- A value of the shape of a flat type without quotients equals itself. -/
theorem exact_refl (hO : O.Sound) (hD : E.all (plainDataS (ctors P) (sorts P) C E false) = true)
    {S : Shape} {a : Value} (h : HasS O P (fieldShapes P) Rep S a) :
    ∀ {t : Ty}, shapeT t = S → flatIn (sorts P) C E false t = true → Veq O P a a true := by
  induction h with
  | @base k v hk _ =>
    intro _ _ _
    exact ev_const fun m => by rw [ve_base hO.toSoundRest hk hk]; simp
  | set | bag | map =>
    intro t hS ht
    cases t <;> simp only [flatIn, shapeT, Bool.false_and, Bool.false_eq_true, reduceCtorEq] at ht hS
  | quot hs he _ =>
    intro t hS ht
    obtain rfl := shapeT_adt hS
    rcases flatIn_adt hD ht with ⟨h, -⟩ | hd
    · cases h
    · rw [plainSort_eq hs (plainData_adt hd).1] at he; cases he
  | @tuple ss xs hl _ ih =>
    intro t hS ht
    cases t <;> simp only [flatIn, shapeT, Bool.false_eq_true, reduceCtorEq, Shape.tuple.injEq] at ht hS
    rename_i ts
    subst hS
    have e : (fun n => O.value_eq P n (.TupleV xs) (.TupleV xs)) = fun n => O.values_eq P n xs xs :=
      funext fun n => ve_tuple hO.toSoundRest xs xs n
    rw [Veq, e]
    exact ev_values_of hO (forall₂_self (forall₂_zip_shapeA hl fun p hp t' hs hm =>
      ih p hp hs (flatsIn_mem ht t' hm)))
  | @adt s c tps ss xs hs he hF hl _ ih =>
    intro t hS ht
    obtain rfl := shapeT_adt hS
    have e : (fun n => O.value_eq P n (.ADTV c tps xs) (.ADTV c tps xs)) =
        fun n => O.values_eq P n xs xs :=
      funext fun n => by rw [ve_adt_none hO.toSoundRest he n]; simp
    rw [Veq, e]
    rcases flatIn_adt hD ht with ⟨h, -⟩ | hdt
    · cases h
    obtain ⟨-, -, -, hfl⟩ := plainData_adt hdt
    obtain ⟨ts, hts, hfl'⟩ := hfl _ hs
    simp only [fieldShapes, hts, Option.map_some, Option.some.injEq] at hF
    subst hF
    exact ev_values_of hO (forall₂_self (forall₂_zip_shapeA hl fun p hp t' hs' hm =>
      ih p hp hs' (hfl' t' hm)))

end Exact

/-! ## Congruent closures -/

section Closures
variable {O : Oracle}

/-- Arguments that are alike at the shapes of flat types are of these shapes, and the same at every
depth. -/
theorem alike_args (hO : O.Sound) {P : Program} {Rep : Id → List Ty → Value → Prop} (hL : Laws O P Rep) (qa : Question → Bool) :
    ∀ {ts : List Ty} {vs vs' : List Value}, (∀ t ∈ ts, flatTyS (ctors P) (sorts P) (cmpSorts P) true t = true) →
      vs.length = ts.length → vs'.length = ts.length →
      (∀ (i : Nat) T a b, (shapeA ts)[i]? = some T → vs[i]? = some a → vs'[i]? = some b →
        Alike O P (fieldShapes P) Rep T a b) →
      List.Forall₂ (fun a t => Inox.Quotient.Good O P (fieldShapes P) Rep (shapeT t) a) vs ts ∧
        List.Forall₂ (fun a t => Inox.Quotient.Good O P (fieldShapes P) Rep (shapeT t) a) vs' ts ∧
        ∀ n, all_same_upto_with O qa P n vs vs' = true
  | [], [], [], _, _, _, _ => ⟨.nil, .nil, fun n => all_same_nil n⟩
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, hl, _ | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | t :: ts, a :: vs, b :: vs', hf, hl, hl', h => by
    have h0 := h 0 (shapeT t) a b rfl rfl rfl
    obtain ⟨i1, i2, i3⟩ := alike_args hO hL qa (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      (by simpa using hl) (by simpa using hl') (fun i T a b => h (i + 1) T a b)
    refine ⟨.cons h0.1 i1, .cons h0.2.1 i2, fun n => ?_⟩
    rw [all_same_cons]
    simp only [Bool.and_eq_true]
    obtain ⟨E, hD, hfl, -⟩ := flatTy_parts (hf t List.mem_cons_self)
    exact ⟨(flatIn_same hO hL hD h0.1.1 rfl hfl h0.2.1.1 qa).2 h0.2.2 n, i3 n⟩

open Classical in
/-- A closure typed at a type of functions without refinements between flat types is congruent at
every type that it is admitted at, which is of the erasure of that type. -/
theorem congruentAt_of_typed (hO : O.Sound) (hR : O.Respects) {P : Program} (hTW : O.TypingWF P)
    (hC : SortsCmp (cmpSorts P) P) (hRC : RepsClosed O P) (hL : Laws O P (Inox.Joined.LinkRep (cmpSorts P) O P))
    {ts : List Ty} {u : Ty}
    (hts : ∀ t ∈ ts, flatTyS (ctors P) (sorts P) (cmpSorts P) true t = true)
    (hu : flatTyS (ctors P) (sorts P) (cmpSorts P) true u = true)
    (he : erase (.FunctionType ts u) = .FunctionType ts u) {f : Value}
    (hf : O.has_type P (.Env [] []) f (.FunctionType ts u) = true) :
    CongruentAt (cmpSorts P) O P (Inox.Joined.LinkRep (cmpSorts P) O P) f := by
  have hA := hTW.toAnswered
  simp only [erase, Ty.FunctionType.injEq] at he
  obtain ⟨hets, heu⟩ := he
  obtain ⟨Eu, hDu, hflu, hcu⟩ := flatTy_parts hu
  intro T ts0 u0 hT hadm
  have e := admitted_erase_eq hO.toSoundRest hadm
    (Inox.Encoded.typed_admitted_fn hO hA (t := .FunctionType ts u) trivial hf)
  rw [hT] at e
  simp only [erase, hets, heu, Ty.FunctionType.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst ts0 u0
  refine ⟨cmpA_of fun t ht => by obtain ⟨_, _, _, h⟩ := flatTy_parts (hts t ht); exact h, hcu, ?_⟩
  obtain ⟨ps, b, tys, vars, rfl⟩ : ∃ ps b tys vars, f = .ClosureV ps b (.Env tys vars) := by
    have h := hf
    rw [(hA.so hO).has_type _ _ _ _ (hA.wf (q := .has_type ..) h)] at h
    cases f <;> simp at h
    next ps b e => cases e; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨pg, fht, cg, -⟩ := Inox.Encoded.typed_closure hO hA hf
  rw [hets] at pg
  intro vs vs' hl hl' hal n v hap
  obtain ⟨g1, g2, sm⟩ := alike_args hO hL O.answer hts (hl.trans (shapeA_length ts))
    (hl'.trans (shapeA_length ts)) hal
  have ty : ∀ {ws : List Value}, List.Forall₂ (fun a t =>
      Inox.Quotient.Good O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) ws ts →
      O.have_types P (.Env [] []) ws ts = true := fun h =>
    hA.detC _ _ (det_types hTW h.length_eq fun p m => hA.det hO (by
      have hm := (List.of_mem_zip m).2
      obtain ⟨E, hD, hfl, -⟩ := flatTy_parts (hts _ hm)
      have hE' : Inox.Joined.erasedBs ts = true := hets ▸ Inox.Joined.erasedBs_erase_all ts
      exact flatIn_typed hO hTW hC hRC hD (forall₂_zip h p m).1 (forall₂_zip h p m).2 rfl hfl
        (Inox.Joined.erasedBs_iff.1 hE' _ hm)))
  have hap' := Inox.Truth.fapply_sound_guarded_with hO hA hA.consistentC hap
  have cS := (hA.det hO (q := .congruent P (.ClosureV ps b (.Env tys vars))) cg).rhs hA.consistentC
  simp only [Oracle.rhsWith] at cS
  rw [decide_eq_true_iff] at cS
  simp only [env_types, pg] at cS
  have c1 := cS vs vs'
  have t1 : O.answer (.have_types P (.Env [] []) vs ts) = true := ty g1
  have t2 : O.answer (.have_types P (.Env [] []) vs' ts) = true := ty g2
  simp only [sm, t1, t2, implies_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at c1
  rcases c1 with c1 | ⟨fuel, x, y, ⟨h1, h2⟩, h3⟩
  · have := c1 n v
    simp [hap'] at this
  · cases Inox.BridgeWith.apply_ok_unique hO hap' h1
    rw [apply_with_answer'] at h2
    refine ⟨fuel, y, Inox.Joined.fapply_of_apply hO (Inox.Joined.decides hO hR hA P) h2, ?_⟩
    rw [← apply_with_answer'] at h2
    have r1 := flatIn_good hTW hO hDu hC (t := u) (by rw [heu]; exact hflu) (by rw [heu]; exact hcu)
      ((Inox.Joined.fht_with hO hA fht hA.consistentC hap').2 (ty g1))
    have r2 := flatIn_good hTW hO hDu hC (t := u) (by rw [heu]; exact hflu) (by rw [heu]; exact hcu)
      ((Inox.Joined.fht_with hO hA fht hA.consistentC h2).2 (ty g2))
    rw [heu] at r1 r2
    exact ⟨r1, r2, (flatIn_same hO hL hDu r1.1 rfl hflu r2.1 O.answer).1 h3⟩

theorem tcwl_of_get {P : Program} : ∀ (ts : List Ty) (vs : List Value), vs.length = ts.length →
    (∀ (i : Nat) t a, ts[i]? = some t → vs[i]? = some a → Inox.Joined.TCW O P t a) →
    Inox.Joined.TCWL O P ts vs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | t :: ts, v :: vs, h, hp =>
    .cons (hp 0 t v rfl rfl) (tcwl_of_get ts vs (by simpa using h) fun i t a => hp (i + 1) t a)

/-- Arguments alike at the shapes of flat types without quotients are values of `TCW` at the types,
and are the same. -/
theorem exact_args (hO : O.Sound) {P : Program} {Rep : Id → List Ty → Value → Prop} {ts : List Ty}
    (hts : ∀ t ∈ ts, flatTyS (ctors P) (sorts P) (cmpSorts P) false t = true) {vs vs' : List Value}
    (hl : vs.length = ts.length) (hl' : vs'.length = ts.length)
    (hal : ∀ (i : Nat) T a b, (shapeA ts)[i]? = some T → vs[i]? = some a → vs'[i]? = some b →
      Alike O P (fieldShapes P) Rep T a b) :
    vs = vs' ∧ Inox.Joined.TCWL O P ts vs := by
  have pt : ∀ (i : Nat) t, ts[i]? = some t → ∃ a b, vs[i]? = some a ∧ vs'[i]? = some b ∧
      Inox.Joined.TCW O P t a ∧ a = b := by
    intro i t hi
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hi
    refine ⟨vs[i], vs'[i], List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), ?_⟩
    have hab := hal i (shapeT t) vs[i] vs'[i] (by rw [shapeA_getElem?, hi]; rfl)
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
    obtain ⟨E, hD, hfl, -⟩ := flatTy_parts (hts t (List.mem_of_getElem? hi))
    exact ⟨exact_tcw hD hab.1.1 rfl hfl, exact_eq hO hD hab.1.1 rfl hfl hab.2.1.1 hab.2.2⟩
  refine ⟨List.ext_getElem? fun i => ?_, ?_⟩
  · cases hi : ts[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at hi
      rw [List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by omega)]
    | some t =>
      obtain ⟨a, b, ha, hb, -, rfl⟩ := pt i t hi
      rw [ha, hb]
  · exact tcwl_of_get ts vs hl fun i t a hi ha => by
      obtain ⟨a', b, ha', -, ht, -⟩ := pt i t hi
      rw [ha] at ha'
      cases ha'
      exact ht

/-- A function value of a type of functions whose erasure is between flat types without quotients is
congruent at every type that it is admitted at, whatever the refinements of its type: its arguments
alike at the erasure are the same. -/
theorem congruentAt_exact (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty} {ts : List Ty}
    {u : Ty} (hT : erase T = .FunctionType ts u) (hfn : Inox.Encoded.IsFn T)
    (hts : ∀ t ∈ ts, flatTyS (ctors P) (sorts P) (cmpSorts P) false t = true)
    (hu : flatTyS (ctors P) (sorts P) (cmpSorts P) false u = true) {vars : List Binding} {f : Value}
    (hf : O.has_type P (.Env [] vars) f T = true) :
    CongruentAt (cmpSorts P) O P (Inox.Joined.LinkRep (cmpSorts P) O P) f := by
  have hA := hTW.toAnswered
  have had := Inox.Encoded.typed_admitted_fn hO hA hfn hf
  obtain ⟨-, -, hcw⟩ := Inox.Joined.tcv_of_admissible hO.toSoundRest (admissible_of_admitted had)
  rw [hT] at hcw
  obtain ⟨Eu, hDu, hflu, hcu⟩ := flatTy_parts hu
  intro T' ts0 u0 hT' hadm
  have e := admitted_erase_eq hO.toSoundRest hadm had
  rw [hT', hT] at e
  simp only [Ty.FunctionType.injEq] at e
  obtain ⟨e1, e2⟩ := e
  rw [e1, e2]
  refine ⟨cmpA_of fun t ht => by obtain ⟨_, _, _, h⟩ := flatTy_parts (hts t ht); exact h, hcu, ?_⟩
  intro vs vs' hl hl' hal n v hap
  obtain ⟨rfl, hx⟩ := exact_args hO hts (hl.trans (shapeA_length _)) (hl'.trans (shapeA_length _)) hal
  refine ⟨n, v, hap, ?_⟩
  have hr := Inox.Joined.apply_tcv hO hcw hx (Inox.Truth.fapply_sound_guarded hO hA hap)
  obtain ⟨g1, g2⟩ := exact_good (Rep := Inox.Joined.LinkRep (cmpSorts P) O P) hDu _
    (Nat.lt_succ_self _) hflu hr
  exact ⟨⟨g1, g2⟩, ⟨g1, g2⟩, exact_refl hO hDu g1 rfl hflu⟩

/-- A value of a type without free variables (`closedIn`) is of it in every environment of
variables. -/
theorem has_type_vars_closedIn {P : Program} (hTW : O.TypingWF P) {v : Value} {T : Ty}
    {tys : List TypeBinding} {E E' : List Binding} {n : Nat} (hc : Inox.Joined.closedIn n [] T = true)
    (h : O.has_type P (.Env tys E) v T = true) : O.has_type P (.Env tys E') v T = true := by
  have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := P) (tys := tys) (v1 := E) (v2 := E')
    (v := v) (T := T) fun z hz => absurd (Inox.Joined.fv_closedIn n [] T hc hz) (List.not_mem_nil))
  simp only [Oracle.answer] at this
  rw [← this]; exact h

open Classical in
/-- A closure typed at a closed type of functions between flat types, whose arguments may be refined,
is congruent at every type that it is admitted at: the semantics asks of it that it takes arguments
of the erased types of its parameters that are the same to the same results (`congruent`), and its
results on these are of the erased result type (`apply_tcv`). -/
theorem congruentAt_of_refined (hO : O.Sound) (hR : O.Respects) {P : Program} (hTW : O.TypingWF P)
    (hC : SortsCmp (cmpSorts P) P) (hRC : RepsClosed O P) (hL : Laws O P (Inox.Joined.LinkRep (cmpSorts P) O P))
    {ts : List Ty} {u : Ty}
    (hts : ∀ t ∈ erase_all ts, flatTyS (ctors P) (sorts P) (cmpSorts P) true t = true)
    (hF : Inox.Joined.hasTyFieldsB P = true)
    (htv : ∀ t ∈ erase_all ts, Inox.Joined.HasTyOk (Inox.Joined.pSs P) t = true ∧
      Inox.Joined.eqCovB P t = true)
    (hu : flatTyS (ctors P) (sorts P) (cmpSorts P) false (erase u) = true)
    {n : Nat} (hcl : Inox.Joined.closedIn n [] (.FunctionType ts u) = true) {vars : List Binding}
    {f : Value} (hf : O.has_type P (.Env [] vars) f (.FunctionType ts u) = true) :
    CongruentAt (cmpSorts P) O P (Inox.Joined.LinkRep (cmpSorts P) O P) f := by
  have hA := hTW.toAnswered
  have hf0 : O.has_type P (.Env [] []) f (.FunctionType ts u) = true :=
    has_type_vars_closedIn hTW hcl hf
  have had := Inox.Encoded.typed_admitted_fn hO hA (t := .FunctionType ts u) trivial hf0
  obtain ⟨-, -, hcw⟩ := Inox.Joined.tcv_of_admissible hO.toSoundRest (admissible_of_admitted had)
  simp only [erase] at hcw
  obtain ⟨Eu, hDu, hflu, hcu⟩ := flatTy_parts hu
  intro T ts0 u0 hT hadm
  have e := admitted_erase_eq hO.toSoundRest hadm had
  rw [hT] at e
  simp only [erase, Ty.FunctionType.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst ts0 u0
  refine ⟨cmpA_of fun t ht => by obtain ⟨_, _, _, h⟩ := flatTy_parts (hts t ht); exact h, hcu, ?_⟩
  obtain ⟨ps, b, tys, cvars, rfl⟩ : ∃ ps b tys vars, f = .ClosureV ps b (.Env tys vars) := by
    have h := hf0
    rw [(hA.so hO).has_type _ _ _ _ (hA.wf (q := .has_type ..) h)] at h
    cases f <;> simp at h
    next ps b e => cases e; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨pg, -, cg, -⟩ := Inox.Encoded.typed_closure hO hA hf0
  intro vs vs' hl hl' hal n v hap
  obtain ⟨g1, g2, sm⟩ := alike_args hO hL O.answer hts (hl.trans (shapeA_length _))
    (hl'.trans (shapeA_length _)) hal
  have hE' : Inox.Joined.erasedBs (erase_all ts) = true := Inox.Joined.erasedBs_erase_all ts
  have ty1 : ∀ {ws : List Value}, List.Forall₂ (fun a t =>
      Inox.Quotient.Good O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) ws (erase_all ts) →
      ∀ p ∈ ws.zip (erase_all ts), O.has_type P (.Env [] []) p.1 p.2 = true := fun h p m => by
    have hm := (List.of_mem_zip m).2
    obtain ⟨E, hD, hfl, -⟩ := flatTy_parts (hts _ hm)
    exact flatIn_typed hO hTW hC hRC hD (forall₂_zip h p m).1 (forall₂_zip h p m).2 rfl hfl (Inox.Joined.erasedBs_iff.1 hE' _ hm)
  have ty : ∀ {ws : List Value}, List.Forall₂ (fun a t =>
      Inox.Quotient.Good O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) ws (erase_all ts) →
      O.have_types P (.Env [] []) ws (erase_all ts) = true := fun h =>
    hA.detC _ _ (det_types hTW h.length_eq fun p m => hA.det hO (ty1 h p m))
  have tw : ∀ {ws : List Value}, List.Forall₂ (fun a t =>
      Inox.Quotient.Good O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) ws (erase_all ts) →
      Inox.Joined.TCWL O P (erase_all ts) ws := fun {ws} h =>
    tcwl_of_get _ _ h.length_eq fun i t a e1 e2 => by
      have m : (a, t) ∈ ws.zip (erase_all ts) :=
        List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2 ⟨e2, e1⟩)
      have hm := (List.of_mem_zip m).2
      have he := Inox.Joined.erase_of_erasedB (Inox.Joined.erasedBs_iff.1 hE' _ hm)
      have := Inox.Joined.tcva_of_has_type_nil (A := .none O) hO hA (Inox.Joined.hasTyFieldsB_ok hF)
        (htv t hm).1 (by rw [he]; exact Inox.Joined.eqCovB_ok (htv t hm).2) (ty1 h _ m)
      rwa [he] at this
  have hap' := Inox.Truth.fapply_sound_guarded_with hO hA hA.consistentC hap
  have cS := (hA.det hO (q := .congruent P (.ClosureV ps b (.Env tys cvars))) cg).rhs hA.consistentC
  simp only [Oracle.rhsWith] at cS
  rw [decide_eq_true_iff] at cS
  simp only [env_types, pg] at cS
  have c1 := cS vs vs'
  have t1 : O.answer (.have_types P (.Env [] []) vs (erase_all ts)) = true := ty g1
  have t2 : O.answer (.have_types P (.Env [] []) vs' (erase_all ts)) = true := ty g2
  simp only [sm, t1, t2, implies_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at c1
  rcases c1 with c1 | ⟨fuel, x, y, ⟨h1, h2⟩, h3⟩
  · have := c1 n v
    simp [hap'] at this
  · cases Inox.BridgeWith.apply_ok_unique hO hap' h1
    rw [apply_with_answer'] at h2
    refine ⟨fuel, y, Inox.Joined.fapply_of_apply hO (Inox.Joined.decides hO hR hA P) h2, ?_⟩
    have a1 := Inox.Truth.fapply_sound_guarded hO hA hap
    have r1 := Inox.Joined.apply_tcv hO hcw (tw g1) a1
    have r2 := Inox.Joined.apply_tcv hO hcw (tw g2) h2
    obtain ⟨p1, q1⟩ := exact_good (Rep := Inox.Joined.LinkRep (cmpSorts P) O P) hDu _
      (Nat.lt_succ_self _) hflu r1
    obtain ⟨p2, q2⟩ := exact_good (Rep := Inox.Joined.LinkRep (cmpSorts P) O P) hDu _
      (Nat.lt_succ_self _) hflu r2
    exact ⟨⟨p1, q1⟩, ⟨p2, q2⟩, (flatIn_same hO hL hDu p1 rfl hflu p2 O.answer).1 h3⟩

end Closures

/-! ## The values of the variables -/

/-- A value that holds no function holds no function value. -/
theorem noFn_not_holds {v f : Value} (h : Holds v f) : NoFn v → False := by
  induction h with
  | fn => intro h; cases h with | scalar h => simp [Equivalent.scalar] at h
  | tuple hm _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | tup h => exact ih (h _ hm)
  | adt hm _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | adt h => exact ih (h _ hm)
  | entry hm _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | map _ h _ => exact ih (h _ _ hm)
  | default _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | map _ _ h => exact ih h

/-- The types of the variables whose values are known to be congruent, of the constructors, the
sorts and the compared sorts of a program: types of functions without refinements between flat
types; types of functions whose erasure is between flat types without quotients; and types of data
that the program compares, whose values hold no function. -/
def congruentTyS (cs : List Constructor) (ss : List ADTSort) (C : Bool → Id → Bool) (R : Ty → Bool) (T : Ty) :
    Bool :=
  match T with
  | .FunctionType ts u =>
    (tyBeq (erase T) T && ts.all (flatTyS cs ss C true) && flatTyS cs ss C true u) ||
      ((erase_all ts).all (flatTyS cs ss C false) && flatTyS cs ss C false (erase u)) ||
      (R T && (erase_all ts).all (flatTyS cs ss C true) && flatTyS cs ss C false (erase u))
  | _ => cmpT C true (erase T)

/-- The function types whose values `congruentAt_of_refined` takes: closed, and whose erased
parameter types the semantics types as type-checked closures (`tcva_of_has_type_nil`). -/
def refinedFnB (P : Program) (T : Ty) : Bool :=
  match T with
  | .FunctionType ts _ => Inox.Joined.closedIn 100 [] T && Inox.Joined.hasTyFieldsB P &&
      (erase_all ts).all fun t => Inox.Joined.HasTyOk (Inox.Joined.pSs P) t && Inox.Joined.eqCovB P t
  | _ => false

/-- `congruentTyS` of the program. -/
def congruentTyB (P : Program) : Ty → Bool := congruentTyS (ctors P) (sorts P) (cmpSorts P) (refinedFnB P)

/-- `congruentTyB` of each type, in a program whose sorts are compared as `cmpSorts` says. -/
def congruentTysB (P : Program) (Ts : List Ty) : Bool :=
  Inox.Joined.cmpSortsB P && Ts.all (congruentTyB P)

/-- `congruentTysB` depends only on the constructors and the sorts of the program. -/
theorem congruentTysB_congr {P P' : Program} (hc : ctors P = ctors P') (hs : sorts P = sorts P')
    (hf : Inox.Joined.progFuns P = Inox.Joined.progFuns P') (Ts : List Ty) :
    congruentTysB P Ts = congruentTysB P' Ts := by
  have hr : refinedFnB P = refinedFnB P' := by
    funext T
    obtain ⟨fs, cs, ss, is, fe, ft⟩ := P; obtain ⟨fs', cs', ss', is', fe', ft'⟩ := P'
    simp only [ctors, sorts, Inox.Joined.progFuns] at hc hs hf; subst hc hs hf
    have e : ∀ T, Inox.Joined.eqCovB (.Program fs cs ss is fe ft) T =
        Inox.Joined.eqCovB (.Program fs cs ss is' fe' ft') T := fun T =>
      (Inox.Joined.eqCovB_program (.Program fs cs ss is fe ft) [] fe ft T).symm.trans
        (Inox.Joined.eqCovB_program (.Program fs cs ss is' fe' ft') [] fe ft T)
    cases T <;> simp only [refinedFnB, e]
    rfl
  have he : sort_equality P = sort_equality P' := by
    obtain ⟨_, _, _, _, _, _⟩ := P; obtain ⟨_, _, _, _, _, _⟩ := P'
    simp only [ctors, sorts] at hc hs; subst hc hs; rfl
  have hd : cmpDecls P = cmpDecls P' := by
    have h1 : allCtors P = allCtors P' := by
      obtain ⟨_, _, _, _, _, _⟩ := P; obtain ⟨_, _, _, _, _, _⟩ := P'
      simp only [ctors, sorts] at hc hs; subst hc hs; rfl
    have h : ∀ E b n S, cmpRound P E b n S = cmpRound P' E b n S := by
      intro E b n
      induction n with
      | zero => intro S; rfl
      | succ n ih => intro S; simp only [cmpRound, h1, he, hc, ih]
    simp only [cmpDecls, sortNames, hs, h]
  have hb : Inox.Joined.cmpSortsB P = Inox.Joined.cmpSortsB P' := by
    simp only [Inox.Joined.cmpSortsB, hd, Decls.ctorOk, hc, he]
  simp only [congruentTysB, congruentTyB, hb, hc, hs, hr, cmpSorts_congr hc hs]

theorem congruentTyB_cases {P : Program} {T : Ty} (h : congruentTyB P T = true) :
    (∃ ts u, T = .FunctionType ts u ∧ erase T = T ∧
      (∀ t ∈ ts, flatTyS (ctors P) (sorts P) (cmpSorts P) true t = true) ∧
      flatTyS (ctors P) (sorts P) (cmpSorts P) true u = true) ∨
    (∃ ts u, T = .FunctionType ts u ∧
      (∀ t ∈ erase_all ts, flatTyS (ctors P) (sorts P) (cmpSorts P) false t = true) ∧
      flatTyS (ctors P) (sorts P) (cmpSorts P) false (erase u) = true) ∨
    (∃ ts u, T = .FunctionType ts u ∧ Inox.Joined.closedIn 100 [] T = true ∧
      Inox.Joined.hasTyFieldsB P = true ∧
      (∀ t ∈ erase_all ts, Inox.Joined.HasTyOk (Inox.Joined.pSs P) t = true ∧
        Inox.Joined.eqCovB P t = true) ∧
      (∀ t ∈ erase_all ts, flatTyS (ctors P) (sorts P) (cmpSorts P) true t = true) ∧
      flatTyS (ctors P) (sorts P) (cmpSorts P) false (erase u) = true) ∨
    cmpT (cmpSorts P) true (erase T) = true := by
  cases T
  case FunctionType ts u =>
    simp only [congruentTyB, congruentTyS, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with (h | h) | h
    · exact .inl ⟨ts, u, rfl, tyBeq_eq _ _ h.1.1, h.1.2, h.2⟩
    · exact .inr (.inl ⟨ts, u, rfl, h.1, h.2⟩)
    · simp only [refinedFnB, Bool.and_eq_true, List.all_eq_true] at h
      exact .inr (.inr (.inl ⟨ts, u, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩))
  all_goals exact .inr (.inr (.inr h))

/-- The function values that a value of a type of `congruentTyB` holds are congruent. -/
theorem congruent_of_typed (hO : O.Sound) (hR : O.Respects) {P : Program} (hTW : O.TypingWF P)
    (hC : SortsCmp (cmpSorts P) P) (hRC : RepsClosed O P) (hL : Laws O P (Inox.Joined.LinkRep (cmpSorts P) O P))
    {T : Ty} (hT : congruentTyB P T = true)
    {vars : List Binding} {v : Value} (hv : O.has_type P (.Env [] vars) v T = true) :
    Within (CongruentAt (cmpSorts P) O P (Inox.Joined.LinkRep (cmpSorts P) O P)) v := by
  have hA := hTW.toAnswered
  intro g hg
  have self : ∀ {ts : List Ty} {u : Ty} {vars' : List Binding},
      O.has_type P (.Env [] vars') v (.FunctionType ts u) = true → g = v := by
    intro ts u vars' h
    rw [(hA.so hO).has_type _ _ _ _ (hA.wf (q := .has_type ..) h)] at h
    cases hg <;> simp at h
    rfl
  rcases congruentTyB_cases hT with ⟨ts, u, rfl, he, hts, hu⟩ | ⟨ts, u, rfl, hts, hu⟩ |
      ⟨ts, u, rfl, hcl, hF, htv, hts, hu⟩ | hc
  · have hv0 := (Inox.Encoded.has_type_vars hO hA he P vars [] v).symm.trans hv
    cases self hv0
    exact congruentAt_of_typed hO hR hTW hC hRC hL hts hu he hv0
  · cases self hv
    exact congruentAt_exact hO hTW (T := .FunctionType ts u) rfl trivial hts hu hv
  · cases self hv
    exact congruentAt_of_refined hO hR hTW hC hRC hL hts hF htv hu hcl hv
  · have hE := hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) hv
    rw [show env_types (.Env [] vars) = [] from rfl, Inox.QEquiv.resolveT_nil] at hE
    exact (noFn_not_holds hg (noFn_hasE (W := dataSort (cmpSorts P))
      (fun s θ c k fs hs hk ts hf => dataSort_fields hC s θ c k fs hs hk ts hf) hE
      (detB_cmp (simple_erase T) hc))).elim

/-! ## Representations of a type of the empty environment -/

/-- Constructors of the same equality are the same constructor. -/
def eqCtorsB (P : Program) : Bool :=
  (ctors P).all fun k => (ctors P).all fun k' =>
    match sort_equality P (ctorId k), sort_equality P (ctorId k') with
    | some f, some f' => f != f' || ctorId k == ctorId k'
    | _, _ => true

theorem sort_equality_ctor {P : Program} {c f : Id} (h : sort_equality P c = some f) :
    ∃ k ∈ ctors P, ctorId k = c := by
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [sort_equality] at h
  split at h
  · next k s fs' hk => exact ⟨_, (lookup_ctor_spec hk).1, (lookup_ctor_spec hk).2⟩
  · cases h

theorem eqCtors_eq {P : Program} (h : eqCtorsB P = true) {c c' f : Id} (hc : sort_equality P c = some f)
    (hc' : sort_equality P c' = some f) : c = c' := by
  obtain ⟨k, hk, rfl⟩ := sort_equality_ctor hc
  obtain ⟨k', hk', rfl⟩ := sort_equality_ctor hc'
  have := List.all_eq_true.1 (List.all_eq_true.1 h k hk) k' hk'
  simp only [hc, hc', bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this

/-- The representations of `LinkRep` make values of the quotients in the empty environment, in a
program whose quotients are of data whose values are typed whatever is assumed, and whose equalities
are each that of one constructor. -/
theorem repsClosed_of (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hP : DataProgram (cmpSorts P) O P) (hC : SortsCmp (cmpSorts P) P)
    (hI : InvDet O P (dataSort (cmpSorts P))) (hU : eqCtorsB P = true) : RepsClosed O P := by
  intro c s f tps x hs he hr
  obtain ⟨c', env, s', args, he', ht, e, hd⟩ := typedRep_det hTW hO hP.quot hr
  cases eqCtors_eq hU he' he
  have h1 := closed_type hTW hO (hP.sorts hC) hI ht (e ▸ hd)
  rw [e] at h1
  have h2 : O.has_type P (.Env [] []) (.ADTV c tps [x]) (.ADTType s' tps) = true := hTW.detC _ _ h1
  have hE := hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h2
  rw [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil, erase] at hE
  generalize erase_all tps = t2 at hE
  cases hE with
  | adt hs' => rw [hs] at hs'; cases hs'; exact h2
  | prim h => simp [prim_has_type] at h

/-- **The values of a solution are congruent**, where the variables are of types of `congruentTysB` and the
representations of the quotients make values of their types on which the equalities are equivalences
(`RepsOk`). -/
theorem congruentValues_of_solution (hO : O.Sound) (hR : O.Respects) {R : Inox.Joined.InputRead}
    (hTW : O.TypingWF R.program) (hck : congruentTysB R.program (R.vars.map fun p => R.tyOf p.1 p.2) = true)
    (hRC : RepsOk O R.program) {vs : List Value} (hs : Inox.Joined.InputSolution O R vs) :
    Inox.Joined.InputRead.CongruentValues O R vs := by
  unfold Inox.Joined.InputRead.CongruentValues
  simp only [congruentTysB, Bool.and_eq_true, List.all_eq_true] at hck
  have hC := Inox.Joined.sortsCmp_cmpSorts hck.1
  intro _ v hv g hg _
  obtain ⟨T, hT, hvT⟩ := forall₂_mem_left hs.1 v hv
  have hty : O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true := by
    rcases hvT with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h
  have h := congruent_of_typed hO hR hTW hC hRC.closed hRC.laws (hck.2 T hT) hty g hg
  exact ⟨h.args, fun _ => h⟩

/-! ## The interpretations of uninterpreted functions -/

section
open Inox.Joined (InputRead interpTy interpClo interpClosure interpParams param_ids_interpParams)

/-- The uninterpreted functions of `InputRead.uintSig` that the input calls are of types whose values are known
to be congruent. -/
def uintsCongruentB (R : InputRead) : Bool :=
  let Ts := (R.unintCalls.filter fun p => (R.uintSig p.1 p.2).isSome).map fun p => interpTy R p.1 p.2
  congruentTysB R.program Ts && Ts.all Inox.Joined.isArrow

theorem uintsCongruentB_interps (R : InputRead) (is : List Interpretation) :
    uintsCongruentB { R with interps := is } = uintsCongruentB R := by
  unfold uintsCongruentB
  rw [InputRead.uintSig_interps]
  dsimp only
  exact congrArg (· && _) (congruentTysB_congr (P := InputRead.program { R with interps := is }) (P' := R.program) rfl rfl rfl _)

/-- A closure over no variable applies the same whatever the types of its parameters are. -/
theorem fapply_params {O : Oracle} {P : Program} {ps qs : List Param} {b : Expr} {e : Env}
    (h : param_ids ps = param_ids qs) (n : Int) (vs : List Value) :
    fapply noGraph O P n (.ClosureV ps b e) vs =
      fapply noGraph O P n (.ClosureV qs b e) vs := by
  obtain ⟨tys, vars⟩ := e
  rw [fapplyA_closure, fapplyA_closure, h]

/-- **The interpretations of the uninterpreted functions are congruent**, where these are of types of
`congruentTysB` and the representations of the quotients are as in `congruentValues_of_solution`. -/
theorem uints_congruent (hO : O.Sound) (hR : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    (hck : uintsCongruentB R = true) (hRC : RepsOk O R.program) {ok : Id → Prop} (hit : R.InterpsTypedAt O ok)
    {f : Id} {θ ts : List Ty} {u : Ty} {i : Interpretation} (hs : R.uintSig f θ = some (ts, u))
    (hi : lookup_interpretation R.interps f θ = .Ok i) :
    CongruentFn O R.program (Inox.Joined.LinkRep (cmpSorts R.program) O R.program) (shapeA ts) (shapeT u)
      (interpClo i) := by
  simp only [uintsCongruentB, congruentTysB, Bool.and_eq_true, List.all_eq_true] at hck
  obtain ⟨-, hm, -, hln, he, -⟩ := InputRead.uintSig_spec hs
  obtain ⟨hck, har⟩ := hck
  have hTm : interpTy R f θ ∈ (R.unintCalls.filter fun p => (R.uintSig p.1 p.2).isSome).map fun p =>
      interpTy R p.1 p.2 := List.mem_map.mpr ⟨(f, θ), List.mem_filter.mpr ⟨hm, by simp [hs]⟩, rfl⟩
  have hT := hck.2 (interpTy R f θ) hTm
  replace har : Inox.Joined.isArrow (interpTy R f θ) = true := har _ hTm
  obtain ⟨tps, T, hf⟩ : ∃ tps T, R.unintTys.find? (·.1 == f) = some (f, tps, T) := by
    cases h : R.unintTys.find? (·.1 == f) with
    | none => simp [interpTy, InputRead.unintTy, InputRead.unintTparams, h, Inox.Joined.tyAt_nil, erase] at he
    | some p =>
      obtain ⟨g, tps, T⟩ := p
      have : g = f := by simpa using List.find?_some h
      subst this; exact ⟨tps, T, rfl⟩
  have e1 : R.unintTparams f = tps := by simp [InputRead.unintTparams, hf]
  have e2 : R.unintTy f = T := by simp [InputRead.unintTy, hf]
  obtain ⟨hmi, ps, pts, r, b, rfl⟩ := Inox.Joined.lookup_interpretation_mem hi
  have hty := (hit.2.2 f tps T (List.mem_of_find?_eq_some hf) θ ps pts r b hmi (e1 ▸ hln)).2.1
  rw [show Inox.Joined.tyAt (tps.zip θ) T = interpTy R f θ by rw [interpTy, e1, e2]] at hty
  have hcg := congruent_of_typed hO hR hTW (Inox.Joined.sortsCmp_cmpSorts hck.1) hRC.closed hRC.laws hT hty
    _ (.fn _ _ _)
  have had : admitted O R.program (interpTy R f θ) (interpClosure (interpTy R f θ) ps b) = true := by
    refine Inox.Encoded.typed_admitted_fn hO hTW.toAnswered ?_ hty
    revert har
    cases interpTy R f θ <;> simp [Inox.Joined.isArrow, Inox.Encoded.IsFn]
  have h := (hcg _ _ _ he had).2.2
  intro vs vs' h1 h2 h3 n v hv
  have hp : ∀ m ws, fapply noGraph O R.program m
      (interpClo (.Interpretation f θ ps pts r b)) ws =
        fapply noGraph O R.program m (interpClosure (interpTy R f θ) ps b) ws := fun m ws =>
    fapply_params (by rw [param_ids_interpParams, param_ids_interpParams]) m ws
  rw [hp] at hv
  obtain ⟨m, w, hw, ha⟩ := h vs vs' h1 h2 h3 n v hv
  exact ⟨m, w, (hp m vs').trans hw, ha⟩

end

end Inox.BagInput
