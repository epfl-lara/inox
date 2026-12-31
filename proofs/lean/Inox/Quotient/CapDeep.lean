/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.CapSame
import all Inox.Semantics

@[expose] public section


/-!
# Equal tuples and constructions capture the same members

A closure captures a tuple or a construction with the members of the classes of the sets, the bags and the values
of quotients that it holds (`capDeep`). Two of one type of `capTyB` that the program finds equal give one
(`capDeep_eq`), which has the type (`capDeep_typed`): they hold equal values at the same places. The types of
`capTyB` are those of scalars, those whose values the members are chosen for (`leaf`), tuples, and instances of
sorts without invariants and refinements, whose values aren't representations of quotients (`capInst`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA)
open Inox.QEquiv (erase_all_length' param_types_length)

/-- Whether the declared type `t` of a field may be the type `T`, by the kind of the types and by their sorts. -/
def headT : Ty → Ty → Bool
  | .TypeParameter _, _ | .RefinementType _ _ _, _ | .SigmaType _ _, _ => true
  | .TupleType _, .TupleType _ => true
  | .ADTType s _, .ADTType s' _ => some s' == some s
  | _, _ => false

/-- Whether values of the type `T`, one of tuples or of a sort, may be representations of a quotient (`mayRep`). -/
def mayRepT (P : Program) (T : Ty) : Bool :=
  (ctors P).any fun | .Constructor c _ fs => (sort_equality P c).isSome && (param_types fs).any (headT · T)

theorem mayRep_tupleT {P : Program} (ts : List Ty) (vs : List Value) :
    mayRep P (.TupleV vs) = mayRepT P (.TupleType ts) := by
  have h : (fun t => headOf P t (.TupleV vs)) = fun t => headT t (.TupleType ts) := funext fun t => by
    cases t <;> rfl
  simp only [mayRep, mayRepT, h]

theorem mayRep_adtT {P : Program} {c s : Id} (hc : ctorSort P c = some s) (θ θ' : List Ty) (vs : List Value) :
    mayRep P (.ADTV c θ vs) = mayRepT P (.ADTType s θ') := by
  have h : (fun t => headOf P t (.ADTV c θ vs)) = fun t => headT t (.ADTType s θ') := funext fun t => by
    cases t <;> simp only [headOf, headT, hc]
  simp only [mayRep, mayRepT, h]

mutual
/-- The type is one of scalars, one of `leaf`, a tuple of such types, or an instance of `W`. -/
def capTyB (P : Program) (leaf : Ty → Bool) (W : List (Id × List Ty)) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType ts => !mayRepT P (.TupleType ts) && capTysB P leaf W ts
  | .ADTType s θ => (allCtors P s fun c => (sort_equality P c).isSome) && leaf (.ADTType s θ) || inList W s θ
  | .SetType t => leaf (.SetType t)
  | .BagType t => leaf (.BagType t)
  | _ => false
/-- `capTyB` of each type. -/
def capTysB (P : Program) (leaf : Ty → Bool) (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => capTyB P leaf W t && capTysB P leaf W ts
end

/-- The instance `p` is one of a sort without an equality of its own and without an invariant, whose values
aren't representations of quotients, and its constructors have fields of types of `capTyB` and of `det` without
refinements. -/
def capInst (P : Program) (leaf det : Ty → Bool) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  simpleA p.2 && !mayRepT P (.ADTType p.1 p.2) && allCtors P p.1 fun c => (sort_equality P c).isNone && noInvCtor P c &&
    (match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ _ fs) => simpleA (param_types fs)
      | _ => false) &&
    match fieldTysB P c p.2 with
      | some ts => capTysB P leaf W ts && ts.all det
      | none => false

theorem capTysB_mem {P : Program} {leaf : Ty → Bool} {W : List (Id × List Ty)} : ∀ {ts : List Ty},
    capTysB P leaf W ts = true → ∀ t ∈ ts, capTyB P leaf W t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [capTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact capTysB_mem h.2 t ht

section
variable {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {leaf det : Ty → Bool}
  {W : List (Id × List Ty)} (hW : W.all (capInst P leaf det W) = true)

/-- The types of the values that an instance of `capInst` holds. -/
theorem capInst_ctor (hW : W.all (capInst P leaf det W) = true) {s c : Id} {θ : List Ty} (h : inList W s θ = true)
    (hc : ctorSort P c = some s) :
    sort_equality P c = none ∧ noInvCtor P c = true ∧ mayRepT P (.ADTType s θ) = false ∧ simpleA θ = true ∧
      (∀ k s' fs, lookup_ctor (ctors P) c = .Ok (.Constructor k s' fs) → simpleA (param_types fs) = true) ∧
      ∀ ts, fieldTys P c θ = some ts → capTysB P leaf W ts = true ∧ ∀ t ∈ ts, det t = true := by
  have h := List.all_eq_true.1 hW _ (inList_mem h)
  simp only [capInst, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := allCtors_ok h3 hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h3
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h3
  refine ⟨h3, h4, h2, h1, fun k s' fs hk => by simpa only [hk] using h5, fun ts hts => ?_⟩
  rw [fieldTysB_eq, hts] at h6
  simpa only [Bool.and_eq_true, List.all_eq_true] using h6

include hT hO hW in
/-- The members that closures capture in place of the values that a value of a type of `capTyB` holds make one of the
type, where those of `leaf` do. -/
theorem capDeep_typed {r : Value → Value} (hdet : ∀ T v, det T = true → TyV O P T v →
      O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true)
    (hr : ∀ T v, leaf T = true → TyV O P T v → TyV O P T (r v)) :
    ∀ (n : Nat) {T : Ty} {v : Value}, sizeOf v < n → capTyB P leaf W T = true → TyV O P T v →
      TyV O P T (capDeep P r v) := by
  intro n
  induction n with
  | zero => intro T v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro T v hn hc hv
  have key : ∀ {xs : List Value} {ts : List Ty}, (∀ x ∈ xs, sizeOf x < n) → capTysB P leaf W ts = true →
      xs.length = ts.length → (∀ p ∈ xs.zip ts, TyV O P p.2 p.1) →
        ∀ p ∈ (capDeeps P r xs).zip ts, TyV O P p.2 p.1 := by
    intro xs
    induction xs with
    | nil => intro ts _ _ _ _ p h; simp [capDeeps] at h
    | cons x xs ihx =>
      intro ts h1 h2 h3 h4
      cases ts with
      | nil => simp at h3
      | cons t ts =>
      simp only [capTysB, Bool.and_eq_true] at h2
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ih (h1 x (.head _)) h2.1 (h4 (x, t) (.head _))
      · exact ihx (ts := ts) (fun y hy => h1 y (.tail _ hy)) h2.2 (by simpa using h3) (fun p hp => h4 p (.tail _ hp)) p hp
  have hlen : ∀ xs, (capDeeps P r xs).length = xs.length := fun xs => by rw [capDeeps_eq, List.length_map]
  obtain ⟨h1, h2⟩ := id hv
  cases T with
  | TupleType ts =>
    simp only [capTyB, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | @tuple _ xs hl h1 =>
    cases h2 with
    | flat h => cases h
    | tuple h2 =>
    have a := key (xs := xs) (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp only [Value.TupleV.sizeOf_spec] at hn; omega)
      hc.2 hl fun p hp => ⟨h1 p hp, h2 p hp⟩
    simp only [capDeep, mayRep_tupleT ts, hc.1, Bool.false_eq_true, ite_false]
    exact ⟨.tuple (by rw [hlen, hl]) fun p hp => (a p hp).1, .tuple fun p hp => (a p hp).2⟩
  | SetType t =>
    simp only [capTyB] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | set => simpa only [capDeep] using hr _ _ hc hv
  | BagType t =>
    simp only [capTyB] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | bag => simpa only [capDeep] using hr _ _ hc hv
  | ADTType s θ =>
    simp only [capTyB, Bool.or_eq_true, Bool.and_eq_true] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | @adt _ c _ ts xs hs hts hl h1 ht =>
    rcases hc with ⟨hq, hlf⟩ | hc
    · simp only [capDeep, allCtors_ok hq hs, ite_true]; exact hr _ _ hlf hv
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := capInst_ctor hW hc hs
    obtain ⟨c6, c7⟩ := c6 _ hts
    obtain ⟨env, args, ht⟩ := ht
    have hst := stored_fields_of_type hT hO ht hts
    have a := key (xs := xs) (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp only [Value.ADTV.sizeOf_spec] at hn; omega)
      c6 hl fun p hp => ⟨h1 p hp, hst p hp⟩
    simp only [capDeep, c1, Option.isSome_none, Bool.false_eq_true, ite_false, c2, mayRep_adtT hs θ θ, c3, Bool.not_false,
      Bool.and_self, ite_true]
    refine ⟨.adt hs hts (by rw [hlen, hl]) (fun p hp => (a p hp).1) ⟨.Env [] [], θ, ?_⟩, .flat rfl⟩
    obtain ⟨k, fs, hk⟩ := ctorSort_ok hs
    have hsl := c2
    simp only [noInvCtor, hk] at hsl
    split at hsl
    swap
    · cases hsl
    next m ys inv eq hsl' =>
    obtain rfl : inv = none := Option.isNone_iff_eq_none.1 hsl
    have hts' : erase_all (resolveA (bind_types ys θ []) (param_types fs)) = ts := by
      have := hts
      cases P
      simp only [ctors] at hk
      simp only [sorts] at hsl'
      simpa only [fieldTys, hk, hsl', Option.some.injEq] using this
    refine hT.detC _ _ (adt_closed hT hO hk hsl' c4 (params_closed hT c4 (c5 _ _ _ hk) ?_ fun p hp => ?_) (by simp))
    · simp only [hlen, hl, ← hts', erase_all_length', resolveA_length, param_types_length]
    · rw [hts'] at hp
      exact hdet _ _ (c7 _ (List.of_mem_zip (a := p.1) hp).2) (a p hp)
  | _ =>
    first
    | (simp only [capTyB, Bool.false_eq_true] at hc; done)
    | (have : capDeep P r v = v := by
        cases h1 <;> first
          | simp only [capDeep]
          | (next h => cases v <;> first | (simp only [capDeep]; done) | simp [prim_has_type] at h)
       rw [this]; exact hv)

variable {Rep : Id → List Ty → Value → Prop} {E : Bool → Id → Bool}

include hT hO hW in
/-- **Equal values of one type of `capTyB` hold values of the same classes**: a closure captures one value in place of
them. -/
theorem capDeep_eq {r : Value → Value}
    (hg : ∀ {T : Ty} {v : Value}, TyV O P T v → cmpT E false T = true → Good O P (fieldShapes P) Rep (shapeT T) v)
    (hr : ∀ T v w, leaf T = true → TyV O P T v → TyV O P T w → Veq O P v w true → r v = r w) :
    ∀ (n : Nat) {T : Ty} {v w : Value}, sizeOf v < n → capTyB P leaf W T = true → TyV O P T v → TyV O P T w →
      Veq O P v w true → capDeep P r v = capDeep P r w := by
  intro n
  induction n with
  | zero => intro T v w h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro T v w hn hc hv hw he
  have key : ∀ {xs ys : List Value} {ts : List Ty}, (∀ x ∈ xs, sizeOf x < n) → capTysB P leaf W ts = true →
      xs.length = ts.length → ys.length = ts.length → (∀ p ∈ xs.zip ts, TyV O P p.2 p.1) →
      (∀ p ∈ ys.zip ts, TyV O P p.2 p.1) → (∀ p ∈ xs.zip ys, Veq O P p.1 p.2 true) →
        capDeeps P r xs = capDeeps P r ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys ts _ _ h1 h2 _ _ _
      cases ys with
      | nil => rfl
      | cons => simp at h1 h2; omega
    | cons x xs ihx =>
      intro ys ts h1 h2 h3 h3' h4 h4' h5
      cases ts with
      | nil => simp at h3
      | cons t ts =>
      cases ys with
      | nil => simp at h3'
      | cons y ys =>
      simp only [capTysB, Bool.and_eq_true] at h2
      simp only [capDeeps, List.cons.injEq]
      exact ⟨ih (h1 x (.head _)) h2.1 (h4 (x, t) (.head _)) (h4' (y, t) (.head _)) (h5 (x, y) (.head _)),
        ihx (ts := ts) (fun y hy => h1 y (.tail _ hy)) h2.2 (by simpa using h3) (by simpa using h3')
          (fun p hp => h4 p (.tail _ hp)) (fun p hp => h4' p (.tail _ hp)) fun p hp => h5 p (.tail _ hp)⟩
  have base : ∀ k, shapeT T = .base k → cmpT E false T = true → capDeep P r v = capDeep P r w := fun k hk hc => by
    have gv := (hg hv hc).1
    have gw := (hg hw hc).1
    rw [hk] at gv gw
    cases gv with | base hv1 _ =>
    cases gw with | base hw1 _ =>
    obtain ⟨m, hm⟩ := he.at
    rw [ve_base hO.toSoundRest hv1 hw1] at hm
    simp only [Result.Ok.injEq, decide_eq_true_eq] at hm
    rw [hm]
  obtain ⟨h1, h2⟩ := id hv
  obtain ⟨h1', h2'⟩ := id hw
  cases T with
  | TupleType ts =>
    simp only [capTyB, Bool.and_eq_true, Bool.not_eq_true'] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | @tuple _ xs hl h1 =>
    cases h1' with
    | prim h => cases w <;> simp [prim_has_type] at h
    | @tuple _ ys hl' h1' =>
    cases h2 with
    | flat h => cases h
    | tuple h2 =>
    cases h2' with
    | flat h => cases h
    | tuple h2' =>
    obtain ⟨m, he⟩ := he.at
    rw [ve_tuple hO.toSoundRest] at he
    simp only [capDeep, mayRep_tupleT ts, hc.1, Bool.false_eq_true, ite_false]
    exact congrArg _ (key (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp only [Value.TupleV.sizeOf_spec] at hn; omega)
      hc.2 hl hl' (fun p hp => ⟨h1 p hp, h2 p hp⟩) (fun p hp => ⟨h1' p hp, h2' p hp⟩) (veq_tuple_at hO ⟨m, he⟩).2)
  | SetType t =>
    simp only [capTyB] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | set =>
    cases h1' with
    | prim h => cases w <;> simp [prim_has_type] at h
    | set => simpa only [capDeep] using hr _ _ _ hc hv hw he
  | BagType t =>
    simp only [capTyB] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | bag =>
    cases h1' with
    | prim h => cases w <;> simp [prim_has_type] at h
    | bag => simpa only [capDeep] using hr _ _ _ hc hv hw he
  | ADTType s θ =>
    simp only [capTyB, Bool.or_eq_true, Bool.and_eq_true] at hc
    cases h1 with
    | prim h => cases v <;> simp [prim_has_type] at h
    | @adt _ c _ ts xs hs hts hl h1 ht =>
    cases h1' with
    | prim h => cases w <;> simp [prim_has_type] at h
    | @adt _ d _ ts' ys hs' hts' hl' h1' ht' =>
    rcases hc with ⟨hq, hlf⟩ | hc
    · simp only [capDeep, allCtors_ok hq hs, allCtors_ok hq hs', ite_true]; exact hr _ _ _ hlf hv hw he
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := capInst_ctor hW hc hs
    obtain ⟨m, he'⟩ := he.at
    rw [ve_adt_none hO.toSoundRest c1] at he'
    split at he'
    swap
    · cases he'
    next hcd =>
    subst hcd
    rw [hts] at hts'; cases hts'
    obtain ⟨env, args, ht⟩ := ht
    obtain ⟨env', args', ht'⟩ := ht'
    have hst := stored_fields_of_type hT hO ht hts
    have hst' := stored_fields_of_type hT hO ht' hts
    simp only [capDeep, c1, Option.isSome_none, Bool.false_eq_true, ite_false, c2, mayRep_adtT hs θ θ, c3, Bool.not_false,
      Bool.and_self, ite_true]
    exact congrArg _ (key (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp only [Value.ADTV.sizeOf_spec] at hn; omega)
      (c6 _ hts).1 hl hl' (fun p hp => ⟨h1 p hp, hst p hp⟩) (fun p hp => ⟨h1' p hp, hst' p hp⟩) (veq_tuple_at hO ⟨m, he'⟩).2)
  | _ => first | (simp only [capTyB, Bool.false_eq_true] at hc; done) | exact base _ rfl rfl

end

/-! ## The types of the values that are captured by their members -/

/-- Whether values of the type may hold values of quotients, or bags, looking `n` deep. -/
def holdsB (P : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => match T with
    | .ADTType s θ => (ctors P).any fun k => ctorSort P (ctorId k) == some s &&
        ((sort_equality P (ctorId k)).isSome || (fieldTysB P (ctorId k) θ).any (·.any (holdsB P n)))
    | .TupleType ts => ts.any (holdsB P n)
    | .SetType t => holdsB P n t
    | .BagType _ => true
    | .MapType t u => holdsB P n t || holdsB P n u
    | _ => false

theorem holdsB_ok {P : Program} : ∀ {n : Nat} {T : Ty}, holdsB P n T = true → HoldsQ P T
  | n + 1, T, h => by
    unfold holdsB at h
    split at h
    · obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Option.any_eq_true, List.any_eq_true] at h
      obtain ⟨hs, h | ⟨ts, hts, t, ht, h⟩⟩ := h
      · exact .quot hs h
      · exact .field hs (by rw [← fieldTysB_eq]; exact hts) ht (holdsB_ok h)
    · obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
      exact .tuple ht (holdsB_ok h)
    · exact .set (holdsB_ok h)
    · exact .bag
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exact .key (holdsB_ok h)
      · exact .val (holdsB_ok h)
    · cases h

mutual
/-- The values of the type are of `isCap`: closures capture the members of the classes of what they hold. -/
def capFlagT (P : Program) : Ty → Bool
  | .SetType E => !scalarT E
  | .BagType _ => true
  | .ADTType s θ => (allCtors P s fun c => (sort_equality P c).isSome) ||
      (allCtors P s fun c => noInvCtor P c) && holdsB P 6 (.ADTType s θ)
  | .TupleType ts => capFlagTs P ts
  | _ => false
/-- `capFlagT` of some type. -/
def capFlagTs (P : Program) : List Ty → Bool
  | [] => false
  | t :: ts => capFlagT P t || capFlagTs P ts
end

mutual
theorem isCap_of_flag {O : Oracle} {P : Program} : ∀ {T : Ty}, capFlagT P T = true → ∀ {w : Value}, HasE O P T w →
    isCap P w = true
  | .SetType E, h, w, hw => by
    simp only [capFlagT] at h
    cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | set hb _ _ => simpa only [isCap, hb] using h
  | .BagType E, _, w, hw => by
    cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | bag => simp only [isCap]
  | .ADTType s θ, h, w, hw => by
    simp only [capFlagT, Bool.or_eq_true, Bool.and_eq_true] at h
    cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | adt hs _ _ _ _ =>
      simp only [isCap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact h.imp (allCtors_ok · hs) fun h => ⟨allCtors_ok h.1 hs, _, hs, holdsB_ok h.2⟩
  | .TupleType ts, h, w, hw => by
    simp only [capFlagT] at h
    cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | tuple hl hw => simp only [isCap]; exact isCaps_of_flag h hl hw
theorem isCaps_of_flag {O : Oracle} {P : Program} : ∀ {ts : List Ty}, capFlagTs P ts = true → ∀ {ws : List Value},
    ws.length = ts.length → (∀ p ∈ ws.zip ts, HasE O P p.2 p.1) → isCaps P ws = true
  | t :: ts, h, [], hl, _ => by simp at hl
  | t :: ts, h, w :: ws, hl, hw => by
    simp only [capFlagTs, isCaps, Bool.or_eq_true] at h ⊢
    exact h.imp (fun h => isCap_of_flag h (hw (w, t) (.head _)))
      fun h => isCaps_of_flag h (by simpa using hl) fun p hp => hw p (.tail _ hp)
end

mutual
/-- The instances of the sorts, but for quotients, of the constructions that the values of the type hold in tuples. -/
def capInstsIn (P : Program) : Ty → List (Id × List Ty)
  | .TupleType ts => capInstsAll P ts
  | .ADTType s θ => if allCtors P s fun c => (sort_equality P c).isSome then [] else [(s, θ)]
  | _ => []
def capInstsAll (P : Program) : List Ty → List (Id × List Ty)
  | [] => []
  | t :: ts => capInstsIn P t ++ capInstsAll P ts
end

/-- The instances `W` with those of the fields of their constructors (`capInstsIn`), `n` deep. -/
def capInsts (P : Program) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, W => W
  | n + 1, W =>
    let new := W.flatMap fun (s, θ) => (ctors P).flatMap fun k =>
      if ctorSort P (ctorId k) == some s then ((fieldTysB P (ctorId k) θ).map (capInstsAll P)).getD [] else []
    let W' := new.foldl (fun W p => if inList W p.1 p.2 then W else W ++ [p]) W
    if W'.length == W.length then W else capInsts P n W'

/-- The type is one of `capTyB`, with the instances of sorts that its values hold. -/
def capDeepTy (P : Program) (leaf det : Ty → Bool) (T : Ty) : Bool :=
  let W := capInsts P ((sorts P).length + 1) (capInstsIn P T)
  W.all (capInst P leaf det W) && capTyB P leaf W T

/-- The type is one of sets, of bags or of values of a quotient. -/
def leafTy (P : Program) : Ty → Bool
  | .SetType _ | .BagType _ => true
  | .ADTType s _ => allCtors P s fun c => (sort_equality P c).isSome
  | _ => false

theorem isLeaf_of_ty {O : Oracle} {P : Program} {T : Ty} (h : leafTy P T = true) {w : Value} (hw : HasE O P T w) :
    isLeaf P w = true := by
  unfold leafTy at h
  split at h
  · cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | set => rfl
  · cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | bag => rfl
  · cases hw with
    | prim h => cases w <;> simp [prim_has_type] at h
    | adt hs _ _ _ _ => exact allCtors_ok h hs
  · cases h

/-- The type is one of sets, of bags or of values of a quotient that is compared, and equal values of it are of one
class (`sameCap_of_type`). -/
def capLeafB (P : Program) (E : Bool → Id → Bool) (det : Ty → Bool) (T : Ty) : Bool :=
  leafTy P T && cmpT E false T && noMapT T && freeReps P T && det T

/-- **Equal values of one type of `capDeepTy` are captured as one value**, which has the type. -/
theorem capDeep_same {O : Oracle} {P P0 : Program} {Rep : Id → List Ty → Value → Prop} {E : Bool → Id → Bool}
    (hO : O.Sound) (hT : O.TypingWF P0) (hL : GLaws O P Rep) (hC : SortsCmp E P)
    (hR : ∀ f tps x, TypedRep (CmpArgs E) O P f tps x → BoolRep O P Rep f tps x)
    (hR' : ∀ f tps x, Rep f tps x ↔ TypedRep (CmpArgs E) O P f tps x) {det : Ty → Bool}
    (hde : ∀ T, det T = true → erase T = T)
    (hdet : ∀ T v, det T = true → TyV O P T v → O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true)
    (hcg : ∀ c f θ v w, sort_equality P c = some f → Rep f θ v → Rep f θ w → Veq O P v w true → EqvH O P f θ v w)
    {T : Ty} (h : capDeepTy P (capLeafB P E det) det T = true) {v w : Value} (hv : TyV O P T v) (hw : TyV O P T w)
    (he : Veq O P v w true) :
    capDeep P (capRep O P (fieldShapes P) Rep) v = capDeep P (capRep O P (fieldShapes P) Rep) w ∧
      TyV O P T (capDeep P (capRep O P (fieldShapes P) Rep) v) := by
  simp only [capDeepTy, Bool.and_eq_true] at h
  obtain ⟨hW, h⟩ := h
  refine ⟨capDeep_eq hT hO hW (Rep := BoolRep O P Rep) (E := E) (fun h hc =>
      ⟨hasS_of_hasE hC hO hL.bool hR h.1 hc, pos_of_hasE hT hO hC h.1 hc h.2⟩) (fun T v w hl hv hw he => ?_) _
      (Nat.lt_succ_self _) h hv hw he,
    capDeep_typed hT hO hW hdet (fun T v hl hv => ?_) _ (Nat.lt_succ_self _) h hv⟩
  · simp only [capLeafB, Bool.and_eq_true] at hl
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hl
    have i1 := isLeaf_of_ty c1 hv.1
    have i2 := isLeaf_of_ty c1 hw.1
    have t1 := hdet _ _ c5 hv
    have t2 := hdet _ _ c5 hw
    refine capRep_eq hO hL (sameCap_of_type hO hT hL hC hR (hde _ c5) c2 c3 i1 i2 (hT.detC _ _ t1) (hT.detC _ _ t2) he
      fun c f θ hcf => ?_)
    have a := fun h => (hR' f θ w).2 (typedRep_of_type hT hO (hde _ c5) c4 i1 (hT.detC _ _ t1) t2 ((hR' f θ v).1 h))
    have b := fun h => (hR' f θ v).2 (typedRep_of_type hT hO (hde _ c5) c4 i2 (hT.detC _ _ t2) t1 ((hR' f θ w).1 h))
    exact ⟨⟨a, b⟩, fun h => hcg c f θ v w hcf h (a h) he⟩
  · simp only [capLeafB, Bool.and_eq_true] at hl
    refine tyV_of_type hT hO (hde _ hl.2) ?_
    rw [capRep_typed hO hL (hde _ hl.2)]
    exact hT.detC _ _ (hdet _ _ hl.2 hv)

end Inox.Quotient
