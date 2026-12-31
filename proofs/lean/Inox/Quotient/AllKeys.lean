/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Lowering
public import Inox.Quotient.Typed
import all Inox.Semantics

@[expose] public section

/-!
# All-types map keys next to quotients

This module lifts the map-key restriction documented in `proofs/lean/doc/not-proved.md:374-422`
across the quotient layer (`ValueEq`, `Typed`, `Equal`, `Lowering`) without any `sortFreeTy`,
`infKey`, or `finTy` whitelist:

* `inRangeAll` extends `inRange` to floating-point values (`FPType`, including `fp_canonical`),
  giving `prim_has_type_of_inRangeAll` for every primitive type.
* `AShape` carries the program-level erased key type `kt : Ty` on `.map kt k v`.
* `KeyOkA P kt kt_val` requires the stored key type `kt_val` of a map value to match the
  program-level count of `kt` (`bounded_count` for every cap `c`), matching `ValueCount.Typed.map`
  directly and accepting **every** type in Inox: infinite primitives, bags, functions,
  propositions, type parameters, quotient ADTs, finite primitives, floating-point types, tuples,
  sets, arbitrarily nested maps, and finite or recursive ADTs/enumerations.
* `AHasS` is the corresponding value-shape relation. With `fieldShapesA P` and `shapeTA`, every
  finite type satisfies `typed_of_ahasS_shapeTA`, giving `bound_ahasS` for **all** key types via
  `ValueCount.typed_count` and full equivalence (`tri_ahasS`, `veq_totalA`, `veq_reflA`,
  `veq_symmA`, `veq_euclA`, `veq_transA`).
* `cmpTA` generalizes `cmpT` by dropping `keyT u`; `AlikeA` and `MapRA` generalize `Alike` and
  `MapR` using `progKeyN P kt` and `KeyOkA`.
* `LowsA` and `lowsA_veq` prove lowering equality preservation for **all** key types related by
  `CountsSame.CountBisim` (via `lows_map_agree_bisim`) and `CountsSame.SameOnBy` (via
  `lows_map_agree_sameOnBy`), covering renamed/monomorphized/recursive ADTs, reordered
  constructors, finite and infinite sorts, quotients, sets, maps, tuples, and all primitives.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-! ## All-types primitive range check (including floating-point values) -/

/-- Range check for characters, bit-vectors, and floating-point values (including canonical NaN),
matching `prim_has_type` for every finite primitive type. -/
def inRangeAll : Value → Bool
  | .CharV c => decide (0 ≤ c) && decide (c < 65536)
  | .BVV _ w x => decide (0 ≤ x) && decide (x < pow2 w)
  | .FPV e s x => decide (0 ≤ x) && decide (x < pow2 (e + s)) && decide (x = fp_canonical e s x)
  | _ => true

theorem inRange_of_inRangeAll {v : Value} (h : inRangeAll v = true) : inRange v = true := by
  cases v <;> simp only [inRangeAll, inRange] at h ⊢ <;> exact h

theorem prim_has_type_of_inRangeAll {t : Ty} {v : Value} (ht : ValueCount.primTy t = true)
    (hk : baseKind v = baseKind (match t with
      | .BooleanType => .BoolV false
      | .UnitType => .UnitV
      | .CharType => .CharV 0
      | .RoundingModeType => .RoundingModeV .RNE
      | .BVType s w => .BVV s w 0
      | .FPType e s => .FPV e s 0
      | _ => .UnitV))
    (hr : inRangeAll v = true) : prim_has_type v t = true := by
  cases t with
  | BooleanType => cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk; rfl
  | UnitType => cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk; rfl
  | CharType =>
    cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk
    simpa [prim_has_type, inRangeAll] using hr
  | RoundingModeType => cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk; rfl
  | BVType s w =>
    cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq, Kind.bv.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    simpa [prim_has_type, inRangeAll] using hr
  | FPType e s =>
    cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq, Kind.fp.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    simpa [prim_has_type, inRangeAll] using hr
  | _ => simp [ValueCount.primTy] at ht

/-! ## All-types shapes and program-level key agreement -/

/-- Shapes whose map nodes carry the erased program-level key type `kt : Ty` instead of a
`finShape`-only cardinality. -/
inductive AShape : Type where
  | base (k : Kind)
  | tuple (ss : List AShape)
  | set (s : AShape)
  | bag (s : AShape)
  | map (kt : Ty) (k v : AShape)
  | adt (s : Id) (tps : List Ty)

mutual
/-- Forgets the key type annotations of an `AShape`. -/
def shapeOf : AShape → Shape
  | .base k => .base k
  | .tuple ss => .tuple (shapesOf ss)
  | .set s => .set (shapeOf s)
  | .bag s => .bag (shapeOf s)
  | .map _ k v => .map (shapeOf k) (shapeOf v)
  | .adt s tps => .adt s tps
def shapesOf : List AShape → List Shape
  | [] => []
  | s :: ss => shapeOf s :: shapesOf ss
end

mutual
/-- The `AShape` of every erased type, with no `infKey` / `finTy` / `sortFreeTy` restriction. -/
def shapeTA : Ty → AShape
  | .IntegerType => .base .int
  | .BooleanType => .base .bool
  | .UnitType => .base .unit
  | .CharType => .base .char
  | .RealType => .base .real
  | .StringType => .base .str
  | .BVType s w => .base (.bv s w)
  | .FPType e s => .base (.fp e s)
  | .RoundingModeType => .base .rm
  | .TypeParameter x => .base (.generic x)
  | .TupleType ts => .tuple (shapeAA ts)
  | .SetType u => .set (shapeTA u)
  | .BagType u => .bag (shapeTA u)
  | .MapType u w => .map (erase u) (shapeTA u) (shapeTA w)
  | .ADTType s ts => .adt s (erase_all ts)
  | .RefinementType _ u _ => shapeTA u
  | .SigmaType ps u => .tuple (shapePA ps ++ [shapeTA u])
  | _ => .base .none
def shapeAA : List Ty → List AShape
  | [] => []
  | t :: ts => shapeTA t :: shapeAA ts
def shapePA : List Param → List AShape
  | [] => []
  | .Param _ t :: ps => shapeTA t :: shapePA ps
end

mutual
theorem shapeTA_erase : ∀ t : Ty, shapeTA (erase t) = shapeTA t
  | .TupleType ts => by simp only [erase, shapeTA, shapeAA_erase]
  | .SetType u => by simp only [erase, shapeTA, shapeTA_erase u]
  | .BagType u => by simp only [erase, shapeTA, shapeTA_erase u]
  | .MapType u w => by simp only [erase, shapeTA, erase_erase, shapeTA_erase u, shapeTA_erase w]
  | .ADTType s ts => by simp only [erase, shapeTA, erase_all_erase_all]
  | .RefinementType _ u _ => by simp only [erase, shapeTA, shapeTA_erase u]
  | .SigmaType ps u => by
    simp only [erase, shapeTA]
    have h1 : ∀ as bs, shapeAA (append_types as bs) = shapeAA as ++ shapeAA bs := by
      intro as bs
      induction as with
      | nil => rfl
      | cons a as ih => simp [append_types, shapeAA, ih]
    rw [h1, shapeAA_erase_params]
    simp [shapeAA, shapeTA_erase u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .FunctionType _ _ | .PiType _ _ | .PropType => rfl
theorem shapeAA_erase : ∀ ts : List Ty, shapeAA (erase_all ts) = shapeAA ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, shapeAA, shapeTA_erase t, shapeAA_erase ts]
theorem shapeAA_erase_params : ∀ ps : List Param, shapeAA (erase_params ps) = shapePA ps
  | [] => rfl
  | .Param _ t :: ps => by simp only [erase_params, shapeAA, shapePA, shapeTA_erase t, shapeAA_erase_params ps]
end

theorem shapeAA_map (ts : List Ty) : shapeAA ts = ts.map shapeTA := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [shapeAA, ih]

/-- Field types of a constructor instantiated at `tps`, matching `count_ctors` and
`ValueCount.Typed.adt`. -/
def fieldTysA : Program → Id → List Ty → Option (List Ty)
  | .Program _ cs ss _ _ _, c, tps =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s fields) =>
      match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) =>
        some (erase_all (subst_types (zip_params tparams tps) (param_types fields)))
      | _ => none
    | _ => none

/-- Field `AShape`s of a constructor instantiated at `tps`. -/
def fieldShapesA (P : Program) (c : Id) (tps : List Ty) : Option (List AShape) :=
  (fieldTysA P c tps).map shapeAA

/-- All-types program-level map-key validity: the stored key type `kt_val` of a map value is
counted identically to `kt` by `P` at every cap `c : Int`. Matches `ValueCount.Typed.map` directly
and accepts every type in Inox (infinite or finite, ADTs/enums, recursive ADTs, sets, maps,
tuples, floats, type parameters, quotients). -/
def KeyOkA (P : Program) (kt kt_val : Ty) : Prop :=
  ∀ c : Int,
    bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) c (erase kt_val) =
      bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) c (erase kt)

theorem keyOkA_refl {P : Program} (kt : Ty) : KeyOkA P kt kt := fun _ => rfl

theorem keyOkA_symm {P : Program} {a b : Ty} (h : KeyOkA P a b) : KeyOkA P b a :=
  fun c => (h c).symm

theorem keyOkA_trans {P : Program} {a b c : Ty} (h1 : KeyOkA P a b) (h2 : KeyOkA P b c) :
    KeyOkA P a c := fun cap => (h2 cap).trans (h1 cap)

theorem keyOkA_congr {P : Program} {a a' b b' : Ty} (ha : erase a = erase a')
    (hb : erase b = erase b') : KeyOkA P a b ↔ KeyOkA P a' b' := by
  simp only [KeyOkA, ha, hb]

theorem countIs_of_keyOkA {P : Program} {kt kt_val : Ty} {N : Option Int}
    (h : KeyOkA P kt kt_val) (hN : CountIs P kt N) : CountIs P kt_val N := by
  cases N with
  | none =>
    cases P with | Program fs cs ss is fe ft =>
    simp only [CountIs, keysInf] at hN ⊢
    have := h 1
    simp only [CountsSame.progSorts, CountsSame.progCtors] at this
    rw [this]; exact hN
  | some n =>
    intro c hc fs cs ss is fe ft hP
    subst hP
    have := h c
    simp only [CountsSame.progSorts, CountsSame.progCtors] at this
    rw [this]
    exact hN c hc rfl

theorem countIs_progKeyN_of_keyOkA {O : Oracle} {P : Program} (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {kt kt_val : Ty} (h : KeyOkA P kt kt_val) : CountIs P kt_val (progKeyN P kt) :=
  countIs_of_keyOkA h (countIs_progKeyN hO hS kt)

theorem keyOkA_of_sameOnBy {ρ : Id → Id} {S : Id → Bool} {Ps P : Program}
    (H : CountsSame.SameOnBy ρ S (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P))
    (C : CountsSame.Closed S (CountsSame.progCtors Ps))
    {kt kt_val : Ty} (ht : CountsSame.inS S (erase kt) = true) (hv : CountsSame.inS S (erase kt_val) = true)
    (h : KeyOkA Ps kt kt_val) : KeyOkA P (CountsSame.renameTy ρ kt) (CountsSame.renameTy ρ kt_val) := by
  intro c
  rw [← CountsSame.renameTy_erase, ← CountsSame.renameTy_erase,
    CountsSame.bounded_count_sameBy H C c hv,
    CountsSame.bounded_count_sameBy H C c ht, h c]

theorem countIs_of_bisim_keyOkA {Ps P : Program} {R : Ty → Ty → Prop}
    (H : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) R)
    {kt kt_val kt' : Ty} {N : Option Int}
    (hR : R (erase kt) (erase kt')) (hk : KeyOkA Ps kt kt_val) (hN : CountIs Ps kt_val N) :
    CountIs P kt' N :=
  countIs_of_bisim H hR (countIs_of_keyOkA (keyOkA_symm hk) hN)

private theorem count_upto_isNone_iff {ss : List ADTSort} {cs : List Constructor} :
    ∀ (kn : Nat) (k : Int) (c1 c2 : Int) (t : Ty),
      k.toNat ≤ kn →
      (count_upto ss cs k c1 t = none ↔ count_upto ss cs k c2 t = none)
  | 0, k, c1, c2, t, hk => by
    cases t with
    | BooleanType | UnitType | CharType | RoundingModeType => simp [count_upto]
    | BVType _ _ => simp [count_upto]
    | FPType _ _ => simp [count_upto]
    | TupleType ts =>
      rw [count_upto, count_upto]
      have go : ∀ as : List Ty, (∀ a ∈ as, sizeOf a < sizeOf (Ty.TupleType ts)) →
          (count_product ss cs k c1 as = none ↔ count_product ss cs k c2 as = none) := by
        intro as
        induction as with
        | nil => intro _; simp [count_product]
        | cons a as ih =>
          intro hsz
          rw [count_product, count_product]
          have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) 0 k c1 c2 a hk
          have h2 := ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))
          cases ha1 : count_upto ss cs k c1 a <;> cases ha2 : count_upto ss cs k c2 a
          · simp
          · rw [ha1, ha2] at h1; simp at h1
          · rw [ha1, ha2] at h1; simp at h1
          · cases hp1 : count_product ss cs k c1 as <;> cases hp2 : count_product ss cs k c2 as
            · simp
            · rw [hp1, hp2] at h2; simp at h2
            · rw [hp1, hp2] at h2; simp at h2
            · simp
      exact go ts (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp; omega)
    | SetType u =>
      rw [count_upto, count_upto]
      have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) 0 k c1 c2 u hk
      cases ha1 : count_upto ss cs k c1 u <;> cases ha2 : count_upto ss cs k c2 u
      · simp
      · rw [ha1, ha2] at h1; simp at h1
      · rw [ha1, ha2] at h1; simp at h1
      · simp
    | MapType u w =>
      rw [count_upto, count_upto]
      have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) 0 k c1 c2 u hk
      have h2 := count_upto_isNone_iff (ss := ss) (cs := cs) 0 k c1 c2 w hk
      cases ha1 : count_upto ss cs k c1 u <;> cases ha2 : count_upto ss cs k c2 u
      · simp
      · rw [ha1, ha2] at h1; simp at h1
      · rw [ha1, ha2] at h1; simp at h1
      · cases hb1 : count_upto ss cs k c1 w <;> cases hb2 : count_upto ss cs k c2 w
        · simp
        · rw [hb1, hb2] at h2; simp at h2
        · rw [hb1, hb2] at h2; simp at h2
        · simp
    | ADTType s tps =>
      rw [count_upto, count_upto]
      cases lookup_sort ss s with
      | Stuck => simp
      | OutOfFuel => simp
      | Ok sd =>
        obtain ⟨_, tparams, _, eqv⟩ := sd
        cases eqv with
        | some _ => simp
        | none =>
          have hk0 : k ≤ 0 := by omega
          dsimp only
          rw [count_ctors.eq_def, count_ctors.eq_def]
          simp only [hk0, ↓reduceDIte, iff_self]
    | _ => simp [count_upto]
  | kn + 1, k, c1, c2, t, hk => by
    cases t with
    | BooleanType | UnitType | CharType | RoundingModeType => simp [count_upto]
    | BVType _ _ => simp [count_upto]
    | FPType _ _ => simp [count_upto]
    | TupleType ts =>
      rw [count_upto, count_upto]
      have go : ∀ as : List Ty, (∀ a ∈ as, sizeOf a < sizeOf (Ty.TupleType ts)) →
          (count_product ss cs k c1 as = none ↔ count_product ss cs k c2 as = none) := by
        intro as
        induction as with
        | nil => intro _; simp [count_product]
        | cons a as ih =>
          intro hsz
          rw [count_product, count_product]
          have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) (kn + 1) k c1 c2 a hk
          have h2 := ih (fun x hx => hsz x (List.mem_cons_of_mem _ hx))
          cases ha1 : count_upto ss cs k c1 a <;> cases ha2 : count_upto ss cs k c2 a
          · simp
          · rw [ha1, ha2] at h1; simp at h1
          · rw [ha1, ha2] at h1; simp at h1
          · cases hp1 : count_product ss cs k c1 as <;> cases hp2 : count_product ss cs k c2 as
            · simp
            · rw [hp1, hp2] at h2; simp at h2
            · rw [hp1, hp2] at h2; simp at h2
            · simp
      exact go ts (fun a ha => by have := List.sizeOf_lt_of_mem ha; simp; omega)
    | SetType u =>
      rw [count_upto, count_upto]
      have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) (kn + 1) k c1 c2 u hk
      cases ha1 : count_upto ss cs k c1 u <;> cases ha2 : count_upto ss cs k c2 u
      · simp
      · rw [ha1, ha2] at h1; simp at h1
      · rw [ha1, ha2] at h1; simp at h1
      · simp
    | MapType u w =>
      rw [count_upto, count_upto]
      have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) (kn + 1) k c1 c2 u hk
      have h2 := count_upto_isNone_iff (ss := ss) (cs := cs) (kn + 1) k c1 c2 w hk
      cases ha1 : count_upto ss cs k c1 u <;> cases ha2 : count_upto ss cs k c2 u
      · simp
      · rw [ha1, ha2] at h1; simp at h1
      · rw [ha1, ha2] at h1; simp at h1
      · cases hb1 : count_upto ss cs k c1 w <;> cases hb2 : count_upto ss cs k c2 w
        · simp
        · rw [hb1, hb2] at h2; simp at h2
        · rw [hb1, hb2] at h2; simp at h2
        · simp
    | ADTType s tps =>
      rw [count_upto, count_upto]
      cases lookup_sort ss s with
      | Stuck => simp
      | OutOfFuel => simp
      | Ok sd =>
        obtain ⟨_, tparams, _, eqv⟩ := sd
        cases eqv with
        | some _ => simp
        | none =>
          by_cases hk0 : k ≤ 0
          · dsimp only
            rw [count_ctors.eq_def, count_ctors.eq_def]
            simp only [hk0, ↓reduceDIte, iff_self]
          · have hk1 : (k - 1).toNat ≤ kn := by omega
            have pgo : ∀ as : List Ty,
                (count_product ss cs (k - 1) c1 as = none ↔
                  count_product ss cs (k - 1) c2 as = none) := by
              intro as
              induction as with
              | nil => simp [count_product]
              | cons a as ih =>
                rw [count_product, count_product]
                have h1 := count_upto_isNone_iff (ss := ss) (cs := cs) kn (k - 1) c1 c2 a hk1
                cases ha1 : count_upto ss cs (k - 1) c1 a <;>
                  cases ha2 : count_upto ss cs (k - 1) c2 a
                · simp
                · rw [ha1, ha2] at h1; simp at h1
                · rw [ha1, ha2] at h1; simp at h1
                · cases hp1 : count_product ss cs (k - 1) c1 as <;>
                    cases hp2 : count_product ss cs (k - 1) c2 as
                  · simp
                  · rw [hp1, hp2] at ih; simp at ih
                  · rw [hp1, hp2] at ih; simp at ih
                  · simp
            have cgo : ∀ xs : List Constructor,
                (count_ctors ss cs k c1 s (zip_params tparams tps) xs = none ↔
                  count_ctors ss cs k c2 s (zip_params tparams tps) xs = none) := by
              intro xs
              induction xs with
              | nil => rw [count_ctors.eq_def, count_ctors.eq_def]
              | cons hd tl ih =>
                cases hd with
                | Constructor _ s2 fds =>
                  rw [count_ctors.eq_def, count_ctors.eq_def]
                  simp only [hk0, ↓reduceDIte]
                  cases hc1 : count_ctors ss cs k c1 s (zip_params tparams tps) tl <;>
                    cases hc2 : count_ctors ss cs k c2 s (zip_params tparams tps) tl
                  · simp
                  · rw [hc1, hc2] at ih; simp at ih
                  · rw [hc1, hc2] at ih; simp at ih
                  · by_cases hs : s2 = s
                    · subst hs
                      simp only [↓reduceDIte]
                      have hp := pgo (erase_all (subst_types (zip_params tparams tps) (param_types fds)))
                      cases hp1 : count_product ss cs (k - 1) c1
                          (erase_all (subst_types (zip_params tparams tps) (param_types fds))) <;>
                        cases hp2 : count_product ss cs (k - 1) c2
                          (erase_all (subst_types (zip_params tparams tps) (param_types fds)))
                      · simp
                      · rw [hp1, hp2] at hp; simp at hp
                      · rw [hp1, hp2] at hp; simp at hp
                      · simp
                    · simp only [hs, ↓reduceDIte, reduceCtorEq, iff_self]
            exact cgo cs
    | _ => simp [count_upto]
termination_by kn _ _ _ t _ => (kn, sizeOf t)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.left _ _ (by omega)
    | (apply Prod.Lex.right; have h := hsz a List.mem_cons_self; simp only [Ty.TupleType.sizeOf_spec] at h; omega)
    | (apply Prod.Lex.right; omega)

/-- Two types with the same `CountIs` in `P` agree on `bounded_count` at every positive cap. -/
theorem keyOkA_of_countIs {P : Program} {kt kt_val : Ty} {N : Option Int}
    (h1 : CountIs P kt N) (h2 : CountIs P kt_val N) {c : Int} (hc : 1 ≤ c) :
    bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) c (erase kt_val) =
      bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) c (erase kt) := by
  cases P with | Program fs cs ss is fe ft =>
  simp only [CountsSame.progSorts, CountsSame.progCtors]
  cases N with
  | none =>
    simp only [CountIs, keysInf, Option.isNone_iff_eq_none] at h1 h2
    have hnone : ∀ {t : Ty}, bounded_count ss cs 1 (erase t) = none →
        bounded_count ss cs c (erase t) = none := by
      intro t ht
      rw [bounded_count_eq] at ht ⊢
      unfold boundedCount at ht ⊢
      cases hd : keyDepth ss cs (sortDepths ss cs) (erase t) with
      | none => rfl
      | some d =>
        rw [hd] at ht
        exact (count_upto_isNone_iff d (d : Int) c 1 (erase t) (by omega)).2 ht
    rw [hnone h1, hnone h2]
  | some n =>
    rw [h2 c (by omega) rfl, h1 c (by omega) rfl]

/-! ## All-types value shapes `AHasS` -/

section AHasS
variable (O : Oracle) (P : Program) (F : Id → List Ty → Option (List AShape))
  (Rep : Id → List Ty → Value → Prop)

/-- Value-shape relation whose map nodes carry `KeyOkA P kt kt_val` (supporting **all** key types
in Inox, with zero `sortFreeTy` / `infKey` / `finTy` restriction). -/
inductive AHasS : AShape → Value → Prop where
  | base {k : Kind} {v : Value} : baseKind v = some k → inRangeAll v = true → AHasS (.base k) v
  | tuple {ss : List AShape} {xs : List Value} : xs.length = ss.length →
      (∀ p ∈ xs.zip ss, AHasS p.2 p.1) → AHasS (.tuple ss) (.TupleV xs)
  | set {s : AShape} {b : Ty} {xs : List Value} : (∀ x ∈ xs, AHasS s x) →
      AHasS (.set s) (.SetV b xs)
  | bag {s : AShape} {b : Ty} {xs : List BagEntry} :
      (∀ x n, BagEntry.BagEntry x n ∈ xs → AHasS s x) →
      List.Pairwise (fun a b => ∃ n, O.value_eq P n a b = .Ok false) (bag_elems xs) →
      AHasS (.bag s) (.BagV b xs)
  | map {kt kt_val vt : Ty} {k w : AShape} {xs : List MapEntry} {d : Value} :
      (∀ x v, MapEntry.MapEntry x v ∈ xs → AHasS k x) →
      (∀ x v, MapEntry.MapEntry x v ∈ xs → AHasS w v) →
      AHasS w d → KeyOkA P kt kt_val → AHasS (.map kt k w) (.MapV kt_val vt xs d)
  | adt {s c : Id} {tps : List Ty} {ss : List AShape} {vs : List Value} :
      ctorSort P c = some s → sort_equality P c = none → F c tps = some ss →
      vs.length = ss.length → (∀ p ∈ vs.zip ss, AHasS p.2 p.1) →
      AHasS (.adt s tps) (.ADTV c tps vs)
  | quot {s c f : Id} {tps : List Ty} {x : Value} : ctorSort P c = some s →
      sort_equality P c = some f → Rep f tps x → AHasS (.adt s tps) (.ADTV c tps [x])

end AHasS

/-! ## Bridge from `AHasS` to `ValueCount.Typed` and `Bound` for ALL finite & infinite types -/

section TypedBridge
variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

private theorem base_prim_of_ahasS {t : Ty} {v : Value} (ht : ValueCount.primTy t = true)
    (h : AHasS O P (fieldShapesA P) Rep (shapeTA t) v) : prim_has_type v t = true := by
  cases t with
  | BooleanType =>
    simp only [shapeTA] at h; cases h with
    | base hk _ => cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk; rfl
  | UnitType =>
    simp only [shapeTA] at h; cases h with
    | base hk _ => cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk; rfl
  | CharType =>
    simp only [shapeTA] at h; cases h with
    | base hk hr =>
      cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk
      simpa [prim_has_type, inRangeAll] using hr
  | RoundingModeType =>
    simp only [shapeTA] at h; cases h with
    | base hk _ => cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk; rfl
  | BVType s w =>
    simp only [shapeTA] at h; cases h with
    | base hk hr =>
      cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq, Kind.bv.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simpa [prim_has_type, inRangeAll] using hr
  | FPType e s =>
    simp only [shapeTA] at h; cases h with
    | base hk hr =>
      cases v <;> simp only [baseKind, reduceCtorEq, Option.some.injEq, Kind.fp.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simpa [prim_has_type, inRangeAll] using hr
  | _ => simp [ValueCount.primTy] at ht

/-- Every value of `AHasS O P (fieldShapesA P) Rep (shapeTA (erase t))` is `ValueCount.Typed` at
`erase t` whenever `P` counts `erase t` (`bounded_count ss cs 1 (erase t) = some m`).
Covers finite primitives (including `FPType`), tuples, sets, arbitrarily nested maps, and finite
or recursive ADTs/enumerations. -/
theorem typed_of_ahasS_shapeTA : ∀ (N : Nat) {t : Ty} {v : Value} {m : Int},
    sizeOf v < N →
    erase t = t →
    bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) 1 t = some m →
    AHasS O P (fieldShapesA P) Rep (shapeTA t) v →
    ValueCount.Typed (CountsSame.progSorts P) (CountsSame.progCtors P) t v := by
  intro N
  induction N with
  | zero => intro _ _ _ hs; exact absurd hs (Nat.not_lt_zero _)
  | succ N ihN =>
    intro t v m hs he hb ha
    cases t with
    | BooleanType | UnitType | CharType | RoundingModeType =>
      exact .prim rfl (base_prim_of_ahasS rfl ha)
    | BVType _ _ => exact .prim rfl (base_prim_of_ahasS rfl ha)
    | FPType _ _ => exact .prim rfl (base_prim_of_ahasS rfl ha)
    | TupleType ts =>
      simp only [shapeTA] at ha
      cases ha with
      | @tuple ss xs hl hxs =>
        have hts : erase_all ts = ts := by simpa only [erase, Ty.TupleType.injEq] using he
        have hprod := CountsSame.bounded_count_tuple (CountsSame.progSorts P) (CountsSame.progCtors P) 1 ts
        rw [hprod] at hb
        have listOk : ∀ {as : List Ty} {vs : List Value},
            erase_all as = as →
            (∀ p ∈ vs.zip (shapeAA as), AHasS O P (fieldShapesA P) Rep p.2 p.1) →
            vs.length = (shapeAA as).length →
            (∀ x ∈ vs, sizeOf x < N) →
            (∃ mv, CountsSame.boundedProduct (CountsSame.progSorts P) (CountsSame.progCtors P) 1 as = some mv) →
            ValueCount.TypedL (CountsSame.progSorts P) (CountsSame.progCtors P) as vs := by
          intro as vs
          induction as generalizing vs with
          | nil =>
            intro _ _ hlen _ _
            cases vs with
            | nil => exact .nil
            | cons _ _ => simp [shapeAA] at hlen
          | cons a as ih =>
            intro hea hzip hlen hsz ⟨mv, hmv⟩
            cases vs with
            | nil => simp [shapeAA] at hlen
            | cons x xs =>
              simp only [erase_all, List.cons.injEq] at hea
              simp only [shapeAA, List.length_cons, Nat.add_right_cancel_iff] at hlen
              simp only [CountsSame.boundedProduct] at hmv
              cases ha1 : bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) 1 a with
              | none => rw [ha1] at hmv; cases hmv
              | some ma =>
                rw [ha1] at hmv
                cases ha2 : CountsSame.boundedProduct (CountsSame.progSorts P) (CountsSame.progCtors P) 1 as with
                | none => rw [ha2] at hmv; cases hmv
                | some mas =>
                  exact .cons
                    (ihN (hsz x List.mem_cons_self) hea.1 ha1
                      (hzip (x, shapeTA a) (by simp [shapeAA])))
                    (ih hea.2 (fun p hp => hzip p (by simp [shapeAA, hp])) hlen
                      (fun y hy => hsz y (List.mem_cons_of_mem _ hy)) ⟨mas, ha2⟩)
        exact .tuple (listOk hts hxs hl
          (fun x hx => Nat.lt_of_lt_of_le (size_tuple hx) (Nat.le_of_lt_succ hs)) ⟨m, hb⟩)
    | SetType u =>
      simp only [shapeTA] at ha
      cases ha with
      | set hxs =>
        have hu : erase u = u := by simpa only [erase, Ty.SetType.injEq] using he
        rw [CountsSame.bounded_count_set] at hb
        cases hbu : bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) 1 u with
        | none => rw [hbu] at hb; cases hb
        | some mu =>
          exact .set fun x hx =>
            ihN (Nat.lt_of_lt_of_le (size_set hx) (Nat.le_of_lt_succ hs)) hu hbu (hxs x hx)
    | MapType u w =>
      simp only [shapeTA] at ha
      cases ha with
      | map hkx hvw hd hk =>
        have hpair : erase u = u ∧ erase w = w := by
          simpa only [erase, Ty.MapType.injEq] using he
        rw [CountsSame.bounded_count_map] at hb
        cases hbu : bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) 1 u with
        | none => rw [hbu] at hb; cases hb
        | some mu =>
          rw [hbu] at hb
          cases hbw : bounded_count (CountsSame.progSorts P) (CountsSame.progCtors P) 1 w with
          | none => rw [hbw] at hb; cases hb
          | some mw =>
            refine .map (fun c => by have := hk c; rw [hpair.1] at this; rwa [hpair.1] at this)
              (fun x y hm => ihN
                (Nat.lt_of_lt_of_le (size_map_key hm) (Nat.le_of_lt_succ hs)) hpair.1 hbu (hkx x y hm))
              (fun x y hm => ihN
                (Nat.lt_of_lt_of_le (size_map_val hm) (Nat.le_of_lt_succ hs)) hpair.2 hbw (hvw x y hm))
              (ihN (Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ hs)) hpair.2 hbw hd)
    | ADTType s tps =>
      have htps : erase_all tps = tps := by simpa only [erase, Ty.ADTType.injEq, true_and] using he
      simp only [shapeTA, htps] at ha
      cases ha with
      | @quot _ c f _ x hcs heq _ =>
        cases P with
        | Program fs cs ss is eqm ft =>
        simp only [CountsSame.progSorts, CountsSame.progCtors] at hb
        simp only [ctorSort] at hcs
        cases hlc : lookup_ctor cs c with
        | Stuck => rw [hlc] at hcs; cases hcs
        | OutOfFuel => rw [hlc] at hcs; cases hcs
        | Ok ctor =>
          cases ctor with
          | Constructor c' s' fields =>
            rw [hlc] at hcs; cases hcs
            have hne := CountsSame.bounded_count_ctor_no_eq (P := .Program fs cs ss is eqm ft) hb hlc
            rw [hne] at heq; cases heq
      | @adt _ c _ ss' vs hcs heq hf hl hvs =>
        cases P with
        | Program fs cs ss is eqm ft =>
        simp only [CountsSame.progSorts, CountsSame.progCtors] at hb ihN ⊢
        simp only [ctorSort] at hcs
        cases hlc : lookup_ctor cs c with
        | Stuck => rw [hlc] at hcs; cases hcs
        | OutOfFuel => rw [hlc] at hcs; cases hcs
        | Ok ctor =>
          cases ctor with
          | Constructor c' s' fields =>
            rw [hlc] at hcs; cases hcs
            obtain ⟨n, tparams, inv, hls⟩ := CountsSame.bounded_count_adt_no_eq hb
            simp only [fieldShapesA, fieldTysA, hlc, hls, Option.map_some, Option.some.injEq] at hf
            subst hf
            have hfields : ∀ {as : List Ty} {ws : List Value},
                erase_all as = as →
                (∀ p ∈ ws.zip (shapeAA as), AHasS O (.Program fs cs ss is eqm ft)
                  (fieldShapesA (.Program fs cs ss is eqm ft)) Rep p.2 p.1) →
                ws.length = (shapeAA as).length →
                (∀ y ∈ ws, sizeOf y < N) →
                (∃ mv, CountsSame.boundedProduct ss cs 1 as = some mv) →
                ValueCount.TypedL ss cs as ws := by
              intro as ws
              induction as generalizing ws with
              | nil =>
                intro _ _ hlen _ _
                cases ws with
                | nil => exact .nil
                | cons _ _ => simp [shapeAA] at hlen
              | cons a as ih =>
                intro hea hzip hlen hsz ⟨mv, hmv⟩
                cases ws with
                | nil => simp [shapeAA] at hlen
                | cons y ys =>
                  simp only [erase_all, List.cons.injEq] at hea
                  simp only [shapeAA, List.length_cons, Nat.add_right_cancel_iff] at hlen
                  simp only [CountsSame.boundedProduct] at hmv
                  cases ha1 : bounded_count ss cs 1 a with
                  | none => rw [ha1] at hmv; cases hmv
                  | some ma =>
                    rw [ha1] at hmv
                    cases ha2 : CountsSame.boundedProduct ss cs 1 as with
                    | none => rw [ha2] at hmv; cases hmv
                    | some mas =>
                      exact .cons
                        (ihN (hsz y List.mem_cons_self) hea.1 ha1
                          (hzip (y, shapeTA a) (by simp [shapeAA])))
                        (ih hea.2 (fun p hp => hzip p (by simp [shapeAA, hp])) hlen
                          (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) ⟨mas, ha2⟩)
            have hpd : ∃ mv, CountsSame.boundedProduct ss cs 1
                (erase_all (subst_types (zip_params tparams tps) (param_types fields))) = some mv := by
              rw [bounded_count_eq] at hb
              unfold boundedCount at hb
              cases hd : keyDepth ss cs (sortDepths ss cs) (.ADTType s tps) with
              | none => rw [hd] at hb; cases hb
              | some d =>
                rw [hd] at hb
                dsimp only at hb
                rw [count_upto.eq_def] at hb
                dsimp only at hb
                rw [hls] at hb
                dsimp only at hb
                have hmem := (ValueCount.lookup_ctor_name' hlc).2
                obtain ⟨mv, hmv⟩ := ValueCount.count_ctors_fields hb hmem
                have hno : noCount ss cs s = false := by
                  cases hn : noCount ss cs s with
                  | false => rfl
                  | true =>
                    simp [keyDepth, hn] at hd
                    subst hd
                    rw [count_ctors.eq_def] at hb
                    simp at hb
                have hxmem : Constructor.Constructor c' s fields ∈ sortCtors cs s := by
                  simp [sortCtors, ctorSortId, hmem]
                obtain ⟨_, e, he, hle⟩ := CountsSame.countBisim_field_depth (tparams := tparams) hno hd hxmem
                simp only [keyDepth, ctorTypes] at he
                exact ⟨mv, by
                  rw [← CountsSame.count_product_eq_boundedProduct (k := (d : Int) - 1) he (by omega)]
                  exact hmv⟩
            exact .adt hlc hls (hfields (erase_all_erase_all _) hvs hl
              (fun y hy => Nat.lt_of_lt_of_le (size_adt hy) (Nat.le_of_lt_succ hs)) hpd)
    | RefinementType _ _ _ =>
      rw [bounded_count_eq] at hb
      simp only [boundedCount, keyDepth, count_upto] at hb
      split at hb <;> cases hb
    | SigmaType _ _ =>
      rw [bounded_count_eq] at hb
      simp only [boundedCount, keyDepth, count_upto] at hb
      split at hb <;> cases hb
    | _ =>
      rw [bounded_count_eq] at hb
      simp [boundedCount, keyDepth, count_upto] at hb

/-- All-types `Bound` theorem for `AHasS`: in any program whose sorts are inhabited, **every**
key type `kt` (infinite or finite, including ADTs/enums, recursive ADTs, floats, sets, maps,
tuples, and type parameters) has at most `progKeyN P kt` pairwise distinct values of shape
`shapeTA (erase kt)`. -/
theorem bound_ahasS (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P)) (kt : Ty) :
    Bound (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt))) (eqB O P) (progKeyN P kt) := by
  have hN := countIs_progKeyN hO hS kt
  generalize progKeyN P kt = N at hN ⊢
  cases N with
  | none => intro n hn; cases hn
  | some n =>
    refine bound_of_countIs_typed hO hS hN fun v hv => ?_
    cases P with | Program fs cs ss is fe ft =>
    have hb := hN 1 (by omega) rfl
    exact typed_of_ahasS_shapeTA (sizeOf v + 1) (Nat.lt_succ_self _) (erase_erase kt) hb hv

end TypedBridge

/-! ## All-types comparison equivalence (`TriA`) for `AHasS` -/

section TriA
variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

/-- Every `AShape` generated from `shapeTA` satisfies `Tri` in `P`, for **all** key types
(infinite or finite, ADTs/enums, recursive ADTs, floats, sets, maps, tuples, type parameters,
quotients). -/
def ShapeWF : AShape → Prop
  | .base _ => True
  | .tuple ss => ∀ s ∈ ss, ShapeWF s
  | .set s => ShapeWF s
  | .bag s => ShapeWF s
  | .map kt k w => k = shapeTA (erase kt) ∧ ShapeWF k ∧ ShapeWF w
  | .adt _ _ => True

mutual
theorem shapeWF_shapeTA : ∀ t : Ty, ShapeWF (shapeTA t)
  | .TupleType ts => by simp only [shapeTA, ShapeWF]; exact shapeWF_shapeAA ts
  | .SetType u => by simp only [shapeTA, ShapeWF]; exact shapeWF_shapeTA u
  | .BagType u => by simp only [shapeTA, ShapeWF]; exact shapeWF_shapeTA u
  | .MapType u w => by
    simp only [shapeTA, ShapeWF, erase_erase]
    exact ⟨(shapeTA_erase u).symm, shapeWF_shapeTA u, shapeWF_shapeTA w⟩
  | .RefinementType _ u _ => by simp only [shapeTA]; exact shapeWF_shapeTA u
  | .SigmaType ps u => by
    simp only [shapeTA, ShapeWF]
    intro s hs
    rcases List.mem_append.1 hs with hp | hu
    · exact shapeWF_shapePA ps s hp
    · simp only [List.mem_singleton] at hu; subst hu; exact shapeWF_shapeTA u
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .PropType => by simp [shapeTA, ShapeWF]
  | .BVType _ _ => by simp [shapeTA, ShapeWF]
  | .FPType _ _ => by simp [shapeTA, ShapeWF]
  | .TypeParameter _ => by simp [shapeTA, ShapeWF]
  | .ADTType _ _ => by simp [shapeTA, ShapeWF]
  | .FunctionType _ _ => by simp [shapeTA, ShapeWF]
  | .PiType _ _ => by simp [shapeTA, ShapeWF]
theorem shapeWF_shapeAA : ∀ ts : List Ty, ∀ s ∈ shapeAA ts, ShapeWF s
  | [], _, hs => by cases hs
  | t :: ts, s, hs => by
    simp only [shapeAA, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact shapeWF_shapeTA t
    · exact shapeWF_shapeAA ts s hs
theorem shapeWF_shapePA : ∀ ps : List Param, ∀ s ∈ shapePA ps, ShapeWF s
  | [], _, hs => by cases hs
  | .Param _ t :: ps, s, hs => by
    simp only [shapePA, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact shapeWF_shapeTA t
    · exact shapeWF_shapePA ps s hs
end

private theorem ev_values_eqA {N : Nat}
    (ih : ∀ T' x y z, ShapeWF T' → sizeOf x < N → sizeOf y < N → sizeOf z < N →
      AHasS O P (fieldShapesA P) Rep T' x → AHasS O P (fieldShapesA P) Rep T' y →
      AHasS O P (fieldShapesA P) Rep T' z → Tri O P x y z)
    (hR : O.SoundRest) :
    ∀ {as bs : List Value} {ts : List AShape}, (∀ t ∈ ts, ShapeWF t) →
      as.length = ts.length → bs.length = ts.length →
      (∀ p ∈ as.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ p ∈ bs.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ x ∈ as, sizeOf x < N) → (∀ x ∈ bs, sizeOf x < N) →
      Ev (fun m => O.values_eq P m as bs) (listEqB (eqB O P) as bs)
  | [], [], _, _, _, _, _, _, _, _ => ev_const fun m => by simp [listEqB, hR.values_eq]
  | [], _ :: _, [], _, _, hb, _, _, _, _ => by cases hb
  | [], _ :: _, _ :: _, _, ha, _, _, _, _, _ => by cases ha
  | _ :: _, _, [], _, ha, _, _, _, _, _ => by cases ha
  | _ :: _, [], _ :: _, _, _, hb, _, _, _, _ => by cases hb
  | a :: as, b :: bs, t :: ts, hwt, ha, hb, has, hbs, sa, sb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    have h0 := (ih t a b a (hwt t List.mem_cons_self) (sa a List.mem_cons_self)
      (sb b List.mem_cons_self) (sa a List.mem_cons_self) (has (a, t) List.mem_cons_self)
      (hbs (b, t) List.mem_cons_self) (has (a, t) List.mem_cons_self)).veq
    have hr := ev_values_eqA ih hR (fun x hx => hwt x (List.mem_cons_of_mem _ hx)) ha hb
      (fun p hp => has p (List.mem_cons_of_mem _ hp))
      (fun p hp => hbs p (List.mem_cons_of_mem _ hp))
      (fun x hx => sa x (List.mem_cons_of_mem _ hx))
      (fun x hx => sb x (List.mem_cons_of_mem _ hx))
    obtain ⟨M, hM⟩ := h0.and hr
    refine ⟨M, fun m hm => ?_⟩
    obtain ⟨e1, e2⟩ := hM m hm
    dsimp only at e1 e2 ⊢
    rw [hR.values_eq]
    dsimp only
    have hdef : listEqB (eqB O P) (a :: as) (b :: bs) = (eqB O P a b && listEqB (eqB O P) as bs) := rfl
    rw [hdef, e1]
    cases eqB O P a b <;> simp [e2]

private theorem listEqB_reflA {N : Nat}
    (ih : ∀ T' x y z, ShapeWF T' → sizeOf x < N → sizeOf y < N → sizeOf z < N →
      AHasS O P (fieldShapesA P) Rep T' x → AHasS O P (fieldShapesA P) Rep T' y →
      AHasS O P (fieldShapesA P) Rep T' z → Tri O P x y z) :
    ∀ {us : List Value} {ts : List AShape}, (∀ t ∈ ts, ShapeWF t) →
      us.length = ts.length →
      (∀ p ∈ us.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ x ∈ us, sizeOf x < N) → listEqB (eqB O P) us us = true
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, hu, _, _ => by cases hu
  | a :: as, t :: ts, hwt, hu, hus, su => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
    have hdef : listEqB (eqB O P) (a :: as) (a :: as) = (eqB O P a a && listEqB (eqB O P) as as) := rfl
    rw [hdef, Bool.and_eq_true]
    exact ⟨(ih t a a a (hwt t List.mem_cons_self) (su a List.mem_cons_self)
      (su a List.mem_cons_self) (su a List.mem_cons_self) (hus (a, t) List.mem_cons_self)
      (hus (a, t) List.mem_cons_self) (hus (a, t) List.mem_cons_self)).refl,
      listEqB_reflA ih (fun x hx => hwt x (List.mem_cons_of_mem _ hx)) hu
        (fun p hp => hus p (List.mem_cons_of_mem _ hp))
        (fun x hx => su x (List.mem_cons_of_mem _ hx))⟩

private theorem listEqB_symmA {N : Nat}
    (ih : ∀ T' x y z, ShapeWF T' → sizeOf x < N → sizeOf y < N → sizeOf z < N →
      AHasS O P (fieldShapesA P) Rep T' x → AHasS O P (fieldShapesA P) Rep T' y →
      AHasS O P (fieldShapesA P) Rep T' z → Tri O P x y z) :
    ∀ {us vs : List Value} {ts : List AShape}, (∀ t ∈ ts, ShapeWF t) →
      us.length = ts.length → vs.length = ts.length →
      (∀ p ∈ us.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ p ∈ vs.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ x ∈ us, sizeOf x < N) → (∀ x ∈ vs, sizeOf x < N) →
      listEqB (eqB O P) us vs = listEqB (eqB O P) vs us
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, [], _, _, hv, _, _, _, _ => by cases hv
  | [], _ :: _, _ :: _, _, hu, _, _, _, _, _ => by cases hu
  | _ :: _, _, [], _, hu, _, _, _, _, _ => by cases hu
  | _ :: _, [], _ :: _, _, _, hv, _, _, _, _ => by cases hv
  | a :: as, b :: bs, t :: ts, hwt, hu, hv, hus, hvs, su, sv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
    have d1 : listEqB (eqB O P) (a :: as) (b :: bs) = (eqB O P a b && listEqB (eqB O P) as bs) := rfl
    have d2 : listEqB (eqB O P) (b :: bs) (a :: as) = (eqB O P b a && listEqB (eqB O P) bs as) := rfl
    have tri := ih t a b a (hwt t List.mem_cons_self) (su a List.mem_cons_self)
      (sv b List.mem_cons_self) (su a List.mem_cons_self) (hus (a, t) List.mem_cons_self)
      (hvs (b, t) List.mem_cons_self) (hus (a, t) List.mem_cons_self)
    rw [d1, d2, (eqB_of_veq (tri.2.2.1 _ tri.veq)).symm,
      listEqB_symmA ih (fun x hx => hwt x (List.mem_cons_of_mem _ hx)) hu hv
        (fun p hp => hus p (List.mem_cons_of_mem _ hp))
        (fun p hp => hvs p (List.mem_cons_of_mem _ hp))
        (fun x hx => su x (List.mem_cons_of_mem _ hx))
        (fun x hx => sv x (List.mem_cons_of_mem _ hx))]

private theorem listEqB_euclA {N : Nat}
    (ih : ∀ T' x y z, ShapeWF T' → sizeOf x < N → sizeOf y < N → sizeOf z < N →
      AHasS O P (fieldShapesA P) Rep T' x → AHasS O P (fieldShapesA P) Rep T' y →
      AHasS O P (fieldShapesA P) Rep T' z → Tri O P x y z) :
    ∀ {us vs ws : List Value} {ts : List AShape}, (∀ t ∈ ts, ShapeWF t) →
      us.length = ts.length → vs.length = ts.length → ws.length = ts.length →
      (∀ p ∈ us.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ p ∈ vs.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ p ∈ ws.zip ts, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
      (∀ x ∈ us, sizeOf x < N) → (∀ x ∈ vs, sizeOf x < N) → (∀ x ∈ ws, sizeOf x < N) →
      listEqB (eqB O P) us vs = true →
      listEqB (eqB O P) us ws = listEqB (eqB O P) vs ws
  | [], [], [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], [], _ :: _, [], _, _, _, hw, _, _, _, _, _, _, _ => by cases hw
  | [], [], _ :: _, _ :: _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, [], _, _, hv, _, _, _, _, _, _, _, _ => by cases hv
  | [], _ :: _, _, _ :: _, _, hu, _, _, _, _, _, _, _, _, _ => by cases hu
  | _ :: _, _, _, [], _, hu, _, _, _, _, _, _, _, _, _ => by cases hu
  | _ :: _, [], _, _ :: _, _, _, hv, _, _, _, _, _, _, _, _ => by cases hv
  | _ :: _, _ :: _, [], _ :: _, _, _, _, hw, _, _, _, _, _, _, _ => by cases hw
  | a :: as, b :: bs, c :: cs, t :: ts, hwt, hu, hv, hw, hus, hvs, hws, su, sv, sw, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv hw
    have d1 : listEqB (eqB O P) (a :: as) (b :: bs) = (eqB O P a b && listEqB (eqB O P) as bs) := rfl
    have d2 : listEqB (eqB O P) (a :: as) (c :: cs) = (eqB O P a c && listEqB (eqB O P) as cs) := rfl
    have d3 : listEqB (eqB O P) (b :: bs) (c :: cs) = (eqB O P b c && listEqB (eqB O P) bs cs) := rfl
    rw [d1, Bool.and_eq_true] at h
    have tri := ih t a b c (hwt t List.mem_cons_self) (su a List.mem_cons_self)
      (sv b List.mem_cons_self) (sw c List.mem_cons_self) (hus (a, t) List.mem_cons_self)
      (hvs (b, t) List.mem_cons_self) (hws (c, t) List.mem_cons_self)
    have hab : Veq O P a b true := by have := tri.veq; rwa [h.1] at this
    have hac : Veq O P a c (eqB O P a c) :=
      (ih t a c a (hwt t List.mem_cons_self) (su a List.mem_cons_self)
        (sw c List.mem_cons_self) (su a List.mem_cons_self) (hus (a, t) List.mem_cons_self)
        (hws (c, t) List.mem_cons_self) (hus (a, t) List.mem_cons_self)).veq
    rw [d2, d3, (eqB_of_veq (tri.2.2.2 hab _ hac)).symm,
      listEqB_euclA ih (fun x hx => hwt x (List.mem_cons_of_mem _ hx)) hu hv hw
        (fun p hp => hus p (List.mem_cons_of_mem _ hp))
        (fun p hp => hvs p (List.mem_cons_of_mem _ hp))
        (fun p hp => hws p (List.mem_cons_of_mem _ hp))
        (fun x hx => su x (List.mem_cons_of_mem _ hx))
        (fun x hx => sv x (List.mem_cons_of_mem _ hx))
        (fun x hx => sw x (List.mem_cons_of_mem _ hx)) h.2]

/-- Under `Laws` and `SortsInhabited`, `Tri` holds on all triples of `AHasS` values of any
`AShape` whose constructor fields are `fieldShapesA P`. -/
theorem tri_belowA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P)) :
    ∀ N, ∀ (T : AShape), ShapeWF T → ∀ a b c, sizeOf a < N → sizeOf b < N → sizeOf c < N →
      AHasS O P (fieldShapesA P) Rep T a → AHasS O P (fieldShapesA P) Rep T b →
      AHasS O P (fieldShapesA P) Rep T c → Tri O P a b c := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro T hwf a b c sa sb sc ha hb hc
    have ihAll : ∀ T' x y z, ShapeWF T' → sizeOf x < N → sizeOf y < N → sizeOf z < N →
        AHasS O P (fieldShapesA P) Rep T' x → AHasS O P (fieldShapesA P) Rep T' y →
        AHasS O P (fieldShapesA P) Rep T' z → Tri O P x y z :=
      fun T' x y z hw' => ih T' hw' x y z
    cases ha with
    | base hk =>
      cases hb with | base hk' =>
      cases hc with | base hk'' =>
      exact tri_base hO.toSoundRest hk hk' hk''
    | @tuple ss xs hx hxs =>
      cases hb with | @tuple _ ys hy hys =>
      cases hc with | @tuple _ zs hz hzs =>
      simp only [ShapeWF] at hwf
      have hR := hO.toSoundRest
      have v : ∀ {us vs : List Value}, us.length = ss.length → vs.length = ss.length →
          (∀ p ∈ us.zip ss, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
          (∀ p ∈ vs.zip ss, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
          (∀ x ∈ us, sizeOf x < N) → (∀ x ∈ vs, sizeOf x < N) →
          Veq O P (.TupleV us) (.TupleV vs) (listEqB (eqB O P) us vs) := by
        intro us vs hu hv hus hvs su sv
        obtain ⟨M, hM⟩ := ev_values_eqA ihAll hR hwf hu hv hus hvs su sv
        exact ⟨M, fun m hm => by dsimp only; rw [ve_tuple hR]; exact hM m hm⟩
      have sx : ∀ x ∈ xs, sizeOf x < N := fun _ m => Nat.lt_of_lt_of_le (size_tuple m) (Nat.le_of_lt_succ sa)
      have sy : ∀ x ∈ ys, sizeOf x < N := fun _ m => Nat.lt_of_lt_of_le (size_tuple m) (Nat.le_of_lt_succ sb)
      have sz : ∀ x ∈ zs, sizeOf x < N := fun _ m => Nat.lt_of_lt_of_le (size_tuple m) (Nat.le_of_lt_succ sc)
      exact tri_of (v hx hy hxs hys sx sy) (v hx hx hxs hxs sx sx) (v hy hx hys hxs sy sx)
        (v hx hz hxs hzs sx sz) (v hy hz hys hzs sy sz)
        (listEqB_reflA ihAll hwf hx hxs sx) (listEqB_symmA ihAll hwf hx hy hxs hys sx sy)
        (listEqB_euclA ihAll hwf hx hy hz hxs hys hzs sx sy sz)
    | @set S _ xs hxs =>
      cases hb with | @set _ _ ys hys =>
      cases hc with | @set _ _ zs hzs =>
      simp only [ShapeWF] at hwf
      let C := fun x => AHasS O P (fieldShapesA P) Rep S x ∧ sizeOf x < N
      have hE : EquivOn C (eqB O P) :=
        equivOn_of fun x y z hx hy hz => ihAll S x y z hwf hx.2 hy.2 hz.2 hx.1 hy.1 hz.1
      have cx : ∀ x ∈ xs, C x := fun x hx => ⟨hxs x hx, Nat.lt_of_lt_of_le (size_set hx) (Nat.le_of_lt_succ sa)⟩
      have cy : ∀ x ∈ ys, C x := fun x hx => ⟨hys x hx, Nat.lt_of_lt_of_le (size_set hx) (Nat.le_of_lt_succ sb)⟩
      have cz : ∀ x ∈ zs, C x := fun x hx => ⟨hzs x hx, Nat.lt_of_lt_of_le (size_set hx) (Nat.le_of_lt_succ sc)⟩
      have v : ∀ {c1 c2 : Ty} {us vs : List Value}, (∀ x ∈ us, C x) → (∀ x ∈ vs, C x) →
          Veq O P (.SetV c1 us) (.SetV c2 vs) (setEqB (eqB O P) us vs) := by
        intro c1 c2 us vs cu cv
        have c : ∀ x ∈ us ++ vs, C x := fun x hx => (List.mem_append.1 hx).elim (cu x) (cv x)
        exact veq_set hO.toSoundRest (eqB O P) fun x hx y hy =>
          (ihAll S x y x hwf (c x hx).2 (c y hy).2 (c x hx).2 (c x hx).1 (c y hy).1 (c x hx).1).veq
      exact tri_of (v cx cy) (v cx cx) (v cy cx) (v cx cz) (v cy cz) (setEqB_refl hE cx)
        (setEqB_symm _ _) (setEqB_eucl hE cx cy cz)
    | @bag S _ xs hxs dx =>
      cases hb with | @bag _ _ ys hys dy =>
      cases hc with | @bag _ _ zs hzs dz =>
      simp only [ShapeWF] at hwf
      let C := fun x => AHasS O P (fieldShapesA P) Rep S x ∧ sizeOf x < N
      have hE : EquivOn C (eqB O P) :=
        equivOn_of fun x y z hx hy hz => ihAll S x y z hwf hx.2 hy.2 hz.2 hx.1 hy.1 hz.1
      have cx : BagIn C xs := fun x n hx => ⟨hxs x n hx, Nat.lt_of_lt_of_le (size_bag hx) (Nat.le_of_lt_succ sa)⟩
      have cy : BagIn C ys := fun x n hx => ⟨hys x n hx, Nat.lt_of_lt_of_le (size_bag hx) (Nat.le_of_lt_succ sb)⟩
      have cz : BagIn C zs := fun x n hx => ⟨hzs x n hx, Nat.lt_of_lt_of_le (size_bag hx) (Nat.le_of_lt_succ sc)⟩
      have v : ∀ {c1 c2 : Ty} {us vs : List BagEntry}, BagIn C us → BagIn C vs →
          Veq O P (.BagV c1 us) (.BagV c2 vs) (bagEqB (eqB O P) us vs) := by
        intro c1 c2 us vs cu cv
        have c : ∀ x ∈ bag_elems us ++ bag_elems vs, C x := fun x hx =>
          (List.mem_append.1 hx).elim (fun h => let ⟨n, hn⟩ := mem_bag_elems' h; cu x n hn)
            (fun h => let ⟨n, hn⟩ := mem_bag_elems' h; cv x n hn)
        exact veq_bag hO.toSoundRest (eqB O P) fun x hx y hy =>
          (ihAll S x y x hwf (c x hx).2 (c y hy).2 (c x hx).2 (c x hx).1 (c y hy).1 (c x hx).1).veq
      exact tri_of (v cx cy) (v cx cx) (v cy cx) (v cx cz) (v cy cz)
        (bagEqB_refl hE cx (bagDistinct_of hO dx)) (bagEqB_symm _ _)
        (bagEqB_eucl hE cx cy cz (bagDistinct_of hO dx) (bagDistinct_of hO dy) (bagDistinct_of hO dz))
    | @map kt kt1 vt1 K W xs d1 kx wx hd1 i1 =>
      cases hb with | @map _ kt2 vt2 _ _ ys d2 ky wy hd2 i2 =>
      cases hc with | @map _ kt3 vt3 _ _ zs d3 kz wz hd3 i3 =>
      simp only [ShapeWF] at hwf
      obtain ⟨hKeq, hwk, hww⟩ := hwf
      let CK := fun x => AHasS O P (fieldShapesA P) Rep K x ∧ sizeOf x < N
      let CV := fun x => AHasS O P (fieldShapesA P) Rep W x ∧ sizeOf x < N
      have hK : EquivOn CK (eqB O P) :=
        equivOn_of fun x y z hx hy hz => ihAll K x y z hwk hx.2 hy.2 hz.2 hx.1 hy.1 hz.1
      have hV : EquivOn CV (eqB O P) :=
        equivOn_of fun x y z hx hy hz => ihAll W x y z hww hx.2 hy.2 hz.2 hx.1 hy.1 hz.1
      have hB : Bound CK (eqB O P) (progKeyN P kt) := fun n hn L hL hd =>
        bound_ahasS hO hS kt n hn L (fun x hx => by rw [← hKeq]; exact (hL x hx).1) hd
      have c1 : CountIs P kt1 (progKeyN P kt) := countIs_progKeyN_of_keyOkA hO hS i1
      have c2 : CountIs P kt2 (progKeyN P kt) := countIs_progKeyN_of_keyOkA hO hS i2
      have mi : ∀ {us : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ us → CK x) →
          (∀ x v, MapEntry.MapEntry x v ∈ us → CV v) → MapIn CK CV us :=
        fun hk hv x v hm => ⟨hk x v hm, hv x v hm⟩
      have cx := mi (fun x v m => ⟨kx x v m, Nat.lt_of_lt_of_le (size_map_key m) (Nat.le_of_lt_succ sa)⟩)
        (fun x v m => ⟨wx x v m, Nat.lt_of_lt_of_le (size_map_val m) (Nat.le_of_lt_succ sa)⟩)
      have cy := mi (fun x v m => ⟨ky x v m, Nat.lt_of_lt_of_le (size_map_key m) (Nat.le_of_lt_succ sb)⟩)
        (fun x v m => ⟨wy x v m, Nat.lt_of_lt_of_le (size_map_val m) (Nat.le_of_lt_succ sb)⟩)
      have cz := mi (fun x v m => ⟨kz x v m, Nat.lt_of_lt_of_le (size_map_key m) (Nat.le_of_lt_succ sc)⟩)
        (fun x v m => ⟨wz x v m, Nat.lt_of_lt_of_le (size_map_val m) (Nat.le_of_lt_succ sc)⟩)
      have h1 : CV d1 := ⟨hd1, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sa)⟩
      have h2 : CV d2 := ⟨hd2, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sb)⟩
      have h3 : CV d3 := ⟨hd3, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sc)⟩
      have v : ∀ {a1 b1 a2 b2 : Ty} {us vs : List MapEntry} {e1 e2 : Value}, MapIn CK CV us →
          MapIn CK CV vs → CV e1 → CV e2 → CountIs P a1 (progKeyN P kt) →
          Veq O P (.MapV a1 b1 us e1) (.MapV a2 b2 vs e2)
            (mapEqC (eqB O P) (progKeyN P kt) us e1 vs e2) := by
        intro a1 b1 a2 b2 us vs e1 e2 cu cv ce1 ce2 ia
        have ck : ∀ x v, MapEntry.MapEntry x v ∈ us ++ vs → CK x := fun x v hm =>
          (List.mem_append.1 hm).elim (fun h => (cu x v h).1) (fun h => (cv x v h).1)
        have cw : ∀ x, MapVal (us ++ vs) e1 x ∨ MapVal (us ++ vs) e2 x → CV x := by
          rintro x ((rfl | ⟨k, hk⟩) | (rfl | ⟨k, hk⟩))
          · exact ce1
          · exact (List.mem_append.1 hk).elim (fun h => (cu k x h).2) (fun h => (cv k x h).2)
          · exact ce2
          · exact (List.mem_append.1 hk).elim (fun h => (cu k x h).2) (fun h => (cv k x h).2)
        exact veq_map hO.toSoundRest (eqB O P) ia
          (fun x _ hx y _ hy => (ihAll K x y x hwk (ck x _ hx).2 (ck y _ hy).2 (ck x _ hx).2
            (ck x _ hx).1 (ck y _ hy).1 (ck x _ hx).1).veq)
          (fun x y hx hy => (ihAll W x y x hww (cw x hx).2 (cw y hy).2 (cw x hx).2
            (cw x hx).1 (cw y hy).1 (cw x hx).1).veq)
      exact tri_of (v cx cy h1 h2 c1) (v cx cx h1 h1 c1) (v cy cx h2 h1 c2) (v cx cz h1 h3 c1)
        (v cy cz h2 h3 c2)
        (mapEqC_refl hV cx h1) (mapEqC_symm hK hV hB cx cy h1 h2)
        (mapEqC_eucl hK hV hB cx cy cz h1 h2 h3)
    | @adt s c1 tps ss1 xs hs1 he1 hf1 hx hxs =>
      cases hb with
      | quot hs2 he2 _ =>
        have := (sort_equality_same hs2 hs1).trans he1; rw [he2] at this; cases this
      | @adt _ c2 _ ss2 ys hs2 he2 hf2 hy hys =>
      cases hc with
      | quot hs3 he3 _ =>
        have := (sort_equality_same hs3 hs1).trans he1; rw [he3] at this; cases this
      | @adt _ c3 _ ss3 zs hs3 he3 hf3 hz hzs =>
      have hR := hO.toSoundRest
      have wfF : ∀ {d : Id} {ts : List AShape}, fieldShapesA P d tps = some ts → ∀ t ∈ ts, ShapeWF t := by
        intro d ts hf t ht
        simp only [fieldShapesA, Option.map_eq_some_iff] at hf
        obtain ⟨tys, _, rfl⟩ := hf
        rw [shapeAA_map] at ht
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 ht
        exact shapeWF_shapeTA u
      have v : ∀ {d1 d2 : Id} {ts1 ts2 : List AShape} {us vs : List Value},
          sort_equality P d1 = none → fieldShapesA P d1 tps = some ts1 →
          fieldShapesA P d2 tps = some ts2 → us.length = ts1.length → vs.length = ts2.length →
          (∀ p ∈ us.zip ts1, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
          (∀ p ∈ vs.zip ts2, AHasS O P (fieldShapesA P) Rep p.2 p.1) →
          (∀ x ∈ us, sizeOf x < N) → (∀ x ∈ vs, sizeOf x < N) →
          Veq O P (.ADTV d1 tps us) (.ADTV d2 tps vs)
            (if d1 = d2 then listEqB (eqB O P) us vs else false) := by
        intro d1 d2 ts1 ts2 us vs he hf1' hf2' hu hv hus hvs su sv
        by_cases hd : d1 = d2
        · subst hd
          rw [hf1'] at hf2'; cases hf2'
          obtain ⟨M, hM⟩ := ev_values_eqA ihAll hR (wfF hf1') hu hv hus hvs su sv
          exact ⟨M, fun m hm => by dsimp only; simp only [ve_adt_none hR he, ite_true]; exact hM m hm⟩
        · exact ev_const fun m => by simp only [ve_adt_none hR he, hd, ite_false]
      have sx : ∀ x ∈ xs, sizeOf x < N := fun _ m => Nat.lt_of_lt_of_le (size_adt m) (Nat.le_of_lt_succ sa)
      have sy : ∀ x ∈ ys, sizeOf x < N := fun _ m => Nat.lt_of_lt_of_le (size_adt m) (Nat.le_of_lt_succ sb)
      have sz : ∀ x ∈ zs, sizeOf x < N := fun _ m => Nat.lt_of_lt_of_le (size_adt m) (Nat.le_of_lt_succ sc)
      refine tri_of (v he1 hf1 hf2 hx hy hxs hys sx sy) (v he1 hf1 hf1 hx hx hxs hxs sx sx)
        (v he2 hf2 hf1 hy hx hys hxs sy sx) (v he1 hf1 hf3 hx hz hxs hzs sx sz)
        (v he2 hf2 hf3 hy hz hys hzs sy sz)
        (by simp [listEqB_reflA ihAll (wfF hf1) hx hxs sx]) ?_ ?_
      · by_cases hd : c1 = c2
        · subst hd; rw [hf1] at hf2; cases hf2
          simp only [ite_true]; exact listEqB_symmA ihAll (wfF hf1) hx hy hxs hys sx sy
        · simp [hd, Ne.symm hd]
      · intro h
        by_cases hd : c1 = c2
        · subst hd; rw [hf1] at hf2; cases hf2
          simp only [ite_true] at h ⊢
          by_cases hd' : c1 = c3
          · subst hd'; rw [hf1] at hf3; cases hf3
            simp only [ite_true]; exact listEqB_euclA ihAll (wfF hf1) hx hy hz hxs hys hzs sx sy sz h
          · simp [hd']
        · simp [hd] at h
    | quot hs1 he1 hx =>
      cases hb with
      | adt hs2 he2 _ _ _ =>
        have := (sort_equality_same hs1 hs2).trans he2; rw [he1] at this; cases this
      | quot hs2 he2 hy =>
        cases hc with
        | adt hs3 he3 _ _ _ =>
          have := (sort_equality_same hs1 hs3).trans he3; rw [he1] at this; cases this
        | quot hs3 he3 hz =>
          exact tri_quot hO hL hs1 hs2 hs3 he1 he2 he3 hx hy hz

theorem tri_of_ahasS (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {T : AShape} (hwf : ShapeWF T) {a b c : Value}
    (ha : AHasS O P (fieldShapesA P) Rep T a) (hb : AHasS O P (fieldShapesA P) Rep T b)
    (hc : AHasS O P (fieldShapesA P) Rep T c) : Tri O P a b c :=
  tri_belowA hO hL hS (sizeOf a + sizeOf b + sizeOf c + 1) T hwf a b c
    (by omega) (by omega) (by omega) ha hb hc

theorem veq_totalA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {T : AShape} (hwf : ShapeWF T) {a b : Value}
    (ha : AHasS O P (fieldShapesA P) Rep T a) (hb : AHasS O P (fieldShapesA P) Rep T b) :
    ∃ r, Veq O P a b r :=
  (tri_of_ahasS hO hL hS hwf ha hb ha).1

theorem veq_reflA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {T : AShape} (hwf : ShapeWF T) {a : Value}
    (ha : AHasS O P (fieldShapesA P) Rep T a) : Veq O P a a true :=
  (tri_of_ahasS hO hL hS hwf ha ha ha).2.1

theorem veq_symmA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {T : AShape} (hwf : ShapeWF T) {a b : Value} {r : Bool}
    (ha : AHasS O P (fieldShapesA P) Rep T a) (hb : AHasS O P (fieldShapesA P) Rep T b)
    (h : Veq O P a b r) : Veq O P b a r :=
  (tri_of_ahasS hO hL hS hwf ha hb ha).2.2.1 r h

theorem veq_euclA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {T : AShape} (hwf : ShapeWF T) {a b c : Value} {r : Bool}
    (ha : AHasS O P (fieldShapesA P) Rep T a) (hb : AHasS O P (fieldShapesA P) Rep T b)
    (hc : AHasS O P (fieldShapesA P) Rep T c)
    (h1 : Veq O P a b true) (h2 : Veq O P a c r) : Veq O P b c r :=
  (tri_of_ahasS hO hL hS hwf ha hb hc).2.2.2 h1 r h2

theorem veq_transA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {T : AShape} (hwf : ShapeWF T) {a b c : Value}
    (ha : AHasS O P (fieldShapesA P) Rep T a) (hb : AHasS O P (fieldShapesA P) Rep T b)
    (hc : AHasS O P (fieldShapesA P) Rep T c)
    (h1 : Veq O P a b true) (h2 : Veq O P b c true) : Veq O P a c true :=
  veq_euclA hO hL hS hwf hb ha hc (veq_symmA hO hL hS hwf ha hb h1) h2

end TriA

/-! ## All-types comparable types `cmpTA` (no `keyT` restriction) -/

section CmpTA
variable (E : Bool → Id → Bool)

mutual
/-- Comparable types without any `keyT` / `infKey` / `finTy` / `sortFreeTy` restriction on map
keys: accepts **every** map whose key and value types are comparable. -/
def cmpTA (b : Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType ts => cmpAA b ts
  | .SetType u => cmpTA b u
  | .BagType u => cmpTA true u
  | .MapType u w => cmpTA b u && cmpTA b w
  | .ADTType s ts => E b s && cmpAA true ts
  | .RefinementType _ u _ => cmpTA b u
  | .SigmaType ps u => cmpPA b ps && cmpTA b u
  | .FunctionType _ _ | .PiType _ _ | .PropType => false
def cmpAA (b : Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpTA b t && cmpAA b ts
def cmpPA (b : Bool) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => cmpTA b t && cmpPA b ps
end

variable {E}

mutual
/-- `cmpTA` strictly generalizes `cmpT`. -/
theorem cmpTA_of_cmpT : ∀ {t : Ty} {b : Bool}, cmpT E b t = true → cmpTA E b t = true
  | .TupleType ts, b, h => cmpAA_of_cmpA (by simpa [cmpT] using h)
  | .SetType u, b, h => cmpTA_of_cmpT (t := u) (b := b) (by simpa [cmpT] using h)
  | .BagType u, _, h => cmpTA_of_cmpT (t := u) (b := true) (by simpa [cmpT] using h)
  | .MapType u w, b, h => by
    simp only [cmpT, cmpTA, Bool.and_eq_true] at h ⊢
    exact ⟨cmpTA_of_cmpT h.1.1, cmpTA_of_cmpT h.1.2⟩
  | .ADTType s ts, b, h => by
    simp only [cmpT, cmpTA, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, cmpAA_of_cmpA h.2⟩
  | .RefinementType _ u _, b, h => cmpTA_of_cmpT (t := u) (b := b) (by simpa [cmpT] using h)
  | .SigmaType ps u, b, h => by
    simp only [cmpT, cmpTA, Bool.and_eq_true] at h ⊢
    exact ⟨cmpPA_of_cmpP h.1, cmpTA_of_cmpT h.2⟩
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => rfl
theorem cmpAA_of_cmpA : ∀ {ts : List Ty} {b : Bool}, cmpA E b ts = true → cmpAA E b ts = true
  | [], _, _ => rfl
  | t :: ts, b, h => by
    simp only [cmpA, cmpAA, Bool.and_eq_true] at h ⊢
    exact ⟨cmpTA_of_cmpT h.1, cmpAA_of_cmpA h.2⟩
theorem cmpPA_of_cmpP : ∀ {ps : List Param} {b : Bool}, cmpP E b ps = true → cmpPA E b ps = true
  | [], _, _ => rfl
  | .Param _ t :: ps, b, h => by
    simp only [cmpP, cmpPA, Bool.and_eq_true] at h ⊢
    exact ⟨cmpTA_of_cmpT h.1, cmpPA_of_cmpP h.2⟩
end

theorem cmpAA_append {b : Bool} : ∀ {ts us : List Ty}, cmpAA E b ts = true → cmpAA E b us = true →
    cmpAA E b (append_types ts us) = true
  | [], _, _, h => h
  | t :: ts, us, h, h' => by
    simp only [cmpAA, append_types, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, cmpAA_append h.2 h'⟩

mutual
theorem cmpTA_erase : ∀ {t : Ty} {b : Bool}, cmpTA E b t = true → cmpTA E b (erase t) = true
  | .TupleType ts, b, h => by simp only [cmpTA, erase] at h ⊢; exact cmpAA_erase h
  | .SetType u, b, h => by simp only [cmpTA, erase] at h ⊢; exact cmpTA_erase h
  | .BagType u, b, h => by simp only [cmpTA, erase] at h ⊢; exact cmpTA_erase h
  | .MapType u w, b, h => by
    simp only [cmpTA, erase, Bool.and_eq_true] at h ⊢
    exact ⟨cmpTA_erase h.1, cmpTA_erase h.2⟩
  | .ADTType s ts, b, h => by
    simp only [cmpTA, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, cmpAA_erase h.2⟩
  | .RefinementType _ u _, b, h => by simp only [cmpTA, erase] at h ⊢; exact cmpTA_erase h
  | .SigmaType ps u, b, h => by
    simp only [cmpTA, erase, Bool.and_eq_true] at h ⊢
    exact cmpAA_append (cmpPA_erase h.1) (by simp only [cmpAA, cmpTA_erase h.2, Bool.and_true])
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => rfl
theorem cmpAA_erase : ∀ {ts : List Ty} {b : Bool}, cmpAA E b ts = true → cmpAA E b (erase_all ts) = true
  | [], _, _ => rfl
  | t :: ts, b, h => by
    simp only [cmpAA, erase_all, Bool.and_eq_true] at h ⊢; exact ⟨cmpTA_erase h.1, cmpAA_erase h.2⟩
theorem cmpPA_erase : ∀ {ps : List Param} {b : Bool}, cmpPA E b ps = true →
    cmpAA E b (erase_params ps) = true
  | [], _, _ => rfl
  | .Param _ t :: ps, b, h => by
    simp only [cmpAA, cmpPA, erase_params, Bool.and_eq_true] at h ⊢
    exact ⟨cmpTA_erase h.1, cmpPA_erase h.2⟩
end

end CmpTA

/-! ## All-types `AlikeA`, `MapRA`, `veq_map_iffA`, and `alike_mapA` -/

section AlikeA
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List AShape)}
  {Rep : Id → List Ty → Value → Prop}

/-- All-types map relation using `progKeyN P kt`. -/
structure MapRA (O : Oracle) (P : Program) (F : Id → List Ty → Option (List AShape))
    (Rep : Id → List Ty → Value → Prop) (kt : Ty) (K : AShape)
    (R : Value → Value → Prop) (xs : List MapEntry) (d : Value)
    (ys : List MapEntry) (d' : Value) : Prop where
  left : MapIn (AHasS O P F Rep K) (fun v => ∃ w, R v w) xs
  right : MapIn (AHasS O P F Rep K) (fun w => ∃ v, R v w) ys
  dflt : R d d' ∨ Cov (eqB O P) (progKeyN P kt) xs ys
  dl : ∃ w, R d w
  dr : ∃ v, R v d'
  get : ∀ k, AHasS O P F Rep K k → R (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys)

/-- Two values of an `AShape` that compare equal in `P`. -/
def AlikeA (O : Oracle) (P : Program) (F : Id → List Ty → Option (List AShape))
    (Rep : Id → List Ty → Value → Prop) (S : AShape) (a b : Value) : Prop :=
  AHasS O P F Rep S a ∧ AHasS O P F Rep S b ∧ Veq O P a b true

theorem veq_map_iffA (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {kt t u t' u' : Ty} {W : AShape} (hwf : ShapeWF W) {xs ys : List MapEntry} {d d' : Value}
    (ht : KeyOkA P kt t)
    (hx : MapIn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)))
      (AHasS O P (fieldShapesA P) Rep W) xs)
    (hy : MapIn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)))
      (AHasS O P (fieldShapesA P) Rep W) ys)
    (hd : AHasS O P (fieldShapesA P) Rep W d)
    (hd' : AHasS O P (fieldShapesA P) Rep W d') :
    Veq O P (.MapV t u xs d) (.MapV t' u' ys d') true ↔
      (eqB O P d d' = true ∨ Cov (eqB O P) (progKeyN P kt) xs ys) ∧
        ∀ k, AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)) k →
          eqB O P (mapGetB (eqB O P) k d xs) (mapGetB (eqB O P) k d' ys) = true := by
  have hwk : ShapeWF (shapeTA (erase kt)) := shapeWF_shapeTA _
  have hK : EquivOn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt))) (eqB O P) :=
    equivOn_of fun a b c ha hb hc => tri_of_ahasS hO hL hS hwk ha hb hc
  have val : ∀ a, MapVal (xs ++ ys) d a ∨ MapVal (xs ++ ys) d' a →
      AHasS O P (fieldShapesA P) Rep W a := by
    have m : ∀ a k, MapEntry.MapEntry k a ∈ xs ++ ys → AHasS O P (fieldShapesA P) Rep W a :=
      fun a k h => (List.mem_append.1 h).elim (fun h => (hx k a h).2) fun h => (hy k a h).2
    rintro a ((rfl | ⟨k, h⟩) | (rfl | ⟨k, h⟩))
    · exact hd
    · exact m a k h
    · exact hd'
    · exact m a k h
  have ky : ∀ x v, MapEntry.MapEntry x v ∈ xs ++ ys →
      AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)) x := fun x v h =>
    (List.mem_append.1 h).elim (fun h => (hx x v h).1) fun h => (hy x v h).1
  have h1 := veq_map hO.toSoundRest (eqB O P) (countIs_progKeyN_of_keyOkA hO hS ht)
    (kt := t) (vt := u) (kt' := t') (vt' := u') (xs := xs) (ys := ys) (d := d) (d' := d')
    (fun x v hx' y w hy' => (tri_of_ahasS hO hL hS hwk (ky x v hx') (ky y w hy') (ky x v hx')).veq)
    (fun a b ha hb => (tri_of_ahasS hO hL hS hwf (val a ha) (val b hb) (val a ha)).veq)
  rw [← mapEqC_iff hK (bound_ahasS hO hS kt) hx hy]
  exact ⟨fun h => veq_unique h1 h, fun h => by rwa [h] at h1⟩

theorem alikeA_map (hO : O.Sound) (hL : Laws O P Rep)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts P) (CountsSame.progCtors P))
    {kt t u t' u' : Ty} {W : AShape} (hwf : ShapeWF W) {xs ys : List MapEntry} {d d' : Value}
    (ht : KeyOkA P kt t) (ht' : KeyOkA P kt t') :
    AlikeA O P (fieldShapesA P) Rep (.map kt (shapeTA (erase kt)) W) (.MapV t u xs d) (.MapV t' u' ys d') ↔
      MapRA O P (fieldShapesA P) Rep kt (shapeTA (erase kt))
        (AlikeA O P (fieldShapesA P) Rep W) xs d ys d' := by
  constructor
  · rintro ⟨hx, hy, h⟩
    cases hx with | map kx vx dx _ =>
    cases hy with | map ky vy dy _ =>
    have mx : MapIn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)))
        (AHasS O P (fieldShapesA P) Rep W) xs := fun x v m => ⟨kx x v m, vx x v m⟩
    have my : MapIn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)))
        (AHasS O P (fieldShapesA P) Rep W) ys := fun x v m => ⟨ky x v m, vy x v m⟩
    obtain ⟨h1, h2⟩ := (veq_map_iffA hO hL hS hwf ht mx my dx dy).1 h
    have toA : ∀ {a b}, AHasS O P (fieldShapesA P) Rep W a →
        AHasS O P (fieldShapesA P) Rep W b → eqB O P a b = true →
        AlikeA O P (fieldShapesA P) Rep W a b := fun ha hb e =>
      ⟨ha, hb, by have := (tri_of_ahasS hO hL hS hwf ha hb ha).veq; rwa [e] at this⟩
    exact ⟨fun x v m => ⟨(mx x v m).1, v, (mx x v m).2, (mx x v m).2, veq_reflA hO hL hS hwf (mx x v m).2⟩,
      fun x v m => ⟨(my x v m).1, v, (my x v m).2, (my x v m).2, veq_reflA hO hL hS hwf (my x v m).2⟩,
      h1.imp (toA dx dy) id,
      ⟨d, dx, dx, veq_reflA hO hL hS hwf dx⟩,
      ⟨d', dy, dy, veq_reflA hO hL hS hwf dy⟩,
      fun k hk => toA (mapGetB_in dx mx) (mapGetB_in dy my) (h2 k hk)⟩
  · intro h
    have mx : MapIn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)))
        (AHasS O P (fieldShapesA P) Rep W) xs := fun x v m => let ⟨h1, _, h2⟩ := h.left x v m; ⟨h1, h2.1⟩
    have my : MapIn (AHasS O P (fieldShapesA P) Rep (shapeTA (erase kt)))
        (AHasS O P (fieldShapesA P) Rep W) ys := fun x v m => let ⟨h1, _, h2⟩ := h.right x v m; ⟨h1, h2.2.1⟩
    have dx := let ⟨_, hw⟩ := h.dl; hw.1
    have dy := let ⟨_, hw⟩ := h.dr; hw.2.1
    exact ⟨.map (fun x v m => (mx x v m).1) (fun x v m => (mx x v m).2) dx ht,
      .map (fun x v m => (my x v m).1) (fun x v m => (my x v m).2) dy ht',
      (veq_map_iffA hO hL hS hwf ht mx my dx dy).2
        ⟨h.dflt.imp (fun hd => eqB_of_veq hd.2.2) id, fun k hk => eqB_of_veq (h.get k hk).2.2⟩⟩

theorem alikeA_map_inv {kt : Ty} {K W : AShape} {a b : Value}
    (h : AlikeA O P F Rep (.map kt K W) a b) :
    ∃ t u xs d t' u' ys d', a = .MapV t u xs d ∧ b = .MapV t' u' ys d' ∧
      KeyOkA P kt t ∧ KeyOkA P kt t' := by
  obtain ⟨ha, hb, -⟩ := h
  cases ha with
  | map _ _ _ i1 => cases hb with | map _ _ _ i2 => exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, i1, i2⟩

end AlikeA

/-! ## All-types lowering `LowsA` and equality preservation under `CountBisim` / `SameOnBy` -/

section LowsA
variable (Ps : Program) (RK : Ty → Ty → Prop) (K : Id → Option Id) (Q : Value → Value → Prop)

/-- All-types value lowering: map key types are related by `RK : Ty → Ty → Prop` (typically from
`CountsSame.CountBisim` or `CountsSame.SameOnBy`) instead of `erase a = erase a'` and `inS false`. -/
inductive LowsA : Value → Value → Prop where
  | base {a : Value} {k : Kind} : baseKind a = some k → LowsA a a
  | tuple {ps : List (Value × Value)} : (∀ p ∈ ps, LowsA p.1 p.2) →
      LowsA (.TupleV (ps.map (·.1))) (.TupleV (ps.map (·.2)))
  | set {b b' : Ty} {ps : List (Value × Value)} : (∀ p ∈ ps, LowsA p.1 p.2) →
      LowsA (.SetV b (ps.map (·.1))) (.SetV b' (ps.map (·.2)))
  | bag {b b' : Ty} {ps : List ((Value × Value) × Int)} : (∀ p ∈ ps, LowsA p.1.1 p.1.2) →
      LowsA (.BagV b (bagL ps)) (.BagV b' (bagR ps))
  | map {a b a' b' : Ty} {ps : List ((Value × Value) × (Value × Value))} {d d' : Value} :
      (∀ p ∈ ps, LowsA p.1.1 p.1.2) → (∀ p ∈ ps, LowsA p.2.1 p.2.2) → LowsA d d' →
      RK (erase a) (erase a') →
      LowsA (.MapV a b (mapL ps) d) (.MapV a' b' (mapR ps) d')
  | adt {c c' : Id} {tps tps' : List Ty} {ps : List (Value × Value)} :
      sort_equality Ps c = none → K c = some c' → (∀ p ∈ ps, LowsA p.1 p.2) →
      LowsA (.ADTV c tps (ps.map (·.1))) (.ADTV c' tps' (ps.map (·.2)))
  | quot {c f : Id} {tps : List Ty} {x : Value} {a' : Value} :
      sort_equality Ps c = some f → Q (.ADTV c tps [x]) a' → LowsA (.ADTV c tps [x]) a'

variable {Ps RK K Q}

theorem LowsA.quot_inv {a a' : Value} (h : LowsA Ps RK K Q a a') {c f : Id} {tps : List Ty}
    {x : Value} (ha : a = .ADTV c tps [x]) (he : sort_equality Ps c = some f) : Q a a' := by
  cases h with
  | base hk => subst ha; simp [baseKind] at hk
  | adt h0 => injection ha with e; subst e; rw [he] at h0; cases h0
  | quot _ hq => exact hq
  | _ => cases ha

private theorem zip_shapeAS {R : AShape → Value → Prop} {ps qs : List (Value × Value)}
    {ss : List AShape} (h1 : (ps.map (·.1)).length = ss.length)
    (h2 : (qs.map (·.1)).length = ss.length)
    (hp : ∀ p ∈ (ps.map (·.1)).zip ss, R p.2 p.1) (hq : ∀ p ∈ (qs.map (·.1)).zip ss, R p.2 p.1) :
    ∀ r ∈ ps.zip qs, ∃ S, R S r.1.1 ∧ R S r.2.1 := fun r hr =>
  zip_common h1 h2 hp hq (r.1.1, r.2.1) (by
    rw [List.zip_map]; exact List.mem_map.2 ⟨r, hr, rfl⟩)

/-- `Q` keeps equality on `AHasS` quotient values. -/
def KeepsEqA (O : Oracle) (Ps P : Program) (F : Id → List Ty → Option (List AShape))
    (Rep : Id → List Ty → Value → Prop) (Q : Value → Value → Prop) : Prop :=
  ∀ s tps a a' b b', AHasS O Ps F Rep (.adt s tps) a → AHasS O Ps F Rep (.adt s tps) b →
    Q a a' → Q b b' → Agree O Ps P a a' b b'

def KeepsEqABelow (O : Oracle) (Ps P : Program) (F : Id → List Ty → Option (List AShape))
    (Rep : Id → List Ty → Value → Prop) (Q : Value → Value → Prop) (N : Nat) : Prop :=
  ∀ s tps a a' b b', sizeOf a' < N → sizeOf b' < N →
    AHasS O Ps F Rep (.adt s tps) a → AHasS O Ps F Rep (.adt s tps) b →
    Q a a' → Q b b' → Agree O Ps P a a' b b'

theorem KeepsEqA.below {O : Oracle} {P : Program} {F : Id → List Ty → Option (List AShape)}
    {Rep : Id → List Ty → Value → Prop} (h : KeepsEqA O Ps P F Rep Q) (N : Nat) :
    KeepsEqABelow O Ps P F Rep Q N :=
  fun s tps _ _ _ _ _ _ => h s tps _ _ _ _

theorem KeepsEqABelow.le {O : Oracle} {P : Program} {F : Id → List Ty → Option (List AShape)}
    {Rep : Id → List Ty → Value → Prop} {N M : Nat}
    (h : KeepsEqABelow O Ps P F Rep Q M) (hN : N ≤ M) :
    KeepsEqABelow O Ps P F Rep Q N :=
  fun s tps _ _ _ _ ha hb => h s tps _ _ _ _ (Nat.lt_of_lt_of_le ha hN) (Nat.lt_of_lt_of_le hb hN)

/-- All-types lowering preserves comparison across **every** shape under `CountsSame.CountBisim`
(supporting renamed/monomorphized/recursive ADTs, finite and infinite sorts, reordered
constructors, quotients, sets, maps, tuples, floats, and all primitives). -/
theorem lowsA_veq_below {O : Oracle} {P : Program} {F : Id → List Ty → Option (List AShape)}
    {Rep : Id → List Ty → Value → Prop} (hO : O.SoundRest)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts Ps) (CountsSame.progCtors Ps))
    (hO' : O.Sound)
    (H : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) RK)
    (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ (N : Nat) (_ : KeepsEqABelow O Ps P F Rep Q N) (T : AShape) (a a' b b' : Value),
      sizeOf a' < N → sizeOf b' < N →
      AHasS O Ps F Rep T a → AHasS O Ps F Rep T b →
      LowsA Ps RK K Q a a' → LowsA Ps RK K Q b b' →
      Agree O Ps P a a' b b'
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, hQ, T, a, a', b, b', sa, sb, ha, hb, la, lb => by
    have ih := lowsA_veq_below hO hS hO' H hne hK N (hQ.le (Nat.le_succ N))
    cases ha with
    | base hk =>
      cases hb with | base hk' =>
      cases la <;> try (simp [baseKind] at hk; done)
      cases lb <;> try (simp [baseKind] at hk'; done)
      exact ⟨_, ev_const fun m => ve_base hO hk hk' m, ev_const fun m => ve_base hO hk hk' m⟩
    | tuple hx hxs =>
      cases hb with | tuple hy hys =>
      cases la with
      | base h => simp [baseKind] at h
      | @tuple ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @tuple qs lq =>
      obtain ⟨r, h1, h2⟩ := agree_values (Ps := Ps) (P := P) hO (by simpa using hx.trans hy.symm)
        fun r hr => by
          obtain ⟨S, s1, s2⟩ := zip_shapeAS hx hy hxs hys r hr
          have m := List.of_mem_zip (a := r.1) (b := r.2) hr
          exact ih S _ _ _ _ (Nat.lt_of_lt_of_le (size_tuple (mem_snd m.1)) (Nat.le_of_lt_succ sa))
            (Nat.lt_of_lt_of_le (size_tuple (mem_snd m.2)) (Nat.le_of_lt_succ sb)) s1 s2
            (lp _ m.1) (lq _ m.2)
      exact ⟨r, by simpa only [Veq, ve_tuple hO] using h1, by simpa only [Veq, ve_tuple hO] using h2⟩
    | @set S _ _ hxs =>
      cases hb with | set hys =>
      cases la with
      | base h => simp [baseKind] at h
      | @set _ _ ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @set _ _ qs lq =>
      have good : ∀ p ∈ ps ++ qs, AHasS O Ps F Rep S p.1 ∧ sizeOf p.2 < N ∧ LowsA Ps RK K Q p.1 p.2 := by
        intro p hp
        rcases List.mem_append.1 hp with h | h
        · exact ⟨hxs _ (mem_fst h),
            Nat.lt_of_lt_of_le (size_set (mem_snd h)) (Nat.le_of_lt_succ sa), lp p h⟩
        · exact ⟨hys _ (mem_fst h),
            Nat.lt_of_lt_of_le (size_set (mem_snd h)) (Nat.le_of_lt_succ sb), lq p h⟩
      have ag : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1 p.2 q.1 q.2 := fun p hp q hq => by
        obtain ⟨p1, p2, p3⟩ := good p hp
        obtain ⟨q1, q2, q3⟩ := good q hq
        exact ih S _ _ _ _ p2 q2 p1 q1 p3 q3
      refine ⟨_, veq_set hO (eqB O Ps) ?_, ?_⟩
      · intro x hx y hy
        rw [← List.map_append] at hx hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact (ag p hp q hq).left
      · rw [setEqB_map (fun p hp q hq => (ag p (List.mem_append_left _ hp) q
            (List.mem_append_right _ hq)).eq)
          (fun q hq p hp => (ag q (List.mem_append_right _ hq) p (List.mem_append_left _ hp)).eq)]
        refine veq_set hO (eqB O P) fun x hx y hy => ?_
        rw [← List.map_append] at hx hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact (ag p hp q hq).right
    | @bag S _ _ hxs _ =>
      cases hb with | bag hys _ =>
      cases la with
      | base h => simp [baseKind] at h
      | @bag _ _ ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @bag _ _ qs lq =>
      have good : ∀ p ∈ ps ++ qs,
          AHasS O Ps F Rep S p.1.1 ∧ sizeOf p.1.2 < N ∧ LowsA Ps RK K Q p.1.1 p.1.2 := by
        intro p hp
        rcases List.mem_append.1 hp with h | h
        · have m : BagEntry.BagEntry p.1.1 p.2 ∈ bagL ps := List.mem_map.2 ⟨p, h, rfl⟩
          have m' : BagEntry.BagEntry p.1.2 p.2 ∈ bagR ps := List.mem_map.2 ⟨p, h, rfl⟩
          exact ⟨hxs _ _ m, Nat.lt_of_lt_of_le (size_bag m') (Nat.le_of_lt_succ sa), lp p h⟩
        · have m : BagEntry.BagEntry p.1.1 p.2 ∈ bagL qs := List.mem_map.2 ⟨p, h, rfl⟩
          have m' : BagEntry.BagEntry p.1.2 p.2 ∈ bagR qs := List.mem_map.2 ⟨p, h, rfl⟩
          exact ⟨hys _ _ m, Nat.lt_of_lt_of_le (size_bag m') (Nat.le_of_lt_succ sb), lq p h⟩
      have ag : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1.1 p.1.2 q.1.1 q.1.2 :=
        fun p hp q hq => by
          obtain ⟨p1, p2, p3⟩ := good p hp
          obtain ⟨q1, q2, q3⟩ := good q hq
          exact ih S _ _ _ _ p2 q2 p1 q1 p3 q3
      have fL : ∀ x ∈ bag_elems (bagL ps) ++ bag_elems (bagL qs), ∃ p ∈ ps ++ qs, p.1.1 = x := by
        intro x hx
        rcases List.mem_append.1 hx with h | h <;> obtain ⟨n, hn⟩ := mem_bag_elems' h <;>
          obtain ⟨p, hp, e⟩ := List.mem_map.1 hn <;> cases e
        · exact ⟨p, List.mem_append_left _ hp, rfl⟩
        · exact ⟨p, List.mem_append_right _ hp, rfl⟩
      have fR : ∀ x ∈ bag_elems (bagR ps) ++ bag_elems (bagR qs), ∃ p ∈ ps ++ qs, p.1.2 = x := by
        intro x hx
        rcases List.mem_append.1 hx with h | h <;> obtain ⟨n, hn⟩ := mem_bag_elems' h <;>
          obtain ⟨p, hp, e⟩ := List.mem_map.1 hn <;> cases e
        · exact ⟨p, List.mem_append_left _ hp, rfl⟩
        · exact ⟨p, List.mem_append_right _ hp, rfl⟩
      refine ⟨_, veq_bag hO (eqB O Ps) ?_, ?_⟩
      · intro x hx y hy
        obtain ⟨p, hp, rfl⟩ := fL x hx
        obtain ⟨q, hq, rfl⟩ := fL y hy
        exact (ag p hp q hq).left
      · have e : bagEqB (eqB O Ps) (bagL ps) (bagL qs) = bagEqB (eqB O P) (bagR ps) (bagR qs) := by
          unfold bagEqB
          rw [subBagB_map fun p hp q hq =>
              (ag q (List.mem_append_right _ hq) p (List.mem_append_left _ hp)).eq,
            subBagB_map fun p hp q hq =>
              (ag q (List.mem_append_left _ hq) p (List.mem_append_right _ hp)).eq]
        rw [e]
        refine veq_bag hO (eqB O P) fun x hx y hy => ?_
        obtain ⟨p, hp, rfl⟩ := fR x hx
        obtain ⟨q, hq, rfl⟩ := fR y hy
        exact (ag p hp q hq).right
    | @map kt kt1 _ A B _ d kx vx hd i1 =>
      cases hb with | @map _ kt2 _ _ _ _ f ky vy hf i2 =>
      cases la with
      | base h => simp [baseKind] at h
      | @map _ _ _ _ ps _ d' lkp lvp ld hR1 =>
      cases lb with
      | base h => simp [baseKind] at h
      | @map _ _ _ _ qs _ f' lkq lvq lf _ =>
      have goodK : ∀ p ∈ ps ++ qs, AHasS O Ps F Rep A p.1.1 ∧ sizeOf p.1.2 < N ∧ LowsA Ps RK K Q p.1.1 p.1.2 := by
        intro p hp
        rcases List.mem_append.1 hp with h | h
        · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL ps := List.mem_map.2 ⟨p, h, rfl⟩
          have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR ps := List.mem_map.2 ⟨p, h, rfl⟩
          exact ⟨kx _ _ m, Nat.lt_of_lt_of_le (size_map_key m') (Nat.le_of_lt_succ sa), lkp p h⟩
        · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL qs := List.mem_map.2 ⟨p, h, rfl⟩
          have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR qs := List.mem_map.2 ⟨p, h, rfl⟩
          exact ⟨ky _ _ m, Nat.lt_of_lt_of_le (size_map_key m') (Nat.le_of_lt_succ sb), lkq p h⟩
      let W : Value × Value → Prop := fun w => w = (d, d') ∨ w = (f, f') ∨ ∃ p ∈ ps ++ qs, w = p.2
      have goodV : ∀ w, W w → AHasS O Ps F Rep B w.1 ∧ sizeOf w.2 < N ∧ LowsA Ps RK K Q w.1 w.2 := by
        rintro w (rfl | rfl | ⟨p, hp, rfl⟩)
        · exact ⟨hd, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sa), ld⟩
        · exact ⟨hf, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sb), lf⟩
        · rcases List.mem_append.1 hp with h | h
          · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL ps := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR ps := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨vx _ _ m, Nat.lt_of_lt_of_le (size_map_val m') (Nat.le_of_lt_succ sa), lvp p h⟩
          · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL qs := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR qs := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨vy _ _ m, Nat.lt_of_lt_of_le (size_map_val m') (Nat.le_of_lt_succ sb), lvq p h⟩
      exact lows_map_agree_bisim hO H (countIs_progKeyN_of_keyOkA hO' hS i1) hR1
        (fun p hp q hq => by
          obtain ⟨p1, p2, p3⟩ := goodK p hp
          obtain ⟨q1, q2, q3⟩ := goodK q hq
          exact ih A _ _ _ _ p2 q2 p1 q1 p3 q3)
        (fun v w hv hw => by
          obtain ⟨p1, p2, p3⟩ := goodV v hv
          obtain ⟨q1, q2, q3⟩ := goodV w hw
          exact ih B _ _ _ _ p2 q2 p1 q1 p3 q3)
    | @adt s c tps ss vs hs1 he1 hf1 hx hxs =>
      cases hb with
      | quot hs2 he2 _ =>
        have := (sort_equality_same hs2 hs1).trans he1; rw [he2] at this; cases this
      | @adt _ d _ ts ws hs2 he2 hf2 hy hys =>
      cases la with
      | base h => simp [baseKind] at h
      | quot h => rw [he1] at h; cases h
      | @adt _ c' _ _ ps _ kc lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | quot h => rw [he2] at h; cases h
      | @adt _ d' _ _ qs _ kd lq =>
      by_cases hcd : c = d
      · subst hcd
        rw [kc] at kd; cases kd
        rw [hf1] at hf2; cases hf2
        obtain ⟨r, h1, h2⟩ := agree_values (Ps := Ps) (P := P) hO (by simpa using hx.trans hy.symm)
          fun r hr => by
            obtain ⟨S, s1, s2⟩ := zip_shapeAS hx hy hxs hys r hr
            have m := List.of_mem_zip (a := r.1) (b := r.2) hr
            exact ih S _ _ _ _ (Nat.lt_of_lt_of_le (size_adt (mem_snd m.1)) (Nat.le_of_lt_succ sa))
              (Nat.lt_of_lt_of_le (size_adt (mem_snd m.2)) (Nat.le_of_lt_succ sb)) s1 s2
              (lp _ m.1) (lq _ m.2)
        exact ⟨r, by simpa only [Veq, ve_adt_none hO he1, ite_true] using h1,
          by simpa only [Veq, ve_adt_none hO (hne _), ite_true] using h2⟩
      · have hcd' : c' ≠ d' := fun h => hcd (hK c d c' kc (h ▸ kd))
        exact ⟨false, ev_const fun m => by simp only [ve_adt_none hO he1, hcd, ite_false],
          ev_const fun m => by simp only [ve_adt_none hO (hne _), hcd', ite_false]⟩
    | @quot s c f tps x hs1 he1 hx =>
      have hA : AHasS O Ps F Rep (.adt s tps) (.ADTV c tps [x]) := .quot hs1 he1 hx
      have qa := la.quot_inv rfl he1
      have hB := hb
      cases hb with
      | adt hs2 he2 _ _ _ =>
        have := (sort_equality_same hs1 hs2).trans he2; rw [he1] at this; cases this
      | @quot _ d g _ y hs2 he2 hy =>
      exact hQ s tps _ _ _ _ sa sb hA hB qa (lb.quot_inv rfl he2)

/-- All-types lowering preserves comparison across **every** shape under `CountsSame.CountBisim`. -/
theorem lowsA_veq {O : Oracle} {P : Program} {F : Id → List Ty → Option (List AShape)}
    {Rep : Id → List Ty → Value → Prop} (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts Ps) (CountsSame.progCtors Ps))
    (H : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) RK)
    (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hQ : KeepsEqA O Ps P F Rep Q)
    {T : AShape} {a a' b b' : Value} (ha : AHasS O Ps F Rep T a) (hb : AHasS O Ps F Rep T b)
    (la : LowsA Ps RK K Q a a') (lb : LowsA Ps RK K Q b b') : Agree O Ps P a a' b b' :=
  lowsA_veq_below hO.toSoundRest hS hO H hne hK (sizeOf a' + sizeOf b' + 1) (hQ.below _)
    T a a' b b' (by omega) (by omega) ha hb la lb

/-- `lowsA_veq` specialized to sort renaming `ρ` via `CountsSame.SameOnBy`. -/
theorem lowsA_veq_sameOnBy {O : Oracle} {P : Program} {F : Id → List Ty → Option (List AShape)}
    {Rep : Id → List Ty → Value → Prop} {ρ : Id → Id} {S : Id → Bool} (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts Ps) (CountsSame.progCtors Ps))
    (H : CountsSame.SameOnBy ρ S (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P))
    (C : CountsSame.Closed S (CountsSame.progCtors Ps))
    (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hQ : KeepsEqA O Ps P F Rep Q)
    {T : AShape} {a a' b b' : Value} (ha : AHasS O Ps F Rep T a) (hb : AHasS O Ps F Rep T b)
    (la : LowsA Ps (fun t t' => CountsSame.inS S t = true ∧ t' = CountsSame.renameTy ρ t) K Q a a')
    (lb : LowsA Ps (fun t t' => CountsSame.inS S t = true ∧ t' = CountsSame.renameTy ρ t) K Q b b') :
    Agree O Ps P a a' b b' :=
  lowsA_veq hO hS (CountsSame.sameOnBy_countBisim H C) hne hK hQ ha hb la lb

end LowsA

end Inox.Quotient
