/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.KnownTy
public import Inox.Joined.RankTy
public import Inox.Joined.PerSorts
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The sorts whose datatypes hold functions, that Inox types by the values of their parts

The datatypes of `knRSorts` are of `perSorts`, have no invariant and no equality of their own, and
the fields of their constructors are of `knRF`: type parameters, datatypes of `knRSorts` at such
types, tuples and functions of these, sets of these where sets are allowed, maps of keys of
`keyTy` to such values that the semantics compares with any value, and types of `knTy` without
type parameters. The fields are of at most the depth of their sort (`fnD`, `fnDepths`), which
counts the types of functions in their results as in their parameters, so a sort that comes back to
itself through the result of a function, as a stream does, is left out. The types of `knR` add
these datatypes to those of `knTy`. `Inox/Joined/PerKnown.lean` shows that Inox gives them exactly
to the values that are the same as themselves as functions.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-! ## The depth of the types of functions -/

mutual
/-- How deeply types of functions nest in the type, in their results as in their parameters, given
the depths `ρ` of the sorts. -/
def fnD (ρ : List (Id × Nat)) : Ty → Nat
  | .FunctionType Ts U => max (fnDs ρ Ts) (fnD ρ U) + 1
  | .TupleType Ts => fnDs ρ Ts
  | .ADTType s tps => rkS ρ s + fnDs ρ tps
  | .MapType _ V => fnD ρ V
  | .SetType T => fnD ρ T
  | _ => 0
/-- The greatest depth of the types. -/
def fnDs (ρ : List (Id × Nat)) : List Ty → Nat
  | [] => 0
  | T :: Ts => max (fnD ρ T) (fnDs ρ Ts)
end

/-- One step of the depths of the sorts: the greatest depth of their fields. -/
def fnDepthStep (cs : List Constructor) (ss : List ADTSort) (ρ : List (Id × Nat)) : List (Id × Nat) :=
  ss.map fun | .Sort s _ _ _ => (s, fnDs ρ (sortFieldTys cs s))

/-- `k` steps of the depths of the sorts. -/
def fnDepthsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List (Id × Nat) → List (Id × Nat)
  | 0, ρ => ρ
  | k + 1, ρ => fnDepthsIter cs ss k (fnDepthStep cs ss ρ)

/-- `fnDepthsIter`, which stops where a step changes nothing. -/
def fnDepthsIterOnce (cs : List Constructor) (ss : List ADTSort) (k : Nat) (ρ : List (Id × Nat)) :
    List (Id × Nat) :=
  iterFix (fnDepthStep cs ss) (· == ·) k ρ

@[csimp] theorem fnDepthsIter_eq_once : @fnDepthsIter = @fnDepthsIterOnce := by
  funext cs ss k ρ
  exact iterFix_eq (g := fnDepthsIter cs ss) (fun _ => rfl) (fun _ _ => rfl) (fun _ h => eq_of_beq h) k ρ

/-- The depths of the sorts: as many steps as there are sorts, and one more, from depth `0`. The
sorts of `knRSorts` have fields of at most their depths, which a sort that comes back to itself through
the result of a function, as a stream does, hasn't. -/
def fnDepths (cs : List Constructor) (ss : List ADTSort) : List (Id × Nat) :=
  fnDepthsIter cs ss (ss.length + 1) []

/-! ## The sorts of `knR` -/

mutual
/-- Types that the semantics compares with any value (`cmpK`) whatever types their type parameters
stand for: types of functions, tuples of these, and first-order types without type parameters whose maps have
keys of infinite types. -/
def cmpG (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType _ _ => true
  | .TupleType Ts => cmpGs cs ss Ts
  | T => Inox.Local.tpFree T && erasedB T && (foTy ss (foSorts cs ss) T && foKeys cs ss T)
/-- `cmpG` of each type. -/
def cmpGs (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => cmpG cs ss T && cmpGs cs ss Ts
end

/-- Types of `knTy` without type parameters and refinements. -/
def knFree (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  Inox.Local.tpFree T && erasedB T && knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T

mutual
/-- Types of the fields of the sorts of `K` whose type parameters are `X`: type parameters,
datatypes of the sorts of `K`, tuples and functions of these, with `st` sets of these, maps of keys
of `keyTy` to such values that the semantics compares with any value, and types of `knTy` without
type parameters. The maps have keys of infinite types whatever types the type parameters stand for
(`keyCTy`). -/
def knRF (st : Bool) (cs : List Constructor) (ss : List ADTSort) (K X : List Id) : Ty → Bool
  | .TypeParameter x => decide (x ∈ X)
  | .ADTType s tps => decide (s ∈ K) && sortAr ss s tps.length &&
      (keyCTys (keySorts cs ss) false tps && knRFs st cs ss K X tps)
  | .TupleType Ts => knRFs st cs ss K X Ts
  | .FunctionType Ts U => knRFs st cs ss K X Ts && knRF st cs ss K X U
  | .SetType T => knFree cs ss (.SetType T) || (st && (keyCTy (keySorts cs ss) false T && knRF st cs ss K X T))
  | .MapType A V => knFree cs ss (.MapType A V) ||
      (keyTy A && Inox.Local.tpFree A && cmpG cs ss V &&
        (keyCTy (keySorts cs ss) false (.MapType A V) && knRF st cs ss K X V))
  | T => knFree cs ss T
/-- `knRF` of each type. -/
def knRFs (st : Bool) (cs : List Constructor) (ss : List ADTSort) (K X : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => knRF st cs ss K X T && knRFs st cs ss K X Ts
end

/-- The sort `s` is one of `perSorts` without an invariant or an equality of its own, and the fields
of its constructors are of `knRF` given the sorts `K`, of at most its depth. -/
def knRSortOk (st : Bool) (cs : List Constructor) (ss : List ADTSort) (K : List Id) (s : Id) : Bool :=
  decide (s ∈ perSorts cs ss) && match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv eqf) => inv.isNone && eqf.isNone && cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all fun F =>
        knRF st cs ss K tparams F && decide (fnD (fnDepths cs ss) F ≤ rkS (fnDepths cs ss) s)
  | _ => false

/-- Removes, `k` times, the sorts of `K` that aren't `knRSortOk` given `K`. -/
def knRSortsIter (st : Bool) (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, K => K
  | k + 1, K => knRSortsIter st cs ss k (K.filter (knRSortOk st cs ss K))

/-- `knRSortOk`, given the sorts of `perSorts` and the depths `ρ` of the sorts. -/
def knRSortOkW (st : Bool) (cs : List Constructor) (ss : List ADTSort) (P : List Id) (ρ : List (Id × Nat))
    (K : List Id) (s : Id) : Bool :=
  decide (s ∈ P) && match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv eqf) => inv.isNone && eqf.isNone && cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all fun F =>
        knRF st cs ss K tparams F && decide (fnD ρ F ≤ rkS ρ s)
  | _ => false

/-- `knRSortsIter`, which reads the sorts and the depths that `knRSortOk` does once, and stops where a
round removes nothing. -/
def knRSortsIterOnce (st : Bool) (cs : List Constructor) (ss : List ADTSort) (k : Nat) (E : List Id) :
    List Id :=
  let P := perSorts cs ss
  let ρ := fnDepths cs ss
  filterIter (knRSortOkW st cs ss P ρ) k E

@[csimp] theorem knRSortsIter_eq_once : @knRSortsIter = @knRSortsIterOnce := by
  funext st cs ss k E
  exact filterIter_eq (ok := knRSortOk st cs ss) (g := knRSortsIter st cs ss) (fun _ => rfl)
    (fun _ _ => rfl) k E

/-- The sorts whose datatypes `knR` takes: the greatest set of sorts that are `knRSortOk` given it,
computed from `perSorts`, and checked. -/
def knRSorts (st : Bool) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let K := knRSortsIter st cs ss (ss.length + 1) (perSorts cs ss)
  if K.all (knRSortOk st cs ss K) then K else []

mutual
/-- Types of `knTy`, datatypes of `knRSorts` at such types, maps of keys of `keyTy` to values of
such types that the semantics compares with any value, tuples and functions of these, and, with
`st`, sets of such types. -/
def knR (st : Bool) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => knRs st cs ss Ts && knR st cs ss U
  | .TupleType Ts => knRs st cs ss Ts
  | .ADTType s tps => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) (.ADTType s tps) ||
      (decide (s ∈ knRSorts st cs ss) && sortAr ss s tps.length && erasedBs tps &&
        (tps.all (foKeys cs ss) && knRs st cs ss tps))
  | .MapType K V => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) (.MapType K V) ||
      (keyTy K && foKeys cs ss (.MapType K V) && cmpK cs ss V && knR st cs ss V)
  | .SetType T => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) (.SetType T) ||
      (st && foKeys cs ss (.SetType T) && knR st cs ss T)
  | T => knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T
/-- `knR` of each type. -/
def knRs (st : Bool) (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => knR st cs ss T && knRs st cs ss Ts
end

theorem knRs_iff {st : Bool} {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    knRs st cs ss Ts = true ↔ ∀ T ∈ Ts, knR st cs ss T = true
  | [] => by simp [knRs]
  | T :: Ts => by simp [knRs, knRs_iff (Ts := Ts)]

/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial: of `typedTy` or of `knR`, whose functions may also be of datatypes and maps
that hold functions. -/
def typedPart (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool := typedTy cs ss T || knR false cs ss T

/-- The types of `knR` in the program, with sets where `st`. -/
abbrev KnR (st : Bool) (P : Program) (T : Ty) : Prop := knR st (pCs P) (pSs P) T = true

variable {O : Oracle} {P : Program} {st : Bool}

/-- The types of `knTy` are of `knR`. -/
theorem knR_of_kn : ∀ (T : Ty), Kn P T → KnR st P T
  | .FunctionType Ts U, h => by
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff]
    exact ⟨fun T hT => have := List.sizeOf_lt_of_mem hT; knR_of_kn T (h.1 T hT), knR_of_kn U h.2⟩
  | .TupleType Ts, h => by
    simp only [Kn, knTy, knTys_iff] at h
    simp only [KnR, knR, knRs_iff]
    exact fun T hT => have := List.sizeOf_lt_of_mem hT; knR_of_kn T (h T hT)
  | .ADTType _ _, h | .MapType _ _, h | .SetType _, h => by simp only [KnR, knR, h, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => h
termination_by T => sizeOf T

/-- Without `st`, the types of sets of `knR` are those of `knTy`. -/
theorem kn_of_knR_set {T : Ty} (h : KnR false P (.SetType T)) : Kn P (.SetType T) := by
  simpa only [KnR, knR, Bool.false_and, Bool.or_false] using h

/-- The types of `knR` have no refinements. -/
theorem knR_erase : ∀ (T : Ty), KnR st P T → erase T = T
  | .FunctionType Ts U, h => by
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h
    simp only [erase, Ty.FunctionType.injEq]
    exact ⟨erase_all_id fun T hT => have := List.sizeOf_lt_of_mem hT; knR_erase T (h.1 T hT),
      knR_erase U h.2⟩
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    simp only [erase, Ty.TupleType.injEq]
    exact erase_all_id fun T hT => have := List.sizeOf_lt_of_mem hT; knR_erase T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨-, h⟩, -⟩
    · exact knTy_erase _ h
    · simp only [erase, erase_all_of_erasedBs h]
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hk, -⟩, h⟩
    · exact knTy_erase _ h
    · have hK : erase K = K := by cases K <;> simp_all [keyTy, erase]
      simp only [erase, hK, knR_erase V h]
  | .SetType T, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨-, h⟩
    · exact knTy_erase _ h
    · simp only [erase, knR_erase T h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => knTy_erase _ h
termination_by T => sizeOf T


/-! ## Substitutions in the fields of the sorts of `knRSorts` -/

mutual
theorem erasedB_dsubst {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → erasedB U = true) :
    ∀ (T : Ty), erasedB T = true → erasedB (Inox.TypeSubst.dsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.TypeSubst.dsubst]
    cases h : σ x with
    | none => rfl
    | some U => exact hσ x U h
  | .TupleType Ts, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedBs_dsubst hσ Ts h]
  | .SetType T, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedB_dsubst hσ T h]
  | .BagType T, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedB_dsubst hσ T h]
  | .MapType K V, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubst, erasedB, erasedB_dsubst hσ K h.1, erasedB_dsubst hσ V h.2,
      Bool.and_self]
  | .FunctionType Ts U, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubst, erasedB, erasedBs_dsubst hσ Ts h.1, erasedB_dsubst hσ U h.2,
      Bool.and_self]
  | .ADTType _ Ts, h => by
    simp only [erasedB] at h; simp only [Inox.TypeSubst.dsubst, erasedB, erasedBs_dsubst hσ Ts h]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erasedB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .PropType, _ => by simp [Inox.TypeSubst.dsubst, erasedB]
theorem erasedBs_dsubst {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → erasedB U = true) :
    ∀ (Ts : List Ty), erasedBs Ts = true → erasedBs (Inox.TypeSubst.dsubsts σ Ts) = true
  | [], _ => by simp [Inox.TypeSubst.dsubsts, erasedBs]
  | T :: Ts, h => by
    simp only [erasedBs, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubsts, erasedBs, erasedB_dsubst hσ T h.1, erasedBs_dsubst hσ Ts h.2,
      Bool.and_self]
end

mutual
theorem dsubst_tpFree {σ : Id → Option Ty} : ∀ (T : Ty), Inox.Local.tpFree T = true →
    erasedB T = true → Inox.TypeSubst.dsubst σ T = T
  | .TypeParameter _, h, _ => by simp [Inox.Local.tpFree] at h
  | .TupleType Ts, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubsts_tpFree Ts h he]
  | .SetType T, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubst_tpFree T h he]
  | .BagType T, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubst_tpFree T h he]
  | .MapType K V, h, he => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h; simp only [erasedB, Bool.and_eq_true] at he
    simp only [Inox.TypeSubst.dsubst, dsubst_tpFree K h.1 he.1, dsubst_tpFree V h.2 he.2]
  | .FunctionType Ts U, h, he => by
    simp only [Inox.Local.tpFree, Bool.and_eq_true] at h; simp only [erasedB, Bool.and_eq_true] at he
    simp only [Inox.TypeSubst.dsubst, dsubsts_tpFree Ts h.1 he.1, dsubst_tpFree U h.2 he.2]
  | .ADTType _ Ts, h, he => by
    simp only [Inox.Local.tpFree] at h; simp only [erasedB] at he
    simp only [Inox.TypeSubst.dsubst, dsubsts_tpFree Ts h he]
  | .RefinementType _ _ _, _, he | .PiType _ _, _, he | .SigmaType _ _, _, he => by simp [erasedB] at he
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .PropType, _, _ => by simp [Inox.TypeSubst.dsubst]
theorem dsubsts_tpFree {σ : Id → Option Ty} : ∀ (Ts : List Ty), Inox.Local.tpFrees Ts = true →
    erasedBs Ts = true → Inox.TypeSubst.dsubsts σ Ts = Ts
  | [], _, _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h, he => by
    simp only [Inox.Local.tpFrees, Bool.and_eq_true] at h
    simp only [erasedBs, Bool.and_eq_true] at he
    simp only [Inox.TypeSubst.dsubsts, dsubst_tpFree T h.1 he.1, dsubsts_tpFree Ts h.2 he.2]
end

mutual
/-- The two substitutions of type parameters are the same at types without refinements. -/
theorem dsubst_eq_tsubst {σ : Id → Option Ty} : ∀ (T : Ty), erasedB T = true →
    Inox.TypeSubst.dsubst σ T = Inox.Local.tsubst σ T
  | .TypeParameter x, _ => by
    simp only [Inox.TypeSubst.dsubst, Inox.Local.tsubst]; cases σ x <;> rfl
  | .TupleType Ts, h | .ADTType _ Ts, h => by
    simp only [erasedB] at h
    simp only [Inox.TypeSubst.dsubst, Inox.Local.tsubst, dsubsts_eq_tsubsts Ts h]
  | .SetType T, h | .BagType T, h => by
    simp only [erasedB] at h
    simp only [Inox.TypeSubst.dsubst, Inox.Local.tsubst, dsubst_eq_tsubst T h]
  | .MapType K V, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubst, Inox.Local.tsubst, dsubst_eq_tsubst K h.1, dsubst_eq_tsubst V h.2]
  | .FunctionType Ts U, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubst, Inox.Local.tsubst, dsubsts_eq_tsubsts Ts h.1, dsubst_eq_tsubst U h.2]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erasedB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .PropType, _ => by simp only [Inox.TypeSubst.dsubst, Inox.Local.tsubst]
theorem dsubsts_eq_tsubsts {σ : Id → Option Ty} : ∀ (Ts : List Ty), erasedBs Ts = true →
    Inox.TypeSubst.dsubsts σ Ts = Inox.Local.tsubsts σ Ts
  | [], _ => by simp only [Inox.TypeSubst.dsubsts, Inox.Local.tsubsts]
  | T :: Ts, h => by
    simp only [erasedBs, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubsts, Inox.Local.tsubsts, dsubst_eq_tsubst T h.1, dsubsts_eq_tsubsts Ts h.2]
end

/-- A type without refinements whose maps have keys of infinite types whatever its type parameters
stand for is of `foKeys` where these stand for types of `foKeys`. -/
theorem foKeys_dsubst {cs : List Constructor} {ss : List ADTSort} {σ : Id → Option Ty}
    (hσ : ∀ x U, σ x = some U → foKeys cs ss U = true) {T : Ty} (he : erasedB T = true)
    (h : keyCTy (keySorts cs ss) false T = true) :
    foKeys cs ss (Inox.TypeSubst.dsubst σ T) = true := by
  rw [dsubst_eq_tsubst T he]
  exact keyCTy_tsubst (fun x U hx => ⟨hσ x U hx, fun h => by cases h⟩) T h

theorem knRSorts_ok {st : Bool} {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (h : s ∈ knRSorts st cs ss) : knRSortOk st cs ss (knRSorts st cs ss) s = true := by
  unfold knRSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

theorem knRSorts_per {st : Bool} {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (h : s ∈ knRSorts st cs ss) : s ∈ perSorts cs ss := by
  have h := knRSorts_ok h
  simp only [knRSortOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The constructors of a sort of `knRSorts`. -/
theorem knRS_ctor {st : Bool} {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (hs : s ∈ knRSorts st cs ss) {c c0 : Id} {fs : List Param}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams, lookup_sort ss s = .Ok (.Sort s0 tparams none none) ∧
      ∀ F ∈ param_types fs, knRF st cs ss (knRSorts st cs ss) tparams F = true ∧
        fnD (fnDepths cs ss) F ≤ rkS (fnDepths cs ss) s := by
  have h := knRSorts_ok hs
  simp only [knRSortOk, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next s0 tparams inv eq hl =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have hF := List.all_eq_true.mp h _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hF
    exact ⟨s0, tparams, hl, hF⟩
  · cases h

theorem knRFs_iff {st : Bool} {cs : List Constructor} {ss : List ADTSort} {K X : List Id} :
    ∀ {Ts : List Ty}, knRFs st cs ss K X Ts = true ↔ ∀ T ∈ Ts, knRF st cs ss K X T = true
  | [] => by simp [knRFs]
  | T :: Ts => by simp [knRFs, knRFs_iff (Ts := Ts)]

theorem keyTy_erasedB {T : Ty} (h : keyTy T = true) : erasedB T = true := by
  cases T <;> simp_all [keyTy, erasedB]

mutual
theorem knRF_erasedB {st : Bool} {cs : List Constructor} {ss : List ADTSort} {K X : List Id} :
    ∀ (T : Ty), knRF st cs ss K X T = true → erasedB T = true
  | .TypeParameter _, _ => rfl
  | .ADTType _ tps, h => by
    simp only [knRF, Bool.and_eq_true] at h; simp only [erasedB, knRFs_erasedBs tps h.2.2]
  | .TupleType Ts, h => by
    simp only [knRF] at h; simp only [erasedB, knRFs_erasedBs Ts h]
  | .FunctionType Ts U, h => by
    simp only [knRF, Bool.and_eq_true] at h
    simp only [erasedB, knRFs_erasedBs Ts h.1, knRF_erasedB U h.2, Bool.and_self]
  | .SetType T, h => by
    simp only [knRF, knFree, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact h.1.2
    · simp only [erasedB, knRF_erasedB T h.2.2]
  | .MapType A V, h => by
    simp only [knRF, knFree, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact h.1.2
    · simp only [erasedB, keyTy_erasedB h.1.1.1, knRF_erasedB V h.2.2, Bool.and_self]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .BagType _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by
    simp only [knRF, knFree, Bool.and_eq_true] at h; exact h.1.2
theorem knRFs_erasedBs {st : Bool} {cs : List Constructor} {ss : List ADTSort} {K X : List Id} :
    ∀ (Ts : List Ty), knRFs st cs ss K X Ts = true → erasedBs Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [knRFs, Bool.and_eq_true] at h
    simp only [erasedBs, knRF_erasedB T h.1, knRFs_erasedBs Ts h.2, Bool.and_self]
end

mutual
/-- The types of `cmpG` are of `cmpK` whatever types their type parameters stand for. -/
theorem cmpK_dsubst {cs : List Constructor} {ss : List ADTSort} {σ : Id → Option Ty} :
    ∀ (T : Ty), cmpG cs ss T = true → cmpK cs ss (Inox.TypeSubst.dsubst σ T) = true
  | .FunctionType _ _, _ => by simp only [Inox.TypeSubst.dsubst, cmpK]
  | .TupleType Ts, h => by
    simp only [cmpG] at h; simp only [Inox.TypeSubst.dsubst, cmpK]; exact cmpKs_dsubst Ts h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [cmpG, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]; simpa only [cmpK, Bool.and_eq_true] using h.2
theorem cmpKs_dsubst {cs : List Constructor} {ss : List ADTSort} {σ : Id → Option Ty} :
    ∀ (Ts : List Ty), cmpGs cs ss Ts = true → cmpKs cs ss (Inox.TypeSubst.dsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [cmpGs, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubsts, cmpKs, cmpK_dsubst T h.1, cmpKs_dsubst Ts h.2, Bool.and_self]
end

/-- The depth of the types of functions of a type in the program. -/
abbrev fdR (P : Program) (T : Ty) : Nat := fnD (fnDepths (pCs P) (pSs P)) T

section
variable {P : Program} {st : Bool}

mutual
/-- A type of the fields of a sort of `knRSorts` is of `knR` where its type parameters stand for
types of `knR` without refinements, of a depth at most `m`, and it is of a depth at most its own
and `m`. -/
theorem knR_dsubst {σ : Id → Option Ty} {X : List Id} {m : Nat}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ KnR st P U ∧ fdR P U ≤ m)
    (hσe : ∀ x U, σ x = some U → erasedB U = true)
    (hσk : ∀ x U, σ x = some U → foKeys (pCs P) (pSs P) U = true) : ∀ (F : Ty),
    knRF st (pCs P) (pSs P) (knRSorts st (pCs P) (pSs P)) X F = true →
      KnR st P (Inox.TypeSubst.dsubst σ F) ∧ fdR P (Inox.TypeSubst.dsubst σ F) ≤ fdR P F + m
  | .TypeParameter x, h => by
    simp only [knRF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2, h3⟩ := hσ x h
    simp only [Inox.TypeSubst.dsubst, h1, fdR, fnD]
    exact ⟨h2, by simp only [fdR] at h3; omega⟩
  | .ADTType s tps, h => by
    simp only [knRF, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a1, a2⟩ := knRs_dsubst hσ hσe hσk tps h.2.2
    have he := knRFs_erasedBs tps h.2.2
    simp only [Inox.TypeSubst.dsubst, KnR, knR, fdR, fnD, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨.inr ⟨⟨⟨h.1.1, by rw [dsubsts_length]; exact h.1.2⟩,
      erasedBs_dsubst hσe tps he⟩, ?_, a1⟩, by omega⟩
    refine List.all_eq_true.2 fun U hU => ?_
    rw [dsubsts_eq_tsubsts tps he] at hU
    obtain ⟨T, hT, rfl⟩ := mem_tsubsts hU
    rw [← dsubst_eq_tsubst T (erasedBs_iff.1 he T hT)]
    exact foKeys_dsubst hσk (erasedBs_iff.1 he T hT) (keyCTys_all.1 h.2.1 T hT)
  | .TupleType Ts, h => by
    simp only [knRF] at h
    obtain ⟨a1, a2⟩ := knRs_dsubst hσ hσe hσk Ts h
    simp only [Inox.TypeSubst.dsubst, KnR, knR, fdR, fnD]
    exact ⟨a1, a2⟩
  | .FunctionType Ts U, h => by
    simp only [knRF, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := knRs_dsubst hσ hσe hσk Ts h.1
    obtain ⟨b1, b2⟩ := knR_dsubst hσ hσe hσk U h.2
    simp only [Inox.TypeSubst.dsubst, KnR, knR, fdR, fnD, Bool.and_eq_true]
    exact ⟨⟨a1, b1⟩, by simp only [fdR] at *; omega⟩
  | .SetType T, h => by
    simp only [knRF, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hst, hkc, h⟩
    · have h' := h
      simp only [knFree, Bool.and_eq_true] at h'
      rw [dsubst_tpFree _ h'.1.1 h'.1.2]
      exact ⟨knR_of_kn _ h'.2, by omega⟩
    · obtain ⟨b1, b2⟩ := knR_dsubst hσ hσe hσk T h
      have hkc : foKeys (pCs P) (pSs P) (.SetType (Inox.TypeSubst.dsubst σ T)) = true := by
        have := foKeys_dsubst hσk (knRF_erasedB T h) hkc
        simpa only [foKeys, keyCTy] using this
      simp only [Inox.TypeSubst.dsubst, KnR, knR, fdR, fnD, Bool.or_eq_true, Bool.and_eq_true]
      exact ⟨.inr ⟨⟨hst, hkc⟩, b1⟩, b2⟩
  | .MapType A V, h => by
    simp only [knRF, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, hf⟩, hc⟩, hkc, h⟩
    · have h' := h
      simp only [knFree, Bool.and_eq_true] at h'
      rw [dsubst_tpFree _ h'.1.1 h'.1.2]
      exact ⟨knR_of_kn _ h'.2, by omega⟩
    · obtain ⟨b1, b2⟩ := knR_dsubst hσ hσe hσk V h
      have hkc := foKeys_dsubst (T := .MapType A V) hσk
        (by simp only [erasedB, keyTy_erasedB hk, knRF_erasedB V h, Bool.and_self]) hkc
      simp only [Inox.TypeSubst.dsubst, dsubst_tpFree _ hf (keyTy_erasedB hk)] at hkc
      simp only [Inox.TypeSubst.dsubst, dsubst_tpFree _ hf (keyTy_erasedB hk), KnR, knR, fdR, fnD, Bool.or_eq_true,
        Bool.and_eq_true]
      exact ⟨.inr ⟨⟨⟨hk, hkc⟩, cmpK_dsubst V hc⟩, b1⟩, b2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .BagType _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h
  | .RefinementType _ _ _, h => by
    simp only [knRF, knFree, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact ⟨knR_of_kn _ h.2, by omega⟩
theorem knRs_dsubst {σ : Id → Option Ty} {X : List Id} {m : Nat}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ KnR st P U ∧ fdR P U ≤ m)
    (hσe : ∀ x U, σ x = some U → erasedB U = true)
    (hσk : ∀ x U, σ x = some U → foKeys (pCs P) (pSs P) U = true) : ∀ (Ts : List Ty),
    knRFs st (pCs P) (pSs P) (knRSorts st (pCs P) (pSs P)) X Ts = true →
      knRs st (pCs P) (pSs P) (Inox.TypeSubst.dsubsts σ Ts) = true ∧
        fnDs (fnDepths (pCs P) (pSs P)) (Inox.TypeSubst.dsubsts σ Ts) ≤
          fnDs (fnDepths (pCs P) (pSs P)) Ts + m
  | [], _ => by simp [Inox.TypeSubst.dsubsts, knRs, fnDs]
  | T :: Ts, h => by
    simp only [knRFs, Bool.and_eq_true] at h
    obtain ⟨a1, a2⟩ := knR_dsubst hσ hσe hσk T h.1
    obtain ⟨b1, b2⟩ := knRs_dsubst hσ hσe hσk Ts h.2
    simp only [Inox.TypeSubst.dsubsts, knRs, fnDs, Bool.and_eq_true]
    exact ⟨⟨a1, b1⟩, by simp only [fdR] at *; omega⟩
end

end


mutual
/-- Replacing type parameters by types of a depth at most `m` adds at most `m` to the depth. -/
theorem fnD_dsubst {ρ : List (Id × Nat)} {σ : Id → Option Ty} {m : Nat}
    (hσ : ∀ x U, σ x = some U → fnD ρ U ≤ m) : ∀ (F : Ty),
    fnD ρ (Inox.TypeSubst.dsubst σ F) ≤ fnD ρ F + m
  | .TypeParameter x => by
    simp only [Inox.TypeSubst.dsubst]
    cases h : σ x with
    | some U => have := hσ x U h; simp only [fnD]; omega
    | none => simp only [fnD]; omega
  | .TupleType Ts => by
    have := fnDs_dsubst hσ Ts
    simp only [Inox.TypeSubst.dsubst, fnD]; omega
  | .ADTType s Ts => by
    have := fnDs_dsubst hσ Ts
    simp only [Inox.TypeSubst.dsubst, fnD]; omega
  | .FunctionType Ts U => by
    have := fnDs_dsubst hσ Ts
    have := fnD_dsubst hσ U
    simp only [Inox.TypeSubst.dsubst, fnD]; omega
  | .SetType T => by
    have := fnD_dsubst hσ T
    simp only [Inox.TypeSubst.dsubst, fnD]; omega
  | .MapType K V => by
    have := fnD_dsubst hσ V
    simp only [Inox.TypeSubst.dsubst, fnD]; omega
  | .BagType _ | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ | .IntegerType | .BooleanType
  | .UnitType | .CharType | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .PropType => by simp only [Inox.TypeSubst.dsubst, fnD]; omega
theorem fnDs_dsubst {ρ : List (Id × Nat)} {σ : Id → Option Ty} {m : Nat}
    (hσ : ∀ x U, σ x = some U → fnD ρ U ≤ m) : ∀ (Ts : List Ty),
    fnDs ρ (Inox.TypeSubst.dsubsts σ Ts) ≤ fnDs ρ Ts + m
  | [] => by simp only [Inox.TypeSubst.dsubsts, fnDs]; omega
  | T :: Ts => by
    have := fnD_dsubst hσ T
    have := fnDs_dsubst hσ Ts
    simp only [Inox.TypeSubst.dsubsts, fnDs]; omega
end

/-- The greatest depth of the types that `σ` gives the identifiers. -/
def fdMax (P : Program) (σ : Id → Option Ty) : List Id → Nat
  | [] => 0
  | x :: X => max (((σ x).map (fdR P)).getD 0) (fdMax P σ X)

theorem le_fdMax {P : Program} {σ : Id → Option Ty} {U : Ty} : ∀ {X : List Id} {x : Id}, x ∈ X →
    σ x = some U → fdR P U ≤ fdMax P σ X
  | y :: X, x, hm, h => by
    simp only [fdMax]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [h, Option.map_some, Option.getD_some]; omega
    · have := le_fdMax (P := P) hm h; omega

/-- `knR_dsubst` without the depths. -/
theorem knR_dsubst_of {P : Program} {st : Bool} {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ KnR st P U)
    (hσe : ∀ x U, σ x = some U → erasedB U = true)
    (hσk : ∀ x U, σ x = some U → foKeys (pCs P) (pSs P) U = true) {F : Ty}
    (h : knRF st (pCs P) (pSs P) (knRSorts st (pCs P) (pSs P)) X F = true) :
    KnR st P (Inox.TypeSubst.dsubst σ F) :=
  (knR_dsubst (m := fdMax P σ X) (fun x hx => let ⟨U, h1, h2⟩ := hσ x hx;
    ⟨U, h1, h2, le_fdMax hx h1⟩) hσe hσk F h).1

end Inox.Joined
