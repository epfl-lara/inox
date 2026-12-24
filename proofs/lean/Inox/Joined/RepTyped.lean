/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
public import Inox.Joined.TypedOfTy
public import Inox.Quotient.Typed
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
# Values of erased types are values of `TCV`

The representations of quotients have the erased types of their sorts (`HasE`), which say less of a
value than `TCV` at the types that the link lowers: at types that hold no collection, are of the
arities, widths and formats of `HasTyOk`, and whose constructors have fields of such types
(`FlatTys`), both agree (`tcv_of_hasE`).
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Quotient (HasE fieldTys ctorSort)

/-- Not a type of collections. -/
def notColl : Ty → Bool
  | .SetType _ | .BagType _ | .MapType _ _ => false
  | _ => true

/-- The erased types `N` hold the types of the components of their tuples, of the elements of their
sets, of the keys and the values of their maps and of the fields of their constructors. -/
structure ClosedTys (cs : List Constructor) (ss : List ADTSort) (N : Ty → Prop) : Prop where
  tuple : ∀ {ts : List Ty}, N (.TupleType ts) → ∀ t ∈ ts, N t
  set : ∀ {t : Ty}, N (.SetType t) → N t
  map : ∀ {t u : Ty}, N (.MapType t u) → N t ∧ N u
  adt : ∀ {s c : Id} {tps Fs : List Ty}, N (.ADTType s tps) → ctorTys cs ss s tps c = some Fs →
    ∀ F ∈ erase_all Fs, N F

/-- The types `N` hold no collection, and are those that `TCV` is about. -/
structure FlatTys (P : Program) (N : Ty → Prop) : Prop extends ClosedTys (pCs P) (pSs P) N where
  ok : ∀ {T : Ty}, N T → HasTyOk (pSs P) T = true
  coll : ∀ {T : Ty}, N T → notColl T = true

/-- The type arguments of a sort agree with the environment that binds its type parameters to
them. -/
theorem tyAgree_bind_nil (tparams : List Id) (tps : List Ty) :
    TyAgree (tparams.zip tps) (bind_types tparams tps []) := fun x => by
  rw [tyAgree_bind_resolve [] tparams tps x, Inox.QEquiv.resolveA_nil, esubst_tp, esubst_tp,
    lookup_zip_erase]
  cases (tparams.zip tps).lookup x <;> simp [erase_erase]

/-- The erased types of the fields of a constructor are those of `ctorTys`. -/
theorem ctorTys_of_fieldTys {P : Program} {c s : Id} {tps ts : List Ty}
    (hc : ctorSort P c = some s) (hf : fieldTys P c tps = some ts)
    (ha : sortArityEq (pSs P) s tps = true) :
    ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ erase_all Fs = ts := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [ctorSort] at hc
  simp only [fieldTys] at hf
  simp only [pSs, sortArityEq] at ha
  simp only [pCs, pSs, ctorTys]
  split at hc
  · next c0 s0 fields hl =>
    cases hc
    rw [hl] at hf ⊢
    simp only at hf
    split at hf
    · next hs' =>
        cases hf
        rw [hs'] at ha ⊢
        refine ⟨_, by simp only [beq_self_eq_true, ha, Bool.and_self, ite_true]; rfl, ?_⟩
        generalize param_types fields = Us
        induction Us with
        | nil => rw [Intended.resolveA]; rfl
        | cons U Us ih =>
          rw [Intended.resolveA]
          simp only [List.map_cons, erase_all]
          rw [ih, tyAgree_erase (tyAgree_bind_nil _ _) U]
    · cases hf
  · cases hc

theorem tcvl_of_zip {O : Oracle} {P : Program} : ∀ {ts : List Ty} {vs : List Value},
    vs.length = ts.length → (∀ p ∈ vs.zip ts, TCV O P p.2 p.1) → TCVL O P ts vs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | t :: ts, v :: vs, h, hp =>
    .cons (hp (v, t) (.head _)) (tcvl_of_zip (by simpa using h) fun p hm => hp p (.tail _ hm))

/-- A value of an erased type of `N` is one of `TCV`. -/
theorem tcv_of_hasE {O : Oracle} {P : Program} {N : Ty → Prop} (hO : O.SoundRest)
    (hN : FlatTys P N) {T : Ty} {v : Value} (h : HasE O P T v) : N T → TCV O P T v := by
  induction h with
  | prim h => exact fun hT => .base (baseV_of_hasTy (hN.ok hT) h)
  | generic => exact fun _ => .base (by simp [baseV])
  | tuple hl _ ih =>
    exact fun hT => .tuple (tcvl_of_zip hl fun p hp =>
      ih p hp (hN.tuple hT _ (List.of_mem_zip hp).2))
  | set | bag | map => exact fun hT => by have := hN.coll hT; simp [notColl] at this
  | adt hc hf hl _ _ ih =>
    intro hT
    have ha := hN.ok hT
    simp only [HasTyOk, Bool.and_eq_true] at ha
    obtain ⟨Fs, h1, h2⟩ := ctorTys_of_fieldTys hc hf ha.1
    subst h2
    exact .adt h1 (tcvl_of_zip hl fun p hp => ih p hp (hN.adt hT h1 _ (List.of_mem_zip hp).2)) rfl
  | clo he h =>
    intro _
    simp only [admitted, Bool.and_eq_true] at h
    obtain ⟨GT, -, h⟩ := tcv_of_admissible hO h.1
    rwa [he] at h
  | prop => exact fun hT => by have := hN.ok hT; simp [HasTyOk] at this

end Inox.Joined
