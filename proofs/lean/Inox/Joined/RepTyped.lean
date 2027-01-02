/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HasTypeTcv
public import Inox.Joined.TypedOfTy
public import Inox.Quotient.StoredTyped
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
value than `TCV` at the types that the link lowers: at types that hold no bag, are of the
arities, widths and formats of `HasTyOk`, whose data types have the typing of their equalities, and
whose constructors have fields of such types (`FlatTys`), both agree where the sets and maps of the value
hold their elements and keys once (`Stored`, `tcv_of_hasE`).
-/

namespace Inox.Joined
open Inox.Semantics
open Inox.Quotient (HasE fieldTys ctorSort)

/-- Not a type of bags. -/
def notBag : Ty → Bool
  | .BagType _ => false
  | _ => true

/-- The erased types `N` hold the types of the components of their tuples, of the elements of their
sets, of the keys and the values of their maps and of the fields of their constructors. -/
structure ClosedUnder (cs : List Constructor) (ss : List ADTSort) (N : Ty → Prop) : Prop where
  tuple : ∀ {ts : List Ty}, N (.TupleType ts) → ∀ t ∈ ts, N t
  set : ∀ {t : Ty}, N (.SetType t) → N t
  map : ∀ {t u : Ty}, N (.MapType t u) → N t ∧ N u
  adt : ∀ {s c : Id} {tps Fs : List Ty}, N (.ADTType s tps) → ctorTys cs ss s tps c = some Fs →
    ∀ F ∈ erase_all Fs, N F

/-- The types `N` hold no bag and are well-formed. -/
structure FlatShape (P : Program) (N : Ty → Prop) : Prop extends ClosedUnder (pCs P) (pSs P) N where
  ok : ∀ {T : Ty}, N T → HasTyOk (pSs P) T = true
  noBag : ∀ {T : Ty}, N T → notBag T = true

/-- The types `N` hold no bag, and their data types have the typing of their equalities, as `TCV` asks: these
compute Booleans, so that no equality of a quotient that is a proposition is of them. -/
structure FlatTys (P : Program) (N : Ty → Prop) : Prop extends FlatShape P N where
  eqCov : ∀ {T : Ty}, N T → EqCov P T

/-- The types of `N` that have the typing of their equalities. -/
theorem FlatShape.cov {P : Program} {N : Ty → Prop} (h : FlatShape P N) : FlatTys P fun T => N T ∧ EqCov P T where
  tuple hT t ht := ⟨h.tuple hT.1 t ht, hT.2.tuple t ht⟩
  set hT := ⟨h.set hT.1, hT.2.set⟩
  map hT := ⟨⟨(h.map hT.1).1, hT.2.mapK⟩, (h.map hT.1).2, hT.2.mapV⟩
  adt hT hc F hF := ⟨h.adt hT.1 hc F hF, hT.2.fields hc F hF⟩
  ok hT := h.ok hT.1
  noBag hT := h.noBag hT.1
  eqCov hT := hT.2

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

theorem tcve_of_mem {O : Oracle} {P : Program} {T : Ty} : ∀ {xs : List Value},
    (∀ x ∈ xs, TCV O P T x) → TCVE O P T xs
  | [], _ => .nil
  | x :: _, h => .cons (h x (.head _)) (tcve_of_mem fun y hy => h y (.tail _ hy))

theorem tcvm_of_mem {O : Oracle} {P : Program} {K V : Ty} : ∀ {xs : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → TCV O P K a ∧ TCV O P V b) → TCVM O P K V xs
  | [], _ => .nil
  | .MapEntry a b :: _, h => .cons (h a b (.head _)).1 (h a b (.head _)).2
      (tcvm_of_mem fun x y hy => h x y (.tail _ hy))

theorem valTys_of_zip {cs : List Constructor} {ss : List ADTSort} : ∀ {ts : List Ty} {vs : List Value},
    vs.length = ts.length → (∀ p ∈ vs.zip ts, valTy cs ss p.2 p.1 = true) → valTys cs ss ts vs = true
  | [], [], _, _ => by simp [valTys]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | t :: ts, v :: vs, h, hp => by
    simp only [valTys, Bool.and_eq_true]
    exact ⟨hp (v, t) (.head _), valTys_of_zip (by simpa using h) fun p hm => hp p (.tail _ hm)⟩

/-- A value of an erased type of `N` has the shape of the type, whatever the equalities of its data types give. -/
theorem valTy_of_hasE {O : Oracle} {P : Program} {N : Ty → Prop} (hN : FlatShape P N) {T : Ty} {v : Value}
    (h : HasE O P T v) : N T → valTy (pCs P) (pSs P) T v = true := by
  induction h with
  | @prim T v h =>
    intro hT
    have := baseV_of_hasTy (hN.ok hT) h
    cases T <;> simp_all [valTy, baseV]
  | generic => exact fun _ => by simp [valTy, baseV]
  | tuple hl _ ih =>
    intro hT
    simp only [valTy]
    exact valTys_of_zip hl fun p hp => ih p hp (hN.tuple hT _ (List.of_mem_zip hp).2)
  | @set u b xs hb hd _ ih =>
    intro hT
    simp only [valTy, Bool.and_eq_true, storedOk, decide_eq_true_eq]
    exact ⟨valAll_iff.2 fun x hx => ih x hx (hN.set hT), by rw [← hb, erase_erase], hd⟩
  | bag => exact fun hT => by have := hN.noBag hT; simp [notBag] at this
  | @map u w kt vt xs d _ _ _ hk hw hd i1 i2 i3 =>
    intro hT
    obtain ⟨n1, n2⟩ := hN.map hT
    simp only [valTy, Bool.and_eq_true, storedOk, decide_eq_true_eq]
    refine ⟨⟨⟨valMap_iff.2 fun e he => ?_, i3 n2⟩, by rw [← hk, erase_erase], hd⟩, by rw [← hw, erase_erase]⟩
    cases e with
    | MapEntry a b => exact ⟨i1 a b he n1, i2 a b he n2⟩
  | adt hc hf hl _ _ ih =>
    intro hT
    have ha := hN.ok hT
    simp only [HasTyOk, Bool.and_eq_true] at ha
    obtain ⟨Fs, h1, h2⟩ := ctorTys_of_fieldTys hc hf ha.1
    subst h2
    simp only [valTy, h1, Bool.and_eq_true]
    exact ⟨by simp, valTys_of_zip hl fun p hp => ih p hp (hN.adt hT h1 _ (List.of_mem_zip hp).2)⟩
  | @clo _ _ _ v he h =>
    intro _
    cases v <;> simp_all [admitted, valTy]
  | prop => exact fun hT => by have := hN.ok hT; simp [HasTyOk] at this

/-- A value of an erased type of `N` whose collections are stored is one of `TCV`. -/
theorem tcv_of_hasE {O : Oracle} {P P0 : Program} [KeepsAdmitted O P] {N : Ty → Prop} (hO : O.Sound)
    (hT : O.TypingWF P0) (hN : FlatTys P N) {T : Ty} {v : Value} (h : HasE O P T v) :
    Inox.Quotient.Stored O P T v → N T → TCV O P T v := by
  induction h with
  | prim h => exact fun _ hT => .base (baseV_of_hasTy (hN.ok hT) h)
  | generic => exact fun _ _ => .base (by simp [baseV])
  | tuple hl _ ih =>
    intro hs hT
    cases hs with
    | flat h => cases h
    | tuple hs =>
    exact .tuple (tcvl_of_zip hl fun p hp =>
      ih p hp (hs p hp) (hN.tuple hT _ (List.of_mem_zip hp).2))
  | @set u b xs hb hd _ ih =>
    intro hs hT
    obtain ⟨h1, h2⟩ := Inox.Quotient.stored_set hs
    have hxs := tcve_of_mem fun x hx => ih x hx (h2 x hx) (hN.set hT)
    have : Asked (Ask.admitted O P (.SetType u) (.SetV b xs)) := ⟨h1⟩
    refine .set hxs ?_
    simp only [storedOk, hd, Bool.and_true, decide_eq_true_eq]
    rw [← hb, erase_erase]
  | bag => exact fun _ hT => by have := hN.noBag hT; simp [notBag] at this
  | @map u w kt vt xs d _ _ _ hk hw hd i1 i2 i3 =>
    intro hs hT
    obtain ⟨h1, h2, h3, h4⟩ := Inox.Quotient.stored_map hs
    obtain ⟨n1, n2⟩ := hN.map hT
    have hm := tcvm_of_mem fun a b h => ⟨i1 a b h (h2 a b h) n1, i2 a b h (h3 a b h) n2⟩
    have : Asked (Ask.admitted O P (.MapType u w) (.MapV kt vt xs d)) := ⟨h1⟩
    refine .map hm (i3 h4 n2) ?_
    simp only [storedOk, hd, Bool.and_true, decide_eq_true_eq]
    exact ⟨by rw [← hk, erase_erase], by rw [← hw, erase_erase]⟩
  | adt hc hf hl _ ht ih =>
    intro _ hT
    obtain ⟨_, _, ht⟩ := ht
    have hs := Inox.Quotient.stored_fields_of_type ‹_› hO ht hf
    have ha := hN.ok hT
    simp only [HasTyOk, Bool.and_eq_true] at ha
    obtain ⟨Fs, h1, h2⟩ := ctorTys_of_fieldTys hc hf ha.1
    subst h2
    exact .adt h1 (tcvl_of_zip hl fun p hp => ih p hp (hs p hp) (hN.adt hT h1 _ (List.of_mem_zip hp).2))
      ((hN.eqCov hT).eqEv h1) rfl
  | clo he h =>
    intro _ _
    have h := AdmitsCaptured.tcv (A := .admitted O P) hO.toSoundRest h
    rwa [he] at h
  | prop => exact fun _ hT => by have := hN.ok hT; simp [HasTyOk] at this

end Inox.Joined
