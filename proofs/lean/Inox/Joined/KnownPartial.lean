/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameData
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
# Types of `knR` that Inox gives exactly to their type-checked values, where functions are partial

Where functions are partial, Inox gives the types of `knR` exactly to the values of type-checked
closures of them (`has_type_knR`), as it does those of `knTy` (`has_type_kn`): besides these, the
datatypes of `knSorts` at types of `knR`, recursive ones included, maps of keys of `keyTy` to values
of such types that hold functions, and tuples and functions of these. It needs nothing of the oracle
but its soundness and its typings: neither that the types of the closures that it admits are
determined (`TypesDetR`) nor that more fuel keeps the values of applications (`ApplyMono`).

The fields of a datatype of `knSorts` are of types built of its type arguments, of datatypes of
`knSorts` and of tuples, and of types of `knTy` without type parameters (`kc_fields`, for any set of
types that these keep). By the size of the values, Inox gives these types exactly to their
type-checked values (`knb_typed`); their values are told apart by evaluation (`sameTy_kb`), as those
of functions of parameters of such types are (`sameTyR`), and with any answers that agree with
determination their values are of type-checked closures (`knR_open`), whose typing
`tcv_of_parts` reads through the types of `OT`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-! ## The fields of the datatypes of `knSorts` -/

/-- Sets of types that the fields of the datatypes of `knSorts` keep: tuples and datatypes of
`knSorts` of types of the set without refinements, and the types of `knTy` without type parameters
and refinements. -/
structure KClosed (P : Program) (R : Ty → Prop) : Prop where
  tuple : ∀ {Ts : List Ty}, (∀ T ∈ Ts, R T ∧ erasedB T = true) → R (.TupleType Ts)
  adt : ∀ {s : Id} {tps : List Ty}, s ∈ knSorts (pCs P) (pSs P) → sortAr (pSs P) s tps.length = true →
    (∀ T ∈ tps, R T ∧ erasedB T = true) → R (.ADTType s tps)
  kn : ∀ {T : Ty}, Kn P T → Inox.Local.tpFree T = true → erasedB T = true → R T

section
variable {R : Ty → Prop}

mutual
/-- A type of the fields of a sort of `knSorts` is of a set that `KClosed` describes, where its type
parameters are replaced by types of the set without refinements. -/
theorem kc_dsubst (hR : KClosed P R) {σ : Id → Option Ty} {X : List Id} (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ R U)
    (hσe : ∀ x U, σ x = some U → erasedB U = true) : ∀ (F : Ty),
    knF (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X F = true →
      R (Inox.TypeSubst.dsubst σ F)
  | .TypeParameter x, h => by
    simp only [knF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2⟩ := hσ x h
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  | .ADTType s tps, h => by
    simp only [knF, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Inox.TypeSubst.dsubst]
    have he := erasedBs_iff.1 (erasedBs_dsubst hσe tps (knFs_erasedBs tps h.2))
    exact hR.adt h.1.1 (by rw [dsubsts_length]; exact h.1.2) fun T hT =>
      ⟨kcs_dsubst hR hσ hσe tps h.2 T hT, he T hT⟩
  | .TupleType Ts, h => by
    simp only [knF] at h
    simp only [Inox.TypeSubst.dsubst]
    have he := erasedBs_iff.1 (erasedBs_dsubst hσe Ts (knFs_erasedBs Ts h))
    exact hR.tuple fun T hT => ⟨kcs_dsubst hR hσ hσe Ts h T hT, he T hT⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact hR.kn h.2 h.1.1 h.1.2
/-- `kc_dsubst` of each type. -/
theorem kcs_dsubst (hR : KClosed P R) {σ : Id → Option Ty} {X : List Id} (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ R U)
    (hσe : ∀ x U, σ x = some U → erasedB U = true) : ∀ (Ts : List Ty),
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts = true →
      ∀ T ∈ Inox.TypeSubst.dsubsts σ Ts, R T
  | [], _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    intro U hU
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact kc_dsubst hR hσ hσe T h.1
    · exact kcs_dsubst hR hσ hσe Ts h.2 U hU
end

/-- The fields of a datatype of `knSorts` at types of a set that `KClosed` describes, without
refinements, are of the set. -/
theorem kc_fields (hR : KClosed P R) {s c : Id} {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
    (h : ∀ T ∈ tps, R T ∧ erasedB T = true) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, R F := by
  have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => (h T hT).2
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i c0 s' fs s0 tparams inv eq hc hl
    split at hF'
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, har⟩ := hcond
      obtain ⟨s1, tparams1, eq1, hl1, hkf⟩ := knS_ctor hs hc
      rw [hl] at hl1
      cases hl1
      obtain ⟨Fs', hFs', -, heq⟩ := knS_fields hs he hc hl har
      rw [hF] at hFs'
      cases hFs'
      rw [heq]
      intro F hm
      obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
      refine kc_dsubst hR (X := tparams) (fun x hx => ?_) (fun x U hx => ?_) F0 (hkf F0 hm0)
      · rw [Inox.TypeSubst.bindS_bind_types_lookup]
        obtain ⟨U, hU, e⟩ := knLookup_zip_some har hx
        exact ⟨U, e, (h U hU).1⟩
      · rw [Inox.TypeSubst.bindS_bind_types_lookup] at hx
        exact (h U (knLookup_zip_mem hx)).2
    · cases hF'
  · cases hF'

end

/-! ## Types built of datatypes of `knSorts` -/

/-- Types built of datatypes of `knSorts` and tuples from types of `Q` without refinements. -/
inductive KnB (P : Program) (Q : Ty → Prop) : Ty → Prop where
  | leaf {T : Ty} (h : Q T) (he : erasedB T = true) : KnB P Q T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, KnB P Q T) : KnB P Q (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (h : ∀ T ∈ tps, KnB P Q T) : KnB P Q (.ADTType s tps)

theorem knb_erasedB {Q : Ty → Prop} {T : Ty} (h : KnB P Q T) : erasedB T = true := by
  induction h with
  | leaf _ he => exact he
  | tuple _ ih => simp only [erasedB]; exact erasedBs_iff.2 ih
  | adt _ _ _ ih => simp only [erasedB]; exact erasedBs_iff.2 ih

theorem knb_closed {Q : Ty → Prop} (hK : ∀ T, Kn P T → Q T) : KClosed P (KnB P Q) where
  tuple h := .tuple fun T hT => (h T hT).1
  adt hs har h := .adt hs har fun T hT => (h T hT).1
  kn hT _ he := .leaf (hK _ hT) he

/-- The fields of a datatype built of datatypes of `knSorts` are built of them too. -/
theorem knb_fields {Q : Ty → Prop} (hK : ∀ T, Kn P T → Q T) {s c : Id} {tps Fs : List Ty}
    (hs : s ∈ knSorts (pCs P) (pSs P)) (h : ∀ T ∈ tps, KnB P Q T)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) : ∀ F ∈ erase_all Fs, KnB P Q F :=
  kc_fields (knb_closed hK) hs (fun T hT => ⟨h T hT, knb_erasedB (h T hT)⟩) hF

/-! ## Typing, value by value -/

/-- Inox gives the type exactly to its type-checked values. -/
def TyIff (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v

/-- `TyIff` of the values smaller than `n`. -/
def TyIffN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  ∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ TCV O P T v)

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- Inox gives the types built of datatypes of `knSorts` from types that it gives exactly to their
type-checked values exactly to theirs, by the size of the values. -/
theorem knb_typed (hK : ∀ T, Kn P T → TyIff O P T) : ∀ (n : Nat) {T : Ty}, KnB P (TyIff O P) T →
    TyIffN O P n T := by
  intro n
  induction n with
  | zero => intro T _ E v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro T hB
  cases hB with
  | leaf h => exact fun E v _ => h E v
  | @tuple Ts h =>
    intro E v hs
    rw [Inox.Lowered.has_type_tuple hO hTW]
    constructor
    · rintro ⟨vs, rfl, hv⟩
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (tcvl_iff_forall₂.2 ((forall₂_congr_mem fun a ha T hT =>
        ih (h T hT) E a (by have := List.sizeOf_lt_of_mem ha; omega)).1 hv))
    · intro hv
      obtain ⟨vs, rfl, hl⟩ := tcv_tuple hv
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact ⟨vs, rfl, (forall₂_congr_mem fun a ha T hT =>
        ih (h T hT) E a (by have := List.sizeOf_lt_of_mem ha; omega)).2 (tcvl_iff_forall₂.1 hl)⟩
  | @adt s tps hs har h =>
    have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => knb_erasedB (h T hT)
    have hc : ∀ {c Fs}, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ F ∈ erase_all Fs,
        TyIffN O P n F := fun hF F hm => ih (knb_fields hK hs h hF F hm)
    intro E v hsz
    rw [has_type_knS hO hTW hs har he]
    constructor
    · rintro ⟨c, xs, Fs, rfl, hF, hx⟩
      simp only [Value.ADTV.sizeOf_spec] at hsz
      exact .adt hF (tcvl_iff_forall₂.2 ((forall₂_congr_mem fun a ha T hT =>
        hc hF T hT [] a (by have := List.sizeOf_lt_of_mem ha; omega)).1 hx)) rfl
    · intro hv
      obtain ⟨c, xs, Fs, rfl, hF, hl⟩ := tcv_adt hv
      simp only [Value.ADTV.sizeOf_spec] at hsz
      exact ⟨c, xs, Fs, rfl, hF, (forall₂_congr_mem fun a ha T hT =>
        hc hF T hT [] a (by have := List.sizeOf_lt_of_mem ha; omega)).2 (tcvl_iff_forall₂.1 hl)⟩

theorem knb_tyIff (hK : ∀ T, Kn P T → TyIff O P T) {T : Ty} (h : KnB P (TyIff O P) T) : TyIff O P T :=
  fun E v => knb_typed hO hTW hK (sizeOf v + 1) h E v (Nat.lt_succ_self _)

/-- Inox gives a type of maps of keys of `keyTy` exactly to its type-checked values where it does so
the type of the values. -/
theorem tyIff_map {K V : Ty} (hk : keyTy K = true) (hV : TyIff O P V) : TyIff O P (.MapType K V) := by
  have hKfo : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
  have hsh : Sh P K := by cases K <;> simp_all [Sh, shTy, keyTy, shPrim]
  have hkey : ∀ E k, O.has_type P (.Env [] E) k K = true ↔ valTy (pCs P) (pSs P) K k = true :=
    fun E k => has_type_sh hO hTW hTW _ K k E (Nat.lt_succ_self _) hsh
  have pd : ∀ {xs : List MapEntry} {n : Int}, (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) →
      (distinct_values O P n (map_keys xs) = .Ok true ↔ prims_distinct (map_keys xs) = true) := by
    intro xs n kx
    have kv : ∀ x ∈ map_keys xs, valTy (pCs P) (pSs P) K x = true := fun x hx => by
      obtain ⟨w, hm⟩ := mem_keys.mp hx
      exact kx _ hm
    rw [distinct_key hO hk hKfo kv, prims_nodup_iff fun x hx => (keyTy_val hk (kv x hx)).2]
  intro E v
  rw [Inox.Lowered.has_type_map hO hTW]
  simp only [env_types, resolve_empty hO]
  constructor
  · rintro ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, n, h5⟩
    have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun ⟨a, b⟩ hm => (hkey E a).1 (h4 a b hm).1
    exact .map (tcvm_iff.2 fun a b hm => ⟨tcv_of_valTy _ _ _ (Nat.lt_succ_self _) hKfo
        ((hkey E a).1 (h4 a b hm).1), (hV E b).1 (h4 a b hm).2⟩) ((hV E d).1 h3)
      ⟨storedOk_iff.2 ⟨h1, (pd kx).1 h5⟩, h2⟩
  · intro hv
    obtain ⟨kt, vt, xs, d, rfl, hm, hd, hok, ht⟩ := tcv_map hv
    obtain ⟨h1, hdist⟩ := storedOk_iff.1 hok
    have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun ⟨a, b⟩ he => tcv_valTy (hm a b he).1
    exact ⟨kt, vt, xs, d, rfl, h1, ht, (hV E d).2 hd,
      fun a b hab => ⟨(hkey E a).2 (tcv_valTy (hm a b hab).1), (hV E b).2 (hm a b hab).2⟩, 0,
      (pd kx).2 hdist⟩

end

/-! ## Values with any answers that agree with determination -/

/-- Types that the parts of values keep (`PartTypes`), of which the types of `knR` are: those of
`tcvTy`, tuples, sets, maps, and datatypes of `knSorts` of such types without refinements. -/
inductive OT (P : Program) : Ty → Prop where
  | tcv {T : Ty} (h : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) T = true) : OT P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, OT P T) : OT P (.TupleType Ts)
  | set {T : Ty} (h : OT P T) : OT P (.SetType T)
  | map {K V : Ty} (hK : OT P K) (hV : OT P V) : OT P (.MapType K V)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (he : erasedBs tps = true) (h : ∀ T ∈ tps, OT P T) :
      OT P (.ADTType s tps)

theorem keyTy_tcv {ss : List ADTSort} {E : List Id} {T : Ty} (h : keyTy T = true) :
    tcvTy ss E T = true := by
  cases T <;> simp_all [keyTy, tcvTy, tcvTyC]

/-- The types of `knTy` are of `OT`. -/
theorem ot_of_kn : ∀ (T : Ty), Kn P T → OT P T
  | .FunctionType _ _, _ => .tcv (by simp only [tcvTy, tcvTyC])
  | .TupleType Ts, h => by
    simp only [Kn, knTy, knTys_iff] at h
    exact .tuple fun T hT => have := List.sizeOf_lt_of_mem hT; ot_of_kn T (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .MapType _ _, h | .BagType _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact .tcv h.2
termination_by T => sizeOf T

theorem ot_closed : KClosed P (OT P) where
  tuple h := .tuple fun T hT => (h T hT).1
  adt hs har h := .adt hs har (erasedBs_iff.2 fun T hT => (h T hT).2) fun T hT => (h T hT).1
  kn hT _ _ := ot_of_kn _ hT

theorem mem_erase_all {T : Ty} : ∀ {Ts : List Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | _ :: _, .head _ => by rw [erase_all_cons]; exact .head _
  | _ :: _, .tail _ h => by rw [erase_all_cons]; exact .tail _ (mem_erase_all h)

/-- The types of `OT` are kept by the parts of values. -/
theorem ot_parts : PartTypes (pCs P) (pSs P) (OT P) where
  bv h := by cases h with | tcv h => simpa [tcvTy, tcvTyC] using h
  fp h := by cases h with | tcv h => simpa [tcvTy, tcvTyC] using h
  prop h := by cases h with | tcv h => simp [tcvTy, tcvTyC] at h
  tuple h := by
    cases h with
    | tcv h => exact fun T hT => .tcv ((tcvTy_parts _ _).tuple h T hT)
    | tuple h => exact h
  set h := by
    cases h with
    | tcv h => exact .tcv ((tcvTy_parts _ _).set h)
    | set h => exact h
  bag h := by cases h with | tcv h => exact .tcv ((tcvTy_parts _ _).bag h)
  map h := by
    cases h with
    | tcv h => exact ⟨.tcv ((tcvTy_parts _ _).map h).1, .tcv ((tcvTy_parts _ _).map h).2⟩
    | map hK hV => exact ⟨hK, hV⟩
  adt := fun {s tps c c' fs s3 tparams inv eqf} h hc hl => by
    cases h with
    | tcv h =>
      obtain ⟨hlen, hF⟩ := (tcvTy_parts _ _).adt h hc hl
      exact ⟨hlen, fun T hT => .tcv (hF T hT)⟩
    | adt hs har he h =>
      have hlen := har
      simp only [sortAr, hl, beq_iff_eq] at hlen
      refine ⟨hlen, fun T hT => ?_⟩
      have hF : ctorTys (pCs P) (pSs P) s tps c = some ((param_types fs).map
          (esubst fun x => (tparams.zip tps).lookup x)) := by
        simp [ctorTys, hc, hl, hlen]
      refine kc_fields ot_closed hs (fun T hT => ⟨h T hT, erasedBs_iff.1 he T hT⟩) hF _ ?_
      exact mem_erase_all (List.mem_map.2 ⟨T, hT, rfl⟩)

/-- The types of `knR` are of `OT`. -/
theorem ot_of_knR : ∀ (T : Ty), KnR P T → OT P T
  | .FunctionType _ _, _ => .tcv (by simp only [tcvTy, tcvTyC])
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    exact .tuple fun T hT => have := List.sizeOf_lt_of_mem hT; ot_of_knR T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h
    rcases h with h | ⟨⟨⟨hs, har⟩, he⟩, h⟩
    · exact ot_of_kn _ h
    · exact .adt hs har he fun T hT => have := List.sizeOf_lt_of_mem hT; ot_of_knR T (h T hT)
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, -⟩, -⟩, hv⟩
    · exact ot_of_kn _ h
    · exact .map (.tcv (keyTy_tcv hk)) (ot_of_knR V hv)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => ot_of_kn _ h
termination_by T => sizeOf T

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- The values that any answers that agree with determination give a type of `knR` are values of
type-checked closures of it. -/
theorem knR_open {T : Ty} (hT : KnR P T) : OpenTcv O P T := by
  intro E v h
  have hE := knR_erase T hT
  have hok := ot_of_knR T hT
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_parts hO hTW ot_parts v [] T E (by rw [QEquiv.resolveT_nil, hE]; exact hok)
    (open_type hTW h)
  rwa [QEquiv.resolveT_nil, hE] at this

end

/-! ## Sameness -/

/-- Types built of datatypes of `knSorts` from types of `SameTy` are of `SameTy`. -/
theorem sameTy_kb {O' : Oracle} (hK : ∀ T, Kn P T → SameTy O' P T) {T : Ty}
    (h : KnB P (SameTy O' P) T) : SameTy O' P T := by
  refine ⟨fun T => SameTy O' P T ∨ KnB P (SameTy O' P) T, .inr h, fun T hT => ?_⟩
  rcases hT with hT | hT
  · exact sameStep_mono (fun _ h => .inl h) hT.step
  · cases hT with
    | leaf h _ => exact sameStep_mono (fun _ h => .inl h) h.step
    | tuple h => exact .tuple fun T hT => .inr (h T hT)
    | adt hs _ h =>
      exact .adt (perSorts_noEq (knSorts_per hs)) fun c Fs hF T hT => .inr (knb_fields hK hs h hF T hT)

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
include hO hTW hP

/-- Types of `knR` are of `SameTy` with any answers that agree with determination, where Inox gives
the smaller types of `knR` exactly to the values of type-checked closures. -/
theorem sameTyR {qa : Question → Bool} (hqa : O.ConsistentC qa) : ∀ (T : Ty),
    (∀ U, sizeOf U < sizeOf T → KnR P U → ∀ v, O.has_type P (.Env [] []) v U = true ↔ TCV O P U v) →
    KnR P T → SameTy (O.withAnswers qa) P T
  | .FunctionType Ts U, hk, h => by
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h
    simp only [Ty.FunctionType.sizeOf_spec] at hk
    exact .of_step (.fn (argsTold_open hO hTW hqa fun T hT =>
      ⟨hk T (by have := List.sizeOf_lt_of_mem hT; omega) (h.1 T hT), knR_open hO hTW (h.1 T hT)⟩)
      (sameTyR hqa U (fun V hV => hk V (by omega)) h.2))
  | .TupleType Ts, hk, h => by
    simp only [KnR, knR, knRs_iff] at h
    simp only [Ty.TupleType.sizeOf_spec] at hk
    exact .of_step (.tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameTyR hqa T (fun V hV => hk V (by omega)) (h T hT))
  | .ADTType s tps, hk, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h
    simp only [Ty.ADTType.sizeOf_spec] at hk
    rcases h with h | ⟨⟨⟨hs, har⟩, he⟩, h⟩
    · exact sameTy_of_kn hO hTW hqa _ (fun V _ hV v => has_type_kn hO hTW hP V hV [] v) h
    · exact sameTy_kb (fun T hT => sameTy_of_kn hO hTW hqa T
          (fun V _ hV v => has_type_kn hO hTW hP V hV [] v) hT)
        (.adt hs har fun T hT =>
          have := List.sizeOf_lt_of_mem hT
          .leaf (sameTyR hqa T (fun V hV => hk V (by omega)) (h T hT)) (erasedBs_iff.1 he T hT))
  | .MapType K V, hk, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Ty.MapType.sizeOf_spec] at hk
    rcases h with h | ⟨⟨⟨hkK, hnf⟩, hc⟩, hv⟩
    · exact sameTy_of_kn hO hTW hqa _ (fun V _ hV v => has_type_kn hO hTW hP V hV [] v) h
    · have hKfo : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
      refine .of_step (.map hKfo (by simp [foTy, hnf]) (cmpTy_of_cmpK hc) ?_
        (sameTyR hqa V (fun W hW => hk W (by omega)) hv))
      intro k t xs d htc κ
      obtain ⟨k', t', xs', d', e, hm, -, hok, -⟩ := tcv_map htc
      cases e
      exact knCls_of_prims (fun ⟨a, b⟩ he => (keyTy_val hkK (tcv_valTy (hm a b he).1)).2)
        (storedOk_iff.1 hok).2 κ
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h
  | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h | .RefinementType _ _ _, _, h =>
    sameTy_of_kn hO hTW hqa _ (fun V _ hV v => has_type_kn hO hTW hP V hV [] v) h

/-! ## The types of `knR` -/

/-- Where functions are partial, Inox gives the types of `knR` exactly to the values of type-checked
closures of them. -/
theorem has_type_knR : ∀ (T : Ty), KnR P T →
    ∀ (E : List Binding) (v : Value), O.has_type P (.Env [] E) v T = true ↔ TCV O P T v
  | .FunctionType Ts U, h, E, v => by
    have hEr := knR_erase _ h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h
    constructor
    · intro hv
      obtain ⟨ps, b, e, rfl, -, -, -, -, ha⟩ := (Inox.Lowered.has_type_fn hO hTW).mp hv
      replace ha := admissible_of_admitted ha
      rw [env_types, resolve_empty hO] at ha
      have := (admissible_iff_tcv hO.toSoundRest).mp ha
      rwa [hEr] at this
    · intro hv
      exact has_type_fn_of_tcv hO hTW hP hv
        (fun qa hqa T hT => sameTyR hO hTW hP hqa T (fun V hV hk v =>
          have := List.sizeOf_lt_of_mem hT
          has_type_knR V hk [] v) (h.1 T hT))
        (fun qa hqa => sameTyR hO hTW hP hqa U (fun V hV hk v => has_type_knR V hk [] v) h.2)
        (fun E xs hx => tcvl_of_openTcv hTW (fun T hT => knR_open hO hTW (h.1 T hT))
          (fun _ h => h) hx)
        (fun r hr => (has_type_knR U h.2 E r).mpr hr) hEr
  | .TupleType Ts, h, E, v => by
    simp only [KnR, knR, knRs_iff] at h
    have ihs : ∀ T ∈ Ts, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      has_type_knR T (h T hT)
    rw [Inox.Lowered.has_type_tuple hO hTW]
    constructor
    · rintro ⟨vs, rfl, h⟩
      exact .tuple (tcvl_iff_forall₂.mpr ((forall₂_congr_mem fun a _ T hT => ihs T hT E a).mp h))
    · intro hv
      obtain ⟨vs, rfl, h⟩ := tcv_tuple hv
      exact ⟨vs, rfl, (forall₂_congr_mem fun a _ T hT => ihs T hT E a).mpr (tcvl_iff_forall₂.mp h)⟩
  | .ADTType s tps, h, E, v => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h
    rcases h with h | ⟨⟨⟨hs, har⟩, he⟩, h⟩
    · exact has_type_kn hO hTW hP _ h E v
    · exact knb_tyIff hO hTW (fun T hT => has_type_kn hO hTW hP T hT)
        (.adt hs har fun T hT => .leaf (fun E v =>
          have := List.sizeOf_lt_of_mem hT
          has_type_knR T (h T hT) E v) (erasedBs_iff.1 he T hT)) E v
  | .MapType K V, h, E, v => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, -⟩, -⟩, hv⟩
    · exact has_type_kn hO hTW hP _ h E v
    · exact tyIff_map hO hTW hk (fun E v => has_type_knR V hv E v) E v
  | .IntegerType, h, E, v | .BooleanType, h, E, v | .UnitType, h, E, v | .CharType, h, E, v
  | .RealType, h, E, v | .StringType, h, E, v | .BVType _ _, h, E, v | .FPType _ _, h, E, v
  | .RoundingModeType, h, E, v | .TypeParameter _, h, E, v | .SetType _, h, E, v
  | .BagType _, h, E, v | .PropType, h, E, v
  | .PiType _ _, h, E, v | .SigmaType _ _, h, E, v | .RefinementType _ _ _, h, E, v =>
    has_type_kn hO hTW hP _ h E v
termination_by T => sizeOf T

end
end Inox.Joined
