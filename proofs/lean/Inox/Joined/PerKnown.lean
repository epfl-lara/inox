/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerType
public import Inox.Joined.KnownSorts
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
# Datatypes that hold functions, as types that Inox gives by the values of their parts

Besides the types of `knTy`, Inox gives the types of `knR` exactly to the values that `PerT`
relates to themselves, and two of their values are the same at every depth exactly where `PerT`
relates them (`has_type_iff_perR`, `same_iff_perR`). These add the datatypes of `knRSorts`, whose
fields may be type parameters, such datatypes, tuples, functions, sets and maps of these, and
types of `knTy` without type parameters: lists, trees whose children are a set, boxes of functions
from and to the type parameters, but not a stream that comes back to itself through the result of
a function, whose typing needn't be determined. The proof goes by the depth of the types of
functions (`fdR`), and then by the size of the values (`perOkR_depth`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program} {st : Bool}

mutual
/-- The types of `knR` are types that `PerT` tells the values of. -/
theorem perTy_of_knR : ∀ (T : Ty), KnR st P T → perTy P T = true
  | .FunctionType Ts U, h => by
    simp only [KnR, knR, Bool.and_eq_true] at h
    simp only [perTy, Bool.and_eq_true]
    exact ⟨perTys_of_knR Ts h.1, perTy_of_knR U h.2⟩
  | .TupleType Ts, h => by
    simp only [KnR, knR] at h
    simp only [perTy]
    exact perTys_of_knR Ts h
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨⟨hs, -⟩, he⟩, -, h⟩
    · exact perTy_of_kn _ h
    · simp only [perTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨⟨knRSorts_per hs, he⟩, perTys_of_knR tps h⟩
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, hck⟩, -⟩, h⟩
    · exact perTy_of_kn _ h
    · have hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true := by cases K <;> simp_all [keyTy, foTy]
      simp only [perTy, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr ⟨⟨hK, FoKeysB.key hck⟩, perTy_of_knR V h⟩
  | .SetType T, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨-, h⟩
    · exact perTy_of_kn _ h
    · simp only [perTy, Bool.or_eq_true]
      exact .inr (perTy_of_knR T h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => perTy_of_kn _ h
theorem perTys_of_knR : ∀ (Ts : List Ty), knRs st (pCs P) (pSs P) Ts = true → perTys P Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [knRs, Bool.and_eq_true] at h
    simp only [perTys, Bool.and_eq_true]
    exact ⟨perTy_of_knR T h.1, perTys_of_knR Ts h.2⟩
end

/-! ## The typing of the fields -/

mutual
theorem erasedB_closed (z : Id) : ∀ (T : Ty), erasedB T = true → occurs_free_type z T = false
  | .TupleType Ts, h => by
    simp only [erasedB] at h; simp only [occurs_free_type, erasedBs_closed z Ts h]
  | .SetType T, h | .BagType T, h => by
    simp only [erasedB] at h; simp only [occurs_free_type, erasedB_closed z T h]
  | .MapType K V, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [occurs_free_type, erasedB_closed z K h.1, erasedB_closed z V h.2, Bool.or_false]
  | .FunctionType Ts U, h => by
    simp only [erasedB, Bool.and_eq_true] at h
    simp only [occurs_free_type, erasedBs_closed z Ts h.1, erasedB_closed z U h.2, Bool.or_false]
  | .ADTType _ Ts, h => by
    simp only [erasedB] at h; simp only [occurs_free_type, erasedBs_closed z Ts h]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erasedB] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [occurs_free_type]
theorem erasedBs_closed (z : Id) : ∀ (Ts : List Ty), erasedBs Ts = true → occurs_free_types z Ts = false
  | [], _ => by simp [occurs_free_types]
  | T :: Ts, h => by
    simp only [erasedBs, Bool.and_eq_true] at h
    simp only [occurs_free_types, erasedB_closed z T h.1, erasedBs_closed z Ts h.2, Bool.or_false]
end

mutual
theorem knF_erasedB {cs : List Constructor} {ss : List ADTSort} {S E K X : List Id} :
    ∀ (T : Ty), knF cs ss S E K X T = true → erasedB T = true
  | .TypeParameter _, _ => rfl
  | .ADTType _ tps, h => by
    simp only [knF, Bool.and_eq_true] at h; simp only [erasedB, knFs_erasedBs tps h.2]
  | .TupleType Ts, h => by
    simp only [knF] at h; simp only [erasedB, knFs_erasedBs Ts h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h; exact h.1.2
theorem knFs_erasedBs {cs : List Constructor} {ss : List ADTSort} {S E K X : List Id} :
    ∀ (Ts : List Ty), knFs cs ss S E K X Ts = true → erasedBs Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    simp only [erasedBs, knF_erasedB T h.1, knFs_erasedBs Ts h.2, Bool.and_self]
end

theorem closed_pair (tenv : List TypeBinding) {T : Ty} (h : ∀ z, occurs_free_type z T = false) :
    pair_type tenv tenv [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tenv) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := tenv) (tys2 := tenv) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd hf.2.2.1 (by simp [h x])

theorem knParams_closed {PW : Program} (hTW : O.TypingWF PW) {σ : Id → Option Ty}
    {tenv : List TypeBinding} (hE : Inox.TypeSubst.ERc σ tenv) :
    ∀ {fs : List Param} {vs : List Value} {w : List Binding},
    (∀ F ∈ param_types fs, pair_type tenv tenv [] F F = some []) →
    (Inox.Lowered.ParamsTyped O PW (.Env tenv w) vs fs ↔
      List.Forall₂ (fun v T => O.has_type PW (.Env [] []) v T = true) vs
        ((param_types fs).map (Inox.TypeSubst.dsubst σ)))
  | [], [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | [], _ :: _, _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param _ _ :: _, [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param x F :: fs, v :: vs, w, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp only [Inox.Lowered.ParamsTyped, param_types, List.map_cons, List.forall₂_cons, env_bind]
    rw [knParams_closed hTW hE h.2]
    have := Inox.TypeSubst.has_type_dsubst_closed (P := PW) hTW.toAnswered hE w [] v F h.1
    exact and_congr_left fun _ => by rw [show O.has_type PW (.Env tenv w) v F = _ from this]; rfl

/-- The constructors of a sort of `knSorts`. -/
theorem knS_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} (hs : s ∈ knSorts cs ss)
    {c c0 : Id} {fs : List Param} (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams, lookup_sort ss s = .Ok (.Sort s0 tparams none none) ∧
      ∀ F ∈ param_types fs, knF cs ss (fcSorts cs ss) (tcvSorts cs ss) (knSorts cs ss) tparams F = true := by
  have h := knSorts_ok hs
  simp only [knSortOk, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next s0 tparams inv eq hl =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have hF := List.all_eq_true.mp h _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    exact ⟨s0, tparams, hl, hF⟩
  · cases h

theorem knLookup_zip_mem : ∀ {ids : List Id} {Us : List Ty} {x : Id} {U : Ty},
    (ids.zip Us).lookup x = some U → U ∈ Us
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ids, V :: Us, x, U, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (knLookup_zip_mem h)

/-- The sort `s` has no invariant and no equality of its own, and the fields of its constructors
have no refinements. -/
def ErasedSort (cs : List Constructor) (ss : List ADTSort) (s : Id) : Prop :=
  ∀ {c c0 : Id} {fs : List Param}, lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
    ∃ s0 tparams, lookup_sort ss s = .Ok (.Sort s0 tparams none none) ∧
      ∀ F ∈ param_types fs, erasedB F = true

theorem erasedSort_kn {cs : List Constructor} {ss : List ADTSort} {s : Id} (hs : s ∈ knSorts cs ss) :
    ErasedSort cs ss s := fun hc =>
  let ⟨s0, tparams, hl, hF⟩ := knS_ctor hs hc
  ⟨s0, tparams, hl, fun F hm => knF_erasedB F (hF F hm)⟩

theorem erasedSort_knR {cs : List Constructor} {ss : List ADTSort} {s : Id}
    (hs : s ∈ knRSorts st cs ss) : ErasedSort cs ss s := fun hc =>
  let ⟨s0, tparams, hl, hF⟩ := knRS_ctor hs hc
  ⟨s0, tparams, hl, fun F hm => knRF_erasedB F (hF F hm).1⟩

/-- The fields of data of a sort whose fields are of `erasedB`, at type arguments that are. -/
theorem erased_fields_of {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    (he : erasedBs tps = true) {c c0 s0 : Id} {fs : List Param}
    {tparams : List Id} {inv eq : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hl : lookup_sort ss s = .Ok (.Sort s0 tparams inv eq)) (har : tparams.length = tps.length)
    (hF : ∀ F ∈ param_types fs, erasedB F = true) :
    ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
      (∀ F ∈ param_types fs, pair_type (bind_types tparams tps []) (bind_types tparams tps []) [] F F =
        some []) ∧
      erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
  have hσ : ∀ x U, Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U →
      erasedB U = true := by
    intro x U h
    rw [Inox.TypeSubst.bindS_bind_types_lookup] at h
    exact erasedBs_iff.1 he U (knLookup_zip_mem h)
  refine ⟨(param_types fs).map (esubst fun x => (tparams.zip tps).lookup x),
    by simp [ctorTys, hc, hl, har], fun F hm => closed_pair _ fun z =>
    erasedB_closed z F (hF F hm), ?_⟩
  rw [show (fun x => (tparams.zip tps).lookup x) = Inox.TypeSubst.bindS Inox.TypeSubst.noS
    (bind_types tparams tps []) from
      funext fun x => (Inox.TypeSubst.bindS_bind_types_lookup tparams tps x).symm]
  generalize param_types fs = l at hF
  induction l with
  | nil => rfl
  | cons F l ih =>
    rw [List.map_cons, List.map_cons, erase_all_cons, ih fun F h => hF F (.tail _ h), esubst,
      erase_tsubst_dsubst (fun _ => rfl) F,
      erase_of_erasedB (erasedB_dsubst hσ F (hF F (.head _)))]

/-- The fields of a constructor of a sort of `ErasedSort`, at erased type arguments: Inox types
them at the types that `ctorTys` gives. -/
theorem erased_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    (hs : ErasedSort cs ss s) (he : erasedBs tps = true) {c c0 s0 : Id} {fs : List Param}
    {tparams : List Id} {eq : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hl : lookup_sort ss s = .Ok (.Sort s0 tparams none eq)) (har : tparams.length = tps.length) :
    ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
      (∀ F ∈ param_types fs, pair_type (bind_types tparams tps []) (bind_types tparams tps []) [] F F =
        some []) ∧
      erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
  obtain ⟨s1, tparams1, hl1, hF⟩ := hs hc
  rw [hl] at hl1
  cases hl1
  exact erased_fields_of he hc hl har hF

theorem knS_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts cs ss) (he : erasedBs tps = true) {c c0 s0 : Id} {fs : List Param}
    {tparams : List Id} {eq : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hl : lookup_sort ss s = .Ok (.Sort s0 tparams none eq)) (har : tparams.length = tps.length) :
    ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
      (∀ F ∈ param_types fs, pair_type (bind_types tparams tps []) (bind_types tparams tps []) [] F F =
        some []) ∧
      erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) :=
  erased_fields (erasedSort_kn hs) he hc hl har

/-- Inox gives a datatype of a sort of `ErasedSort` at erased type arguments to the values of its constructors
whose fields it gives the types that `ctorTys` gives. -/
theorem has_type_erasedS (hO : O.Sound) (hTW : O.TypingWF P) {s : Id} {tps : List Ty}
    (hs : ErasedSort (pCs P) (pSs P) s) (har : sortAr (pSs P) s tps.length = true)
    (he : erasedBs tps = true) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v (.ADTType s tps) = true ↔ ∃ c xs Fs, v = .ADTV c tps xs ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs (erase_all Fs) := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  rw [Inox.Lowered.has_type_adt hO hTW]
  have hes : erase_all tps = tps := erase_all_of_erasedBs he
  have hcl : ∀ U ∈ tps, pair_type [] [] [] U U = some [] := fun U hU =>
    closed_pair [] fun z => erasedB_closed z U (erasedBs_iff.1 he U hU)
  have key : ∀ {c c0 s0 : Id} {fs : List Param} {tparams : List Id} {eq : Option Id} {vs : List Value},
      lookup_ctor cs c = .Ok (.Constructor c0 s fs) → lookup_sort ss s = .Ok (.Sort s0 tparams none eq) →
      ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
        (Inox.Lowered.ParamsTyped O (.Program fns cs ss is eqs ft) (.Env (bind_types tparams tps []) []) vs fs ↔
          List.Forall₂ (fun v T => O.has_type (.Program fns cs ss is eqs ft) (.Env [] []) v T = true) vs
            (erase_all Fs)) := by
    intro c c0 s0 fs tparams eq vs hc hl
    simp only [sortAr, pSs, hl, beq_iff_eq] at har
    obtain ⟨Fs, hFs, hp, heq⟩ := erased_fields hs he hc hl har
    refine ⟨Fs, hFs, ?_⟩
    rw [knParams_closed hTW (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps hcl) hp, ← heq]
  constructor
  · rintro ⟨c, tps', vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hl, rfl, hp, -⟩
    obtain ⟨s1, tparams1, hl1, -⟩ := hs hc
    rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
    cases hl1
    obtain ⟨Fs, hFs, h⟩ := key (vs := vs) hc hl
    simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes] at hp ⊢
    exact ⟨c, vs, Fs, rfl, hFs, h.1 hp⟩
  · rintro ⟨c, xs, Fs, rfl, hF, h⟩
    simp only [pCs, pSs] at hF
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      have hF' := hF
      simp only [ctorTys, hk, hsr] at hF'
      split at hF'
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        obtain ⟨rfl, -⟩ := hss
        obtain ⟨s1, tparams1, hl1, -⟩ := hs hk
        simp only [pSs] at hl1
        rw [hsr] at hl1
        cases hl1
        obtain ⟨Fs', hFs', h'⟩ := key (vs := xs) hk hsr
        rw [hF] at hFs'
        cases hFs'
        refine ⟨c, _, xs, c', fl, _, _, _, _, rfl, hk, rfl, ?_, ?_, fun f hf => by cases hf⟩
        · simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes]
        · simp only [env_types]
          exact h'.2 h
      · cases hF'
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- Inox gives a datatype of `knSorts` at erased type arguments to the values of its constructors
whose fields it gives the types that `ctorTys` gives. -/
theorem has_type_knS (hO : O.Sound) (hTW : O.TypingWF P) {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
    (he : erasedBs tps = true) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v (.ADTType s tps) = true ↔ ∃ c xs Fs, v = .ADTV c tps xs ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs (erase_all Fs) :=
  has_type_erasedS hO hTW (erasedSort_kn hs) har he E v

/-! ## Data values related at their datatypes -/

theorem perL_of_fo {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    (∀ T ∈ Ts, FoKeysB P T) → TCVL O P Ts xs → TCVL O P Ts ys → canonDs xs = canonDs ys → PerL S Ts xs ys
  | _, _, _, _, _, .nil, .nil, _ => by simp only [PerL]
  | _, _, _, hT, hk, .cons hx tx, .cons hy ty, hc => by
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨perT_of_fo _ _ _ (hT _ (.head _)) (hk _ (.head _)) hx hy hc.1,
      perL_of_fo (fun T h => hT T (.tail _ h)) (fun T h => hk T (.tail _ h)) tx ty hc.2⟩

theorem perL_of_foI {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    (∀ T ∈ Ts, FoKeys P T) → (∀ T ∈ Ts, perTy P T = true) → TCVL O P Ts xs → TCVL O P Ts ys →
    canonDs xs = canonDs ys → PerL S Ts xs ys
  | _, _, _, _, _, _, .nil, .nil, _ => by simp only [PerL]
  | _, _, _, hT, hk, hp, .cons hx tx, .cons hy ty, hc => by
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨perT_of_foI _ _ _ (hT _ (.head _)) (hk _ (.head _)) (hp _ (.head _)) hx hy hc.1,
      perL_of_foI (fun T h => hT T (.tail _ h)) (fun T h => hk T (.tail _ h)) (fun T h => hp T (.tail _ h))
        tx ty hc.2⟩

/-- Data values related at their datatype, first-order or not. -/
theorem perT_adtV {s c d : Id} {tps t t' : List Ty} {xs ys : List Value} (heq : sortEq (pSs P) s = false) :
    PerT (fnSpecT O P) (.ADTType s tps) (.ADTV c t xs) (.ADTV d t' ys) ↔ perTy P (.ADTType s tps) = true ∧
      t = tps ∧ t' = tps ∧ d = c ∧ ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
        PerL (fnSpecT O P) (erase_all Fs) xs ys := by
  rcases (em (foI P (.ADTType s tps))).symm with hf | hf
  · rw [perT_adt hf]
    constructor
    · rintro ⟨hp, c', xs', ys', Fs, e1, e2, hF, h⟩
      simp only [Value.ADTV.injEq] at e1 e2
      obtain ⟨rfl, rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl, rfl⟩ := e2
      exact ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
    · rintro ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
      exact ⟨hp, _, _, _, Fs, rfl, rfl, hF, h⟩
  · constructor
    · intro h
      have hp := perT_perTy h
      obtain ⟨⟨ha, hb⟩, hc⟩ := perT_foI hf (fun _ h => by cases h) h
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      obtain ⟨_, _, Fs, e, hF, tx⟩ := tcv_adt ha
      simp only [Value.ADTV.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨_, _, Fs', e, hF', ty⟩ := tcv_adt hb
      simp only [Value.ADTV.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      cases hF.symm.trans hF'
      exact ⟨hp, rfl, rfl, rfl, Fs, hF, perL_of_foI (foTys_all.1 (ctorTys_foTys hF hf.1))
        (FoKeys.ctorTys hF hf.2) (perTy_fields hp hf.1 hF) tx ty hc⟩
    · rintro ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
      have tx := perL_tcvl h
      have ty := perL_tcvl (perL_symm h)
      refine (perT_foI_iff hf hp (fun _ h => by cases h)).2
        ⟨⟨.adt hF tx (by simp [heq]) rfl, .adt hF ty (by simp [heq]) rfl⟩, ?_⟩
      simp only [canonD, perL_foI (foTys_all.1 (ctorTys_foTys hF hf.1)) (FoKeys.ctorTys hF hf.2) h]

theorem perT_adt_cases {s : Id} {tps : List Ty} {a b : Value} (h : PerT (fnSpecT O P) (.ADTType s tps) a b) :
    ∃ c xs d ys, a = .ADTV c tps xs ∧ b = .ADTV d tps ys := by
  obtain ⟨c, xs, -, rfl, -⟩ := tcv_adt (perT_tcv _ _ _ h)
  obtain ⟨d, ys, -, rfl, -⟩ := tcv_adt (perT_tcv _ _ _ (perT_symm _ _ _ h))
  exact ⟨c, xs, d, ys, rfl, rfl⟩

theorem knLookup_zip_some : ∀ {ids : List Id} {Us : List Ty} {x : Id}, ids.length = Us.length → x ∈ ids →
    ∃ U ∈ Us, (ids.zip Us).lookup x = some U
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | y :: ids, U :: Us, x, hl, hm => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; exact ⟨U, by simp, by simp⟩
    · have hb : (x == y) = false := by simp [hxy]
      obtain ⟨U', hU, he⟩ := knLookup_zip_some (by simpa using hl) ((List.mem_cons.mp hm).resolve_left hxy)
      exact ⟨U', by simp [hU], by rw [hb]; exact he⟩

theorem fnD_le_fnDs {ρ : List (Id × Nat)} {Ts : List Ty} {T : Ty} (h : T ∈ Ts) :
    fnD ρ T ≤ fnDs ρ Ts := by
  induction Ts with
  | nil => cases h
  | cons U Us ih =>
    simp only [fnDs]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The fields of a datatype of `knRSorts` at types of `knR` without refinements are of `knR`, of
at most its depth. -/
theorem knR_fields {s c : Id} {tps Fs : List Ty} (hs : s ∈ knRSorts st (pCs P) (pSs P))
    (he : erasedBs tps = true) (hk : tps.all (foKeys (pCs P) (pSs P)) = true)
    (h : ∀ T ∈ tps, KnR st P T) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, KnR st P F ∧ fdR P F ≤ fdR P (.ADTType s tps) := by
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i c0 s' fs s0 tparams inv eq hc hl
    split at hF'
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, har⟩ := hcond
      obtain ⟨s1, tparams1, hl1, hkf⟩ := knRS_ctor hs hc
      rw [hl] at hl1
      cases hl1
      obtain ⟨Fs', hFs', -, heq⟩ := erased_fields (erasedSort_knR hs) he hc hl har
      rw [hF] at hFs'
      cases hFs'
      rw [heq]
      intro F hm
      obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
      have key := knR_dsubst (P := P) (st := st) (X := tparams)
        (m := fnDs (fnDepths (pCs P) (pSs P)) tps)
        (σ := Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))
        (fun x hx => by
          rw [Inox.TypeSubst.bindS_bind_types_lookup]
          obtain ⟨U, hU, e⟩ := knLookup_zip_some har hx
          exact ⟨U, e, h U hU, fnD_le_fnDs hU⟩)
        (fun x U hx => by
          rw [Inox.TypeSubst.bindS_bind_types_lookup] at hx
          exact erasedBs_iff.1 he U (knLookup_zip_mem hx))
        (fun x U hx => by
          rw [Inox.TypeSubst.bindS_bind_types_lookup] at hx
          exact List.all_eq_true.1 hk U (knLookup_zip_mem hx)) F0 (hkf F0 hm0).1
      refine ⟨key.1, ?_⟩
      have := (hkf F0 hm0).2
      have := key.2
      simp only [fdR, fnD] at this ⊢
      omega
    · cases hF'
  · cases hF'

/-! ## Typing and sameness, value by value -/

/-- What `PerOk` says of the values smaller than `n`. -/
def PerOkN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  (∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpecT O P) T v v)) ∧
  ∀ a b, sizeOf a < n → sizeOf b < n → O.has_type P (.Env [] []) a T = true →
    O.has_type P (.Env [] []) b T = true →
    ((∀ k, sameR O P k a b) ↔ PerT (fnSpecT O P) T a b) ∧
      ∀ m k, m ≤ k → sameR O P k a b → sameR O P m a b

theorem perOkN_of_ok {n : Nat} {T : Ty} (h : PerOk O P T) : PerOkN O P n T :=
  ⟨fun E v _ => h.1 E v, fun a b _ _ ha hb => ⟨h.2 a b ha hb, h.3 a b ha hb⟩⟩

theorem perOk_of_N {T : Ty} (h : ∀ n, PerOkN O P n T) : PerOk O P T :=
  ⟨fun E v => (h (sizeOf v + 1)).1 E v (Nat.lt_succ_self _),
    fun a b ha hb => ((h (max (sizeOf a) (sizeOf b) + 1)).2 a b (by omega) (by omega) ha hb).1,
    fun a b ha hb => ((h (max (sizeOf a) (sizeOf b) + 1)).2 a b (by omega) (by omega) ha hb).2⟩

theorem perOkN_self {n : Nat} (E : List Binding) : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) →
    (List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) xs Ts ↔ PerL (fnSpecT O P) Ts xs xs)
  | [], [], _, _ => by simp [PerL]
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp [PerL]
  | T :: Ts, x :: xs, h, hs => by
    simp only [List.forall₂_cons, PerL, (h T (.head _)).1 E x (hs x (.head _)),
      perOkN_self E (fun U hU => h U (.tail _ hU)) (fun y hy => hs y (.tail _ hy))]

theorem perOkN_same {n : Nat} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) → (∀ y ∈ ys, sizeOf y < n) →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs Ts →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) ys Ts →
    ((∀ k, 0 < k → List.Forall₂ (sameR O P k) xs ys) ↔ PerL (fnSpecT O P) Ts xs ys)
  | [], [], [], _, _, _, _, _ => by simp [PerL]
  | T :: Ts, x :: xs, y :: ys, h, hs, ht, hx, hy => by
    simp only [List.forall₂_cons] at hx hy
    simp only [List.forall₂_cons, PerL]
    rw [← perOkN_same (fun U hU => h U (.tail _ hU)) (fun z hz => hs z (.tail _ hz))
      (fun z hz => ht z (.tail _ hz)) hx.2 hy.2,
      ← ((h T (.head _)).2 x y (hs x (.head _)) (ht y (.head _)) hx.1 hy.1).1]
    refine ⟨fun hs => ⟨fun k => ?_, fun k hk => (hs k hk).2⟩, fun hs k hk => ⟨hs.1 k, hs.2 k hk⟩⟩
    by_cases hk : 0 < k
    · exact (hs k hk).1
    · exact same_zero (by omega) _ _
  | [], _ :: _, _, _, _, _, hx, _ | _ :: _, [], _, _, _, _, hx, _ => by cases hx
  | [], [], _ :: _, _, _, _, _, hy | _ :: _, _ :: _, [], _, _, _, _, hy => by cases hy

theorem perOkN_down {n : Nat} {m k : Int} (hmk : m ≤ k) : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) → (∀ y ∈ ys, sizeOf y < n) →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs Ts →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) ys Ts →
    List.Forall₂ (sameR O P k) xs ys → List.Forall₂ (sameR O P m) xs ys
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, h, hs, ht, .cons hx hxs, .cons hy hys, .cons r rs =>
    .cons (((h _ (.head _)).2 _ _ (hs _ (.head _)) (ht _ (.head _)) hx hy).2 m k hmk r)
      (perOkN_down hmk (fun U hU => h U (.tail _ hU)) (fun z hz => hs z (.tail _ hz))
        (fun z hz => ht z (.tail _ hz)) hxs hys rs)

/-- Values of a first-order type that isn't a tuple, which Inox gives it exactly to the values of
type-checked closures of it. -/
theorem perOkN_fo (hO : O.Sound) {n : Nat} {T : Ty} (hF : FoTy P T) (hFk : FoKeysB P T) (hn : ∀ Ts, T ≠ .TupleType Ts)
    (hv : ∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ TCV O P T v)) :
    PerOkN O P n T := by
  refine ⟨fun E v hs => by
    rw [hv E v hs, perT_fo_iff (perFo_iff.2 ⟨hF, hFk⟩) hn]; exact ⟨fun h => ⟨⟨h, h⟩, rfl⟩, fun h => h.1.1⟩,
    fun a b sa sb ha hb => ?_⟩
  rw [hv [] a sa] at ha
  rw [hv [] b sb] at hb
  have va := tcv_valTy ha
  have vb := tcv_valTy hb
  refine ⟨?_, fun m k hmk hs => ?_⟩
  · rw [perT_fo_iff (perFo_iff.2 ⟨hF, hFk⟩) hn]
    refine ⟨fun hs => ⟨⟨ha, hb⟩, (same_fo hO.toSoundRest Int.one_pos hF hFk.keys va vb).1 (hs 1)⟩,
      fun hc k => ?_⟩
    by_cases hk : 0 < k
    · exact (same_fo hO.toSoundRest hk hF hFk.keys va vb).2 hc.2
    · exact same_zero (by omega) _ _
  · by_cases hm : 0 < m
    · exact (same_fo hO.toSoundRest hm hF hFk.keys va vb).2
        ((same_fo hO.toSoundRest (by omega) hF hFk.keys va vb).1 hs)
    · exact same_zero (by omega) _ _

/-- At a first-order type, Inox gives the values that are the same as themselves as functions
exactly to the values of type-checked closures. -/
theorem tyIffN_of_fo {n : Nat} {T : Ty} (hF : FoTy P T) (hFk : FoKeysB P T) (h : PerOkN O P n T) :
    ∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ TCV O P T v) := fun E v hs => by
  rw [h.1 E v hs]
  exact ⟨fun h => perT_tcv _ _ _ h, fun h => perT_of_fo _ _ _ hF hFk h h rfl⟩

theorem mapV_sizes {k t : Ty} {xs : List MapEntry} {d : Value} :
    sizeOf d < sizeOf (Value.MapV k t xs d) ∧
      ∀ a b, MapEntry.MapEntry a b ∈ xs → sizeOf b < sizeOf (Value.MapV k t xs d) := by
  simp only [Value.MapV.sizeOf_spec]
  refine ⟨by omega, fun a b hm => ?_⟩
  have := List.sizeOf_lt_of_mem hm
  simp only [MapEntry.MapEntry.sizeOf_spec] at this
  omega

theorem lookupK_size {k t : Ty} {xs : List MapEntry} {d : Value} (κ : Int) :
    sizeOf (lookupK κ xs d) < sizeOf (Value.MapV k t xs d) := by
  rcases lookupK_mem κ xs d with h | ⟨⟨a, b⟩, hm, h⟩ <;> rw [h]
  · exact mapV_sizes.1
  · exact mapV_sizes.2 a b hm

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

theorem perOkN_tuple {n : Nat} {Ts : List Ty} (hc : ∀ T ∈ Ts, PerOkN O P n T) :
    PerOkN O P (n + 1) (.TupleType Ts) := by
  have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.TupleType Ts) = true ↔
      PerT (fnSpecT O P) (.TupleType Ts) v v) := by
    intro E v hs
    rw [Inox.Lowered.has_type_tuple hO hTW, perT_tuple]
    constructor
    · rintro ⟨vs, rfl, hv⟩
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact ⟨vs, vs, rfl, rfl, (perOkN_self E hc
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).1 hv⟩
    · rintro ⟨vs, ws, rfl, e, hv⟩
      cases e
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact ⟨vs, rfl, (perOkN_self E hc
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).2 hv⟩
  refine ⟨self, fun a b sa sb ha hb => ?_⟩
  obtain ⟨xs, rfl, hx⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 ha
  obtain ⟨ys, rfl, hy⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 hb
  simp only [Value.TupleV.sizeOf_spec] at sa sb
  have szx : ∀ x ∈ xs, sizeOf x < n := fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
  have szy : ∀ y ∈ ys, sizeOf y < n := fun y hy => by have := List.sizeOf_lt_of_mem hy; omega
  rw [perT_tuple]
  simp only [Value.TupleV.injEq, exists_and_left, exists_eq_left',
    ← perOkN_same hc szx szy hx hy]
  refine ⟨⟨fun hs k hk => (same_tuple hk).1 (hs k), fun hs k => ?_⟩, fun m k hmk hs => ?_⟩
  · by_cases hk : 0 < k
    · exact (same_tuple hk).2 (hs k hk)
    · exact same_zero (by omega) _ _
  · by_cases hm : 0 < m
    · exact (same_tuple hm).2 (perOkN_down hmk hc szx szy hx hy ((same_tuple (by omega)).1 hs))
    · exact same_zero (by omega) _ _

theorem perOkN_adt {n : Nat} {s : Id} {tps : List Ty} (hs : ErasedSort (pCs P) (pSs P) s)
    (hq : sortEq (pSs P) s = false) (har : sortAr (pSs P) s tps.length = true)
    (he : erasedBs tps = true) (hp : perTy P (.ADTType s tps) = true)
    (hc : ∀ {c Fs}, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ F ∈ erase_all Fs, PerOkN O P n F) :
    PerOkN O P (n + 1) (.ADTType s tps) := by
  have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.ADTType s tps) = true ↔
      PerT (fnSpecT O P) (.ADTType s tps) v v) := by
    intro E v hsz
    rw [has_type_erasedS hO hTW hs har he]
    constructor
    · rintro ⟨c, xs, Fs, rfl, hF, hx⟩
      simp only [Value.ADTV.sizeOf_spec] at hsz
      exact (perT_adtV hq).2 ⟨hp, rfl, rfl, rfl, Fs, hF, (perOkN_self [] (hc hF)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).1 hx⟩
    · intro hpv
      obtain ⟨c, xs, d, ys, rfl, e⟩ := perT_adt_cases hpv
      cases e
      obtain ⟨-, -, -, -, Fs, hF, hl⟩ := (perT_adtV hq).1 hpv
      simp only [Value.ADTV.sizeOf_spec] at hsz
      exact ⟨c, xs, Fs, rfl, hF, (perOkN_self [] (hc hF)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).2 hl⟩
  refine ⟨self, fun a b sa sb ha hb => ?_⟩
  obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := (has_type_erasedS hO hTW hs har he [] _).1 ha
  obtain ⟨d, ys, Fs', rfl, hF', hy⟩ := (has_type_erasedS hO hTW hs har he [] _).1 hb
  have hse := sort_equality_none_of_cmp hF hq
  simp only [Value.ADTV.sizeOf_spec] at sa sb
  have szx : ∀ x ∈ xs, sizeOf x < n := fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
  have szy : ∀ y ∈ ys, sizeOf y < n := fun y hy => by have := List.sizeOf_lt_of_mem hy; omega
  rw [perT_adtV hq]
  refine ⟨⟨?_, ?_⟩, fun m k hmk hsm => ?_⟩
  · intro hsm
    obtain ⟨rfl, -⟩ := (same_adt Int.one_pos hse).1 (hsm 1)
    rw [hF] at hF'
    cases hF'
    have hl := perOkN_same (hc hF) szx szy hx hy
    exact ⟨hp, rfl, rfl, rfl, Fs, hF, hl.1 fun k hk => ((same_adt hk hse).1 (hsm k)).2⟩
  · rintro ⟨-, -, -, rfl, Fs'', hF'', hp'⟩
    rw [hF] at hF' hF''
    cases hF'
    cases hF''
    have hl := perOkN_same (hc hF) szx szy hx hy
    intro k
    by_cases hk : 0 < k
    · exact (same_adt hk hse).2 ⟨rfl, hl.2 hp' k hk⟩
    · exact same_zero (by omega) _ _
  · by_cases hm : 0 < m
    · obtain ⟨rfl, hl'⟩ := (same_adt (by omega) hse).1 hsm
      rw [hF] at hF'
      cases hF'
      exact (same_adt hm hse).2 ⟨rfl, perOkN_down hmk (hc hF) szx szy hx hy hl'⟩
    · exact same_zero (by omega) _ _

/-- Inox gives a type of sets exactly to the type-checked values of the type, where it does so at
the type of the elements, by the size of the values. -/
theorem tyIffN_set {n : Nat} {T : Ty}
    (hT : ∀ E x, sizeOf x < n → (O.has_type P (.Env [] E) x T = true ↔ TCV O P T x)) :
    ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.SetType T) = true ↔
      TCV O P (.SetType T) v) := by
  intro E v hs
  rw [Inox.Lowered.has_type_set hO hTW]
  simp only [env_types, resolve_empty hO]
  constructor
  · rintro ⟨t, xs, rfl, h1, h2, m, h3⟩
    simp only [Value.SetV.sizeOf_spec] at hs
    exact .set (hA := ⟨m, h3⟩) (tcve_iff.2 fun x hx =>
        (hT E x (by have := List.sizeOf_lt_of_mem hx; omega)).1 (h2 x hx))
      (storedOk_iff.2 ⟨h1, prims_distinct_of_values hO.toSoundRest h3⟩)
  · intro hv
    obtain ⟨t, xs, rfl, hx, hok, hA⟩ := tcva_set hv
    simp only [Value.SetV.sizeOf_spec] at hs
    exact ⟨t, xs, rfl, (storedOk_iff.1 hok).1, fun x hm =>
      (hT E x (by have := List.sizeOf_lt_of_mem hm; omega)).2 (hx x hm), hA⟩

/-- Inox gives a type of maps of keys of `keyTy` exactly to its type-checked values, where it does so
at the type of the values, by the size of the values. -/
theorem tyIffN_map {n : Nat} {K V : Ty} (hk : keyTy K = true)
    (hV : ∀ E x, sizeOf x < n → (O.has_type P (.Env [] E) x V = true ↔ TCV O P V x)) :
    ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.MapType K V) = true ↔
      TCV O P (.MapType K V) v) := by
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
  intro E v hs
  rw [Inox.Lowered.has_type_map hO hTW]
  simp only [env_types, resolve_empty hO]
  constructor
  · rintro ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, m, h5⟩
    have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun ⟨a, b⟩ hm => (hkey E a).1 (h4 a b hm).1
    have : Asked (Ask.admitted O P (.MapType K V) (.MapV kt vt xs d)) := ⟨m, h5⟩
    exact .map (tcvm_iff.2 fun a b hm => ⟨tcv_of_sh hO _ _ _ (Nat.lt_succ_self _) hsh
        ((hkey E a).1 (h4 a b hm).1), (hV E b (by have := (mapV_sizes (k := kt) (t := vt) (d := d)).2 a b hm; omega)).1
          (h4 a b hm).2⟩) ((hV E d (by have := (mapV_sizes (k := kt) (t := vt) (xs := xs) (d := d)).1; omega)).1 h3)
      ⟨storedOk_iff.2 ⟨h1, (pd kx).1 h5⟩, h2⟩
  · intro hv
    obtain ⟨kt, vt, xs, d, rfl, hm, hd, hok, ht⟩ := tcv_map hv
    obtain ⟨h1, hdist⟩ := storedOk_iff.1 hok
    have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun ⟨a, b⟩ he => tcv_valTy (hm a b he).1
    exact ⟨kt, vt, xs, d, rfl, h1, ht,
      (hV E d (by have := (mapV_sizes (k := kt) (t := vt) (xs := xs) (d := d)).1; omega)).2 hd,
      fun a b hab => ⟨(hkey E a).2 (tcv_valTy (hm a b hab).1),
        (hV E b (by have := (mapV_sizes (k := kt) (t := vt) (d := d)).2 a b hab; omega)).2 (hm a b hab).2⟩, 0,
      (pd kx).2 hdist⟩

end

/-! ## Maps of function values -/

theorem cmpTy_of_cmpK {T : Ty} (h : cmpK (pCs P) (pSs P) T = true) : CmpP P T := by
  refine ⟨fun U => cmpK (pCs P) (pSs P) U = true ∨ CmpP P U, .inl h, fun U hU => ?_⟩
  rcases hU with hU | hU
  · cases U
    case FunctionType => simp only [CmpStep]
    case TupleType Ts =>
      simp only [cmpK] at hU
      simp only [CmpStep]
      exact fun T hT => .inl (cmpKs_iff.1 hU T hT)
    all_goals
      simp only [cmpK, Bool.and_eq_true] at hU
      exact cmpStep_mono (fun _ h => .inr h) (cmpTy_of_fo hU.1 hU.2).step
  · exact cmpStep_mono (fun _ h => .inr h) hU.step

theorem relM_self_of {R : Ty → Value → Value → Prop} {K V : Ty} : ∀ {l : List MapEntry},
    (∀ e ∈ l, FoRel P K (entryKey e) (entryKey e) ∧ R V (entryVal e) (entryVal e)) → RelM P R K V l l
  | [], _ => trivial
  | .MapEntry _ _ :: _, h => ⟨(h _ (.head _)).1, (h _ (.head _)).2, relM_self_of fun e he => h e (.tail _ he)⟩

/-- Distinct keys that equality compares as values are of distinct classes. -/
theorem knCls_of_prims {xs : List MapEntry} (hp : ∀ e ∈ xs, eq_prim (entryKey e) = true)
    (h : prims_distinct (map_keys xs) = true) (κ : Int) : (clsE κ xs).length ≤ 1 := by
  induction xs with
  | nil => simp [clsE]
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    have hk := hp _ (.head _)
    simp only [entryKey] at hk
    simp only [map_keys, prims_distinct_iff, List.pairwise_cons] at h
    have ih := ih (fun e he => hp e (.tail _ he)) ((prims_distinct_iff _).mpr h.2)
    rw [clsE_cons]
    split
    · next hκ =>
      suffices hn : clsE κ es = [] by simp [hn]
      refine List.filter_eq_nil_iff.mpr fun e he hκ' => ?_
      have hc : canonD k = canonD (entryKey e) :=
        eqKey_eq_iff.mp (hκ.trans (by simpa using hκ' : eqKey (entryKey e) = κ).symm)
      have hk' := hp e (.tail _ he)
      refine h.1 (entryKey e) (by obtain ⟨k', w⟩ := e; exact mem_keys.mpr ⟨w, he⟩) hk ?_
      revert hc hk hk'
      generalize entryKey e = k'
      cases k <;> cases k' <;> simp [eq_prim, canonD]
    · exact ih

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- Inox gives a type of maps of keys of `keyTy` to values that hold functions exactly to the maps
that are the same as themselves as functions, and two of them are the same at every depth where they
are as functions, where it does so at the type of the values. -/
theorem perOkN_map {n : Nat} {K V : Ty} (hk : keyTy K = true) (hck : FoKeysB P (.MapType K V))
    (hnf : foTy (pSs P) (foSorts (pCs P) (pSs P)) V = false) (hC : CmpP P V)
    (hpV : perTy P V = true) (hV : PerOkN O P n V) : PerOkN O P (n + 1) (.MapType K V) := by
  have szd : ∀ {k t : Ty} {xs : List MapEntry} {d : Value}, sizeOf (Value.MapV k t xs d) < n + 1 →
      sizeOf d < n := fun {k t xs d} h => by
    have := (mapV_sizes (k := k) (t := t) (xs := xs) (d := d)).1; omega
  have sze : ∀ {k t : Ty} {xs : List MapEntry} {d a b : Value}, sizeOf (Value.MapV k t xs d) < n + 1 →
      MapEntry.MapEntry a b ∈ xs → sizeOf b < n := fun {k t xs d a b} h hm => by
    have := (mapV_sizes (k := k) (t := t) (xs := xs) (d := d)).2 a b hm; omega
  have szl : ∀ {k t : Ty} {xs : List MapEntry} {d : Value} (κ : Int),
      sizeOf (Value.MapV k t xs d) < n + 1 → sizeOf (lookupK κ xs d) < n := fun {k t xs d} κ h => by
    have := lookupK_size (k := k) (t := t) (xs := xs) (d := d) κ; omega
  have hKfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true := by cases K <;> simp_all [keyTy, foTy]
  have hf : ¬ foI P (.MapType K V) := fun h => by have h1 := h.1; simp [foTy, hnf] at h1
  have hKk : FoKeysB P (.MapType K .UnitType) := FoKeysB.key hck
  have hKp : perFo P K = true := perFo_key hKfo hKk
  have hp : perTy P (.MapType K V) = true := by simp only [FoKeysB] at hKk; simp [perTy, hKfo, hKk, hpV]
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
  have shape : ∀ {E : List Binding} {v : Value}, O.has_type P (.Env [] E) v (.MapType K V) = true →
      ∃ kt vt xs d, v = .MapV kt vt xs d ∧ erase kt = erase K ∧ erase vt = erase V ∧
        O.has_type P (.Env [] E) d V = true ∧
        (∀ a b, MapEntry.MapEntry a b ∈ xs → O.has_type P (.Env [] E) a K = true ∧
          O.has_type P (.Env [] E) b V = true) ∧
        (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) ∧ prims_distinct (map_keys xs) = true := by
    intro E v h
    rw [Inox.Lowered.has_type_map hO hTW] at h
    simp only [env_types, resolve_empty hO] at h
    obtain ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, n, h5⟩ := h
    have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true :=
      fun ⟨a, b⟩ hm => (hkey E a).1 (h4 a b hm).1
    exact ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, kx, (pd kx).1 h5⟩
  -- a map of these types whose entries the semantics admits is one that it admits
  have adm : ∀ {kt vt : Ty} {xs : List MapEntry} {d : Value}, erase kt = erase K → erase vt = erase V →
      TCV O P V d → (∀ a b, MapEntry.MapEntry a b ∈ xs → TCV O P V b) →
      (∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) → prims_distinct (map_keys xs) = true →
      TCV O P (.MapType K V) (.MapV kt vt xs d) := fun h1 h2 hd he kx hp =>
    .map (hA := ⟨0, (pd kx).2 hp⟩)
      (tcvm_iff.2 fun a b hm => ⟨tcv_of_sh hO _ K _ (Nat.lt_succ_self _) hsh (kx _ hm), he a b hm⟩) hd
      ⟨storedOk_iff.2 ⟨h1, hp⟩, h2⟩
  have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.MapType K V) = true ↔
      PerT (fnSpecT O P) (.MapType K V) v v) := by
    intro E v sv
    constructor
    · intro h
      obtain ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, kx, hd⟩ := shape h
      have hC : TCV O P (.MapType K V) (.MapV kt vt xs d) := adm h1 h2 (perT_tcv _ _ _ ((hV.1 E d (szd sv)).1 h3))
        (fun a b hm => perT_tcv _ _ _ ((hV.1 E b (sze sv hm)).1 (h4 a b hm).2)) kx hd
      refine perT_map_intro hf ⟨hC, hC⟩ hp ((hV.1 E d (szd sv)).1 h3)
        ⟨⟨storedOk_iff.2 ⟨h1, hd⟩, storedOk_iff.2 ⟨h1, hd⟩⟩, h2, h2⟩ fun κ => .inl (relM_self_of ?_)
      intro e he
      obtain ⟨a, b⟩ := e
      have hm := (List.mem_filter.1 he).1
      exact ⟨⟨hKp, kx _ hm, kx _ hm, rfl⟩, (hV.1 E b (sze sv hm)).1 (h4 a b hm).2⟩
    · intro hpv
      obtain ⟨-, -, -, kt, vt, xs, d, _, _, _, _, rfl, e, -, hok, hc⟩ := (perT_map hf).1 hpv
      cases e
      obtain ⟨sd, se⟩ := perT_map_self hf hpv
      have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true := fun e he =>
        (relC_mem_left (hc (eqKey (entryKey e))) e (List.mem_filter.2 ⟨he, by simp⟩)).1
      obtain ⟨⟨s1, -⟩, h2, -⟩ := hok
      obtain ⟨h1, hd⟩ := storedOk_iff.1 s1
      rw [Inox.Lowered.has_type_map hO hTW]
      simp only [env_types, resolve_empty hO]
      exact ⟨kt, vt, xs, d, rfl, h1, h2, (hV.1 E d (szd sv)).2 sd,
        fun a b hm => ⟨(hkey E a).2 (kx _ hm), (hV.1 E b (sze sv hm)).2 (se _ hm)⟩, 0, (pd kx).2 hd⟩
  refine ⟨self, fun a b sa sb ha hb => ⟨?_, fun m n hmn hs => ?_⟩⟩
  rotate_left
  · obtain ⟨ka, ta, xs, da, rfl, a1, -, a3, a4, kx, -⟩ := shape ha
    have hki : keysInf P ka = true := by rw [keysInf_erase a1]; exact keysInf_countless (FoKeysB.keys hck).countless
    obtain ⟨kb, tb, ys, db, rfl, -, -, b3, b4, ky, -⟩ := shape hb
    have tl : ∀ {zs : List MapEntry} {δ : Value}, O.has_type P (.Env [] []) δ V = true →
        (∀ a b, MapEntry.MapEntry a b ∈ zs → O.has_type P (.Env [] []) a K = true ∧
          O.has_type P (.Env [] []) b V = true) →
        ∀ κ, O.has_type P (.Env [] []) (lookupK κ zs δ) V = true := fun hd hz κ => by
      rcases lookupK_mem κ _ _ with h | ⟨⟨a, b⟩, hm, h⟩ <;> rw [h]
      · exact hd
      · exact (hz a b hm).2
    have vk : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true := fun x hx =>
      (List.mem_append.1 hx).elim (kx x) (ky x)
    by_cases hm : 0 < m
    · obtain ⟨h1, h2, h3⟩ := (same_map_cls hO.toSoundRest (by omega) hKfo (FoKeysB.keys hck).mapK hki vk).1 hs
      exact (same_map_cls hO.toSoundRest hm hKfo (FoKeysB.keys hck).mapK hki vk).2 ⟨(hV.2 _ _ (szd sa) (szd sb) a3 b3).2 _ _ hmn h1,
        fun x hx => (hV.2 _ _ (szl _ sa) (szl _ sb) (tl a3 a4 _) (tl b3 b4 _)).2 _ _ hmn (h2 x hx),
        fun y hy => (hV.2 _ _ (szl _ sb) (szl _ sa) (tl b3 b4 _) (tl a3 a4 _)).2 _ _ hmn (h3 y hy)⟩
    · exact same_zero (by omega) _ _
  obtain ⟨ka, ta, xs, da, rfl, a1, a2, a3, a4, kx, px⟩ := shape ha
  obtain ⟨kb, tb, ys, db, rfl, b1, b2, b3, b4, ky, py⟩ := shape hb
  have ux := knCls_of_prims (fun e he => (keyTy_val hk (kx e he)).2) px
  have uy := knCls_of_prims (fun e he => (keyTy_val hk (ky e he)).2) py
  have tl : ∀ {zs : List MapEntry} {δ : Value}, O.has_type P (.Env [] []) δ V = true →
      (∀ a b, MapEntry.MapEntry a b ∈ zs → O.has_type P (.Env [] []) a K = true ∧
        O.has_type P (.Env [] []) b V = true) →
      ∀ κ, O.has_type P (.Env [] []) (lookupK κ zs δ) V = true := fun hd hz κ => by
    rcases lookupK_mem κ _ _ with h | ⟨⟨a, b⟩, hm, h⟩ <;> rw [h]
    · exact hd
    · exact (hz a b hm).2
  have hki : keysInf P ka = true := by rw [keysInf_erase a1]; exact keysInf_countless (FoKeysB.keys hck).countless
  have hl := fun κ => (hV.2 _ _ (szl κ sa) (szl κ sb) (tl a3 a4 κ) (tl b3 b4 κ)).1
  have hl' := fun κ => (hV.2 _ _ (szl κ sb) (szl κ sa) (tl b3 b4 κ) (tl a3 a4 κ)).1
  have hdd := (hV.2 da db (szd sa) (szd sb) a3 b3).1
  have vk : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true := fun x hx =>
    (List.mem_append.1 hx).elim (kx x) (ky x)
  have sz : ∀ {x y : Value}, (∀ n, 0 < n → sameR O P n x y) → ∀ n, sameR O P n x y := fun h n => by
    by_cases hn : 0 < n
    · exact h n hn
    · exact same_zero (by omega) _ _
  rw [perT_map hf]
  constructor
  · intro hs
    have hm := fun n (hn : 0 < n) => (same_map_cls hO.toSoundRest hn hKfo (FoKeysB.keys hck).mapK hki vk).1 (hs n)
    have hd' := hdd.1 (sz fun n hn => (hm n hn).1)
    have hlk : ∀ κ, PerT (fnSpecT O P) V (lookupK κ xs da) (lookupK κ ys db) := fun κ => by
      by_cases hx : ∃ x ∈ xs, eqKey (entryKey x) = κ
      · obtain ⟨x, hx, rfl⟩ := hx
        exact (hl _).1 (sz fun n hn => (hm n hn).2.1 x hx)
      by_cases hy : ∃ y ∈ ys, eqKey (entryKey y) = κ
      · obtain ⟨y, hy, rfl⟩ := hy
        exact perT_symm _ _ _ ((hl' _).1 (sz fun n hn => (hm n hn).2.2 y hy))
      have nx : clsE κ xs = [] := List.filter_eq_nil_iff.mpr fun e he hκ => hx ⟨e, he, by simpa using hκ⟩
      have ny : clsE κ ys = [] := List.filter_eq_nil_iff.mpr fun e he hκ => hy ⟨e, he, by simpa using hκ⟩
      rw [lookupK_nil nx, lookupK_nil ny]
      exact hd'
    exact ⟨⟨adm a1 a2 (perT_tcv _ _ _ hd') (fun a b hm => perT_tcv _ _ _ ((hV.1 [] b (sze sa hm)).1 (a4 a b hm).2)) kx px,
        adm b1 b2 (perT_tcv _ _ _ (perT_symm _ _ _ hd'))
          (fun a b hm => perT_tcv _ _ _ ((hV.1 [] b (sze sb hm)).1 (b4 a b hm).2)) ky py⟩, hp, hKfo, ka, ta, xs, da, kb, tb, ys, db, rfl, rfl, hd',
      ⟨⟨storedOk_iff.2 ⟨a1, px⟩, storedOk_iff.2 ⟨b1, py⟩⟩, a2, b2⟩,
      fun κ => relC_of_lookup hC hKp (ux κ) (uy κ) kx ky (hlk κ)⟩
  · rintro ⟨-, -, -, _, _, _, _, _, _, _, _, e1, e2, hd, -, hc⟩
    cases e1
    cases e2
    refine sz fun n hn => (same_map_cls hO.toSoundRest hn hKfo (FoKeysB.keys hck).mapK hki vk).2 ⟨hdd.2 hd n,
      fun x _ => (hl _).2 (relC_head (hc _) hd) n,
      fun y _ => (hl' _).2 (perT_symm _ _ _ (relC_head (hc _) hd)) n⟩

end

/-! ## Sets of function values -/

/-- A value that is the same as one of a list at every depth is the same as one of them at all
depths, where the values that are the same at a depth are the same at the smaller ones. -/
theorem same_all_mem {x : Value} : ∀ {ys : List Value},
    (∀ y ∈ ys, ∀ m n, m ≤ n → sameR O P n x y → sameR O P m x y) →
    (∀ n, 0 < n → ∃ y ∈ ys, sameR O P n x y) → ∃ y ∈ ys, ∀ n, sameR O P n x y
  | [], _, h => by simpa using h 1 (by omega)
  | y :: ys, hd, h => by
    by_cases hy : ∀ n, sameR O P n x y
    · exact ⟨y, .head _, hy⟩
    obtain ⟨k, hk⟩ := not_forall.1 hy
    obtain ⟨z, hz, h⟩ := same_all_mem (ys := ys) (fun z hz => hd z (.tail _ hz)) fun n hn => by
      obtain ⟨z, hz, hs⟩ := h (max n k) (by omega)
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd (hd _ (.head _) k _ (by omega) hs) hk
      · exact ⟨z, hz, hd z (.tail _ hz) n _ (by omega) hs⟩
    exact ⟨z, .tail _ hz, h⟩

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- Inox gives a type of sets of values that hold functions exactly to the sets that are the same as
themselves as functions, and two of them are the same at every depth where they are as functions,
where it does so at the type of the elements, by the size of the values. -/
theorem perOkN_set {n : Nat} {T : Ty} (hnf : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = false)
    (hpT : perTy P T = true) (hT : PerOkN O P n T) : PerOkN O P (n + 1) (.SetType T) := by
  have hf : ¬foI P (.SetType T) := fun h => by
    have h := h.1
    simp only [foTy, hnf, Bool.false_eq_true] at h
  have hp : perTy P (.SetType T) = true := by simp only [perTy, hpT, Bool.or_true]
  have mem : ∀ {t : Ty} {xs : List Value} {x : Value}, x ∈ xs → sizeOf (Value.SetV t xs) < n + 1 →
      sizeOf x < n := fun hx hs => by
    have := List.sizeOf_lt_of_mem hx; simp only [Value.SetV.sizeOf_spec] at hs; omega
  have shape : ∀ {E : List Binding} {v : Value}, sizeOf v < n + 1 →
      O.has_type P (.Env [] E) v (.SetType T) = true →
      ∃ t xs, v = .SetV t xs ∧ (∀ x ∈ xs, O.has_type P (.Env [] E) x T = true) ∧
        TCV O P (.SetType T) (.SetV t xs) := by
    intro E v hs h
    rw [Inox.Lowered.has_type_set hO hTW] at h
    simp only [env_types, resolve_empty hO] at h
    obtain ⟨t, xs, rfl, h1, h2, m, h3⟩ := h
    exact ⟨t, xs, rfl, h2, .set (hA := ⟨m, h3⟩)
      (tcve_iff.2 fun x hx => perT_tcv _ _ _ ((hT.1 E x (mem hx hs)).1 (h2 x hx)))
      (storedOk_iff.2 ⟨h1, prims_distinct_of_values hO.toSoundRest h3⟩)⟩
  have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.SetType T) = true ↔
      PerT (fnSpecT O P) (.SetType T) v v) := by
    intro E v hs
    constructor
    · intro h
      obtain ⟨t, xs, rfl, h2, hc⟩ := shape hs h
      exact perT_set_intro hf ⟨hc, hc⟩ hp (setR_self fun x hx => (hT.1 E x (mem hx hs)).1 (h2 x hx))
    · intro h
      obtain ⟨hc, -, t, xs, _, _, rfl, e, hs'⟩ := (perT_set hf).1 h
      cases e
      rw [Inox.Lowered.has_type_set hO hTW]
      simp only [env_types, resolve_empty hO]
      cases hc.1 with
      | base h0 => simp [baseV] at h0
      | set _ hok =>
        rename_i hA
        exact ⟨t, xs, rfl, (storedOk_iff.1 hok).1, fun x hx => (hT.1 E x (mem hx hs)).2 (by
          obtain ⟨y, -, h⟩ := hs'.1 x hx
          exact perT_trans _ _ _ _ h (perT_symm _ _ _ h)), hA.out⟩
  refine ⟨self, fun a b sa sb ha hb => ⟨?_, fun m k hmk hs => ?_⟩⟩
  all_goals
    obtain ⟨t, xs, rfl, hx, ca⟩ := shape sa ha
    obtain ⟨t', ys, rfl, hy, cb⟩ := shape sb hb
  · constructor
    · intro hs
      have hs := fun k (hk : 0 < k) => (same_set hk).1 (hs k)
      refine perT_set_intro hf ⟨ca, cb⟩ hp ⟨fun x h => ?_, fun y h => ?_⟩
      · obtain ⟨y, hm, h'⟩ := same_all_mem (fun y hm =>
          (hT.2 x y (mem h sa) (mem hm sb) (hx x h) (hy y hm)).2) fun k hk => (hs k hk).1 x h
        exact ⟨y, hm, (hT.2 _ _ (mem h sa) (mem hm sb) (hx x h) (hy y hm)).1.1 h'⟩
      · obtain ⟨x, hm, h'⟩ := same_all_mem (fun x hm =>
          (hT.2 y x (mem h sb) (mem hm sa) (hy y h) (hx x hm)).2) fun k hk => (hs k hk).2 y h
        exact ⟨x, hm, perT_symm _ _ _
          ((hT.2 _ _ (mem h sb) (mem hm sa) (hy y h) (hx x hm)).1.1 h')⟩
    · intro h k
      obtain ⟨-, -, _, _, _, _, e1, e2, hs⟩ := (perT_set hf).1 h
      cases e1
      cases e2
      by_cases hk : 0 < k
      · refine (same_set hk).2 ⟨fun x h => ?_, fun y h => ?_⟩
        · obtain ⟨y, hm, h'⟩ := hs.1 x h
          exact ⟨y, hm, (hT.2 _ _ (mem h sa) (mem hm sb) (hx x h) (hy y hm)).1.2 h' k⟩
        · obtain ⟨x, hm, h'⟩ := hs.2 y h
          exact ⟨x, hm, (hT.2 _ _ (mem h sb) (mem hm sa) (hy y h) (hx x hm)).1.2
            (perT_symm _ _ _ h') k⟩
      · exact same_zero (by omega) _ _
  · by_cases hm : 0 < m
    · obtain ⟨h1, h2⟩ := (same_set (by omega)).1 hs
      refine (same_set hm).2 ⟨fun x h => ?_, fun y h => ?_⟩
      · obtain ⟨y, hm, h'⟩ := h1 x h
        exact ⟨y, hm, (hT.2 _ _ (mem h sa) (mem hm sb) (hx x h) (hy y hm)).2 _ _ hmk h'⟩
      · obtain ⟨x, hm, h'⟩ := h2 y h
        exact ⟨x, hm, (hT.2 _ _ (mem h sb) (mem hm sa) (hy y h) (hx x hm)).2 _ _ hmk h'⟩
    · exact same_zero (by omega) _ _

end

/-! ## The types of `knR` -/

/-- The questions that the type of an admitted closure asks are determined, at the types of
functions of `knR`. -/
structure TypesDetR (O : Oracle) (P : Program) : Prop where
  fn : ∀ {st : Bool} {Ts : List Ty} {U : Ty} {f : Value} {E : List Binding}, KnR st P (.FunctionType Ts U) →
    admitted O P (.FunctionType Ts U) f = true →
    O.WF (.function_has_type P (.Env [] E) f Ts U) ∧
      O.WF (.function_terminates P (.Env [] E) f Ts) ∧ O.WF (.congruent P f)

theorem TypesDetR.det (h : TypesDetR O P) : TypesDet O P :=
  ⟨fun hT ha => h.fn (st := false) (knR_of_kn _ hT) ha⟩

section
variable [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingFull P) (hD : TypesDetR O P) (hA : ApplyMono O P)
include hO hTW hD hA

/-- `PerOkN` of the types of `knR` of a depth at most `M`, where `PerOk` holds of those of smaller
depths. -/
theorem perOkR_depth (M : Nat) (ih : ∀ T, KnR st P T → fdR P T < M → PerOk O P T) :
    ∀ (n : Nat) (T : Ty), KnR st P T → fdR P T ≤ M → PerOkN O P n T := by
  intro n
  induction n with
  | zero => intro T _ _; exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ihn =>
  intro T h hM
  cases T
  case FunctionType Ts U =>
    have h' := h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h'
    simp only [fdR, fnD] at hM
    exact perOkN_of_ok (perOk_fn hO hTW hA (knR_erase _ h) (perTy_of_knR _ h) (fun h5 => hD.fn h h5)
      (fun T hT => ih T (h'.1 T hT)
        (by have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega))
      (ih U h'.2 (by simp only [fdR]; omega)))
  case TupleType Ts =>
    simp only [KnR, knR, knRs_iff] at h
    simp only [fdR, fnD] at hM
    exact perOkN_tuple hO hTW fun T hT => ihn T (h T hT)
      (by have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega)
  case ADTType s tps =>
    have h' := h
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h'
    rcases h' with h' | ⟨⟨⟨hs, har⟩, he⟩, hks, hts⟩
    · exact perOkN_of_ok (perOk hO hTW hD.det hA _ h')
    · exact perOkN_adt hO hTW (erasedSort_knR hs) (perSorts_noEq (knRSorts_per hs)) har he
        (perTy_of_knR _ h) fun hF F hm =>
          let ⟨k1, k2⟩ := knR_fields hs he hks hts hF F hm
          ihn F k1 (Nat.le_trans k2 hM)
  case MapType K V =>
    have h' := h
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with h' | ⟨⟨⟨hk, hck⟩, hc⟩, hv⟩
    · exact perOkN_of_ok (perOk hO hTW hD.det hA _ h')
    · have hV := ihn V hv (by simpa only [fdR, fnD] using hM)
      cases hnf : foTy (pSs P) (foSorts (pCs P) (pSs P)) V
      · exact perOkN_map hO hTW hk hck hnf (cmpTy_of_cmpK hc) (perTy_of_knR V hv) hV
      · have hKfo : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
        exact perOkN_fo hO (by simp only [FoTy, foTy, hKfo, hnf, Bool.and_self]) hck (fun _ h => by cases h)
          (tyIffN_map hO hTW hk (tyIffN_of_fo hnf (FoKeysB.mapV hck) hV))
  case SetType T =>
    have h' := h
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with h' | ⟨⟨-, hkt⟩, ht⟩
    · exact perOkN_of_ok (perOk hO hTW hD.det hA _ h')
    · have hT := ihn T ht (by simpa only [fdR, fnD] using hM)
      cases hnf : foTy (pSs P) (foSorts (pCs P) (pSs P)) T
      · exact perOkN_set hO hTW hnf (perTy_of_knR T ht) hT
      · exact perOkN_fo hO (by simp only [FoTy, foTy, hnf]) hkt (fun _ h => by cases h)
          (tyIffN_set hO hTW (tyIffN_of_fo hnf (FoKeysB.set hkt) hT))
  all_goals exact perOkN_of_ok (perOk hO hTW hD.det hA _ h)

/-- Inox gives a type of `knR` exactly to the values that are the same as themselves as functions,
and two of its values are the same at every depth exactly where they are the same as functions: by
the depth of the type, and then by the size of the values. -/
theorem perOkR : ∀ (T : Ty), KnR st P T → PerOk O P T := by
  suffices H : ∀ M T, KnR st P T → fdR P T ≤ M → PerOk O P T from fun T h => H _ T h (Nat.le_refl _)
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
    intro T h hM
    exact perOk_of_N fun n => perOkR_depth hO hTW hD hA M
      (fun U hU hlt => ihM (fdR P U) hlt U hU (Nat.le_refl _)) n T h hM

/-- Inox gives a type of `knR` exactly to the values that are the same as themselves as
functions. -/
theorem has_type_iff_perR {T : Ty} (hT : KnR st P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpecT O P) T v v :=
  (perOkR hO hTW hD hA T hT).1 E v

/-- Two values of a type of `knR` are the same at every depth exactly where they are the same as
functions. -/
theorem same_iff_perR {T : Ty} (hT : KnR st P T) {a b : Value}
    (ha : O.has_type P (.Env [] []) a T = true) (hb : O.has_type P (.Env [] []) b T = true) :
    (∀ n, sameR O P n a b) ↔ PerT (fnSpecT O P) T a b :=
  (perOkR hO hTW hD hA T hT).2 a b ha hb

end

end Inox.Joined
