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

Besides the types of `knTy`, Inox gives the datatypes of `knSorts` exactly to the values that `PerT`
relates to themselves, and two of their values are the same at every depth exactly where `PerT`
relates them (`has_type_iff_perR`, `same_iff_perR`). The sorts of `knSorts` have no invariant and no
equality of their own, and the fields of their constructors are type parameters, datatypes of
`knSorts` at such types, tuples of these, and types of `knTy` without type parameters: lists and
boxes of functions, but not a stream that comes back to itself through the result of a function,
whose typing needn't be determined.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

mutual
/-- The types of `knR` are types that `PerT` tells the values of. -/
theorem perTy_of_knR : ∀ (T : Ty), KnR P T → perTy P T = true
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
    rcases h with h | ⟨⟨⟨hs, -⟩, he⟩, h⟩
    · exact perTy_of_kn _ h
    · simp only [perTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨⟨knSorts_per hs, he⟩, perTys_of_knR tps h⟩
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, -⟩, -⟩, h⟩
    · exact perTy_of_kn _ h
    · have hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true := by cases K <;> simp_all [keyTy, foTy]
      simp only [perTy, Bool.or_eq_true, Bool.and_eq_true]
      exact .inr ⟨hK, perTy_of_knR V h⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => perTy_of_kn _ h
theorem perTys_of_knR : ∀ (Ts : List Ty), knRs (pCs P) (pSs P) Ts = true → perTys P Ts = true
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
theorem knF_erasedB {ss : List ADTSort} {S E K X : List Id} :
    ∀ (T : Ty), knF ss S E K X T = true → erasedB T = true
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
theorem knFs_erasedBs {ss : List ADTSort} {S E K X : List Id} :
    ∀ (Ts : List Ty), knFs ss S E K X Ts = true → erasedBs Ts = true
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
    have := Inox.TypeSubst.has_type_dsubst_closed hTW hE w [] v F h.1
    exact and_congr_left fun _ => by rw [show O.has_type PW (.Env tenv w) v F = _ from this]; rfl

/-- The constructors of a sort of `knSorts`. -/
theorem knS_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} (hs : s ∈ knSorts cs ss)
    {c c0 : Id} {fs : List Param} (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams eq, lookup_sort ss s = .Ok (.Sort s0 tparams none eq) ∧
      ∀ F ∈ param_types fs, knF ss (shSorts cs ss) (tcvSorts cs ss) (knSorts cs ss) tparams F = true := by
  have h := knSorts_ok hs
  simp only [knSortOk, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · next s0 tparams inv eq hl =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨rfl, h⟩ := h
    have hF := List.all_eq_true.mp h _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    exact ⟨s0, tparams, eq, hl, hF⟩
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

/-- The fields of a constructor of a sort of `knSorts`, at erased type arguments: Inox types them
at the types that `ctorTys` gives. -/
theorem knS_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts cs ss) (he : erasedBs tps = true) {c c0 s0 : Id} {fs : List Param}
    {tparams : List Id} {eq : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs))
    (hl : lookup_sort ss s = .Ok (.Sort s0 tparams none eq)) (har : tparams.length = tps.length) :
    ∃ Fs, ctorTys cs ss s tps c = some Fs ∧
      (∀ F ∈ param_types fs, pair_type (bind_types tparams tps []) (bind_types tparams tps []) [] F F =
        some []) ∧
      erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
  obtain ⟨s1, tparams1, eq1, hl1, hF⟩ := knS_ctor hs hc
  rw [hl] at hl1
  cases hl1
  have hσ : ∀ x U, Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U →
      erasedB U = true := by
    intro x U h
    rw [Inox.TypeSubst.bindS_bind_types_lookup] at h
    exact erasedBs_iff.1 he U (knLookup_zip_mem h)
  refine ⟨(param_types fs).map (esubst fun x => (tparams.zip tps).lookup x),
    by simp [ctorTys, hc, hl, har], fun F hm => closed_pair _ fun z =>
    erasedB_closed z F (knF_erasedB F (hF F hm)), ?_⟩
  rw [show (fun x => (tparams.zip tps).lookup x) = Inox.TypeSubst.bindS Inox.TypeSubst.noS
    (bind_types tparams tps []) from
      funext fun x => (Inox.TypeSubst.bindS_bind_types_lookup tparams tps x).symm]
  generalize param_types fs = l at hF
  induction l with
  | nil => rfl
  | cons F l ih =>
    rw [List.map_cons, List.map_cons, erase_all_cons, ih fun F h => hF F (.tail _ h), esubst,
      erase_tsubst_dsubst (fun _ => rfl) F,
      erase_of_erasedB (erasedB_dsubst hσ F (knF_erasedB F (hF F (.head _))))]

/-- Inox gives a datatype of `knSorts` at erased type arguments to the values of its constructors
whose fields it gives the types that `ctorTys` gives. -/
theorem has_type_knS (hO : O.Sound) (hTW : O.TypingWF P) {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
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
    obtain ⟨Fs, hFs, hp, heq⟩ := knS_fields hs he hc hl har
    refine ⟨Fs, hFs, ?_⟩
    rw [knParams_closed hTW (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps hcl) hp, ← heq]
  constructor
  · rintro ⟨c, tps', vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hl, rfl, hp, -⟩
    obtain ⟨s1, tparams1, eq1, hl1, -⟩ := knS_ctor hs hc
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
        obtain ⟨s1, tparams1, eq1, hl1, -⟩ := knS_ctor hs hk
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

/-! ## Data values related at their datatypes -/

theorem perL_of_fo {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
    canonDs xs = canonDs ys → PerL S Ts xs ys
  | [], [], [], _, _, _, _ => by simp only [PerL]
  | T :: Ts, x :: xs, y :: ys, hT, hx, hy, hc => by
    simp only [valTys, Bool.and_eq_true] at hx hy
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨perT_of_fo T x y (hT T (.head _)) hx.1 hy.1 hc.1,
      perL_of_fo (fun T h => hT T (.tail _ h)) hx.2 hy.2 hc.2⟩
  | [], _ :: _, _, _, hx, _, _ | _ :: _, [], _, _, hx, _, _ => by simp [valTys] at hx
  | [], [], _ :: _, _, _, hy, _ | _ :: _, _ :: _, [], _, _, hy, _ => by simp [valTys] at hy

/-- Data values related at their datatype, first-order or not. -/
theorem perT_adtV {s c d : Id} {tps t t' : List Ty} {xs ys : List Value} :
    PerT (fnSpec O P) (.ADTType s tps) (.ADTV c t xs) (.ADTV d t' ys) ↔ perTy P (.ADTType s tps) = true ∧
      t = tps ∧ t' = tps ∧ d = c ∧ ∃ Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
        PerL (fnSpec O P) (erase_all Fs) xs ys := by
  cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
  · rw [perT_adt hf]
    constructor
    · rintro ⟨hp, c', xs', ys', Fs, e1, e2, hF, h⟩
      simp only [Value.ADTV.injEq] at e1 e2
      obtain ⟨rfl, rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl, rfl⟩ := e2
      exact ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
    · rintro ⟨hp, rfl, rfl, rfl, Fs, hF, h⟩
      exact ⟨hp, _, _, _, Fs, rfl, rfl, hF, h⟩
  · rw [perT_fo_iff hf (fun _ h => by cases h)]
    have hp : perTy P (.ADTType s tps) = true := by simp [perTy, hf]
    constructor
    · rintro ⟨ha, hb, hc⟩
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at ha hb
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨rfl, hb⟩ := hb
      split at ha
      · rename_i Fs hF
        rw [hF] at hb
        exact ⟨hp, rfl, rfl, rfl, Fs, hF, perL_of_fo (foTys_all.1 (ctorTys_foTys hF hf)) ha hb hc⟩
      · cases ha
    · rintro ⟨-, rfl, rfl, rfl, Fs, hF, h⟩
      have tx := perL_tcvl h
      have ty := perL_tcvl (perL_symm h)
      refine ⟨tcv_valTy (.adt hF tx rfl), tcv_valTy (.adt hF ty rfl), ?_⟩
      simp only [canonD, perL_fo (foTys_all.1 (ctorTys_foTys hF hf)) h]

theorem perT_adt_cases {s : Id} {tps : List Ty} {a b : Value} (h : PerS O P (.ADTType s tps) a b) :
    ∃ c xs d ys, a = .ADTV c tps xs ∧ b = .ADTV d tps ys := by
  obtain ⟨c, xs, -, rfl, -⟩ := tcv_adt (perT_tcv _ _ _ h)
  obtain ⟨d, ys, -, rfl, -⟩ := tcv_adt (perT_tcv _ _ _ (perT_symm _ _ _ h))
  exact ⟨c, xs, d, ys, rfl, rfl⟩

/-! ## Types built of datatypes of `knSorts` -/

/-- Types built of datatypes of `knSorts` and tuples from types of `PerOk` without refinements. -/
inductive Built (O : Oracle) (P : Program) : Ty → Prop where
  | ok {T : Ty} (h : PerOk O P T) (he : erasedB T = true) (hp : perTy P T = true) : Built O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, Built O P T) : Built O P (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (h : ∀ T ∈ tps, Built O P T) :
      Built O P (.ADTType s tps)

theorem builts_facts {Us : List Ty} (h : ∀ T ∈ Us, erasedB T = true ∧ perTy P T = true) :
    erasedBs Us = true ∧ perTys P Us = true := by
  induction Us with
  | nil => exact ⟨rfl, rfl⟩
  | cons U Us ih =>
    have h1 := h U (.head _)
    have h2 := ih fun T hT => h T (.tail _ hT)
    simp only [erasedBs, perTys, h1.1, h1.2, h2.1, h2.2, Bool.and_self, and_self]

theorem built_facts {T : Ty} (hB : Built O P T) : erasedB T = true ∧ perTy P T = true := by
  induction hB with
  | ok _ he hp => exact ⟨he, hp⟩
  | tuple _ ih =>
    have := builts_facts ih
    simp only [erasedB, perTy, this, and_self]
  | adt hs _ _ ih =>
    have := builts_facts ih
    simp only [erasedB, perTy, this, knSorts_per hs, decide_true, Bool.and_self, Bool.or_true,
      and_self]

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

mutual
theorem built_dsubst (hK : ∀ T, Kn P T → PerOk O P T) {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ Built O P U) : ∀ (F : Ty),
    knF (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X F = true →
      Built O P (Inox.TypeSubst.dsubst σ F)
  | .TypeParameter x, h => by
    simp only [knF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2⟩ := hσ x h
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  | .ADTType s tps, h => by
    simp only [knF, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Inox.TypeSubst.dsubst]
    refine .adt h.1.1 (by rw [dsubsts_length]; exact h.1.2) (builts_dsubst hK hσ tps h.2)
  | .TupleType Ts, h => by
    simp only [knF] at h
    simp only [Inox.TypeSubst.dsubst]
    exact .tuple (builts_dsubst hK hσ Ts h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact .ok (hK _ h.2) h.1.2 (perTy_of_kn _ h.2)
theorem builts_dsubst (hK : ∀ T, Kn P T → PerOk O P T) {σ : Id → Option Ty} {X : List Id}
    (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ Built O P U) : ∀ (Ts : List Ty),
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts = true →
      ∀ T ∈ Inox.TypeSubst.dsubsts σ Ts, Built O P T
  | [], _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    intro U hU
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact built_dsubst hK hσ T h.1
    · exact builts_dsubst hK hσ Ts h.2 U hU
end

/-- The fields of the datatypes built of datatypes of `knSorts` are built of them too. -/
theorem built_fields (hK : ∀ T, Kn P T → PerOk O P T) {s c : Id} {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
    (h : ∀ T ∈ tps, Built O P T) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, Built O P F := by
  have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => (built_facts (h T hT)).1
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
      refine built_dsubst hK (X := tparams) (fun x hx => ?_) F0 (hkf F0 hm0)
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      obtain ⟨U, hU, e⟩ := knLookup_zip_some har hx
      exact ⟨U, e, h U hU⟩
    · cases hF'
  · cases hF'

/-! ## Typing and sameness, value by value -/

/-- What `PerOk` says of the values smaller than `n`. -/
def PerOkN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  (∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpec O P) T v v)) ∧
  ∀ a b, sizeOf a < n → O.has_type P (.Env [] []) a T = true → O.has_type P (.Env [] []) b T = true →
    ((∀ k, sameR O P k a b) ↔ PerT (fnSpec O P) T a b)

theorem perOkN_self {n : Nat} (E : List Binding) : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) →
    (List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) xs Ts ↔ PerL (fnSpec O P) Ts xs xs)
  | [], [], _, _ => by simp [PerL]
  | [], _ :: _, _, _ | _ :: _, [], _, _ => by simp [PerL]
  | T :: Ts, x :: xs, h, hs => by
    simp only [List.forall₂_cons, PerL, (h T (.head _)).1 E x (hs x (.head _)),
      perOkN_self E (fun U hU => h U (.tail _ hU)) (fun y hy => hs y (.tail _ hy))]

theorem perOkN_same {n : Nat} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, PerOkN O P n T) → (∀ x ∈ xs, sizeOf x < n) →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) xs Ts →
    List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) ys Ts →
    ((∀ k, 0 < k → List.Forall₂ (sameR O P k) xs ys) ↔ PerL (fnSpec O P) Ts xs ys)
  | [], [], [], _, _, _, _ => by simp [PerL]
  | T :: Ts, x :: xs, y :: ys, h, hs, hx, hy => by
    simp only [List.forall₂_cons] at hx hy
    simp only [List.forall₂_cons, PerL]
    rw [← perOkN_same (fun U hU => h U (.tail _ hU)) (fun z hz => hs z (.tail _ hz)) hx.2 hy.2,
      ← (h T (.head _)).2 x y (hs x (.head _)) hx.1 hy.1]
    refine ⟨fun hs => ⟨fun k => ?_, fun k hk => (hs k hk).2⟩, fun hs k hk => ⟨hs.1 k, hs.2 k hk⟩⟩
    by_cases hk : 0 < k
    · exact (hs k hk).1
    · exact same_zero (by omega) _ _
  | [], _ :: _, _, _, _, hx, _ | _ :: _, [], _, _, _, hx, _ => by cases hx
  | [], [], _ :: _, _, _, _, hy | _ :: _, _ :: _, [], _, _, _, hy => by cases hy

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hK : ∀ T, Kn P T → PerOk O P T)
include hO hTW hK

/-- What `PerOk` says of the types built of datatypes of `knSorts`, by the size of the values. -/
theorem built_ok : ∀ (n : Nat) {T : Ty}, Built O P T → PerOkN O P n T := by
  intro n
  induction n with
  | zero => intro T _; exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
  intro T hB
  cases hB with
  | ok h => exact ⟨fun E v _ => h.1 E v, fun a b _ ha hb => h.2 a b ha hb⟩
  | @tuple Ts h =>
    have hc : ∀ T ∈ Ts, PerOkN O P n T := fun T hT => ih (h T hT)
    have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.TupleType Ts) = true ↔
        PerT (fnSpec O P) (.TupleType Ts) v v) := by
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
    refine ⟨self, fun a b hs ha hb => ?_⟩
    obtain ⟨xs, rfl, hx⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 ha
    obtain ⟨ys, rfl, hy⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 hb
    simp only [Value.TupleV.sizeOf_spec] at hs
    rw [perT_tuple]
    simp only [Value.TupleV.injEq, exists_and_left, exists_eq_left',
      ← perOkN_same hc (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx hy]
    refine ⟨fun hs k hk => (same_tuple hk).1 (hs k), fun hs k => ?_⟩
    by_cases hk : 0 < k
    · exact (same_tuple hk).2 (hs k hk)
    · exact same_zero (by omega) _ _
  | @adt s tps hs har h =>
    have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => (built_facts (h T hT)).1
    have hp : perTy P (.ADTType s tps) = true := (built_facts (.adt hs har h)).2
    have hc : ∀ {c Fs}, ctorTys (pCs P) (pSs P) s tps c = some Fs →
        ∀ F ∈ erase_all Fs, PerOkN O P n F := fun hF F hm => ih (built_fields hK hs h hF F hm)
    have self : ∀ E v, sizeOf v < n + 1 → (O.has_type P (.Env [] E) v (.ADTType s tps) = true ↔
        PerT (fnSpec O P) (.ADTType s tps) v v) := by
      intro E v hsz
      rw [has_type_knS hO hTW hs har he]
      constructor
      · rintro ⟨c, xs, Fs, rfl, hF, hx⟩
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact perT_adtV.2 ⟨hp, rfl, rfl, rfl, Fs, hF, (perOkN_self [] (hc hF)
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).1 hx⟩
      · intro hpv
        obtain ⟨c, xs, d, ys, rfl, e⟩ := perT_adt_cases hpv
        cases e
        obtain ⟨-, -, -, -, Fs, hF, hl⟩ := perT_adtV.1 hpv
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact ⟨c, xs, Fs, rfl, hF, (perOkN_self [] (hc hF)
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)).2 hl⟩
    refine ⟨self, fun a b hsz ha hb => ?_⟩
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := (has_type_knS hO hTW hs har he [] _).1 ha
    obtain ⟨d, ys, Fs', rfl, hF', hy⟩ := (has_type_knS hO hTW hs har he [] _).1 hb
    have hse := sort_equality_none_of_cmp hF (perSorts_noEq (knSorts_per hs))
    simp only [Value.ADTV.sizeOf_spec] at hsz
    have hl := perOkN_same (ys := ys) (hc hF) (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx
    rw [perT_adtV]
    constructor
    · intro hsm
      obtain ⟨rfl, -⟩ := (same_adt Int.one_pos hse).1 (hsm 1)
      rw [hF] at hF'
      cases hF'
      exact ⟨hp, rfl, rfl, rfl, Fs, hF, (hl hy).1 fun k hk => ((same_adt hk hse).1 (hsm k)).2⟩
    · rintro ⟨-, -, -, rfl, Fs'', hF'', hp'⟩
      rw [hF] at hF' hF''
      cases hF'
      cases hF''
      intro k
      by_cases hk : 0 < k
      · exact (same_adt hk hse).2 ⟨rfl, (hl hy).2 hp' k hk⟩
      · exact same_zero (by omega) _ _

/-- `PerOk` of the types built of datatypes of `knSorts`. -/
theorem perOk_built {T : Ty} (h : Built O P T) : PerOk O P T :=
  ⟨fun E v => (built_ok hO hTW hK (sizeOf v + 1) h).1 E v (Nat.lt_succ_self _),
    fun a b ha hb => (built_ok hO hTW hK (sizeOf a + 1) h).2 a b (Nat.lt_succ_self _) ha hb⟩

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
      simp only [cmpK] at hU
      exact cmpStep_mono (fun _ h => .inr h) (cmpTy_of_fo hU).step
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

/-- The classes of keys of two maps that have each at most once are related where what the maps give
them is. -/
theorem relC_of_lookup {R : Ty → Value → Value → Prop} {K V : Ty} (hC : CmpP P V)
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) {κ : Int} {xs ys : List MapEntry}
    {d d' : Value} (ux : (clsE κ xs).length ≤ 1) (uy : (clsE κ ys).length ≤ 1)
    (kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (ky : ∀ e ∈ ys, valTy (pCs P) (pSs P) K (entryKey e) = true)
    (h : R V (lookupK κ xs d) (lookupK κ ys d')) : RelC P R K V d d' (clsE κ xs) (clsE κ ys) := by
  have mx : ∀ e ∈ clsE κ xs, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨kx e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  have my : ∀ e ∈ clsE κ ys, valTy (pCs P) (pSs P) K (entryKey e) = true ∧ eqKey (entryKey e) = κ :=
    fun e he => ⟨ky e (List.mem_filter.mp he).1, by simpa using (List.mem_filter.mp he).2⟩
  unfold lookupK at h
  generalize clsE κ xs = l1 at h ux mx ⊢
  generalize clsE κ ys = l2 at h uy my ⊢
  match l1, l2, ux, uy with
  | [], [], _, _ => exact .inl trivial
  | [.MapEntry a v], [], _, _ => exact .inr (.inl ⟨hC, a, v, rfl, rfl, (mx _ (.head _)).1, h⟩)
  | [], [.MapEntry b w], _, _ => exact .inr (.inr ⟨hC, b, w, rfl, rfl, (my _ (.head _)).1, h⟩)
  | [.MapEntry a v], [.MapEntry b w], _, _ =>
    have ha := mx _ (.head _)
    have hb := my _ (.head _)
    exact .inl ⟨⟨hK, ha.1, hb.1, eqKey_eq_iff.mp (ha.2.trans hb.2.symm)⟩, h, trivial⟩
  | _ :: _ :: _, _, h, _ => simp at h
  | _, _ :: _ :: _, _, h => simp at h

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- Inox gives a type of maps of keys of `keyTy` to values that hold functions exactly to the maps
that are the same as themselves as functions, and two of them are the same at every depth where they
are as functions, where it does so at the type of the values. -/
theorem perOk_map {K V : Ty} (hk : keyTy K = true)
    (hnf : foTy (pSs P) (foSorts (pCs P) (pSs P)) V = false) (hC : CmpP P V)
    (hpV : perTy P V = true) (hV : PerOk O P V) : PerOk O P (.MapType K V) := by
  have hKfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true := by cases K <;> simp_all [keyTy, foTy]
  have hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = false := by simp [foTy, hnf]
  have hp : perTy P (.MapType K V) = true := by simp [perTy, hKfo, hpV]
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
  have self : ∀ E v, O.has_type P (.Env [] E) v (.MapType K V) = true ↔
      PerT (fnSpec O P) (.MapType K V) v v := by
    intro E v
    constructor
    · intro h
      obtain ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, kx, hd⟩ := shape h
      refine perT_map_intro hf hp ((hV.1 E d).1 h3)
        ⟨⟨storedOk_iff.2 ⟨h1, hd⟩, storedOk_iff.2 ⟨h1, hd⟩⟩, h2, h2⟩ fun κ => .inl (relM_self_of ?_)
      intro e he
      obtain ⟨a, b⟩ := e
      have hm := (List.mem_filter.1 he).1
      exact ⟨⟨hKfo, kx _ hm, kx _ hm, rfl⟩, (hV.1 E b).1 (h4 a b hm).2⟩
    · intro hpv
      obtain ⟨-, -, kt, vt, xs, d, _, _, _, _, rfl, e, -, hok, hc⟩ := (perT_map hf).1 hpv
      cases e
      obtain ⟨sd, se⟩ := perT_map_self hf hpv
      have kx : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true := fun e he =>
        (relC_mem_left (hc (eqKey (entryKey e))) e (List.mem_filter.2 ⟨he, by simp⟩)).1
      obtain ⟨⟨s1, -⟩, h2, -⟩ := hok
      obtain ⟨h1, hd⟩ := storedOk_iff.1 s1
      rw [Inox.Lowered.has_type_map hO hTW]
      simp only [env_types, resolve_empty hO]
      exact ⟨kt, vt, xs, d, rfl, h1, h2, (hV.1 E d).2 sd,
        fun a b hm => ⟨(hkey E a).2 (kx _ hm), (hV.1 E b).2 (se _ hm)⟩, 0, (pd kx).2 hd⟩
  refine ⟨self, fun a b ha hb => ?_⟩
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
  have hl := fun κ => hV.2 _ _ (tl a3 a4 κ) (tl b3 b4 κ)
  have hl' := fun κ => hV.2 _ _ (tl b3 b4 κ) (tl a3 a4 κ)
  have hdd := hV.2 da db a3 b3
  have vk : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true := fun x hx =>
    (List.mem_append.1 hx).elim (kx x) (ky x)
  have sz : ∀ {x y : Value}, (∀ n, 0 < n → sameR O P n x y) → ∀ n, sameR O P n x y := fun h n => by
    by_cases hn : 0 < n
    · exact h n hn
    · exact same_zero (by omega) _ _
  rw [perT_map hf]
  constructor
  · intro hs
    have hm := fun n (hn : 0 < n) => (same_map_cls hO.toSoundRest hn hKfo vk).1 (hs n)
    have hd' := hdd.1 (sz fun n hn => (hm n hn).1)
    have hlk : ∀ κ, PerT (fnSpec O P) V (lookupK κ xs da) (lookupK κ ys db) := fun κ => by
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
    exact ⟨hp, hKfo, ka, ta, xs, da, kb, tb, ys, db, rfl, rfl, hd',
      ⟨⟨storedOk_iff.2 ⟨a1, px⟩, storedOk_iff.2 ⟨b1, py⟩⟩, a2, b2⟩,
      fun κ => relC_of_lookup hC hKfo (ux κ) (uy κ) kx ky (hlk κ)⟩
  · rintro ⟨-, -, _, _, _, _, _, _, _, _, e1, e2, hd, -, hc⟩
    cases e1
    cases e2
    refine sz fun n hn => (same_map_cls hO.toSoundRest hn hKfo vk).2 ⟨hdd.2 hd n,
      fun x _ => (hl _).2 (relC_head (hc _) hd) n,
      fun y _ => (hl' _).2 (perT_symm _ _ _ (relC_head (hc _) hd)) n⟩

end

/-! ## The types of `knR` -/

/-- The questions that the type of an admitted closure asks are determined, at the types of
functions of `knR`. -/
structure TypesDetR (O : Oracle) (P : Program) : Prop where
  fn : ∀ {Ts : List Ty} {U : Ty} {f : Value} {E : List Binding}, KnR P (.FunctionType Ts U) →
    admitted O P (.FunctionType Ts U) f = true →
    O.WF (.function_has_type P (.Env [] E) f Ts U) ∧
      O.WF (.function_terminates P (.Env [] E) f Ts) ∧ O.WF (.congruent P f)

theorem TypesDetR.det (h : TypesDetR O P) : TypesDet O P :=
  ⟨fun hT ha => h.fn (knR_of_kn _ hT) ha⟩

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hD : TypesDetR O P) (hA : ApplyMono O P)
include hO hTW hD hA

theorem perOkR : ∀ (T : Ty), KnR P T → PerOk O P T
  | .FunctionType Ts U, h => by
    have h' := h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h'
    exact perOk_fn hO hTW hA (knR_erase _ h) (perTy_of_knR _ h) (fun h5 => hD.fn h h5)
      (fun T hT => have := List.sizeOf_lt_of_mem hT; perOkR T (h'.1 T hT)) (perOkR U h'.2)
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    exact perOk_tuple hO hTW fun T hT => have := List.sizeOf_lt_of_mem hT; perOkR T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h
    rcases h with h | ⟨⟨⟨hs, har⟩, he⟩, h⟩
    · exact perOk hO hTW hD.det hA _ h
    · refine perOk_built hO hTW (perOk hO hTW hD.det hA) (.adt hs har fun T hT => ?_)
      have := List.sizeOf_lt_of_mem hT
      exact .ok (perOkR T (h T hT)) (erasedBs_iff.1 he T hT) (perTy_of_knR _ (h T hT))
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨⟨⟨hk, hnf⟩, hc⟩, hv⟩
    · exact perOk hO hTW hD.det hA _ h
    · exact perOk_map hO hTW hk hnf (cmpTy_of_cmpK hc) (perTy_of_knR V hv) (perOkR V hv)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    perOk hO hTW hD.det hA _ h
termination_by T => sizeOf T

/-- Inox gives a type of `knR` exactly to the values that are the same as themselves as
functions. -/
theorem has_type_iff_perR {T : Ty} (hT : KnR P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ PerT (fnSpec O P) T v v :=
  (perOkR hO hTW hD hA T hT).1 E v

/-- Two values of a type of `knR` are the same at every depth exactly where they are the same as
functions. -/
theorem same_iff_perR {T : Ty} (hT : KnR P T) {a b : Value}
    (ha : O.has_type P (.Env [] []) a T = true) (hb : O.has_type P (.Env [] []) b T = true) :
    (∀ n, sameR O P n a b) ↔ PerT (fnSpec O P) T a b :=
  (perOkR hO hTW hD hA T hT).2 a b ha hb

end

end Inox.Joined
