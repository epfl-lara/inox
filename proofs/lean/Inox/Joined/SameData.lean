/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerKnown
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
# Datatypes that hold function values, where functions are partial

The datatypes of `knSorts` have no invariant and no equality of their own, and their fields are type
parameters, datatypes of `knSorts`, tuples of these, and types of `knTy` without type parameters,
which may be function types. At type arguments of `sameTy`, evaluation tells their values apart
(`sameTy_of`), and at type arguments of `typedTy`, Inox types the values of type-checked closures of
them where functions are partial (`typed_of_data`): by induction on the size of the values, as the
datatypes may be recursive.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- Types built of datatypes of `knSorts` and tuples from types of `B` without refinements. -/
inductive BuiltB (P : Program) (B : Ty → Prop) : Ty → Prop where
  | base {T : Ty} (h : B T) (he : erasedB T = true) : BuiltB P B T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, BuiltB P B T) : BuiltB P B (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (h : ∀ T ∈ tps, BuiltB P B T) :
      BuiltB P B (.ADTType s tps)

theorem builtB_erasedB {B : Ty → Prop} {T : Ty} (hB : BuiltB P B T) : erasedB T = true := by
  induction hB with
  | base _ he => exact he
  | tuple _ ih => simp only [erasedB]; exact erasedBs_iff.2 ih
  | adt _ _ _ ih => simp only [erasedB]; exact erasedBs_iff.2 ih

mutual
theorem builtB_dsubst {B : Ty → Prop} (hK : ∀ T, Kn P T → erasedB T = true → B T)
    {σ : Id → Option Ty} {X : List Id} (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ BuiltB P B U) :
    ∀ (F : Ty),
    knF (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X F = true →
      BuiltB P B (Inox.TypeSubst.dsubst σ F)
  | .TypeParameter x, h => by
    simp only [knF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2⟩ := hσ x h
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  | .ADTType s tps, h => by
    simp only [knF, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Inox.TypeSubst.dsubst]
    exact .adt h.1.1 (by rw [dsubsts_length]; exact h.1.2) (builtBs_dsubst hK hσ tps h.2)
  | .TupleType Ts, h => by
    simp only [knF] at h
    simp only [Inox.TypeSubst.dsubst]
    exact .tuple (builtBs_dsubst hK hσ Ts h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact .base (hK _ h.2 h.1.2) h.1.2
theorem builtBs_dsubst {B : Ty → Prop} (hK : ∀ T, Kn P T → erasedB T = true → B T)
    {σ : Id → Option Ty} {X : List Id} (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ BuiltB P B U) :
    ∀ (Ts : List Ty),
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts = true →
      ∀ T ∈ Inox.TypeSubst.dsubsts σ Ts, BuiltB P B T
  | [], _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    intro U hU
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact builtB_dsubst hK hσ T h.1
    · exact builtBs_dsubst hK hσ Ts h.2 U hU
end

/-- The fields of the datatypes built of datatypes of `knSorts` are built of them too. -/
theorem builtB_fields {B : Ty → Prop} (hK : ∀ T, Kn P T → erasedB T = true → B T) {s c : Id}
    {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P)) (h : ∀ T ∈ tps, BuiltB P B T)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) : ∀ F ∈ erase_all Fs, BuiltB P B F := by
  have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => builtB_erasedB (h T hT)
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
      refine builtB_dsubst hK (X := tparams) (fun x hx => ?_) F0 (hkf F0 hm0)
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      obtain ⟨U, hU, e⟩ := knLookup_zip_some har hx
      exact ⟨U, e, h U hU⟩
    · cases hF'
  · cases hF'

/-! ## Telling the values apart -/

theorem sameTy_of_builtB {T : Ty} (hB : BuiltB P (fun T => sameTy (pCs P) (pSs P) T = true) T) :
    sameTy (pCs P) (pSs P) T = true := by
  induction hB with
  | base h _ => exact h
  | tuple _ ih => simp only [sameTy]; exact sameTys_iff.2 ih
  | adt hs har hB ih =>
    simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inr ⟨⟨⟨hs, har⟩, erasedBs_iff.2 fun T hT => builtB_erasedB (hB T hT)⟩, sameTys_iff.2 ih⟩

/-- The fields of a datatype of `knSorts` at erased types of `sameTy` are of `sameTy`. -/
theorem sameTy_fields {s c : Id} {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
    (he : erasedBs tps = true) (h : sameTys (pCs P) (pSs P) tps = true)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, sameTy (pCs P) (pSs P) F = true := fun F hm =>
  sameTy_of_builtB (builtB_fields (fun T hk _ => knTy_same T hk) hs
    (fun T hT => .base (sameTys_iff.1 h T hT) (erasedBs_iff.1 he T hT)) hF F hm)

/-- Inox gives the type exactly to the values of type-checked closures, and the values that any
answers that agree with determination give it are values of type-checked closures. -/
def ToldTcv (O : Oracle) (P : Program) (T : Ty) : Prop :=
  (∀ v, O.has_type P (.Env [] []) v T = true ↔ TCV O P T v) ∧ OpenTcv O P T

/-- Types whose values evaluation tells apart, where the parameters of their functions are of `G`. -/
inductive SameG (P : Program) (G : Ty → Prop) : Ty → Prop where
  | fo {T : Ty} (h : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) : SameG P G T
  | kn {T : Ty} (h : Kn P T) : SameG P G T
  | fn {Ts : List Ty} {U : Ty} (hT : ∀ T ∈ Ts, G T) (hU : SameG P G U) :
      SameG P G (.FunctionType Ts U)
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, SameG P G T) : SameG P G (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P)) (he : erasedBs tps = true)
      (h : ∀ T ∈ tps, SameG P G T) : SameG P G (.ADTType s tps)
  | map {K V : Ty} (hk : keyTy K = true) (hc : cmpK (pCs P) (pSs P) V = true) (h : SameG P G V) :
      SameG P G (.MapType K V)

theorem sameG_of_builtB {G : Ty → Prop} {T : Ty} (hB : BuiltB P (SameG P G) T) : SameG P G T := by
  induction hB with
  | base h _ => exact h
  | tuple _ ih => exact .tuple ih
  | adt hs _ hB ih => exact .adt hs (erasedBs_iff.2 fun T hT => builtB_erasedB (hB T hT)) ih

theorem sameStep_mono {O' : Oracle} {E E' : Ty → Prop} (hE : ∀ T, E T → E' T) {T : Ty}
    (h : SameStep O' P E T) : SameStep O' P E' T := by
  cases h with
  | fo h1 => exact .fo h1
  | tuple h1 => exact .tuple fun T hT => hE T (h1 T hT)
  | adt heq h1 => exact .adt heq fun c Fs hF T hT => hE T (h1 c Fs hF T hT)
  | fn hG h1 => exact .fn hG (hE _ h1)
  | map hK hf hC hu h1 => exact .map hK hf hC hu (hE _ h1)

/-- The keys of a map that is the value of a type-checked closure are of distinct classes. -/
theorem tcv_map_cls {O' : Oracle} {K V : Ty} (hk : keyTy K = true) {k t : Ty} {xs : List MapEntry}
    {d : Value} (h : TCV O' P (.MapType K V) (.MapV k t xs d)) (κ : Int) : (clsE κ xs).length ≤ 1 := by
  cases h with
  | base h => simp [baseV] at h
  | map hm _ hok =>
    obtain ⟨-, hpd⟩ := storedOk_iff.1 hok.1
    refine knCls_of_prims (fun e he => ?_) hpd κ
    obtain ⟨a, b⟩ := e
    exact (keyTy_val hk (tcv_valTy (tcvm_iff.1 hm a b he).1)).2

theorem sameG_of_sameTy {G : Ty → Prop} (hk : ∀ U, knD (pCs P) (pSs P) U = true → G U) :
    ∀ (T : Ty), sameTy (pCs P) (pSs P) T = true → SameG P G T
  | .FunctionType Ts U, h => by
    simp only [sameTy, Bool.and_eq_true, knDs_iff] at h
    exact .fn (fun T hT => hk T (h.1 T hT)) (sameG_of_sameTy hk U h.2)
  | .TupleType Ts, h => by
    simp only [sameTy, sameTys_iff] at h
    exact .tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameG_of_sameTy hk T (h T hT)
  | .ADTType s tps, h => by
    simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sameTys_iff] at h
    rcases h with h | ⟨⟨⟨hs, -⟩, he⟩, h⟩
    · exact .fo h
    · exact .adt hs he fun T hT =>
        have := List.sizeOf_lt_of_mem hT
        sameG_of_sameTy hk T (h T hT)
  | .MapType K V, h => by
    simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hK, hc⟩, h⟩
    · exact .fo h
    · exact .map hK hc (sameG_of_sameTy hk V h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .fo (by simpa only [sameTy] using h)

/-- The types of `knD` tell their values apart, where their parameters are of `G`: those smaller
than the type. -/
theorem sameG_of_knD {G : Ty → Prop} : ∀ (T : Ty), (∀ U, sizeOf U < sizeOf T →
    knD (pCs P) (pSs P) U = true → G U) → knD (pCs P) (pSs P) T = true → SameG P G T
  | .FunctionType Ts U, hk, h => by
    simp only [knD, Bool.and_eq_true, knDs_iff] at h
    simp only [Ty.FunctionType.sizeOf_spec] at hk
    exact .fn (fun T hT => hk T (by have := List.sizeOf_lt_of_mem hT; omega) (h.1 T hT))
      (sameG_of_knD U (fun V hV => hk V (by omega)) h.2)
  | .TupleType Ts, hk, h => by
    simp only [knD, knDs_iff] at h
    simp only [Ty.TupleType.sizeOf_spec] at hk
    exact .tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameG_of_knD T (fun V hV => hk V (by omega)) (h T hT)
  | .ADTType s tps, hk, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knDs_iff] at h
    simp only [Ty.ADTType.sizeOf_spec] at hk
    rcases h with h | ⟨⟨⟨⟨hs, -⟩, he⟩, h⟩, -⟩
    · exact .kn h
    · exact .adt hs he fun T hT =>
        have := List.sizeOf_lt_of_mem hT
        sameG_of_knD T (fun V hV => hk V (by omega)) (h T hT)
  | .MapType K V, hk, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Ty.MapType.sizeOf_spec] at hk
    rcases h with h | ⟨⟨hK, hc⟩, h⟩
    · exact .kn h
    · exact .map hK hc (sameG_of_knD V (fun W hW => hk W (by omega)) h)
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h
  | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h | .RefinementType _ _ _, _, h =>
    .kn (by simpa only [knD] using h)

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

theorem argsTold_open {qa : Question → Bool} (hqa : O.ConsistentC qa) {Ts : List Ty}
    (h : ∀ T ∈ Ts, ToldTcv O P T) : ArgsTold (O.withAnswers qa) P Ts := fun xs => by
  have hq : (O.withAnswers qa).have_types P (.Env [] []) xs Ts =
      qa (.have_types P (.Env [] []) xs Ts) :=
    congrFun (Oracle.answer_withAnswers (O := O) qa) (.have_types P (.Env [] []) xs Ts)
  rw [hq]
  refine ⟨fun hx => tcvl_oracle (tcvl_of_openTcv hTW (fun T hT => (h T hT).2)
    (fun _ h => h) (openAns_of hqa hx)), fun hx => ?_⟩
  exact hqa.2 _ _ (hTW.true_detC (.have_types P (.Env [] []) xs Ts) (by simp [Question.IsExt])
    ((argsTold_of hO hTW (fun T hT => (h T hT).1) xs).2 (tcvl_oracle hx)))

/-- The types of `SameG` are of `SameTy` with any answers that agree with determination, where
their parameters are of `ToldTcv`, and so are the types of `knTy`. -/
theorem sameTy_of_sameG {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (hkn : ∀ U, Kn P U → ∀ v, O.has_type P (.Env [] []) v U = true ↔ TCV O P U v) {T : Ty}
    (h : SameG P (ToldTcv O P) T) : SameTy (O.withAnswers qa) P T := by
  refine ⟨fun T => SameG P (ToldTcv O P) T ∨ SameTy (O.withAnswers qa) P T, .inl h, fun T h => ?_⟩
  rcases h with h | h
  · cases h with
    | fo h => exact .fo h
    | kn h =>
      exact sameStep_mono (fun _ h => Or.inr h)
        (sameTy_of_kn hO hTW hqa T (fun U _ hU => hkn U hU) h).step
    | fn hT hU => exact .fn (argsTold_open hO hTW hqa hT) (.inl hU)
    | tuple h => exact .tuple fun T hT => .inl (h T hT)
    | @adt s tps hs he h =>
      refine .adt (perSorts_noEq (knSorts_per hs)) fun c Fs hF F hm => .inl ?_
      exact sameG_of_builtB (builtB_fields (fun T hk _ => .kn hk) hs
        (fun T hT => .base (h T hT) (erasedBs_iff.1 he T hT)) hF F hm)
    | @map K V hk hc h =>
      by_cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = true
      · exact .fo hf
      · refine .map (by cases K <;> simp_all [keyTy, FoTy, foTy]) (by simpa using hf)
          (cmpTy_of_cmpK hc) (fun h κ => tcv_map_cls hk h κ) (.inl h)
  · exact sameStep_mono (fun _ h => Or.inr h) h.step

/-- Types of `sameTy` are of `SameTy` with any answers that agree with determination, where the
types of `knD` are of `ToldTcv`. -/
theorem sameTy_of {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (hk : ∀ U, knD (pCs P) (pSs P) U = true → ToldTcv O P U) {T : Ty}
    (h : sameTy (pCs P) (pSs P) T = true) : SameTy (O.withAnswers qa) P T :=
  sameTy_of_sameG hO hTW hqa (fun U hU => (hk U (knD_of_kn U hU)).1) (sameG_of_sameTy hk T h)

/-! ## Typing the values -/

/-- Inox types the values of type-checked closures of the types built of datatypes of `knSorts`
from types at which it types them, where functions are partial. -/
theorem typed_of_builtB (hP : Inox.Typing.PartialFns P) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n →
      BuiltB P (fun T => ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true) T →
      TCV O P T v → ∀ E, O.has_type P (.Env [] E) v T = true
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hs, hB, h, E => by
    have hK : ∀ T, Kn P T → erasedB T = true →
        ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true :=
      fun T hk _ E v hv => (has_type_kn hO hTW hP T hk E v).2 hv
    have hl : ∀ (Ts : List Ty) (xs : List Value) (E : List Binding), (∀ x ∈ xs, sizeOf x < n) →
        (∀ T ∈ Ts, BuiltB P (fun T => ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true) T) →
        TCVL O P Ts xs → List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) xs Ts := by
      intro Ts xs E hs hT h
      induction xs generalizing Ts with
      | nil => cases h; exact .nil
      | cons x xs ih =>
        cases h with | cons h hr =>
        exact .cons (typed_of_builtB hP n x _ (hs _ (.head _)) (hT _ (.head _)) h E)
          (ih _ (fun y hy => hs y (.tail _ hy)) (fun T hT' => hT T (.tail _ hT')) hr)
    cases hB with
    | base hb _ => exact hb E v h
    | tuple hB =>
      obtain ⟨xs, rfl, hxs⟩ := tcv_tuple h
      refine (Inox.Lowered.has_type_tuple hO hTW).mpr ⟨xs, rfl, hl _ xs E (fun x hx => ?_) hB hxs⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega
    | adt hs' har hB =>
      obtain ⟨c, xs, Fs, rfl, hF, hxs⟩ := tcv_adt h
      have he := erasedBs_iff.2 fun T hT => builtB_erasedB (hB T hT)
      refine (has_type_knS hO hTW hs' har he E _).mpr
        ⟨c, xs, Fs, rfl, hF, hl _ xs [] (fun x hx => ?_) (builtB_fields hK hs' hB hF) hxs⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hs
      omega

/-- Inox types the values of type-checked closures of a datatype of `knSorts` at erased type
arguments at which it types them, where functions are partial. -/
theorem typed_of_data (hP : Inox.Typing.PartialFns P) {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
    (he : erasedBs tps = true)
    (h : ∀ T ∈ tps, ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true) {v : Value}
    (hv : TCV O P (.ADTType s tps) v) (E : List Binding) :
    O.has_type P (.Env [] E) v (.ADTType s tps) = true :=
  typed_of_builtB hO hTW hP (sizeOf v + 1) v _ (Nat.lt_succ_self _)
    (.adt hs har fun T hT => .base (h T hT) (erasedBs_iff.1 he T hT)) hv E


/-! ## The types of `knD` -/

theorem openTcv_map {K V : Ty} (hK : keyTy K = true) (hV : OpenTcv O P V) :
    OpenTcv O P (.MapType K V) := fun E v h => by
  replace h := open_type hTW h
  simp only [Oracle.rhsWith] at h
  cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, ht⟩, hd, hm, n, hn⟩ := h
  rw [env_types, resolve_empty hO] at hk ht
  have hKo : OpenTcv O P K := openTcv_tcvTy hO hTW (by cases K <;> simp_all [keyTy, tcvTyC])
    (by cases K <;> simp_all [keyTy, erase])
  exact .map (tcvm_of_map hTW (fun _ _ _ =>
      ⟨fun h => hKo E _ h, fun h => hV E _ h⟩) hm) (hV E _ hd)
    ⟨storedOk_iff.2 ⟨hk, Inox.prims_distinct_of_values hO.toSoundRest hn⟩, ht⟩

/-- The values that any answers that agree with determination give a type of `knD` are values of
type-checked closures of it. -/
theorem open_knD : ∀ (T : Ty), knD (pCs P) (pSs P) T = true → OpenTcv O P T
  | .FunctionType Ts U, h => openTcv_tcvTy hO hTW (by simp only [tcvTy, tcvTyC]) (knD_erase _ h)
  | .TupleType Ts, h => fun E v hv => by
    simp only [knD, knDs_iff] at h
    replace hv := open_type hTW hv
    simp only [Oracle.rhsWith] at hv
    cases v <;> simp only [Bool.false_eq_true] at hv
    exact .tuple (tcvl_of_openTcv hTW (fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      open_knD T (h T hT)) (fun _ h => h) hv)
  | .ADTType s tps, h => by
    have hE := knD_erase _ h
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨-, h⟩
    · exact kn_open hO hTW _ h
    · exact openTcv_tcvTy hO hTW h hE
  | .MapType K V, h => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hK, -⟩, h⟩
    · exact kn_open hO hTW _ h
    · exact openTcv_map hO hTW hK (open_knD V h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    kn_open hO hTW _ (by simpa only [knD] using h)

/-- Inox gives the types built of datatypes of `knSorts` from types that it gives exactly to the
values of type-checked closures exactly to such values, where functions are partial. -/
theorem told_builtB (hP : Inox.Typing.PartialFns P) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n →
      BuiltB P (fun T => ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v) T →
      ∀ E, (O.has_type P (.Env [] E) v T = true ↔ TCV O P T v)
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hs, hB, E => by
    have hK : ∀ T, Kn P T → erasedB T = true →
        ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v :=
      fun T hk _ E v => has_type_kn hO hTW hP T hk E v
    have hl : ∀ (Ts : List Ty) (xs : List Value) (E : List Binding), (∀ x ∈ xs, sizeOf x < n) →
        (∀ T ∈ Ts, BuiltB P (fun T => ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v) T) →
        (List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) xs Ts ↔ TCVL O P Ts xs) := by
      intro Ts xs E hs hT
      rw [tcvl_iff_forall₂]
      exact forall₂_congr_mem fun a ha T hm => told_builtB hP n a T (hs a ha) (hT T hm) E
    cases hB with
    | base hb _ => exact hb E v
    | tuple hB =>
      rw [Inox.Lowered.has_type_tuple hO hTW]
      constructor
      · rintro ⟨xs, rfl, hx⟩
        refine .tuple ((hl _ xs E (fun x hx => ?_) hB).1 hx)
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hs
        omega
      · intro h
        obtain ⟨xs, rfl, hx⟩ := tcv_tuple h
        refine ⟨xs, rfl, (hl _ xs E (fun x hx => ?_) hB).2 hx⟩
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.TupleV.sizeOf_spec] at hs
        omega
    | adt hs' har hB =>
      have he := erasedBs_iff.2 fun T hT => builtB_erasedB (hB T hT)
      rw [has_type_knS hO hTW hs' har he E v]
      constructor
      · rintro ⟨c, xs, Fs, rfl, hF, hx⟩
        refine .adt hF ((hl _ xs [] (fun x hx => ?_) (builtB_fields hK hs' hB hF)).1 hx) rfl
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega
      · intro h
        obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt h
        refine ⟨c, xs, Fs, rfl, hF, (hl _ xs [] (fun x hx => ?_) (builtB_fields hK hs' hB hF)).2 hx⟩
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.ADTV.sizeOf_spec] at hs
        omega

/-- Where functions are partial, Inox gives the types of `knD` exactly to the values of type-checked
closures of them. -/
theorem has_type_knD (hP : Inox.Typing.PartialFns P) : ∀ (T : Ty), knD (pCs P) (pSs P) T = true →
    ∀ (E : List Binding) (v : Value), O.has_type P (.Env [] E) v T = true ↔ TCV O P T v
  | .FunctionType Ts U, h, E, v => by
    have hEr := knD_erase _ h
    have hk := h
    simp only [knD, Bool.and_eq_true, knDs_iff] at h
    have hG : ∀ V, sizeOf V < 1 + sizeOf Ts + sizeOf U → knD (pCs P) (pSs P) V = true →
        ToldTcv O P V := fun V hV hk =>
      ⟨fun v => has_type_knD hP V hk [] v, open_knD hO hTW V hk⟩
    constructor
    · intro hv
      obtain ⟨ps, b, e, rfl, -, -, -, -, ha⟩ := (Inox.Lowered.has_type_fn hO hTW).mp hv
      replace ha := admissible_of_admitted ha
      rw [env_types, resolve_empty hO] at ha
      have := (admissible_iff_tcv hO.toSoundRest).mp ha
      rwa [hEr] at this
    · intro hv
      exact has_type_fn_of_tcv hO hTW hP hv
        (fun qa hqa T hT => sameTy_of_sameG hO hTW hqa (fun U hU => (has_type_kn hO hTW hP U hU [] ·))
          (sameG_of_knD T (fun V hV hk => hG V (by
            have := List.sizeOf_lt_of_mem hT
            omega) hk) (h.1 T hT)))
        (fun qa hqa => sameTy_of_sameG hO hTW hqa (fun U hU => (has_type_kn hO hTW hP U hU [] ·))
          (sameG_of_knD U (fun V hV hk => hG V (by omega) hk) h.2))
        (fun E xs hx => tcvl_of_openTcv hTW (fun T hT => open_knD hO hTW T (h.1 T hT))
          (fun _ h => h) hx)
        (fun r hr => (has_type_knD hP U h.2 E r).mpr hr) hEr
  | .TupleType Ts, h, E, v => by
    simp only [knD, knDs_iff] at h
    have ihs : ∀ T ∈ Ts, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      has_type_knD hP T (h T hT)
    rw [Inox.Lowered.has_type_tuple hO hTW]
    constructor
    · rintro ⟨vs, rfl, h⟩
      exact .tuple (tcvl_iff_forall₂.mpr ((forall₂_congr_mem fun a _ T hT => ihs T hT E a).mp h))
    · intro hv
      obtain ⟨vs, rfl, h⟩ := tcv_tuple hv
      exact ⟨vs, rfl, (forall₂_congr_mem fun a _ T hT => ihs T hT E a).mpr (tcvl_iff_forall₂.mp h)⟩
  | .ADTType s tps, h, E, v => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knDs_iff] at h
    rcases h with h | ⟨⟨⟨⟨hs, har⟩, he⟩, h⟩, -⟩
    · exact has_type_kn hO hTW hP _ h E v
    · have ihs : ∀ T ∈ tps, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v :=
        fun T hT =>
          have := List.sizeOf_lt_of_mem hT
          has_type_knD hP T (h T hT)
      exact told_builtB hO hTW hP (sizeOf v + 1) v _ (Nat.lt_succ_self _)
        (.adt hs har fun T hT => .base (ihs T hT) (erasedBs_iff.1 he T hT)) E
  | .MapType K V, h, E, v => by
    simp only [knD, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hk, -⟩, h⟩
    · exact has_type_kn hO hTW hP _ h E v
    have hV := has_type_knD hP V h
    have hsh : Sh P K := by cases K <;> simp_all [Sh, shTy, keyTy, shPrim]
    have hkey : ∀ E k, O.has_type P (.Env [] E) k K = true ↔ TCV O P K k := fun E k =>
      (has_type_sh hO hTW hTW _ K k E (Nat.lt_succ_self _) hsh).trans
        ⟨tcv_of_valTy _ _ _ (Nat.lt_succ_self _) (sh_fo hsh), tcv_valTy⟩
    have hel : elemTy K = true := by cases K <;> simp_all [keyTy, elemTy]
    rw [Inox.Lowered.has_type_map hO hTW]
    simp only [env_types, resolve_empty hO]
    constructor
    · rintro ⟨kt, vt, xs, d, rfl, h1, h2, h3, h4, n, h5⟩
      have hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → TCV O P K a ∧ TCV O P V b := fun a b hm =>
        ⟨(hkey E a).1 (h4 a b hm).1, (hV E b).1 (h4 a b hm).2⟩
      exact .map (tcvm_iff.2 hx) ((hV E d).1 h3)
        ⟨storedOk_iff.2 ⟨h1, Inox.prims_distinct_of_values hO.toSoundRest h5⟩, h2⟩
    · intro hv
      cases hv with
      | base h => simp [baseV] at h
      | @map _ _ k t xs d hm hd hok =>
        obtain ⟨hok, ht⟩ := hok
        obtain ⟨h1, hpd⟩ := storedOk_iff.1 hok
        exact ⟨k, t, xs, d, rfl, h1, ht, (hV E d).2 hd, fun a b hmm =>
          ⟨(hkey E a).2 (tcvm_iff.1 hm a b hmm).1, (hV E b).2 (tcvm_iff.1 hm a b hmm).2⟩, 0,
          distinct_of_prims hO hel _ _ (tcve_keys hm) hpd⟩
  | .IntegerType, h, E, v | .BooleanType, h, E, v | .UnitType, h, E, v | .CharType, h, E, v
  | .RealType, h, E, v | .StringType, h, E, v | .BVType _ _, h, E, v | .FPType _ _, h, E, v
  | .RoundingModeType, h, E, v | .TypeParameter _, h, E, v | .SetType _, h, E, v
  | .BagType _, h, E, v | .PropType, h, E, v
  | .PiType _ _, h, E, v | .SigmaType _ _, h, E, v | .RefinementType _ _ _, h, E, v =>
    has_type_kn hO hTW hP _ (by simpa only [knD] using h) E v
termination_by T => sizeOf T

end
end Inox.Joined
