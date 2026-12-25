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
datatypes of `knRSorts` at types of `knR`, recursive ones included, whose fields may be functions
and maps over the type parameters, maps of keys of `keyTy` to values of such types that hold
functions, and tuples and functions of these. It needs nothing of the oracle but its soundness and
its typings: neither that the types of the closures that it admits are determined (`TypesDetR`) nor
that more fuel keeps the values of applications (`ApplyMono`).

Inox types the fields of a datatype of `knRSorts` at the types that `ctorTys` gives, which are of
`knR` and of at most the depth of the datatype (`knR_fields`). By the depth of the types of
functions (`fdR`), and then by the size of the values, Inox gives the types of `knR` exactly to
their type-checked values (`tyIffR_lvl`); their values are told apart by evaluation (`sameTyR`),
given the types of smaller depths, and with any answers that agree with determination their values
are of type-checked closures (`knR_open`), whose typing `tcv_of_parts` reads through the types of
`OT`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program} [KeepsAdmitted O P]

/-! ## Typing, value by value -/

/-- Inox gives the type exactly to its type-checked values. -/
def TyIff (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v

/-- `TyIff` of the values smaller than `n`. -/
def TyIffN (O : Oracle) (P : Program) (n : Nat) (T : Ty) : Prop :=
  ∀ E v, sizeOf v < n → (O.has_type P (.Env [] E) v T = true ↔ TCV O P T v)

/-! ## Values with any answers that agree with determination -/

/-- Types that the parts of values keep (`PartTypes`), of which the types of `knR` are: those of
`tcvTy`, tuples, sets, maps, and datatypes of `knRSorts` at types of `knR` without refinements. -/
inductive OT (P : Program) : Ty → Prop where
  | tcv {T : Ty} (h : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) T = true) : OT P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, OT P T) : OT P (.TupleType Ts)
  | set {T : Ty} (h : OT P T) : OT P (.SetType T)
  | map {K V : Ty} (hK : OT P K) (hV : OT P V) : OT P (.MapType K V)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knRSorts false (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (he : erasedBs tps = true)
      (hk : tps.all (foKeys (pCs P) (pSs P)) = true) (h : ∀ T ∈ tps, KnR false P T) : OT P (.ADTType s tps)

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
    exact .tcv h.1.2
termination_by T => sizeOf T

/-- The types of `knR` are of `OT`. -/
theorem ot_of_knR : ∀ (T : Ty), KnR false P T → OT P T
  | .FunctionType _ _, _ => .tcv (by simp only [tcvTy, tcvTyC])
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    exact .tuple fun T hT => have := List.sizeOf_lt_of_mem hT; ot_of_knR T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at h
    rcases h with h | ⟨⟨⟨hs, har⟩, he⟩, hk, h⟩
    · exact ot_of_kn _ h
    · exact .adt hs har he hk h
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, -⟩, -⟩, hv⟩
    · exact ot_of_kn _ h
    · exact .map (.tcv (keyTy_tcv hk)) (ot_of_knR V hv)
  | .SetType _, h => ot_of_kn _ (kn_of_knR_set h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => ot_of_kn _ h
termination_by T => sizeOf T

/-- The types of `OT` are kept by the parts of values. -/
theorem ot_parts : PartTypes P (OT P) where
  bv h := by cases h with | tcv h => simpa [tcvTy, tcvTyC] using h
  fp h := by cases h with | tcv h => simpa [tcvTy, tcvTyC] using h
  prop h := by cases h with | tcv h => simp [tcvTy, tcvTyC] at h
  tuple h := by
    cases h with
    | tcv h => exact fun T hT => .tcv ((tcvTy_parts P).tuple h T hT)
    | tuple h => exact h
  set h := by
    cases h with
    | tcv h => exact .tcv ((tcvTy_parts P).set h)
    | set h => exact h
  bag h := by cases h with | tcv h => exact .tcv ((tcvTy_parts P).bag h)
  bagEq h := by cases h with | tcv h => exact (tcvTy_parts P).bagEq h
  map h := by
    cases h with
    | tcv h => exact ⟨.tcv ((tcvTy_parts P).map h).1, .tcv ((tcvTy_parts P).map h).2⟩
    | map hK hV => exact ⟨hK, hV⟩
  adt := fun {s tps c c' fs s3 tparams inv eqf} h hc hl => by
    cases h with
    | tcv h =>
      obtain ⟨hlen, hF⟩ := (tcvTy_parts P).adt h hc hl
      exact ⟨hlen, fun T hT => .tcv (hF T hT)⟩
    | adt hs har he hk h =>
      have hlen := har
      simp only [sortAr, hl, beq_iff_eq] at hlen
      refine ⟨hlen, fun T hT => ?_⟩
      have hF : ctorTys (pCs P) (pSs P) s tps c = some ((param_types fs).map
          (esubst fun x => (tparams.zip tps).lookup x)) := by
        simp [ctorTys, hc, hl, hlen]
      exact ot_of_knR _ (knR_fields hs he hk h hF _ (erase_mem_erase_all (List.mem_map.2 ⟨T, hT, rfl⟩))).1
  adtEq h hF hq := by
    cases h with
    | tcv h => exact (tcvTy_parts P).adtEq h hF hq
    | adt hs _ _ _ _ => rw [perSorts_noEq (knRSorts_per hs)] at hq; cases hq

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- The values that any answers that agree with determination give a type of `knR` are values of
type-checked closures of it. -/
theorem knR_open {T : Ty} (hT : KnR false P T) : OpenTcv O P T := by
  intro E v h
  have hE := knR_erase T hT
  have hok := ot_of_knR T hT
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_parts (A := .admitted O (.Program fs cs ss is eqs ft)) hO hTW.toAnswered ot_parts v [] T E (by rw [QEquiv.resolveT_nil, hE]; exact hok)
    (open_type hTW h)
  rwa [QEquiv.resolveT_nil, hE] at this

end

/-! ## Sameness -/

section
variable (hO : O.Sound) (hTW : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
include hO hTW hP

/-- Types of `knR` of a depth at most `M` are of `SameTy` with any answers that agree with
determination, where Inox gives the types of `knR` of smaller depths exactly to the values of
type-checked closures. -/
theorem sameTyR {qa : Question → Bool} (hqa : O.ConsistentC qa) (M : Nat)
    (ih : ∀ U, KnR false P U → fdR P U < M →
      ∀ v, O.has_type P (.Env [] []) v U = true ↔ TCV O P U v) :
    ∀ (T : Ty), KnR false P T → fdR P T ≤ M → SameTy (.admitted O P) (O.withAnswers qa) P T := by
  intro T hT hM
  refine ⟨fun T => SameTy (.admitted O P) (O.withAnswers qa) P T ∨ (KnR false P T ∧ fdR P T ≤ M),
    .inr ⟨hT, hM⟩, fun T hT => ?_⟩
  rcases hT with hT | ⟨hk, hM⟩
  · exact hT.step.mono id id fun _ h => .inl h
  · have kn : Kn P T → SameStep False False (.admitted O P) (O.withAnswers qa) P
        (fun T => SameTy (.admitted O P) (O.withAnswers qa) P T ∨ (KnR false P T ∧ fdR P T ≤ M))
        T := fun h =>
      (sameTy_of_kn hO hTW hqa _ (fun V _ hV v => has_type_kn hO hTW hP V hV [] v) h).step.mono
        id id fun _ h => .inl h
    cases T
    case FunctionType Ts U =>
      simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk
      simp only [fdR, fnD] at hM
      exact .fn (argsTold_with hO hTW hqa (fun T hT => knR_open hO hTW (hk.1 T hT)) fun T hT =>
          ih T (hk.1 T hT) (by
            have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega))
        (.inr ⟨hk.2, by simp only [fdR]; omega⟩)
    case TupleType Ts =>
      simp only [KnR, knR, knRs_iff] at hk
      simp only [fdR, fnD] at hM
      exact .tuple fun T hT => .inr ⟨hk T hT, Nat.le_trans (fnD_le_fnDs hT) hM⟩
    case ADTType s tps =>
      have hk' := hk
      simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at hk'
      rcases hk' with h | ⟨⟨⟨hs, -⟩, he⟩, hks, h⟩
      · exact kn h
      · exact .adt (perSorts_noEq (knRSorts_per hs)) fun c Fs hF T hT =>
          .inr ⟨(knR_fields hs he hks h hF T hT).1, Nat.le_trans (knR_fields hs he hks h hF T hT).2 hM⟩
    case MapType K V =>
      simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with h | ⟨⟨⟨hkK, hkc⟩, hc⟩, hv⟩
      · exact kn h
      · have hKfo : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
        by_cases hfo : FoTy P (.MapType K V)
        · exact .fo hfo (FoKeys.of_foKeys hkc)
        · exact .map hKfo (FoKeys.of_foKeys hkc) (.inr (cmpTy_of_cmpK hc)) hfo
            (fun _ _ _ _ hA hx κ => cls_of_distinct hO.toSoundRest hKfo (FoKeys.of_foKeys hkc).mapK hx hA.choose_spec κ)
            (.inr ⟨hv, by simpa only [fdR, fnD] using hM⟩)
    case SetType _ => exact kn (kn_of_knR_set hk)
    all_goals exact kn hk

/-! ## The types of `knR` -/

/-- Where functions are partial, Inox gives the types of `knR` of a depth at most `M` exactly to
the values of type-checked closures of them, given the types of smaller depths: by the size of the
values. -/
theorem tyIffR_lvl (M : Nat) (ih : ∀ U, KnR false P U → fdR P U < M → TyIff O P U) :
    ∀ (n : Nat) (T : Ty), KnR false P T → fdR P T ≤ M → TyIffN O P n T := by
  intro n
  induction n with
  | zero => intro T _ _ E v h; exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
  intro T hk hM
  cases T
  case FunctionType Ts U =>
    intro E v _
    have hEr := knR_erase _ hk
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at hk
    simp only [fdR, fnD] at hM
    have hlt : ∀ T ∈ Ts, fdR P T < M := fun T hT => by
      have := fnD_le_fnDs (ρ := fnDepths (pCs P) (pSs P)) hT; simp only [fdR]; omega
    have hU : fdR P U < M := by simp only [fdR]; omega
    constructor
    · intro hv
      obtain ⟨ps, b, e, rfl, -, -, -, -, ha⟩ := (Inox.Lowered.has_type_fn hO hTW).mp hv
      rw [env_types, resolve_empty hO] at ha
      have := AdmitsCaptured.tcv (A := .admitted O P) hO.toSoundRest ha
      rwa [hEr] at this
    · intro hv
      exact has_type_fn_of_tcv hO hTW hP hv
        (fun qa hqa T hT => sameTyR hO hTW hP hqa (fdR P T)
          (fun V hV hl v => ih V hV (by have := hlt T hT; omega) [] v) T (hk.1 T hT)
          (Nat.le_refl _))
        (fun qa hqa => sameTyR hO hTW hP hqa (fdR P U)
          (fun V hV hl v => ih V hV (by omega) [] v) U hk.2 (Nat.le_refl _))
        (fun E xs hx => tcvl_of_openTcv hTW (fun T hT => knR_open hO hTW (hk.1 T hT))
          (fun _ h => h) hx)
        (fun r hr => (ih U hk.2 hU E r).mpr hr) hEr
  case TupleType Ts =>
    simp only [KnR, knR, knRs_iff] at hk
    simp only [fdR, fnD] at hM
    have h : ∀ T ∈ Ts, TyIffN O P n T := fun T hT =>
      ihn T (hk T hT) (Nat.le_trans (fnD_le_fnDs hT) hM)
    intro E v hs
    rw [Inox.Lowered.has_type_tuple hO hTW]
    constructor
    · rintro ⟨vs, rfl, hv⟩
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (tcvl_iff_forall₂.2 ((forall₂_congr_mem fun a ha T hT =>
        h T hT E a (by have := List.sizeOf_lt_of_mem ha; omega)).1 hv))
    · intro hv
      obtain ⟨vs, rfl, hl⟩ := tcv_tuple hv
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact ⟨vs, rfl, (forall₂_congr_mem fun a ha T hT =>
        h T hT E a (by have := List.sizeOf_lt_of_mem ha; omega)).2 (tcvl_iff_forall₂.1 hl)⟩
  case ADTType s tps =>
    have hk' := hk
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, knRs_iff] at hk'
    rcases hk' with hk' | ⟨⟨⟨hs, har⟩, he⟩, hks, h⟩
    · exact fun E v _ => has_type_kn hO hTW hP _ hk' E v
    · have hc : ∀ {c Fs}, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ F ∈ erase_all Fs,
          TyIffN O P n F := fun hF F hm =>
        ihn F (knR_fields hs he hks h hF F hm).1 (Nat.le_trans (knR_fields hs he hks h hF F hm).2 hM)
      intro E v hsz
      rw [has_type_erasedS hO hTW (erasedSort_knR hs) har he]
      constructor
      · rintro ⟨c, xs, Fs, rfl, hF, hx⟩
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact .adt hF (tcvl_iff_forall₂.2 ((forall₂_congr_mem fun a ha T hT =>
          hc hF T hT [] a (by have := List.sizeOf_lt_of_mem ha; omega)).1 hx))
          (fun he => by rw [perSorts_noEq (knRSorts_per hs)] at he; cases he) rfl
      · intro hv
        obtain ⟨c, xs, Fs, rfl, hF, hl⟩ := tcv_adt hv
        simp only [Value.ADTV.sizeOf_spec] at hsz
        exact ⟨c, xs, Fs, rfl, hF, (forall₂_congr_mem fun a ha T hT =>
          hc hF T hT [] a (by have := List.sizeOf_lt_of_mem ha; omega)).2 (tcvl_iff_forall₂.1 hl)⟩
  case MapType K V =>
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | ⟨⟨⟨hkK, -⟩, -⟩, hv⟩
    · exact fun E v _ => has_type_kn hO hTW hP _ hk E v
    · exact tyIffN_map hO hTW hkK (ihn V hv (by simpa only [fdR, fnD] using hM))
  case SetType _ => exact fun E v _ => has_type_kn hO hTW hP _ (kn_of_knR_set hk) E v
  all_goals exact fun E v _ => has_type_kn hO hTW hP _ hk E v

/-- Where functions are partial, Inox gives the types of `knR` exactly to the values of type-checked
closures of them: by the depth of the types of functions. -/
theorem has_type_knR : ∀ (T : Ty), KnR false P T →
    ∀ (E : List Binding) (v : Value), O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := by
  suffices H : ∀ M T, KnR false P T → fdR P T ≤ M → TyIff O P T from
    fun T h => H _ T h (Nat.le_refl _)
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
    intro T h hM E v
    exact tyIffR_lvl hO hTW hP M (fun U hU hlt => ihM (fdR P U) hlt U hU (Nat.le_refl _))
      (sizeOf v + 1) T h hM E v (Nat.lt_succ_self _)

end
end Inox.Joined
