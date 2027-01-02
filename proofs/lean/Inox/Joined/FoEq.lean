module

public import Inox.Joined.LamTR
public import Inox.NormalEq
public import Inox.Joined.FoKeys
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
# The equality of first-order values

At a first-order type (`foTy`), the semantics compares values without getting stuck, by their
normal forms (`value_eq_canonD`): sets by their elements and maps by the values that a lookup
finds, whatever order they list them in and however often. Related values have the same normal
form (`tr_fo`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

/-- A constructor with a custom equality belongs to a sort with a custom equality. -/
theorem sortEq_of_ctorTys {P : Program} {s : Id} {tps : List Ty} {c f : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hf : sort_equality P c = some f) :
    sortEq (pSs P) s = true := by
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [pCs, pSs] at hF ⊢
    simp only [sort_equality] at hf
    match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
    | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
      simp only [ctorTys, hk, hsr] at hF
      split at hF
      · rename_i hss
        simp only [Bool.and_eq_true, beq_iff_eq] at hss
        replace hss := hss.1
        simp only [hk, hss, hsr] at hf
        simp [sortEq, hsr, hf]
      · cases hF
    | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
    | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- A data value of a first-order type has no custom equality. -/
theorem sort_equality_none_of_fo {P : Program} {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = true) :
    sort_equality P c = none := by
  cases hf : sort_equality P c with
  | none => rfl
  | some f =>
    have := sortEq_of_ctorTys hF hf
    simp [foTy, this] at hT

theorem valAll_iff {cs : List Constructor} {ss : List ADTSort} {T : Ty} :
    ∀ {xs : List Value}, valAll cs ss T xs = true ↔ ∀ x ∈ xs, valTy cs ss T x = true
  | [] => by simp [valAll]
  | x :: xs => by simp [valAll, valAll_iff (xs := xs)]

theorem valMap_iff {cs : List Constructor} {ss : List ADTSort} {K V : Ty} :
    ∀ {es : List MapEntry}, valMap cs ss K V es = true ↔
      ∀ e ∈ es, valTy cs ss K (entryKey e) = true ∧ valTy cs ss V (entryVal e) = true
  | [] => by simp [valMap]
  | .MapEntry k v :: es => by simp [valMap, valMap_iff (es := es), entryKey, entryVal]

/-! ## The equality at first-order types -/

section Main
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {n : Int}

theorem valTy_refine {cs : List Constructor} {ss : List ADTSort} {x : Id} {T : Ty} {p : Expr}
    (v : Value) : valTy cs ss (.RefinementType x T p) v = valTy cs ss T v := by
  cases v <;> simp [valTy]

/-- Values related by `IH` at the types of `Ts`, position by position. -/
theorem forall2_of_valTys {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      (∀ T ∈ Ts, FoKeys P T) → valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys
  | [], [], [], _, _, _, _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hT, hK, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    exact .cons (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
      hT.1 (hK T List.mem_cons_self) hx.1 hy.1)
      (forall2_of_valTys IH hT.2 (fun U hU => hK U (List.mem_cons_of_mem _ hU)) hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz)) (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, _, hx, _, _, _ | _ :: _, _, [], _, _, _, hy, _, _ => by simp [valTys] at *

theorem ve_step (hO : O.SoundRest) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))
  | .RefinementType _ U _, a, b, hs, hT, hK, ha, hb => by
    simp only [foTy] at hT
    replace hK := hK.refine
    rw [valTy_refine] at ha hb
    exact ve_step hO IH U a b hs hT hK ha hb
  | .IntegerType, a, b, _, _, _, ha, hb | .BooleanType, a, b, _, _, _, ha, hb
  | .UnitType, a, b, _, _, _, ha, hb | .CharType, a, b, _, _, _, ha, hb
  | .RealType, a, b, _, _, _, ha, hb | .StringType, a, b, _, _, _, ha, hb
  | .BVType _ _, a, b, _, _, _, ha, hb | .FPType _ _, a, b, _, _, _, ha, hb
  | .RoundingModeType, a, b, _, _, _, ha, hb | .TypeParameter _, a, b, _, _, _, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonD]
  | .TupleType Ts, a, b, hs, hT, hK, ha, hb => by
    replace hK := hK.tuple
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [hO.value_eq]; dsimp only
    rw [values_eq_c hO (forall2_of_valTys IH hT hK ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
    simp [canonD]
  | .ADTType sn tps, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_fo hF hT]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_c hO (forall2_of_valTys IH (ctorTys_foTys hF hT) (FoKeys.ctorTys hF hK)
            ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
          simp [canonD]
        · rw [dite_eq_right hcd]; simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, hK, ha, hb => by
    replace hK := hK.set
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    exact value_eq_set_c hO fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨IH U y x (by omega) hT hK (hb y hy) (ha x hx), IH U x y (by omega) hT hK (ha x hx) (hb y hy)⟩
  | .MapType K V, a, b, hs, hT, hK, ha, hb => by
    replace hK : (countless K = true ∧ FoKeys P K) ∧ FoKeys P V := ⟨⟨hK.countless, hK.mapK⟩, hK.mapV⟩
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    have hkK : erase k = erase K := by
      have h := ha.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    replace ha := ha.1.1
    replace hb := hb.1.1
    simp only [foTy, Bool.and_eq_true] at hT
    have hk : keysInf P k = true := by
      rw [keysInf_erase hkK]; exact keysInf_countless hK.1.1
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey y))) := fun x hx y hy => by
      have sz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s ∧
          valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).1⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).1⟩
      exact IH K _ _ (max_lt (sz x hx).1 (sz y hy).1) hT.1 hK.1.2 (sz x hx).2 (sz y hy).2
    have hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
        O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := fun a b ha' hb' => by
      have sa : sizeOf a < s ∧ valTy (pCs P) (pSs P) V a = true := by
        rcases ha' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, ha.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).2⟩
      have sb : sizeOf b < s ∧ valTy (pCs P) (pSs P) V b = true := by
        rcases hb' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, hb.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).2⟩
      exact IH V a b (max_lt sa.1 sb.1) hT.2 hK.2 sa.2 sb.2
    exact value_eq_map_c hO hk hks hvs
  | .BagType _, _, _, _, hT, _, _, _ | .FunctionType _ _, _, _, _, hT, _, _, _
  | .PropType, _, _, _, hT, _, _, _ | .PiType _ _, _, _, _, hT, _, _, _
  | .SigmaType _ _, _, _, _, hT, _, _, _ => by simp [foTy] at hT

/-- At a first-order type, the semantics compares values by their normal forms. -/
theorem value_eq_canonD (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hK : FoKeys P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) from
    h _ T a b (Nat.lt_succ_self _) hT hK ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_step hO ih

/-! ## Equality under `FoKeysInf` (including infinite ADTs such as `List`) and all key types -/

theorem forall2_of_valTys_keysInf {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeysInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      (∀ T ∈ Ts, FoKeysInf P T) → valTys (pCs P) (pSs P) Ts xs = true →
      valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      List.Forall₂ (fun x y => O.value_eq P n x y = .Ok (decide (canonD x = canonD y))) xs ys
  | [], [], [], _, _, _, _, _, _ => .nil
  | T :: Ts, x :: xs, y :: ys, hT, hK, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    exact .cons (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
      hT.1 (hK T List.mem_cons_self) hx.1 hy.1)
      (forall2_of_valTys_keysInf IH hT.2 (fun U hU => hK U (List.mem_cons_of_mem _ hU)) hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz)) (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, _, hx, _, _, _ | _ :: _, _, [], _, _, _, hy, _, _ => by simp [valTys] at *

theorem ve_step_keysInf (hO : O.SoundRest) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeysInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeysInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))
  | .RefinementType _ U _, a, b, hs, hT, hK, ha, hb => by
    simp only [foTy] at hT
    replace hK := hK.refine
    rw [valTy_refine] at ha hb
    exact ve_step_keysInf hO IH U a b hs hT hK ha hb
  | .IntegerType, a, b, _, _, _, ha, hb | .BooleanType, a, b, _, _, _, ha, hb
  | .UnitType, a, b, _, _, _, ha, hb | .CharType, a, b, _, _, _, ha, hb
  | .RealType, a, b, _, _, _, ha, hb | .StringType, a, b, _, _, _, ha, hb
  | .BVType _ _, a, b, _, _, _, ha, hb | .FPType _ _, a, b, _, _, _, ha, hb
  | .RoundingModeType, a, b, _, _, _, ha, hb | .TypeParameter _, a, b, _, _, _, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonD]
  | .TupleType Ts, a, b, hs, hT, hK, ha, hb => by
    replace hK := hK.tuple
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [hO.value_eq]; dsimp only
    rw [values_eq_c hO (forall2_of_valTys_keysInf IH hT hK ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
    simp [canonD]
  | .ADTType sn tps, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_fo hF hT]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_c hO (forall2_of_valTys_keysInf IH (ctorTys_foTys hF hT)
            (FoKeysInf.ctorTys hF hK) ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))]
          simp [canonD]
        · rw [dite_eq_right hcd]; simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, hK, ha, hb => by
    replace hK := hK.set
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    exact value_eq_set_c hO fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨IH U y x (by omega) hT hK (hb y hy) (ha x hx),
        IH U x y (by omega) hT hK (ha x hx) (hb y hy)⟩
  | .MapType K V, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    have hk : keysInf P k = true := hK.keysInf ha.1.2
    replace ha := ha.1.1
    replace hb := hb.1.1
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
        .Ok (decide (canonD (entryKey x) = canonD (entryKey y))) := fun x hx y hy => by
      have sz : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s ∧
          valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).1⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).1⟩
      exact IH K _ _ (max_lt (sz x hx).1 (sz y hy).1) hT.1 hK.mapK (sz x hx).2 (sz y hy).2
    have hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
        O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := fun a b ha' hb' => by
      have sa : sizeOf a < s ∧ valTy (pCs P) (pSs P) V a = true := by
        rcases ha' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, ha.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).2⟩
      have sb : sizeOf b < s ∧ valTy (pCs P) (pSs P) V b = true := by
        rcases hb' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, hb.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).2⟩
      exact IH V a b (max_lt sa.1 sb.1) hT.2 hK.mapV sa.2 sb.2
    exact map_eq_canonD_keysInf hO hk hks hvs
  | .BagType _, _, _, _, hT, _, _, _ | .FunctionType _ _, _, _, _, hT, _, _, _
  | .PropType, _, _, _, hT, _, _, _ | .PiType _ _, _, _, _, hT, _, _, _
  | .SigmaType _ _, _, _, _, hT, _, _, _ => by simp [foTy] at hT

/-- At a first-order type whose maps have `keysInf` keys (including infinite ADTs such as `List`
and `Option Int`), the semantics compares values by their normal forms. -/
theorem value_eq_canonD_keysInf (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hK : FoKeysInf P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeysInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) from
    h _ T a b (Nat.lt_succ_self _) hT hK ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_step_keysInf hO ih

/-- At any first-order map type (with finite OR infinite key type `K`), `O.value_eq` agrees with
`mapEqC`. -/
theorem value_eq_map_fo_all (hO : O.SoundRest) {K V k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value}
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKk : FoKeysInf P K)
    (hV : foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true) (hVk : FoKeysInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEqC P k xs d ys e)) := by
  simp only [valTy, Bool.and_eq_true] at ha hb
  replace ha := ha.1.1
  replace hb := hb.1.1
  rw [valMap_iff] at ha hb
  refine value_eq_map_c_all hO (fun x hx y hy => ?_) (fun a b ha' hb' => ?_)
  · have tk : ∀ z ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz =>
      (List.mem_append.mp hz).elim (fun hz => (ha.1 z hz).1) (fun hz => (hb.1 z hz).1)
    exact value_eq_canonD_keysInf hO hK hKk (tk x hx) (tk y hy)
  · have ta : valTy (pCs P) (pSs P) V a = true :=
      ha'.elim (fun h => h ▸ ha.2) fun ⟨z, hz, h⟩ => h ▸ (ha.1 z hz).2
    have tb : valTy (pCs P) (pSs P) V b = true :=
      hb'.elim (fun h => h ▸ hb.2) fun ⟨z, hz, h⟩ => h ▸ (hb.1 z hz).2
    exact value_eq_canonD_keysInf hO hV hVk ta tb

theorem value_eq_map_fo_cover (hO : O.SoundRest) {K V k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = true)
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKk : FoKeysInf P K)
    (hV : foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true) (hVk : FoKeysInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEntriesEqC d e xs ys)) := by
  rw [value_eq_map_fo_all hO hK hKk hV hVk ha hb,
    decide_eq_decide.mpr (mapEqC_iff_entries_of_cover hcov)]

theorem value_eq_map_fo_uncovered (hO : O.SoundRest) {K V k t k' t' : Ty}
    {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = false)
    (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKk : FoKeysInf P K)
    (hV : foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true) (hVk : FoKeysInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  rw [value_eq_map_fo_all hO hK hKk hV hVk ha hb,
    decide_eq_decide.mpr (mapEqC_iff_canonD_of_uncovered hcov)]

end Main

/-! ## Classes of the equality -/

theorem eqKey_eq_iff {a b : Value} : eqKey a = eqKey b ↔ canonD a = canonD b :=
  ⟨fun h => Inox.Countable.valueCode_inj h, fun h => by simp [eqKey, h]⟩

/-- The value that a lookup finds in the class `κ` of keys. -/
noncomputable def lookupK (κ : Int) (xs : List MapEntry) (d : Value) : Value :=
  ((clsE κ xs).head?.map entryVal).getD d

theorem clsE_cons (κ : Int) (x : MapEntry) (es : List MapEntry) :
    clsE κ (x :: es) = if eqKey (entryKey x) = κ then x :: clsE κ es else clsE κ es := by
  simp only [clsE, List.filter_cons, decide_eq_true_eq]

theorem lookupK_cons (κ : Int) (x : MapEntry) (es : List MapEntry) (d : Value) :
    lookupK κ (x :: es) d = if eqKey (entryKey x) = κ then entryVal x else lookupK κ es d := by
  unfold lookupK; rw [clsE_cons]; split <;> rfl

/-- A lookup in normal forms finds the first entry of the key's class. -/
theorem lookupC_canonDE (κ d : Value) : ∀ es : List MapEntry,
    lookupC (canonDE es) (canonD κ) (canonD d) = canonD (lookupK (eqKey κ) es d)
  | [] => rfl
  | .MapEntry k v :: es => by
    rw [lookupK_cons]
    simp only [canonDE, lookupC, entryKey, entryVal, eqKey_eq_iff, lookupC_canonDE κ d es]
    split <;> rfl

section NoClosure
variable {cs : List Constructor} {ss : List ADTSort}

theorem any_no_closure {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      contains_function v = false) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      foTys ss (foSorts cs ss) Ts = true → valTys cs ss Ts xs = true → any_contains_function xs = false
  | [], [], _, _, _ => rfl
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hv
    simp only [any_contains_function, Bool.or_eq_false_iff]
    exact ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      any_no_closure IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem no_closure_step {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      contains_function v = false) :
    ∀ T v, sizeOf v < s + 1 → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      contains_function v = false
  | .RefinementType _ U _, v, hs, hT, hv => by
    simp only [foTy] at hT; rw [valTy_refine] at hv
    exact no_closure_step IH U v hs hT hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i xs
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [contains_function]
    exact any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i c t xs
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [contains_function]
      simp only [Bool.and_eq_true] at hv
      exact any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (ctorTys_foTys hF hT) hv.2
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i t xs
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec] at hs
    simp only [contains_function]
    exact any_no_closure_iff.mpr fun x hx => IH U x
      (by have := List.sizeOf_lt_of_mem hx; omega) hT (valAll_iff.mp hv.1 x hx)
  | .MapType K W, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i k t xs d
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec] at hs
    simp only [contains_function, Bool.or_eq_false_iff]
    obtain ⟨⟨⟨h1, h3⟩, -⟩, -⟩ := hv
    refine ⟨any_no_closure_map_iff.mpr fun a b hm => ?_, IH W d (by omega) hT.2 h3⟩
    have hz := List.sizeOf_lt_of_mem hm
    simp only [MapEntry.MapEntry.sizeOf_spec] at hz
    have h2 := valMap_iff.mp h1 _ hm
    simp only [entryKey, entryVal] at h2
    exact ⟨IH K a (by omega) hT.1 h2.1, IH W b (by omega) hT.2 h2.2⟩
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, contains_function]
  | .BagType _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _ | .PropType, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [foTy] at hT

/-- Values of first-order types hold no closures. -/
theorem fo_no_closure {T : Ty} {v : Value} (hT : foTy ss (foSorts cs ss) T = true)
    (hv : valTy cs ss T v = true) : contains_function v = false := by
  suffices h : ∀ s T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true →
      valTy cs ss T v = true → contains_function v = false from h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact no_closure_step ih

end NoClosure

/-! ## Sets by the classes of their elements -/

/-- The elements of the class `κ` of the equality. -/
noncomputable def cls (κ : Int) (xs : List Value) : List Value :=
  xs.filter fun x => decide (eqKey x = κ)

/-- Lists with elements of the same classes of the equality. -/
def ClassEq (xs ys : List Value) : Prop := ∀ κ, cls κ xs = [] ↔ cls κ ys = []

theorem mem_cls {κ : Int} {xs : List Value} {x : Value} : x ∈ cls κ xs ↔ x ∈ xs ∧ eqKey x = κ := by
  simp [cls]

theorem cls_cons (κ : Int) (v : Value) (xs : List Value) :
    cls κ (v :: xs) = if eqKey v = κ then v :: cls κ xs else cls κ xs := by
  simp only [cls, List.filter_cons, decide_eq_true_eq]

theorem classEq_symm {xs ys : List Value} (h : ClassEq xs ys) : ClassEq ys xs := fun κ => (h κ).symm

theorem exists_iff_cls {xs : List Value} {v : Value} :
    (∃ x ∈ xs, canonD x = canonD v) ↔ cls (eqKey v) xs ≠ [] := by
  simp only [cls, ne_eq, List.filter_eq_nil_iff, decide_eq_true_eq, not_forall, not_not,
    eqKey_eq_iff]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

theorem classEq_exists {xs ys : List Value} {v v' : Value} (h : ClassEq xs ys)
    (hv : canonD v = canonD v') :
    (∃ x ∈ xs, canonD x = canonD v) ↔ (∃ y ∈ ys, canonD y = canonD v') := by
  rw [exists_iff_cls, exists_iff_cls, eqKey_eq_iff.mpr hv]; exact not_congr (h _)

theorem classEq_mem {xs ys : List Value} (h : ClassEq xs ys) {x : Value} (hx : x ∈ xs) :
    ∃ y ∈ ys, canonD y = canonD x := (classEq_exists h rfl).mp ⟨x, hx, rfl⟩

/-- Sets are the same for the equality if they have elements of the same classes. -/
theorem canonD_set_iff {t t' : Ty} {xs ys : List Value} :
    canonD (.SetV t xs) = canonD (.SetV t' ys) ↔ ClassEq xs ys := by
  rw [canonD_set_eq]
  constructor
  · rintro ⟨h1, h2⟩ κ
    simp only [List.eq_nil_iff_forall_not_mem, mem_cls]
    constructor
    · rintro h y ⟨hy, rfl⟩
      obtain ⟨x, hx, he⟩ := h2 y hy
      exact h x ⟨hx, eqKey_eq_iff.mpr he⟩
    · rintro h x ⟨hx, rfl⟩
      obtain ⟨y, hy, he⟩ := h1 x hx
      exact h y ⟨hy, eqKey_eq_iff.mpr he⟩
  · exact fun h => ⟨fun x hx => classEq_mem h hx, fun y hy => classEq_mem (classEq_symm h) hy⟩

section FoSets
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {T : Ty}
  (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hKc : FoKeys P T)
include hO hT hKc

theorem set_contains_fo {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    O.set_contains P n xs v = .Ok (decide (∃ x ∈ xs, canonD x = canonD v)) :=
  set_contains_c hO fun x hx' => value_eq_canonD hO hT hKc (hx x hx') hv

theorem set_insert_fo {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    set_insert O P n xs v = .Ok (if ∃ x ∈ xs, canonD x = canonD v then xs else v :: xs) := by
  unfold set_insert
  rw [dite_eq_right (by rw [fo_no_closure hT hv]; simp),
    without_functions_eq fun x hx' => fo_no_closure hT (hx x hx'), set_contains_fo hO hT hKc hx hv]
  dsimp only
  by_cases h : ∃ x ∈ xs, canonD x = canonD v
  · rw [dite_eq_left (decide_eq_true h), ite_eq_left h]
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h), ite_eq_right h]

theorem set_insert_all_fo : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ v ∈ vs, valTy (pCs P) (pSs P) T v = true) →
    ∃ r, set_insert_all O P n xs vs = .Ok r ∧ (∀ z ∈ r, valTy (pCs P) (pSs P) T z = true) ∧
      ∀ κ, cls κ r = if cls κ xs = [] then (cls κ vs).take 1 else cls κ xs
  | [], xs, hx, _ => ⟨xs, by unfold set_insert_all; rfl, hx, fun κ => by
      by_cases h : cls κ xs = [] <;> simp [cls]⟩
  | v :: vs, xs, hx, hv => by
    have hv0 := hv v List.mem_cons_self
    have hx1 : ∀ z ∈ (if ∃ x ∈ xs, canonD x = canonD v then xs else v :: xs),
        valTy (pCs P) (pSs P) T z = true := by
      split
      · exact hx
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hv0
        · exact hx z hz
    obtain ⟨r, hr, hrv, hrc⟩ := set_insert_all_fo (vs := vs) hx1
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    refine ⟨r, ?_, hrv, fun κ => ?_⟩
    · unfold set_insert_all; rw [set_insert_fo hO hT hKc hx hv0]; exact hr
    · rw [hrc κ, cls_cons]
      by_cases he : ∃ x ∈ xs, canonD x = canonD v
      · rw [ite_eq_left he]
        by_cases hk : eqKey v = κ
        · subst hk
          have hne := exists_iff_cls.mp he
          simp [hne]
        · simp [hk]
      · rw [ite_eq_right he, cls_cons]
        by_cases hk : eqKey v = κ
        · subst hk
          have hn : cls (eqKey v) xs = [] := by simpa using (not_congr exists_iff_cls).mp he
          simp [hn]
        · simp [hk]

/-- The insertion of elements of first-order types doesn't depend on the fuel. -/
theorem set_insert_all_fuel {m : Int} : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ v ∈ vs, valTy (pCs P) (pSs P) T v = true) →
    set_insert_all O P m xs vs = set_insert_all O P n xs vs
  | [], xs, _, _ => by rw [set_insert_all, set_insert_all]
  | v :: vs, xs, hx, hv => by
    have hv0 := hv v List.mem_cons_self
    rw [set_insert_all, set_insert_all, set_insert_fo hO hT hKc hx hv0, set_insert_fo hO hT hKc hx hv0]
    dsimp only
    refine set_insert_all_fuel ?_ (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    split
    · exact hx
    · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
      · exact hv0
      · exact hx z hz

end FoSets

/-! ## Maps by the classes of their keys -/

/-- Maps whose lookups find the same values for the equality. -/
def MapClassEq (d e : Value) (es fs : List MapEntry) : Prop :=
  ∀ κ, canonD (lookupK κ es d) = canonD (lookupK κ fs e)

theorem lookupK_nil {κ : Int} {es : List MapEntry} (h : clsE κ es = []) (d : Value) :
    lookupK κ es d = d := by simp [lookupK, h]

theorem exists_of_clsE {κ : Int} {es : List MapEntry} (h : ¬clsE κ es = []) :
    ∃ e ∈ es, eqKey (entryKey e) = κ := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨e, by simpa [clsE] using he⟩

/-- Maps are the same for the equality if their lookups find the same values. -/
theorem canonD_map_iff {k t k' t' : Ty} {es fs : List MapEntry} {d e : Value} :
    canonD (.MapV k t es d) = canonD (.MapV k' t' fs e) ↔
      canonD d = canonD e ∧ MapClassEq d e es fs := by
  rw [canonD_map_eq]
  simp only [lookupC_canonDE]
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨hd, fun κ => ?_⟩
    by_cases hx : clsE κ es = []
    · by_cases hy : clsE κ fs = []
      · rw [lookupK_nil hx, lookupK_nil hy, hd]
      · obtain ⟨y, hm, rfl⟩ := exists_of_clsE hy
        exact (h2 y hm).symm
    · obtain ⟨x, hm, rfl⟩ := exists_of_clsE hx
      exact h1 x hm
  · exact fun ⟨hd, h⟩ => ⟨hd, fun x _ => h _, fun y _ => (h _).symm⟩

section FoMaps
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {K : Ty}
  (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeys P K)
include hO hK hKc

/-- A lookup finds the value of the first entry of the class of the key. -/
theorem map_get_fo {k d : Value} (hk : valTy (pCs P) (pSs P) K k = true) : ∀ {es : List MapEntry},
    (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    O.map_get P n es k d = .Ok (((clsE (eqKey k) es).head?.map entryVal).getD d)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [hO.map_get]; dsimp only
    rw [value_eq_canonD hO hK hKc hx0 hk, clsE_cons]
    dsimp only
    by_cases h : canonD x = canonD k
    · rw [dite_eq_left (decide_eq_true h),
        ite_eq_left (show eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from eqKey_eq_iff.mpr h)]
      rfl
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h),
        ite_eq_right (show ¬eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from
          fun h' => h (eqKey_eq_iff.mp h'))]
      exact map_get_fo hk fun z hz => hx z (List.mem_cons_of_mem _ hz)

/-- Removing a key of a first-order type doesn't depend on the fuel. -/
theorem map_remove_fuel {k : Value} {m : Int} (hk : valTy (pCs P) (pSs P) K k = true) :
    ∀ {es : List MapEntry}, (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    map_remove O P m es k = map_remove O P n es k
  | [], _ => by rw [map_remove, map_remove]
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [map_remove, map_remove, value_eq_canonD hO hK hKc hx0 hk, value_eq_canonD hO hK hKc hx0 hk]
    dsimp only
    rw [map_remove_fuel hk fun z hz => hx z (List.mem_cons_of_mem _ hz)]

/-- Removing a key removes the entries of its class. -/
theorem map_remove_fo {k : Value} (hk : valTy (pCs P) (pSs P) K k = true) : ∀ {es : List MapEntry},
    (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    ∃ r, map_remove O P n es k = .Ok r ∧ r.Sublist es ∧
      ∀ κ, clsE κ r = if κ = eqKey k then [] else clsE κ es
  | [], _ => ⟨[], by unfold map_remove; rfl, List.Sublist.slnil, fun κ => by
      split <;> rfl⟩
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    obtain ⟨r, hr, hs, hc⟩ := map_remove_fo (es := es) hk fun z hz => hx z (List.mem_cons_of_mem _ hz)
    by_cases h : canonD x = canonD k
    · refine ⟨r, ?_, hs.cons _, fun κ => ?_⟩
      · unfold map_remove; rw [value_eq_canonD hO hK hKc hx0 hk]; dsimp only
        rw [dite_eq_left (decide_eq_true h), hr]
      · rw [clsE_cons, hc κ]; simp only [entryKey]
        have hxk := eqKey_eq_iff.mpr h
        by_cases hκ : κ = eqKey k
        · simp [hκ]
        · simp [hκ, hxk, Ne.symm hκ]
    · refine ⟨.MapEntry x v :: r, ?_, hs.cons_cons _, fun κ => ?_⟩
      · unfold map_remove; rw [value_eq_canonD hO hK hKc hx0 hk]; dsimp only
        rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h), hr]
      · rw [clsE_cons, clsE_cons, hc κ]; simp only [entryKey]
        have hxk : eqKey x ≠ eqKey k := fun h' => h (eqKey_eq_iff.mp h')
        by_cases hκ : κ = eqKey k
        · subst hκ; simp [hxk]
        · by_cases hxκ : eqKey x = κ <;> simp [hκ, hxκ]

end FoMaps

theorem mapClassEq_put {d e : Value} {es fs r r' : List MapEntry} {x y : MapEntry}
    (h : MapClassEq d e es fs) (hk : canonD (entryKey x) = canonD (entryKey y))
    (hv : canonD (entryVal x) = canonD (entryVal y))
    (hr : ∀ κ, clsE κ r = if κ = eqKey (entryKey x) then [] else clsE κ es)
    (hr' : ∀ κ, clsE κ r' = if κ = eqKey (entryKey y) then [] else clsE κ fs) :
    MapClassEq d e (x :: r) (y :: r') := fun κ => by
  rw [lookupK_cons, lookupK_cons, ← eqKey_eq_iff.mpr hk]
  split
  · exact hv
  · rename_i hκ
    have hκ' : κ ≠ eqKey (entryKey x) := fun h => hκ h.symm
    have := h κ
    unfold lookupK at this ⊢
    rwa [hr κ, hr' κ, ← eqKey_eq_iff.mpr hk, ite_eq_right hκ', ite_eq_right hκ']

/-! ## Merges of maps -/

/-- The entries whose keys are not in `ks`. -/
noncomputable def withoutC (ks : List Value) (es : List MapEntry) : List MapEntry :=
  es.filter fun e => !decide (∃ x ∈ ks, canonD x = canonD (entryKey e))

/-- The entries of the class `κ` after putting the keys `ks` of that class with their values in
`xs`, starting from the entries `A` of that class. -/
noncomputable def takeK (κ : Int) (xs : List MapEntry) (d : Value) : List MapEntry → List Value → List MapEntry
  | A, [] => A
  | _, k :: ks => takeK κ xs d [.MapEntry k (lookupK κ xs d)] ks

theorem clsE_without (κ : Int) (ks : List Value) (es : List MapEntry) :
    clsE κ (withoutC ks es) = if cls κ ks = [] then clsE κ es else [] := by
  have hf : clsE κ (withoutC ks es) =
      (clsE κ es).filter fun e => !decide (∃ x ∈ ks, canonD x = canonD (entryKey e)) := by
    simp only [clsE, withoutC, List.filter_filter, Bool.and_comm]
  rw [hf]
  have hp : ∀ e ∈ clsE κ es, (∃ x ∈ ks, canonD x = canonD (entryKey e)) ↔ cls κ ks ≠ [] := by
    intro e he
    have hk : eqKey (entryKey e) = κ := by simpa [clsE] using (List.mem_filter.mp he).2
    rw [exists_iff_cls, hk]
  split
  · rename_i h
    exact List.filter_eq_self.mpr fun e he => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun h' => (hp e he).mp h' h
  · rename_i h
    exact List.filter_eq_nil_iff.mpr fun e he => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact (hp e he).mpr h

/-- A lookup after putting keys of a class finds their value, if there are any. -/
theorem head_takeK (κ : Int) (xs : List MapEntry) (d : Value) : ∀ (ks : List Value) (A : List MapEntry),
    (takeK κ xs d A ks).head?.map entryVal =
      if ks = [] then A.head?.map entryVal else some (lookupK κ xs d)
  | [], _ => rfl
  | k :: ks, A => by
    simp only [takeK, reduceCtorEq, ite_false, head_takeK κ xs d ks]
    split <;> rfl

/-- The entries of a class after putting its keys in a map without them: one, if there are any. -/
theorem takeK_nil (κ : Int) (xs : List MapEntry) (d : Value) : ∀ (ks : List Value) (hk : ks ≠ [])
    (A : List MapEntry), takeK κ xs d A ks = [.MapEntry (ks.getLast hk) (lookupK κ xs d)]
  | [k], _, A => rfl
  | k :: k' :: ks, _, A => by
    rw [takeK, takeK_nil κ xs d (k' :: ks) (by simp)]; rfl

section FoMerge
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} (hO : O.SoundRest) {n : Int} {K : Ty}
  (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeys P K)
include hO hK hKc

theorem map_without_fo {ks : List Value} (hks : ∀ x ∈ ks, valTy (pCs P) (pSs P) K x = true) :
    ∀ {es : List MapEntry}, (∀ e ∈ es, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    map_without O P n es ks = .Ok (withoutC ks es)
  | [], _ => by rw [map_without]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [map_without]
    rw [set_contains_fo hO hK hKc hks hx0]; dsimp only
    rw [map_without_fo hks fun z hz => hx z (List.mem_cons_of_mem _ hz)]; dsimp only
    simp only [withoutC, List.filter_cons, entryKey]
    by_cases h : ∃ y ∈ ks, canonD y = canonD x
    · rw [dite_eq_left (decide_eq_true h)]; simp [h]
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h)]; simp [h]

/-- Putting the keys `ks` with their values in `xs` puts them class by class. -/
theorem map_take_fo {xs : List MapEntry} {d : Value}
    (hxs : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) : ∀ {ks : List Value} {acc : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
    (∀ e ∈ acc, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    ∃ r, map_take O P n acc ks xs d = .Ok r ∧
      (∀ e ∈ r, e ∈ acc ∨ ∃ k ∈ ks, e = .MapEntry k (lookupK (eqKey k) xs d)) ∧
      ∀ κ, clsE κ r = takeK κ xs d (clsE κ acc) (cls κ ks)
  | [], acc, _, _ => ⟨acc, by rw [map_take], fun e he => .inl he, fun κ => by simp [cls, takeK]⟩
  | k :: ks, acc, hks, hacc => by
    have hk := hks k List.mem_cons_self
    obtain ⟨r0, hr0, hs0, hc0⟩ := map_remove_fo hO hK hKc (n := n) hk hacc
    have hacc2 : ∀ e ∈ MapEntry.MapEntry k (lookupK (eqKey k) xs d) :: r0,
        valTy (pCs P) (pSs P) K (entryKey e) = true := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hk
      · exact hacc e (hs0.subset he)
    obtain ⟨r, hr, hm, hc⟩ := map_take_fo hxs (ks := ks) (fun z hz => hks z (List.mem_cons_of_mem _ hz)) hacc2
    refine ⟨r, ?_, fun e he => ?_, fun κ => ?_⟩
    · rw [map_take, map_get_fo hO hK hKc hk hxs]; dsimp only
      rw [map_put, hr0]; dsimp only
      exact hr
    · rcases hm e he with he | ⟨k', hk', rfl⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact .inr ⟨k, List.mem_cons_self, rfl⟩
        · exact .inl (hs0.subset he)
      · exact .inr ⟨k', List.mem_cons_of_mem _ hk', rfl⟩
    · rw [hc κ, clsE_cons, hc0 κ, cls_cons]
      simp only [entryKey]
      by_cases hκ : eqKey k = κ
      · subst hκ; simp [takeK, lookupK]
      · simp [hκ, Ne.symm hκ]

theorem map_take_fuel {xs : List MapEntry} {d : Value} {m : Int}
    (hxs : ∀ e ∈ xs, valTy (pCs P) (pSs P) K (entryKey e) = true) : ∀ {ks : List Value} {acc : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K k = true) →
    (∀ e ∈ acc, valTy (pCs P) (pSs P) K (entryKey e) = true) →
    map_take O P m acc ks xs d = map_take O P n acc ks xs d
  | [], acc, _, _ => by rw [map_take, map_take]
  | k :: ks, acc, hks, hacc => by
    have hk := hks k List.mem_cons_self
    obtain ⟨r0, hr0, hs0, -⟩ := map_remove_fo hO hK hKc (n := n) hk hacc
    rw [map_take, map_take, map_get_fo hO hK hKc hk hxs, map_get_fo hO hK hKc hk hxs]; dsimp only
    rw [map_put, map_put, map_remove_fuel hO hK hKc (n := n) hk hacc, hr0]; dsimp only
    refine map_take_fuel hxs (fun z hz => hks z (List.mem_cons_of_mem _ hz)) ?_
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact hacc e (hs0.subset he)

end FoMerge

theorem mapClassEq_take {δ δ' : Value} {xs xs' ys ys' r r' : List MapEntry} {ks ks' : List Value}
    {d d' : Value} (hx : MapClassEq d d' xs xs') (hy : MapClassEq δ δ' ys ys') (hk : ClassEq ks ks')
    (hr : ∀ κ, clsE κ r = takeK κ xs d (clsE κ (withoutC ks ys)) (cls κ ks))
    (hr' : ∀ κ, clsE κ r' = takeK κ xs' d' (clsE κ (withoutC ks' ys')) (cls κ ks')) :
    MapClassEq δ δ' r r' := fun κ => by
  have hyκ := hy κ
  unfold lookupK at hyκ ⊢
  rw [hr κ, hr' κ, head_takeK, head_takeK, clsE_without, clsE_without]
  by_cases h : cls κ ks = []
  · simpa only [ite_eq_left h, ite_eq_left ((hk κ).mp h)] using hyκ
  · simpa only [ite_eq_right h, ite_eq_right (fun h' => h ((hk κ).mpr h')), Option.getD_some]
      using hx κ

/-- The value that a lookup finds in a class, in normal form. -/
theorem canonD_head (l : List MapEntry) (d : Value) :
    canonD ((l.head?.map entryVal).getD d) = ((canonDE l).head?.map entryVal).getD (canonD d) := by
  cases l with
  | nil => rfl
  | cons e l => cases e; rfl

/-! ## Key-aware normal forms of first-order values -/

section Ty
variable {cs : List Constructor} {ss : List ADTSort}

theorem cmpStep_mono {S S' : Ty → Prop} (h : ∀ T, S T → S' T) : ∀ {T : Ty},
    CmpStep cs ss S T → CmpStep cs ss S' T := by
  intro T hT
  cases T <;> simp only [CmpStep] at hT ⊢
  case TupleType Ts => exact fun U hU => h _ (hT U hU)
  case SetType U => exact h _ hT
  case MapType K W => exact ⟨hT.1, hT.2.1, h _ hT.2.2⟩
  case ADTType s tps => exact ⟨hT.1, fun c Fs hF F hm => h _ (hT.2 c Fs hF F hm)⟩
  case RefinementType x U p => exact h _ hT

theorem CmpTy.step {T : Ty} : CmpTy cs ss T → CmpStep cs ss (CmpTy cs ss) T :=
  fun ⟨S, hT, hS⟩ => cmpStep_mono (fun _ hU => ⟨S, hU, hS⟩) (hS T hT)

/-- The maps of the types of `CmpTy` have keys of types that the program counts as infinite: the
fields of datatypes at their type arguments, whatever the type arguments that no field holds and
whatever `foKeys` says of the sort for other type arguments. -/
theorem keyTy_of_cmpTy {T : Ty} (h : CmpTy cs ss T) : KeyTy cs ss T := by
  refine KeyTy.coind (fun U => CmpTy cs ss U ∨ KeyTy cs ss U) (fun U hU => ?_) (.inl h)
  rcases hU with hU | hU
  · have hs := hU.step
    cases U <;> simp only [CmpStep] at hs <;> simp only [KeyStep]
    case TupleType Ts => exact fun T hm => .inl (hs T hm)
    case SetType T => exact .inl hs
    case MapType K W => exact ⟨hs.2.1.countless, .inr hs.2.1.mapK, .inl hs.2.2⟩
    case ADTType s tps => exact fun c Fs hF F hm => .inl (hs.2 c Fs hF F hm)
    case RefinementType x T p => exact .inl hs
  · exact keyStep_mono (fun _ => .inr) hU.step

end Ty

theorem countless_of_finTag : ∀ {K : Ty}, finTag (erase K) = true → countless K = false
  | .BooleanType, _ | .BVType _ _, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .RefinementType _ T _, h => by
    simp only [erase] at h; simp only [countless]; exact countless_of_finTag h
  | .IntegerType, h | .UnitType, h | .RealType, h | .StringType, h
  | .TypeParameter _, h | .FunctionType _ _, h
  | .TupleType _, h | .SetType _, h | .MapType _ _, h | .ADTType _ _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [erase, finTag] at h

/-- Booleans and bit-vectors are no keys that the program counts as infinite. -/
theorem keyInfB_of_finTag (cs : List Constructor) (ss : List ADTSort) {K : Ty}
    (h : finTag (erase K) = true) : keyInfB cs ss K = false := by
  have hk : KeyCount.finKey (erase K) = true := by
    revert h; generalize erase K = A; intro h
    cases A <;> simp_all [finTag, KeyCount.finKey]
  simp only [keyInfB, KeyCount.bounded_count_finKey hk (by omega : (0 : Int) < 1), Option.isNone_some]

section NoFin
variable {cs : List Constructor} {ss : List ADTSort}

theorem noFins_of {s : Nat} (IH : ∀ T v, sizeOf v < s → KeyTyInf cs ss T → valTy cs ss T v = true →
    noFin v = true) : ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
    (∀ T ∈ Ts, KeyTyInf cs ss T) → valTys cs ss Ts xs = true → noFins xs = true
  | [], [], _, _, _ => rfl
  | T :: Ts, x :: xs, hs, hT, hv => by
    simp only [valTys, Bool.and_eq_true] at hv
    simp only [noFins, Bool.and_eq_true]
    exact ⟨IH T x (hs x List.mem_cons_self) (hT T List.mem_cons_self) hv.1,
      noFins_of IH (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem noFin_step {s : Nat} (IH : ∀ T v, sizeOf v < s → KeyTyInf cs ss T → valTy cs ss T v = true →
    noFin v = true) : ∀ T v, sizeOf v < s + 1 → KeyTyInf cs ss T → valTy cs ss T v = true →
    noFin v = true
  | .RefinementType _ U _, v, hs, hT, hv => by
    rw [valTy_refine] at hv; exact noFin_step IH U v hs hT.refine hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i xs
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [noFin]
    exact noFins_of IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT.tuple hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    rename_i c t xs
    simp only [Value.ADTV.sizeOf_spec] at hs
    simp only [noFin]
    split at hv
    · rename_i Fs hF
      simp only [Bool.and_eq_true] at hv
      exact noFins_of IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (hT.ctorTys hF) hv.2
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i t xs
    simp only [Value.SetV.sizeOf_spec] at hs
    simp only [noFin]
    have h := valAll_iff.mp hv.1
    clear hv
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [noFins, Bool.and_eq_true]
      simp only [List.cons.sizeOf_spec] at hs
      exact ⟨IH U x (by omega) hT.set (h x List.mem_cons_self),
        ih (by omega) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩
  | .MapType K W, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    rename_i k t es d
    have hkK : erase k = erase K := by
      have h := hv.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    simp only [Value.MapV.sizeOf_spec] at hs
    have hfin : finTag (erase k) = false := by
      rw [hkK]; cases h : finTag (erase K)
      · rfl
      · have := hT.keysInf; rw [keyInfB_of_finTag cs ss h] at this; cases this
    have he := valMap_iff.mp hv.1.1.1
    simp only [noFin, hfin, Bool.not_false, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, IH W d (by omega) hT.mapV hv.1.1.2⟩
    clear hv
    induction es with
    | nil => rfl
    | cons x es ih =>
      obtain ⟨a, b⟩ := x
      simp only [noFinE, Bool.and_eq_true]
      simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
      have h0 := he _ List.mem_cons_self
      simp only [entryKey, entryVal] at h0
      exact ⟨⟨IH K a (by omega) hT.mapK h0.1, IH W b (by omega) hT.mapV h0.2⟩,
        ih (by omega) fun z hz => he z (List.mem_cons_of_mem _ hz)⟩
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv | .FunctionType _ _, v, _, _, hv | .BagType _, v, _, _, hv
  | .PropType, v, _, _, hv | .PiType _ _, v, _, _, hv | .SigmaType _ _, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, noFin]

/-- The values of a type whose maps have keys that the program counts as infinite (`keyInfB`, which
holds of infinite datatypes too) have no maps over Booleans or bit-vectors. -/
theorem noFin_of_keyTyInf {T : Ty} {v : Value} (hT : KeyTyInf cs ss T) (hv : valTy cs ss T v = true) :
    noFin v = true := by
  suffices h : ∀ s T v, sizeOf v < s → KeyTyInf cs ss T → valTy cs ss T v = true → noFin v = true from
    h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact noFin_step ih

/-- The values of a type whose maps have keys that the program counts as infinite have no maps
over Booleans or bit-vectors. -/
theorem noFin_of_keyTy {T : Ty} {v : Value} (hT : KeyTy cs ss T) (hv : valTy cs ss T v = true) :
    noFin v = true :=
  noFin_of_keyTyInf (KeyTyInf.of_keyTy hT) hv

end NoFin

/-- The canonical first entry of a list of entries, by key-aware normal forms. -/
theorem canonK_head (l : List MapEntry) (d : Value) :
    canonK ((l.head?.map entryVal).getD d) = ((canonKE l).head?.map entryVal).getD (canonK d) := by
  cases l with
  | nil => rfl
  | cons e l => cases e; rfl

/-- The keys of the type of a map over Booleans or bit-vectors. -/
theorem tagKeys_canon {A : Ty} {τ : Value} (h : τ ∈ tagKeys A) : canonK τ = τ ∧ canonD τ = τ ∧
    noFin τ = true := by
  cases A <;> simp only [tagKeys, KeyCount.fpKeys, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at h
  case FPType => obtain ⟨i, -, rfl⟩ := h; simp [canonK, canonD, noFin]
  case RoundingModeType => obtain ⟨m, -, rfl⟩ := h; simp [canonK, canonD, noFin]
  case BooleanType => rcases h with rfl | rfl <;> simp [canonK, canonD, noFin]
  case BVType s w => obtain ⟨i, -, rfl⟩ := h; simp [canonK, canonD, noFin]
  case CharType => obtain ⟨i, -, rfl⟩ := h; simp [canonK, canonD, noFin]

/-- A lookup in key-aware normal forms finds the first entry of the key's class, where the keys
have no maps over Booleans or bit-vectors. -/
theorem lookupC_canonKE {κ : Value} (hκ : noFin κ = true) (d : Value) : ∀ {es : List MapEntry},
    (∀ x ∈ es, noFin (entryKey x) = true) →
    lookupC (canonKE es) (canonK κ) (canonK d) = canonK (lookupK (eqKey κ) es d)
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    rw [lookupK_cons]
    have hk : noFin k = true := h _ List.mem_cons_self
    have ih := lookupC_canonKE hκ d fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [canonK_eq_canonD hκ] at ih ⊢
    simp only [canonKE, lookupC, entryKey, entryVal, eqKey_eq_iff, canonK_eq_canonD hk, ih]
    split <;> rfl

/-- Maps over keys that are not compared key by key, and without maps over Booleans or bit-vectors
in their keys, have the same key-aware normal form exactly when they have the same default and
their lookups find the same values in each class of keys. -/
theorem canonK_map_iff {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = false) (hk' : finTag (erase k') = false)
    (hx : ∀ x ∈ xs, noFin (entryKey x) = true) (hy : ∀ y ∈ ys, noFin (entryKey y) = true) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔ canonK d = canonK e ∧
      ∀ κ, canonK (lookupK κ xs d) = canonK (lookupK κ ys e) := by
  rw [canonK_map_inf hk hk']
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun κ => ?_⟩
    by_cases hcx : clsE κ xs = []
    · by_cases hcy : clsE κ ys = []
      · rw [lookupK_nil hcx, lookupK_nil hcy, hd]
      · obtain ⟨y, hm, rfl⟩ := exists_of_clsE hcy
        have := h (canonK (entryKey y))
        rwa [lookupC_canonKE (hy y hm) d hx, lookupC_canonKE (hy y hm) e hy] at this
    · obtain ⟨x, hm, rfl⟩ := exists_of_clsE hcx
      have := h (canonK (entryKey x))
      rwa [lookupC_canonKE (hx x hm) d hx, lookupC_canonKE (hx x hm) e hy] at this
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun v => ?_⟩
    by_cases hvx : v ∈ (canonKE xs).map entryKey
    · rw [canonKE_keys] at hvx
      obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hvx
      obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hz
      rw [lookupC_canonKE (hx x hm) d hx, lookupC_canonKE (hx x hm) e hy]; exact h _
    · by_cases hvy : v ∈ (canonKE ys).map entryKey
      · rw [canonKE_keys] at hvy
        obtain ⟨_, hz, rfl⟩ := List.mem_map.mp hvy
        obtain ⟨y, hm, rfl⟩ := List.mem_map.mp hz
        rw [lookupC_canonKE (hy y hm) d hx, lookupC_canonKE (hy y hm) e hy]; exact h _
      · rw [lookupC_not_mem hvx, lookupC_not_mem hvy, hd]

/-- Maps over Booleans or bit-vectors have the same key-aware normal form exactly when their
lookups find the same values at each key of the type, where their keys have no maps over Booleans
or bit-vectors. -/
theorem canonK_map_iff_fin {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : finTag (erase k) = true) (he : erase k' = erase k)
    (hx : ∀ x ∈ xs, noFin (entryKey x) = true) (hy : ∀ y ∈ ys, noFin (entryKey y) = true) :
    canonK (.MapV k t xs d) = canonK (.MapV k' t' ys e) ↔
      ∀ τ ∈ tagKeys (erase k), canonK (lookupK (eqKey τ) xs d) = canonK (lookupK (eqKey τ) ys e) := by
  rw [canonK_map_fin hk he]
  refine forall_congr' fun τ => imp_congr_right fun hτ => ?_
  have h := tagKeys_canon hτ
  have e1 := lookupC_canonKE h.2.2 d hx
  have e2 := lookupC_canonKE h.2.2 e hy
  rw [h.1] at e1 e2
  rw [e1, e2]

/-! ## Related values of first-order types -/

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

mutual
/-- At a first-order type, related values have the same key-aware normal form: maps over Booleans or
bit-vectors may differ in their defaults. -/
theorem tr_foK : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → canonK a = canonK b
  | _, _, _, _, .base _, _ => rfl
  | _, _, _, _, .tuple h, hT => by simp only [canonK]; rw [trl_foK h (by simpa only [foTy] using hT)]
  | _, _, _, _, .adt hF h _ _, hT => by simp only [canonK]; rw [trl_foK h (ctorTys_foTys hF hT)]
  | _, _, _, _, .set h _, hT => by simp only [canonK]; rw [tre_foK h (by simpa only [foTy] using hT)]
  | _, _, _, _, .setS hTc hvx hvy h hm _, hT => by
    have hp := tre_foK_zip h (by simpa only [foTy] using hT)
    have hn := keyTy_of_cmpTy hTc
    have ce : ∀ {x y}, valTy (pCs P) (pSs P) _ x = true → valTy (pCs P) (pSs P) _ y = true →
        CE x y → canonK x = canonK y := fun hx hy h => by
      rw [canonK_eq_canonD (noFin_of_keyTy hn hx), canonK_eq_canonD (noFin_of_keyTy hn hy)]; exact h.1
    exact canonK_set_eq.mpr ⟨fun x hx => by
        obtain ⟨y, hy, h | h⟩ := hm.1 x hx
        · exact ⟨y, hy, (hp _ h).symm⟩
        · exact ⟨y, hy, (ce (valAll_iff.mp hvx x hx) (valAll_iff.mp hvy y hy) h).symm⟩,
      fun y hy => by
        obtain ⟨x, hx, h | h⟩ := hm.2 y hy
        · exact ⟨x, hx, hp _ h⟩
        · exact ⟨x, hx, ce (valAll_iff.mp hvx x hx) (valAll_iff.mp hvy y hy) h⟩⟩
  | _, _, _, _, .map h hd _, hT => by
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [canonK]; rw [trm_foK h hT.1 hT.2, tr_foK hd hT.2]
  | _, _, _, _, .refine h, hT => tr_foK h (by simpa only [foTy] using hT)
  | _, _, _, _, .perm _ hKc ha hb h, _ => by
    rw [canonK_eq_canonD (noFin_of_keyTy hKc ha), canonK_eq_canonD (noFin_of_keyTy hKc hb)]; exact h
  | _, _, _, _, .permK _ _ _ _ h, _ => h
  | _, _, _, _, .mapS (K := K) (k := k) (k' := k') (xs := xs) (ys := ys) (d := d) (d' := d') hK hKc hcov h hd hok,
      hT => by
    have hva := tr_valTy (TRi.mapS hK hKc hcov h hd hok)
    have hvb := tr_valTy_r (TRi.mapS hK hKc hcov h hd hok)
    simp only [valTy, Bool.and_eq_true, valMap_iff] at hva hvb
    simp only [foTy, Bool.and_eq_true] at hT
    have hkK : erase k = erase K := by
      have := hok.1.1; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have hkK' : erase k' = erase K := by
      have := hok.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have hx : ∀ x ∈ xs, noFin (entryKey x) = true := fun x hx =>
      noFin_of_keyTy hKc (hva.1.1.1 x hx).1
    have hy : ∀ y ∈ ys, noFin (entryKey y) = true := fun y hy =>
      noFin_of_keyTy hKc (hvb.1.1.1 y hy).1
    have hl : ∀ κ, canonK (lookupK κ xs d) = canonK (lookupK κ ys d') := fun κ => by
      unfold lookupK; exact trc_foK (h κ) hT.1 hT.2 (tr_foK hd hT.2)
    cases hf : finTag (erase k)
    · exact (canonK_map_iff hf (by rw [hkK', ← hkK]; exact hf) hx hy).mpr ⟨tr_foK hd hT.2, hl⟩
    · exact (canonK_map_iff_fin hf (hkK'.trans hkK.symm) hx hy).mpr fun τ _ => hl _
  | _, _, _, _, .bag (hsd := _) _, hT | _, _, _, _, .fo .., hT | _, _, _, _, .comp .., hT | _, _, _, _, .sem .., hT | _, _, _, _, .clo (hsd := _) .., hT | _, _, _, _, .prop (hsd := _) .., hT
  | _, _, _, _, .any, hT => by
    simp [foTy] at hT

theorem trl_foK : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → canonKs xs = canonKs ys
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h t, hT => by
    simp only [foTys, Bool.and_eq_true] at hT
    simp only [canonKs]; rw [tr_foK h hT.1, trl_foK t hT.2]

theorem tre_foK : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → canonKs xs = canonKs ys
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .cons h t, hT => by simp only [canonKs]; rw [tr_foK h hT, tre_foK t hT]

theorem tre_foK_zip : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → ∀ p ∈ xs.zip ys, canonK p.1 = canonK p.2
  | _, _, _, _, .nil, _, _, hp => by simp at hp
  | _, _, _, _, .cons h t, hT, p, hp => by
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact tr_foK h hT
    · exact tre_foK_zip t hT p hp

theorem trm_foK : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true → canonKE xs = canonKE ys
  | _, _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, _, .cons h hv t, hK, hV => by
    simp only [canonKE]; rw [tr_foK h hK, tr_foK hv hV, trm_foK t hK hV]

theorem trc_foK : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) V = true → canonK d = canonK d' →
    canonK ((xs.head?.map entryVal).getD d) = canonK ((ys.head?.map entryVal).getD d')
  | _, _, _, _, _, _, _, .same h, hK, hV, hd => by
    rw [canonK_head, canonK_head, trm_foK h hK hV, hd]
  | _, _, _, _, _, _, _, .left _ _ h, _, hV, _ => tr_foK h hV
  | _, _, _, _, _, _, _, .right _ _ h, _, hV, _ => tr_foK h hV
end

/-- At a first-order type whose maps have keys that the program counts as infinite, related values
are the same for the equality. -/
theorem tr_fo {l : Leaf} {T : Ty} {a b : Value} (h : TRq Ws P l T a b)
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) (hK : FoKeys P T) : canonD a = canonD b := by
  rw [← canonK_eq_canonD (noFin_of_keyTy hK (tr_valTy h)),
    ← canonK_eq_canonD (noFin_of_keyTy hK (tr_valTy_r h))]
  exact tr_foK h hT

end

end Inox.Joined
