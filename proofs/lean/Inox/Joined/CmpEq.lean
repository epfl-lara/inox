module

public import Inox.Joined.FoEq
public import Inox.ContainsFunction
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
# Comparing values that may contain functions

The equality of the semantics is stuck on two closures. At the types of `CmpTy`, it nevertheless
decides whether two values are the same as soon as one of them has no closures in its normal form
(`cfV`), by their normal forms (`value_eq_cmp`), and it says that two values are the same only where
neither has any (`value_eq_cf`). Related values without closures have the same normal form
(`tr_cf`). So sets of values that may contain functions are compared whatever the order of their
elements.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

/-! ## Values without closures in their normal form -/

/-- The normal form of the value has no closures. -/
def cfV (v : Value) : Prop := contains_function (canonD v) = false

theorem cfV_of_canonD {a b : Value} (h : canonD a = canonD b) : cfV a ↔ cfV b := by
  simp only [cfV, h]

theorem cfV_list {xs : List Value} : any_contains_function (canonDs xs) = false ↔ ∀ x ∈ xs, cfV x := by
  rw [any_no_closure_iff, canonDs_eq_map]; simp [cfV]

theorem cfV_tuple {xs : List Value} : cfV (.TupleV xs) ↔ ∀ x ∈ xs, cfV x := by
  simp only [cfV, canonD, contains_function]; exact cfV_list

theorem cfV_adt {c : Id} {t : List Ty} {xs : List Value} : cfV (.ADTV c t xs) ↔ ∀ x ∈ xs, cfV x := by
  simp only [cfV, canonD, contains_function]; exact cfV_list

theorem cfV_set {t : Ty} {xs : List Value} : cfV (.SetV t xs) ↔ ∀ x ∈ xs, cfV x := by
  simp only [cfV, canonD, contains_function]
  rw [any_no_closure_iff, canonDs_eq_map]
  simp [mem_sortV]

theorem not_cfV_closure {ps : List Param} {b : Expr} {env : Env} : ¬ cfV (.ClosureV ps b env) := by
  simp [cfV, canonD, contains_function]

theorem mem_of_firstKeys {e : MapEntry} : ∀ {es : List MapEntry}, e ∈ firstKeys es → e ∈ es
  | [], h => by simp [firstKeys] at h
  | x :: es, h => by
    simp only [firstKeys, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_of_firstKeys (List.mem_filter.mp h).1)

theorem mem_sortE' {es : List MapEntry} {e : MapEntry} : e ∈ sortE es ↔ e ∈ es :=
  (sortE_perm es).mem_iff

mutual
/-- Values without closures have none in their normal form. -/
theorem cfV_of_noClo : ∀ {v : Value}, contains_function v = false → cfV v
  | .TupleV xs, h => by
    simp only [contains_function] at h; simp only [cfV, canonD, contains_function]; exact cfVs_of_noClo h
  | .ADTV c t xs, h => by
    simp only [contains_function] at h; simp only [cfV, canonD, contains_function]; exact cfVs_of_noClo h
  | .SetV t xs, h => by
    simp only [contains_function] at h
    exact cfV_set.mpr (cfV_list.mp (cfVs_of_noClo h))
  | .MapV k t es d, h => by
    simp only [contains_function, Bool.or_eq_false_iff] at h
    have h1 := cfVm_of_noClo h.1
    have h2 := cfV_of_noClo h.2
    simp only [cfV, canonD, contains_function, Bool.or_eq_false_iff]
    refine ⟨any_no_closure_map_iff.mpr fun k v hm => ?_, h2⟩
    exact any_no_closure_map_iff.mp h1 k v
      (mem_of_firstKeys (List.mem_filter.mp (mem_sortE'.mp hm)).1)
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ => by
    simp [cfV, canonD, contains_function]
  | .ClosureV _ _ _, h | .BagV _ _, h | .PropV _ _, h => by simpa only [cfV, canonD] using h

theorem cfVs_of_noClo : ∀ {xs : List Value}, any_contains_function xs = false →
    any_contains_function (canonDs xs) = false
  | [], _ => rfl
  | x :: xs, h => by
    simp only [any_contains_function, Bool.or_eq_false_iff] at h
    simp only [canonDs, any_contains_function, Bool.or_eq_false_iff]
    exact ⟨cfV_of_noClo h.1, cfVs_of_noClo h.2⟩

theorem cfVm_of_noClo : ∀ {es : List MapEntry}, any_contains_function_map es = false →
    any_contains_function_map (canonDE es) = false
  | [], _ => rfl
  | .MapEntry k v :: es, h => by
    simp only [any_contains_function_map, Bool.or_eq_false_iff] at h
    simp only [canonDE, any_contains_function_map, Bool.or_eq_false_iff]
    exact ⟨⟨cfV_of_noClo h.1.1, cfV_of_noClo h.1.2⟩, cfVm_of_noClo h.2⟩
end

/-- A map has no closures in its normal form if the values that its lookups find have none. -/
theorem cfV_map {k t : Ty} {es : List MapEntry} {d : Value} (hk : ∀ e ∈ es, cfV (entryKey e)) :
    cfV (.MapV k t es d) ↔ cfV d ∧ ∀ κ, cfV (lookupK κ es d) := by
  have hn : ((firstKeys (canonDE es)).filter fun e => entryVal e ≠ canonD d) =
      mapNF (canonDE es) (canonD d) := rfl
  have key : ∀ e ∈ es, lookupC (canonDE es) (canonD (entryKey e)) (canonD d) =
      canonD (lookupK (eqKey (entryKey e)) es d) := fun e _ => lookupC_canonDE _ _ _
  simp only [cfV, canonD, contains_function, Bool.or_eq_false_iff, hn, any_no_closure_map_iff,
    mem_sortE', mem_mapNF]
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨hd, fun κ => ?_⟩
    by_cases hx : clsE κ es = []
    · rw [lookupK_nil hx]; exact hd
    · obtain ⟨x, hm, rfl⟩ := exists_of_clsE hx
      rw [← key x hm]
      by_cases hw : lookupC (canonDE es) (canonD (entryKey x)) (canonD d) = canonD d
      · rw [hw]; exact hd
      · exact (h _ _ ⟨rfl, hw⟩).2
  · rintro ⟨hd, h⟩
    refine ⟨fun κ w ⟨hl, hw⟩ => ?_, hd⟩
    have hm : κ ∈ (canonDE es).map entryKey := by
      by_contra hc; exact hw (hl ▸ lookupC_not_mem hc)
    rw [canonDE_keys] at hm
    simp only [List.map_map, List.mem_map, Function.comp] at hm
    obtain ⟨x, hm, rfl⟩ := hm
    exact ⟨hk x hm, by rw [← hl, key x hm]; exact h _⟩

/-! ## Types of comparable values -/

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

theorem mem_foTys {E : List Id} : ∀ {Ts : List Ty}, foTys ss E Ts = true → ∀ T ∈ Ts, foTy ss E T = true
  | [], _, _, h => by cases h
  | U :: Us, h, T, hm => by
    simp only [foTys, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mem_foTys h.2 T hm

/-- What `CmpTy` says of the components of a type gives it for the type. -/
theorem cmpTy_of_step {T : Ty} (h : CmpStep cs ss (CmpTy cs ss) T) : CmpTy cs ss T := by
  have hm : ∀ U, CmpTy cs ss U → U = T ∨ CmpTy cs ss U := fun _ => .inr
  refine ⟨fun U => U = T ∨ CmpTy cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact cmpStep_mono hm h
  · exact cmpStep_mono hm hU.step

theorem cmpTy_set {T : Ty} (h : CmpTy cs ss T) : CmpTy cs ss (.SetType T) :=
  cmpTy_of_step (by simpa only [CmpStep] using h)

theorem cmpTy_map {K V : Ty} (hK : foTy ss (foSorts cs ss) K = true)
    (hKc : KeyTy cs ss (.MapType K .UnitType)) (h : CmpTy cs ss V) :
    CmpTy cs ss (.MapType K V) :=
  cmpTy_of_step (by simpa only [CmpStep] using ⟨hK, hKc, h⟩)

/-- First-order types whose maps have keys of types that the program counts as infinite have
comparable values. -/
theorem cmpTy_of_foK {T : Ty} (h : foTy ss (foSorts cs ss) T = true) (hK : KeyTy cs ss T) :
    CmpTy cs ss T := by
  refine ⟨fun U => foTy ss (foSorts cs ss) U = true ∧ KeyTy cs ss U, ⟨h, hK⟩,
    fun U ⟨hU, hKU⟩ => ?_⟩
  cases U <;> simp only [CmpStep]
  case TupleType Ts =>
    exact fun T hT => ⟨mem_foTys (by simpa only [foTy] using hU) T hT, hKU.tuple T hT⟩
  case SetType U => exact ⟨by simpa only [foTy] using hU, hKU.set⟩
  case MapType K W =>
    simp only [foTy, Bool.and_eq_true] at hU
    exact ⟨hU.1, .map hKU.countless hKU.mapK .unit, hU.2, hKU.mapV⟩
  case ADTType s tps =>
    refine ⟨?_, fun c Fs hF F hm => ⟨mem_foTys (ctorTys_foTys hF hU) F hm, hKU.ctorTys hF F hm⟩⟩
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at hU; exact hU.1.1
  case RefinementType x U p => exact ⟨by simpa only [foTy] using hU, hKU.refine⟩
  all_goals simp [foTy] at hU

/-- First-order types that pass the check `foKeys` have comparable values. -/
theorem cmpTy_of_fo {T : Ty} (h : foTy ss (foSorts cs ss) T = true) (hK : foKeys cs ss T = true) :
    CmpTy cs ss T := cmpTy_of_foK h (keyTy_of_foKeys hK)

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

/-! ## The equality decides comparisons with values without closures -/

section Eq
variable {O : Oracle} {P : Program} {n : Int}

/-- `CmpTy` for the constructors and sorts of the program. -/
abbrev CmpP (P : Program) (T : Ty) : Prop := CmpTy (pCs P) (pSs P) T

theorem sort_equality_none_of_cmp {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hs : sortEq (pSs P) s = false) :
    sort_equality P c = none := by
  cases hf : sort_equality P c with
  | none => rfl
  | some f => rw [sortEq_of_ctorTys hF hf] at hs; cases hs

theorem valTys_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {xs : List Value},
    valTys cs ss Ts xs = true ↔ List.Forall₂ (fun T x => valTy cs ss T x = true) Ts xs
  | [], [] => by simp [valTys]
  | T :: Ts, x :: xs => by simp [valTys, valTys_iff (Ts := Ts) (xs := xs)]
  | [], _ :: _ | _ :: _, [] => by simp [valTys]

/-- Values of two lists of the same types, position by position. -/
theorem forall2_vals {R : Value → Value → Prop} : ∀ {Ts : List Ty} {xs ys : List Value},
    List.Forall₂ (fun T x => valTy (pCs P) (pSs P) T x = true) Ts xs →
    List.Forall₂ (fun T x => valTy (pCs P) (pSs P) T x = true) Ts ys →
    (∀ T ∈ Ts, ∀ x ∈ xs, ∀ y ∈ ys, valTy (pCs P) (pSs P) T x = true →
      valTy (pCs P) (pSs P) T y = true → R x y) → List.Forall₂ R xs ys
  | _, _, _, .nil, .nil, _ => .nil
  | _, _, _, .cons h t, .cons h' t', H =>
    .cons (H _ (.head _) _ (.head _) _ (.head _) h h')
      (forall2_vals t t' fun T hT x hx y hy => H T (.tail _ hT) x (.tail _ hx) y (.tail _ hy))

/-- The value that a lookup finds is of the type of the values, and no larger than the entries. -/
theorem look_ok {V : Ty} {es : List MapEntry} {δ : Value} {s : Nat} (h1 : sizeOf es < s)
    (h2 : sizeOf δ < s) (h3 : ∀ x ∈ es, valTy (pCs P) (pSs P) V (entryVal x) = true)
    (h4 : valTy (pCs P) (pSs P) V δ = true) (κ : Int) :
    sizeOf (lookupK κ es δ) < s ∧ valTy (pCs P) (pSs P) V (lookupK κ es δ) = true := by
  unfold lookupK
  cases h : (clsE κ es).head? with
  | none => exact ⟨h2, h4⟩
  | some x =>
    have hm := (List.mem_filter.mp (List.mem_of_mem_head? h)).1
    have hz := List.sizeOf_lt_of_mem hm
    refine ⟨?_, h3 x hm⟩
    obtain ⟨z1, z2⟩ := x
    simp only [MapEntry.MapEntry.sizeOf_spec] at hz
    simp only [Option.map_some, Option.getD_some, entryVal]; omega

variable (hO : O.SoundRest)
include hO

/-- With first-order keys, the comparison of the entries of maps compares the values of the
classes of the keys. -/
theorem se_of {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeys P K)
    {xs ys : List MapEntry}
    {d e : Value} {m : Int} {B : Int → Bool}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K (entryKey k) = true) →
    (∀ k ∈ ks, O.value_eq P m (lookupK (eqKey (entryKey k)) xs d) (lookupK (eqKey (entryKey k)) ys e) =
      .Ok (B (eqKey (entryKey k)))) →
    O.same_entries P m ks xs d ys e = .Ok (ks.all fun k => B (eqKey (entryKey k)))
  | [], _, _ => by rw [hO.same_entries]; rfl
  | .MapEntry k w :: ks, hk, hv => by
    have hk0 := hk _ List.mem_cons_self
    simp only [entryKey] at hk0
    have hv0 := hv _ List.mem_cons_self
    simp only [entryKey, lookupK] at hv0
    rw [hO.same_entries]; dsimp only
    rw [map_get_fo hO hK hKc hk0 hx, map_get_fo hO hK hKc hk0 hy]; dsimp only
    rw [hv0]; dsimp only
    rw [se_of hK hKc hx hy (fun z hz => hk z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))]
    simp [List.all_cons, entryKey]

theorem ve_cmp_step {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s → CmpP P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 → CmpP P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb, hc => by
    rw [valTy_refine] at ha hb
    exact ve_cmp_step IH U a b hs hT.step ha hb hc
  | .IntegerType, a, b, _, _, ha, hb, _ | .BooleanType, a, b, _, _, ha, hb, _
  | .UnitType, a, b, _, _, ha, hb, _ | .CharType, a, b, _, _, ha, hb, _
  | .RealType, a, b, _, _, ha, hb, _ | .StringType, a, b, _, _, ha, hb, _
  | .BVType _ _, a, b, _, _, ha, hb, _ | .FPType _ _, a, b, _, _, ha, hb, _
  | .RoundingModeType, a, b, _, _, ha, hb, _ | .TypeParameter _, a, b, _, _, ha, hb, _ => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonD]
  | .FunctionType _ _, a, b, _, _, ha, hb, hc => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | .TupleType Ts, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i ys
    replace hT := hT.step
    simp only [CmpStep] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [cfV_tuple, cfV_tuple] at hc
    rw [hO.value_eq]; dsimp only
    rw [values_eq_c hO (forall2_vals (P := P) (valTys_iff.mp ha) (valTys_iff.mp hb)
      fun T hm x hx y hy hvx hvy => IH T x y
        (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
        (hT T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
    simp [canonD]
  | .ADTType sn tps, a, b, hs, hT, ha, hb, hc => by
    replace hT := hT.step
    simp only [CmpStep] at hT
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    rw [cfV_adt, cfV_adt] at hc
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_cmp hF hT.1]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_c hO (forall2_vals (P := P) (valTys_iff.mp ha.2) (valTys_iff.mp hb.2)
            fun T hm x hx y hy hvx hvy => IH T x y
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              (hT.2 _ _ hF T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
          simp [canonD]
        · rw [dite_eq_right hcd]; simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    replace hT := hT.step
    simp only [CmpStep] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    rw [cfV_set, cfV_set] at hc
    exact value_eq_set_c hO fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      have hc := hc.imp (fun h => h x hx) (fun h => h y hy)
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx) hc.symm,
        IH U x y (by omega) hT (ha x hx) (hb y hy) hc⟩
  | .MapType K V, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    have hkK : erase k = erase K := by
      have h := ha.1.2; simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    replace ha := ha.1.1
    replace hb := hb.1.1
    replace hT := hT.step
    simp only [CmpStep] at hT
    obtain ⟨hKf, hKu, hT2⟩ := hT
    have hKc : FoKeys P K := FoKeys.mapK hKu
    have hk : keysInf P k = true := by
      rw [keysInf_erase hkK]; exact keysInf_countless (FoKeys.countless hKu)
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have kx := fun x hx => (ha.1 x hx).1
    have ky := fun y hy => (hb.1 y hy).1
    rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hKf (kx x hx)),
      cfV_map fun y hy => cfV_of_noClo (fo_no_closure hKf (ky y hy))] at hc
    have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) (by omega) (by omega) (fun x hx => (ha.1 x hx).2) ha.2
    have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) (by omega) (by omega) (fun x hx => (hb.1 x hx).2) hb.2
    have hB : ∀ κ, O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) =
        .Ok (decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e))) := fun κ =>
      IH V _ _ (max_lt (lx κ).1 (ly κ).1) hT2 (lx κ).2 (ly κ).2
        (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))
    rw [hO.value_eq]; dsimp only
    rw [IH V d e (by omega) hT2 ha.2 hb.2 (hc.imp And.left And.left)]
    dsimp only
    have hse := fun (ks : List MapEntry) hk =>
      se_of hO hKf hKc (B := fun κ => decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e)))
        kx ky (ks := ks) hk fun k _ => hB _
    rw [hse xs kx, hse ys ky]
    dsimp only
    have hiff := canonD_map_eq (k := k) (t := t) (k' := k') (t' := t') (xs := xs) (ys := ys)
      (d := d) (e := e)
    simp only [lookupC_canonDE] at hiff
    by_cases hd : canonD d = canonD e
    · rw [dite_eq_left (decide_eq_true hd)]
      by_cases h1 : (xs.all fun k => decide (canonD (lookupK (eqKey (entryKey k)) xs d) =
          canonD (lookupK (eqKey (entryKey k)) ys e))) = true
      · rw [dite_eq_left h1]
        congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, hiff]
        simp only [List.all_eq_true, decide_eq_true_eq] at h1 ⊢
        exact ⟨fun h => ⟨hd, h1, fun y hy => (h y hy).symm⟩, fun h y hy => (h.2.2 y hy).symm⟩
      · rw [dite_eq_right h1]
        congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
        simp only [List.all_eq_true, decide_eq_true_eq] at h1
        exact fun h => h1 h.2.1
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd), keys_cover_keysInf hk]
      simp only [Bool.false_eq_true, dite_false]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
      exact fun h => hd h.1
  | .BagType _, _, _, _, hT, _, _, _ | .PropType, _, _, _, hT, _, _, _
  | .PiType _ _, _, _, _, hT, _, _, _ | .SigmaType _ _, _, _, _, hT, _, _, _ => by
    have := hT.step; simp [CmpStep] at this

/-- At the types of `CmpTy`, the semantics compares two values by their normal forms if one of them
has no closures in its. -/
theorem value_eq_cmp {T : Ty} {a b : Value} (hT : CmpP P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (hc : cfV a ∨ cfV b) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s → CmpP P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb hc
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_cmp_step hO ih

end Eq

/-! ## `CmpTyInf` and all-types map comparisons with closure-containing values -/

section TyInf
variable {cs : List Constructor} {ss : List ADTSort}

/-- `CmpStep` generalized from `KeyTy` to `KeyTyInf` (allowing infinite ADTs like `List` and
`Option Int` as map keys alongside `countless` types). -/
def CmpStepInf (cs : List Constructor) (ss : List ADTSort) (S : Ty → Prop) : Ty → Prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .FunctionType _ _ => True
  | .TupleType Ts => ∀ T ∈ Ts, S T
  | .SetType T => S T
  | .MapType K V => foTy ss (foSorts cs ss) K = true ∧ KeyTyInf cs ss (.MapType K .UnitType) ∧ S V
  | .ADTType s tps => sortEq ss s = false ∧ ∀ c Fs, ctorTys cs ss s tps c = some Fs → ∀ F ∈ erase_all Fs, S F
  | .RefinementType _ T _ => S T
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => False

def CmpTyInf (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Prop :=
  ∃ S : Ty → Prop, S T ∧ ∀ U, S U → CmpStepInf cs ss S U

theorem cmpStepInf_mono {S S' : Ty → Prop} (h : ∀ T, S T → S' T) : ∀ {T : Ty},
    CmpStepInf cs ss S T → CmpStepInf cs ss S' T := by
  intro T hT
  cases T <;> simp only [CmpStepInf] at hT ⊢
  case TupleType Ts => exact fun U hU => h _ (hT U hU)
  case SetType U => exact h _ hT
  case MapType K W => exact ⟨hT.1, hT.2.1, h _ hT.2.2⟩
  case ADTType s tps => exact ⟨hT.1, fun c Fs hF F hm => h _ (hT.2 c Fs hF F hm)⟩
  case RefinementType x U p => exact h _ hT

theorem CmpTyInf.step {T : Ty} : CmpTyInf cs ss T → CmpStepInf cs ss (CmpTyInf cs ss) T :=
  fun ⟨S, hT, hS⟩ => cmpStepInf_mono (fun _ hU => ⟨S, hU, hS⟩) (hS T hT)

theorem cmpTyInf_of_step {T : Ty} (h : CmpStepInf cs ss (CmpTyInf cs ss) T) : CmpTyInf cs ss T := by
  have hm : ∀ U, CmpTyInf cs ss U → U = T ∨ CmpTyInf cs ss U := fun _ => .inr
  refine ⟨fun U => U = T ∨ CmpTyInf cs ss U, .inl rfl, fun U hU => ?_⟩
  rcases hU with rfl | hU
  · exact cmpStepInf_mono hm h
  · exact cmpStepInf_mono hm hU.step

theorem cmpTyInf_of_cmpTy {T : Ty} (h : CmpTy cs ss T) : CmpTyInf cs ss T := by
  refine ⟨CmpTy cs ss, h, fun U hU => ?_⟩
  have hs := hU.step
  cases U <;> simp only [CmpStep] at hs <;> simp only [CmpStepInf]
  case MapType K W => exact ⟨hs.1, KeyTyInf.of_keyTy hs.2.1, hs.2.2⟩
  all_goals exact hs

theorem cmpTyInf_set {T : Ty} (h : CmpTyInf cs ss T) : CmpTyInf cs ss (.SetType T) :=
  cmpTyInf_of_step (by simpa only [CmpStepInf] using h)

theorem cmpTyInf_map {K V : Ty} (hK : foTy ss (foSorts cs ss) K = true)
    (hKc : KeyTyInf cs ss (.MapType K .UnitType)) (h : CmpTyInf cs ss V) :
    CmpTyInf cs ss (.MapType K V) :=
  cmpTyInf_of_step (by simpa only [CmpStepInf] using ⟨hK, hKc, h⟩)

theorem cmpTyInf_of_foK {T : Ty} (h : foTy ss (foSorts cs ss) T = true) (hK : KeyTyInf cs ss T) :
    CmpTyInf cs ss T := by
  refine ⟨fun U => foTy ss (foSorts cs ss) U = true ∧ KeyTyInf cs ss U, ⟨h, hK⟩,
    fun U ⟨hU, hKU⟩ => ?_⟩
  cases U <;> simp only [CmpStepInf]
  case TupleType Ts =>
    exact fun T hT => ⟨mem_foTys (by simpa only [foTy] using hU) T hT, hKU.tuple T hT⟩
  case SetType U => exact ⟨by simpa only [foTy] using hU, hKU.set⟩
  case MapType K W =>
    simp only [foTy, Bool.and_eq_true] at hU
    exact ⟨hU.1, .map hKU.keysInf hKU.mapK .unit, hU.2, hKU.mapV⟩
  case ADTType s tps =>
    refine ⟨?_, fun c Fs hF F hm => ⟨mem_foTys (ctorTys_foTys hF hU) F hm, hKU.ctorTys hF F hm⟩⟩
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true'] at hU; exact hU.1.1
  case RefinementType x U p => exact ⟨by simpa only [foTy] using hU, hKU.refine⟩
  all_goals simp [foTy] at hU

theorem cmpTyInf_of_fo {T : Ty} (h : foTy ss (foSorts cs ss) T = true)
    (hK : foKeysInf cs ss T = true) : CmpTyInf cs ss T :=
  cmpTyInf_of_foK h (keyTyInf_of_foKeysInf hK)

theorem keyTyInf_of_cmpTyInf {T : Ty} (h : CmpTyInf cs ss T) : KeyTyInf cs ss T := by
  refine KeyTyInf.coind (fun U => CmpTyInf cs ss U ∨ KeyTyInf cs ss U) (fun U hU => ?_) (.inl h)
  rcases hU with hU | hU
  · have hs := hU.step
    cases U <;> simp only [CmpStepInf] at hs <;> simp only [KeyStepInf]
    case TupleType Ts => exact fun T hm => .inl (hs T hm)
    case SetType T => exact .inl hs
    case MapType K W => exact ⟨hs.2.1.keysInf, .inr hs.2.1.mapK, .inl hs.2.2⟩
    case ADTType s tps => exact fun c Fs hF F hm => .inl (hs.2 c Fs hF F hm)
    case RefinementType x T p => exact .inl hs
  · exact keyStepInf_mono (fun _ => .inr) hU.step

end TyInf

section EqInf
variable {O : Oracle} {P : Program} {n : Int}

/-- `CmpTyInf` for the constructors and sorts of the program `P`. -/
abbrev CmpPInf (P : Program) (T : Ty) : Prop := CmpTyInf (pCs P) (pSs P) T

variable (hO : O.SoundRest)
include hO

theorem map_get_fo_keysInf {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeysInf P K) {k d : Value} (hk : valTy (pCs P) (pSs P) K k = true) :
    ∀ {es : List MapEntry}, (∀ x ∈ es, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    O.map_get P n es k d = .Ok (((clsE (eqKey k) es).head?.map entryVal).getD d)
  | [], _ => by rw [hO.map_get]; rfl
  | .MapEntry x v :: es, hx => by
    have hx0 := hx _ List.mem_cons_self
    simp only [entryKey] at hx0
    rw [hO.map_get]; dsimp only
    rw [value_eq_canonD_keysInf hO hK hKc hx0 hk, clsE_cons]
    dsimp only
    by_cases h : canonD x = canonD k
    · rw [dite_eq_left (decide_eq_true h),
        ite_eq_left (show eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from
          eqKey_eq_iff.mpr h)]
      rfl
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using h),
        ite_eq_right (show ¬eqKey (entryKey (MapEntry.MapEntry x v)) = eqKey k from
          fun h' => h (eqKey_eq_iff.mp h'))]
      exact map_get_fo_keysInf hK hKc hk fun z hz => hx z (List.mem_cons_of_mem _ hz)

theorem se_of_keysInf {K : Ty} (hK : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true)
    (hKc : FoKeysInf P K) {xs ys : List MapEntry} {d e : Value} {m : Int} {B : Int → Bool}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true)
    (hy : ∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true) : ∀ {ks : List MapEntry},
    (∀ k ∈ ks, valTy (pCs P) (pSs P) K (entryKey k) = true) →
    (∀ k ∈ ks, O.value_eq P m (lookupK (eqKey (entryKey k)) xs d)
      (lookupK (eqKey (entryKey k)) ys e) = .Ok (B (eqKey (entryKey k)))) →
    O.same_entries P m ks xs d ys e = .Ok (ks.all fun k => B (eqKey (entryKey k)))
  | [], _, _ => by rw [hO.same_entries]; rfl
  | .MapEntry k w :: ks, hk, hv => by
    have hk0 := hk _ List.mem_cons_self
    simp only [entryKey] at hk0
    have hv0 := hv _ List.mem_cons_self
    simp only [entryKey, lookupK] at hv0
    rw [hO.same_entries]; dsimp only
    rw [map_get_fo_keysInf hO hK hKc hk0 hx, map_get_fo_keysInf hO hK hKc hk0 hy]; dsimp only
    rw [hv0]; dsimp only
    rw [se_of_keysInf hK hKc hx hy (fun z hz => hk z (List.mem_cons_of_mem _ hz))
      (fun z hz => hv z (List.mem_cons_of_mem _ hz))]
    simp [List.all_cons, entryKey]

theorem ve_cmp_step_keysInf {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s → CmpPInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 → CmpPInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b))
  | .RefinementType _ U _, a, b, hs, hT, ha, hb, hc => by
    rw [valTy_refine] at ha hb
    exact ve_cmp_step_keysInf IH U a b hs hT.step ha hb hc
  | .IntegerType, a, b, _, _, ha, hb, _ | .BooleanType, a, b, _, _, ha, hb, _
  | .UnitType, a, b, _, _, ha, hb, _ | .CharType, a, b, _, _, ha, hb, _
  | .RealType, a, b, _, _, ha, hb, _ | .StringType, a, b, _, _, ha, hb, _
  | .BVType _ _, a, b, _, _, ha, hb, _ | .FPType _ _, a, b, _, _, ha, hb, _
  | .RoundingModeType, a, b, _, _, ha, hb, _ | .TypeParameter _, a, b, _, _, ha, hb, _ => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq]; simp [canonD]
  | .FunctionType _ _, a, b, _, _, ha, hb, hc => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | .TupleType Ts, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i ys
    replace hT := hT.step
    simp only [CmpStepInf] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [cfV_tuple, cfV_tuple] at hc
    rw [hO.value_eq]; dsimp only
    rw [values_eq_c hO (forall2_vals (P := P) (valTys_iff.mp ha) (valTys_iff.mp hb)
      fun T hm x hx y hy hvx hvy => IH T x y
        (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
        (hT T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
    simp [canonD]
  | .ADTType sn tps, a, b, hs, hT, ha, hb, hc => by
    replace hT := hT.step
    simp only [CmpStepInf] at hT
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    rw [cfV_adt, cfV_adt] at hc
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq]; dsimp only
        rw [sort_equality_none_of_cmp hF hT.1]; dsimp only
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl]
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [values_eq_c hO (forall2_vals (P := P) (valTys_iff.mp ha.2) (valTys_iff.mp hb.2)
            fun T hm x hx y hy hvx hvy => IH T x y
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              (hT.2 _ _ hF T hm) hvx hvy (hc.imp (fun h => h x hx) (fun h => h y hy)))]
          simp [canonD]
        · rw [dite_eq_right hcd]; simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    replace hT := hT.step
    simp only [CmpStepInf] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    rw [cfV_set, cfV_set] at hc
    exact value_eq_set_c hO fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      have hc := hc.imp (fun h => h x hx) (fun h => h y hy)
      exact ⟨IH U y x (by omega) hT (hb y hy) (ha x hx) hc.symm,
        IH U x y (by omega) hT (ha x hx) (hb y hy) hc⟩
  | .MapType K V, a, b, hs, hT, ha, hb, hc => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    replace hT := hT.step
    simp only [CmpStepInf] at hT
    obtain ⟨hKf, hKu, hT2⟩ := hT
    have hKc : FoKeysInf P K := FoKeysInf.mapK hKu
    have hk : keysInf P k = true := FoKeysInf.keysInf hKu ha.1.2
    replace ha := ha.1.1
    replace hb := hb.1.1
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have kx := fun x hx => (ha.1 x hx).1
    have ky := fun y hy => (hb.1 y hy).1
    rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hKf (kx x hx)),
      cfV_map fun y hy => cfV_of_noClo (fo_no_closure hKf (ky y hy))] at hc
    have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) (by omega) (by omega)
      (fun x hx => (ha.1 x hx).2) ha.2
    have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) (by omega) (by omega)
      (fun x hx => (hb.1 x hx).2) hb.2
    have hB : ∀ κ, O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) =
        .Ok (decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e))) := fun κ =>
      IH V _ _ (max_lt (lx κ).1 (ly κ).1) hT2 (lx κ).2 (ly κ).2
        (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))
    rw [hO.value_eq]; dsimp only
    rw [IH V d e (by omega) hT2 ha.2 hb.2 (hc.imp And.left And.left)]
    dsimp only
    have hse := fun (ks : List MapEntry) hk =>
      se_of_keysInf hO hKf hKc
        (B := fun κ => decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e)))
        kx ky (ks := ks) hk fun k _ => hB _
    rw [hse xs kx, hse ys ky]
    dsimp only
    have hiff := canonD_map_eq (k := k) (t := t) (k' := k') (t' := t') (xs := xs) (ys := ys)
      (d := d) (e := e)
    simp only [lookupC_canonDE] at hiff
    by_cases hd : canonD d = canonD e
    · rw [dite_eq_left (decide_eq_true hd)]
      by_cases h1 : (xs.all fun k => decide (canonD (lookupK (eqKey (entryKey k)) xs d) =
          canonD (lookupK (eqKey (entryKey k)) ys e))) = true
      · rw [dite_eq_left h1]
        congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq, hiff]
        simp only [List.all_eq_true, decide_eq_true_eq] at h1 ⊢
        exact ⟨fun h => ⟨hd, h1, fun y hy => (h y hy).symm⟩, fun h y hy => (h.2.2 y hy).symm⟩
      · rw [dite_eq_right h1]
        congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
        simp only [List.all_eq_true, decide_eq_true_eq] at h1
        exact fun h => h1 h.2.1
    · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd), keys_cover_keysInf hk]
      simp only [Bool.false_eq_true, dite_false]
      congr 1; rw [eq_comm, decide_eq_false_iff_not, hiff]
      exact fun h => hd h.1
  | .BagType _, _, _, _, hT, _, _, _ | .PropType, _, _, _, hT, _, _, _
  | .PiType _ _, _, _, _, hT, _, _, _ | .SigmaType _ _, _, _, _, hT, _, _, _ => by
    have := hT.step; simp [CmpStepInf] at this

/-- At the types of `CmpTyInf` (including maps over infinite ADTs such as `List`), the semantics
compares two values by their normal forms if one has no closures in its normal form. -/
theorem value_eq_cmp_keysInf {T : Ty} {a b : Value} (hT : CmpPInf P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (hc : cfV a ∨ cfV b) :
    O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s → CmpPInf P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → (cfV a ∨ cfV b) →
      O.value_eq P n a b = .Ok (decide (canonD a = canonD b)) from
    h _ T a b (Nat.lt_succ_self _) hT ha hb hc
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_cmp_step_keysInf hO ih

/-- At any map type with first-order `FoKeysInf` keys (finite OR infinite!) and `CmpPInf` values
(which may contain closures), where one map has no closures in its normal form, `O.value_eq`
agrees with `mapEqC`. -/
theorem value_eq_cmp_map_all {K V k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hKf : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysInf P K)
    (hT2 : CmpPInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true)
    (hc : cfV (.MapV k t xs d) ∨ cfV (.MapV k' t' ys e)) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEqC P k xs d ys e)) := by
  simp only [valTy, Bool.and_eq_true] at ha hb
  replace ha := ha.1.1
  replace hb := hb.1.1
  rw [valMap_iff] at ha hb
  have kx := fun x hx => (ha.1 x hx).1
  have ky := fun y hy => (hb.1 y hy).1
  rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hKf (kx x hx)),
    cfV_map fun y hy => cfV_of_noClo (fo_no_closure hKf (ky y hy))] at hc
  let s := max (sizeOf (Value.MapV k t xs d)) (sizeOf (Value.MapV k' t' ys e))
  have hsx : sizeOf xs < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have hsy : sizeOf ys < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have hsd : sizeOf d < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have hse_sz : sizeOf e < s := by
    simp only [s, Value.MapV.sizeOf_spec]; omega
  have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) hsx hsd
    (fun x hx => (ha.1 x hx).2) ha.2
  have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) hsy hse_sz
    (fun x hx => (hb.1 x hx).2) hb.2
  have hB : ∀ κ, O.value_eq P n (lookupK κ xs d) (lookupK κ ys e) =
      .Ok (decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e))) := fun κ =>
    value_eq_cmp_keysInf hO hT2 (lx κ).2 (ly κ).2 (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))
  have hse := fun (ks : List MapEntry) hk =>
    se_of_keysInf hO hKf hKc
      (B := fun κ => decide (canonD (lookupK κ xs d) = canonD (lookupK κ ys e)))
      kx ky (ks := ks) hk fun k _ => hB _
  have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, O.value_eq P n (entryKey x) (entryKey y) =
      .Ok (decide (canonD (entryKey x) = canonD (entryKey y))) := fun x hx y hy =>
    value_eq_canonD_keysInf hO hKf hKc
      ((List.mem_append.mp hx).elim (kx x) (ky x)) ((List.mem_append.mp hy).elim (kx y) (ky y))
  have hEntries : ∀ (hdef : canonD d = canonD e ∨ keysCoverC P k xs ys = true),
      (match O.same_entries P n xs xs d ys e with
       | .Ok l => if _ : l = true then O.same_entries P n ys xs d ys e else .Ok false
       | .Stuck => .Stuck
       | .OutOfFuel => .OutOfFuel) =
        .Ok (decide (mapEqC P k xs d ys e)) := by
    intro hdef
    rw [hse xs kx, hse ys ky]; dsimp only
    by_cases h1 : (xs.all fun k => decide (canonD (lookupK (eqKey (entryKey k)) xs d) =
        canonD (lookupK (eqKey (entryKey k)) ys e))) = true
    · rw [dite_eq_left h1]
      congr 1; rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp only [mapEqC, mapEntriesEqC, lookupC_canonDE, List.all_eq_true, decide_eq_true_eq] at h1 ⊢
      exact ⟨fun h2 => ⟨hdef, h1, fun y hy => (h2 y hy).symm⟩, fun h y hy => (h.2.2 y hy).symm⟩
    · rw [dite_eq_right h1]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      simp only [mapEqC, mapEntriesEqC, lookupC_canonDE, List.all_eq_true, decide_eq_true_eq] at h1 ⊢
      exact fun h => h1 h.2.1
  rw [hO.value_eq]; dsimp only
  rw [value_eq_cmp_keysInf hO hT2 ha.2 hb.2 (hc.imp And.left And.left)]; dsimp only
  by_cases hd : canonD d = canonD e
  · rw [dite_eq_left (decide_eq_true hd)]
    exact hEntries (.inl hd)
  · rw [dite_eq_right (by simpa only [decide_eq_true_eq] using hd)]
    rw [keys_cover_c hO hks]; dsimp only
    by_cases hcov : keysCoverC P k xs ys = true
    · rw [dite_eq_left hcov]
      exact hEntries (.inr hcov)
    · rw [dite_eq_right hcov]
      congr 1; rw [eq_comm, decide_eq_false_iff_not]
      exact fun h => h.1.elim hd hcov

theorem value_eq_cmp_map_cover {K V k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = true)
    (hKf : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysInf P K)
    (hT2 : CmpPInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true)
    (hc : cfV (.MapV k t xs d) ∨ cfV (.MapV k' t' ys e)) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (mapEntriesEqC d e xs ys)) := by
  rw [value_eq_cmp_map_all hO hKf hKc hT2 ha hb hc,
    decide_eq_decide.mpr (mapEqC_iff_entries_of_cover hcov)]

theorem value_eq_cmp_map_uncovered {K V k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hcov : keysCoverC P k xs ys = false)
    (hKf : foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true) (hKc : FoKeysInf P K)
    (hT2 : CmpPInf P V)
    (ha : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true)
    (hb : valTy (pCs P) (pSs P) (.MapType K V) (.MapV k' t' ys e) = true)
    (hc : cfV (.MapV k t xs d) ∨ cfV (.MapV k' t' ys e)) :
    O.value_eq P n (.MapV k t xs d) (.MapV k' t' ys e) =
      .Ok (decide (canonD (.MapV k t xs d) = canonD (.MapV k' t' ys e))) := by
  rw [value_eq_cmp_map_all hO hKf hKc hT2 ha hb hc,
    decide_eq_decide.mpr (mapEqC_iff_canonD_of_uncovered hcov)]

end EqInf

end Inox.Joined
