/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CmpSet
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
# Values of comparable types hold no functions

The values of a type of `compTy`, whose components and fields are at no type of functions, hold no
function values (`comp_no_closure`). The typed relation of such values keeps the results of
comparisons (`Joined/LamTROracle.lean`), which it doesn't for values that hold functions, since
related sets may list these in another order.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

section CompTy
variable {E : List Id}

mutual
theorem compTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → compTy E u = true) :
    ∀ T, compTy E T = true → compTy E (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [compTy] at h; simp only [Inox.Local.tsubst, compTy]; exact compTys_tsubsts hσ Ts h
  | .SetType T, h | .BagType T, h => by
    simp only [compTy] at h; simp only [Inox.Local.tsubst, compTy]; exact compTy_tsubst hσ T h
  | .MapType K W, h => by
    simp only [compTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, compTy, Bool.and_eq_true]
    exact ⟨compTy_tsubst hσ K h.1, compTy_tsubst hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [compTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, compTy, Bool.and_eq_true]
    exact ⟨h.1, compTys_tsubsts hσ tps h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .RefinementType _ _ _, h | .FunctionType _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [compTy] at h

theorem compTys_tsubsts {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → compTy E u = true) :
    ∀ Ts, compTys E Ts = true → compTys E (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [compTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, compTys, Bool.and_eq_true]
    exact ⟨compTy_tsubst hσ T h.1, compTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem compTy_erase : ∀ {T : Ty}, compTy E T = true → compTy E (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [compTy, erase] at h ⊢; exact compTys_erase h
  | .SetType T, h | .BagType T, h => by simp only [compTy, erase] at h ⊢; exact compTy_erase h
  | .MapType K W, h => by
    simp only [compTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨compTy_erase h.1, compTy_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [compTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, compTys_erase h.2⟩
  | .RefinementType _ _ _, h | .FunctionType _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [compTy] at h
theorem compTys_erase : ∀ {Ts : List Ty}, compTys E Ts = true → compTys E (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [compTys, Bool.and_eq_true] at h
    simp only [compTys, erase_all, Bool.and_eq_true]
    exact ⟨compTy_erase h.1, compTys_erase h.2⟩
end

theorem compTys_all : ∀ {Ts : List Ty}, compTys E Ts = true ↔ ∀ T ∈ Ts, compTy E T = true
  | [] => by simp [compTys]
  | T :: Ts => by simp [compTys, compTys_all (Ts := Ts)]

theorem compTys_of_mem : ∀ {Ts : List Ty}, compTys E (erase_all Ts) = true → ∀ {T : Ty}, T ∈ Ts →
    compTy E (erase T) = true
  | [], _, _, h => by cases h
  | T :: Ts, h, U, hU => by
    simp only [erase_all, compTys, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hU with rfl | hU
    · exact h.1
    · exact compTys_of_mem h.2 hU

theorem lookup_zip_compTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    compTys E tps = true → (tparams.zip tps).lookup x = some u → compTy E u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [compTys, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_compTy ht.2 h

end CompTy

section NoClosure
variable {cs : List Constructor} {ss : List ADTSort}

/-- The fields of a constructor of a comparable data type are of comparable types. -/
theorem ctorTys_compTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys cs ss s tps c = some Fs)
    (hT : compTy (compSorts cs ss) (.ADTType s tps) = true) :
    compTys (compSorts cs ss) (erase_all Fs) = true := by
  simp only [compTy, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨hs, ht⟩ := hT
  have hf := compSorts_fields cs ss s hs
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      have := List.all_eq_true.mp hf _ (lookup_ctor_mem' hk)
      simp only [hss.1, bne_self_eq_false, Bool.false_or] at this
      refine compTys_erase (compTys_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      exact compTy_tsubst (fun x u h => lookup_zip_compTy ht h) _
        (compTys_of_mem this hU)
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

theorem valBag_iff {T : Ty} : ∀ {xs : List BagEntry}, valBag cs ss T xs = true ↔
    ∀ x k, BagEntry.BagEntry x k ∈ xs → valTy cs ss T x = true
  | [] => by simp [valBag]
  | .BagEntry x k :: xs => by
    simp only [valBag, Bool.and_eq_true, valBag_iff (xs := xs), List.mem_cons, BagEntry.BagEntry.injEq]
    exact ⟨fun h y j hm => hm.elim (fun e => e.1 ▸ h.1) (h.2 y j),
      fun h => ⟨h x k (.inl ⟨rfl, rfl⟩), fun y j hm => h y j (.inr hm)⟩⟩

theorem any_no_closure_bag_iff : ∀ {xs : List BagEntry}, any_contains_function_bag xs = false ↔
    ∀ x k, BagEntry.BagEntry x k ∈ xs → contains_function x = false
  | [] => by simp [any_contains_function_bag]
  | .BagEntry x k :: xs => by
    simp only [any_contains_function_bag, Bool.or_eq_false_iff, any_no_closure_bag_iff (xs := xs),
      List.mem_cons, BagEntry.BagEntry.injEq]
    exact ⟨fun h y j hm => hm.elim (fun e => e.1 ▸ h.1) (h.2 y j),
      fun h => ⟨h x k (.inl ⟨rfl, rfl⟩), fun y j hm => h y j (.inr hm)⟩⟩

theorem comp_any_no_closure {s : Nat}
    (IH : ∀ T v, sizeOf v < s → compTy (compSorts cs ss) T = true → valTy cs ss T v = true →
      contains_function v = false) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      compTys (compSorts cs ss) Ts = true → valTys cs ss Ts xs = true → any_contains_function xs = false
  | [], [], _, _, _ => rfl
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [compTys, valTys, Bool.and_eq_true] at hT hv
    simp only [any_contains_function, Bool.or_eq_false_iff]
    exact ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      comp_any_no_closure IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem comp_no_closure_step {s : Nat}
    (IH : ∀ T v, sizeOf v < s → compTy (compSorts cs ss) T = true → valTy cs ss T v = true →
      contains_function v = false) :
    ∀ T v, sizeOf v < s + 1 → compTy (compSorts cs ss) T = true → valTy cs ss T v = true →
      contains_function v = false
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    simp only [compTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    simp only [contains_function]
    exact comp_any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [contains_function]
      simp only [Bool.and_eq_true] at hv
      exact comp_any_no_closure IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (ctorTys_compTys hF hT) hv.2
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [compTy] at hT
    simp only [Value.SetV.sizeOf_spec] at hs
    simp only [contains_function]
    exact any_no_closure_iff.mpr fun x hx => IH U x
      (by have := List.sizeOf_lt_of_mem hx; omega) hT (valAll_iff.mp hv.1 x hx)
  | .BagType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    simp only [compTy] at hT
    simp only [Value.BagV.sizeOf_spec] at hs
    simp only [contains_function]
    refine any_no_closure_bag_iff.mpr fun x k hx => IH U x ?_ hT (valBag_iff.mp hv x k hx)
    have := List.sizeOf_lt_of_mem hx
    simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
  | .MapType K W, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [compTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec] at hs
    simp only [contains_function, Bool.or_eq_false_iff]
    obtain ⟨⟨⟨h1, h3⟩, -⟩, -⟩ := hv
    refine ⟨any_no_closure_map_iff.mpr fun a b hm => ?_, IH W _ (by omega) hT.2 h3⟩
    have hz := List.sizeOf_lt_of_mem hm
    simp only [MapEntry.MapEntry.sizeOf_spec] at hz
    have h2 := valMap_iff.mp h1 _ hm
    simp only [entryKey, entryVal] at h2
    exact ⟨IH K a (by omega) hT.1 h2.1, IH W b (by omega) hT.2 h2.2⟩
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv | .PropType, v, _, _, hv => by
    cases v <;> simp_all [valTy, baseV, contains_function]
  | .RefinementType _ _ _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [compTy] at hT

/-- Values of comparable types hold no function values. -/
theorem comp_no_closure {T : Ty} {v : Value} (hT : compTy (compSorts cs ss) T = true)
    (hv : valTy cs ss T v = true) : contains_function v = false := by
  suffices h : ∀ s T v, sizeOf v < s → compTy (compSorts cs ss) T = true →
      valTy cs ss T v = true → contains_function v = false from h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact comp_no_closure_step ih

end NoClosure

end Inox.Joined
