/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NfTy
public import Inox.Joined.TypedEval
public import Inox.Joined.EqFree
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
# Types whose values hold no functions

The values of the types of `nfTy`, with the sorts that `nfSorts` computes, hold no functions with all sorts
(`ofTy_nf`), and with those that have no equality of their own, the values are also compared as they
are, whatever the functions of the program (`eqFree_of_nf`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified

section
variable {E : List Id}

theorem nfTys_all : ∀ {Ts : List Ty}, nfTys E Ts = true ↔ ∀ T ∈ Ts, nfTy E T = true
  | [] => by simp [nfTys]
  | T :: Ts => by simp [nfTys, nfTys_all (Ts := Ts)]

mutual
theorem nfTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → nfTy E u = true) :
    ∀ T, nfTy E T = true → nfTy E (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [nfTy] at h; simp only [Inox.Local.tsubst, nfTy]; exact nfTys_tsubsts hσ Ts h
  | .SetType T, h | .BagType T, h => by
    simp only [nfTy] at h; simp only [Inox.Local.tsubst, nfTy]; exact nfTy_tsubst hσ T h
  | .MapType K W, h => by
    simp only [nfTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, nfTy, Bool.and_eq_true]
    exact ⟨nfTy_tsubst hσ K h.1, nfTy_tsubst hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [nfTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, nfTy, Bool.and_eq_true]
    exact ⟨h.1, nfTys_tsubsts hσ tps h.2⟩
  | .RefinementType _ _ _, h | .SigmaType _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by simp [nfTy] at h
theorem nfTys_tsubsts {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → nfTy E u = true) :
    ∀ Ts, nfTys E Ts = true → nfTys E (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [nfTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, nfTys, Bool.and_eq_true]
    exact ⟨nfTy_tsubst hσ T h.1, nfTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem nfTy_erase : ∀ {T : Ty}, nfTy E T = true → nfTy E (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [nfTy, erase] at h ⊢; exact nfTys_erase h
  | .SetType T, h | .BagType T, h | .RefinementType _ T _, h => by
    simp only [nfTy, erase] at h ⊢; exact nfTy_erase h
  | .MapType K W, h => by
    simp only [nfTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨nfTy_erase h.1, nfTy_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [nfTy, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, nfTys_erase h.2⟩
  | .SigmaType ps T, h => by
    simp only [nfTy, Bool.and_eq_true] at h
    simp only [erase, nfTy]
    exact nfTysP_erase h.1 (nfTy_erase h.2)
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by simp [nfTy] at h
theorem nfTys_erase : ∀ {Ts : List Ty}, nfTys E Ts = true → nfTys E (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [nfTys, Bool.and_eq_true] at h
    simp only [nfTys, erase_all, Bool.and_eq_true]
    exact ⟨nfTy_erase h.1, nfTys_erase h.2⟩
theorem nfTysP_erase : ∀ {ps : List Param} {U : Ty}, nfTysP E ps = true → nfTy E U = true →
    nfTys E (append_types (erase_params ps) [U]) = true
  | [], _, _, hU => by simp only [erase_params, append_types, nfTys, hU, Bool.and_self]
  | .Param _ T :: ps, _, h, hU => by
    simp only [nfTysP, Bool.and_eq_true] at h
    simp only [erase_params, append_types, nfTys, Bool.and_eq_true]
    exact ⟨nfTy_erase h.1, nfTysP_erase h.2 hU⟩
end

mutual
theorem nfTy_substTy {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → nfTy E u = true) :
    ∀ T, nfTy E T = true → nfTy E (substTy σ T) = true
  | .TypeParameter x, _ => by
    simp only [substTy]
    cases h : σ.lookup x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by simp only [nfTy] at h; simp only [substTy, nfTy]; exact nfTys_substTys hσ Ts h
  | .SetType T, h | .BagType T, h | .RefinementType _ T _, h => by
    simp only [nfTy] at h; simp only [substTy, nfTy]; exact nfTy_substTy hσ T h
  | .MapType K W, h => by
    simp only [nfTy, Bool.and_eq_true] at h
    simp only [substTy, nfTy, Bool.and_eq_true]
    exact ⟨nfTy_substTy hσ K h.1, nfTy_substTy hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [nfTy, Bool.and_eq_true] at h
    simp only [substTy, nfTy, Bool.and_eq_true]
    exact ⟨h.1, nfTys_substTys hσ tps h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .SigmaType ps T, h => by
    simp only [nfTy, Bool.and_eq_true] at h
    simp only [substTy, nfTy, Bool.and_eq_true]
    exact ⟨nfTysP_substPs hσ ps h.1, nfTy_substTy hσ T h.2⟩
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h => by simp [nfTy] at h
theorem nfTys_substTys {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → nfTy E u = true) :
    ∀ Ts, nfTys E Ts = true → nfTys E (substTys σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [nfTys, Bool.and_eq_true] at h
    simp only [substTys, nfTys, Bool.and_eq_true]
    exact ⟨nfTy_substTy hσ T h.1, nfTys_substTys hσ Ts h.2⟩
theorem nfTysP_substPs {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → nfTy E u = true) :
    ∀ ps, nfTysP E ps = true → nfTysP E (substPs σ ps) = true
  | [], _ => rfl
  | .Param _ T :: ps, h => by
    simp only [nfTysP, Bool.and_eq_true] at h
    simp only [substPs, nfTysP, Bool.and_eq_true]
    exact ⟨nfTy_substTy hσ T h.1, nfTysP_substPs hσ ps h.2⟩
end

theorem nfTys_substParams {σ : List (Id × Ty)} (hσ : ∀ x u, σ.lookup x = some u → nfTy E u = true) :
    ∀ fs : List Param, nfTys E (param_types fs) = true → nfTys E (param_types (substParams σ fs)) = true
  | [], _ => rfl
  | .Param _ T :: fs, h => by
    simp only [param_types, nfTys, Bool.and_eq_true] at h
    simp only [substParams, param_types, nfTys, Bool.and_eq_true]
    exact ⟨nfTy_substTy hσ T h.1, nfTys_substParams hσ fs h.2⟩

theorem lookup_zip_nfTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    nfTys E tps = true → (tparams.zip tps).lookup x = some u → nfTy E u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [nfTys, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_nfTy ht.2 h

mutual
/-- A type that mentions no type parameters is of `nfTy` at any type arguments, if it is. -/
theorem nfTy_dsubst (σ : Id → Option Ty) : ∀ {T : Ty}, nfTy E T = true →
    Inox.TypeSubst.dsubst Inox.TypeSubst.unitS T = T → nfTy E (Inox.TypeSubst.dsubst σ T) = true
  | .TypeParameter _, _, h => by simp [Inox.TypeSubst.dsubst, Inox.TypeSubst.unitS] at h
  | .TupleType Ts, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.TupleType.injEq, nfTy] at h hT ⊢
    exact nfTys_dsubsts σ hT h
  | .SetType T, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SetType.injEq, nfTy] at h hT ⊢
    exact nfTy_dsubst σ hT h
  | .BagType T, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.BagType.injEq, nfTy] at h hT ⊢
    exact nfTy_dsubst σ hT h
  | .MapType K W, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.MapType.injEq, nfTy, Bool.and_eq_true] at h hT ⊢
    exact ⟨nfTy_dsubst σ hT.1 h.1, nfTy_dsubst σ hT.2 h.2⟩
  | .ADTType s Ts, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.ADTType.injEq, true_and, nfTy, Bool.and_eq_true] at h hT ⊢
    exact ⟨hT.1, nfTys_dsubsts σ hT.2 h⟩
  | .RefinementType _ T _, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.RefinementType.injEq, true_and, nfTy] at h hT ⊢
    exact nfTy_dsubst σ hT h.1
  | .SigmaType ps T, hT, h => by
    simp only [Inox.TypeSubst.dsubst, Ty.SigmaType.injEq, nfTy, Bool.and_eq_true] at h hT ⊢
    exact ⟨nfTysP_psubst σ hT.1 h.1, nfTy_dsubst σ hT.2 h.2⟩
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => by
    simp only [Inox.TypeSubst.dsubst, nfTy]
  | .FunctionType _ _, hT, _ | .PiType _ _, hT, _ | .PropType, hT, _ => by simp [nfTy] at hT
theorem nfTys_dsubsts (σ : Id → Option Ty) : ∀ {Ts : List Ty}, nfTys E Ts = true →
    Inox.TypeSubst.dsubsts Inox.TypeSubst.unitS Ts = Ts → nfTys E (Inox.TypeSubst.dsubsts σ Ts) = true
  | [], _, _ => by simp only [Inox.TypeSubst.dsubsts, nfTys]
  | T :: Ts, hT, h => by
    simp only [Inox.TypeSubst.dsubsts, List.cons.injEq, nfTys, Bool.and_eq_true] at h hT ⊢
    exact ⟨nfTy_dsubst σ hT.1 h.1, nfTys_dsubsts σ hT.2 h.2⟩
theorem nfTysP_psubst (σ : Id → Option Ty) : ∀ {ps : List Param}, nfTysP E ps = true →
    Inox.TypeSubst.psubst Inox.TypeSubst.unitS ps = ps → nfTysP E (Inox.TypeSubst.psubst σ ps) = true
  | [], _, _ => by simp only [Inox.TypeSubst.psubst, nfTysP]
  | .Param _ T :: ps, hT, h => by
    simp only [Inox.TypeSubst.psubst, List.cons.injEq, Param.Param.injEq, true_and, nfTysP, Bool.and_eq_true] at h hT ⊢
    exact ⟨nfTy_dsubst σ hT.1 h.1, nfTysP_psubst σ hT.2 h.2⟩
end
end

/-! ## Their values -/

section
variable {q : Id → Bool} {cs : List Constructor} {ss : List ADTSort}

/-- The fields of a constructor of a data type of `nfTy` are of such types. -/
theorem ctorTys_nf {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : nfTy (nfSorts q cs ss) (.ADTType s tps) = true) : nfTys (nfSorts q cs ss) (erase_all Fs) = true := by
  simp only [nfTy, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨hs, ht⟩ := hT
  have hf := nfSorts_nf hs
  simp only [sortNf, Bool.and_eq_true] at hf
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have := List.all_eq_true.mp hf.2 _ (lookup_ctor_mem' hk)
      simp only [hss, bne_self_eq_false, Bool.false_or] at this
      refine nfTys_erase (nfTys_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      exact nfTy_tsubst (fun x u h => lookup_zip_nfTy ht h) _ (nfTy_erase (nfTys_all.1 this U hU))
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

mutual
/-- The values of types of `nfTy` hold no functions. -/
theorem ofTy_nf : ∀ {T : Ty} {v : Value}, OfTy cs ss T v → nfTy (nfSorts q cs ss) T = true →
    contains_function v = false
  | _, _, .int _, _ | _, _, .bool _, _ | _, _, .real _, _ | _, _, .bv _, _ | _, _, .char _, _
  | _, _, .unit, _ | _, _, .fp _ _ _, _ | _, _, .rm _, _ | _, _, .str _, _ | _, _, .tparam _ _, _ => rfl
  | _, _, .refine h, hT => ofTy_nf h (by simpa only [nfTy] using hT)
  | _, _, .fn, hT | _, _, .pi, hT | _, _, .prop, hT => by simp [nfTy] at hT
  | _, _, .sigma h, hT => by
    simp only [nfTy, Bool.and_eq_true] at hT
    simp only [contains_function]
    refine ofTys_nf h ?_
    have e : ∀ {ps : List Param} {U : Ty}, nfTysP (nfSorts q cs ss) ps = true → nfTy (nfSorts q cs ss) U = true →
        nfTys (nfSorts q cs ss) (param_types (ps ++ [.Param "" U])) = true := fun {ps U} h hU => by
      induction ps with
      | nil => simp only [List.nil_append, param_types, nfTys, hU, Bool.and_self]
      | cons p ps ih =>
        obtain ⟨x, T⟩ := p
        simp only [nfTysP, Bool.and_eq_true] at h
        simp only [List.cons_append, param_types, nfTys, h.1, ih h.2, Bool.and_self]
    exact e hT.1 hT.2
  | _, _, .bag (xs := xs) h, hT => by
    simp only [nfTy] at hT
    simp only [contains_function]
    have e : ∀ ys : List BagEntry, (∀ x k, BagEntry.BagEntry x k ∈ ys → contains_function x = false) →
        any_contains_function_bag ys = false := fun ys => by
      induction ys with
      | nil => intro _; simp only [any_contains_function_bag]
      | cons y ys ih =>
        obtain ⟨x, k⟩ := y
        intro h
        simp only [any_contains_function_bag, h x k List.mem_cons_self,
          ih fun x k hm => h x k (List.mem_cons_of_mem _ hm), Bool.or_self]
    exact e xs fun x k hm => ofTy_nf (h x k hm) hT
  | _, _, .tuple h, hT => by
    simp only [nfTy] at hT
    simp only [contains_function]
    refine ofTys_nf h ?_
    have e : ∀ Ts : List Ty, param_types (Ts.map (Param.Param "")) = Ts := fun Ts => by
      induction Ts with
      | nil => rfl
      | cons T Ts ih => simp only [List.map_cons, param_types, ih]
    rw [e]; exact hT
  | _, _, .set h _ _, hT => by
    simp only [nfTy] at hT
    simp only [contains_function]
    exact any_no_closure_iff.mpr fun x hx => ofTy_nf (h x hx) hT
  | _, _, .map hk hw hd _ _ _, hT => by
    simp only [nfTy, Bool.and_eq_true] at hT
    simp only [contains_function, Bool.or_eq_false_iff]
    exact ⟨any_no_closure_map_iff.mpr fun k w hm => ⟨ofTy_nf (hk k w hm) hT.1,
      ofTy_nf (hw k w hm) hT.2⟩, ofTy_nf hd hT.2⟩
  | _, _, .adt (tps := tps) (fs := fs) (tparams := tparams) hc _ _ hvs _, hT => by
    simp only [nfTy, Bool.and_eq_true, decide_eq_true_eq] at hT
    have hf := nfSorts_nf hT.1
    simp only [sortNf, Bool.and_eq_true] at hf
    have hf := List.all_eq_true.mp hf.2 _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or] at hf
    simp only [contains_function]
    exact ofTys_nf hvs (nfTys_substParams (fun x u h => lookup_zip_nfTy hT.2 h) fs hf)
theorem ofTys_nf : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
    nfTys (nfSorts q cs ss) (param_types fs) = true → any_contains_function vs = false
  | _, _, .nil, _ => rfl
  | _, _, .cons h hr, hT => by
    simp only [param_types, nfTys, Bool.and_eq_true] at hT
    simp only [any_contains_function, ofTy_nf h hT.1, ofTys_nf hr hT.2, Bool.or_false]
end
end

/-- The sorts without an equality of their own of `nfSorts`. -/
abbrev plainNf (cs : List Constructor) (ss : List ADTSort) : List Id := nfSorts (fun s => !sortEq ss s) cs ss

section
variable {A : Ask} {P : Program}

/-- The values of types of `nfTy` whose sorts have no equality of their own are compared as they are. -/
theorem eqFree_of_nf : ∀ (n : Nat) {T : Ty} {v : Value}, sizeOf v < n →
    nfTy (plainNf (pCs P) (pSs P)) T = true → TCVA A P T v → eqFree P v = true
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, v, hn, hT, hv => by
    have each : ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < n) →
        nfTys (plainNf (pCs P) (pSs P)) Ts = true → TCVLA A P Ts xs → eqFrees P xs = true := by
      intro Ts xs hs hT h
      induction xs generalizing Ts with
      | nil => rfl
      | cons x xs ih =>
        cases h with
        | cons h t =>
          simp only [nfTys, Bool.and_eq_true] at hT
          simp only [eqFrees, Bool.and_eq_true]
          exact ⟨eqFree_of_nf n (hs x List.mem_cons_self) hT.1 h,
            ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) hT.2 t⟩
    cases hv with
    | base h => cases T <;> cases v <;> simp_all [baseV, eqFree]
    | refine h => exact eqFree_of_nf (n + 1) hn (by simpa only [nfTy] using hT) h
    | clo => simp [nfTy] at hT
    | prop => simp [nfTy] at hT
    | tuple h =>
      simp only [nfTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hn
      simp only [eqFree]
      exact each (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h
    | @adt _ _ c _ _ _ hF h _ _ =>
      simp only [Value.ADTV.sizeOf_spec] at hn
      have hs := hT
      simp only [nfTy, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hq := nfSorts_nf hs.1
      simp only [sortNf, Bool.and_eq_true, Bool.not_eq_true'] at hq
      have hn' : sort_equality P c = none := by
        cases hf : sort_equality P c with
        | none => rfl
        | some f => have := sortEq_of_ctorTys hF hf; simp [hq.1] at this
      simp only [eqFree, hn', Option.isNone_none, Bool.true_and]
      exact each (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (ctorTys_nf hF hT) h
    | @set T t xs h hok hA =>
      simp only [nfTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hn
      simp only [eqFree]
      obtain ⟨_, _, e, hx, -⟩ := tcv_set (A := A) (P := P) (.set h hok)
      cases e
      exact eqFrees_iff.mpr fun x hm => eqFree_of_nf n (by have := List.sizeOf_lt_of_mem hm; omega) hT (hx x hm)
    | @bag T t xs h ht hA =>
      simp only [nfTy] at hT
      simp only [Value.BagV.sizeOf_spec] at hn
      simp only [eqFree]
      obtain ⟨_, _, e, hx, -⟩ := tcva_bag (A := A) (P := P) (.bag h ht)
      cases e
      refine eqFreeBag_iff.mpr fun x k hm => eqFree_of_nf n ?_ hT (hx x k hm)
      have := List.sizeOf_lt_of_mem hm
      simp only [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    | @map K V k t xs d h hd hok hA =>
      simp only [nfTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hn
      simp only [eqFree, Bool.and_eq_true]
      obtain ⟨_, _, _, _, e, hx, -⟩ := tcv_map (A := A) (P := P) (.map h hd hok)
      cases e
      refine ⟨eqFreeM_iff.mpr fun a b hm => ?_, eqFree_of_nf n (by omega) hT.2 hd⟩
      have hz := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at hz
      exact ⟨eqFree_of_nf n (by omega) hT.1 (hx a b hm).1, eqFree_of_nf n (by omega) hT.2 (hx a b hm).2⟩

end

end Inox.Joined
