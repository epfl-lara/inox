/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameData
public import Inox.ErasedCheck
import all Inox.Semantics

@[expose] public section

/-!
# The types of results that equal arguments determine

A type-checked closure takes arguments that are the same to results that are (`same_results_mix`) where its results are
of types of `congTy`, of bags of first-order values, or of data, tuples, maps and functions whose values, fields and
results are of these (`outcomeTy`). Parameters are of `congTy`: functions tell apart bags that list their entries in other
orders.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Encoded

mutual
/-- The types of results of `outcomeTy`, given the sorts `X` whose fields are of such types. -/
def outTy (cs : List Constructor) (ss : List ADTSort) (X : List Id) : Ty → Bool
  | .FunctionType Ts U => Ts.all (fun T => fcTy ss (fcSorts cs ss) (fun _ => true) T &&
      knTy cs ss (fcSorts cs ss) (tcvSorts cs ss) T) && outTy cs ss X U
  | .TupleType Ts => outTys cs ss X Ts
  | .BagType K => foTy ss (foSorts cs ss) K && foKeys cs ss K
  | .MapType K V => foTy ss (foSorts cs ss) (.MapType K V) && foKeys cs ss (.MapType K V) ||
      keyTy K && foKeys cs ss (.MapType K V) && outTy cs ss X V
  | .ADTType s tps => foTy ss (foSorts cs ss) (.ADTType s tps) && foKeys cs ss (.ADTType s tps) ||
      X.contains s && sortAr ss s tps.length && erasedBs tps && outTys cs ss X tps
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T
/-- `outTy` of each type. -/
def outTys (cs : List Constructor) (ss : List ADTSort) (X : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => outTy cs ss X T && outTys cs ss X Ts
end

mutual
/-- The types of fields that are of `outTy` at type arguments for the parameters `ps` that are. -/
def outF (cs : List Constructor) (ss : List ADTSort) (X ps : List Id) : Ty → Bool
  | .TypeParameter x => ps.contains x
  | .TupleType Ts => outFs cs ss X ps Ts
  | .ADTType s tps => X.contains s && sortAr ss s tps.length && outFs cs ss X ps tps ||
      Inox.Local.tpFree (.ADTType s tps) && erasedB (.ADTType s tps) && outTy cs ss X (.ADTType s tps)
  | T => Inox.Local.tpFree T && erasedB T && outTy cs ss X T
/-- `outF` of each type. -/
def outFs (cs : List Constructor) (ss : List ADTSort) (X ps : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => outF cs ss X ps T && outFs cs ss X ps Ts
end

/-- The sort `s` has no equality of its own, and fields of `outF`. -/
def outSort (cs : List Constructor) (ss : List ADTSort) (X : List Id) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ ps _ none) => cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (outF cs ss X ps)
  | _ => false

/-- The sorts of `outSort`, given these. -/
def outSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  keepAll (outSort cs ss) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)

/-- The types of results that equal arguments determine. -/
def outcomeTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool := outTy cs ss (outSorts cs ss) T

section
variable {cs : List Constructor} {ss : List ADTSort} {X : List Id}

theorem outTys_iff : ∀ {Ts : List Ty}, outTys cs ss X Ts = true ↔ ∀ T ∈ Ts, outTy cs ss X T = true
  | [] => by simp [outTys]
  | T :: Ts => by simp [outTys, outTys_iff (Ts := Ts)]

theorem outFs_iff {ps : List Id} : ∀ {Ts : List Ty}, outFs cs ss X ps Ts = true ↔ ∀ T ∈ Ts, outF cs ss X ps T = true
  | [] => by simp [outFs]
  | T :: Ts => by simp [outFs, outFs_iff (Ts := Ts)]

theorem mem_erasedBs {Ts : List Ty} (h : ∀ T ∈ Ts, erasedB T = true) : erasedBs Ts = true := erasedBs_iff.2 h

mutual
theorem outF_erasedB {ps : List Id} : ∀ (F : Ty), outF cs ss X ps F = true → erasedB F = true
  | .TypeParameter _, _ => by simp [erasedB]
  | .TupleType Ts, h => by
    simp only [outF] at h
    simp only [erasedB, outFs_erasedB Ts h]
  | .ADTType s tps, h => by
    simp only [outF, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · simp only [erasedB, outFs_erasedB tps h.2]
    · exact h.1.2
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [outF, Bool.and_eq_true] at h
    exact h.1.2
theorem outFs_erasedB {ps : List Id} : ∀ (Fs : List Ty), outFs cs ss X ps Fs = true → erasedBs Fs = true
  | [], _ => by simp [erasedBs]
  | F :: Fs, h => by
    simp only [outFs, Bool.and_eq_true] at h
    simp only [erasedBs, outF_erasedB F h.1, outFs_erasedB Fs h.2, Bool.and_self]
end

mutual
theorem outF_dsubst {σ : Id → Option Ty} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ U, σ x = some U ∧ outTy cs ss X U = true ∧ erasedB U = true) : ∀ (F : Ty),
    outF cs ss X ps F = true → outTy cs ss X (Inox.TypeSubst.dsubst σ F) = true ∧
      erasedB (Inox.TypeSubst.dsubst σ F) = true
  | .TypeParameter x, h => by
    obtain ⟨U, h1, h2⟩ := hσ x (List.contains_iff_mem.1 (by simpa only [outF] using h))
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  | .TupleType Ts, h => by
    simp only [outF] at h
    have := outFs_dsubst hσ Ts h
    simpa only [Inox.TypeSubst.dsubst, outTy, erasedB] using this
  | .ADTType s tps, h => by
    simp only [outF, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · have := outFs_dsubst hσ tps h.2
      simp only [Inox.TypeSubst.dsubst, outTy, erasedB, dsubsts_length, h.1.1, h.1.2, this.1, this.2, Bool.and_self,
        Bool.or_true, and_self]
    · rw [dsubst_tpFree _ h.1.1 h.1.2]
      exact ⟨h.2, h.1.2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [outF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact ⟨h.2, h.1.2⟩
theorem outFs_dsubst {σ : Id → Option Ty} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ U, σ x = some U ∧ outTy cs ss X U = true ∧ erasedB U = true) : ∀ (Fs : List Ty),
    outFs cs ss X ps Fs = true → outTys cs ss X (Inox.TypeSubst.dsubsts σ Fs) = true ∧
      erasedBs (Inox.TypeSubst.dsubsts σ Fs) = true
  | [], _ => by simp [Inox.TypeSubst.dsubsts, outTys, erasedBs]
  | F :: Fs, h => by
    simp only [outFs, Bool.and_eq_true] at h
    have h1 := outF_dsubst hσ F h.1
    have h2 := outFs_dsubst hσ Fs h.2
    simp only [Inox.TypeSubst.dsubsts, outTys, erasedBs, h1.1, h1.2, h2.1, h2.2, Bool.and_self, and_self]
end

theorem outSorts_ok {s : Id} (hs : s ∈ outSorts cs ss) : outSort cs ss (outSorts cs ss) s = true := by
  unfold outSorts at hs ⊢
  exact keepAll_all _ _ _ hs

theorem outSorts_ctor {s : Id} (hs : s ∈ outSorts cs ss) {c c0 : Id} {fs : List Param}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 ps inv, lookup_sort ss s = .Ok (.Sort s0 ps inv none) ∧
      ∀ F ∈ param_types fs, outF cs ss (outSorts cs ss) ps F = true := by
  have h := outSorts_ok hs
  unfold outSort at h
  split at h
  · next s0 ps inv hl =>
    have hF := List.all_eq_true.1 h _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    exact ⟨s0, ps, inv, hl, hF⟩
  · cases h

/-- The fields of data of `outSorts` at type arguments of `outcomeTy` are of `outcomeTy`. -/
theorem outcomeTy_fields {s c : Id} {tps Fs : List Ty} (hs : s ∈ outSorts cs ss) (he : erasedBs tps = true)
    (h : outTys cs ss (outSorts cs ss) tps = true) (hF : ctorTys cs ss s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, outcomeTy cs ss F = true := by
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i c0 s' fs s0 tparams inv eq hc hl
    split at hF'
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, har⟩ := hcond
      obtain ⟨s1, tparams1, _, hl1, hkf⟩ := outSorts_ctor hs hc
      rw [hl] at hl1
      cases hl1
      obtain ⟨Fs', hFs', -, heq⟩ := erased_fields_of he hc hl har
        fun F hm => outF_erasedB F (hkf F hm)
      rw [hF] at hFs'
      cases hFs'
      rw [heq]
      intro F hm
      obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
      refine (outF_dsubst (ps := tparams) (fun x hx => ?_) F0 (hkf F0 hm0)).1
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      obtain ⟨U, hU, e⟩ := knLookup_zip_some har hx
      exact ⟨U, e, outTys_iff.1 h U hU, erasedBs_iff.1 he U hU⟩
    · cases hF'
  · cases hF'

theorem outSorts_noEq {s : Id} (hs : s ∈ outSorts cs ss) : sortEq ss s = false := by
  have h := outSorts_ok hs
  unfold outSort at h
  split at h
  · next hl => simp [sortEq, hl]
  · cases h

end

/-- **Equal arguments determine results of the types of `outcomeTy`**. -/
theorem sameTy_of_outcomeTy {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {T : Ty} (h : outcomeTy (pCs P) (pSs P) T = true) :
    SameTyW True False (.admitted O P) (O.withAnswers qa) P T := by
  refine ⟨fun T => outcomeTy (pCs P) (pSs P) T = true, h, fun T h => ?_⟩
  unfold outcomeTy at h ⊢
  cases T with
  | FunctionType Ts U =>
    simp only [outTy, Bool.and_eq_true, List.all_eq_true] at h
    exact .fn (argsTold_with hO hTW hqa (fun T hT => kn_open hO hTW T (h.1 T hT).2) fun T hT v =>
      has_type_fc hO hTW _ T v [] (Nat.lt_succ_self _) (h.1 T hT).1) h.2
  | TupleType Ts =>
    simp only [outTy] at h
    exact .tuple (outTys_iff.1 h)
  | BagType K =>
    simp only [outTy, Bool.and_eq_true] at h
    exact .bag trivial h.1 (FoKeys.of_foKeys h.2)
  | MapType K V =>
    simp only [outTy, Bool.or_eq_true, Bool.and_eq_true] at h
    by_cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V) = true
    · exact .fo hf (FoKeys.of_foKeys (h.elim And.right fun h => h.1.2))
    · rcases h with h | ⟨⟨hK, hk⟩, h⟩
      · exact absurd h.1 hf
      have hF : FoTy P K := by cases K <;> simp_all [keyTy, FoTy, foTy]
      have hfk : FoKeys P (.MapType K V) := FoKeys.of_foKeys hk
      exact .map hF hfk (.inl trivial) hf
        (fun _ _ _ _ hA hx κ => cls_of_distinct hO.toSoundRest hF (FoKeys.mapK hfk) hx hA.choose_spec κ) h
  | ADTType s tps =>
    simp only [outTy, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hs, -⟩, he⟩, h⟩
    · exact .fo h.1 (FoKeys.of_foKeys h.2)
    · have hs := List.contains_iff_mem.1 hs
      exact .adt (outSorts_noEq hs) fun c Fs hF => outcomeTy_fields hs he h hF
  | _ =>
    simp only [outTy, Bool.and_eq_true] at h
    exact .fo h.1 (FoKeys.of_foKeys h.2)

end Inox.Joined
