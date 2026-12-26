/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.RightNorm
public import Inox.Joined.Read
import all Inox.Semantics

@[expose] public section

/-!
# The key types of the maps of the arguments of the query

`vk_nrm` replaces the value that an input is lowered to by `nrm` of a value of its normal form,
which needs the maps of that value to have the key types of the kinds (`KeysK`): the normal form
doesn't keep the types of keys. Here the values of Logos of a type of the query, of the datatypes
`D`, have them where the type and the kind pass `keysOkB`: at maps of a kind of a known stored type
of keys that is `countless`, keys of a `countless` type, and at kinds that don't tell the stored types
of keys of the maps inside (datatypes, constructors and any value), only maps of `countless` types of
keys (`keysCT`), in the fields of datatypes too (`keysCDatas`). What else holds a map of a finite type
of keys is refused.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge

set_option linter.unusedSectionVars false

variable [FunTyping]

/-- The datatypes of `D` whose values hold maps of `countless` types of keys only. -/
def keysCDatas (D : List Data) : List Id := filterFix (keysCData D) (D.length + 1) (D.map (·.name))

theorem keysCDatas_all (D : List Data) : (keysCDatas D).all (keysCData D (keysCDatas D)) = true :=
  filterFix_all (by simp)

mutual
/-- The maps of the values of the type `T` have the key types of the kind `k` (`KeysK`): `countless`
lowered keys where the kind stores keys of a `countless` type, and only maps of `countless` types of
keys where the kind doesn't tell their stored types. -/
def keysOkB (S : List Id) : LK → Ty → Bool
  | .mmap A0 _ k w, .MapType A B =>
    A0.all (fun T => !countless T || countless A) && keysOkB S k A && keysOkB S w B
  | .tuple ks, .TupleType Ts => keysOkBs S ks Ts
  | .mset _ e, .SetType E => keysOkB S e E
  | .data _, T | .tupd _ _, T | .any, T => keysCT S T
  | _, _ => true
/-- `keysOkB` of each kind and type. -/
def keysOkBs (S : List Id) : List LK → List Ty → Bool
  | k :: ks, T :: Ts => keysOkB S k T && keysOkBs S ks Ts
  | _, _ => true
end

section Values
variable {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (keysCData D S) = true)
include hD hS

mutual
/-- The values of `keysCT` types have maps of `countless` types of keys only. -/
theorem allKeysC_of_hasV : ∀ (v : Value) (T : Ty), keysCT S T = true → HasV D v T → AllKeysC v
  | .TupleV vs, T, hT, h => by
    cases T <;> simp only [HasV] at h
    simp only [keysCT] at hT
    simp only [AllKeysC]; exact allKeysCl_of_hasVs vs _ hT h.2
  | .ADTV c tps vs, T, hT, h => by
    cases T with
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [HasV] at h
      | nil =>
      simp only [HasV] at h
      obtain ⟨-, d, i, fs, hc, hd, hvs⟩ := h
      simp only [keysCT, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [keysCData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        simp only [AllKeysC]
        refine allKeysCl_of_hasVs vs _ (keysCTs_iff.mpr fun T hT => ?_) hvs
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
        exact hfs f hf
      · cases hp
    | _ => simp [HasV] at h
  | .SetV _ xs, T, hT, h => by
    cases T <;> simp only [HasV] at h
    simp only [keysCT] at hT
    simp only [AllKeysC]; exact allKeysCl_of_hasVall xs _ hT h.2.2
  | .MapV A' _ es d, T, hT, h => by
    cases T <;> simp only [HasV] at h
    simp only [keysCT, Bool.and_eq_true] at hT
    simp only [AllKeysC]
    refine ⟨by rw [h.1]; exact hT.1.1, allKeysCE_of_hasEs es _ _ hT.1.2 hT.2 h.2.2.2.2.2.2,
      allKeysC_of_hasV d _ hT.2 h.2.2.2.2.2.1⟩
  | .IntV _, _, _, _ | .BoolV _, _, _, _ | .UnitV, _, _, _ | .CharV _, _, _, _
  | .RealV _ _, _, _, _ | .StringV _, _, _, _ | .BVV _ _ _, _, _, _ | .FPV _ _ _, _, _, _
  | .RoundingModeV _, _, _, _ | .GenericV _ _, _, _, _ | .ClosureV _ _ _, _, _, _
  | .BagV _ _, _, _, _ | .PropV _ _, _, _, _ => by simp only [AllKeysC]
theorem allKeysCl_of_hasVs : ∀ (vs : List Value) (Ts : List Ty), keysCTs S Ts = true →
    HasVs D vs Ts → AllKeysCl vs
  | [], _, _, _ => trivial
  | _ :: _, [], _, h => by simp [HasVs] at h
  | v :: vs, T :: Ts, hT, h => by
    simp only [keysCTs, Bool.and_eq_true] at hT
    simp only [HasVs] at h
    exact ⟨allKeysC_of_hasV v T hT.1 h.1, allKeysCl_of_hasVs vs Ts hT.2 h.2⟩
theorem allKeysCl_of_hasVall : ∀ (vs : List Value) (T : Ty), keysCT S T = true →
    HasVall D vs T → AllKeysCl vs
  | [], _, _, _ => trivial
  | v :: vs, T, hT, h => by
    simp only [HasVall] at h
    exact ⟨allKeysC_of_hasV v T hT h.1, allKeysCl_of_hasVall vs T hT h.2⟩
theorem allKeysCE_of_hasEs : ∀ (es : List MapEntry) (A B : Ty), keysCT S A = true →
    keysCT S B = true → HasEs D es A B → AllKeysCE es
  | [], _, _, _, _, _ => trivial
  | .MapEntry a b :: es, A, B, hA, hB, h => by
    simp only [HasEs] at h
    exact ⟨allKeysC_of_hasV a A hA h.1, allKeysC_of_hasV b B hB h.2.1,
      allKeysCE_of_hasEs es A B hA hB h.2.2⟩
end

mutual
/-- **The values of a type of the query have the key types of a kind that `keysOkB` accepts.** -/
theorem keysK_of_hasV {K : CMap} : ∀ (k : LK) (v : Value) (T : Ty), keysOkB S k T = true →
    HasV D v T → KeysK K k v
  | k, v, T, hT, h => by
    cases k
    case data s =>
      exact keysK_allKeysC _ v (allKeysC_of_hasV hD hS v T (by simpa only [keysOkB] using hT) h)
    case tupd s ks =>
      exact keysK_allKeysC _ v (allKeysC_of_hasV hD hS v T (by simpa only [keysOkB] using hT) h)
    case any =>
      exact keysK_allKeysC _ v (allKeysC_of_hasV hD hS v T (by simpa only [keysOkB] using hT) h)
    case mmap A0 B0 k w =>
      cases v
      case MapV A' B' es d =>
        cases T <;> simp only [HasV] at h
        rename_i A B
        simp only [keysOkB, Bool.and_eq_true, Option.all_eq_true] at hT
        simp only [KeysK]
        refine ⟨fun T0 hT0 => ?_, keysKE_of_hasEs k w es A B hT.1.2 hT.2 h.2.2.2.2.2.2,
          keysK_of_hasV w d B hT.2 h.2.2.2.2.2.1⟩
        cases hc : countless T0
        · exact K.fin_keyTy T0 A' hc
        · have := hT.1.1 T0 hT0
          simp only [hc, Bool.not_true, Bool.false_or] at this
          exact K.countless_keyTy T0 A' (by rw [h.1]; exact this)
      all_goals simp only [KeysK]
    case tuple ks =>
      cases v
      case TupleV vs =>
        cases T <;> simp only [HasV] at h
        simp only [keysOkB] at hT
        simp only [KeysK]; exact keysKs_of_hasVs ks vs _ hT h.2
      all_goals simp only [KeysK]
    case mset A0 e =>
      cases v
      case SetV _ xs =>
        cases T <;> simp only [HasV] at h
        simp only [keysOkB] at hT
        simp only [KeysK]; exact keysKl_of_hasVall e xs _ hT h.2.2
      all_goals simp only [KeysK]
    all_goals simp only [KeysK]
theorem keysKs_of_hasVs {K : CMap} : ∀ (ks : List LK) (vs : List Value) (Ts : List Ty),
    keysOkBs S ks Ts = true → HasVs D vs Ts → KeysKs K ks vs
  | k :: ks, v :: vs, T :: Ts, hT, h => by
    simp only [keysOkBs, Bool.and_eq_true] at hT
    simp only [HasVs] at h
    exact ⟨keysK_of_hasV k v T hT.1 h.1, keysKs_of_hasVs ks vs Ts hT.2 h.2⟩
  | [], _, _, _, _ => by simp [KeysKs]
  | _ :: _, [], _, _, _ => by simp [KeysKs]
  | _ :: _, _ :: _, [], _, h => by simp [HasVs] at h
theorem keysKl_of_hasVall {K : CMap} (e : LK) : ∀ (vs : List Value) (T : Ty),
    keysOkB S e T = true → HasVall D vs T → KeysKl K e vs
  | [], _, _, _ => trivial
  | v :: vs, T, hT, h => by
    simp only [HasVall] at h
    simp only [KeysKl]; exact ⟨keysK_of_hasV e v T hT h.1, keysKl_of_hasVall e vs T hT h.2⟩
theorem keysKE_of_hasEs {K : CMap} (k w : LK) : ∀ (es : List MapEntry) (A B : Ty),
    keysOkB S k A = true → keysOkB S w B = true → HasEs D es A B → KeysKE K k w es
  | [], _, _, _, _, _ => trivial
  | .MapEntry a b :: es, A, B, hA, hB, h => by
    simp only [HasEs] at h
    simp only [KeysKE]
    exact ⟨keysK_of_hasV k a A hA h.1, keysK_of_hasV w b B hB h.2.1,
      keysKE_of_hasEs k w es A B hA hB h.2.2⟩
end

end Values

end Inox.Joined
