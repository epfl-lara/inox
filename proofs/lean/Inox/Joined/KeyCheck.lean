/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Countless
public import Inox.BoundTyping
public import Inox.QEquiv
import all Inox.Semantics

@[expose] public section

/-!
# The check of the key types of maps for normal forms

The semantics compares two maps whose type of keys is finite key by key, whatever their defaults
(`keys_cover`), so their normal forms (`canonD`), which keep the defaults, don't decide their
equality. `foKeys` checks that the maps of a type have keys of types that the program counts as
infinite (`countless`), in tuples, sets, maps and the fields of datatypes too: those of the type
itself are `countless` where type parameters count as `countless`, as at the types of values; the
fields of a datatype are checked once per sort (`keySorts`), at all type arguments, or where the
type arguments are `countless`. So only the types that hold a map whose type of keys is not
`countless` are refused, and the check is closed under the instantiation of type parameters
(`keyCTy_tsubst`). Its definition is here, below the Joined layer, so that its definitions of types
can use it.
-/

namespace Inox.Joined

open Inox.Semantics


mutual
/-- `countless`, where type parameters count as `countless` exactly where `tp` holds. -/
def keyCnt (tp : Bool) : Ty → Bool
  | .IntegerType | .RealType | .StringType => true
  | .TypeParameter _ => tp
  | .TupleType Ts => keyCnts tp Ts
  | .SetType T => keyCnt tp T
  | .MapType K W => keyCnt tp K || keyCnt tp W
  | .RefinementType _ T _ => keyCnt tp T
  | _ => false
/-- Some type of the list is `keyCnt`. -/
def keyCnts (tp : Bool) : List Ty → Bool
  | [] => false
  | T :: Ts => keyCnt tp T || keyCnts tp Ts
end

mutual
/-- Types whose maps, in tuples, sets, maps and the fields of datatypes too, have keys of types that
the program counts as infinite whatever its sorts (`countless`), so that the semantics compares the
defaults of maps: the types of keys are `keyCnt tp`, type parameters count as `countless` where `tp`
holds. The sorts `(s, false)` of `L` are those whose fields are such types at all type arguments,
and the sorts `(s, true)` those whose fields are such types where their type arguments are
`countless`. Only the types that hold a map whose type of keys is not `countless` aren't such
types. -/
def keyCTy (L : List (Id × Bool)) (tp : Bool) : Ty → Bool
  | .TupleType Ts => keyCTys L tp Ts
  | .SetType T => keyCTy L tp T
  | .MapType K W => keyCnt tp K && keyCTy L tp K && keyCTy L tp W
  | .ADTType s tps => keyCTys L tp tps &&
      (L.contains (s, false) || L.contains (s, true) && tps.all (keyCnt tp))
  | .RefinementType _ T _ => keyCTy L tp T
  | .SigmaType ps T => keyCTyPs L tp ps && keyCTy L tp T
  | _ => true
/-- `keyCTy` of each type. -/
def keyCTys (L : List (Id × Bool)) (tp : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => keyCTy L tp T && keyCTys L tp Ts
/-- `keyCTy` of the type of each parameter. -/
def keyCTyPs (L : List (Id × Bool)) (tp : Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => keyCTy L tp T && keyCTyPs L tp ps
end

/-- The fields of every constructor of the sort `s` are of `keyCTy` types, where type parameters
count as `countless` exactly where `tp` holds. -/
def sortFieldsKeyC (cs : List Constructor) (L : List (Id × Bool)) (p : Id × Bool) : Bool :=
  cs.all fun
    | .Constructor _ s' fs => s' != p.1 || (param_types fs).all (keyCTy L p.2)

/-- Removes, `k` times, the sorts of `L` whose fields are not of `keyCTy` types given `L`. -/
def keySortsIter (cs : List Constructor) : Nat → List (Id × Bool) → List (Id × Bool)
  | 0, L => L
  | k + 1, L => keySortsIter cs k (L.filter (sortFieldsKeyC cs L))

/-- The sorts whose fields are of `keyCTy` types at all type arguments (`(s, false)`), and those
whose fields are so where their type arguments are `countless` (`(s, true)`): the greatest such set,
computed from all sorts, and checked. -/
def keySorts (cs : List Constructor) (ss : List ADTSort) : List (Id × Bool) :=
  let L := keySortsIter cs (2 * ss.length + 1) (ss.flatMap fun | .Sort s _ _ _ => [(s, false), (s, true)])
  if L.all (sortFieldsKeyC cs L) then L else []

theorem keySorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ p ∈ keySorts cs ss, sortFieldsKeyC cs (keySorts cs ss) p = true := by
  intro p hp
  unfold keySorts at hp ⊢
  dsimp only at hp ⊢
  split
  · next h => exact List.all_eq_true.mp h p (by simpa [h] using hp)
  · next h => simp [h] at hp

section KeyC
variable {L : List (Id × Bool)}

theorem mem_tsubsts {σ : Id → Option Ty} : ∀ {Ts : List Ty} {T : Ty},
    T ∈ Inox.Local.tsubsts σ Ts → ∃ U ∈ Ts, T = Inox.Local.tsubst σ U
  | [], _, h => by simp [Inox.Local.tsubsts] at h
  | U :: Ts, T, h => by
    simp only [Inox.Local.tsubsts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨U, .head _, rfl⟩
    · obtain ⟨V, hV, rfl⟩ := mem_tsubsts h
      exact ⟨V, .tail _ hV, rfl⟩

mutual
theorem keyCnt_true : ∀ T : Ty, keyCnt true T = countless T
  | .TupleType Ts => by simp only [keyCnt, countless]; exact keyCnts_true Ts
  | .SetType T => by simp only [keyCnt, countless]; exact keyCnt_true T
  | .MapType K W => by simp only [keyCnt, countless]; rw [keyCnt_true K, keyCnt_true W]
  | .RefinementType _ T _ => by simp only [keyCnt, countless]; exact keyCnt_true T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _ | .FunctionType _ _
  | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp [keyCnt, countless]
theorem keyCnts_true : ∀ Ts : List Ty, keyCnts true Ts = countlessAny Ts
  | [] => rfl
  | T :: Ts => by simp only [keyCnts, countlessAny]; rw [keyCnt_true T, keyCnts_true Ts]
end

mutual
/-- What is `keyCnt` where type parameters don't count is so where they count. -/
theorem keyCnt_mono : ∀ {tp : Bool} {T : Ty}, keyCnt tp T = true → keyCnt true T = true
  | _, .TupleType Ts, h => by simp only [keyCnt] at h ⊢; exact keyCnts_mono h
  | _, .SetType T, h => by simp only [keyCnt] at h ⊢; exact keyCnt_mono h
  | _, .MapType K W, h => by
    simp only [keyCnt, Bool.or_eq_true] at h ⊢; exact h.imp keyCnt_mono keyCnt_mono
  | _, .RefinementType _ T _, h => by simp only [keyCnt] at h ⊢; exact keyCnt_mono h
  | _, .TypeParameter _, _ => rfl
  | _, .IntegerType, _ | _, .RealType, _ | _, .StringType, _ => rfl
  | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h
  | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .BagType _, h | _, .FunctionType _ _, h | _, .ADTType _ _, h | _, .PropType, h
  | _, .PiType _ _, h | _, .SigmaType _ _, h => by simp [keyCnt] at h
theorem keyCnts_mono : ∀ {tp : Bool} {Ts : List Ty}, keyCnts tp Ts = true → keyCnts true Ts = true
  | _, [], h => h
  | _, T :: Ts, h => by
    simp only [keyCnts, Bool.or_eq_true] at h ⊢; exact h.imp keyCnt_mono keyCnts_mono
end

mutual
/-- What is `keyCTy` where type parameters don't count as `countless` is so where they count. -/
theorem keyCTy_mono : ∀ {tp : Bool} {T : Ty}, keyCTy L tp T = true → keyCTy L true T = true
  | _, .TupleType Ts, h => by simp only [keyCTy] at h ⊢; exact keyCTys_mono h
  | _, .SetType T, h => by simp only [keyCTy] at h ⊢; exact keyCTy_mono h
  | _, .MapType K W, h => by
    simp only [keyCTy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨keyCnt_mono h.1.1, keyCTy_mono h.1.2⟩, keyCTy_mono h.2⟩
  | _, .ADTType s tps, h => by
    simp only [keyCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    exact ⟨keyCTys_mono h.1, h.2.imp id fun h => ⟨h.1, fun T hT => keyCnt_mono (h.2 T hT)⟩⟩
  | _, .RefinementType _ T _, h => by simp only [keyCTy] at h ⊢; exact keyCTy_mono h
  | _, .SigmaType ps T, h => by
    simp only [keyCTy, Bool.and_eq_true] at h ⊢; exact ⟨keyCTyPs_mono h.1, keyCTy_mono h.2⟩
  | _, .IntegerType, _ | _, .BooleanType, _ | _, .UnitType, _ | _, .CharType, _ | _, .RealType, _
  | _, .StringType, _ | _, .BVType _ _, _ | _, .FPType _ _, _ | _, .RoundingModeType, _
  | _, .TypeParameter _, _ | _, .BagType _, _ | _, .FunctionType _ _, _ | _, .PropType, _
  | _, .PiType _ _, _ => rfl
theorem keyCTys_mono : ∀ {tp : Bool} {Ts : List Ty}, keyCTys L tp Ts = true → keyCTys L true Ts = true
  | _, [], _ => rfl
  | _, T :: Ts, h => by
    simp only [keyCTys, Bool.and_eq_true] at h ⊢; exact ⟨keyCTy_mono h.1, keyCTys_mono h.2⟩
theorem keyCTyPs_mono : ∀ {tp : Bool} {ps : List Param}, keyCTyPs L tp ps = true →
    keyCTyPs L true ps = true
  | _, [], _ => rfl
  | _, .Param _ T :: ps, h => by
    simp only [keyCTyPs, Bool.and_eq_true] at h ⊢; exact ⟨keyCTy_mono h.1, keyCTyPs_mono h.2⟩
end

mutual
/-- The instance of a `keyCnt` type at `countless` types where type parameters count is
`countless`. -/
theorem keyCnt_tsubst {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tp = true → countless u = true) :
    ∀ T, keyCnt tp T = true → countless (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, h => by
    simp only [keyCnt] at h
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => rfl
    | some u => exact hσ x u hx h
  | .TupleType Ts, h => by
    simp only [keyCnt] at h; simp only [Inox.Local.tsubst, countless]; exact keyCnts_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [keyCnt] at h; simp only [Inox.Local.tsubst, countless]; exact keyCnt_tsubst hσ T h
  | .MapType K W, h => by
    simp only [keyCnt, Bool.or_eq_true] at h
    simp only [Inox.Local.tsubst, countless, Bool.or_eq_true]
    exact h.imp (keyCnt_tsubst hσ K) (keyCnt_tsubst hσ W)
  | .RefinementType _ T _, h => by
    simp only [keyCnt] at h; simp only [Inox.Local.tsubst]; rw [← keyCnt_true]
    exact keyCnt_mono (T := .RefinementType _ T _) (by simpa only [keyCnt] using h)
  | .IntegerType, _ | .RealType, _ | .StringType, _ => rfl
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [keyCnt] at h
theorem keyCnts_tsubsts {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tp = true → countless u = true) :
    ∀ Ts, keyCnts tp Ts = true → countlessAny (Inox.Local.tsubsts σ Ts) = true
  | [], h => by simp [keyCnts] at h
  | T :: Ts, h => by
    simp only [keyCnts, Bool.or_eq_true] at h
    simp only [Inox.Local.tsubsts, countlessAny, Bool.or_eq_true]
    exact h.imp (keyCnt_tsubst hσ T) (keyCnts_tsubsts hσ Ts)
end

mutual
/-- The instance of a `keyCTy` type at `keyCTy` types, `countless` where type parameters count, is
`keyCTy` where type parameters count. -/
theorem keyCTy_tsubst {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → keyCTy L true u = true ∧ (tp = true → countless u = true)) :
    ∀ T, keyCTy L tp T = true → keyCTy L true (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => rfl
    | some u => exact (hσ x u hx).1
  | .TupleType Ts, h => by
    simp only [keyCTy] at h; simp only [Inox.Local.tsubst, keyCTy]; exact keyCTys_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [keyCTy] at h; simp only [Inox.Local.tsubst, keyCTy]; exact keyCTy_tsubst hσ T h
  | .MapType K W, h => by
    simp only [keyCTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, keyCTy, Bool.and_eq_true]
    refine ⟨⟨?_, keyCTy_tsubst hσ K h.1.2⟩, keyCTy_tsubst hσ W h.2⟩
    rw [keyCnt_true]; exact keyCnt_tsubst (fun x u hx ht => (hσ x u hx).2 ht) K h.1.1
  | .ADTType s tps, h => by
    simp only [keyCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    simp only [Inox.Local.tsubst, keyCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
    refine ⟨keyCTys_tsubsts hσ tps h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    rw [keyCnt_true]
    obtain ⟨U, hU, rfl⟩ := mem_tsubsts hT
    exact keyCnt_tsubst (fun x u hx ht => (hσ x u hx).2 ht) U (h'.2 U hU)
  | .RefinementType _ T _, h => by simp only [Inox.Local.tsubst]; exact keyCTy_mono h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _
  | .PiType _ _, _ => by simp only [Inox.Local.tsubst]; rfl
  | .SigmaType _ _, h => by simp only [Inox.Local.tsubst]; exact keyCTy_mono h
theorem keyCTys_tsubsts {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → keyCTy L true u = true ∧ (tp = true → countless u = true)) :
    ∀ Ts, keyCTys L tp Ts = true → keyCTys L true (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyCTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, keyCTys, Bool.and_eq_true]
    exact ⟨keyCTy_tsubst hσ T h.1, keyCTys_tsubsts hσ Ts h.2⟩
end


theorem keyCTys_all : ∀ {tp : Bool} {Ts : List Ty},
    keyCTys L tp Ts = true ↔ ∀ T ∈ Ts, keyCTy L tp T = true
  | _, [] => by simp [keyCTys]
  | _, T :: Ts => by simp [keyCTys, keyCTys_all (Ts := Ts)]


theorem keyCTys_append : ∀ {tp : Bool} (Ts Us : List Ty),
    keyCTys L tp (append_types Ts Us) = (keyCTys L tp Ts && keyCTys L tp Us)
  | _, [], _ => by simp [append_types, keyCTys]
  | _, T :: Ts, Us => by simp [append_types, keyCTys, keyCTys_append Ts Us, Bool.and_assoc]

mutual
/-- The erasure of a `keyCTy` type is `keyCTy`. -/
theorem keyCTy_erase {tp : Bool} : ∀ {T : Ty}, keyCTy L tp T = true → keyCTy L tp (erase T) = true
  | .TupleType Ts, h => by simp only [keyCTy, erase] at h ⊢; exact keyCTys_erase h
  | .SetType T, h => by simp only [keyCTy, erase] at h ⊢; exact keyCTy_erase h
  | .MapType K W, h => by
    simp only [keyCTy, erase, Bool.and_eq_true] at h ⊢
    exact ⟨⟨keyCnt_erase h.1.1, keyCTy_erase h.1.2⟩, keyCTy_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [keyCTy, erase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    refine ⟨keyCTys_erase h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    obtain ⟨U, hU, rfl⟩ := Inox.QEquiv.mem_erase_all hT
    exact keyCnt_erase (h'.2 U hU)
  | .RefinementType _ T _, h => by simp only [keyCTy] at h; simp only [erase]; exact keyCTy_erase h
  | .SigmaType ps T, h => by
    simp only [keyCTy, Bool.and_eq_true] at h
    simp only [erase, keyCTy, keyCTys_append, keyCTys, keyCTyPs_erase h.1, keyCTy_erase h.2,
      Bool.and_self]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [erase]; rfl
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase, keyCTy]
theorem keyCTys_erase {tp : Bool} : ∀ {Ts : List Ty}, keyCTys L tp Ts = true →
    keyCTys L tp (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyCTys, Bool.and_eq_true] at h
    simp only [erase_all, keyCTys, Bool.and_eq_true]
    exact ⟨keyCTy_erase h.1, keyCTys_erase h.2⟩
theorem keyCTyPs_erase {tp : Bool} : ∀ {ps : List Param}, keyCTyPs L tp ps = true →
    keyCTys L tp (erase_params ps) = true
  | [], _ => rfl
  | .Param _ T :: ps, h => by
    simp only [keyCTyPs, Bool.and_eq_true] at h
    simp only [erase_params, keyCTys, Bool.and_eq_true]
    exact ⟨keyCTy_erase h.1, keyCTyPs_erase h.2⟩
/-- The erasure of a `keyCnt` type is `keyCnt`. -/
theorem keyCnt_erase {tp : Bool} : ∀ {T : Ty}, keyCnt tp T = true → keyCnt tp (erase T) = true
  | .TupleType Ts, h => by simp only [keyCnt, erase] at h ⊢; exact keyCnts_erase h
  | .SetType T, h => by simp only [keyCnt, erase] at h ⊢; exact keyCnt_erase h
  | .MapType K W, h => by
    simp only [keyCnt, erase, Bool.or_eq_true] at h ⊢
    exact h.imp keyCnt_erase keyCnt_erase
  | .RefinementType _ T _, h => by simp only [keyCnt] at h; simp only [erase]; exact keyCnt_erase h
  | .IntegerType, _ | .RealType, _ | .StringType, _ => by simp only [erase, keyCnt]
  | .TypeParameter _, h => by simp only [keyCnt] at h; simp only [erase, keyCnt, h]
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .ADTType _ _, h | .BagType _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [keyCnt] at h
theorem keyCnts_erase {tp : Bool} : ∀ {Ts : List Ty}, keyCnts tp Ts = true →
    keyCnts tp (erase_all Ts) = true
  | [], h => h
  | T :: Ts, h => by
    simp only [keyCnts, Bool.or_eq_true] at h
    simp only [erase_all, keyCnts, Bool.or_eq_true]
    exact h.imp keyCnt_erase keyCnts_erase
end

end KeyC

/-- The maps of values of the type `T`, of the constructors `cs` and sorts `ss`, have keys of types
that the program counts as infinite, also in the fields of its data values (`keyCTy`). The check of
the normal forms of maps: `value_eq_canonD` holds at the types of `foKeys`. -/
def foKeys (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  keyCTy (keySorts cs ss) true T

end Inox.Joined
