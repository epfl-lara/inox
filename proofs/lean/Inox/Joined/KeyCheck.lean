/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.IterFix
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

/-- `keySortsIter`, which stops where a round removes nothing. -/
def keySortsIterOnce (cs : List Constructor) (k : Nat) (E : List (Id × Bool)) : List (Id × Bool) :=
  Inox.Joined.filterIter (sortFieldsKeyC cs) k E

@[csimp] theorem keySortsIter_eq_once : @keySortsIter = @keySortsIterOnce := by
  funext cs k E
  exact Inox.Joined.filterIter_eq (g := keySortsIter cs) (fun _ => rfl) (fun _ _ => rfl) k E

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

/-! ## Checking `keysInf` keys (including infinite ADTs such as `List`) -/

/-- Whether the program with constructors `cs` and sorts `ss` counts `K` as infinite
(`bounded_count ss cs 1 (erase K) = none`). Accepts `countless` types as well as infinite ADTs
such as `List` and `Option Int`. -/
def keyInfB (cs : List Constructor) (ss : List ADTSort) (K : Ty) : Bool :=
  (bounded_count ss cs 1 (erase K)).isNone

theorem keyInfB_eq_keysInf (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (is : List Interpretation) (fe : FunctionEquality) (ft : FunctionTypes) (K : Ty) :
    keyInfB cs ss K = keysInf (.Program fns cs ss is fe ft) K := rfl

theorem keyInfB_erase (cs : List Constructor) (ss : List ADTSort) {K K' : Ty}
    (h : erase K = erase K') : keyInfB cs ss K = keyInfB cs ss K' := by
  simp only [keyInfB, h]

theorem keyInfB_of_countless (cs : List Constructor) (ss : List ADTSort) {K : Ty}
    (h : countless K = true) : keyInfB cs ss K = true := by
  simp only [keyInfB, bounded_count_none fun k => count_upto_countless _ _ k _ K h,
    Option.isNone_none]

theorem keyInfB_of_noCount_or_noDepth {cs : List Constructor} {ss : List ADTSort} {K : Ty}
    (h : (∀ k c, count_upto ss cs k c (erase K) = none) ∨
      key_depth ss cs (sort_depths ss cs) (erase K) = none) :
    keyInfB cs ss K = true := by
  unfold keyInfB bounded_count
  rcases h with hnc | hnd
  · cases key_depth ss cs (sort_depths ss cs) (erase K) with
    | none => rfl
    | some d => simp only [hnc d 1, Option.isNone_none]
  · simp only [hnd, Option.isNone_none]

/-- Whether the sort `s` counts as infinite for ALL type arguments: either `sort_uncounted`
(custom equality, missing sort, or a constructor with an `Int`/`Real`/`String`/`Function` field)
or no finite entry in `sort_depths` (e.g., recursive sorts such as `List`). -/
def sortInfB (ss : List ADTSort) (cs : List Constructor) (s : Id) : Bool :=
  sort_uncounted ss cs s || (lookup_depth (sort_depths ss cs) s).isNone

theorem depth_max_none_right : ∀ a : Option Int, depth_max a none = none
  | none => rfl
  | some _ => rfl

theorem keys_depth_none_of_mem {ss : List ADTSort} {cs : List Constructor} {ds : List SortDepth} :
    ∀ {ts : List Ty} {t : Ty}, t ∈ ts → key_depth ss cs ds t = none →
      keys_depth ss cs ds ts = none
  | [], _, h, _ => by cases h
  | u :: ts, t, h, hnone => by
    rw [keys_depth]
    rcases List.mem_cons.mp h with rfl | h'
    · rw [hnone]; rfl
    · rw [keys_depth_none_of_mem h' hnone, depth_max_none_right]

theorem count_product_none_of_mem {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {ts : List Ty} {t : Ty}, t ∈ ts → count_upto ss cs k c t = none →
      count_product ss cs k c ts = none
  | [], _, h, _ => by cases h
  | u :: ts, t, h, hnone => by
    rw [count_product]
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [hnone]
    · split
      · simp only [count_product_none_of_mem h' hnone]
      · rfl

private theorem any_countless_field_exists : ∀ {ts : List Ty},
    any_countless_field ts = true → ∃ t ∈ ts, countless_field t = true
  | [], h => by simp [any_countless_field] at h
  | t :: ts, h => by
    simp only [any_countless_field, Bool.or_eq_true] at h
    rcases h with ht | hr
    · exact ⟨t, List.mem_cons_self, ht⟩
    · obtain ⟨u, hu, hcu⟩ := any_countless_field_exists hr
      exact ⟨u, List.mem_cons_of_mem _ hu, hcu⟩

private theorem mem_erase_all_subst_types (targs : List Param) : ∀ {ts : List Ty} {t : Ty},
    t ∈ ts → erase (subst_type targs t) ∈ erase_all (subst_types targs ts)
  | [], _, h => by cases h
  | u :: ts, t, h => by
    simp only [subst_types, erase_all, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · exact .inl rfl
    · exact .inr (mem_erase_all_subst_types targs h')

private theorem count_upto_none_of_countless_field {ss : List ADTSort} {cs : List Constructor}
    {k c : Int} {targs : List Param} {t : Ty} (h : countless_field t = true) :
    count_upto ss cs k c (erase (subst_type targs t)) = none := by
  cases t <;> simp only [countless_field, Bool.false_eq_true] at h
  all_goals simp only [subst_type, erase, count_upto]

theorem count_ctors_of_ctors_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int)
    (s : Id) (targs : List Param) : ∀ {xs : List Constructor},
    ctors_countless s xs = true → count_ctors ss cs k c s targs xs = none
  | [], h => by simp [ctors_countless] at h
  | .Constructor _ s1 fs1 :: rest, h => by
    rw [count_ctors]
    by_cases hk : k ≤ 0
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]
      simp only [ctors_countless, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hf⟩ | hr
      · split
        · rw [dite_eq_left rfl]
          obtain ⟨t, ht, hcf⟩ := any_countless_field_exists hf
          simp only [count_product_none_of_mem (mem_erase_all_subst_types targs ht)
            (count_upto_none_of_countless_field hcf)]
        · rfl
      · simp only [count_ctors_of_ctors_countless ss cs k c s targs hr]

theorem noCount_of_sort_uncounted {ss : List ADTSort} {cs : List Constructor} {s : Id}
    (h : sort_uncounted ss cs s = true) (tps : List Ty) :
    ∀ k c, count_upto ss cs k c (erase (.ADTType s tps)) = none := by
  intro k c
  simp only [erase]
  rw [count_upto]
  unfold sort_uncounted at h
  cases hlk : lookup_sort ss s with
  | Ok sr =>
    obtain ⟨_, _, _, eqf⟩ := sr
    cases eqf with
    | none =>
      simp only [hlk] at h ⊢
      exact count_ctors_of_ctors_countless ss cs k c s _ h
    | some _ => rfl
  | Stuck => rfl
  | OutOfFuel => rfl

theorem key_depth_none_of_sortInfB {ss : List ADTSort} {cs : List Constructor} {s : Id}
    (h : sortInfB ss cs s = true) (tps : List Ty) :
    (∀ k c, count_upto ss cs k c (erase (.ADTType s tps)) = none) ∨
      key_depth ss cs (sort_depths ss cs) (erase (.ADTType s tps)) = none := by
  simp only [sortInfB, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with hu | hd
  · exact .inl (noCount_of_sort_uncounted hu tps)
  · by_cases hu : sort_uncounted ss cs s = true
    · exact .inl (noCount_of_sort_uncounted hu tps)
    · right
      simp only [erase, key_depth, hu, Bool.false_eq_true, ↓reduceDIte, hd]

theorem keyInfB_of_sortInfB {ss : List ADTSort} {cs : List Constructor} {s : Id}
    (h : sortInfB ss cs s = true) (tps : List Ty) : keyInfB cs ss (.ADTType s tps) = true :=
  keyInfB_of_noCount_or_noDepth (key_depth_none_of_sortInfB h tps)

mutual
/-- `keyCnt`, additionally accepting infinite datatypes satisfying `sortInfB ss cs` (such as
`List`, recursive sorts, and sorts with `countless` fields or custom equalities). Closed under
substitution of type parameters. -/
def keyCntInf (cs : List Constructor) (ss : List ADTSort) (tp : Bool) : Ty → Bool
  | .IntegerType | .RealType | .StringType => true
  | .TypeParameter _ => tp
  | .TupleType Ts => keyCntInfs cs ss tp Ts
  | .SetType T => keyCntInf cs ss tp T
  | .MapType K W => keyCntInf cs ss tp K || keyCntInf cs ss tp W
  | .RefinementType _ T _ => keyCntInf cs ss tp T
  | .ADTType s _ => sortInfB ss cs s
  | _ => false

/-- Some type of the list satisfies `keyCntInf`. -/
def keyCntInfs (cs : List Constructor) (ss : List ADTSort) (tp : Bool) : List Ty → Bool
  | [] => false
  | T :: Ts => keyCntInf cs ss tp T || keyCntInfs cs ss tp Ts
end

mutual
theorem keyCntInf_mono {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {T : Ty}, keyCntInf cs ss tp T = true → keyCntInf cs ss true T = true
  | _, .TupleType Ts, h => by simp only [keyCntInf] at h ⊢; exact keyCntInfs_mono h
  | _, .SetType T, h => by simp only [keyCntInf] at h ⊢; exact keyCntInf_mono h
  | _, .MapType K W, h => by
    simp only [keyCntInf, Bool.or_eq_true] at h ⊢
    exact h.imp keyCntInf_mono keyCntInf_mono
  | _, .RefinementType _ T _, h => by simp only [keyCntInf] at h ⊢; exact keyCntInf_mono h
  | _, .ADTType _ _, h => h
  | _, .TypeParameter _, _ => rfl
  | _, .IntegerType, _ | _, .RealType, _ | _, .StringType, _ => rfl
  | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h
  | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .BagType _, h | _, .FunctionType _ _, h | _, .PropType, h
  | _, .PiType _ _, h | _, .SigmaType _ _, h => by simp [keyCntInf] at h
theorem keyCntInfs_mono {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {Ts : List Ty}, keyCntInfs cs ss tp Ts = true → keyCntInfs cs ss true Ts = true
  | _, [], h => h
  | _, T :: Ts, h => by
    simp only [keyCntInfs, Bool.or_eq_true] at h ⊢
    exact h.imp keyCntInf_mono keyCntInfs_mono
end

mutual
theorem keyCntInf_of_keyCnt {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {T : Ty}, keyCnt tp T = true → keyCntInf cs ss tp T = true
  | _, .TupleType Ts, h => by simp only [keyCnt] at h; simp only [keyCntInf]; exact keyCntInfs_of_keyCnts h
  | _, .SetType T, h => by simp only [keyCnt] at h; simp only [keyCntInf]; exact keyCntInf_of_keyCnt h
  | _, .MapType K W, h => by
    simp only [keyCnt, Bool.or_eq_true] at h
    simp only [keyCntInf, Bool.or_eq_true]
    exact h.imp keyCntInf_of_keyCnt keyCntInf_of_keyCnt
  | _, .RefinementType _ T _, h => by
    simp only [keyCnt] at h; simp only [keyCntInf]; exact keyCntInf_of_keyCnt h
  | _, .TypeParameter _, h => h
  | _, .IntegerType, _ | _, .RealType, _ | _, .StringType, _ => rfl
  | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h
  | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .BagType _, h | _, .FunctionType _ _, h | _, .ADTType _ _, h | _, .PropType, h
  | _, .PiType _ _, h | _, .SigmaType _ _, h => by simp [keyCnt] at h
theorem keyCntInfs_of_keyCnts {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {Ts : List Ty}, keyCnts tp Ts = true → keyCntInfs cs ss tp Ts = true
  | _, [], h => h
  | _, T :: Ts, h => by
    simp only [keyCnts, Bool.or_eq_true] at h
    simp only [keyCntInfs, Bool.or_eq_true]
    exact h.imp keyCntInf_of_keyCnt keyCntInfs_of_keyCnts
end

mutual
theorem keyCntInf_erase {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {T : Ty}, keyCntInf cs ss tp T = true → keyCntInf cs ss tp (erase T) = true
  | _, .TupleType Ts, h => by simp only [keyCntInf, erase] at h ⊢; exact keyCntInfs_erase h
  | _, .SetType T, h => by simp only [keyCntInf, erase] at h ⊢; exact keyCntInf_erase h
  | _, .MapType K W, h => by
    simp only [keyCntInf, erase, Bool.or_eq_true] at h ⊢
    exact h.imp keyCntInf_erase keyCntInf_erase
  | _, .RefinementType _ T _, h => by simp only [keyCntInf] at h; simp only [erase]; exact keyCntInf_erase h
  | _, .ADTType _ _, h => by simp only [keyCntInf, erase] at h ⊢; exact h
  | _, .TypeParameter _, h => by simp only [keyCntInf] at h; simp only [erase, keyCntInf, h]
  | _, .IntegerType, _ | _, .RealType, _ | _, .StringType, _ => by simp only [erase, keyCntInf]
  | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h
  | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .BagType _, h | _, .FunctionType _ _, h | _, .PropType, h
  | _, .PiType _ _, h | _, .SigmaType _ _, h => by simp [keyCntInf] at h
theorem keyCntInfs_erase {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {Ts : List Ty}, keyCntInfs cs ss tp Ts = true →
      keyCntInfs cs ss tp (erase_all Ts) = true
  | _, [], h => h
  | _, T :: Ts, h => by
    simp only [keyCntInfs, erase_all, Bool.or_eq_true] at h ⊢
    exact h.imp keyCntInf_erase keyCntInfs_erase
end

mutual
theorem noCount_or_noDepth_of_keyCntInf {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {T : Ty}, keyCntInf cs ss tp T = true →
      (∀ k c, count_upto ss cs k c (erase T) = none) ∨
        key_depth ss cs (sort_depths ss cs) (erase T) = none
  | _, .IntegerType, _ | _, .RealType, _ | _, .StringType, _ | _, .TypeParameter _, _ =>
    .inl fun _ _ => by simp only [erase, count_upto]
  | _, .TupleType Ts, h => by
    simp only [keyCntInf] at h
    rcases noCount_or_noDepth_of_keyCntInfs h with hnc | hnd
    · exact .inl fun k c => by simp only [erase, count_upto]; exact hnc k c
    · exact .inr (by simp only [erase, key_depth]; exact hnd)
  | _, .SetType T, h => by
    simp only [keyCntInf] at h
    rcases noCount_or_noDepth_of_keyCntInf h with hnc | hnd
    · exact .inl fun k c => by simp only [erase, count_upto, hnc k c]
    · exact .inr (by simp only [erase, key_depth, hnd])
  | _, .MapType K W, h => by
    simp only [keyCntInf, Bool.or_eq_true] at h
    rcases h with hK | hW
    · rcases noCount_or_noDepth_of_keyCntInf hK with hnc | hnd
      · exact .inl fun k c => by simp only [erase, count_upto, hnc k c]
      · exact .inr (by simp only [erase, key_depth, hnd]; rfl)
    · rcases noCount_or_noDepth_of_keyCntInf hW with hnc | hnd
      · exact .inl fun k c => by simp only [erase, count_upto]; split <;> simp only [hnc k c]
      · exact .inr (by simp only [erase, key_depth, hnd, depth_max_none_right])
  | _, .RefinementType _ T _, h => by
    simp only [keyCntInf] at h; simp only [erase]
    exact noCount_or_noDepth_of_keyCntInf h
  | _, .ADTType s tps, h => by
    simp only [keyCntInf] at h
    exact key_depth_none_of_sortInfB h tps
  | _, .BooleanType, h | _, .UnitType, h | _, .CharType, h
  | _, .BVType _ _, h | _, .FPType _ _, h | _, .RoundingModeType, h
  | _, .BagType _, h | _, .FunctionType _ _, h | _, .PropType, h
  | _, .PiType _ _, h | _, .SigmaType _ _, h => by simp [keyCntInf] at h

theorem noCount_or_noDepth_of_keyCntInfs {cs : List Constructor} {ss : List ADTSort} :
    ∀ {tp : Bool} {Ts : List Ty}, keyCntInfs cs ss tp Ts = true →
      (∀ k c, count_product ss cs k c (erase_all Ts) = none) ∨
        keys_depth ss cs (sort_depths ss cs) (erase_all Ts) = none
  | _, [], h => by simp [keyCntInfs] at h
  | _, T :: Ts, h => by
    simp only [keyCntInfs, Bool.or_eq_true] at h
    rcases h with hT | hTs
    · rcases noCount_or_noDepth_of_keyCntInf hT with hnc | hnd
      · exact .inl fun k c => by simp only [erase_all, count_product, hnc k c]
      · exact .inr (by simp only [erase_all, keys_depth, hnd]; rfl)
    · rcases noCount_or_noDepth_of_keyCntInfs hTs with hnc | hnd
      · exact .inl fun k c => by simp only [erase_all, count_product]; split <;> simp only [hnc k c]
      · exact .inr (by simp only [erase_all, keys_depth, hnd, depth_max_none_right])
end

theorem keyInfB_of_keyCntInf {cs : List Constructor} {ss : List ADTSort} {tp : Bool} {T : Ty}
    (h : keyCntInf cs ss tp T = true) : keyInfB cs ss T = true :=
  keyInfB_of_noCount_or_noDepth (noCount_or_noDepth_of_keyCntInf h)

mutual
theorem keyCntInf_tsubst {cs : List Constructor} {ss : List ADTSort} {tp : Bool}
    {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tp = true → keyCntInf cs ss true u = true) :
    ∀ T, keyCntInf cs ss tp T = true → keyCntInf cs ss true (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, h => by
    simp only [keyCntInf] at h
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => rfl
    | some u => exact hσ x u hx h
  | .TupleType Ts, h => by
    simp only [keyCntInf] at h; simp only [Inox.Local.tsubst, keyCntInf]
    exact keyCntInfs_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [keyCntInf] at h; simp only [Inox.Local.tsubst, keyCntInf]
    exact keyCntInf_tsubst hσ T h
  | .MapType K W, h => by
    simp only [keyCntInf, Bool.or_eq_true] at h
    simp only [Inox.Local.tsubst, keyCntInf, Bool.or_eq_true]
    exact h.imp (keyCntInf_tsubst hσ K) (keyCntInf_tsubst hσ W)
  | .RefinementType _ T _, h => by
    simp only [keyCntInf] at h; simp only [Inox.Local.tsubst]
    exact keyCntInf_mono h
  | .ADTType _ _, h => by
    simp only [keyCntInf] at h; simp only [Inox.Local.tsubst, keyCntInf]; exact h
  | .IntegerType, _ | .RealType, _ | .StringType, _ => rfl
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [keyCntInf] at h
theorem keyCntInfs_tsubsts {cs : List Constructor} {ss : List ADTSort} {tp : Bool}
    {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tp = true → keyCntInf cs ss true u = true) :
    ∀ Ts, keyCntInfs cs ss tp Ts = true → keyCntInfs cs ss true (Inox.Local.tsubsts σ Ts) = true
  | [], h => by simp [keyCntInfs] at h
  | T :: Ts, h => by
    simp only [keyCntInfs, Bool.or_eq_true] at h
    simp only [Inox.Local.tsubsts, keyCntInfs, Bool.or_eq_true]
    exact h.imp (keyCntInf_tsubst hσ T) (keyCntInfs_tsubsts hσ Ts)
end

mutual
/-- `keyCTy` generalized to `keyCntInf` keys (accepting infinite ADTs like `List` in addition to
`countless` types), closed under instantiation of type parameters. -/
def keyInfCTy (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool)) (tp : Bool) :
    Ty → Bool
  | .TupleType Ts => keyInfCTys cs ss L tp Ts
  | .SetType T => keyInfCTy cs ss L tp T
  | .MapType K W => keyCntInf cs ss tp K && keyInfCTy cs ss L tp K && keyInfCTy cs ss L tp W
  | .ADTType s tps => keyInfCTys cs ss L tp tps &&
      (L.contains (s, false) || L.contains (s, true) && tps.all (keyCntInf cs ss tp))
  | .RefinementType _ T _ => keyInfCTy cs ss L tp T
  | .SigmaType ps T => keyInfCTyPs cs ss L tp ps && keyInfCTy cs ss L tp T
  | _ => true
def keyInfCTys (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool)) (tp : Bool) :
    List Ty → Bool
  | [] => true
  | T :: Ts => keyInfCTy cs ss L tp T && keyInfCTys cs ss L tp Ts
def keyInfCTyPs (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool)) (tp : Bool) :
    List Param → Bool
  | [] => true
  | .Param _ T :: ps => keyInfCTy cs ss L tp T && keyInfCTyPs cs ss L tp ps
end

/-- The fields of every constructor of sort `s` satisfy `keyInfCTy`. -/
def sortFieldsKeyInfC (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool))
    (p : Id × Bool) : Bool :=
  cs.all fun
    | .Constructor _ s' fs => s' != p.1 || (param_types fs).all (keyInfCTy cs ss L p.2)

def keyInfSortsIter (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Id × Bool) → List (Id × Bool)
  | 0, L => L
  | k + 1, L => keyInfSortsIter cs ss k (L.filter (sortFieldsKeyInfC cs ss L))

def keyInfInit (ss : List ADTSort) : List (Id × Bool) :=
  ss.flatMap fun | .Sort s _ _ _ => [(s, false), (s, true)]

/-- The greatest set of sorts whose fields satisfy `keyInfCTy` at all type arguments
(`(s, false)`) or at `keyCntInf`-infinite type arguments (`(s, true)`). -/
def keyInfSorts (cs : List Constructor) (ss : List ADTSort) : List (Id × Bool) :=
  let L := keyInfSortsIter cs ss (2 * ss.length + 1) (keyInfInit ss)
  if L.all (sortFieldsKeyInfC cs ss L) then L else []

theorem keyInfSorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ p ∈ keyInfSorts cs ss, sortFieldsKeyInfC cs ss (keyInfSorts cs ss) p = true := by
  intro p hp
  unfold keyInfSorts at hp ⊢
  dsimp only at hp ⊢
  split
  · next h => exact List.all_eq_true.mp h p (by simpa [h] using hp)
  · next h => simp [h] at hp

section KeyInfC
variable {cs : List Constructor} {ss : List ADTSort} {L L' : List (Id × Bool)}

mutual
theorem keyInfCTy_mono : ∀ {tp : Bool} {T : Ty},
    keyInfCTy cs ss L tp T = true → keyInfCTy cs ss L true T = true
  | _, .TupleType Ts, h => by simp only [keyInfCTy] at h ⊢; exact keyInfCTys_mono h
  | _, .SetType T, h => by simp only [keyInfCTy] at h ⊢; exact keyInfCTy_mono h
  | _, .MapType K W, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨keyCntInf_mono h.1.1, keyInfCTy_mono h.1.2⟩, keyInfCTy_mono h.2⟩
  | _, .ADTType s tps, h => by
    simp only [keyInfCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    exact ⟨keyInfCTys_mono h.1, h.2.imp id fun h => ⟨h.1, fun T hT => keyCntInf_mono (h.2 T hT)⟩⟩
  | _, .RefinementType _ T _, h => by simp only [keyInfCTy] at h ⊢; exact keyInfCTy_mono h
  | _, .SigmaType ps T, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h ⊢
    exact ⟨keyInfCTyPs_mono h.1, keyInfCTy_mono h.2⟩
  | _, .IntegerType, _ | _, .BooleanType, _ | _, .UnitType, _ | _, .CharType, _ | _, .RealType, _
  | _, .StringType, _ | _, .BVType _ _, _ | _, .FPType _ _, _ | _, .RoundingModeType, _
  | _, .TypeParameter _, _ | _, .BagType _, _ | _, .FunctionType _ _, _ | _, .PropType, _
  | _, .PiType _ _, _ => rfl
theorem keyInfCTys_mono : ∀ {tp : Bool} {Ts : List Ty},
    keyInfCTys cs ss L tp Ts = true → keyInfCTys cs ss L true Ts = true
  | _, [], _ => rfl
  | _, T :: Ts, h => by
    simp only [keyInfCTys, Bool.and_eq_true] at h ⊢
    exact ⟨keyInfCTy_mono h.1, keyInfCTys_mono h.2⟩
theorem keyInfCTyPs_mono : ∀ {tp : Bool} {ps : List Param},
    keyInfCTyPs cs ss L tp ps = true → keyInfCTyPs cs ss L true ps = true
  | _, [], _ => rfl
  | _, .Param _ T :: ps, h => by
    simp only [keyInfCTyPs, Bool.and_eq_true] at h ⊢
    exact ⟨keyInfCTy_mono h.1, keyInfCTyPs_mono h.2⟩
end

mutual
theorem keyInfCTy_of_keyCTy (hL : ∀ p ∈ L, p ∈ L') : ∀ {tp : Bool} {T : Ty},
    keyCTy L tp T = true → keyInfCTy cs ss L' tp T = true
  | _, .TupleType Ts, h => by simp only [keyCTy] at h; simp only [keyInfCTy]; exact keyInfCTys_of_keyCTys hL h
  | _, .SetType T, h => by simp only [keyCTy] at h; simp only [keyInfCTy]; exact keyInfCTy_of_keyCTy hL h
  | _, .MapType K W, h => by
    simp only [keyCTy, Bool.and_eq_true] at h
    simp only [keyInfCTy, Bool.and_eq_true]
    exact ⟨⟨keyCntInf_of_keyCnt h.1.1, keyInfCTy_of_keyCTy hL h.1.2⟩, keyInfCTy_of_keyCTy hL h.2⟩
  | _, .ADTType s tps, h => by
    simp only [keyCTy, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true] at h
    simp only [keyInfCTy, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true]
    exact ⟨keyInfCTys_of_keyCTys hL h.1,
      h.2.imp (hL _) fun h => ⟨hL _ h.1, fun T hT => keyCntInf_of_keyCnt (h.2 T hT)⟩⟩
  | _, .RefinementType _ T _, h => by simp only [keyCTy] at h; simp only [keyInfCTy]; exact keyInfCTy_of_keyCTy hL h
  | _, .SigmaType ps T, h => by
    simp only [keyCTy, Bool.and_eq_true] at h
    simp only [keyInfCTy, Bool.and_eq_true]
    exact ⟨keyInfCTyPs_of_keyCTyPs hL h.1, keyInfCTy_of_keyCTy hL h.2⟩
  | _, .IntegerType, _ | _, .BooleanType, _ | _, .UnitType, _ | _, .CharType, _ | _, .RealType, _
  | _, .StringType, _ | _, .BVType _ _, _ | _, .FPType _ _, _ | _, .RoundingModeType, _
  | _, .TypeParameter _, _ | _, .BagType _, _ | _, .FunctionType _ _, _ | _, .PropType, _
  | _, .PiType _ _, _ => rfl
theorem keyInfCTys_of_keyCTys (hL : ∀ p ∈ L, p ∈ L') : ∀ {tp : Bool} {Ts : List Ty},
    keyCTys L tp Ts = true → keyInfCTys cs ss L' tp Ts = true
  | _, [], _ => rfl
  | _, T :: Ts, h => by
    simp only [keyCTys, Bool.and_eq_true] at h
    simp only [keyInfCTys, Bool.and_eq_true]
    exact ⟨keyInfCTy_of_keyCTy hL h.1, keyInfCTys_of_keyCTys hL h.2⟩
theorem keyInfCTyPs_of_keyCTyPs (hL : ∀ p ∈ L, p ∈ L') : ∀ {tp : Bool} {ps : List Param},
    keyCTyPs L tp ps = true → keyInfCTyPs cs ss L' tp ps = true
  | _, [], _ => rfl
  | _, .Param _ T :: ps, h => by
    simp only [keyCTyPs, Bool.and_eq_true] at h
    simp only [keyInfCTyPs, Bool.and_eq_true]
    exact ⟨keyInfCTy_of_keyCTy hL h.1, keyInfCTyPs_of_keyCTyPs hL h.2⟩
end

mutual
theorem keyInfCTy_sub (hL : ∀ p ∈ L, p ∈ L') : ∀ {tp : Bool} {T : Ty},
    keyInfCTy cs ss L tp T = true → keyInfCTy cs ss L' tp T = true
  | _, .TupleType Ts, h => by simp only [keyInfCTy] at h ⊢; exact keyInfCTys_sub hL h
  | _, .SetType T, h => by simp only [keyInfCTy] at h ⊢; exact keyInfCTy_sub hL h
  | _, .MapType K W, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, keyInfCTy_sub hL h.1.2⟩, keyInfCTy_sub hL h.2⟩
  | _, .ADTType s tps, h => by
    simp only [keyInfCTy, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
    exact ⟨keyInfCTys_sub hL h.1, h.2.imp (hL _) fun h => ⟨hL _ h.1, h.2⟩⟩
  | _, .RefinementType _ T _, h => by simp only [keyInfCTy] at h ⊢; exact keyInfCTy_sub hL h
  | _, .SigmaType ps T, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h ⊢
    exact ⟨keyInfCTyPs_sub hL h.1, keyInfCTy_sub hL h.2⟩
  | _, .IntegerType, _ | _, .BooleanType, _ | _, .UnitType, _ | _, .CharType, _ | _, .RealType, _
  | _, .StringType, _ | _, .BVType _ _, _ | _, .FPType _ _, _ | _, .RoundingModeType, _
  | _, .TypeParameter _, _ | _, .BagType _, _ | _, .FunctionType _ _, _ | _, .PropType, _
  | _, .PiType _ _, _ => rfl
theorem keyInfCTys_sub (hL : ∀ p ∈ L, p ∈ L') : ∀ {tp : Bool} {Ts : List Ty},
    keyInfCTys cs ss L tp Ts = true → keyInfCTys cs ss L' tp Ts = true
  | _, [], _ => rfl
  | _, T :: Ts, h => by
    simp only [keyInfCTys, Bool.and_eq_true] at h ⊢
    exact ⟨keyInfCTy_sub hL h.1, keyInfCTys_sub hL h.2⟩
theorem keyInfCTyPs_sub (hL : ∀ p ∈ L, p ∈ L') : ∀ {tp : Bool} {ps : List Param},
    keyInfCTyPs cs ss L tp ps = true → keyInfCTyPs cs ss L' tp ps = true
  | _, [], _ => rfl
  | _, .Param _ T :: ps, h => by
    simp only [keyInfCTyPs, Bool.and_eq_true] at h ⊢
    exact ⟨keyInfCTy_sub hL h.1, keyInfCTyPs_sub hL h.2⟩
end

theorem keyInfCTys_all : ∀ {tp : Bool} {Ts : List Ty},
    keyInfCTys cs ss L tp Ts = true ↔ ∀ T ∈ Ts, keyInfCTy cs ss L tp T = true
  | _, [] => by simp [keyInfCTys]
  | _, T :: Ts => by simp [keyInfCTys, keyInfCTys_all (Ts := Ts)]

theorem keyInfCTys_append : ∀ {tp : Bool} (Ts Us : List Ty),
    keyInfCTys cs ss L tp (append_types Ts Us) =
      (keyInfCTys cs ss L tp Ts && keyInfCTys cs ss L tp Us)
  | _, [], _ => by simp [append_types, keyInfCTys]
  | _, T :: Ts, Us => by
    simp [append_types, keyInfCTys, keyInfCTys_append Ts Us, Bool.and_assoc]

mutual
theorem keyInfCTy_tsubst {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u →
      keyInfCTy cs ss L true u = true ∧ (tp = true → keyCntInf cs ss true u = true)) :
    ∀ T, keyInfCTy cs ss L tp T = true → keyInfCTy cs ss L true (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases hx : σ x with
    | none => rfl
    | some u => exact (hσ x u hx).1
  | .TupleType Ts, h => by
    simp only [keyInfCTy] at h; simp only [Inox.Local.tsubst, keyInfCTy]
    exact keyInfCTys_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [keyInfCTy] at h; simp only [Inox.Local.tsubst, keyInfCTy]
    exact keyInfCTy_tsubst hσ T h
  | .MapType K W, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, keyInfCTy, Bool.and_eq_true]
    exact ⟨⟨keyCntInf_tsubst (fun x u hx ht => (hσ x u hx).2 ht) K h.1.1,
      keyInfCTy_tsubst hσ K h.1.2⟩, keyInfCTy_tsubst hσ W h.2⟩
  | .ADTType s tps, h => by
    simp only [keyInfCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    simp only [Inox.Local.tsubst, keyInfCTy, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true]
    refine ⟨keyInfCTys_tsubsts hσ tps h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    obtain ⟨U, hU, rfl⟩ := mem_tsubsts hT
    exact keyCntInf_tsubst (fun x u hx ht => (hσ x u hx).2 ht) U (h'.2 U hU)
  | .RefinementType _ T _, h => by simp only [Inox.Local.tsubst]; exact keyInfCTy_mono h
  | .SigmaType _ _, h => by simp only [Inox.Local.tsubst]; exact keyInfCTy_mono h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _
  | .PiType _ _, _ => by simp only [Inox.Local.tsubst]; rfl
theorem keyInfCTys_tsubsts {tp : Bool} {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u →
      keyInfCTy cs ss L true u = true ∧ (tp = true → keyCntInf cs ss true u = true)) :
    ∀ Ts, keyInfCTys cs ss L tp Ts = true →
      keyInfCTys cs ss L true (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyInfCTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, keyInfCTys, Bool.and_eq_true]
    exact ⟨keyInfCTy_tsubst hσ T h.1, keyInfCTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem keyInfCTy_erase {tp : Bool} : ∀ {T : Ty},
    keyInfCTy cs ss L tp T = true → keyInfCTy cs ss L tp (erase T) = true
  | .TupleType Ts, h => by simp only [keyInfCTy, erase] at h ⊢; exact keyInfCTys_erase h
  | .SetType T, h => by simp only [keyInfCTy, erase] at h ⊢; exact keyInfCTy_erase h
  | .MapType K W, h => by
    simp only [keyInfCTy, erase, Bool.and_eq_true] at h ⊢
    exact ⟨⟨keyCntInf_erase h.1.1, keyInfCTy_erase h.1.2⟩, keyInfCTy_erase h.2⟩
  | .ADTType s tps, h => by
    simp only [keyInfCTy, erase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    refine ⟨keyInfCTys_erase h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    obtain ⟨U, hU, rfl⟩ := Inox.QEquiv.mem_erase_all hT
    exact keyCntInf_erase (h'.2 U hU)
  | .RefinementType _ T _, h => by
    simp only [keyInfCTy] at h; simp only [erase]; exact keyInfCTy_erase h
  | .SigmaType ps T, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h
    simp only [erase, keyInfCTy, keyInfCTys_append, keyInfCTys, keyInfCTyPs_erase h.1,
      keyInfCTy_erase h.2, Bool.and_self]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp only [erase]; rfl
  | .BagType _, _ | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase, keyInfCTy]
theorem keyInfCTys_erase {tp : Bool} : ∀ {Ts : List Ty},
    keyInfCTys cs ss L tp Ts = true → keyInfCTys cs ss L tp (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyInfCTys, Bool.and_eq_true] at h
    simp only [erase_all, keyInfCTys, Bool.and_eq_true]
    exact ⟨keyInfCTy_erase h.1, keyInfCTys_erase h.2⟩
theorem keyInfCTyPs_erase {tp : Bool} : ∀ {ps : List Param},
    keyInfCTyPs cs ss L tp ps = true → keyInfCTys cs ss L tp (erase_params ps) = true
  | [], _ => rfl
  | .Param _ T :: ps, h => by
    simp only [keyInfCTyPs, Bool.and_eq_true] at h
    simp only [erase_params, keyInfCTys, Bool.and_eq_true]
    exact ⟨keyInfCTy_erase h.1, keyInfCTyPs_erase h.2⟩
end

end KeyInfC

private theorem keyInfSortsIter_of_fix (cs : List Constructor) (ss : List ADTSort) :
    ∀ (k : Nat) (L : List (Id × Bool)), L.all (sortFieldsKeyInfC cs ss L) = true →
      keyInfSortsIter cs ss k L = L
  | 0, _, _ => rfl
  | k + 1, L, h => by
    rw [keyInfSortsIter, List.filter_eq_self.mpr (List.all_eq_true.mp h)]
    exact keyInfSortsIter_of_fix cs ss k L h

private theorem length_filter_lt_of_not_all {α : Type} {f : α → Bool} :
    ∀ {L : List α}, L.all f = false → (L.filter f).length < L.length
  | [], h => by simp at h
  | a :: L, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    rcases h with ha | hL
    · rw [List.filter_cons]
      split
      · rename_i ht; rw [ha] at ht; cases ht
      · have := List.length_filter_le f L
        simp only [List.length_cons]; omega
    · have ih := length_filter_lt_of_not_all hL
      rw [List.filter_cons]
      split <;> simp only [List.length_cons] <;> omega

private theorem keyInfSortsIter_fix (cs : List Constructor) (ss : List ADTSort) :
    ∀ (k : Nat) (L : List (Id × Bool)), L.length ≤ k →
      (keyInfSortsIter cs ss k L).all (sortFieldsKeyInfC cs ss (keyInfSortsIter cs ss k L)) = true
  | 0, L, hL => by
    have : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hL)
    subst this; rfl
  | k + 1, L, hL => by
    rw [keyInfSortsIter]
    by_cases h : L.all (sortFieldsKeyInfC cs ss L) = true
    · rw [List.filter_eq_self.mpr (List.all_eq_true.mp h), keyInfSortsIter_of_fix cs ss k L h]
      exact h
    · have hlt := length_filter_lt_of_not_all (Bool.eq_false_iff.mpr h)
      exact keyInfSortsIter_fix cs ss k _ (by omega)

private theorem keyInfInit_length (ss : List ADTSort) :
    (keyInfInit ss).length = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s
    simp only [keyInfInit, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem keySortsIter_sub (cs : List Constructor) :
    ∀ (k : Nat) (L : List (Id × Bool)), ∀ p ∈ keySortsIter cs k L, p ∈ L
  | 0, _, _, hp => hp
  | k + 1, _, p, hp => (List.mem_filter.mp (keySortsIter_sub cs k _ p hp)).1

private theorem keySorts_sub_iter (cs : List Constructor) (ss : List ADTSort)
    {L1 : List (Id × Bool)} (hf : L1.all (sortFieldsKeyC cs L1) = true) :
    ∀ (k : Nat) (L2 : List (Id × Bool)), (∀ p ∈ L1, p ∈ L2) →
      ∀ p ∈ L1, p ∈ keyInfSortsIter cs ss k L2
  | 0, _, hsub => hsub
  | k + 1, L2, hsub =>
    keySorts_sub_iter cs ss hf k _ fun p hp => List.mem_filter.mpr ⟨hsub p hp, by
      have h1 := List.all_eq_true.mp hf p hp
      simp only [sortFieldsKeyC, List.all_eq_true] at h1
      simp only [sortFieldsKeyInfC, List.all_eq_true]
      intro ct hct
      have h2 := h1 ct hct
      cases ct with
      | Constructor _ s' fs =>
        simp only [Bool.or_eq_true, List.all_eq_true] at h2 ⊢
        exact h2.imp id fun h3 T hT => keyInfCTy_of_keyCTy hsub (h3 T hT)⟩

/-- Every sort accepted by `keySorts` is also accepted by `keyInfSorts`. -/
theorem keySorts_sub_keyInfSorts (cs : List Constructor) (ss : List ADTSort) :
    ∀ p ∈ keySorts cs ss, p ∈ keyInfSorts cs ss := by
  have hfix : (keyInfSortsIter cs ss (2 * ss.length + 1) (keyInfInit ss)).all
      (sortFieldsKeyInfC cs ss (keyInfSortsIter cs ss (2 * ss.length + 1) (keyInfInit ss))) =
      true :=
    keyInfSortsIter_fix cs ss _ _ (by rw [keyInfInit_length]; omega)
  have heq : keyInfSorts cs ss = keyInfSortsIter cs ss (2 * ss.length + 1) (keyInfInit ss) := by
    unfold keyInfSorts; dsimp only; exact ite_eq_left hfix
  rw [heq]
  intro p hp
  have hsub : ∀ q ∈ keySorts cs ss, q ∈ keyInfInit ss := fun q hq => by
    unfold keySorts at hq; dsimp only at hq
    split at hq
    · exact keySortsIter_sub cs _ _ q hq
    · cases hq
  have hfields : (keySorts cs ss).all (sortFieldsKeyC cs (keySorts cs ss)) = true :=
    List.all_eq_true.mpr (keySorts_fields cs ss)
  exact keySorts_sub_iter cs ss hfields _ _ hsub p hp

mutual
/-- Top-level concrete `keyInfCTy` check (no type-parameter substitution): accepts any map key
type `K` with `keyInfB cs ss K = true` (including `countless`, `List`, `Option Int`, and every
other infinite key type). -/
def keyInfCTyTop (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool)) : Ty → Bool
  | .TupleType Ts => keyInfCTysTop cs ss L Ts
  | .SetType T => keyInfCTyTop cs ss L T
  | .MapType K W => keyInfB cs ss K && keyInfCTyTop cs ss L K && keyInfCTyTop cs ss L W
  | .ADTType s tps => keyInfCTysTop cs ss L tps &&
      (L.contains (s, false) || L.contains (s, true) && tps.all (keyCntInf cs ss true))
  | .RefinementType _ T _ => keyInfCTyTop cs ss L T
  | .SigmaType ps T => keyInfCTyPsTop cs ss L ps && keyInfCTyTop cs ss L T
  | _ => true
def keyInfCTysTop (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool)) :
    List Ty → Bool
  | [] => true
  | T :: Ts => keyInfCTyTop cs ss L T && keyInfCTysTop cs ss L Ts
def keyInfCTyPsTop (cs : List Constructor) (ss : List ADTSort) (L : List (Id × Bool)) :
    List Param → Bool
  | [] => true
  | .Param _ T :: ps => keyInfCTyTop cs ss L T && keyInfCTyPsTop cs ss L ps
end

mutual
theorem keyInfCTyTop_of_keyInfCTy {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} : ∀ {T : Ty},
    keyInfCTy cs ss L true T = true → keyInfCTyTop cs ss L T = true
  | .TupleType Ts, h => by simp only [keyInfCTy] at h; simp only [keyInfCTyTop]; exact keyInfCTysTop_of_keyInfCTys h
  | .SetType T, h => by simp only [keyInfCTy] at h; simp only [keyInfCTyTop]; exact keyInfCTyTop_of_keyInfCTy h
  | .MapType K W, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h
    simp only [keyInfCTyTop, Bool.and_eq_true]
    exact ⟨⟨keyInfB_of_keyCntInf h.1.1, keyInfCTyTop_of_keyInfCTy h.1.2⟩,
      keyInfCTyTop_of_keyInfCTy h.2⟩
  | .ADTType s tps, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h
    simp only [keyInfCTyTop, Bool.and_eq_true]
    exact ⟨keyInfCTysTop_of_keyInfCTys h.1, h.2⟩
  | .RefinementType _ T _, h => by
    simp only [keyInfCTy] at h; simp only [keyInfCTyTop]; exact keyInfCTyTop_of_keyInfCTy h
  | .SigmaType ps T, h => by
    simp only [keyInfCTy, Bool.and_eq_true] at h
    simp only [keyInfCTyTop, Bool.and_eq_true]
    exact ⟨keyInfCTyPsTop_of_keyInfCTyPs h.1, keyInfCTyTop_of_keyInfCTy h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .BagType _, _ | .FunctionType _ _, _ | .PropType, _
  | .PiType _ _, _ => rfl
theorem keyInfCTysTop_of_keyInfCTys {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} : ∀ {Ts : List Ty},
    keyInfCTys cs ss L true Ts = true → keyInfCTysTop cs ss L Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keyInfCTys, Bool.and_eq_true] at h
    simp only [keyInfCTysTop, Bool.and_eq_true]
    exact ⟨keyInfCTyTop_of_keyInfCTy h.1, keyInfCTysTop_of_keyInfCTys h.2⟩
theorem keyInfCTyPsTop_of_keyInfCTyPs {cs : List Constructor} {ss : List ADTSort}
    {L : List (Id × Bool)} : ∀ {ps : List Param},
    keyInfCTyPs cs ss L true ps = true → keyInfCTyPsTop cs ss L ps = true
  | [], _ => rfl
  | .Param _ T :: ps, h => by
    simp only [keyInfCTyPs, Bool.and_eq_true] at h
    simp only [keyInfCTyPsTop, Bool.and_eq_true]
    exact ⟨keyInfCTyTop_of_keyInfCTy h.1, keyInfCTyPsTop_of_keyInfCTyPs h.2⟩
end

theorem keyInfCTysTop_all {cs : List Constructor} {ss : List ADTSort} {L : List (Id × Bool)} :
    ∀ {Ts : List Ty}, keyInfCTysTop cs ss L Ts = true ↔ ∀ T ∈ Ts, keyInfCTyTop cs ss L T = true
  | [] => by simp [keyInfCTysTop]
  | T :: Ts => by simp [keyInfCTysTop, keyInfCTysTop_all (Ts := Ts)]

/-- The generalized normal-form key check: accepts every map whose key type `K` satisfies
`keyInfB cs ss K = true` (including `countless` types and infinite ADTs such as `List` and
`Option Int`), in tuples, sets, maps, and datatype fields. -/
def foKeysInf (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  keyInfCTyTop cs ss (keyInfSorts cs ss) T

theorem foKeysInf_of_foKeys {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : foKeys cs ss T = true) : foKeysInf cs ss T = true :=
  keyInfCTyTop_of_keyInfCTy (keyInfCTy_of_keyCTy (keySorts_sub_keyInfSorts cs ss) h)

end Inox.Joined
