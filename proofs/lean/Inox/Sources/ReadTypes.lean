/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.DeclChecks
import all Inox.Semantics

@[expose] public section

/-!
# Printed types read back

The reader types the bound variables of the quantifiers of the query from their sorts (`tyOf`). A
type reads back from its sort (`trT`) as itself (`tyOf_trT`) where it is of `ReadTy`: built from
the integers, the Booleans, the reals, the strings, the unsigned bit-vectors of positive widths,
sets, maps, datatypes that are not those of tuples and tuples, and of fewer than 1000 nodes, the
depth that the reader reads sorts to; and where the reader tells the datatypes of tuples by their
names (`TupleNames`). So a quantifier whose parameters are of such types meets `PrintableQ.tys`
(`printableQ_tys`). `readTyB` decides `ReadTy` (`readTy_of_readTyB`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh

variable [FunTyping] [FunCodes]

mutual
/-- The types that read back from their sorts: no functions, no signed bit-vectors, and no
datatype of tuples but as a tuple. -/
def ReadTy (D : List Data) : Ty → Prop
  | .IntegerType | .BooleanType | .RealType | .StringType => True
  | .BVType s w => s = false ∧ 0 < w
  | .SetType A => ReadTy D A
  | .MapType A B => ReadTy D A ∧ ReadTy D B
  | .ADTType s [] => ∃ d, findData D s = some d ∧ d.tuple = false
  | .TupleType Ts => ReadTys D Ts ∧ (findTuple D (trTs D Ts)).isSome
  | _ => False
/-- `ReadTy` of each of the types `Ts`. -/
def ReadTys (D : List Data) : List Ty → Prop
  | [] => True
  | T :: Ts => ReadTy D T ∧ ReadTys D Ts
end

mutual
/-- `ReadTy`, as a check. -/
def readTyB (D : List Data) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType s w => !s && decide (0 < w)
  | .SetType A => readTyB D A
  | .MapType A B => readTyB D A && readTyB D B
  | .ADTType s [] => match findData D s with
    | some d => !d.tuple
    | none => false
  | .TupleType Ts => readTysB D Ts && (findTuple D (trTs D Ts)).isSome
  | _ => false
/-- `readTyB` of each of the types `Ts`. -/
def readTysB (D : List Data) : List Ty → Bool
  | [] => true
  | T :: Ts => readTyB D T && readTysB D Ts
end

mutual
theorem readTy_of_readTyB {D : List Data} : ∀ {T : Ty}, readTyB D T = true → ReadTy D T
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ => trivial
  | .BVType s w, h => by
    simp only [readTyB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    exact h
  | .SetType A, h => readTy_of_readTyB (T := A) (by simpa [readTyB] using h)
  | .MapType A B, h => by
    simp only [readTyB, Bool.and_eq_true] at h
    exact ⟨readTy_of_readTyB h.1, readTy_of_readTyB h.2⟩
  | .ADTType s [], h => by
    simp only [readTyB] at h
    split at h
    · rename_i d hd; exact ⟨d, hd, by simpa using h⟩
    · cases h
  | .TupleType Ts, h => by
    simp only [readTyB, Bool.and_eq_true] at h
    exact ⟨readTys_of_readTysB h.1, h.2⟩
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .RefinementType _ _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .FunctionType _ _, h => by
    simp [readTyB] at h
theorem readTys_of_readTysB {D : List Data} : ∀ {Ts : List Ty}, readTysB D Ts = true → ReadTys D Ts
  | [], _ => trivial
  | T :: Ts, h => by
    simp only [readTysB, Bool.and_eq_true] at h
    exact ⟨readTy_of_readTyB h.1, readTys_of_readTysB h.2⟩
end

/-- The reader tells the datatypes of tuples by their names. -/
def TupleNames (tl : List native_String) (D : List Data) : Prop :=
  ∀ d ∈ D, tl.contains (nm d.name) = d.tuple

theorem firstFields_fields : ∀ c : SmtDatatypeCons, firstFields.fields c = consFields c
  | .unit => rfl
  | .cons U c => by simp only [firstFields.fields, consFields, firstFields_fields c]

theorem firstFields_of_ctorFields {dt : SmtDatatype} {Us : List SmtType}
    (h : ctorFields dt 0 = some Us) : firstFields dt = Us := by
  cases dt with
  | null => cases h
  | sum c d =>
    simp only [ctorFields, Option.some.injEq] at h
    subst h
    simp only [firstFields, firstFields_fields]

mutual
/-- **A type reads back from its sort**, read deep enough. -/
theorem tyOfN_trT {tl : List native_String} {D : List Data} (htn : TupleNames tl D) :
    ∀ (T : Ty) (n : Nat), ReadTy D T → sizeOf T < n → tyOfN tl n (trT D T) = T
  | _, 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | .IntegerType, n + 1, _, _ | .BooleanType, n + 1, _, _ | .RealType, n + 1, _, _
  | .StringType, n + 1, _, _ => by simp only [trT, tyOfN]
  | .BVType s w, n + 1, h, _ => by
    obtain ⟨rfl, hw⟩ := h
    simp only [trT, tyOfN, Ty.BVType.injEq, true_and]
    omega
  | .SetType A, n + 1, h, hn => by
    simp only [trT, tyOfN, tyOfN_trT htn A n h (by simp at hn; omega)]
  | .MapType A B, n + 1, h, hn => by
    simp only [trT, tyOfN, tyOfN_trT htn A n h.1 (by simp at hn; omega),
      tyOfN_trT htn B n h.2 (by simp at hn; omega)]
  | .ADTType s [], n + 1, h, _ => by
    obtain ⟨d, hd, ht⟩ := h
    obtain ⟨hdD, rfl⟩ := findData_spec hd
    simp only [trT, hd, tyOfN, htn d hdD, ht, Bool.false_eq_true, ↓reduceIte, idOf_nm]
  | .TupleType Ts, n + 1, h, hn => by
    obtain ⟨hTs, hf⟩ := h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hf
    obtain ⟨hdD, hts⟩ := findTuple_spec hd
    have ht : d.tuple = true := by
      cases e : d.tuple
      · simp [tupSorts, e] at hts
      · rfl
    simp only [tupSorts, ht, ↓reduceIte] at hts
    simp only [trT, hd, tyOfN, htn d hdD, ht, ↓reduceIte, firstFields_of_ctorFields hts]
    rw [tyOfN_trTs htn Ts n hTs (by simp at hn; omega)]
  | .ADTType _ (_ :: _), _ + 1, h, _ | .UnitType, _ + 1, h, _ | .CharType, _ + 1, h, _
  | .FPType _ _, _ + 1, h, _ | .RoundingModeType, _ + 1, h, _ | .TypeParameter _, _ + 1, h, _
  | .BagType _, _ + 1, h, _ | .RefinementType _ _ _, _ + 1, h, _ | .PropType, _ + 1, h, _
  | .PiType _ _, _ + 1, h, _ | .SigmaType _ _, _ + 1, h, _ | .FunctionType _ _, _ + 1, h, _ =>
    h.elim
theorem tyOfN_trTs {tl : List native_String} {D : List Data} (htn : TupleNames tl D) :
    ∀ (Ts : List Ty) (n : Nat), ReadTys D Ts → sizeOf Ts < n + 1 →
      (trTs D Ts).map (tyOfN tl n) = Ts
  | [], _, _, _ => rfl
  | T :: Ts, n, h, hn => by
    simp only [trTs, List.map_cons]
    rw [tyOfN_trT htn T n h.1 (by simp at hn; omega), tyOfN_trTs htn Ts n h.2 (by simp at hn; omega)]
end

/-- **A type reads back from its sort** (`tyOf`), where it is of fewer than 1000 nodes. -/
theorem tyOf_trT {tl : List native_String} {D : List Data} (htn : TupleNames tl D) {T : Ty}
    (h : ReadTy D T) (hs : sizeOf T < 1000) : tyOf tl (trT D T) = T :=
  tyOfN_trT htn T 1000 h hs

/-- The parameters of a quantifier of types of `ReadTy` meet `PrintableQ.tys`. -/
theorem printableQ_tys {tl : List native_String} {D : List Data} (htn : TupleNames tl D)
    {ps : List Param} (h : ∀ p ∈ paramPairs ps, ReadTy D p.2 ∧ sizeOf p.2 < 1000) :
    ∀ p ∈ paramPairs ps, tyOf tl (trT D p.2) = p.2 :=
  fun p hp => tyOf_trT htn (h p hp).1 (h p hp).2


/-- The codes `s` are of characters. -/
def ValidCodes (s : native_String) : Prop := ∀ n ∈ s, n.isValidChar

theorem toNat_ofNat_valid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, h, ↓reduceDIte, Char.ofNatAux, Char.toNat, UInt32.toNat]
  simp [BitVec.toNat_ofNatLT]

/-- The name read from valid codes has these codes. -/
theorem nm_idOf {s : native_String} (h : ValidCodes s) : nm (idOf s) = s := by
  simp only [nm, idOf, String.toList_ofList, List.map_map]
  conv => rhs; rw [← List.map_id s]
  exact List.map_congr_left fun n hn => toNat_ofNat_valid (h n hn)

/-- **The reader tells the datatypes of tuples by their names**, where the names of the datatypes
of the certificate are valid codes of characters. -/
theorem tupleNames_of {r : TermSteps}
    (hv : ∀ p, dataOfDecl r.tuples r.fns.fields p ∈ dataOf r → ValidCodes p.1) :
    TupleNames r.tuples (dataOf r) := by
  intro d hd
  obtain ⟨p, rfl⟩ := mem_dataOf hd
  simp only [dataOfDecl, nm_idOf (hv p hd)]


/-- `readsBack_of`, where the names of the datatypes are valid codes of characters. -/
theorem readsBack_of_valid {r : TermSteps}
    (hS : SigOk (dataOf r) (sigsR r)) (hF : FoData (dataOf r))
    (vars : ∀ x T, (appIds r).vars.lookup x = some T →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T ∧
        findSig (sigsR r) x = none)
    (hv : ∀ p, dataOfDecl r.tuples r.fns.fields p ∈ dataOf r → ValidCodes p.1) :
    ReadsBack r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) :=
  readsBack_of hS hF vars (tupleNames_of hv)

end Inox.Bridge
