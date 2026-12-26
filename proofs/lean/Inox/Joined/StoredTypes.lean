/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Constructions with fields of sets

A value of a sort has its type where its fields have their erased types (`HasE`) and their collections are ones
that the semantics admits (`Stored`): sets whose elements the program finds different. With that, the fields of
the constructors of the instances can be sets of any values that are typed this way (`storedTyB`), not only of
primitive ones (`flatTyB`): sets of datatypes, of tuples, of sets and of quotients (`stored_adt`). The types hold
no bag, and their maps are of primitive types, and they hold the types of their parts (`storedTys_closed`).

The instances whose constructors have fields of such types are `storedInsts`, which hold those of `quotInsts`
(`storedTyB_of_flat`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv
open Inox.Quotient (allCtors_ok HasE ctors sorts ctorSort fieldTys fieldTysB allCtors simpleA detB detBs inList
  Stored)

/-! ## Types whose values are stored -/

mutual
/-- The type holds no bag, its maps are of primitive types, and its widths, formats and arities are those of values. Its sets may
be of any such type. -/
def storedTyB (ss : List ADTSort) : Ty → Bool
  | .TupleType ts => storedTysB ss ts
  | .SetType A => storedTyB ss A
  | .MapType A B => ((collPrim A).isSome && HasTyOk ss A) && ((collPrim B).isSome && HasTyOk ss B)
  | .BagType _ => false
  | T => HasTyOk ss T
/-- `storedTyB` of each type. -/
def storedTysB (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | t :: ts => storedTyB ss t && storedTysB ss ts
end

theorem storedTysB_mem {ss : List ADTSort} : ∀ {ts : List Ty}, storedTysB ss ts = true →
    ∀ t ∈ ts, storedTyB ss t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [storedTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact storedTysB_mem h.2 t ht

mutual
theorem storedTyB_ok {ss : List ADTSort} : ∀ {T : Ty}, storedTyB ss T = true → HasTyOk ss T = true
  | .TupleType ts, h => by
    simp only [storedTyB] at h; simp only [HasTyOk]; exact storedTysB_ok h
  | .SetType _, h => by
    simp only [storedTyB] at h; simp only [HasTyOk]; exact storedTyB_ok h
  | .MapType _ _, h => by
    simp only [storedTyB, Bool.and_eq_true] at h; simp only [HasTyOk, h.1.2, h.2.2, Bool.and_self]
  | .BagType _, h => by simp [storedTyB] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .PropType, h => by simpa only [storedTyB] using h
theorem storedTysB_ok {ss : List ADTSort} : ∀ {ts : List Ty}, storedTysB ss ts = true →
    HasTysOk ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [storedTysB, Bool.and_eq_true] at h
    simp only [HasTysOk, storedTyB_ok h.1, storedTysB_ok h.2, Bool.and_self]
end

mutual
/-- The flat types are stored ones. -/
theorem storedTyB_of_flat {ss : List ADTSort} : ∀ {T : Ty}, flatTyB ss T = true → storedTyB ss T = true
  | .TupleType ts, h => by
    simp only [flatTyB] at h; simp only [storedTyB]; exact storedTysB_of_flat h
  | .SetType A, h => by
    simp only [flatTyB, Bool.and_eq_true] at h
    simp only [storedTyB]
    exact storedTyB_of_flat (flatTyB_elem h.1 h.2)
  | .MapType _ _, h => by simpa only [flatTyB, storedTyB] using h
  | .BagType _, h => by simp [flatTyB] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .PropType, h => by simpa only [flatTyB, storedTyB] using h
theorem storedTysB_of_flat {ss : List ADTSort} : ∀ {ts : List Ty}, flatTysB ss ts = true →
    storedTysB ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [flatTysB, Bool.and_eq_true] at h
    simp only [storedTysB, storedTyB_of_flat h.1, storedTysB_of_flat h.2, Bool.and_self]
end

/-! ## The instances whose fields are stored -/

/-- The sort `p.1` at the type arguments `p.2` has constructors whose fields are of stored types without
refinements, whose sorts are instances of `W`. -/
def storedInst (P : Program) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c =>
    (match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ _ fs) => simpleA (param_types fs)
      | _ => true) &&
    match fieldTysB P c p.2 with
      | some ts => detBs (inList W) ts && storedTysB (pSs P) ts
      | none => true

/-- The instances `W` are stored (`storedInst`), and their sorts have no invariants or simple ones
(`invsFlat`). -/
def storedAll (P : Program) (W : List (Id × List Ty)) : Bool := W.all (storedInst P W) && invsFlat P W

/-- The instances of `W` whose constructors have fields of stored types, whose sorts are among them, by at
most `n` rounds of leaving out others. -/
def storedSub (P : Program) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, _ => []
  | n + 1, W =>
    let W' := W.filter fun p => allCtors P p.1 fun c => match fieldTysB P c p.2 with
      | some ts => storedTysB (pSs P) ts && detBs (inList W) ts
      | none => true
    if W'.length == W.length then W else storedSub P n W'

/-- The instances that the link `L` lowers whose fields are of stored types. -/
def storedInsts (R : InputRead) (L : Link) : List (Id × List Ty) :=
  storedSub R.program ((allInsts R L).length + 1) (allInsts R L)

/-- The types of the values of the stored instances `W`. -/
def StoredTy (P : Program) (W : List (Id × List Ty)) (T : Ty) : Prop :=
  detB (inList W) T = true ∧ storedTyB (pSs P) T = true

/-- The types of flat values are stored ones. -/
theorem storedTy_of_inst {P : Program} {W : List (Id × List Ty)} {T : Ty} (h : InstTy P W T) :
    StoredTy P W T := ⟨h.1, storedTyB_of_flat h.2⟩

section
variable {P : Program} {W : List (Id × List Ty)} (hW : storedAll P W = true)
include hW

/-- The constructors of an instance of `W` have fields without refinements, of sorts of `W` and of stored
types. -/
theorem stored_ctor {s c k : Id} {θ : List Ty} {fs : List Param} (hs : inList W s θ = true)
    (hk : lookup_ctor (ctors P) c = .Ok (.Constructor k s fs)) : simpleA (param_types fs) = true ∧
      ∀ ts, fieldTys P c θ = some ts → detBs (inList W) ts = true ∧ storedTysB (pSs P) ts = true := by
  have hc : ctorSort P c = some s := by
    cases P; simp only [ctors] at hk; simp only [ctorSort, hk]
  have h := allCtors_ok (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hW).1 _
    (Inox.Quotient.inList_mem hs)) hc
  simp only [hk, Bool.and_eq_true] at h
  exact ⟨h.1, fun ts hf => by simpa [Inox.Quotient.fieldTysB_eq, hf] using h.2⟩

theorem detFields_stored (O : Oracle) : Inox.Quotient.DetFields O P (inList W) := fun _ _ _ _ _ hs hk =>
  ⟨fun t m => Inox.Quotient.FieldOk.simple (Inox.Quotient.simpleA_mem (stored_ctor hW hs hk).1 t m),
    fun ts hf => ((stored_ctor hW hs hk).2 ts hf).1⟩

/-- The fields of an instance of `W` are of stored types. -/
theorem stored_fields {s c : Id} {θ ts : List Ty} (hs : inList W s θ = true)
    (hc : ctorSort P c = some s) (hf : fieldTys P c θ = some ts) :
    ∀ t ∈ ts, StoredTy P W t := by
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  obtain ⟨hd, h⟩ := (stored_ctor hW hs hk).2 ts hf
  exact fun t ht => ⟨Inox.Quotient.detBs_mem hd t ht, storedTysB_mem h t ht⟩

/-- The types of the values of `W` hold those of their parts. They aren't `FlatTys`, whose sets are of
elements that equality compares as values: theirs may be of any stored type. -/
theorem storedTys_closed : ClosedUnder (pCs P) (pSs P) (StoredTy P W) where
  tuple h t ht := by
    obtain ⟨h1, h2⟩ := h
    simp only [detB, storedTyB] at h1 h2
    exact ⟨Inox.Quotient.detBs_mem h1 t ht, storedTysB_mem h2 t ht⟩
  set {t} h := by
    obtain ⟨h1, h2⟩ := h
    simp only [storedTyB] at h2
    exact ⟨by simpa only [detB] using h1, h2⟩
  map {t u} h := by
    obtain ⟨h1, h2⟩ := h
    simp only [detB, Bool.and_eq_true] at h1
    simp only [storedTyB, Bool.and_eq_true] at h2
    exact ⟨⟨h1.1, storedTyB_of_flat (flatTyB_elem h2.1.1 h2.1.2)⟩,
      ⟨h1.2, storedTyB_of_flat (flatTyB_elem h2.2.1 h2.2.2)⟩⟩
  adt {s c tps Fs} h hc F hF := by
    have h1 := h.1
    simp only [detB, Bool.and_eq_true] at h1
    have h2 := storedTyB_ok h.2
    simp only [HasTyOk, Bool.and_eq_true] at h2
    have hs : ctorSort P c = some s ∧ ∃ ts, fieldTys P c tps = some ts := by
      cases P with
      | Program fs cs ss is fe ft =>
      simp only [ctorTys, pCs, pSs] at hc
      simp only [ctorSort, fieldTys]
      split at hc
      · next hk hl =>
        split at hc
        · next he =>
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨rfl, -⟩ := he
          simp only [hk, hl]
          exact ⟨trivial, _, rfl⟩
        · cases hc
      · cases hc
    obtain ⟨hs, ts, hf⟩ := hs
    obtain ⟨Fs', h3, rfl⟩ := ctorTys_of_fieldTys hs hf h2.1
    cases hc.symm.trans h3
    exact stored_fields hW h1.2 hs hf F hF

omit hW in
/-- The types of the values of `W` are typed ones. -/
theorem storedTy_ok {T : Ty} (h : StoredTy P W T) : HasTyOk (pSs P) T = true := storedTyB_ok h.2

omit hW in
/-- The types of the values of `W` hold no bag. -/
theorem storedTy_noBag {T : Ty} (h : StoredTy P W T) : notBag T = true := by
  have := h.2
  cases T <;> first | rfl | simp [storedTyB] at this

/-- The values of the types of the instances of `W` whose collections the semantics admits have them
whatever is assumed. -/
theorem stored_closed {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {T : Ty} {v : Value}
    (h : HasE O P T v) (hS : Stored O P T v) (hI : StoredTy P W T) :
    O.DetC Inox.QEquiv.SQ (.has_type P (.Env [] []) v T) true :=
  Inox.Quotient.hasE_closed hT hO (detFields_stored hW O)
    (invDet_flat hO.toSoundRest hT (detFields_stored hW O) (Bool.and_eq_true_iff.mp hW).2) h hI.1 hS

/-- **Values of the types of the fields of an instance of `W`, whose collections the semantics admits, make
one of its sort**, if its invariant holds. -/
theorem stored_adt {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {c s : Id} {θ ts : List Ty}
    {vs : List Value} (hc : ctorSort P c = some s) (hi : inList W s θ = true) (hθ : simpleA θ = true)
    (hf : fieldTys P c θ = some ts) (hn : vs.length = ts.length)
    (hx : ∀ p ∈ vs.zip ts, HasE O P p.2 p.1) (hS : ∀ p ∈ vs.zip ts, Stored O P p.2 p.1)
    (hinv : noInvB P s = true ∨ Inox.Quotient.InvHolds O P c θ vs) :
    O.has_type P (.Env [] []) (.ADTV c θ vs) (.ADTType s θ) = true := by
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  have hsm := (stored_ctor hW hi hk).1
  have hv := stored_fields hW hi hc hf
  have hS' : ∃ m ys inv eq, lookup_sort (sorts P) s = .Ok (.Sort m ys inv eq) ∧
      ts = erase_all (Intended.resolveA (bind_types ys θ []) (param_types fs)) := by
    cases P with
    | Program fns cs ss is fe ft =>
    simp only [ctors, sorts, fieldTys] at hk hf ⊢
    simp only [hk] at hf
    split at hf
    · next m ys inv eq hl =>
      cases hf
      exact ⟨_, _, _, _, hl, rfl⟩
    · cases hf
  obtain ⟨m, ys, inv, eq, hs, rfl⟩ := hS'
  refine hT.detC _ _ (Inox.Quotient.adt_closed hT hO hk hs hθ ?_ fun i hinv' => ?_)
  · refine Inox.Quotient.params_closed hT hθ hsm ?_ fun p hp =>
      stored_closed hW hT hO (hx p hp) (hS p hp) (hv _ (List.of_mem_zip hp).2)
    simpa [eraseAll_length, Inox.Quotient.resolveA_length, param_types_len] using hn
  · subst hinv'
    refine Inox.Quotient.inv_closed hT hO hk hs hθ (hinv.resolve_left fun h => ?_) ?_
    · cases noInvB_none h hs
    · refine callsAlike_flat hO.toSoundRest (Bool.and_eq_true_iff.mp hW).2 hi hs (.adt fun v hm => ?_)
      obtain ⟨t, ht, hm⟩ := Inox.Quotient.mem_zip_left hn v hm
      exact Inox.Quotient.noFn_hasE (fun _ _ _ _ _ h h' => (detFields_stored hW O _ _ _ _ _ h h').2)
        (hx _ hm) (hv t ht).1

end

end Inox.Joined
