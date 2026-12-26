/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLink
public import Inox.Lowered.QuotientCheck
public import Inox.Quotient.ConstructedTypes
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
# The instances of an input with quotients

The instances of the datatypes that the link of an input lowers (`allInsts`), those of them whose
values are typed where their fields are (`quotInsts`), as these are of flat types (`flatTyB`), and the
kinds of these (`typedInsts`). The others have a field of sets or maps of values that aren't primitive:
the typing of such a set asks for elements that the program finds different, which the lowering doesn't
follow.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv
open Inox.Quotient (ctorSort fieldTysB allCtors detBs inList)

/-! ## Flat types -/

mutual
/-- The type holds no collection but sets and maps of integers, Booleans, strings and unsigned bit-vectors, and its
widths, formats and arities are those of values. -/
def flatTyB (ss : List ADTSort) : Ty → Bool
  | .TupleType ts => flatTysB ss ts
  | .SetType A => (collPrim A).isSome && HasTyOk ss A
  | .MapType A B => ((collPrim A).isSome && HasTyOk ss A) && ((collPrim B).isSome && HasTyOk ss B)
  | .BagType _ => false
  | T => HasTyOk ss T
def flatTysB (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | t :: ts => flatTyB ss t && flatTysB ss ts
end

theorem flatTysB_mem {ss : List ADTSort} : ∀ {ts : List Ty}, flatTysB ss ts = true →
    ∀ t ∈ ts, flatTyB ss t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [flatTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact flatTysB_mem h.2 t ht

mutual
theorem flatTyB_ok {ss : List ADTSort} : ∀ {T : Ty}, flatTyB ss T = true → HasTyOk ss T = true
  | .TupleType ts, h => by
    simp only [flatTyB] at h; simp only [HasTyOk]; exact flatTysB_ok h
  | .SetType _, h => by
    simp only [flatTyB, Bool.and_eq_true] at h; simp only [HasTyOk]; exact h.2
  | .MapType _ _, h => by
    simp only [flatTyB, Bool.and_eq_true] at h
    simp only [HasTyOk, h.1.2, h.2.2, Bool.and_self]
  | .BagType _, h => by simp [flatTyB] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .PropType, h => by simpa only [flatTyB] using h
theorem flatTysB_ok {ss : List ADTSort} : ∀ {ts : List Ty}, flatTysB ss ts = true →
    HasTysOk ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [flatTysB, Bool.and_eq_true] at h
    simp only [HasTysOk, flatTyB_ok h.1, flatTysB_ok h.2, Bool.and_self]
end

/-! ## The instances that a link lowers -/

/-- The kinds of the constructors of the instances that the link lowers. -/
def quotTab (R : InputRead) (L : Link) : List (Id × List Ty × Id × List LK) :=
  L.κ.filterMap fun ((c, i), _) =>
    (L.ctorKinds R c (L.instTargs R i)).map fun (s, ks) => (c, L.instTargs R i, s, ks)

theorem quotTab_in (R : InputRead) (L : Link) : InTab (L.ctorKinds R) (quotTab R L) := by
  intro c θ s ks h
  have h0 := h
  unfold Link.ctorKinds at h
  split at h
  · next c0 s0 fs hc =>
    dsimp only at h
    split at h
    · next hi =>
      simp only [Bool.and_eq_true] at hi
      obtain ⟨⟨hk, -⟩, hθ⟩ := hi
      have hθ := tysEqB_eq hθ
      cases h
      obtain ⟨c', hk⟩ := Option.isSome_iff_exists.mp hk
      exact List.mem_filterMap.mpr ⟨((c, L.nm s0 θ), c'), mem_of_lookupB hk, by
        simp only [hθ, h0, Option.map_some]⟩
    · cases h
  · cases h

/-- The instances of the datatypes of the input that the link `L` lowers. -/
def allInsts (R : InputRead) (L : Link) : List (Id × List Ty) :=
  ((L.μ.filterMap fun (T, _) => match unRich T with
    | .ADTType s tps => some (s, erase_all tps)
    | _ => none) ++
  (quotTab R L).filterMap fun (c, θ, _, _) => (ctorSort R.program c).map (·, θ)).foldl
    (fun W p => if inList W p.1 p.2 then W else W ++ [p]) []

/-- The instances of `W` whose constructors have fields of flat types, whose sorts are among them, by at
most `n` rounds of leaving out others. -/
def flatSub (P : Program) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, _ => []
  | n + 1, W =>
    let W' := W.filter fun p => allCtors P p.1 fun c => match fieldTysB P c p.2 with
      | some ts => flatTysB (pSs P) ts && detBs (inList W) ts
      | none => true
    if W'.length == W.length then W else flatSub P n W'

/-- The instances that the link `L` lowers whose fields are of flat types. -/
def quotInsts (R : InputRead) (L : Link) : List (Id × List Ty) :=
  flatSub R.program ((allInsts R L).length + 1) (allInsts R L)

/-- The instances among `es` whose constructions are typed where their fields are: those of
`quotInsts`. -/
def typedInsts (R : InputRead) (L : Link) (es : List Id) : List Id :=
  let W := quotInsts R L
  es.filter fun s => inList W (L.srt s) (L.instTargs R s)

theorem typedInsts_sub {R : InputRead} {L : Link} {es : List Id} {s : Id}
    (h : (typedInsts R L es).contains s = true) : es.contains s = true :=
  List.contains_iff_mem.mpr (List.mem_filter.mp (List.contains_iff_mem.mp h)).1

mutual
/-- More kinds have an equality that is kept if more datatypes have one. -/
theorem repKind_mono {E E' : Id → Bool} (h : ∀ s, E s = true → E' s = true) :
    ∀ {k : LK}, repKind E k = true → repKind E' k = true
  | .data s, hk => h s hk
  | .tuple ks, hk => repKinds_mono h (ks := ks) hk
  | .mset _ e, hk => repKind_mono h (k := e) hk
  | .mmap _ _ k w, hk => by
    simp only [repKind, Bool.and_eq_true] at hk ⊢; exact ⟨⟨repKind_mono h hk.1.1, repKind_mono h hk.1.2⟩, hk.2⟩
  | .int, _ | .bool, _ | .real, _ | .str, _ | .char, _ | .wrap _, _ => rfl
  | .bv _ _, hk | .sbv _, hk => hk
  | .any, hk | .prim, hk | .code _, hk | .unit, hk
  | .fn _ _, hk | .fp _ _, hk | .rm, hk | .tupd _ _, hk | .truth, hk => by simp [repKind] at hk
theorem repKinds_mono {E E' : Id → Bool} (h : ∀ s, E s = true → E' s = true) :
    ∀ {ks : List LK}, repKinds E ks = true → repKinds E' ks = true
  | [], _ => rfl
  | k :: ks, hk => by
    simp only [repKinds, Bool.and_eq_true] at hk ⊢
    exact ⟨repKind_mono h hk.1, repKinds_mono h hk.2⟩
end

end Inox.Joined
