/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.PlainCheck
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
# A check of the types that evaluation keeps in the encoded program

`varKeeps_of_check`: `VarKeeps` for the oracle of the encoded input, at the predicate `encPlain` of
the types of `tyOkS` in the encoded program, with the sorts of the coverage, the datatypes of the
encoder (`encOkS`), the equality of the datatype of the bags of the encoder (`encEqS`), and the
instances of the sorts of `fnSorts`, encoded (`encAds`). `encPlainB` checks that
these are closed under the unfolding of the semantics, with instances of `G` for the equalities of
these instances, and that the types of the elements of the coverage are of `tyOkS` once encoded.

The types of `PosTy` resolve, at environments of `TysAt`, to types whose elements over which
quantifiers range are exactly the types of the elements of `elemsAt`: those of the coverage, or type
parameters. Their pure types are closed and the same once encoded, and their datatypes of
`fnSorts` have closed type arguments, so the rest resolve to themselves, and
bags become values of the datatype of the encoder at what the encoder makes of their elements.
These elements range over every type of `okTy`, so the equality of this datatype is taken to
evaluate at every type of `tyOkS` (`hwb`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## Types whose values compare -/

/-- The sort `s` has as many type parameters as `ts` gives. -/
def arOk (ss : List ADTSort) (s : Id) (ts : List Ty) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == ts.length
  | _ => false

mutual
/-- Types without functions, propositions, refinements or bags, whose datatypes are of the sorts
`cL`, with an equality of their own or of the sorts `eL` and `E`, at as many type arguments of
these types as they take. Their values compare (`comparable_type`, `eq_type`, `eqTy`), and they are
declared. -/
def cmpS (ss : List ADTSort) (cL eL E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .TupleType ts => cmpSs ss cL eL E ts
  | .SetType u => cmpS ss cL eL E u
  | .MapType k v => cmpS ss cL eL E k && cmpS ss cL eL E v
  | .ADTType s ts => arOk ss s ts && mem_id s cL && cmpSs ss cL eL E ts &&
      (Inox.Joined.sortEq ss s || (mem_id s eL && decide (s ∈ E)))
  | _ => false
/-- `cmpS` of each type. -/
def cmpSs (ss : List ADTSort) (cL eL E : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => cmpS ss cL eL E t && cmpSs ss cL eL E ts
end

section
variable {ss : List ADTSort} {cL eL E : List Id}

theorem arOk_len {s : Id} {ts us : List Ty} (h : ts.length = us.length) : arOk ss s ts = arOk ss s us := by
  unfold arOk; rw [h]

theorem ids_fit_of_len : ∀ {xs : List Id} {ts : List Ty}, xs.length = ts.length → ids_fit xs ts = true
  | [], _, _ => rfl
  | _ :: xs, _ :: ts, h => ids_fit_of_len (xs := xs) (ts := ts) (by simpa using h)
  | _ :: _, [], h => by simp at h

theorem same_arity_of_len : ∀ {xs : List Id} {ts : List Ty}, xs.length = ts.length →
    same_arity xs ts = true
  | [], [], _ => rfl
  | _ :: xs, _ :: ts, h => same_arity_of_len (xs := xs) (ts := ts) (by simpa using h)
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem arOk_spec {s : Id} {ts : List Ty} (h : arOk ss s ts = true) :
    ∃ nm tparams inv eq, lookup_sort ss s = .Ok (.Sort nm tparams inv eq) ∧ tparams.length = ts.length := by
  unfold arOk at h
  split at h
  · next nm tparams inv eq hl => exact ⟨nm, tparams, inv, eq, hl, by simpa using h⟩
  · cases h

theorem sort_has_equality_eq (s : Id) : sort_has_equality ss s = Inox.Joined.sortEq ss s := by
  unfold sort_has_equality Inox.Joined.sortEq
  cases lookup_sort ss s with
  | Ok a => obtain ⟨_, _, _, eq⟩ := a; cases eq <;> rfl
  | _ => rfl

mutual
theorem comparable_of_cmpS : ∀ {t : Ty}, cmpS ss cL eL E t = true → comparable_type cL t = true
  | .TupleType ts, h => by simp only [cmpS] at h; simp only [comparable_type]; exact comparables_of_cmpSs h
  | .SetType u, h => by simp only [cmpS] at h; simp only [comparable_type]; exact comparable_of_cmpS h
  | .MapType k v, h => by
    simp only [cmpS, Bool.and_eq_true] at h
    simp only [comparable_type, Bool.and_eq_true]; exact ⟨comparable_of_cmpS h.1, comparable_of_cmpS h.2⟩
  | .ADTType s ts, h => by
    simp only [cmpS, Bool.and_eq_true] at h
    simp only [comparable_type, Bool.and_eq_true]; exact ⟨h.1.1.2, comparables_of_cmpSs h.1.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ => rfl
  | .PropType, h | .BagType _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [cmpS] at h
theorem comparables_of_cmpSs : ∀ {ts : List Ty}, cmpSs ss cL eL E ts = true → comparable_types cL ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpSs, Bool.and_eq_true] at h
    simp only [comparable_types, Bool.and_eq_true]; exact ⟨comparable_of_cmpS h.1, comparables_of_cmpSs h.2⟩
end

mutual
theorem eq_type_of_cmpS : ∀ {t : Ty}, cmpS ss cL eL E t = true → eq_type ss eL true t = true
  | .TupleType ts, h => by simp only [cmpS] at h; simp only [eq_type]; exact eq_types_of_cmpSs h
  | .SetType u, h => by simp only [cmpS] at h; simp only [eq_type, Bool.true_and]; exact eq_type_of_cmpS h
  | .MapType k v, h => by
    simp only [cmpS, Bool.and_eq_true] at h
    simp only [eq_type, Bool.true_and, Bool.and_eq_true]; exact ⟨eq_type_of_cmpS h.1, eq_type_of_cmpS h.2⟩
  | .ADTType s ts, h => by
    simp only [cmpS, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨ha, -⟩, hts⟩, he⟩ := h
    simp only [eq_type, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, sort_has_equality_eq]
    rcases he with he | ⟨he, -⟩
    · exact .inl he
    · obtain ⟨nm, tparams, inv, eq, hl, hlen⟩ := arOk_spec ha
      refine .inr ⟨⟨he, ?_⟩, eq_types_of_cmpSs hts⟩
      simp only [sort_arity_fits, hl]; exact ids_fit_of_len hlen
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ => rfl
  | .PropType, h | .BagType _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [cmpS] at h
theorem eq_types_of_cmpSs : ∀ {ts : List Ty}, cmpSs ss cL eL E ts = true → eq_types ss eL true ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpSs, Bool.and_eq_true] at h
    simp only [eq_types, Bool.and_eq_true]; exact ⟨eq_type_of_cmpS h.1, eq_types_of_cmpSs h.2⟩
end

mutual
theorem declared_of_cmpS : ∀ {t : Ty}, cmpS ss cL eL E t = true → declared_type ss t = true
  | .TupleType ts, h => by simp only [cmpS] at h; simp only [declared_type]; exact declareds_of_cmpSs h
  | .SetType u, h => by simp only [cmpS] at h; simp only [declared_type]; exact declared_of_cmpS h
  | .MapType k v, h => by
    simp only [cmpS, Bool.and_eq_true] at h
    simp only [declared_type, Bool.and_eq_true]; exact ⟨declared_of_cmpS h.1, declared_of_cmpS h.2⟩
  | .ADTType s ts, h => by
    simp only [cmpS, Bool.and_eq_true] at h
    obtain ⟨nm, tparams, inv, eq, hl, hlen⟩ := arOk_spec h.1.1.1
    simp only [declared_type, hl, Bool.and_eq_true]
    exact ⟨same_arity_of_len hlen, declareds_of_cmpSs h.1.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ => rfl
  | .PropType, h | .BagType _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [cmpS] at h
theorem declareds_of_cmpSs : ∀ {ts : List Ty}, cmpSs ss cL eL E ts = true → declared_types ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpSs, Bool.and_eq_true] at h
    simp only [declared_types, Bool.and_eq_true]; exact ⟨declared_of_cmpS h.1, declareds_of_cmpSs h.2⟩
end

mutual
theorem eqTy_of_cmpS : ∀ {t : Ty}, cmpS ss cL eL E t = true → eqTy ss E true t = true
  | .TupleType ts, h => by simp only [cmpS] at h; simp only [eqTy]; exact eqTys_of_cmpSs h
  | .SetType u, h => by simp only [cmpS] at h; simp only [eqTy, Bool.true_and]; exact eqTy_of_cmpS h
  | .MapType k v, h => by
    simp only [cmpS, Bool.and_eq_true] at h
    simp only [eqTy, Bool.true_and, Bool.and_eq_true]; exact ⟨eqTy_of_cmpS h.1, eqTy_of_cmpS h.2⟩
  | .ADTType s ts, h => by
    simp only [cmpS, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨ha, -⟩, hts⟩, he⟩ := h
    simp only [eqTy, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    rcases he with he | ⟨-, he⟩
    · exact .inl he
    · obtain ⟨nm, tparams, inv, eq, hl, hlen⟩ := arOk_spec ha
      refine .inr ⟨⟨he, ?_⟩, eqTys_of_cmpSs hts⟩
      simp only [Inox.Joined.sortArity, hl, hlen, Nat.le_refl, decide_true]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ => rfl
  | .PropType, h | .BagType _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [cmpS] at h
theorem eqTys_of_cmpSs : ∀ {ts : List Ty}, cmpSs ss cL eL E ts = true → eqTys ss E true ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpSs, Bool.and_eq_true] at h
    simp only [eqTys, Bool.and_eq_true]; exact ⟨eqTy_of_cmpS h.1, eqTys_of_cmpSs h.2⟩
end

end

/-- The sorts of the coverage, then the datatypes of the encoder. -/
def encOkS (C : Coverage) : List Id := inOkS C ++ [C.names.wbag, C.names.bag]

/-- The datatype of the bags of the encoder, which has an equality of its own. -/
def encEqS (C : Coverage) : List Id := [C.names.wbag]

/-- `cmpS` with the sorts that compare and that have an equality in the program `P`. -/
def cmpOkE (P : Program) (u : Ty) : Bool :=
  cmpS (pSs P) (TypeOfSubst.progCmp P) (eq_sorts (TypeOfSubst.progCs P) (pSs P) true)
    (eqSorts (pCs P) (pSs P) true) u

/-- The instances of sorts of the datatypes of `fnSorts`, encoded, and those that
these and the types of the elements of the coverage, encoded, unfold to in the program. -/
def encAds (C : Coverage) (P : Program) : List (Id × List Ty) :=
  adsFor (pSs P) (pCs P) (encOkS C) [] (encEqS C) (fun u => cmpOkE P (erase u))
    (C.fnSorts.map fun a => (a.1, encTys C.names a.2.1))
    (C.elems.map fun p => encTy C.names (erase p.2))

/-- The types of `tyOkS` in the encoded program, of `encOkS`, `encEqS` with type arguments of
`cmpOkE`, and `encAds`. -/
def encOk (C : Coverage) (Re : InputRead) (t : Ty) : Bool :=
  tyOkS (pSs Re.program) (progEqS Re.program) (encOkS C) [] (encEqS C) (fun u => cmpOkE Re.program (erase u)) (encAds C Re.program) t

/-- What `VarKeeps` is at: the types without refinements of `encOk`. -/
def encPlain (C : Coverage) (Re : InputRead) (t : Ty) : Prop := erase t = t → encOk C Re t = true

/-- Whether the sorts of the coverage and the datatype of the bags of the encoder are of `cmpOkE`
at their type parameters, and the types of the elements of the coverage that bags hold are too,
once encoded. -/
def encCmpB (C : Coverage) (Re : InputRead) : Bool :=
  let P := Re.program
  (C.sig.sorts.all fun e => arOk (pSs P) e.1 (e.2.1.map .TypeParameter) &&
    mem_id e.1 (TypeOfSubst.progCmp P) && (Inox.Joined.sortEq (pSs P) e.1 ||
      (mem_id e.1 (eq_sorts (TypeOfSubst.progCs P) (pSs P) true) &&
        decide (e.1 ∈ eqSorts (pCs P) (pSs P) true)))) &&
    (arOk (pSs P) C.names.wbag [.TypeParameter C.names.T] && mem_id C.names.wbag (TypeOfSubst.progCmp P) &&
      Inox.Joined.sortEq (pSs P) C.names.wbag) &&
    C.elems.all fun p => !foAt C p.1 || cmpOkE P (encTy C.names (erase p.2))

/-- Whether the types of `encOk` are closed under the unfolding of the semantics in the encoded
program, with instances of `G` for the equalities of `encAds`, the sorts of the coverage have the
arities of the coverage and no equality of their own there, the datatype of the bags of the encoder
has one type parameter, the instances of `fnSorts` are closed, and the types of the
elements of the coverage are of `encOk` once encoded. -/
def encPlainB (C : Coverage) (Re : InputRead) (G : List Inst) : Bool :=
  let P := Re.program
  sortsOkB P (encOkS C) [] && adtsOkS P (encOkS C) [] (encEqS C) (fun u => cmpOkE P (erase u)) (encAds C P) &&
    adtsEqB P G (encAds C P) &&
    (C.sig.sorts.all fun e => sortArityEq (pSs P) e.1 (e.2.1.map .TypeParameter) &&
      !Inox.Joined.sortEq (pSs P) e.1) &&
    sortArityEq (pSs P) C.names.wbag [.TypeParameter C.names.T] &&
    (C.fnSorts.all fun a => Lowered.closedTys a.2.1) &&
    (C.elems.all fun p => encOk C Re (encTy C.names (erase p.2))) && encCmpB C Re

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

theorem resolve_tupleT (ts : List Ty) : O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := by
  rw [hO.resolve]

theorem resolve_bagT (t : Ty) : O.resolve tys (.BagType t) = .BagType (O.resolve tys t) := by
  rw [hO.resolve]

theorem resolve_setT (t : Ty) : O.resolve tys (.SetType t) = .SetType (O.resolve tys t) := by
  rw [hO.resolve]

theorem resolve_mapT (t u : Ty) :
    O.resolve tys (.MapType t u) = .MapType (O.resolve tys t) (O.resolve tys u) := by
  rw [hO.resolve]

theorem resolve_fnT (ts : List Ty) (u : Ty) :
    O.resolve tys (.FunctionType ts u) = .FunctionType (O.resolve_all tys ts) (O.resolve tys u) := by
  rw [hO.resolve]

theorem resolve_all_nilT : O.resolve_all tys [] = [] := by rw [hO.resolve_all]

theorem resolve_all_consT (t : Ty) (ts : List Ty) :
    O.resolve_all tys (t :: ts) = O.resolve tys t :: O.resolve_all tys ts := by
  rw [hO.resolve_all]

end

theorem cmpSs_of_forall {ss : List ADTSort} {cL eL E : List Id} : ∀ {ts : List Ty},
    (∀ t ∈ ts, cmpS ss cL eL E t = true) → cmpSs ss cL eL E ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpSs, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self, cmpSs_of_forall fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- Pure types are of `cmpOkE` where the sorts of the coverage are. -/
theorem cmpOkE_pureTy {C : Coverage} {P : Program}
    (hsorts : ∀ e ∈ C.sig.sorts, (arOk (pSs P) e.1 (e.2.1.map .TypeParameter) &&
      mem_id e.1 (TypeOfSubst.progCmp P) && (Inox.Joined.sortEq (pSs P) e.1 ||
        (mem_id e.1 (eq_sorts (TypeOfSubst.progCs P) (pSs P) true) &&
          decide (e.1 ∈ eqSorts (pCs P) (pSs P) true)))) = true)
    {ok : Ty → Prop} {R : Id → Expr → Prop} {T : Ty}
    (hp : PureTy (sigOf C).sorts ok R [] T) (he : erase T = T) : cmpOkE P T = true := by
  unfold cmpOkE
  induction hp with
  | int => rfl
  | bool => rfl
  | prim hpt => cases hpt <;> rfl
  | tuple _ ih =>
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [cmpS]
    exact cmpSs_of_forall fun t ht => ih t ht (erase_all_self_mem he t ht)
  | set _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    simp only [cmpS]; exact ih he
  | tparam ha => cases ha
  | @adt s args tps ctors hs hl _ _ ih =>
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    have hm := mem_of_lookup_some (show C.sig.sorts.lookup s = some (tps, ctors) from hs)
    have := hsorts _ hm
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨har, hmem⟩, heq⟩ := this
    simp only [cmpS, Bool.and_eq_true]
    refine ⟨⟨⟨?_, hmem⟩, cmpSs_of_forall fun t ht => ih t ht (erase_all_self_mem he t ht)⟩, heq⟩
    rw [arOk_len (us := tps.map .TypeParameter) (by simpa using hl)]
    exact har
  | refine => exact absurd he (erase_ne_refT _ _ _ _)
  | sigma => exact absurd he (erase_ne_sigmaT _ _ _)
  | map _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    simp only [cmpS, Bool.and_eq_true]; exact ⟨ih1 he.1, ih2 he.2⟩

section
variable {O : Oracle} (hO : O.Sound) {C : Coverage} {Re : InputRead} {G : List Inst}
  (h : encPlainB C Re G = true)
  {Te : Types} {tys tys' : List TypeBinding}
  (hT : TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
include hO h hT

/-- **The types of arguments resolve to types of `cmpOkE`, erased and encoded**, where the elements
that bags hold are. -/
theorem cmpOkE_argTy {t : Ty} {k : Kind} (ha : ArgTy (sigOf C) C.names (TeOf Te) t k)
    (he : erase t = t) : cmpOkE Re.program (encTy C.names (erase (O.resolve tys t))) = true := by
  have h' := h
  simp only [encPlainB, encCmpB, Bool.and_eq_true, List.all_eq_true] at h'
  obtain ⟨-, ⟨⟨hsorts, hwb⟩, hel⟩⟩ := h'
  induction ha with
  | @elem i t k hTe hq hk =>
    rw [← erase_erase (O.resolve tys t), hT.1 i t hTe]
    simp only [sigOf] at hq
    unfold quantOf at hq
    unfold elemsAt
    split at hq
    · rename_i hlt
      simp only [hlt, ↓reduceIte]
      unfold Input.elemTy
      cases hl : C.elems.lookup i with
      | none => rfl
      | some u =>
        simp only [Option.getD_some]
        have := hel _ (mem_of_lookup_some hl)
        rwa [foAt_of hk.2, Bool.not_true, Bool.false_or] at this
    · rename_i hlt
      simp only [hlt, ↓reduceIte]
      revert hq
      unfold elemsAt
      simp only [hlt, ↓reduceIte]
      generalize (if noBag C.names (erase (elemCode C i)) = true then erase (elemCode C i)
        else .IntegerType) = u
      intro hq
      cases u <;> simp only [isTParam, Bool.and_false, Bool.false_and, Bool.false_eq_true] at hq
      rfl
  | refine => exact absurd he (erase_ne_refT _ _ _ _)
  | pure hp hc hen =>
    rw [resolve_closed hO tys _ hc, he, hen]
    rw [he] at hp
    exact cmpOkE_pureTy (fun e hm => by simp only [Bool.and_eq_true]; exact hsorts e hm) hp he
  | inst hp hc hen =>
    rw [resolve_closed hO tys _ hc, he, hen]
    have hp' := inst_pure hp
    rw [he, List.map_nil] at hp'
    exact cmpOkE_pureTy (fun e hm => by simp only [Bool.and_eq_true]; exact hsorts e hm) hp' he
  | bag _ _ _ ih =>
    simp only [erase, Ty.BagType.injEq] at he
    rw [resolve_bagT hO]
    simp only [erase, encTy, cmpOkE, cmpS, cmpSs, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true] at hwb ih ⊢
    exact ⟨⟨⟨(arOk_len rfl).trans hwb.1.1, hwb.1.2⟩, ih he⟩, .inl hwb.2⟩
  | set _ _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    rw [resolve_setT hO]
    simp only [erase, encTy, cmpOkE, cmpS] at ih ⊢; exact ih he
  | map _ _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    rw [resolve_mapT hO]
    simp only [erase, encTy, cmpOkE, cmpS, Bool.and_eq_true] at ih1 ih2 ⊢; exact ⟨ih1 he.1, ih2 he.2⟩
  | tupleNil =>
    rw [resolve_tupleT hO, resolve_all_nilT hO]; rfl
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [erase, erase_all, encTy, encTys, cmpOkE, cmpS, cmpSs, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩

end

section
variable {O : Oracle} (hO : O.Sound) {C : Coverage} {Re : InputRead} {G : List Inst}
  (hprim : ∀ t, PrimTy t → HasTyOk (pSs Re.program) t = true)
  (h : encPlainB C Re G = true)
  {Te : Types} {tys tys' : List TypeBinding}
  (hT : TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
include hO hprim h hT

theorem encOk_argTy {t : Ty} {k : Kind} (ha : ArgTy (sigOf C) C.names (TeOf Te) t k)
    (he : erase t = t) : encOk C Re (encTy C.names (O.resolve tys t)) = true := by
  have h' := h
  simp only [encPlainB, Bool.and_eq_true, List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨-, hsorts⟩, hwb⟩, -⟩, hel⟩, -⟩ := h'
  induction ha with
  | @elem i t k hTe hq _ =>
    have hr := hT.2.2.2 i t hTe hq
    have he' := hT.1 i t hTe
    rw [hr] at he' ⊢
    simp only [sigOf] at hq
    unfold quantOf at hq
    unfold elemsAt at he' ⊢
    split at hq
    · rename_i hlt
      simp only [hlt, ↓reduceIte] at he' ⊢
      unfold Input.elemTy at he' ⊢
      cases hl : C.elems.lookup i with
      | none => rfl
      | some u =>
        rw [hl] at he'
        simp only [Option.getD_some] at he' ⊢
        have := hel _ (mem_of_lookup_some hl)
        rwa [he'] at this
    · rename_i hlt
      simp only [hlt, ↓reduceIte] at he' ⊢
      revert hq
      unfold elemsAt
      simp only [hlt, ↓reduceIte]
      generalize (if noBag C.names (erase (elemCode C i)) = true then erase (elemCode C i)
        else .IntegerType) = u
      intro hq
      cases u <;> simp only [isTParam, Bool.and_false, Bool.false_and, Bool.false_eq_true] at hq
      rfl
  | refine => exact absurd he (erase_ne_refT _ _ _ _)
  | pure hp hc hen =>
    rw [resolve_closed hO tys _ hc, hen]
    rw [he] at hp
    refine tyOkS_pureTy hprim (fun e hm => ?_) hp he
    have := hsorts e hm
    simp only [Bool.not_eq_true'] at this
    exact ⟨List.contains_iff_mem.2 (List.mem_append_left _ (List.mem_map.2 ⟨_, hm, rfl⟩)),
      this.1, this.2, rfl⟩
  | inst hp hc hen =>
    rw [resolve_closed hO tys _ hc, hen]
    have hp' := inst_pure hp
    rw [he, List.map_nil] at hp'
    refine tyOkS_pureTy hprim (fun e hm => ?_) hp' he
    have := hsorts e hm
    simp only [Bool.not_eq_true'] at this
    exact ⟨List.contains_iff_mem.2 (List.mem_append_left _ (List.mem_map.2 ⟨_, hm, rfl⟩)),
      this.1, this.2, rfl⟩
  | bag ha hk hTe ih =>
    simp only [erase, Ty.BagType.injEq] at he
    rw [resolve_bagT hO]
    simp only [encTy, encOk, tyOkS, tysOkS, Bool.or_eq_true, Bool.and_eq_true, Bool.and_true]
    refine .inr ⟨⟨⟨⟨?_, ?_⟩, .inr ⟨?_, ?_⟩⟩, ih he⟩, .inl rfl⟩
    · simp [encOkS]
    · exact (sortArityEq_len rfl).trans hwb
    · simp [encEqS]
    · simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [erase_enc]
      exact cmpOkE_argTy hO h hT ha he
  | set _ _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    rw [resolve_setT hO]
    simp only [encTy, encOk, tyOkS] at ih ⊢; exact ih he
  | map _ _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    rw [resolve_mapT hO]
    simp only [encTy, encOk, tyOkS, Bool.and_eq_true] at ih1 ih2 ⊢; exact ⟨ih1 he.1, ih2 he.2⟩
  | tupleNil =>
    rw [resolve_tupleT hO, resolve_all_nilT hO]; rfl
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [encTy, encTys, encOk, tyOkS, tysOkS, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩

omit hprim hT in
theorem encOk_sort {s : Id} {args : List Ty} {k : Kind} (hm : (s, args, k) ∈ C.fnSorts) :
    encOk C Re (encTy C.names (O.resolve tys (.ADTType s args))) = true := by
  simp only [encPlainB, Bool.and_eq_true, List.all_eq_true] at h
  have hc := h.1.1.2 _ hm
  rw [Lowered.resolve_closed hO tys (t := .ADTType s args) (by simpa [Lowered.closedTy] using hc)]
  simp only [encTy, encOk, tyOkS, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact .inl ⟨(s, encTys C.names args), mem_adsFor (List.mem_map.2 ⟨_, hm, rfl⟩), rfl, tysBeq_refl _⟩

omit hprim h hT in
theorem encOk_fn {ts : List Ty} {u : Ty} :
    encOk C Re (encTy C.names (O.resolve tys (.FunctionType ts u))) = true := by
  rw [resolve_fnT hO]; rfl

theorem encOk_fnsTy {ok : Ty → Prop} {Gf : Ty → Kind → Prop} {D : Bool → Id → List Ty → Kind → Prop}
    (hD : ∀ b s args k, D b s args k → (b, s, args, k) ∈ argSorts C) {b : Bool} {t : Ty} {k : Kind}
    (hf : FnsTyAt (sigOf C) C.names (TeOf Te) ok Gf D b t k) (he : erase t = t) :
    encOk C Re (encTy C.names (O.resolve tys t)) = true := by
  induction hf with
  | base ha _ => exact encOk_argTy hO hprim h hT ha he
  | sort hs _ => exact encOk_sort hO h (argSorts_fnSorts (hD _ _ _ _ hs))
  | fn => exact encOk_fn hO
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [encTy, encTys, encOk, tyOkS, tysOkS, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩

/-- **The types of `PosTy` resolve to types of `encOk` once encoded**, where its datatypes are of
`fnSorts`. -/
theorem encOk_posTy {ok : Ty → Prop} {F : Kind → Prop} {X Gf : Ty → Kind → Prop}
    {Y : Bool → Id → List Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hY : ∀ b s args k, Y b s args k → (b, s, args, k) ∈ argSorts C)
    (hD : ∀ s args k, D s args k → (s, args, k) ∈ C.fnSorts) {t : Ty} {k : Kind}
    (hp : PosTy (sigOf C) C.names (TeOf Te) ok F X Y Gf D t k) (he : erase t = t) :
    encOk C Re (encTy C.names (O.resolve tys t)) = true := by
  induction hp with
  | base hf _ _ => exact encOk_fnsTy hO hprim h hT hY hf he
  | sort hs => exact encOk_sort hO h (hD _ _ _ hs)
  | fn => exact encOk_fn hO
  | drop => exact encOk_fn hO
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    rw [resolve_tupleT hO] at this ⊢
    rw [resolve_all_consT hO]
    simp only [encTy, encTys, encOk, tyOkS, tysOkS, Bool.and_eq_true] at this ih1 ⊢
    exact ⟨ih1 he.1, this⟩
  | set _ _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    rw [resolve_setT hO]
    simp only [encTy, encOk, tyOkS] at ih ⊢; exact ih he
  | map _ _ _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    rw [resolve_mapT hO]
    simp only [encTy, encOk, tyOkS, Bool.and_eq_true] at ih1 ih2 ⊢; exact ⟨ih1 he.1, ih2 he.2⟩

end

/-- `encPlainB` gives a predicate closed under the unfolding of the semantics in the encoded
program, where the equality of the datatype of the bags of the encoder evaluates at the types of
`encOk`. -/
theorem tyClosed_enc {C : Coverage} {Re : InputRead} {G : List Inst} (hG : InstsHold Re.program G)
    (h : encPlainB C Re G = true)
    (hwb : ∀ ts, (ts.all fun u => cmpOkE Re.program (erase u)) = true →
      tysOkS (pSs Re.program) (progEqS Re.program) (encOkS C) [] (encEqS C) (fun u => cmpOkE Re.program (erase u)) (encAds C Re.program) ts = true →
      erase_all ts = ts → ∀ c Fs, ctorTys (pCs Re.program) (pSs Re.program) C.names.wbag ts c = some Fs →
        EqEv Re.program C.names.wbag ts Fs) :
    TyClosed Re.program (fun t => encOk C Re t = true ∧ erase t = t) := by
  simp only [encPlainB, Bool.and_eq_true] at h
  refine tyClosed_sorts hG h.1.1.1.1.1.1.1 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 fun s ts hs ha _ => ?_
  simp only [encEqS, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hs
  subst hs
  exact fun h => hwb ts ha h.1 h.2

/-- **`VarKeeps` for the oracle of the encoded input, where `encPlainB` checks the types of the
coverage**, `O` admits the closures that check and lists the lambdas of the encoded program, its primitive
types are of `HasTyOk`, and the equality of the datatype of the bags of the encoder evaluates at
the types of `encOk`. -/
theorem varKeeps_of_check {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
    {G : List Inst} {S : USig} (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects)
    (hne : R0.program ≠ Re.program)
    (hS : Re.SigAgree S)
    (hLs : lamsListedB Re Ls = true) (hGw : GenericWith Re.program S)
    (hcl : closedTC Re.program = true) (hIP : InterpsPure Re.program)
    (hprim : ∀ t, PrimTy t → HasTyOk (pSs Re.program) t = true)
    (hG : InstsHold Re.program G) (h : encPlainB C Re G = true)
    (hwb : ∀ ts, (ts.all fun u => cmpOkE Re.program (erase u)) = true →
      tysOkS (pSs Re.program) (progEqS Re.program) (encOkS C) [] (encEqS C) (fun u => cmpOkE Re.program (erase u)) (encAds C Re.program) ts = true →
      erase_all ts = ts → ∀ c Fs, ctorTys (pCs Re.program) (pSs Re.program) C.names.wbag ts c = some Fs →
        EqEv Re.program C.names.wbag ts Fs) :
    VarKeeps (varOracle O C R0 Re Ls) C R0 Re (encPlain C Re) :=
  have hK := keeps_varOracle_cl (C := C) hO hTA hR hne hS hLs hGw hcl hIP (tyClosed_enc hG h hwb)
  ⟨⟨fun t he hp => hK.typed t he ⟨hp he, he⟩, hK.apply⟩,
    fun _ _ _ hT _ _ hp he _ => encOk_fnsTy (varOracle_sound hO hTA hR hne) hprim h hT (fun _ _ _ _ hm => hm) hp he,
    fun _ _ _ hT _ _ hp he _ => encOk_posTy (varOracle_sound hO hTA hR hne) hprim h hT
      (fun _ _ _ _ hm => hm) (fun _ _ _ hm => hm) hp he⟩

end Inox.BagInput
