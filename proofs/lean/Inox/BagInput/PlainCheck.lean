/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.VarKeepsOf
public import Inox.Joined.TyOkSorts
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
# A check of the types that evaluation keeps in the input

The types of `FnsTy` at the coverage, of `InKeeps.plain`, are built from the types of the
elements, the datatypes of `argSorts`, pure types and types of functions. Where the elements are
of `tyOkS` and of `eqTy`, the sorts of pure types are of the arity of those of the input and
without an equality of their own, and the primitive types of pure types are of `HasTyOk`
(`hprim`), they are of `tyOkS` with the sorts of the coverage and the instances of `argSorts`
(`tyOkS_fnsTy`), which `inPlainB` checks is closed under the unfolding of the semantics.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

theorem erase_ne_refT : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr), erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, x, u, p => by simp only [erase]; exact erase_ne_refT t x u p
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .TypeParameter _, _, _, _ | .TupleType _, _, _, _
  | .SetType _, _, _, _ | .BagType _, _, _, _ | .MapType _ _, _, _, _
  | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _ | .PropType, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

theorem erase_ne_sigmaT : ∀ (t : Ty) (ps : List Param) (u : Ty), erase t ≠ .SigmaType ps u
  | .RefinementType _ t _, ps, u => by simp only [erase]; exact erase_ne_sigmaT t ps u
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .TupleType _, _, _
  | .SetType _, _, _ | .BagType _, _, _ | .MapType _ _, _, _
  | .FunctionType _ _, _, _ | .ADTType _ _, _, _ | .PropType, _, _
  | .PiType _ _, _, _ | .SigmaType _ _, _, _ => by simp [erase]

theorem tysOkS_of_forall {ss : List ADTSort} {E okS bagS eqS : List Id}
    {eqA : Ty → Bool} {Ad : List (Id × List Ty)} : ∀ {ts : List Ty},
      (∀ t ∈ ts, tyOkS ss E okS bagS eqS eqA Ad t = true) → tysOkS ss E okS bagS eqS eqA Ad ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tysOkS, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self, tysOkS_of_forall fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    by_cases hx : a = x
    · subst hx; simp at h; subst h; exact List.mem_cons_self
    · have hb : (a == x) = false := by simpa using hx
      rw [List.lookup_cons, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_some h)

/-- Whether the element `i` of `sigOf C` may be first-order (`Sig.foElem`): any past the coverage. -/
def foAt (C : Coverage) (i : Nat) : Bool := if i < top C then C.sig.sig.foElem i else true

theorem foAt_of {C : Coverage} {i : Nat} (h : (sigOf C).foElem i = true) : foAt C i = true := by
  unfold foAt
  split
  · rename_i hl
    rwa [sigOf_foElem_lt hl] at h
  · rfl

/-- The sorts of the coverage. -/
def inOkS (C : Coverage) : List Id := C.sig.sorts.map (·.1)

/-- The instances of sorts of the datatypes of `argSorts`, and those that these and the types of the
elements of the coverage unfold to in the program. -/
def inAds (C : Coverage) (P : Program) : List (Id × List Ty) :=
  adsFor (pSs P) (pCs P) (inOkS C) [] [] (fun _ => true) ((argSorts C).map fun a => (a.2.1, a.2.2.1))
    (C.elems.map fun p => erase p.2)

/-- Whether the types of the coverage are of `tyOkS`, closed under the unfolding of the semantics in
the input, with instances of `G` for the equalities of the sorts of `argSorts`. -/
def inPlainB (C : Coverage) (R0 : InputRead) (G : List Inst) : Bool :=
  let P := R0.program
  sortsOkB P (inOkS C) [] && adtsOkS P (inOkS C) [] [] (fun _ => true) (inAds C P) && adtsEqB P G (inAds C P) &&
    (C.sig.sorts.all fun e => sortArityEq (pSs P) e.1 (e.2.1.map .TypeParameter) &&
      !Inox.Joined.sortEq (pSs P) e.1) &&
    C.elems.all fun p => tyOkS (pSs P) (progEqS P) (inOkS C) [] [] (fun _ => true) (inAds C P) (erase p.2) &&
      (!foAt C p.1 || eqTy (pSs P) (progEqS P) true (erase p.2))

/-- **Pure types are of `tyOkS`**, in a program whose primitive types are of `HasTyOk` and whose
sorts of the coverage are of `okS`, of the arity of the coverage, without an equality of their own
and not of `bagS`. -/
theorem tyOkS_pureTy {C : Coverage} {ss : List ADTSort} {E okS bagS eqS : List Id} {eqA : Ty → Bool}
    {Ad : List (Id × List Ty)} (hprim : ∀ t, PrimTy t → HasTyOk ss t = true)
    (hsorts : ∀ e ∈ C.sig.sorts, okS.contains e.1 = true ∧
      sortArityEq ss e.1 (e.2.1.map .TypeParameter) = true ∧ Inox.Joined.sortEq ss e.1 = false ∧
        bagS.contains e.1 = false)
    {ok : Ty → Prop} {R : Id → Expr → Prop} {T : Ty}
    (hp : PureTy (sigOf C).sorts ok R [] T) (he : erase T = T) :
    tyOkS ss E okS bagS eqS eqA Ad T = true := by
  induction hp with
  | int => rfl
  | bool => rfl
  | prim hpt =>
    have := hprim _ hpt
    cases hpt <;> simp_all [tyOkS]
  | tuple _ ih =>
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [tyOkS]
    exact tysOkS_of_forall fun t ht => ih t ht (erase_all_self_mem he t ht)
  | set _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    simp only [tyOkS]; exact ih he
  | tparam ha => cases ha
  | @adt s args tps ctors hs hl _ _ ih =>
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    have hm := mem_of_lookup_some (show C.sig.sorts.lookup s = some (tps, ctors) from hs)
    obtain ⟨hok, har, hse, hbg⟩ := hsorts _ hm
    simp only [tyOkS, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine .inr ⟨⟨⟨⟨hok, ?_⟩, .inl hse⟩,
      tysOkS_of_forall fun t ht => ih t ht (erase_all_self_mem he t ht)⟩, .inl hbg⟩
    rw [sortArityEq_len (ts := args) (us := tps.map .TypeParameter) (by simpa using hl)]
    exact har
  | refine => exact absurd he (erase_ne_refT _ _ _ _)
  | sigma => exact absurd he (erase_ne_sigmaT _ _ _)
  | map _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    simp only [tyOkS, Bool.and_eq_true]; exact ⟨ih1 he.1, ih2 he.2⟩

section
variable {C : Coverage} {R0 : InputRead} {G : List Inst}
  (hprim : ∀ t, PrimTy t → HasTyOk (pSs R0.program) t = true)
  (h : inPlainB C R0 G = true)
include hprim h

theorem tyOkS_pure {ok : Ty → Prop} {R : Id → Expr → Prop} {T : Ty}
    (hp : PureTy (sigOf C).sorts ok R [] T) (he : erase T = T) :
    tyOkS (pSs R0.program) (progEqS R0.program) (inOkS C) [] [] (fun _ => true) (inAds C R0.program) T = true := by
  simp only [inPlainB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hsorts⟩, -⟩ := h
  refine tyOkS_pureTy hprim (fun e he => ?_) hp he
  have := hsorts e he
  simp only [Bool.not_eq_true'] at this
  exact ⟨List.contains_iff_mem.2 (List.mem_map.2 ⟨_, he, rfl⟩), this.1, this.2, rfl⟩

theorem tyOkS_argTy {t : Ty} {k : Kind} (ha : ArgTy (sigOf C) C.names (TeOf C.elems) t k)
    (he : erase t = t) : tyOkS (pSs R0.program) (progEqS R0.program) (inOkS C) [] [] (fun _ => true) (inAds C R0.program) t = true := by
  have h' := h
  simp only [inPlainB, Bool.and_eq_true, List.all_eq_true] at h'
  obtain ⟨-, hel⟩ := h'
  induction ha with
  | elem hT =>
    have := (hel _ hT).1
    rwa [he] at this
  | refine => exact absurd he (erase_ne_refT _ _ _ _)
  | pure hp =>
    rw [he] at hp
    exact tyOkS_pure hprim h hp he
  | inst hp =>
    have hp' := inst_pure hp
    rw [he, List.map_nil] at hp'
    exact tyOkS_pure hprim h hp' he
  | bag _ hk hT ih =>
    simp only [erase, Ty.BagType.injEq] at he
    simp only [tyOkS, Bool.and_eq_true]
    refine ⟨ih he, ?_⟩
    have := (hel _ hT).2
    rw [foAt_of hk.2, Bool.not_true, Bool.false_or] at this
    rwa [he] at this
  | set _ _ _ ih =>
    simp only [erase, Ty.SetType.injEq] at he
    simp only [tyOkS]; exact ih he
  | map _ _ _ _ _ _ ih1 ih2 =>
    simp only [erase, Ty.MapType.injEq] at he
    simp only [tyOkS, Bool.and_eq_true]; exact ⟨ih1 he.1, ih2 he.2⟩
  | tupleNil => rfl
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    simp only [tyOkS, tysOkS, Bool.and_eq_true] at this ⊢
    exact ⟨ih1 he.1, this⟩

/-- **The types of `FnsTyAt` at the coverage are of `tyOkS`**, where its datatypes are of
`argSorts`. -/
theorem tyOkS_fnsTy {ok : Ty → Prop} {Gf : Ty → Kind → Prop} {D : Bool → Id → List Ty → Kind → Prop}
    (hD : ∀ b s args k, D b s args k → (b, s, args, k) ∈ argSorts C) {b : Bool}
    {t : Ty} {k : Kind} (hf : FnsTyAt (sigOf C) C.names (TeOf C.elems) ok Gf D b t k) (he : erase t = t) :
    tyOkS (pSs R0.program) (progEqS R0.program) (inOkS C) [] [] (fun _ => true) (inAds C R0.program) t = true := by
  induction hf with
  | base ha _ => exact tyOkS_argTy hprim h ha he
  | @sort _ _ s args k hs _ =>
    simp only [tyOkS, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact .inl ⟨(s, args), mem_adsFor (List.mem_map.2 ⟨_, hD _ _ _ _ hs, rfl⟩), rfl, tysBeq_refl _⟩
  | fn => rfl
  | tupleCons _ _ ih1 ih2 =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    have := ih2 (by simp only [erase]; rw [he.2])
    simp only [tyOkS, tysOkS, Bool.and_eq_true] at this ⊢
    exact ⟨ih1 he.1, this⟩

omit hprim in
/-- `inPlainB` gives a predicate closed under the unfolding of the semantics in the input. -/
theorem tyClosed_in (hG : InstsHold R0.program G) :
    TyClosed R0.program (fun t => tyOkS (pSs R0.program) (progEqS R0.program) (inOkS C) [] [] (fun _ => true) (inAds C R0.program) t = true ∧
      erase t = t) := by
  simp only [inPlainB, Bool.and_eq_true] at h
  exact tyClosed_sorts hG h.1.1.1.1 h.1.1.1.2 h.1.1.2 fun _ _ h => by cases h

end

/-- **`InKeeps` for the oracle of the encoded input, where `inPlainB` checks the types of the
coverage**, `O` admits the closures that check and lists the lambdas of the input, and the primitive types
of pure types are of `HasTyOk`. -/
theorem inKeeps_of_check {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
    {G : List Inst} {S : USig} (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects)
    (hne : R0.program ≠ Re.program)
    (hLL : LamsListed O R0.program S) (hGw : GenericWith R0.program S)
    (hcl : closedTC R0.program = true) (hIP : InterpsPure R0.program)
    (hprim : ∀ t, PrimTy t → HasTyOk (pSs R0.program) t = true)
    (hG : InstsHold R0.program G) (h : inPlainB C R0 G = true) :
    InKeeps (varOracle O C R0 Re Ls) C R0 Re (fun t =>
      tyOkS (pSs R0.program) (progEqS R0.program) (inOkS C) [] [] (fun _ => true) (inAds C R0.program) t = true ∧ erase t = t) :=
  ⟨keeps_varOracle_in_cl hO hTA hR hne hLL hGw hcl hIP (tyClosed_in h hG),
    fun _ _ hf he => ⟨tyOkS_fnsTy hprim h (fun _ _ _ _ hm => hm) hf he, he⟩⟩

end Inox.BagInput
