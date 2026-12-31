/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Input
public import Inox.KeyTypes
public import Inox.SameAlike
public import Inox.FnsData
public import Inox.FnAdmit
public import Inox.CoverageMove
public import Inox.AsmApply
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
# The types of functions that the quantifiers of an input range over

The checks of a coverage of a certificate give that the types that quantifiers range over and that may hold
functions are of `FnsTy` (`fnTyCheck_sound`), and that the encoded program admits the functions that encode one
of the input at these types, and no others (`Coverage.admits`).
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

theorem partCheck_sound {Te : Types} {own prs : List Nat} {ok okp : Nat → Prop} (h : ∀ i ∈ own, ok i)
    (hp : ∀ i ∈ prs, okp i) {t : Ty} (hc : partCheck Te own prs t = true) : PartOk (TeOf Te) ok okp t := by
  simp only [partCheck, Bool.and_eq_true] at hc
  have key : ∀ {l : List Nat} {q : Nat → Prop} {A : Ty}, (∀ i ∈ l, q i) →
      (Te.all fun p => tyNe p.2 A || l.contains p.1) = true → ∀ i, TeOf Te i A → q i := fun hq hc i hi => by
    have := List.all_eq_true.1 hc _ hi
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this
    rcases this with h1 | h1
    · rw [tyNe_self] at h1; cases h1
    · exact hq _ h1
  refine ⟨key hp hc.1, fun A e => ?_⟩
  subst e
  exact key h hc.2

theorem partsCheck_sound {Te : Types} {own prs : List Nat} {ok okp : Nat → Prop} (h : ∀ i ∈ own, ok i)
    (hp : ∀ i ∈ prs, okp i) :
    ∀ (n : Nat) {t : Ty}, sizeOf t < n → partsCheck Te own prs t = true → PartsOf (PartOk (TeOf Te) ok okp) t
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, hc => by
    unfold partsCheck at hc
    unfold PartsOf
    split at hc
    · exact partCheck_sound h hp hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨partCheck_sound h hp hc.1, partsCheck_sound h hp n (by simp at hn; omega) hc.2⟩
    · simp only [Bool.and_eq_true] at hc
      exact ⟨partCheck_sound h hp hc.1, partsCheck_sound h hp n (by simp at hn; omega) hc.2⟩
    · simp only [Bool.and_eq_true] at hc
      exact ⟨partCheck_sound h hp hc.1, partsCheck_sound h hp n (by simp at hn; omega) hc.2.1,
        partsCheck_sound h hp n (by simp at hn; omega) hc.2.2⟩
    · exact partCheck_sound h hp hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨partCheck_sound h hp hc.1, partsCheck_sound h hp n (by simp at hn; omega) hc.2.1,
        partsCheck_sound h hp n (by simp at hn ⊢; omega) hc.2.2⟩
    · have := partCheck_sound h hp hc
      split <;> simp_all

section
variable {O : Oracle} {N : Names} {Q : Nat → Bool} {T0 : Nat → Ty} {Te : Types} {tys tys' : List TypeBinding}

theorem elemAt_eq (hO : O.Sound) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {t u : Ty}
    (h : elemAt T0 Te t = some u) (hx : erase (O.resolve tys t) = O.resolve tys t) : O.resolve tys t = u := by
  unfold elemAt at h
  split at h
  · next hc => cases h; exact resolve_closed hO _ _ hc
  · obtain ⟨⟨i, t'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some hf
    cases tyEq_eq this
    rw [← hx]
    exact hT.1 i _ (List.mem_of_find?_eq_some hf)

theorem atTy_of_elemAt {t u : Ty} (h : elemAt T0 Te t = some u) : atTy T0 Te t = u := by
  unfold atTy
  split <;> simp [h]

theorem getD_eq (hO : O.Sound) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {t v : Ty}
    (hx : erase (O.resolve tys t) = O.resolve tys t)
    (h : O.resolve tys t = v) : O.resolve tys t = (elemAt T0 Te t).getD v := by
  cases he : elemAt T0 Te t with
  | none => exact h
  | some u => exact elemAt_eq hO hT he hx

theorem consTy_eq (hO : O.Sound) (t : Ty) (ts : List Ty) :
    O.resolve tys (.TupleType (t :: ts)) =
      consTy (O.resolve tys t) (O.resolve tys (.TupleType ts)) := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  rw [e, e, hO.resolve_all]
  rfl

/-- What an environment makes of a type of `ArgTy`, where it makes an erased type of it, from what
it makes of the types of elements. -/
theorem atTy_arg (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys')
    {S : Sig} {t : Ty} {k : Kind} (h : ArgTy S N (TeOf Te) t k)
    (hx : erase (O.resolve tys t) = O.resolve tys t) : O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | @elem i t k h _ _ =>
    have : ∃ u, elemAt T0 Te t = some u := by
      unfold elemAt
      split
      · exact ⟨_, rfl⟩
      · refine Option.isSome_iff_exists.1 ?_
        rw [Option.isSome_map, List.find?_isSome]
        exact ⟨_, h, hr _ h⟩
    obtain ⟨u, hu⟩ := this
    rw [elemAt_eq hO hT hu hx, atTy_of_elemAt hu]
  | pure _ hc _ | inst _ hc _ _ _ =>
    rw [resolve_closed hO _ _ hc]
    exact (atTy_of_elemAt (by simp [elemAt, hc])).symm
  | refine _ _ =>
    rw [hO.resolve] at hx
    exact absurd hx (erase_ne_refine _)
  | bag _ _ _ ih =>
    have hx1 := hx
    rw [hO.resolve] at hx1
    simp only [erase, Ty.BagType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [hO.resolve]; simp only [ih hx1])
  | set _ _ _ ih =>
    have hx1 := hx
    rw [hO.resolve] at hx1
    simp only [erase, Ty.SetType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [hO.resolve]; simp only [ih hx1])
  | map _ _ _ _ _ _ ih ih' =>
    have hx1 := hx
    rw [hO.resolve] at hx1
    simp only [erase, Ty.MapType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [hO.resolve]; simp only [ih hx1.1, ih' hx1.2])
  | tupleNil =>
    have h : elemAt T0 Te (.TupleType []) = some (.TupleType []) := by
      simp [elemAt, closedTy, closedTys]
    rw [elemAt_eq hO hT h hx, atTy_of_elemAt h]
  | @tupleCons t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])

/-- What an environment makes of a type of `FnsTy`, where it makes an erased type of it, from what it
makes of the types of elements, where it leaves the sorts of the type as they are. -/
theorem atTy_eq (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys')
    {S : Sig} {ok : Ty → Prop}
    {G : Ty → Kind → Prop} {D : Bool → Id → List Ty → Kind → Prop}
    (hD : ∀ b s args k, D b s args k → O.resolve tys (.ADTType s args) = .ADTType s args)
    {b : Bool} {t : Ty} {k : Kind} (h : FnsTyAt S N (TeOf Te) ok G D b t k)
    (hx : erase (O.resolve tys t) = O.resolve tys t) :
    O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | base h _ => exact atTy_arg hO hr hT h hx
  | sort h _ => rw [atTy] <;> first | exact getD_eq hO hT hx (hD _ _ _ _ h) | (intros; simp_all)
  | @fn _ ts u _ _ _ _ _ _ ih ihu =>
    have hx' := hx
    rw [hO.resolve] at hx'
    simp only [erase, Ty.FunctionType.injEq] at hx'
    have h1 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.1]
    rw [atTy]
    refine getD_eq hO hT hx ?_
    rw [← ih h1, ← ihu hx'.2]
    rw [e, hO.resolve]
    rfl
  | @tupleCons _ t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])

end

/-- `FnsTyAt` at a signature with more elements. -/
theorem _root_.Inox.Encoded.FnsTyAt.move {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
    {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool} {fe : Nat → Bool} {un : Id → List Nat → Option (List Kind × Kind)}
    {lt : (Nat → Ty → Prop) → List Ty → List Kind → Prop} {et : (Nat → Ty) → Prop} {ky : (Nat → Ty → Prop) → Kind → Ty → Prop} {er : Id → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot fe un lt et ky er) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {G : Ty → Kind → Prop} {D : Bool → Id → List Ty → Kind → Prop} {b : Bool} {t : Ty}
    {k : Kind} (h : FnsTyAt S N Te ok G D b t k) : FnsTyAt (S.withElems ek fa ta qt fu fl tot fe un lt et ky er) N Te ok G D b t k := by
  induction h with
  | base h ho => exact .base (h.move hX) ho
  | sort h hb => exact .sort h hb
  | fn hg hc _ _ ih ihu => exact .fn hg (fun h => (hc h).move hX) ih ihu
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

theorem fnTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own prs : List Nat}
    {G : List (Ty × Kind)} {F : List (Bool × Id × List Ty × Kind)} {ok okp : Nat → Prop} (h : ∀ i ∈ own, ok i)
    (hp : ∀ i ∈ prs, okp i) :
    ∀ (n : Nat) {b : Bool} {t : Ty} {k : Kind}, sizeOf t < n → fnTyCheck N S T0 Te own prs G F b t k = true →
      FnsTyAt S.sig N (TeOf Te) (PartOk (TeOf Te) ok okp)
        (fun t k => (atTy T0 Te t, k) ∈ G) (fun b s args k => (b, s, args, k) ∈ F) b t k
  | 0, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, t, k, hn, hc => by
    rw [fnTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (argTyCheck_sound _ (Nat.lt_succ_self _) hc.1)
        (fun hb => partsCheck_sound h hp _ (Nat.lt_succ_self _) (by simpa only [hb, Bool.not_true, Bool.false_or] using hc.2))
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨b', s', args', k'⟩, hm, ⟨⟨rfl, ha⟩, hk⟩, hb⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm fun h => by simpa only [h, Bool.not_true, Bool.false_or] using hb
      · next ts u ks k =>
        simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨⟨t', k'⟩, hm, ht, hk⟩, hcmp⟩, h1⟩, h2⟩ := hc
        cases tyEq_eq ht
        cases kindEq_eq hk
        refine .fn hm (fun hks => ?_) (fnTyCheck_sound h hp n (by have := size_ty_pos u; simp at hn ⊢; omega) h1)
          (fnTyCheck_sound h hp n (by have := size_pos ts; simp at hn; omega) h2)
        rcases hcmp with hcmp | hcmp
        · rw [hks] at hcmp; cases hcmp
        · exact argTyCheck_sound _ (Nat.lt_succ_self _) hcmp
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (fnTyCheck_sound h hp n (by simp at hn; omega) hc.1)
          (fnTyCheck_sound h hp n (by simp at hn ⊢; omega) hc.2)
      · cases hc

theorem _root_.Inox.Encoded.FieldsEnc.mono_field {N : Names} {pred : Kind → Id → Expr → Expr → Prop}
    {field field' : Ty → Kind → Prop} {tps : List Id} {args : List Ty} {ps ps' : List Param}
    {ks : List Kind} (hf : ∀ T k, field T k → field' T k) (h : FieldsEnc N pred field tps args ps ps' ks) :
    FieldsEnc N pred field' tps args ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons h hf' _ ih => exact .cons h (hf _ _ hf') ih

theorem dataCheck_sound {base : Ty → Kind → Bool} {B : Ty → Kind → Prop}
    (h : ∀ t k, base t k = true → B t k) {F : List (Id × List Ty × Kind)} :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → dataCheck base F t k = true →
      DataTy B (fun s args k => (s, args, k) ∈ F) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [dataCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact .base (h _ _ hc)
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨s', args', k'⟩, hm, ⟨rfl, ha⟩, hk⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (dataCheck_sound h n (by simp at hn; omega) hc.1)
          (dataCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · cases hc

/-- A type of functions of a coverage, in environments that make the types of elements theirs. -/
def Coverage.FnsAt (C : Coverage) (O : Oracle) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) : Prop :=
  (t, k) ∈ C.fnKinds ∧ erase t = t ∧
    ∃ (Te : Types) (tys tys' : List TypeBinding) (ts : List Ty) (u : Ty) (ks : List Kind) (k' : Kind),
      TysAt O C.names S.quant (TeOf Te) T0 tys tys' ∧ k = .fn ks k' ∧
        t = O.resolve tys (.FunctionType ts u) ∧ (S.cmpArgs ks = true →
          ArgTy S C.names (TeOf Te) (.TupleType ts) (.tuple ks))

/-- Programs with the same functions have the same function types. -/
theorem ftOf_same {Ps P : Program} (h : FnTyping.SameFns Ps P) :
    Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps := by
  cases Ps; cases P; exact h.symm

theorem litKind_sound {u : Ty} {k : Kind} (h : litKind u k = true) {b : Expr} {w : Value} {k' : Kind}
    (hb : constVal b = some (w, k')) (hu : u = constTy b) : k = k' := by
  subst hu
  cases b <;> simp only [constVal, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨-, rfl⟩ := hb <;> simp only [constTy] at h <;> unfold litKind at h <;>
    split at h <;> simp_all

/-- A literal relates to itself at a kind of `litKindAt`, where the literals of the kinds of the elements
of bags are such elements. -/
theorem litKindAt_rel {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {C : CSig}
    {u : Ty} {k : Kind} (hR : ∀ i, k = .elem i → ∀ b w, constVal b = some (w, elemKindAt C i) → R i w w)
    (h : litKindAt C u k = true) {b : Expr} {w : Value} {k' : Kind} (hb : constVal b = some (w, k'))
    (hu : u = constTy b) : Encoded.Rel O P N R E T0 S k w w := by
  unfold litKindAt at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · cases litKind_sound h hb hu
    exact const_rel hb
  · split at h
    · next i =>
      exact .elem i _ _ (hR i rfl b w (litKind_sound h hb hu ▸ hb))
    · cases h

/-- What the check says of a type of functions and its kind. -/
theorem Coverage.fnKinds_sound {C : Coverage} (hC : C.Ok) {t : Ty} {k : Kind}
    (h : (t, k) ∈ C.fnKinds) : noBag C.names t = true ∧ (∀ k', (t, k') ∈ C.fnKinds → k = k') ∧
      ∀ ts u ks k0, t = .FunctionType ts u → k = .fn ks k0 → litKindAt C.sig u k0 = true := by
  have h' := List.all_eq_true.1 hC.2.2.2.2.2 _ h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  refine ⟨h1, fun k' hk' => ?_, ?_⟩
  · rcases h3 _ hk' with h | h
    · rw [tyNe_self] at h; cases h
    · exact kindEq_eq h
  · rintro ts u ks k0 rfl rfl
    exact h2

/-- The oracle of the encoded program that admits the encodings of the functions of the input at the
types of functions of a coverage does so, where each of these functions has an encoding that type
checks. -/
theorem Coverage.admits {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
    (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (hky : ∀ O' : Oracle, O'.Sound → KeyAt O' C.names S T0)
    {L : List LambdaEntry} (hT0 : ∀ i, erase (T0 i) = T0 i)
    (hfwd : ∀ t k, (t, k) ∈ C.fnKinds → erase t = t → ∀ f, O.has_type Ps (.Env [] []) f t = true →
      ∃ w f', equiv_value f w = true ∧ Encoded.Rel O P C.names R E T0 S k w f' ∧
        admissible O P L (encTy C.names t) f' = true)
    (hlit : ∀ i, (∃ ts u ks, (.FunctionType ts u, .fn ks (.elem i)) ∈ C.fnKinds) → ∀ b w,
      constVal b = some (w, elemKindAt C.sig i) → R i w w) {t : Ty} {k : Kind}
    (h : C.FnsAt (encOracle O Ps P C.names R E T0 S C.fnKinds L) T0 S t k) :
    AdmitsEnc (encOracle O Ps P C.names R E T0 S C.fnKinds L) Ps P C.names R E
      T0 S t k := by
  have hO1 := encOracle_sound (P := P) (N := C.names) (R := R) (E := E) (T0 := T0)
    (S := S) (G := C.fnKinds) (L := L) hO hT hR hne
  obtain ⟨hm, he, Te, tys, tys', ts, u, ks, k', hTy, rfl, rfl, hc⟩ := h
  have e : ∀ ts u, (encOracle O Ps P C.names R E T0 S C.fnKinds L).resolve tys
      (.FunctionType ts u) = .FunctionType _ _ := fun ts u => hO1.resolve _ _
  rw [e] at hm he ⊢
  obtain ⟨-, -, h3⟩ := C.fnKinds_sound hC hm
  refine encOracle_admits hO hT hR hne (fun t k k' h h' => (C.fnKinds_sound hC h).2.1 _ h')
    (fun t k h => (C.fnKinds_sound hC h).1) hm he (fun hks => ?_)
    (fun b w k' hb hu => litKindAt_rel (fun i hi => hlit i ⟨_, _, _, hi ▸ hm⟩)
      (h3 _ _ _ _ rfl rfl) hb hu) (hfwd _ _ hm he)
  have := argTy_resolved hO1 hT0 (hky _ hO1) hTy (hc hks)
  rw [hO1.resolve] at this
  simp only [erase, Ty.FunctionType.injEq] at this he
  rwa [he.1] at this

end Inox.Input
