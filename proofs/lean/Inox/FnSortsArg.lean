/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTyAdmits
public import Inox.DataResults
public import Inox.SortClosDet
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
# The types of functions in the types of functions

The types of functions in a type of `FnsTy`, with the derivations of their types (`Owns`), from which `fnTy_alike`,
`fnTy_det`, `fnTy_back` and `fnTy_admits` get what they need of the functions of these types.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-! ## The same answers -/

/-- `SameAnsAt` at the values below the size `n`. -/
def SameAnsBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (d : Int) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ a a' b b', sizeOf a < n → sizeOf b < n → Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
    ∀ qa, O.ConsistentC qa → same_upto_with O qa Ps d a b = same_upto_with O O.answer Ps d a b

theorem tuple_sameAnsBelow (hO : O.Sound) (hT : O.Answered) {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
    {d : Int} {n : Nat} (h : SameAnsBelow O Ps P N R E T0 S d t k n)
    (hr : SameAnsBelow O Ps P N R E T0 S d (.TupleType ts) (.tuple ks) n) :
    SameAnsBelow O Ps P N R E T0 S d (.TupleType (t :: ts)) (.tuple (k :: ks)) n := by
  intro a a' b b' hs hs' ha hb ta tb qa hqa
  by_cases hd : 0 < d
  · cases ha with
    | tupleCons a1 a2 =>
    cases hb with
    | tupleCons c1 c2 =>
    obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 ta
    cases e
    obtain ⟨_, _, e, u1, u2⟩ := (tuple_cons_iff hO hT).1 tb
    cases e
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs hs'
    have e2 := hr _ _ _ _ (by simp only [Value.TupleV.sizeOf_spec]; omega)
      (by simp only [Value.TupleV.sizeOf_spec]; omega) a2 c2 t2 u2 qa hqa
    rw [same_upto_tuple hd, same_upto_tuple hd] at e2 ⊢
    simp only [all_same_upto_with]
    rw [h _ _ _ _ (by omega) (by omega) a1 c1 t1 u1 qa hqa, e2]
  · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

/-- The fields of a constructor have the same answers where each field does. -/
theorem fields_sameAns (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    {d : Int} (hl : args.length = tps.length) {field : Ty → Kind → Prop}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameAnsBelow O Ps P N R E T0 S d T k n)
    {pred : Kind → Id → Expr → Expr → Prop} {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    ∀ {vs vs' ws ws' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') → (∀ v ∈ vs, sizeOf v < n) → (∀ v ∈ ws, sizeOf v < n) →
      ∀ vars vars', O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      O.params_have_types Ps (.Env (bind_types tps args []) vars') ws ps = true →
      all_same_upto_with O qa Ps d vs ws = all_same_upto_with O O.answer Ps d vs ws := by
  induction h with
  | nil => intro _ _ _ _ h1 h2 _ _ _ _ _ _; cases h1; cases h2; simp only [all_same_upto_with]
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    intro _ _ _ _ h1 h2 hs hs' vars vars' hv hw
    cases h1 with
    | tupleCons r1 r2 =>
    cases h2 with
    | tupleCons r3 r4 =>
    obtain ⟨_, _, q, t1, t2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    cases q
    obtain ⟨_, _, q, u1, u2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hw
    cases q
    have he := hfe _ _ hk
    have hB := hF.erased
    have t0 := field_base hO hT hF t1
    rw [(field_typing hO hT hl hB he Ps vars _).1] at t0
    have u0 := field_base hO hT hF u1
    rw [(field_typing hO hT hl hB he Ps vars' _).1] at u0
    simp only [all_same_upto_with]
    rw [hf _ _ hk _ _ _ _ (hs _ List.mem_cons_self) (hs' _ List.mem_cons_self) r1 r3 t0 u0 qa hqa,
      ih r2 r4 (fun v hv => hs v (List.mem_cons_of_mem _ hv))
        (fun v hv => hs' v (List.mem_cons_of_mem _ hv)) _ _ t2 u2]

/-- The values of a sort below a size have the same answers at a depth where those of its fields do. -/
theorem sort_sameAns (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {n : Nat} {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pred field s args k tps) {d : Int}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameAnsBelow O Ps P N R E T0 S d T k n) :
    SameAnsBelow O Ps P N R E T0 S d (.ADTType s args) k (n + 1) := by
  have hO := hB.sound
  have hT := hB.typing
  -- values of constructors, of fields of the kinds of the constructor
  have key : ∀ {c c2 : Id} {tys us : List Ty} {vs vs' ws ws' : List Value},
      sort_equality Ps c = none →
      (∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
      (∀ ks, CtorKind S c2 s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws')) →
      sizeOf (Value.ADTV c tys vs) < n + 1 → sizeOf (Value.ADTV c2 us ws) < n + 1 →
      O.has_type Ps (.Env [] []) (.ADTV c tys vs) (.ADTType s args) = true →
      O.has_type Ps (.Env [] []) (.ADTV c2 us ws) (.ADTType s args) = true →
      ∀ qa, O.ConsistentC qa → same_upto_with O qa Ps d (.ADTV c tys vs) (.ADTV c2 us ws) =
        same_upto_with O O.answer Ps d (.ADTV c tys vs) (.ADTV c2 us ws) := by
    intro c c2 tys us vs vs' ws ws' e1 r1 r2 hs hs' hv hw qa hqa
    by_cases hd : 0 < d
    swap
    · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]
    rw [same_upto_adt hd e1, same_upto_adt hd e1]
    by_cases hc : c = c2
    swap
    · simp [hc]
    subst hc
    obtain ⟨ps, hd1, p1⟩ := sort_params hO hT h.sortS hv
    obtain ⟨_, hd2, p2⟩ := sort_params hO hT h.sortS hw
    obtain rfl := hd1.eq hd2
    obtain ⟨ps', ks, -, hk, hF⟩ := h.ctorS c ps hd1
    rw [fields_sameAns hO hT h.len hfe hf hF hqa (r1 ks hk) (r2 ks hk) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs'
      omega) _ _ p1 p2]
  have kinds : ∀ {c s' : Id} {fs : List (Id × Kind)} {vs vs' : List Value}, k = .adt s' →
      S.ctors c = some (s', fs) →
      Rel O P N R E T0 S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
    intro c s' fs vs vs' e hc hr ks hk
    subst e
    rcases hk with ⟨_, e, fs0, h0, rfl⟩ | ⟨_, _, e, _, _⟩
    · cases e
      rw [hc] at h0
      cases h0
      exact hr
    · cases e
  have kindsP : ∀ {c s' : Id} {κs : List Kind} {fs : List (Id × Kind)} {vs vs' : List Value}, k = .app s' κs →
      S.pctors c = some (s', fs) →
      Rel O P N R E T0 S (.tuple ((substFields κs fs).map Prod.snd)) (.TupleV vs) (.TupleV vs') →
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
    intro c s' κs fs vs vs' e hc hr ks hk
    subst e
    rcases hk with ⟨_, e, _⟩ | ⟨fs0, κs', e, h0, rfl⟩
    · cases e
    · cases e
      rw [hc] at h0
      cases h0
      exact hr
  intro a a' b b' hs hs' ha hb ta tb
  rcases h.kind with rfl | ⟨κs, rfl⟩
  · cases ha with
    | adt h1 r1 _ =>
    cases hb with
    | adt h2 r2 _ =>
    have hc := sort_equality_ctorQ (hB.ctorS _ _ _ h1)
    cases hq : S.eqs s with
    | some f =>
      -- a sort with an equality: `same_upto` compares its values as `Equals` does, whatever the answers
      rw [hq] at hc
      intro qa _
      by_cases hd : 0 < d
      · rw [same_upto_eq_adt hd hc, same_upto_eq_adt hd hc]
      · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]
    | none =>
    rw [hq] at hc
    exact key hc (kinds rfl h1 r1) (kinds rfl h2 r2) hs hs' ta tb
  · cases ha with
    | app h1 r1 _ _ =>
    cases hb with
    | app h2 r2 _ _ =>
    exact key (sort_equality_ctor (hB.pctorS _ _ _ h1)) (kindsP rfl h1 r1) (kindsP rfl h2 r2) hs hs' ta tb

/-- The values of a type of `DataTy` below a size have the same answers at a depth where those of the types of
`B` do, and those of the sorts of `D` below the size. -/
theorem data_sameAnsBelow (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} {d : Int} {n : Nat}
    (hb : ∀ t k, B t k → erase t = t → SameAns O Ps P N R E T0 S t k)
    (hsort : ∀ s args k, D s args k → SameAnsBelow O Ps P N R E T0 S d (.ADTType s args) k n) {t : Ty} {k : Kind}
    (h : DataTy B D t k) (ht : erase t = t) : SameAnsBelow O Ps P N R E T0 S d t k n := by
  induction h with
  | base h => exact fun a a' b b' _ _ => hb _ _ h ht d a a' b b'
  | sort hd => exact hsort _ _ _ hd
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    exact tuple_sameAnsBelow hO hT (ih ht.1) (ihr (by simp only [erase, ht.2]))

/-- The values of the sorts of `DataSortsInv` have the same answers where those of the types of `B` do. -/
theorem sorts_sameAns (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {B : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    (hD : DataSortsInv O Ps P S N pred B D) (hb : ∀ t k, B t k → erase t = t → SameAns O Ps P N R E T0 S t k) :
    ∀ s args k, D s args k → SameAns O Ps P N R E T0 S (.ADTType s args) k := by
  have below : ∀ d n s args k, D s args k → SameAnsBelow O Ps P N R E T0 S d (.ADTType s args) k n := by
    intro d n
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd
      obtain ⟨-, -, tps, hE⟩ := hD s args k hd
      exact sort_sameAns hB hE (fun T k h => h.2) fun T k h => data_sameAnsBelow hB.sound hB.typing hb ih h.1 h.2
  exact fun s args k hd d a a' b b' => below d (sizeOf a + sizeOf b + 1) s args k hd a a' b b' (by omega) (by omega)

theorem FieldsEnc.monoF {pred : Kind → Id → Expr → Expr → Prop} {field field' : Ty → Kind → Prop}
    {tps : List Id} {args : List Ty} (hf : ∀ T k, field T k → field' T k) {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks) : FieldsEnc N pred field' tps args ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons h hk _ ih => exact .cons h (hf _ _ hk) ih

theorem SortEnc.monoF {pred : Kind → Id → Expr → Expr → Prop} {field field' : Ty → Kind → Prop} {s : Id}
    {args : List Ty} {k : Kind} {tps : List Id} (hf : ∀ T k, field T k → field' T k)
    (h : SortEnc Ps P N S pred field s args k tps) : SortEnc Ps P N S pred field' s args k tps :=
  ⟨h.len, h.noBag, h.kind, h.sortS, h.sortP, fun c ps hc => by
    obtain ⟨ps', ks, h1, h2, h3⟩ := h.ctorS c ps hc
    exact ⟨ps', ks, h1, h2, h3.monoF hf⟩, h.ctorP⟩


/-! ## Helpers -/

/-- The types of `G` that are of `FnsTy` with the sorts `Y`, without refinements, and of kinds whose arguments have no
functions but in types of functions: those whose derivations the types of functions in a type of `FnsTy` carry. -/
def Owns (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) (G : Ty → Kind → Prop)
    (Y : Bool → Id → List Ty → Kind → Prop) (A : Id → Bool) (t : Ty) (k : Kind) : Prop :=
  G t k ∧ FnsTy S N Te ok G Y t k ∧ erase t = t ∧ argFo A k = true

/-- The types of functions in a type of `FnsTy` are of `Owns`. -/
theorem FnsTyAt.owns {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ok : Ty → Prop} {G : Ty → Kind → Prop}
    {Y : Bool → Id → List Ty → Kind → Prop} {A : Id → Bool} {b : Bool} {t : Ty} {k : Kind}
    (h : FnsTyAt S N Te ok G Y b t k)
    (ht : erase t = t) (hk : argFo A k = true) : FnsTyAt S N Te ok (Owns S N Te ok G Y A) Y b t k := by
  induction h with
  | base h ho => exact .base h ho
  | sort h hb => exact .sort h hb
  | @fn b ts u ks k hg hc hts hu ihs2 ihu =>
    have ht0 := ht
    have hk0 := hk
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hk
    exact .fn ⟨hg, .fn hg hc hts hu, ht0, hk0⟩ hc
      (ihs2 (by simp only [erase, ht.1]) (by simp only [argFo]; exact hk.1)) (ihu ht.2 hk.2)
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hk
    exact .tupleCons (ih ht.1 hk.1) (ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hk.2))

end

end Inox.Encoded
