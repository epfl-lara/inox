/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SameAlike
public import Inox.BagInput.VarFns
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
# The values of the types of arguments have encodings in both directions

`argTy_encAlike`: the values of a type of `ArgTy` without refinements, at any types of elements `Te`, and those of
its encoding correspond in both directions, what relates to a typed value and is admissible at the encoded type is
typed (`EncAlike`), and they are the same where their encodings are (`SameTy`). Its parts are to be of `PartsC`:
the elements that quantifiers range over and that are of its parts are of `PairE`, and those of its bags of
`OwnedC`. It is the base case of `fnTyAt_alike`, at the empty environments of types, for types whose values hold no
functions, such as the first-order types of the instances of the uninterpreted functions with type parameters past
the elements of the coverage.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- **The values of a type of `ArgTy` without refinements and those of its encoding correspond in both directions**,
and are the same where their encodings are, where its parts are of `PartsC` and the encoded program keeps closures
admissible at its encoding. -/
theorem argTy_encAlike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {plain : Ty → Prop} (hK : Keeps O P plain) {A : Id → Bool}
    (hfo : S.fo A) (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true) (hpk : S.ParamFo A)
    {Te : Nat → Ty → Prop} (hT : TysAt O N S.quant Te T0 [] []) {t : Ty} {k : Kind} (h : ArgTy S N Te t k)
    (ho : PartsOf (PartsC O Ps P N R T0 S Te) t) (ht : erase t = t) (hp : plain (encTy N t)) :
    EncAlike O Ps P N R E T0 S t k ∧ SameTy O Ps P N R E T0 S t k := by
  have hO := hB.sound
  have hTP := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have sa : SameTy O Ps P N R E T0 S t k := fun _ _ _ _ ha hb _ _ =>
    fo_sameUp hB.toBaseCore hfo ⟨argTy_fo hq hpk h, argTy_elemsFo hB.quantFo hB.paramFo h⟩ ha hb
  have a := arg_alike hB hSo hC hT h
  have p := arg_pairC hB hSo hC hT h ho
  have e' : erase (encTy N t) = encTy N t := by rw [erase_enc, ht]
  simp only [r0, ht, e'] at a p
  have c := hK.typed _ e' hp
  refine ⟨fun vars vars' => ⟨fun v' => hTP.wfc (a.wfP vars' v'), ?_, fun v hv => ?_, fun v' hv => ?_⟩, sa⟩
  · rintro v v' ⟨⟨w', hr, hE⟩, hc⟩ hv
    rw [← has_type_ev hTP hE]
    rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
    obtain ⟨gt, hc⟩ := admissible_checks hc
    refine p gt vars vars' v w' hr hv ?_
    simpa only [r0, e'] using hc
  · obtain ⟨v', h1, hr⟩ := a.fwd vars vars' v hv
    exact ⟨v, v', Inox.Equivalent.eqv_refl _, hr.toE, c _ _ h1⟩
  · obtain ⟨v, h1, hr⟩ := a.back vars vars' v' hv
    exact ⟨v, h1, hr.toE, c _ _ hv⟩

end

end Inox.Encoded

namespace Inox.BagInput
open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The values of a type of `ArgTy` at the types of all the elements (`teOf`) have encodings in both directions
under `varOracle`**, and are the same where their encodings are: `argTy_encAlike` for the coverage. The type may be
past the elements of the coverage, such as an instance of a type of an uninterpreted function with type parameters
at elements past `top C`. -/
theorem argTy_alikeC (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (hsc : varSigCheck C R0.program = true) {Ls : List LambdaEntry} {plain : Ty → Prop}
    (hK : Keeps (varOracle O C R0 Re Ls) Re.program plain) {t : Ty} {k : Kind}
    (hA : ArgTy (sigOf C) C.names (teOf C) t k)
    (ho : PartsOf (PartsC (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (sigOf C) (teOf C)) t)
    (ht : erase t = t) (hp : plain (encTy C.names t)) :
    EncAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, -⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨-, hpk⟩, -⟩ := hsc
  exact argTy_encAlike hB hSo hFn.2.2.2 hK (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 (paramFo_of hpk)
    (tysAt_nil hO1 C.names fun _ h => h) hA ho ht hp

/-- The elements past the coverage that quantifiers range over, those of the type parameters, are of `PairE`. -/
theorem pairE_past (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true) {i : Nat}
    (hl : ¬ i < top C) : PairE O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C) (sigOf C) i := by
  intro hq gt v v' hr hv hv'
  obtain ⟨-, hB, -⟩ := coverCheck_sigOf_fixed hO hTW hR hok h hi hc
  obtain ⟨a, he, hk⟩ := sigOf_quant_ge hl hq
  have hc' : Encoded.Checked (sigOf C) (elemsAt C) (κOf C) (fun j => (sigOf C).quant j = true)
      (fun _ _ _ => False) (elemsAt C i) (κOf C i) := by rw [he, hk]; exact .tparam a
  exact (elems_ownedC hB.toBaseCore (distinctAlike_of hB.sound hB.typing) (fun j hj => (hB.typed j hj).tyP)
    (fun _ _ _ hg => hg.elim) hc' hq).2 gt v v' hr hv'

/-- The elements past the coverage and those of `C.pairs` are of `PairE`. -/
theorem pairE_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hbl : belowCheck C = true) {n : Nat} (hel : elemsCheck C R0 Re n = true) {i : Nat}
    (hp : ¬ i < top C ∨ i ∈ C.pairs) :
    PairE O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C) (sigOf C) i :=
  hp.elim (pairE_past hO hTW hR hok h hi hc) (elems_of_check hO hTW hR hok h hi hc hbl hel i)

/-- Whether every element of the coverage that quantifiers range over is of `C.pairs`, so that each element
that quantifiers range over is of `PairE` (`pairE_all`). -/
def quantPaired (C : Coverage) : Bool :=
  (List.range (top C)).all fun i => !C.sig.sig.quant i || C.pairs.contains i

theorem pairE_all (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hbl : belowCheck C = true) {n : Nat} (hel : elemsCheck C R0 Re n = true) (hqp : quantPaired C = true) (i : Nat) :
    PairE O R0.program Re.program C.names (relAt O C R0 Re) (elemsAt C) (sigOf C) i := by
  by_cases hl : i < top C
  · intro hq
    have hq' : C.sig.sig.quant i = true := by rwa [sigOf_quant_lt hl] at hq
    have := List.all_eq_true.1 hqp i (List.mem_range.2 hl)
    simp only [hq', Bool.not_true, Bool.false_or, List.contains_iff_mem] at this
    exact pairE_of hO hTW hR hok h hi hc hbl hel (.inr this) hq
  · exact pairE_of hO hTW hR hok h hi hc hbl hel (.inl hl)

end

/-! ## First-order types

`foTyIn C xs`: tuples of the type parameters `xs` and of types without type arguments whose kinds take only values
of `ArgTy` (`argTy_of_kind`): primitive types and sorts without type parameters. Their instances at first-order
types are first order (`foTyIn_dsubst`), and the values of the first-order types have encodings in both directions
(`foTy_alikeC`). -/

section
variable {C : Coverage}

/-- The types that are leaves of the first-order types: primitive types and sorts without type arguments. -/
def foLeaf : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _ | .FPType _ _
  | .RoundingModeType => true
  | .ADTType _ [] => true
  | _ => false

/-- What `argTy_of_kind` asks of a leaf. -/
noncomputable def foLeafOk (C : Coverage) (t : Ty) : Bool :=
  foLeaf t && paramTyOk C.sig t && keyOkK (K0 C) C.sig.arity C.sig.paramKind (fun _ => true) t &&
    argKindOk C (kindOf (K_of C) t)

mutual
/-- Whether `t` is a first-order type, where the type parameters `xs` stand for first-order types. -/
noncomputable def foTyIn (C : Coverage) (xs : List Id) : Ty → Bool
  | .TypeParameter a => xs.contains a
  | .TupleType ts => foTysIn C xs ts
  | t => foLeafOk C t
noncomputable def foTysIn (C : Coverage) (xs : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => foTyIn C xs t && foTysIn C xs ts
end

theorem foLeaf_dsubst (θ : Id → Option Ty) : ∀ {t : Ty}, foLeaf t = true → Inox.TypeSubst.dsubst θ t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .ADTType _ [], _ => rfl
  | .ADTType _ (_ :: _), h | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [foLeaf] at h

theorem foLeaf_erase : ∀ {t : Ty}, foLeaf t = true → erase t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .ADTType _ [], _ => rfl
  | .ADTType _ (_ :: _), h | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [foLeaf] at h

/-- A first-order type that isn't a type parameter or a tuple is a leaf. -/
theorem foTyIn_leaf {xs : List Id} {t : Ty} (h1 : ∀ a, t ≠ .TypeParameter a) (h2 : ∀ ts, t ≠ .TupleType ts)
    (h : foTyIn C xs t = true) : foLeafOk C t = true := by
  cases t with
  | TypeParameter a => exact absurd rfl (h1 a)
  | TupleType ts => exact absurd rfl (h2 ts)
  | _ => simpa only [foTyIn] using h

/-- A leaf is first order. -/
theorem foTyIn_of_leaf {xs : List Id} {t : Ty} (h : foLeafOk C t = true) : foTyIn C xs t = true := by
  cases t <;> simp_all [foTyIn, foLeafOk, foLeaf]

theorem foTyIn_leaf_dsubst (θ : Id → Option Ty) {t : Ty} (h : foLeafOk C t = true) :
    foTyIn C [] (Inox.TypeSubst.dsubst θ t) = true := by
  have hf : foLeaf t = true := by simp only [foLeafOk, Bool.and_eq_true] at h; exact h.1.1.1
  rw [foLeaf_dsubst θ hf]
  exact foTyIn_of_leaf h

mutual
/-- **The instances of first-order types at first-order types are first order.** -/
theorem foTyIn_dsubst {xs : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ foTyIn C [] u = true) :
    ∀ t : Ty, foTyIn C xs t = true → foTyIn C [] (Inox.TypeSubst.dsubst θ t) = true
  | .TypeParameter a, h => by
    simp only [foTyIn, List.contains_iff_mem] at h
    obtain ⟨u, hu, hf⟩ := hθ a h
    simp only [Inox.TypeSubst.dsubst, hu]
    exact hf
  | .TupleType ts, h => by
    simp only [foTyIn] at h
    simp only [Inox.TypeSubst.dsubst, foTyIn]
    exact foTysIn_dsubst hθ ts h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .ADTType _ _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by
    exact foTyIn_leaf_dsubst θ (foTyIn_leaf (fun _ e => by cases e) (fun _ e => by cases e) h)
theorem foTysIn_dsubst {xs : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ foTyIn C [] u = true) :
    ∀ ts : List Ty, foTysIn C xs ts = true → foTysIn C [] (Inox.TypeSubst.dsubsts θ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [foTysIn, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubsts, foTysIn, foTyIn_dsubst hθ t h.1, foTysIn_dsubst hθ ts h.2, Bool.and_self]
end

mutual
/-- **The first-order types are of `ArgTy` at their kinds**, at the types of all the elements, and are erased. -/
theorem foTy_argTy (hel : elemsOk C.plain = true) : ∀ t : Ty, foTyIn C [] t = true →
    ArgTy (sigOf C) C.names (teOf C) t (kindOf (K_of C) t) ∧ erase t = t
  | .TypeParameter a, h => by simp [foTyIn] at h
  | .TupleType ts, h => by
    simp only [foTyIn] at h
    have := foTys_argTy hel ts h
    simp only [Encoded.kindOf]
    exact ⟨this.1, by simp only [erase, this.2]⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .ADTType _ _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by
    have hl := foTyIn_leaf (fun _ e => by cases e) (fun _ e => by cases e) h
    simp only [foLeafOk, Bool.and_eq_true] at hl
    obtain ⟨⟨⟨hf, hp⟩, hk⟩, ha⟩ := hl
    have he := foLeaf_erase hf
    have := (argTy_of_kind hel _ hp hk ha).1
    rw [he] at this
    exact ⟨this, he⟩
theorem foTys_argTy (hel : elemsOk C.plain = true) : ∀ ts : List Ty, foTysIn C [] ts = true →
    ArgTy (sigOf C) C.names (teOf C) (.TupleType ts) (.tuple (kindsOf (K_of C) ts)) ∧ erase_all ts = ts
  | [], _ => ⟨.tupleNil, rfl⟩
  | t :: ts, h => by
    simp only [foTysIn, Bool.and_eq_true] at h
    have h1 := foTy_argTy hel t h.1
    have h2 := foTys_argTy hel ts h.2
    exact ⟨.tupleCons h1.1 h2.1, by simp only [erase_all, h1.2, h2.2]⟩
end

mutual
/-- The parts of a first-order type are of any `PartOk` whose elements are all of `pair`: it holds no bags. -/
theorem foTy_parts {Te : Nat → Ty → Prop} {own pair : Nat → Prop} (hp : ∀ i, pair i) :
    ∀ t : Ty, foTyIn C [] t = true → PartsOf (PartOk Te own pair) t
  | .TypeParameter a, h => by simp [foTyIn] at h
  | .TupleType [], _ => by
    simp only [PartsOf]; exact ⟨fun i _ => hp i, fun _ e => by cases e⟩
  | .TupleType (t :: ts), h => by
    simp only [foTyIn, foTysIn, Bool.and_eq_true] at h
    simp only [PartsOf]
    exact ⟨⟨fun i _ => hp i, fun _ e => by cases e⟩, foTy_parts hp t h.1,
      foTy_parts hp (.TupleType ts) (by simpa only [foTyIn] using h.2)⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .ADTType _ _, _ | .FunctionType _ _, _
  | .PiType _ _, _ | .SigmaType _ _, _ | .PropType, _ => by
    simp only [PartsOf]; exact ⟨fun i _ => hp i, fun _ e => by cases e⟩
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .RefinementType _ _ _, h => by
    have hl := foTyIn_leaf (fun _ e => by cases e) (fun _ e => by cases e) h
    simp [foLeafOk, foLeaf] at hl
end

end

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The values of a first-order type have encodings in both directions under `varOracle`**, at its kind, and are
the same where their encodings are, where every element of the coverage that quantifiers range over is of `C.pairs`
(`quantPaired`) and the encoded program keeps closures admissible at the encoding of the type. The type may be an
instance at elements past `top C` (`foTyIn_dsubst`). -/
theorem foTy_alikeC (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (hsc : varSigCheck C R0.program = true) (hbl : belowCheck C = true) {n : Nat} (hel : elemsCheck C R0 Re n = true)
    (hqp : quantPaired C = true) {Ls : List LambdaEntry} {plain : Ty → Prop}
    (hK : Keeps (varOracle O C R0 Re Ls) Re.program plain) {t : Ty} (hf : foTyIn C [] t = true)
    (hp : plain (encTy C.names t)) :
    EncAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t (kindOf (K_of C) t) ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t (kindOf (K_of C) t) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true] at h0
    exact h0.1.1.1.1.1.1.1.2
  obtain ⟨hA, he⟩ := foTy_argTy hel0 t hf
  exact argTy_alikeC hO hTW hR hok h hi hc hU hne hsc hK hA
    (foTy_parts (pairE_all hO1 hT1 hR1 hok h hi hc hbl hel hqp) t hf) he hp

end

end Inox.BagInput
