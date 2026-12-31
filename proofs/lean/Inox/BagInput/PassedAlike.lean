/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SameAlike
public import Inox.Lowered.TypingOf
public import Inox.BagInput.PastEnc
import all Inox.Semantics

@[expose] public section

/-!
# The values of type parameters that bodies only pass around

In an environment without type bindings, the values of a type parameter `a` are the generic values
`GenericV a n`, the same in both programs, and the relation at the kind `.other a` relates each to
itself only (`Rel.other`). So these values have encodings both ways, of the same type (`EncAlike`),
and are the same where these are (`SameTy`), whatever the programs, the relations of the elements and the
signature: `tparam_alike`. This is the parametric case of the types of the declarations of
uninterpreted functions with type parameters at the elements of these, which bodies only pass around.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

theorem rel_other_inv {a : Id} {v v' : Value} (h : Rel O P N R E T0 S (.other a) v v') :
    ∃ n, v = .GenericV a n ∧ v' = .GenericV a n := by
  cases h
  exact ⟨_, rfl, rfl⟩

theorem equiv_generic {a : Id} {n : Int} {w : Value} (h : equiv_value (.GenericV a n) w = true) :
    w = .GenericV a n := by
  simp only [equiv_value, decide_eq_true_eq] at h
  exact h.symm

theorem admissible_generic (L : List LambdaEntry) (a : Id) (n : Int) :
    admissible O P L (.TypeParameter a) (.GenericV a n) = true := by
  simp only [admissible, decide_eq_true_eq]
  refine ⟨.GenericV a n, [], ?_⟩
  simp [equiv_value, instances_ok, value_checks, erase, base_value, value_in_range]

theorem relA_other_iff {a : Id} {v v' : Value} :
    RelA O P N R E T0 S (.TypeParameter a) (.other a) v v' ↔ ∃ n, v = .GenericV a n ∧ v' = .GenericV a n := by
  constructor
  · rintro ⟨⟨w', hr, he⟩, -⟩
    obtain ⟨n, rfl, rfl⟩ := rel_other_inv hr
    exact ⟨n, rfl, equiv_generic he⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨⟨_, .other a n, by simp [equiv_value]⟩, by
      rw [show encTy N (.TypeParameter a) = .TypeParameter a from rfl]; exact admissible_generic _ a n⟩

section
variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

theorem has_type_generic_nil {Q : Program} {vars : List Binding} {a : Id} {v : Value} :
    O.has_type Q (.Env [] vars) v (.TypeParameter a) = true ↔ ∃ n, v = .GenericV a n :=
  Inox.Lowered.has_type_tparam_free hO hTW (by simp [env_types, lookup_type])

/-- **The values of a type parameter have encodings both ways and are the same**, at the kind `.other a`,
in environments without type bindings. -/
theorem tparam_alike (a : Id) :
    EncAlike O Ps P N R E T0 S (.TypeParameter a) (.other a) ∧ SameTy O Ps P N R E T0 S (.TypeParameter a) (.other a) := by
  refine ⟨fun vars vars' => ?_, ?_⟩
  · refine ⟨fun v' => ?_, fun v v' hr _ => ?_, fun v hv => ?_, fun v' hv' => ?_⟩
    · exact Oracle.WFC.leaf fun _ _ => by simp [Oracle.rhsWith, env_types, lookup_type, encTy]
    · obtain ⟨n, rfl, rfl⟩ := relA_other_iff.1 hr
      exact (has_type_generic_nil hO hTW).2 ⟨n, rfl⟩
    · obtain ⟨n, rfl⟩ := (has_type_generic_nil hO hTW).1 hv
      exact ⟨_, _, by simp [equiv_value], relA_other_iff.2 ⟨n, rfl, rfl⟩⟩
    · obtain ⟨n, rfl⟩ := (has_type_generic_nil hO hTW).1 hv'
      exact ⟨_, (has_type_generic_nil hO hTW).2 ⟨n, rfl⟩, relA_other_iff.2 ⟨n, rfl, rfl⟩⟩
  · intro x x' y y' hx hy _ _ qa _ d
    obtain ⟨n, rfl, rfl⟩ := rel_other_inv hx
    obtain ⟨m, rfl, rfl⟩ := rel_other_inv hy
    have e : ∀ fuel, O.value_eq Ps fuel (.GenericV a n) (.GenericV a m) =
        O.value_eq P fuel (.GenericV a n) (.GenericV a m) := fun _ => Inox.Typing.value_eq_scalar hO (Or.inl trivial)
    unfold same_upto_with
    split
    · rfl
    · simp [e]

end

end Inox.Encoded

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

mutual
theorem foTyIn_erase {C : Coverage} {xs : List Id} : ∀ {t : Ty}, foTyIn C xs t = true → erase t = t
  | .TypeParameter _, _ => rfl
  | .TupleType ts, h => by
    simp only [foTyIn] at h
    have := foTysIn_erase h
    simp only [erase] at this ⊢
    rw [this]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by
    simp only [foTyIn, foLeafOk, Bool.and_eq_true] at h
    exact foLeaf_erase h.1.1.1
theorem foTysIn_erase {C : Coverage} {xs : List Id} : ∀ {ts : List Ty}, foTysIn C xs ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [foTysIn, Bool.and_eq_true] at h
    simp only [erase_all, foTyIn_erase h.1, foTysIn_erase h.2]
end

mutual
/-- The types of `foTyIn C []` are of `foTyIn C ys`. -/
theorem foTyIn_nil_mono {C : Coverage} {ys : List Id} : ∀ {t : Ty}, foTyIn C [] t = true → foTyIn C ys t = true
  | .TypeParameter _, h => by simp [foTyIn] at h
  | .TupleType ts, h => by simp only [foTyIn] at h ⊢; exact foTysIn_nil_mono h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by simpa [foTyIn] using h
theorem foTysIn_nil_mono {C : Coverage} {ys : List Id} : ∀ {ts : List Ty}, foTysIn C [] ts = true → foTysIn C ys ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [foTysIn, Bool.and_eq_true] at h ⊢
    exact ⟨foTyIn_nil_mono h.1, foTysIn_nil_mono h.2⟩
end

mutual
/-- **First-order types at first-order types or type parameters `ys` are first-order types at `ys`.** -/
theorem foTyIn_dsubst_to {C : Coverage} {xs ys : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ foTyIn C ys u = true) :
    ∀ t : Ty, foTyIn C xs t = true → foTyIn C ys (Inox.TypeSubst.dsubst θ t) = true
  | .TypeParameter a, h => by
    simp only [foTyIn, List.contains_iff_mem] at h
    obtain ⟨u, hu, hf⟩ := hθ a h
    simp only [Inox.TypeSubst.dsubst, hu]
    exact hf
  | .TupleType ts, h => by
    simp only [foTyIn] at h
    simp only [Inox.TypeSubst.dsubst, foTyIn]
    exact foTysIn_dsubst_to hθ ts h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .ADTType _ _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h =>
    foTyIn_nil_mono (foTyIn_leaf_dsubst θ (foTyIn_leaf (fun _ e => by cases e) (fun _ e => by cases e) h))
theorem foTysIn_dsubst_to {C : Coverage} {xs ys : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ foTyIn C ys u = true) :
    ∀ ts : List Ty, foTysIn C xs ts = true → foTysIn C ys (Inox.TypeSubst.dsubsts θ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [foTysIn, Bool.and_eq_true] at h
    simp only [Inox.TypeSubst.dsubsts, foTysIn, foTyIn_dsubst_to hθ t h.1, foTysIn_dsubst_to hθ ts h.2, Bool.and_self]
end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id} {C : Coverage}
  {plain : Ty → Prop}

/-- **The first-order types where type parameters stand for themselves have encodings both ways and are the same**:
the types of `foTyIn C xs` of `Q`, whose type parameters are of `xs` and of the kind `.other` (`tparam_alike`), and
whose other parts are first-order types of `foTyIn C []`, of which `hleaf` gives it where `Q` holds. `Q` holds of
the components of a tuple of which it holds. -/
theorem foTyIn_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hK : Keeps O P plain) {xs : List Id}
    {Q : Ty → Prop} (hQ : ∀ t ts, Q (.TupleType (t :: ts)) → Q t ∧ Q (.TupleType ts))
    (htp : ∀ a, kindOf (K_of C) (.TypeParameter a) = .other a)
    (hleaf : ∀ t, foTyIn C [] t = true → Q t →
      EncAlike O Ps P N R E T0 S t (kindOf (K_of C) t) ∧ SameTy O Ps P N R E T0 S t (kindOf (K_of C) t))
    (hpl : ∀ ts, foTysIn C xs ts = true → Q (.TupleType ts) → plain (encTy N (.TupleType ts))) :
    ∀ t, foTyIn C xs t = true → Q t →
      EncAlike O Ps P N R E T0 S t (kindOf (K_of C) t) ∧ SameTy O Ps P N R E T0 S t (kindOf (K_of C) t)
  | .TypeParameter a, _, _ => by rw [htp]; exact tparam_alike hB.sound hB.typing a
  | .TupleType ts, h, hq => by
    simp only [foTyIn] at h
    exact tuples ts h hq
  | .IntegerType, h, hq | .BooleanType, h, hq | .UnitType, h, hq | .CharType, h, hq | .RealType, h, hq
  | .StringType, h, hq | .BVType _ _, h, hq | .FPType _ _, h, hq | .RoundingModeType, h, hq | .PropType, h, hq
  | .SetType _, h, hq | .BagType _, h, hq | .MapType _ _, h, hq | .FunctionType _ _, h, hq | .ADTType _ _, h, hq
  | .RefinementType _ _ _, h, hq | .PiType _ _, h, hq | .SigmaType _ _, h, hq => hleaf _ (by simpa [foTyIn] using h) hq
where
  tuples : ∀ ts, foTysIn C xs ts = true → Q (.TupleType ts) →
      EncAlike O Ps P N R E T0 S (.TupleType ts) (kindOf (K_of C) (.TupleType ts)) ∧
        SameTy O Ps P N R E T0 S (.TupleType ts) (kindOf (K_of C) (.TupleType ts))
    | [], _, hq => hleaf _ (by simp [foTyIn, foTysIn]) hq
    | t :: ts, h, hq => by
      simp only [foTysIn, Bool.and_eq_true] at h
      have h1 := foTyIn_alike hB hK hQ htp hleaf hpl t h.1 (hQ t ts hq).1
      have h2 := tuples ts h.2 (hQ t ts hq).2
      simp only [Encoded.kindOf, Encoded.kindsOf] at h2 ⊢
      have he : erase (.TupleType (t :: ts)) = .TupleType (t :: ts) := by
        simp only [erase, erase_all, foTyIn_erase h.1, foTysIn_erase h.2]
      exact ⟨tuple_enc_alike hB hK he (hpl _ (by simp [foTysIn, h.1, h.2]) hq) h1.1 h2.1,
        tuple_sameTy hB.sound hB.typing h1.2 h2.2⟩

end

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : Inox.Joined.InputRead}

/-- **`FoInst` where the elements are first order or type parameters**: as `foInst_of`, where the types `es` in
place of the type parameters `xs` may also be type parameters themselves, such as those of the declaration of an
uninterpreted function at the elements of its type parameters, which bodies only pass around (`foTyIn_alike`). -/
theorem foInstTP_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (hsc : varSigCheck C R0.program = true) (hbl : belowCheck C = true) {n : Nat} (hel : elemsCheck C R0 Re n = true)
    (hqp : quantPaired C = true) {Ls : List LambdaEntry}
    (hK : Keeps (varOracle O C R0 Re Ls) Re.program (encPlain C Re)) :
    FoInst (varOracle O C R0 Re Ls) C R0 Re (fun e => foEncIn C Re [] e = true ∨ ∃ a, e = .TypeParameter a)
      (foEncIn C Re) := by
  intro xs es t hl _ hd hes
  simp only [foEncIn, Bool.and_eq_true] at hd
  let ys : List Id := es.filterMap fun | .TypeParameter a => some a | _ => none
  have hθ : ∀ a ∈ xs, ∃ u, (xs.zip es).lookup a = some u ∧ foTyIn C ys u = true ∧
      encOk C Re (encTy C.names u) = true := fun a ha => by
    obtain ⟨u, hu, hlk⟩ := lookup_zip_len_mem hl ha
    refine ⟨u, hlk, ?_⟩
    rcases hes u hu with hf | ⟨b, rfl⟩
    · simp only [foEncIn, Bool.and_eq_true] at hf
      exact ⟨foTyIn_nil_mono hf.1, hf.2⟩
    · refine ⟨?_, by simp [encOk, encTy, Inox.Joined.tyOkS]⟩
      simp only [foTyIn, List.contains_iff_mem, ys, List.mem_filterMap]
      exact ⟨_, hu, rfl⟩
  have hf := foTyIn_dsubst_to (fun a ha => (hθ a ha).imp fun u hu => ⟨hu.1, hu.2.1⟩) t hd.1
  have he := encOk_dsubst_fo (fun a ha => (hθ a ha).imp fun u hu => ⟨hu.1, hu.2.2⟩) t hd.1 hd.2
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  obtain ⟨-, hB, -⟩ := coverCheck_sigOf_fixed hO1 hT1 hR1 hok h hi hc
  refine foTyIn_alike (Q := fun t => encOk C Re (encTy C.names t) = true) hB.toBaseCore hK ?_ (fun _ => rfl)
    (fun t hf hq => foTy_alikeC hO hTW hR hok h hi hc hU hne hsc hbl hel hqp hK hf fun _ => hq)
    (fun _ _ hq _ => hq) _ hf he
  intro t ts hq
  simp only [encOk, encTy, encTys, Inox.Joined.tyOkS, Inox.Joined.tysOkS, Bool.and_eq_true] at hq ⊢
  exact hq

end

end Inox.BagInput


namespace Inox.BagInput
open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

/-- The types that the instances at elements that bodies only pass around may take in place of type parameters:
first-order types whose encodings `encOk` holds of (`foEncIn`), or type parameters. -/
noncomputable def passedFo (C : Coverage) (Re : Inox.Joined.InputRead) (e : Ty) : Bool :=
  foEncIn C Re [] e || match e with | .TypeParameter _ => true | _ => false

/-- Whether the instances of the uninterpreted functions with type parameters below `top C` at an element that
bodies only pass around (`passedElem`) are at elements without refinements of `passedFo`. It reads the coverage
only, not the interpretations of the input. -/
noncomputable def passedFoCheck (C : Coverage) (Re : Inox.Joined.InputRead) : Bool :=
  C.sig.unint.all fun u => match unintTParams C u.1 with
    | some xs => (tuplesOf (List.range (top C)) xs.length).all fun is =>
      !noBags C.names (is.map (elemTy C.elems)) || !is.any (passedElem C) ||
        (is.map (elemTy C.elems)).all fun e => Inox.Input.tyEq (erase e) e && passedFo C Re e
    | none => true

/-- **The part of `GenPastFo` below `top C`** (`passedFoCheck`). -/
theorem genPastFo_passed {C : Coverage} {R0 Re : Inox.Joined.InputRead} (h : passedFoCheck C Re = true)
    {f : Id} {xs : List Id} {T : Ty} {is : List Nat} (hp : PastInst C R0 f xs T is) (hlt : ∀ i ∈ is, i < top C) :
    ∀ i ∈ is, erase (elemsAt C i) = elemsAt C i ∧ passedFo C Re (elemsAt C i) = true := by
  obtain ⟨hys, -, hil, hb, -, hnb, -⟩ := hp
  have he : is.map (elemsAt C) = is.map (elemTy C.elems) :=
    List.map_congr_left fun i hi => elemsAt_lt (hlt i hi)
  have hpa : is.any (passedElem C) = true := by
    obtain ⟨i, hi, h | h⟩ := hb
    · exact absurd (hlt i hi) (by omega)
    · exact List.any_eq_true.2 ⟨i, hi, h⟩
  obtain ⟨e, hme, rfl⟩ := unintTParams_mem hys
  have h1 := List.all_eq_true.1 h _ hme
  simp only [hys, List.all_eq_true] at h1
  have h2 := h1 is (mem_tuplesOf hil fun i hi => List.mem_range.2 (hlt i hi))
  rw [he] at hnb
  simp only [hnb, hpa, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true] at h2
  intro i hi
  have h3 := h2 _ (List.mem_map_of_mem hi)
  rw [elemsAt_lt (hlt i hi)]
  exact ⟨Inox.Input.tyEq_eq h3.1, h3.2⟩

/-- **`GenPastFo` at `passedFo`**: from `passedFoCheck` below `top C`, and past it from what restricting
`polyUnint` is to give. -/
theorem genPastFo_of {C : Coverage} {R0 Re : Inox.Joined.InputRead} (h : passedFoCheck C Re = true)
    (htop : ∀ f xs T is, PastInst C R0 f xs T is → (∃ i ∈ is, top C ≤ i) →
      ∀ i ∈ is, erase (elemsAt C i) = elemsAt C i ∧ passedFo C Re (elemsAt C i) = true) :
    GenPastFo (fun e => passedFo C Re e = true) C R0 := by
  intro f xs T is hp
  by_cases hb : ∃ i ∈ is, top C ≤ i
  · exact htop f xs T is hp hb
  · exact genPastFo_passed h hp fun i hi => by
      by_contra hc; exact hb ⟨i, hi, by omega⟩

end Inox.BagInput
