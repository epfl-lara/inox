import Inox.Joined.Read
import Inox.Typing

namespace Inox.Joined

/-!
# Function values as arguments of function values

A function variable of the input whose parameters are function values (`argFnOk`) is read, as
`FunPlain` and `FunTypedE` say, on arguments of `ArgOf`: of the types of the parameters as `OfTy`
types them and, at a function-typed parameter, of its type without refinements as Inox types
them in every environment. This module gives the latter of the function values whose
applications the lowering reads as those of a graph of their type (`FunPlain`), where the type
has integer or Boolean parameters and result: the program's functions are partial, so Inox's
typing of a closure at a type of function values is that of its applications.
-/

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

omit [Bridge.FunTyping] in
theorem erase_of_intOrBool : ∀ (T : Ty), intOrBool (baseTy T) = true → erase T = baseTy T
  | .RefinementType _ B _, h => by
    simp only [baseTy] at h ⊢; simp only [erase]; exact erase_of_intOrBool B h
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [baseTy, intOrBool] at h

/-- Values that Inox gives the types without refinements of types of integers and Booleans are
of these types as `OfTy` types them. -/
theorem ofTys_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, intOrBool (baseTy T) = true) →
      O.have_types P env xs (erase_all Ts) = true →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp only [erase_all] at h; (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | _ :: _, [], _, h => by simp only [erase_all] at h; (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | x :: xs, T :: Ts, hT, h => by
    simp only [erase_all] at h
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    have hb := hT T List.mem_cons_self
    have h1 : OfTy cs ss (baseTy (erase T)) x :=
      ofTy_intOrBool hO hTW (erase T) (by rw [erase_of_intOrBool T hb, baseTy_baseTy]; exact hb) h.1
    rw [erase_of_intOrBool T hb, baseTy_baseTy] at h1
    exact .cons (ofTy_of_base T h1)
      (ofTys_of_have_types hO hTW (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2)

omit [Bridge.FunTyping] in
/-- An integer or a Boolean of a type of integers or Booleans is of its type without
refinements as Inox types it. -/
theorem has_type_erase_of_ofTy {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {U : Ty} {r : Value}
    (hU : intOrBool (baseTy U) = true) (h : OfTy cs ss (baseTy U) r) :
    O.has_type P env r (erase U) = true := by
  rw [erase_of_intOrBool U hU]
  revert h hU
  cases baseTy U <;> simp only [intOrBool, Bool.false_eq_true, IsEmpty.forall_iff, forall_const]
  · intro h; cases h; (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
  · intro h; cases h; (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))

omit [Bridge.FunTyping] in
theorem mem_erase_all_inv : ∀ {Ts : List Ty} {E : Ty}, E ∈ erase_all Ts → ∃ T ∈ Ts, erase T = E
  | [], _, h => by simp [erase_all] at h
  | T :: Ts, E, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨T, List.mem_cons_self, rfl⟩
    · obtain ⟨U, hU, he⟩ := mem_erase_all_inv h
      exact ⟨U, List.mem_cons_of_mem _ hU, he⟩

/-- A function value of a type of function values of integer and Boolean parameters and result,
as `FunPlain` reads it, is of the type without refinements as Inox types it, in any environment:
the functions of the input are partial. -/
theorem has_type_of_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {Ts : List Ty} {U : Ty}
    {x : Value} (hTs : ∀ T ∈ Ts, intOrBool (baseTy T) = true) (hU : intOrBool (baseTy U) = true)
    (hP : R.total = false) (h : FunPlain O R (.FunctionType Ts U) x) (E : List Binding) :
    O.has_type R.program (.Env [] E) x (erase (.FunctionType Ts U)) = true := by
  obtain ⟨hadm, ⟨ps, b, e, rfl, hpe⟩, happ⟩ := h
  have hadm' : admissible O R.program (O.resolve [] (erase (.FunctionType Ts U)))
      (.ClosureV ps b e) = true := by
    rw [Inox.Bridge.resolve_empty hO, admissible_of_erase (erase_erase _)]; exact hadm
  simp only [erase] at hadm' ⊢
  have hty : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r →
      O.have_types R.program (.Env [] E) vs (erase_all Ts) = true →
      O.has_type R.program (.Env [] E) r (erase U) = true := by
    intro qa hqa vs fuel r ha hv'
    have hxs := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hTs hv'
    have hargs : List.Forall₂ (ArgOf O R) vs Ts :=
      args_of_ofTy hxs fun T hT => by
        have := hTs T hT
        rw [← isFnTy_baseTy]
        revert this
        cases baseTy T <;> simp [intOrBool, isFnTy]
    exact has_type_erase_of_ofTy hO hTW hU (happ vs hargs qa hqa fuel r ha).1
  have hib : ∀ T ∈ erase_all Ts, intOrBool T = true := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := mem_erase_all_inv hT
    rw [erase_of_intOrBool T0 (hTs T0 hT0)]
    exact hTs T0 hT0
  have hq : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r →
      (!qa (.have_types R.program (.Env [] E) vs (erase_all Ts)) ||
        qa (.has_type R.program (.Env [] E) r (erase U))) = true := by
    intro qa hqa vs fuel r ha
    obtain ⟨β, hβ⟩ := det_have_types_ib_any (O := O) (P := R.program) (env := .Env [] E) vs hib
    cases β
    · simp [hqa.2 _ _ (hTW.detC_of_det hβ)]
    · simp [hqa.2 _ _ (hTW.det_has_type hO (hty qa hqa vs fuel r ha (hO.det hβ)))]
  have hUe : intOrBool (erase U) = true := by rw [erase_of_intOrBool U hU]; exact hU
  have hq2 : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r →
      (!qa (.have_shapes R.program (.Env [] E) vs (erase_all Ts)) ||
        qa (.has_shape R.program (.Env [] E) r (erase U))) = true := by
    intro qa hqa vs fuel r ha
    obtain ⟨β, hβ, hβ'⟩ := have_shapes_ib_two (O := O) (P := R.program)
      (Q := R.program) (env := .Env [] E) (env' := .Env [] E) vs hib
    cases β
    · simp [hqa.2 _ _ (hTW.detC_of_det hβ)]
    · obtain ⟨γ, hγ, hγ'⟩ := det_has_shape_ib_two (O := O) (P := R.program)
        (Q := R.program) (env := .Env [] E) (env' := .Env [] E) hUe r
      have := hty qa hqa vs fuel r ha (hO.det hβ')
      have hγt : γ = true := (hO.det hγ').symm.trans this
      subst hγt
      simp [hqa.2 _ _ (hTW.detC_of_det hγ)]
  have hf : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] E) (.ClosureV ps b e)
      (erase_all Ts) (erase U)) true := by
    refine hTW.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
    · have h1 := hq qa hqa vs fuel r ha
      have h2 := hq2 qa hqa vs fuel r ha
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO]
      rw [erase_all_erase_all, erase_erase]
      simp only [ha, decide_true, Bool.not_true, Bool.false_or, h1, h2, Bool.and_self]
    · simp [ha]
  exact hTW.up_has_type hO fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by
      rw [hpe]; simp only [env_types]
      rw [Inox.Bridge.resolve_all_empty hO, erase_all_erase_all], hqa _ (hTW.detC _ _ hf)⟩,
      hqa _ (Inox.Typing.function_terminates_of_partial hO
        (by simp [InputRead.program, Inox.Typing.PartialFns, hP])), by
      rw [hTW.admitted]; simpa only [env_types] using hadm'⟩

omit [Bridge.FunTyping] in
theorem intOrBool_baseTy_of_erase :
    ∀ (T : Ty), intOrBool (erase T) = true → intOrBool (baseTy T) = true
  | .RefinementType _ B _, h => by
    simp only [erase] at h; simp only [baseTy]; exact intOrBool_baseTy_of_erase B h
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erase, intOrBool] at h

omit [Bridge.FunTyping] in
theorem mem_erase_all : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | _ :: _, _, .head _ => by simp only [erase_all]; exact List.mem_cons_self
  | _ :: _, _, .tail _ h => by simp only [erase_all]; exact List.mem_cons_of_mem _ (mem_erase_all h)

/-- `has_type_of_funPlain` at a type of function values with the same erasure as one of integer
and Boolean parameters and result. -/
theorem has_type_of_funPlain_erase {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {T : Ty}
    {Ts' : List Ty} {U' : Ty} {x : Value}
    (hT : ∃ As B, T = .FunctionType As B ∧ (∀ A ∈ As, intOrBool (baseTy A) = true) ∧
      intOrBool (baseTy B) = true)
    (he : erase (.FunctionType Ts' U') = erase T) (hP : R.total = false)
    (h : FunPlain O R (.FunctionType Ts' U') x) (E : List Binding) :
    O.has_type R.program (.Env [] E) x (erase T) = true := by
  obtain ⟨As, B, rfl, hAs, hB⟩ := hT
  simp only [erase, Ty.FunctionType.injEq] at he
  have := has_type_of_funPlain hO hTW (fun T0 h0 => ?_) ?_ hP h E
  · simp only [erase] at this ⊢
    rw [he.1, he.2] at this
    exact this
  · obtain ⟨A, hA, hAe⟩ := mem_erase_all_inv (he.1 ▸ mem_erase_all h0)
    apply intOrBool_baseTy_of_erase
    rw [← hAe, erase_of_intOrBool A (hAs A hA)]
    exact hAs A hA
  · apply intOrBool_baseTy_of_erase
    rw [he.2, erase_of_intOrBool B hB]
    exact hB

end Inox.Joined
