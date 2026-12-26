/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnAdmit
public import Inox.Joined.KeptAdmitted
import all Inox.Semantics

@[expose] public section


/-!
# The opaque closures of the encoded program

The oracle `encOracle` of the encoded program admits only the encodings of the functions of the input at the types
of functions that it is asked about (`ExactAt`). Evaluation makes other closures of these types, such as a function
of the program that tells two encodings of a bag apart. They are opaque (`Oracle.Opaque`): their bodies and captured
values type check, and nothing asks whether they are of their type. So this oracle admits each closure that type
checks or has it as opaque (`encOracle_opaqueOr`), and closures are opaque alike where they are equivalent
(`encOracle_opaqueEv`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Joined Inox.Equivalent

section
variable {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {G : List (Ty × Kind)}
  {L : List LambdaEntry}

/-- Every closure is opaque at the types of functions where the oracle of the encoded program admits only
encodings. -/
theorem encOracle_opaque (hG : ∀ T k, (T, k) ∈ G → ∃ ts u, T = .FunctionType ts u) {Ts : List Ty} {U : Ty}
    (h : ExactAt P N G (erase (.FunctionType Ts U))) (f : Value) :
    (encOracle O Ps P N R E T0 S G L).Opaque P Ts U f := by
  refine ⟨?_, ?_⟩ <;> rw [encOracle_admits_eq]
  · rw [opaqueTy, encAdmits_pi hG, tagAdmits_opaque h]
  · rw [encAdmits_pi hG, tagAdmits_plain h]

/-- Where `O` admits every closure, the oracle of the encoded program admits each closure that type checks, or has it
as opaque. -/
theorem encOracle_opaqueOr (hG : ∀ T k, (T, k) ∈ G → ∃ ts u, T = .FunctionType ts u) (hO : O.AdmitsAll P)
    {Ts : List Ty} {U : Ty} {f : Value}
    (h : admissible (encOracle O Ps P N R E T0 S G L) P ((encOracle O Ps P N R E T0 S G L).lambdas P)
      (.FunctionType Ts U) f = true) :
    admitted (encOracle O Ps P N R E T0 S G L) P (.FunctionType Ts U) f = true ∨
      (encOracle O Ps P N R E T0 S G L).Opaque P Ts U f := by
  by_cases he : ExactAt P N G (erase (.FunctionType Ts U))
  · exact .inr (encOracle_opaque hG he f)
  refine .inl ?_
  have ha : (encOracle O Ps P N R E T0 S G L).admits P (erase (.FunctionType Ts U)) f = true := by
    rw [encOracle_admits_eq, encAdmits, ite_eq_right fun h => he (.inl h.2), ite_eq_right fun h => he (.inr h.2),
      tagAdmits_eq (by simp [erase])]
    exact hO _ _
  cases f with
  | ClosureV ps b e => unfold admitted; simp only [h, ha, Bool.or_true, Bool.and_self]
  | _ =>
    unfold admissible at h
    simp only [decide_eq_true_eq, Bool.and_eq_true] at h
    obtain ⟨w, _, he, _, hw⟩ := h
    cases w with
    | ClosureV ps b e =>
      cases e
      obtain ⟨_, _, _, _, _, e, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm he)
      cases e
    | _ => simp [erase, value_checks] at hw

/-- Equivalent closures are opaque alike. -/
theorem _root_.Inox.Semantics.Oracle.Respects.opaqueEv {O : Oracle} (hR : O.Respects) (P : Program) :
    OpaqueEv O P := by
  have he : ∀ {v w : Value} (t : Ty), EV v w → O.admits P t v = O.admits P t w := fun {v w} t h => by
    have := hR.admits P t v w
    simp only [respects_admits, h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this
  intro Ts U v w h ⟨h1, h2⟩
  exact ⟨(he _ h).trans h1, (he _ h).trans h2⟩

/-- Equivalent closures are admitted alike. -/
theorem _root_.Inox.Semantics.Oracle.Respects.admittedEv {O : Oracle} (hR : O.Respects) (P : Program) :
    AdmittedEv O P := by
  intro Ts U v w h hw
  cases w with
  | ClosureV ps b e =>
    cases e
    obtain ⟨ps', b', tys, vs, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm h)
    obtain ⟨_, _, _, _, _, e, hj, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    cases e
    exact (Inox.QEquiv.admitted_equiv hR hj h).trans hw
  | _ => simp [admitted] at hw

end

end Inox.Encoded
