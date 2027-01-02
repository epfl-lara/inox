/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Admitting
public import Inox.Joined.NoAsmEquiv
public import Inox.Joined.NoAsmKnown
public import Inox.Joined.EvalAdmitsOf
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The oracle of the closures without assumptions

`noAsmOracle` is the oracle of the semantics, but that it admits in `P` only the closures of
`Oracle.AdmitNeed`: in programs whose functions are total, those whose evaluation, and that of the closures they capture, can't come to a
`PropAssume`, calling only safe functions (`safeAll P`). The
others are the closures whose typings needn't be determined (`Inox/Joined/TypesDetCex.lean`). The
oracle answers the extensional equalities by the greatest fixed point of their definitions
(`admitting`). It is sound, answers the extensional equalities as their definitions do,
respects equivalence, and meets `Oracle.TypingWF` at every program, as `certifyTotal_sound` asks.
Its quantifiers range over the closures of `AdmitNeed` only: a value of a type of functions is such
a closure, or one whose body is a literal or an error.
-/

namespace Inox.Joined

open Inox.Semantics Inox.QEquiv

/-- The closures that the oracle admits in `P`: those of `AdmitNeed P`, at every type. -/
noncomputable def noAsmA (P : Program) (_ : Ty) (v : Value) : Bool :=
  progPartial P || noAsmV (safeAll P) v

theorem noAsmA_ev : ∀ P t v w, equiv_value v w = true → noAsmA P t v = noAsmA P t w :=
  fun _ _ _ _ h => by simp only [noAsmA, NoAsmEquiv.noAsmV_ev h]

/-- The oracle of the semantics, but that it admits the closures of `AdmitNeed` only, and answers the
extensional equalities by the greatest fixed point of their definitions. -/
noncomputable def noAsmOracle : Oracle := admitting noAsmA lamEntries

/-- The oracle lists the lambdas of programs as the oracle of the semantics does. -/
theorem lamsListed_noAsm (P : Program) : LamsListed noAsmOracle P (genSig P) :=
  fun _ _ _ => by
    rw [show noAsmOracle.lambdas P = lamEntries P from rfl, mem_lamEntries]; rfl

theorem noAsmOracle_admits : noAsmOracle.admits = noAsmA := rfl

theorem noAsmOracle_typingDet : noAsmOracle.Answered := admitting_typingDet noAsmA_ev

/-- The oracle admits the closures that the proofs of typings take as admitted, in every
program. -/
theorem noAsmOracle_typingWF (P : Program) : noAsmOracle.TypingFull P := by
  have hN : noAsmOracle.NoOpaque P := fun _ _ f ⟨h1, h2⟩ => by
    rw [noAsmOracle_admits] at h1 h2
    simp only [noAsmA] at h1 h2
    rw [h1] at h2; cases h2
  refine .of_admits noAsmOracle_typingDet fun t v => ?_
  show noAsmA P t v = true ↔ _
  constructor
  · intro h
    simp only [noAsmA, Bool.or_eq_true] at h
    exact .inr h
  · rintro ((h | h) | h | h)
    · exact h t v
    · exact absurd hN h
    · simp [noAsmA, h]
    · simp [noAsmA, h]

theorem noAsmOracle_sound : noAsmOracle.Sound := admitting_sound noAsmA_ev

theorem noAsmOracle_extCoherent : noAsmOracle.ExtCoherent := admitting_extCoherent noAsmA_ev

theorem noAsmOracle_respects : noAsmOracle.Respects := admitting_respects noAsmA_ev

/-- The oracle determines the types of the closures that it admits where functions are total, at
the types of functions of `knR`. -/
theorem noAsmOracle_typesDetR {P : Program} [KeepsAdmitted noAsmOracle P] (hP : progPartial P = false) :
    TypesDetR noAsmOracle P :=
  typesDetR_noAsm noAsmOracle_sound fun t v => by
    show noAsmA P t v = _
    simp [noAsmA, hP]

/-- The oracle determines the types of the closures that it admits where functions are total. -/
theorem noAsmOracle_typesDet {P : Program} [KeepsAdmitted noAsmOracle P] (hP : progPartial P = false) : TypesDet noAsmOracle P :=
  (noAsmOracle_typesDetR hP).det

end Inox.Joined
