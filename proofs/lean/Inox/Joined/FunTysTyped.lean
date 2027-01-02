/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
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
# The types of the variables of a typed input pass `funTysOk`

`InputRead.funTysOk` compares the types of the variables of the input as the checker reads them
(`InputRead.vars`) with those that the input declares where the two differ (`InputRead.funTys`,
`InputRead.tyOf`). Where the reader reads each variable that it records at the type `varTy` of the
recorded type (`ReadsVars`), the check is one of each variable on its own (`VarTyOk`), and
`funTysOk_of_typed` gives it. A variable of a refined type or of a set of refined elements whose
refinements mention other variables is read at the type without them, and its refinements as
constraints (`refinedVars` in `readInputKindsRaw`), so that `closedIn` refuses nothing there.

`VarTyOk` is what the check refuses of typed inputs, as [What a certificate
passes](../../doc/accepted-checks.md) lists:
- a variable of a function type with refinements (`isArrow`);
- under total functions, function values whose parameters have refinements, where they needn't
  terminate only at these (`InputRead.compOk`, `InputRead.fnOk`);
- a variable other than a function value, or of a set or a refined type, whose refinements mention
  other variables, or have lambdas, quantifiers or propositions, or calls at refined type arguments,
  or are nested more than 100 deep (`closedIn`, `varClosed`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The reader reads each variable whose declared type it records (`InputRead.funTys`) at the type
`varTy` of that type, without its refinements. -/
def InputRead.ReadsVars (R : InputRead) : Prop :=
  ∀ x T T', (x, T) ∈ R.vars → R.funTys.lookup x = some T' → varTy T' = T

/-- The sets and the refined types, which the checker reads without their refinements (`varTy`). -/
def setOrRef : Ty → Bool
  | .SetType _ | .RefinementType _ _ _ => true
  | _ => false

/-- What `funTysOk` asks of a variable `x` that the checker reads at the type `T`, of the declared
type `D = R.tyOf x T`: a set or a refined type that the reader records mentions no variable
(`closedIn`); a type of function values is a type of functions itself, not a refinement of one
(`isArrow`); the function values of the type, and of the components of its tuples, are of types of
`InputRead.fnOk` (`InputRead.compOk`); and the type of another value, as the checker reads it,
mentions no variable (`varClosed`). -/
structure InputRead.VarTyOk (R : InputRead) (x : Id) (T : Ty) : Prop where
  closed : (R.funTys.lookup x).isSome = true → setOrRef (R.tyOf x T) = true →
    closedIn 100 [] (R.tyOf x T) = true
  arrow : isFnTy (R.tyOf x T) = true → isArrow (R.tyOf x T) = true
  comps : R.compOk (R.tyOf x T) = true
  plain : isFnTy (R.tyOf x T) = false → varClosed T = true

/-- **The types of the variables of a typed input pass `funTysOk`**: where the reader reads the
variables that it records at the types without refinements of their declared types (`ReadsVars`), and
each variable is of `VarTyOk`. -/
theorem funTysOk_of_typed {R : InputRead} (hR : R.ReadsVars)
    (hT : ∀ p ∈ R.vars, R.VarTyOk p.1 p.2) : R.funTysOk = true := by
  unfold InputRead.funTysOk
  simp only [List.all_eq_true, Bool.and_eq_true]
  refine ⟨⟨fun ⟨x, T⟩ hp => ?_, fun ⟨x, T⟩ hp => ?_⟩, fun ⟨x, T⟩ hp => ?_⟩
  · dsimp only
    split
    · next T' hl =>
      rw [← hR x T T' hp hl]
      simp only [Bool.and_eq_true]
      refine ⟨Inox.Lowered.tyEq_refl _ _, ?_⟩
      have hc := (hT _ hp).closed (by simp [hl])
      simp only [InputRead.tyOf, hl, Option.getD_some] at hc
      cases T' <;> simp only [setOrRef, forall_const] at hc <;> simp [hc]
    · rfl
  · dsimp only
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, (hT _ hp).comps⟩
    cases hf : isFnTy (R.tyOf x T)
    · exact .inl rfl
    · exact .inr ((hT _ hp).arrow hf)
  · dsimp only
    simp only [Bool.or_eq_true]
    cases hf : isFnTy (R.tyOf x T)
    · exact .inr ((hT _ hp).plain hf)
    · exact .inl rfl

end Inox.Joined
