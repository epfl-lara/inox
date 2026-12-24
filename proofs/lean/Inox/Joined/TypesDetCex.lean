/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerType
public import Inox.Joined.UnfoundedFn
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
# An oracle that admits every closure doesn't determine the types of the closures it admits

`TypesDet O P` asks that the questions of the types of the closures that `O` admits in `P` be
determined. In the program `P0` of `def F(): Prop = ¬F()` and
`def G(): Unit => Int = (u: Unit) => assume(F()) 0`, where functions are total, the closure `f0` of
the lambda of `G` type checks at `Unit => Int`, a type of `knTy`, and whether it terminates isn't
determined (`UnfoundedFn.not_wf_terminates`). So no oracle that admits it has `TypesDet` at `P0`
(`not_typesDet`), and `Oracle.TypingWF`, which asks the oracle to admit every closure, rules
`TypesDet` out at `P0` (`not_typingWF_typesDet`): the hypotheses `∀ P, O.TypingWF P` and
`∀ P, TypesDet O P` of `certifyTotal_sound` never hold together (`not_all_typingWF_typesDet`).

An oracle that has `TypesDet` at `P0` must then leave out `f0`, the value of `G()`, so the
evaluation of `P0` gives values outside of their types: `TypesDet` can only hold of the programs
whose assumptions are well-founded, as `semantics.md` asks of admissible programs.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Semantics.UnfoundedFn

variable {O : Oracle}

/-- The type of `f0`. -/
abbrev T0 : Ty := .FunctionType [.UnitType] .IntegerType

theorem kn_T0 : Kn P0 T0 := by decide

/-- The instance of `F` that the body of `f0` calls. -/
def GT0 : List (Id × List Ty × List Ty × Ty) := [(F, [], [], .PropType)]

theorem gtOk_GT0 : GTOk P0 GT0 := by
  intro q hq
  simp only [GT0, List.mem_singleton] at hq
  subst hq
  exact ⟨F, [], [], [], .PropType, L, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- `f0` type checks at `Unit => Int`. -/
theorem tcv_f0 : TCV O P0 T0 f0 :=
  TCV.clo (ps := [.Param u .UnitType]) (b := body) (tys := []) (vs := []) (U := .IntegerType)
    GT0 gtOk_GT0 [] [] rfl
    (fun x hx => by
      simp only [occurs_free, occurs_free_params, param_ids, mem_id, body, A, u,
        occurs_free_exprs, occurs_free_types] at hx
      simp_all [occurs_free_type])
    (fun _ _ _ h => by simp [ibVarTy] at h) tyAgree_nil

theorem admitted_f0 (hO : O.SoundRest) (ha : O.admits P0 T0 f0 = true) :
    admitted O P0 T0 f0 = true := by
  have h1 : admissible O P0 T0 f0 = true :=
    admissible_of_tcv hO (show TCV O P0 (erase T0) f0 from tcv_f0)
  have h2 : erase T0 = T0 := rfl
  simp only [admitted, h1, Bool.true_and]
  rw [f0, h2, ← f0, ha]
  simp [f0]

/-- No oracle that admits `f0` determines the questions of the types of the closures that it
admits in `P0`. -/
theorem not_typesDet (hO : O.SoundRest) (ha : O.admits P0 T0 f0 = true) : ¬TypesDet O P0 :=
  fun hD => not_wf_terminates (.Env [] []) (hD.fn (E := []) kn_T0 (admitted_f0 hO ha)).2.1

/-- An oracle that admits every closure doesn't determine the questions of the types of the
closures that it admits in `P0`: no oracle admitting every closure meets `TypesDet` at every
program, which is why `Oracle.TypingWF` asks only for the closures of `AdmitNeed`. -/
theorem not_all_admits_typesDet (hO : O.SoundRest) :
    ¬((∀ P t v, O.admits P t v = true) ∧ ∀ P, TypesDet O P) :=
  fun ⟨hA, hD⟩ => not_typesDet hO (hA _ _ _) (hD P0)

end Inox.Joined
