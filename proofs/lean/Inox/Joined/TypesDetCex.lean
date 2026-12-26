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
(`not_typesDet`), as an oracle that admits every closure and lists the lambda of `G` does
(`not_typesDet_of_admitsAll`): `certifyTotal_sound` only asks its oracle to admit the closures that
the program lists.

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

/-- No oracle with which the semantics admits `f0` determines the questions of the types of the
closures that it admits in `P0`. -/
theorem not_typesDet (ha : admitted O P0 T0 f0 = true) : ¬TypesDet O P0 :=
  fun hD => not_wf_terminates (.Env [] []) (hD.fn (E := []) kn_T0 ha).2.1

/-- An oracle that admits every closure doesn't determine the questions of the types of the
closures that it admits in `P0`, where it lists the lambda of `G`: this is why `Oracle.TypingWF`
asks only for the closures of `AdmitNeed`. -/
theorem not_typesDet_of_admitsAll (hA : ∀ t v, O.admits P0 t v = true)
    (hf : admissible O P0 (O.lambdas P0) T0 f0 = true) : ¬TypesDet O P0 :=
  not_typesDet <| by
    simp only [admitted, hf, Bool.true_and]
    simp [f0, hA]

end Inox.Joined
