/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientApps
import all Inox.Semantics

@[expose] public section

/-!
# The answers of the dispatchers at the codes of typed function values

A variable of the input of a function type is lowered to the code of its value, and its
applications to calls of a dispatcher at that code. Where the type of the variable refines the
results, as `Int => {r : Int | r > 0}`, or the results of the results, as `Int => Int => {r : Int | r > 0}`,
the answers of the dispatchers at the code are lowerings of results of the function value, of these
refined types where the arguments are of the types of the parameters (`AnswersAt`). The clauses of the query about the refinements of the results of such calls rest on this.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The answers of the graph `G` at the dispatcher `g`, at the code `j` of a function value of the type `T`
of the input, where `ok` holds of the dispatcher: each answer, on arguments `vs'`, is the lowering of the
result of the function value on arguments `vs` lowered to `vs'`, and where these are of the types of the
parameters, as the input types them, with their refinements, the result is of the type of the result.
Where the results are codes of a dispatcher `g'`, the answer is the code of one whose answers at `g'` are
such too, at any depth. -/
def AnswersAt (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (E : Env)
    (ok : Id → List LK → LK → Prop) (G : Graph) : Id → Ty → Int → Prop
  | g, .FunctionType Ts U, j => ∀ ks k, S.apps g = some (ks, k) → ok g ks k → ∀ vs' gg r', G g = some gg →
      gg (.IntV j :: vs') = .Ok r' →
        ∃ vs u, Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S.cmap C ks vs vs' CT ∧
          VK S.cmap C k u r' CT ∧
          (O.have_types Ps E vs Ts = true → O.has_type Ps E u U = true ∧
            match k with
            | .code g' => ∃ j', r' = .IntV j' ∧ AnswersAt O Ps S C Cd CT E ok G g' U j'
            | _ => True)
  | _, _, _ => True

end Inox.Lowered
