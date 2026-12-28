/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Model
public import Inox.Joined.TypingGraphTy
import all Inox.Semantics

@[expose] public section


/-!
# The typing symbols in the graph of the intended model

The query assumes each of its free variables of its type, which the checker reads as the call of
the typing symbol of that type on the variable (`(typing.<T> x)`). In the intended model the
typing symbols are interpreted by `typingGS` (`TysGraph`), so that their calls on the terms that
hold lowerings of values of their types are `true` (`Inox.TypedTerms.typingLeaf_ok`).
-/

namespace Inox.Rules

open SmtEval
open Smtm
open Inox.Bridge
open Inox.Semantics
open Inox.Lowered
open Inox.Joined

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

/-- The graph interprets each typing symbol `g` of `tys` by `typingGB` of the type `T` at the kind
`k` of its first entry `(g, k, T)`, with the codes `C T` of function values: `opn` says which of them
are also `true` of the function values whose typing isn't determined to fail. -/
def TysGraph (opn : Id → Inox.Joined.Mng) (G : Graph) (D : List Data) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Ty → Codes) (tys : List (Id × LK × Ty)) : Prop :=
  ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) →
    G g = some (typingGB (opn g) D O Ps K (C T) (.Env [] []) k T)

/-- The call of a typing symbol of `S` whose only parameter is an integer, on an integer literal,
holds in the models where the calls agree, where the graph interprets the symbol by `typingGB` of
a type that the integer is the lowering of a value of. -/
theorem typLitClause_hold {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {opn : Id → Inox.Joined.Mng} {Ps : Program} {K : CMap} {C : Ty → Codes}
    {tys : List (Id × LK × Ty)} {M : SmtModel} {s : Sig} {g0 : Id} {k : LK} {T : Ty} {n : Int}
    (hG : TysGraph opn G D O Ps K C tys) (hcalls : CallsOk G O P D S 1 M) (hs : s ∈ S)
    (hprop : s.prop = false) (hB : s.params.map Prod.snd = [.IntegerType])
    (hT : tys.find? (·.1 == s.name) = some (g0, k, T))
    (hty : TypingAtC O Ps K (C T) (opn s.name).ct (.Env [] []) k T (.IntV n)) :
    __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef D).ty) (.Numeral n)) =
      .Boolean true := by
  have hGg := hG _ _ _ _ hT
  have hcall : fcall G O P 1 s.name [] [] [.IntV n] = .Ok (.BoolV true) := by
    rw [fcall_graph hGg (by decide)]
    exact typingGB_of hty
  have hF : List.Forall₂ (HasV D) [.IntV n] (s.params.map Prod.snd) := by
    rw [hB]; exact .cons trivial .nil
  have happ := hcalls.1 s hs hprop [] [.IntV n] _ hF hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) (.Numeral n))
      = spine (.UConst (nm s.name) (s.toDef D).ty) [.Numeral n] from rfl,
    eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil] at happ ⊢
  exact happ

end Inox.Rules
