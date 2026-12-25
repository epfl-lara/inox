/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Functions that are answered with values of their bodies

The theorems about certificates use the body of a function through its equation: where a call has
a value, so has the body, the same SMT value, with some fuel (`BodyUnfold`,
`Inox/Bridge/Translation.lean`), and some of them conversely, where the body has a value, so has the
call. Both hold of a function whose calls are unfolded (`HasBodyW`). A graph that answers the calls
of a function with values of its body gives the first (`bodyUnfold_of_graph`), without the evaluation
of the body unfolding any call that it answers, but not the second: the body may have a value where
the graph answers nothing.

That is what the functions of a program with quotients need. A read of a representation that isn't
of a value constructed in place gives the chosen member of the class, and a function that is
defined on every member, with results that can't be told apart, may still not terminate when it is
unfolded with these reads. Its results are the answers of a graph, on the arguments where the call
in the input has a value.

The rules take the function of an equation marked `answered` (`Equation.answered`) to be unfolded,
or answered with values that its body has (`BodyOk`): they use only the first half of the equation
for it, and leave it out of the rules that go from a body that has a value to its call. The theorem
on the query of a certificate with such functions is `no_solutionQ_rules`, under
`AnswerOk`, which `answerOk_of_graph` gives.
-/

namespace Inox.Quotient
open Inox.Semantics
open Inox.Bridge

section
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data}

/-- A function whose calls the graph answers with values that its body has, each with some fuel, up
to the same SMT value, satisfies the first half of the equation of its body. Its body may have a value
where the graph answers nothing: there is no second half. -/
theorem bodyUnfold_of_graph {s : Sig} {ws : List (Id × Expr)} {body : Expr}
    {g : List Value → Result Value} (hg : G s.name = some g)
    (h : ∀ vs bs v, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      bind_all (s.params.map Prod.fst) vs = .Ok bs → g vs = .Ok v →
        ∃ m w, feval G O P m (Env.Env (bind_types [] [] []) bs) (wrapRefs ws body) = .Ok w ∧
          trV D w = trV D v) :
    BodyUnfold G O P D s ws body := by
  intro vs hvs n v hc bs hbs
  by_cases hn : n ≤ 0
  · rw [fcall_zero hn] at hc; cases hc
  · rw [fcall_graph hg hn] at hc; exact h vs bs v hvs hbs hc

/-- The equation of such a function, marked `answered`, of a function that is no predicate and
that the graph answers with values of its type, without getting stuck where the function is marked safe, is one that the rules may use
(`AnswerOk`). -/
theorem answerOk_of_graph {e : Equation} (ha : e.answered = true)
    (hp : (sigOf e).prop = false) (hs : (sigOf e).safe = true → AnswersNS G D (sigOf e)) (hT : GraphTy G D (sigOf e))
    {g : List Value → Result Value} (hg : G (sigOf e).name = some g)
    (h : ∀ vs bs v, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
      bind_all ((sigOf e).params.map Prod.fst) vs = .Ok bs → g vs = .Ok v →
        ∃ m w, feval G O P m (Env.Env (bind_types [] [] []) bs) (wrapRefs (refsOf e) (bodyOf e)) =
          .Ok w ∧ trV D w = trV D v) :
    AnswerOk G O P D e :=
  .inr ⟨ha, hp, hs, hT, bodyUnfold_of_graph hg h⟩

end

end Inox.Quotient
