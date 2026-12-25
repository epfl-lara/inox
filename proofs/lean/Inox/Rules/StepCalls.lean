/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Rules.Kinds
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
# The calls in the definitions of the script

`callsI` has the calls that the script equates with their unfoldings. The query also has calls that it
only names, such as the applications of the uninterpreted functions of the input, which have no
equations: `(=> b (= x (f a)))`. `stepCalls` gives those among the clauses of the steps and the facts
that evaluation goes through where their guards hold.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics

/-- The calls that `keep` accepts in the clauses of the steps and in the facts of `r`, each with the
guard of its clause. -/
def clauseCalls (r : TermSteps) (keep : SmtTerm → Bool) : List (SmtTerm × SmtTerm) :=
  (((extend r.base r.fresh ++ r.facts).map __eo_to_smt).flatMap fun
    | .imp g t => ((appTerms t).filter keep).map (g, ·)
    | t => ((appTerms t).filter keep).map (.Boolean true, ·)).uniqP

/-- The calls of `clauseCalls` that evaluation goes through where their guards hold, given that those
of `J` give values where theirs do. -/
def stepCalls (r : TermSteps) (keep : SmtTerm → Bool) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let p := pathsI r
  (clauseCalls r keep).filter fun q => !J.contains q &&
    (p.guards J q.1 q.2 || reachedBy p.eqs p.base p.alls J (p.under q.1) q.2)

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The guards of `stepCalls` imply that their calls give values, where those of `J` do. -/
theorem inv_stepCalls [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) (keep : SmtTerm → Bool) :
    Inv G O P D S M (J ++ stepCalls r keep J) := by
  refine inv_append hJ fun q hq hd => ?_
  have h := (List.mem_filter.mp hq).2
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · exact inv_guards hO hTW hty hS hP hEnv hC hJ h q List.mem_cons_self hd
  · exact called_of_reachedBy hO hTW hty hS hP hEnv hC hJ (kSound_under hty hC.wf
      (kSound_append (kSound_closeK hC.close ((pathsI r).defs.length + (pathsI r).ones.length)
        (lits_sound q.1 true hd)) hC.known)) h

end Sound

end Inox.Rules
