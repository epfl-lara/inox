/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.BuiltCalls
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The calls in the instances of the quantifiers of the query

Evaluation goes through the calls of the body of a universal quantifier that the query assumes, at each
value. `Inox.Bridge.reachedBy` finds a call `c` of the steps in the instances of the quantifier at an
argument of `c`. The parameter can also be inside an argument, as in `f(u(p(x, n)))`, and the steps can
name the arguments by constants. `allVals` reads the instance off the normal forms (`Paths.normSel`) of
the call and of the calls of the body (`matchVar`), and `inv_allVals` proves that the calls that it gives
have values.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The terms at the positions of `t` where `p` has the constant `x`. -/
def matchVar (x : SmtTerm) : SmtTerm → SmtTerm → List SmtTerm
  | .Apply f a, .Apply g b => matchVar x f g ++ matchVar x a b
  | .plus a b, .plus c d | .neg a b, .neg c d | .mult a b, .mult c d => matchVar x a c ++ matchVar x b d
  | p, t => if decide (p = x) then [t] else []

/-- The call `c`, with the normal forms of its arguments. -/
def normCall (p : Paths) (c : SmtTerm) : SmtTerm := spine (smtHead c) ((smtArgs c).map p.normSel)

/-- The calls of the steps of `r` that are, up to the normal forms of their arguments, calls that evaluation
goes through in instances of the quantifiers that the query assumes, under their guards. -/
def allVals (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  let p := Inox.Rules.pathsI r
  if p.alls.isEmpty then [] else
  -- a term of the type of the parameter, for the calls that don't mention it
  let ts := .Numeral 0 :: .Boolean true :: stepSubterms r
  let A := p.alls.map fun a => (a, ts.find? fun u => paramsB [(a.1, a.2.1)] [u],
    (appTerms a.2.2).map fun t => (t, normCall p t))
  (Inox.Rules.clauseCalls r fun _ => true).filter fun q =>
    let c := normCall p q.2
    A.any fun (a, d, ts) => ts.any fun (t, n) => decide (smtHead t = smtHead q.2) &&
      ((match matchVar (.UConst a.1 a.2.1) n c with | [] => d.toList | us => us.eraseDups).any fun u =>
        let i := substSmt (bindParams [(a.1, a.2.1)] [u]) t
        decide (normCall p i = c) && reachesAll (p.under q.1) i a u)

/-- **The calls of `allVals` have values** where their guards hold, in a model where the paths of the steps
have their meaning. -/
theorem inv_allVals [FunTyping] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {r : TermSteps}
    (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P) {Γ : List (Id × Ty)}
    {env : Env} (hEnv : EnvTy (dataOf r) Γ env) {M : SmtModel}
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M) :
    Inv G O P (dataOf r) (sigsR r) M (allVals r) := by
  unfold allVals
  dsimp only
  split
  · exact fun _ h => by cases h
  intro q hq hd
  have h := (List.mem_filter.mp hq).2
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_map] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, ⟨t, n⟩, -, -, u, -, he, hr⟩ := h
  have hK := kSound_under hty hC.wf
    (kSound_append (kSound_closeK hC.close
      ((Inox.Rules.pathsI r).defs.length + (Inox.Rules.pathsI r).ones.length) (lits_sound q.1 true hd)) hC.known)
  obtain ⟨x, T, b, rfl, hT, hB, hb, hsb, hasm⟩ := hC.alls.2 a ha
  have hcall := called_of_reachesAll hO hTW hty hS hP hEnv hC.wf hC.calls hC.vars hK hT hB hb hsb hC.alls.1
    hasm hr
  have hev := eval_normSel hC hty
  refine (Inox.Rules.called_map hev).mp ?_
  change Called G O P _ _ M (normCall _ q.2)
  rw [← he]
  exact (Inox.Rules.called_map hev).mpr hcall

end Inox.Certify
