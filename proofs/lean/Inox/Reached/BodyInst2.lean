/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Check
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
# Instances of quantifiers of two variables that bodies assume

A body may assume universal quantifiers of two variables, in a chain of assumptions or in a
conjunction that it assumes (`bodyAssumes`). Inox states their instances at constants as facts
guarded by the guards of the calls whose evaluation goes through them. `Paths.bodyInst2` accepts
such an instance, as `Paths.bodyInst` does for quantifiers of one variable; its soundness is
`bodyInst2_sound` (`Inox/Reached/BodyInst2Sound.lean`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Semantics

mutual
/-- The terms that the expression `e` assumes with `PropAssume`, in a chain of assumptions and in
the conjunctions of their conditions: those of a body that may be quantifiers. -/
def bodyAssumes : Expr → List Expr
  | .PropAssume p b => p :: bodyAssumes b
  | .Assume p b => bodyAssumes p ++ bodyAssumes b
  | .And es => bodyAssumesL es
  | _ => []

/-- `bodyAssumes` of each expression of `es`. -/
def bodyAssumesL : List Expr → List Expr
  | [] => []
  | e :: es => bodyAssumes e ++ bodyAssumesL es
end

/-- `ψ` is the instance of the universal quantifier of two variables `φ` at constants. -/
def inst2 (φ ψ : SmtTerm) : Bool :=
  match φ with
  | .not (.exists s1 T1 (.exists s2 T2 (.not b))) =>
    noBinder b && decide (__smtx_typeof b = .Bool) && decide (__smtx_type_wf T1 = true) &&
      decide (__smtx_type_wf T2 = true) &&
      (consts ψ).any fun k1 => decide (k1.2 = T1) && (consts ψ).any fun k2 =>
        decide (k2.2 = T2) &&
          decide (ψ = substVar s1 T1 (.UConst k1.1 T1) (substVar s2 T2 (.UConst k2.1 T2) b))
  | _ => false

/-- `ψ` is the instance at constants of a universal quantifier of two variables that the
evaluation of the call `c'` goes through, under the literals `K`, as an assumption of the body
read from the equation of the function of `c'` (`bodyAssumes`), with the arguments of `c'`, which
have no variables, for its parameters. -/
def bodyInst2B (D : List Data) (S : List Sig) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (ψ c' : SmtTerm) : Bool :=
  (smtArgs c').all noVarB && eqs.any fun e =>
    decide (smtHead (lhsOf e) = smtHead c') && paramsB e.params (smtArgs c') &&
      (bodyAssumes (bodyOf e)).any fun a =>
        let σ := bindParams e.params (smtArgs c')
        let φ := substSmt σ (tr D S (sigOf e).params a)
        assumesW D S (sigOf e).params (substSmt σ) K φ (bodyOf e) && inst2 φ ψ && qNoReal φ

/-- `φ` is `(=> g ψ)`, or `(=> g (=> h ψ))`, where `ψ` is an instance of a universal quantifier
of two variables that a body assumes (`bodyInst2B`), where the evaluation of a call of `J` goes
through it, under the literals that `g` makes known, which make the guard of the call true. -/
def Paths.bodyInst2 (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) :
    SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      J.any fun q =>
        decide (known (p.under g) q.1 = some true) &&
          (bodyInst2B D S p.eqs (p.under g) ψ q.2 || match ψ with
            | .imp h ψ' => decide (__smtx_typeof h = .Bool) &&
                bodyInst2B D S p.eqs (p.under g) ψ' q.2
            | _ => false)
  | _ => false

end Inox.Bridge
