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
# The unfoldings of predicates

A predicate is a function whose body is a proposition (`Sig.prop`). The facts that unfold one of
its calls are instances of its defining equation, whose binders are the quantifiers of its body.
`predEq` accepts such an instance where the call is a conjunct of a proposition of the query, so
that a solution makes the call hold. Inox puts in place of each quantifier of the body a local
symbol whose guarded definition is its instance at a counterexample, so the check is that the
body, at the arguments of the call, implies the unfolded term (`implies`): a local symbol is true
where the quantifier is. The instance then holds in the models of the clauses where the calls of
the predicates agree with their truth (`predEq_sound`, `Inox/Reached/PredSound.lean`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Semantics
open Inox.Extend

/-- The conjuncts of the proposition `q`: itself and, where it is a conjunction, its operands. -/
def conjuncts : Expr → List Expr
  | .PropAnd es => .PropAnd es :: es
  | e => [e]

/-- `lhs` is the term of a call that is a conjunct of an expression of the query `qs`. -/
def queryCall (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qs : List Expr)
    (lhs : SmtTerm) : Bool :=
  qs.any fun q => (conjuncts q).any fun c =>
    match c with
    | .FunctionInvocation _ [] _ => decide (tr D S Γ c = lhs)
    | _ => false

/-- `t` holds under the literals `K`: it is true in `K`, a conjunction of terms that hold, or the
negation of a term that is false in `K`, or `true`. -/
def holdsK (K : List (SmtTerm × Bool)) (t : SmtTerm) : Bool :=
  K.contains (t, true) || match t with
    | .and x y => holdsK K x && holdsK K y
    | .not z => K.contains (z, false)
    | .Boolean b => b
    | _ => false

/-- The guard `g` holds under the literals `K`: it holds (`holdsK`), or a definition of the steps
`fresh` gives it a value that holds. -/
def guardK (fresh : List Step) (K : List (SmtTerm × Bool)) (g : SmtTerm) : Bool :=
  holdsK K g || fresh.any fun st => match st with
    | .define c rhs => decide (__eo_to_smt c = g) && holdsK K (__eo_to_smt rhs)
    | _ => false

/-- The local symbol `c` of sort `cT` has, under the literals `K`, the value of the instance of
the universal quantifier `B` at a constant: a guarded definition of the steps `fresh` whose guard
holds under `K` (`guardK`) gives it the value of that instance, or of `(=> true ψ)` for it. -/
def instImp (fresh : List Step) (K : List (SmtTerm × Bool)) (B : SmtTerm) (c : native_String)
    (cT : SmtType) : Bool :=
  match B with
  | .not (.exists s T (.not b)) =>
    noBinder b && decide (__smtx_typeof b = .Bool) && decide (__smtx_type_wf T = true) &&
      fresh.any fun st => match st with
        | .defineGuarded c' g' rhs' =>
          decide (__eo_to_smt c' = .UConst c cT) && guardK fresh K (__eo_to_smt g') &&
            (consts (__eo_to_smt rhs')).any fun kc =>
              decide (kc.2 = T) &&
                (decide (__eo_to_smt rhs' = substVar s T (.UConst kc.1 T) b) ||
                  decide (__eo_to_smt rhs' = .imp (.Boolean true) (substVar s T (.UConst kc.1 T) b)))
        | _ => false
  | _ => false

/-- `B` is a disjunction. -/
def isOrB : SmtTerm → Bool
  | .or _ _ => true
  | _ => false

/-- Where `B` is true, so is `R`, under the literals `K`: they are the same, `B` is false or a
disjunction of terms that each imply `R`, or, where `B` is not a disjunction, so that the
search stays polynomial, `R` is a disjunction of which the first term is implied, or the second where the first is false, or `R`
is a local symbol that has the value of an instance of the universal quantifier `B` (`instImp`). -/
def implies (fresh : List Step) (K : List (SmtTerm × Bool)) : Nat → SmtTerm → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, B, R =>
    decide (B = R) ||
    (match B with
      | .Boolean false => true
      | .or B1 B2 => implies fresh K n B1 R && implies fresh K n B2 R
      | _ => false) ||
    (!isOrB B && match R with
      | .or R1 R2 => implies fresh K n B R1 || implies fresh ((R1, false) :: K) n B R2
      | .UConst c cT => instImp fresh K B c cT
      | _ => false)

/-- `(= lhs rhs)` unfolds a call `lhs` of a predicate of `eqs` that is a conjunct of an expression
of the query `qs`, under the literals `K`: the instance of the body of the predicate at the
arguments of `lhs`, which have no variables, implies `rhs` (`implies`). -/
def predEq0 (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (eqs : List Equation)
    (qs : List Expr) (fresh : List Step) (K : List (SmtTerm × Bool)) (lhs rhs : SmtTerm) : Bool :=
  (eqs.any fun e => (sigOf e).prop && decide (smtHead (lhsOf e) = smtHead lhs)) &&
    queryCall D S Γ qs lhs && decide (__smtx_typeof rhs = .Bool) && eqs.any fun e =>
    (sigOf e).prop && decide (smtHead (lhsOf e) = smtHead lhs) &&
      paramsB e.params (smtArgs lhs) && (smtArgs lhs).all noVarB &&
      quantOnly (__eo_to_smt e.term) &&
      match __eo_to_smt e.term with
      | .eq _ B => implies fresh K 1000
          (substSmt (bindParams e.params (smtArgs lhs)) B) rhs
      | _ => false

/-- `φ` is `(= lhs rhs)` or `(=> g (= lhs rhs))`, where `(= lhs rhs)` unfolds a call of a
predicate that is a conjunct of the query (`predEq0`), under the literals of `g`. -/
def predEq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (eqs : List Equation)
    (qs : List Expr) (fresh : List Step) : SmtTerm → Bool
  | .imp g (.eq lhs rhs) => decide (__smtx_typeof g = .Bool) &&
      predEq0 D S Γ eqs qs fresh (lits g true) lhs rhs
  | .eq lhs rhs => predEq0 D S Γ eqs qs fresh [] lhs rhs
  | _ => false

/-- The expressions of the query that are propositions, not of `QTy`. -/
def propQuery (r : TermSteps) : List Expr :=
  (queryOf r.tuples (appIds r) r.query).filter fun q =>
    !(inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q).isSome

end Inox.Bridge
