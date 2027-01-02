/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtraCalls
public import Inox.Joined.NamedLams
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Variables that only lambdas mention

The solver doesn't name a variable of the input, or an uninterpreted function, that only lambdas which
the query passes on mention, as `g` in `p (fun x => g (x + a))`: it only says that the lambda is equal to
others where these capture equal values. The query is then read with a constant of its own for the
variable, which it says to be equal to itself (`TermSteps.withOwn`), so that the lambda is linked as others
are, and the rules for equal lambdas apply. Where the solver unfolds the call of such a lambda, the facts
about the body name the variable, and the constant is the one of these facts. This adds nothing to what the query assumes: any model
satisfies it, and the certificate is of the same assumptions.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Semantics

/-- The lambdas of the constraint `e`, `n` deep, also those that it compares as functions. -/
def propLams : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List (List Param × Expr) := es.flatMap (propLams n)
    match e with
    | .ExtEquals a b | .ExtSubsetOf a b | .ExtElementOfSet a b => all [a, b]
    | .PropNot a | .Not a | .Forall _ a => propLams n a
    | .PropAnd es | .PropOr es | .And es | .Or es => all es
    | .PropImplies a b | .Implies a b | .PropEquals a b | .PropAssume a b | .Assume a b | .Let _ a b => all [a, b]
    | .PropIf a b c | .IfExpr a b c => all [a, b, c]
    | e => Inox.Joined.lamsIn 1000 e

/-- The variables of the input that lambdas of its constraints or of the bodies of its functions capture and that
the link `L` gives no variable of the query, with their types. -/
def goneVars (R : InputRead) (L : Link) : List (Id × Ty) :=
  let ls := (R.query.flatMap fun q => propLams 1000 (R.steppedOf q)) ++
    R.funs.flatMap fun | .FunDef _ _ _ _ _ b => propLams 1000 b
  if ls.isEmpty then [] else
  R.vars.filter fun (x, _) => (L.ρ.lookup x).isNone && ls.any fun (ps, b) => occurs_free x (.Lambda ps b)

/-- A sort of Logos for the values of the variable of the type `T`, of those of the constants `cs`: that of
codes for function values. -/
def ownSort (r : TermSteps) (L : Link) (cs : List Term) (T : Ty) : Option Term :=
  match erase T with
  | .FunctionType _ _ | .IntegerType => some (.UOp .Int)
  | .BooleanType => some .Bool
  | T => cs.findSome? fun
    | .UConst _ U =>
      if Inox.Lowered.tyEq 1000 (tyOf r.tuples (__eo_to_smt_type U)) (lowTy L.τs L.μ T) then some U else none
    | _ => none

/-- Constants for the variables of `goneVars`: the one that `named`, the variables that the certificate names,
gives where the steps `r` have it, which only their facts then mention, or else one whose number they don't
have. -/
def ownConsts (R : InputRead) (r : TermSteps) (L : Link) (named : List (Id × Id) := []) :
    List (Id × Nat × Term) :=
  let gone := goneVars R L
  if gone.isEmpty then [] else
  let cs := (r.assums ++ r.base ++ r.query ++ r.facts ++ r.equations.map (·.term) ++
    r.lambdas.map (·.term)).foldl constTerms []
  let n := ((cs ++ r.fresh.filterMap fun | .define c _ => some c | _ => none).filterMap constNumber).foldl max 0
  let known (x : Id) : Option (Id × Nat × Term) := (named.lookup x).bind fun y => cs.findSome? fun
    | .UConst i S => match __eo_to_smt (.UConst i S) with
      | .UConst s _ => if idOf s == y then some (x, i, S) else none
      | _ => none
    | _ => none
  gone.zipIdx.filterMap fun ((x, T), i) =>
    (known x).or ((ownSort r L cs T).map fun S => (x, n + 1 + i, S))

/-- The constants of the steps `r` that the variables `ys` of the query stand for. -/
def constsNamed (r : TermSteps) (ys : List Id) : List Term :=
  ((r.assums ++ r.base ++ r.query ++ r.facts ++ r.equations.map (·.term) ++ r.lambdas.map (·.term)).foldl constTerms
    []).filter fun c => match __eo_to_smt c with
      | .UConst s _ => ys.contains (idOf s)
      | _ => false

/-- The steps `r` whose query says that the constants `own` are equal to themselves. -/
def withOwn (r : TermSteps) (own : List (Id × Nat × Term)) : TermSteps :=
  let es := own.map fun (_, i, S) => Term.Apply (.Apply (.UOp .eq) (.UConst i S)) (.UConst i S)
  { r with base := r.base ++ es, query := r.query ++ es }

theorem withOwn_same (r : TermSteps) (own : List (Id × Nat × Term)) :
    (withOwn r own).assums = r.assums ∧ (withOwn r own).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The names of the query of the variables that `own` gives constants. -/
def ownNames (own : List (Id × Nat × Term)) : List (Id × Id) :=
  own.map fun (x, i, S) => (x, match __eo_to_smt (.UConst i S) with
    | .UConst s _ => idOf s
    | _ => "")

end Inox.Certify
