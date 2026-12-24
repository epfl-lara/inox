/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Cpc.Logos
public import Cpc.SmtTranslate
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval

/-!
# Matching instances of universal quantifiers

The definitions of `Inox/Instantiate.lean`, which the checker computes: the terms for the
variables of a quantifier of which a term is an instance, and whether it is one. They only need
the definitions of Logos, so that the checker can be built without the proofs of Logos;
`Inox/Instantiate.lean` proves them sound.
-/

@[expose] public section

namespace Inox.Instantiate

open Eo
open SmtEval
open Smtm

/-- The elements of the list `t` of Eo. -/
def eoList : Term → List Term
  | .Apply (.Apply .__eo_List_cons t) ts => t :: eoList ts
  | _ => []

/-- The list of Eo of the terms `ts`. -/
def mkList : List Term → Term
  | [] => .__eo_List_nil
  | t :: ts => .Apply (.Apply .__eo_List_cons t) (mkList ts)

/-- The universal quantifiers that `t` has. -/
def foralls : Term → List Term
  | .Apply (.Apply (.UOp .forall) xs) F => .Apply (.Apply (.UOp .forall) xs) F :: foralls F
  | .Apply f a => foralls f ++ foralls a
  | _ => []

/-- `t` without its marked assumptions (`markAssumes`): `b` for each `(ite (xor c false) b b)`. -/
def unmarked : Term → Term
  | .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.Apply (.UOp .xor) _) (.Boolean false))) b) _ =>
    unmarked b
  | .Apply f a => .Apply (unmarked f) (unmarked a)
  | t => t

/-- The universal quantifiers of the terms `ts`, and those with assumptions in their bodies
without them, as the translation of an expression has them. -/
def quantifiers (ts : List Term) : List Term :=
  let Qs := ts.flatMap foralls
  Qs ++ (Qs.filter fun Q => !decide (unmarked Q = Q)).map unmarked

/-- The terms for the variables `acc`, with `G` for `F`. -/
def bindVar (acc : List (Term × Term)) (F G : Term) : Option (List (Term × Term)) :=
  match List.lookup F acc with
  | some u => if u = G then some acc else none
  | none => some ((F, G) :: acc)

/-- The terms for the variables `xs` that make `F` be `G`, after those of `acc`, if some do. -/
def eoMatch (xs : List Term) : List (Term × Term) → Term → Term → Option (List (Term × Term))
  | acc, .Apply f a, .Apply g b => (eoMatch xs acc f g).bind fun acc => eoMatch xs acc a b
  | acc, F, G => if F ∈ xs then bindVar acc F G else if F = G then some acc else none

/-- The terms for the variables of the quantifier `Q` of which `ψ` is the instance, if it is one.
A variable that the body doesn't have is its own term: it isn't in the instance, whose value then
doesn't depend on it. -/
def instArgs (Q ψ : Term) : Option Term :=
  match Q with
  | .Apply (.Apply (.UOp .forall) xs) F =>
    match eoMatch (eoList xs) [] F ψ with
    | some acc => some (mkList ((eoList xs).map fun x => (List.lookup x acc).getD x))
    | none => none
  | _ => none

/-- The terms `ts` are of the sorts of the variables `xs` (`SubstActualsHaveSmtTypes`). -/
def actualsOk : Term → Term → Bool
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) T)) env,
    .Apply (.Apply .__eo_List_cons t) ts =>
    __smtx_type_wf (__eo_to_smt_type T) && decide (__smtx_typeof (__eo_to_smt t) ≠ .None) &&
      decide (__smtx_typeof (__eo_to_smt t) = __eo_to_smt_type T) && actualsOk env ts
  | .__eo_List_nil, _ => true
  | _, _ => false

/-- The terms of the list `ts` have translations (`EoListAllHaveSmtTranslation`). -/
def allTranslate : Term → Bool
  | .__eo_List_nil => true
  | .Apply (.Apply .__eo_List_cons t) ts =>
    decide (__smtx_typeof (__eo_to_smt t) ≠ .None) && allTranslate ts
  | _ => false

/-- `ψ`, without the implication of it by `true` that an instance of a template of Inox has. -/
def unguard : Term → Term
  | .Apply (.Apply (.UOp .imp) (.Boolean true)) b => b
  | b => b

/-- `ψ` is an instance of the quantifier `Q`, maybe implied by `true`. -/
def instanceOf (Q ψ : Term) : Bool :=
  match Q with
  | .Apply (.Apply (.UOp .forall) xs) F =>
    match instArgs Q (unguard ψ) with
    | some ts =>
      decide (__smtx_typeof (__eo_to_smt Q) = .Bool) && allTranslate ts && actualsOk xs ts &&
        decide (__smtx_typeof (__eo_to_smt (unguard ψ)) = .Bool) &&
        decide (__substitute_simul_rec (.Boolean false) F xs ts .__eo_List_nil = unguard ψ) &&
        (decide (ψ = unguard ψ) ||
          decide (ψ = .Apply (.Apply (.UOp .imp) (.Boolean true)) (unguard ψ)))
    | none => false
  | _ => false

/-- The term of the instance `ψ` of a quantifier `Q` of one variable. -/
def instTerm (Q ψ : Term) : Option Term :=
  match instArgs Q (unguard ψ) with
  | some (.Apply (.Apply .__eo_List_cons u) _) => some u
  | _ => none

end Inox.Instantiate

end
