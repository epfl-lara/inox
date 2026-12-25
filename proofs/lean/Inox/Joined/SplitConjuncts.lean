/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Lowered.Kinds
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

/-!
The generator splits a quantifier over a conjunction into one for each conjunct. A conjunction stops
at the first conjunct that is false, so that a later one may fail where one before it is false: the
generator keeps those before it that may fail as the premise of its quantifier (`guardFails`). The
conjunction of what it splits a conjunction to has the value of the conjunction (`guardFails_and`).
-/

@[expose] public section

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- Whether the evaluation of `e` may get stuck, as far as its operations tell. It only chooses which
premises `conjs` and `guardFails` keep. -/
def mayFailE : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, e => match e with
    | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _ | .StringLiteral _
    | .UnitLiteral | .Lambda _ _ | .Forall _ _ => false
    | .Division _ _ | .Remainder _ _ | .Modulo _ _ | .Assume _ _ => true
    | .IsConstructor a _ => mayFailE n a
    | .ADT _ _ es => es.any (mayFailE n)
    | e => match Inox.Lowered.kids e with
      | some (_, es) => es.any (mayFailE n)
      | none => true

/-- `c` under the premise that `ps` hold. -/
def guardBy : List Expr → Expr → Expr
  | [], c => c
  | [p], c => .Implies p c
  | ps, c => .Implies (.And ps) c

/-- The conjuncts `cs`, each under those of `bf` and before it that may fail. -/
def guardFails (bf : List Expr) : List Expr → List Expr
  | [] => []
  | c :: cs => guardBy (bf.filter (mayFailE 100)) c :: guardFails (bf ++ [c]) cs

variable {Gs : Graph} {O : Oracle} {P : Program} {fuel : Int} {E : Env}

theorem guards_and_true : ∀ {ps : List Expr}, (∀ p ∈ ps, feval_boolA (asmC Gs O P) Gs O P fuel E p = .Ok true) →
    feval_and Gs O P fuel E ps = .Ok (.BoolV true)
  | [], _ => by rw [feval_andA]
  | p :: ps, h => by
    rw [feval_andA, h p List.mem_cons_self]
    simpa using guards_and_true fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Under a premise that holds, an expression has its own value. -/
theorem guardBy_bool {ps : List Expr} (h : ∀ p ∈ ps, feval_boolA (asmC Gs O P) Gs O P fuel E p = .Ok true)
    {c : Expr} {β : Bool} (hc : feval_boolA (asmC Gs O P) Gs O P fuel E c = .Ok β) :
    feval_boolA (asmC Gs O P) Gs O P fuel E (guardBy ps c) = .Ok β := by
  have key : ∀ p, feval_boolA (asmC Gs O P) Gs O P fuel E p = .Ok true →
      feval_boolA (asmC Gs O P) Gs O P fuel E (.Implies p c) = .Ok β := fun p hp => by
    rw [feval_boolA, fevalA, hp]
    simp [hc]
  match ps, h with
  | [], _ => exact hc
  | [p], h => exact key p (h p List.mem_cons_self)
  | p :: q :: ps, h =>
    refine key _ ?_
    rw [feval_boolA, fevalA, guards_and_true h]

/-- The conjunction of `guardFails` has the value of that of the conjuncts. -/
theorem guardFails_and {β : Bool} : ∀ {cs bf : List Expr},
    (∀ p ∈ bf, feval_boolA (asmC Gs O P) Gs O P fuel E p = .Ok true) →
    feval_and Gs O P fuel E cs = .Ok (.BoolV β) →
    feval_and Gs O P fuel E (guardFails bf cs) = .Ok (.BoolV β)
  | [], _, _, h => h
  | c :: cs, bf, hb, h => by
    rw [feval_andA] at h
    rw [guardFails, feval_andA]
    cases hc : feval_boolA (asmC Gs O P) Gs O P fuel E c with
    | Ok γ =>
      rw [hc] at h
      rw [guardBy_bool (fun p hp => hb p (List.mem_of_mem_filter hp)) hc]
      cases γ with
      | false => simpa using h
      | true =>
        simp only at h ⊢
        exact guardFails_and (fun p hp => (List.mem_append.mp hp).elim (hb p) fun hp => by
          rw [List.mem_singleton.mp hp]; exact hc) h
    | _ => rw [hc] at h; cases h

end Inox.Joined
