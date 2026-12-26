/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.ModelCheck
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
# The steps of a certificate, arranged for the intended model

The solver adds the blockers of a target as it finds the paths that reach it. `ruleSteps`
introduces the target with the first of them, and the clauses of the others are facts: these hold
in the intended model where the target means that its calls give values (`semTargets`). A target
without that meaning is the disjunction of its blockers, which takes all of them. `arranged` gives
such a target its blockers in one step, and puts the steps that then depend on each other next to
each other, for `blocksOf` to make them a block.

Nothing relies on how the steps are arranged: `intendedCheck` and `closedCheck` decide that they
are the steps of the certificate, and `Inox/Rules/Model.lean` holds of any steps that they accept.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The name of the constant that a step introduces. -/
def stepName (st : Step) : Option native_String :=
  (asConst (__eo_to_smt st.const)).map (·.1)

/-- The nodes that a depth-first search of the graph `next` reaches from `roots`, each after those
that it reaches first, for each root where that isn't empty. -/
def searchFrom (next : Array (List Nat)) (roots : List Nat) : List (List Nat) := Id.run do
  let n := next.size
  let edges := next.foldl (fun k l => k + l.length) 0
  let mut seen : Array Bool := Array.replicate n false
  let mut out : Array (List Nat) := #[]
  for root in roots do
    if !seen.getD root true then
      -- a node is on the stack to be entered, and then to be left
      let mut stack : List (Nat × Bool) := [(root, true)]
      let mut left : List Nat := []
      -- each node is left once, and each edge enters one
      for _ in [0:2 * n + edges + 2] do
        match stack with
        | [] => break
        | (u, true) :: rest =>
          if seen.getD u true then stack := rest
          else
            seen := seen.setIfInBounds u true
            stack := (next.getD u []).map (·, true) ++ (u, false) :: rest
        | (u, false) :: rest =>
          stack := rest
          left := u :: left
      out := out.push left.reverse
  return out.toList

/-- The steps with those that depend on each other next to each other, after those that they
depend on: the strongly connected components of the graph of what their clauses mention, in the
order of their dependencies (Kosaraju's algorithm). -/
def componentOrder (sts : List Step) : List Step := Id.run do
  let arr := sts.toArray
  let mut byName : Std.HashMap native_String Nat := {}
  for h : j in [0:arr.size] do
    if let some s := stepName arr[j] then byName := byName.insert s j
  -- the steps that mention the symbol of each step, and those whose symbols it mentions
  let mut users : Array (List Nat) := Array.replicate arr.size []
  let mut uses : Array (List Nat) := Array.replicate arr.size []
  for h : j in [0:arr.size] do
    for s in addClauseNames {} arr[j].clauses do
      if let some k := byName.get? s then
        if k != j then
          users := users.modify k (j :: ·)
          uses := uses.modify j (k :: ·)
  let leaving := (searchFrom users (List.range arr.size)).flatten.reverse
  return ((searchFrom uses leaving).map fun comp => (comp.mergeSort (· ≤ ·)).filterMap (arr[·]?)).flatten

/-- The steps in the order of `orderSteps`, and those that it doesn't place, which are on a cycle
or after one, in that of `componentOrder`. -/
def orderCycles (sts : List Step) : List Step :=
  let (sts, n) := orderStepsPlaced sts
  if n == sts.length then sts else sts.take n ++ componentOrder (sts.drop n)

/-- The steps of `r` where each target that starts no call, or doesn't mean that its calls give
values, has all its blockers, those of the facts `(=> b c)` included, and where the steps that
depend on each other are next to each other. -/
def arrangement (r : TermSteps) : List Step :=
  let sem := semTargets r
  let whole := Std.HashSet.ofList ((cycTargets r).filter (!sem.contains ·))
  let more := r.facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) b) c =>
      let c := __eo_to_smt c
      if whole.contains c then some (c, b) else none
    | _ => none
  orderCycles (if more.isEmpty then r.fresh else r.fresh.map fun st => match st with
    | .enables c bs =>
      let c' := __eo_to_smt c
      .enables c (bs ++ (more.filter (·.1 == c')).map (·.2)).eraseDups
    | st => st)

/-- `r` with the steps of its `arrangement`, where its intended model exists (`intendedCheck`), and
`r` as it is where not. -/
def arranged (r : TermSteps) : TermSteps :=
  let fresh := arrangement r
  { r with fresh := if intendedCheck { r with fresh } then fresh else r.fresh }

/-- `r` where the values of the instances that the blockers of others are read from, the symbols `c` of
the definitions `(= b c)`, are false where the guard `g` of their definition `(=> g (= c rhs))` is: the
definition is `(= c (and g rhs))`, and the clause a fact. A blocker so holds only where the
quantifier of its instance is one that the solver reached. None where there is no such definition. -/
def strictInsts (r : TermSteps) : Option TermSteps :=
  let syms := r.fresh.filterMap fun st => match st with
    | .define _ c@(.UConst _ _) => some c
    | _ => none
  let strict (c : Term) : Bool :=
    syms.contains c && decide (__smtx_typeof (__eo_to_smt c) = SmtType.Bool)
  let more := r.fresh.flatMap fun st => match st with
    | .defineGuarded c _ _ => if strict c then st.clauses else []
    | _ => []
  if more.isEmpty then none else some { r with
    fresh := r.fresh.map fun st => match st with
      | .defineGuarded c g rhs => if strict c then .define c (Extend.mkAnd g rhs) else st
      | st => st
    facts := r.facts ++ more }

theorem strictInsts_same {r r' : TermSteps} (h : strictInsts r = some r') :
    r'.assums = r.assums ∧ r'.trusted = r.trusted ∧ r'.guards = r.guards := by
  unfold strictInsts at h
  simp only at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem arranged_assums (r : TermSteps) : (arranged r).assums = r.assums := rfl

theorem arranged_trusted (r : TermSteps) : (arranged r).trusted = r.trusted := rfl

end Inox.Rules
