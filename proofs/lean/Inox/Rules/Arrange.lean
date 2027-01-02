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

/-- Marks the nodes that the graph `next` reaches from those of the stack, without those that are marked. -/
def reachFrom (next : Array (List Nat)) : List Nat → Array Bool → Array Bool
  | [], seen => seen
  | x :: xs, seen =>
    if _h : seen[x]? = some false then reachFrom next (next.getD x [] ++ xs) (seen.setIfInBounds x true)
    else reachFrom next xs seen
termination_by stack seen => (seen.count false, stack.length)
decreasing_by
  · refine Prod.Lex.left _ _ ?_
    obtain ⟨hx, hv⟩ := Array.getElem?_eq_some_iff.mp _h
    rw [Array.setIfInBounds_def, dite_eq_left hx, Array.count_set hx, hv]
    simp
    exact hv ▸ Array.getElem_mem hx
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- The places of the steps whose symbols the clauses of each step mention. -/
def stepUses (sts : List Step) : List (List Nat) :=
  let syms := (sts.map symName).zipIdx
  sts.map fun st =>
    let names := addClauseNames {} st.clauses
    syms.filterMap fun (s, k) => if s.any names.contains then some k else none

/-- The key of each step in an order with those that depend on each other next to each other, after those that they
depend on: how many steps it depends on, with those that these depend on, and then the first of those among them that depend on as
many, and so on it. -/
def stepKeys (sts : List Step) : List Nat :=
  let n := sts.length
  let next := (stepUses sts).toArray
  let reach := (List.range n).map fun i => reachFrom next [i] (Array.replicate n false)
  let sizes := (reach.map (·.count true)).toArray
  reach.map fun r =>
    let size := r.count true
    size * (n + 1) + ((List.range n).find? fun k => r[k]? == some true && sizes[k]? == some size).getD n

/-- The steps with those that depend on each other next to each other, after those that they
depend on, which is the order of their `stepKeys`. -/
def componentOrder (sts : List Step) : List Step :=
  ((sts.zip (stepKeys sts)).mergeSort fun a b => a.2 ≤ b.2).map (·.1)

theorem length_stepKeys (sts : List Step) : (stepKeys sts).length = sts.length := by
  simp [stepKeys]

theorem componentOrder_perm (sts : List Step) : (componentOrder sts).Perm sts := by
  have h := (List.mergeSort_perm (sts.zip (stepKeys sts)) (fun a b => decide (a.2 ≤ b.2))).map (·.1)
  rwa [show (sts.zip (stepKeys sts)).map (·.1) = sts from List.map_fst_zip (by rw [length_stepKeys])] at h

/-- The steps in the order of `orderSteps`, and those that it doesn't place, which are on a cycle
or after one, in that of `componentOrder`. -/
def orderCycles (sts : List Step) : List Step :=
  let (sts, n) := orderStepsPlaced sts
  if n == sts.length then sts else sts.take n ++ componentOrder (sts.drop n)

/-- The operands of the conjunction `t`, `n` deep. -/
def andParts : Nat → Term → List Term
  | n + 1, .Apply (.Apply (.UOp .and) a) b => andParts n a ++ andParts n b
  | _, .Boolean true => []
  | _, t => [t]

/-- Whether the proposition `b` is a conjunction that has `c` or is false, with the definitions `defs` in
place, `n` deep: so is a failure in the body of a call, which is one only where the call starts, or the
failure of an assumption that the solver never needed. -/
def holdsOnlyWith (defs : @Std.HashMap SmtTerm Term smtBEq _) (c : SmtTerm) : Nat → Term → Bool
  | 0, _ => false
  | n + 1, b => (andParts 100 b).any fun t =>
    let t := __eo_to_smt t
    smtBEq.beq t c || smtBEq.beq t (.Boolean false) || match defs.get? t with
      | some rhs => holdsOnlyWith defs c n rhs
      | none => false

/-- The steps of `r` where each target that starts no call, or doesn't mean that its calls give
values, has all its blockers, those of the facts `(=> b c)` included, and where the steps that
depend on each other are next to each other. A blocker that only holds where the target does
(`holdsOnlyWith`) says nothing of it, and stays a fact. -/
def arrangement (r : TermSteps) : List Step :=
  let sem := TermTab.addAll ∅ (semTargets r)
  let whole := TermTab.addAll ∅ ((cycTargets r).filter (!sem.contains ·))
  let defs : @Std.HashMap SmtTerm Term smtBEq _ := r.fresh.foldl (fun m st =>
    match st with
    | .define c rhs => m.insert (__eo_to_smt c) rhs
    | _ => m) ∅
  -- the other blockers of each of these
  let more : @Std.HashMap SmtTerm (List Term) smtBEq _ := r.facts.foldr (fun t m => match t with
    | .Apply (.Apply (.UOp .imp) b) c =>
      let c := __eo_to_smt c
      if whole.contains c && !holdsOnlyWith defs c 4 b then m.insert c (b :: m.getD c []) else m
    | _ => m) ∅
  orderCycles (if more.isEmpty then r.fresh else r.fresh.map fun st => match st with
    | .enables c bs => .enables c (bs ++ more.getD (__eo_to_smt c) []).eraseDups
    | st => st)

/-- The constants that the steps `sts` define under a guard that depends on them: those that the solver has for equal
lambdas, as `(=> g (= l c))` where `l` is the lambda and `c` its representative, the values that it defines under a guard,
as `(=> g (= c rhs))`, such as the result of a call that it merges from the branches of a conditional, whose guard is the
disjunction of the paths that reach the call, some of which read the result, and the propositions that it so defines, such
as the literal of a quantifier whose instance is under the path on which an assumption that mentions the literal doesn't
fail. Such a constant has the value of `rhs` whether or not `g` holds, as `Step.define_guarded_of_define` says, so that
`g` is no dependency of it. -/
def cyclicReps (sts : List Step) : List Term :=
  (blocksOf sts).flatMap fun b => if b.length ≤ 1 then [] else b.filterMap fun st => match st with
    | .defineGuardedR c _ _ | .defineGuarded c _ _ => some c
    | _ => none

/-- The steps `sts` with those that `f` changes, and the clauses of these. -/
def changed (f : Step → Option Step) (sts : List Step) : List Step × List Term :=
  (sts.map fun st => (f st).getD st, (sts.filter fun st => (f st).isSome).flatMap Step.clauses)

/-- What the proposition `b` says of other constants than those of `names`, which the steps `sts` define: the operands
of the conjunction that defines it, or of itself, that mention none of these. -/
def outsideOf (sts : List Step) (names : List native_String) (b : Term) : Term :=
  let ts := (andParts 100 b).flatMap fun t => match sts.findSome? fun st => match st with
      | .define c rhs => if c == t then some rhs else none
      | _ => none with
    | some rhs => andParts 100 rhs
    | none => [t]
  let ts := ts.filter fun t => let ns := addClauseNames {} [t]; !names.any ns.contains
  match ts.reverse with
  | [] => .Boolean true
  | t :: ts => ts.foldl (fun b a => Extend.mkAnd a b) t

/-- The blocks of `sts` with several steps, which depend on each other. -/
def loopsOf (sts : List Step) : List (List Step) := (blocksOf sts).filter (·.length > 1)

/-- The targets of the loops of `sts` that are of `calls`. -/
def loopTargets (calls : Term → Bool) (sts : List Step) : List Term :=
  (loopsOf sts).flatMap fun b => b.filterMap fun st => match st with
    | .enables c _ => if calls c then some c else none
    | _ => none

/-- The steps `sts` where the targets of `calls` in loops only have what their blockers say of
constants that no loop introduces (`outsideOf`), and the clauses of these steps in `sts`. -/
def cutLoops (calls : Term → Bool) (sts : List Step) : List Step × List Term :=
  let cut := loopTargets calls sts
  let names := (loopsOf sts).flatMap fun b => b.filterMap stepName
  changed (fun st => match st with
    | .enables c bs => if cut.contains c then some (.enables c (bs.map (outsideOf sts names)).eraseDups) else none
    | _ => none) sts

/-- The steps of the `arrangement` of `r`, where the constants of `cyclicReps` have their values
without the guards, and the clauses of these steps in `r`. -/
def firstArranged (r : TermSteps) : List Step × List Term :=
  let fresh := arrangement r
  let reps := cyclicReps fresh
  if reps.isEmpty then (fresh, []) else
    let q := changed (fun st => match st with
      | .defineGuardedR c _ rhs | .defineGuarded c _ rhs => if reps.contains c then some (.define c rhs) else none
      | _ => none) r.fresh
    (arrangement { r with fresh := q.1 }, q.2)

/-- `r` with the steps `q.1`, and the facts `q.2` too. -/
def withSteps (r : TermSteps) (q : List Step × List Term) : TermSteps :=
  { r with fresh := q.1, facts := r.facts ++ q.2 }

/-- Whether the target `c` starts a call. -/
def startsCall (r : TermSteps) (c : Term) : Bool := (startCands r).any (·.1 == __eo_to_smt c)

/-- The steps `sts` where those that still depend on each other are cut (`cutLoops`), in an order, and
the clauses that are facts then. -/
def cutArranged (r : TermSteps) (q : List Step × List Term) : List Step × List Term :=
  let q' := cutLoops (startsCall r) q.1
  (orderCycles q'.1, q.2 ++ q'.2)

/-- The steps `sts` where the targets in loops that `calls` doesn't have are true, in an order, and the
clauses of these steps in `sts`: nothing else constrains such a target, which only lets the solver go on. -/
def openLoops (calls : Term → Bool) (sts : List Step) : List Step × List Term :=
  let opened := loopTargets (!calls ·) sts
  let q := changed (fun st => match st with
    | .enables c _ => if opened.contains c then some (.define c (.Boolean true)) else none
    | _ => none) sts
  (orderCycles q.1, q.2)

/-- `r` with the steps of its `arrangement`, where its intended model exists (`intendedCheck`), and
`r` as it is where not. The constants of `cyclicReps` have their values without the guards then, whose
clauses are facts. Where steps still depend on each other in a way that no model gives, the targets
among them that start calls (`startCands`) only have what their blockers say of other
constants (`outsideOf`), and the clauses of the blockers are facts too: a function value may be one that the solver knows no lambda for, and be compared for that, and so give the
solver the lambda that it is. `Coverage/Loops.lean` proves that the steps have an order then, wherever
what the blockers of these targets mention is all that keeps them from one. And where a loop has a target that
starts no call under a negation, as the instance of a quantifier whose guard it is has, the targets of the loops
that start no calls are true (`openLoops`). -/
def arranged (r : TermSteps) : TermSteps :=
  let q := firstArranged r
  let r1 := withSteps r q
  if intendedCheck r1 then r1 else
  let opened : TermSteps :=
    if (loopTargets (fun c => !startsCall r c) q.1).isEmpty then r else
    let q' := openLoops (startsCall r) q.1
    let r3 := withSteps r (q'.1, q.2 ++ q'.2)
    if intendedCheckAny r3 then r3 else r
  if (loopTargets (startsCall r) q.1).isEmpty then opened else
    let r2 := withSteps r (cutArranged r q)
    if intendedCheck r2 then r2 else opened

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

theorem arranged_same (r : TermSteps) : (arranged r).assums = r.assums ∧ (arranged r).trusted = r.trusted := by
  unfold arranged
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem arranged_assums (r : TermSteps) : (arranged r).assums = r.assums := (arranged_same r).1

theorem arranged_trusted (r : TermSteps) : (arranged r).trusted = r.trusted := (arranged_same r).2

end Inox.Rules
