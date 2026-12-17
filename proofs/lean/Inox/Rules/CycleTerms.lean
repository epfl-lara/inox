/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.CycleBlock

/-!
# Computable multi-step `Enables` cycle partitioning (`CycleTerms`)

Addresses the remaining `Enables` cycle limitation in `doc/not-proved.md` ("Longer cycles of
`Enables` rules"): when `TermSteps` leaves a mutually dependent cycle of Boolean `define`,
`defineGuarded`, and `enables` rules unordered in `r.fresh` or drops part of it as `"Enables"`
(`"cycle"`) / `"Define"` facts in `r.facts`, `freshB` / `stepsFreshB` rejects them or leaves them
as unproved facts.

This module implements a 100% computable partitioning and checking pass over `TermSteps`:
1. Extracts and coalesces Boolean `define`, `defineGuarded`, and `enables` steps from `r.fresh`
   and `r.facts` (`factToCycleStep?`, `coalesceFactSteps`, `mergeEnablesFacts`).
2. Computes strongly connected components in topological prerequisite order using a total
   iterative Kosaraju pass (`sccOrder`, bounded `for` loops, no `partial`).
3. Emits a sequence of `CycleStage`s (`.single st` checked by `freshB`, or `.block sts` checked by
   `CycleBlock.cycleBlockFreshB`), with safe per-SCC and `r.check` non-regression fallbacks
   (`partitionCycleBlocks`, `partitionFactCycleBlocks`, `factCycleBlocksCheck`, `cycleBlocksCheck`).
4. Proves soundness composing directly with `CycleBlock.no_good_model_of_accept_blockB`
   (`no_good_model_of_accept_cycleBlock`, `no_good_model_of_accept_cycleBlocks`) and inductively
   over arbitrary `CycleStage`s (`no_good_model_of_accept_cycleStages`,
   `no_good_model_of_partitionCycleBlocks`, plus `cycleBlocksCheck_of_termSteps_check`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend

/-! ## Stages and flattening -/

/-- A step stage in an extended certificate ordering: either a single fresh step or a mutually
dependent cyclic block of Boolean `define`, `defineGuarded`, and `enables` steps. -/
inductive CycleStage where
  | single (st : Step)
  | block (sts : List Step)
  deriving Inhabited

namespace CycleStage

/-- All clauses introduced by a stage. -/
def clauses : CycleStage → List Term
  | .single st => st.clauses
  | .block sts => sts.flatMap Step.clauses

/-- All underlying `Step`s of a stage. -/
def steps : CycleStage → List Step
  | .single st => [st]
  | .block sts => sts

end CycleStage

/-- Extends `assums` by the clauses of a list of stages. -/
def extendStages (assums : List Term) (stages : List CycleStage) : List Term :=
  stages.foldl (fun acc s => acc ++ s.clauses) assums

/-- Extends `assums` by the clauses of a list of cycle blocks. -/
def extendBlocks (assums : List Term) (blocks : List (List Step)) : List Term :=
  blocks.foldl (fun acc b => acc ++ b.flatMap Step.clauses) assums

theorem extendStages_eq_append :
    ∀ (assums : List Term) (stages : List CycleStage),
      extendStages assums stages = assums ++ stages.flatMap CycleStage.clauses
  | assums, [] => by simp [extendStages]
  | assums, s :: stages => by
    have ih := extendStages_eq_append (assums ++ s.clauses) stages
    simpa [extendStages, List.foldl_cons, List.flatMap_cons, List.append_assoc] using ih

theorem extendBlocks_eq_append :
    ∀ (assums : List Term) (blocks : List (List Step)),
      extendBlocks assums blocks = assums ++ blocks.flatMap (List.flatMap Step.clauses)
  | assums, [] => by simp [extendBlocks]
  | assums, b :: blocks => by
    have ih := extendBlocks_eq_append (assums ++ b.flatMap Step.clauses) blocks
    simpa [extendBlocks, List.foldl_cons, List.flatMap_cons, List.append_assoc] using ih

theorem extendStages_append (assums : List Term) (xs ys : List CycleStage) :
    extendStages assums (xs ++ ys) = extendStages (extendStages assums xs) ys := by
  simp [extendStages, List.foldl_append]

theorem extendBlocks_append (assums : List Term) (xs ys : List (List Step)) :
    extendBlocks assums (xs ++ ys) = extendBlocks (extendBlocks assums xs) ys := by
  simp [extendBlocks, List.foldl_append]

private theorem extend_eq_append :
    ∀ (assums : List Term) (sts : List Step),
      extend assums sts = assums ++ sts.flatMap Step.clauses
  | assums, [] => (List.append_nil assums).symm
  | assums, st :: sts => by
    change extend (assums ++ st.clauses) sts = _
    rw [extend_eq_append (assums ++ st.clauses) sts, List.flatMap_cons, List.append_assoc]

theorem extendStages_map_single (assums : List Term) (sts : List Step) :
    extendStages assums (sts.map CycleStage.single) = extend assums sts := by
  rw [extendStages_eq_append, extend_eq_append]
  simp [List.flatMap_map, CycleStage.clauses]

theorem mem_extendStages_base {assums : List Term} {stages : List CycleStage} {t : Term}
    (ht : t ∈ assums) : t ∈ extendStages assums stages := by
  rw [extendStages_eq_append]
  exact List.mem_append_left _ ht

theorem mem_extendBlocks_base {assums : List Term} {blocks : List (List Step)} {t : Term}
    (ht : t ∈ assums) : t ∈ extendBlocks assums blocks := by
  rw [extendBlocks_eq_append]
  exact List.mem_append_left _ ht

/-! ## Extracting and coalescing cycle-eligible steps from facts -/

/-- Parses a fact clause into a Boolean cycle-eligible `Step` (`define`, `defineGuarded`, or
unary `enables`) if its target/defined symbol translates to a Boolean constant. -/
def factToCycleStep? : Term → Option Step
  | .Apply (.Apply (.UOp .eq) c) rhs =>
    match __eo_to_smt c with
    | .UConst _ .Bool => some (.define c rhs)
    | _ => none
  | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) c) rhs) =>
    match __eo_to_smt c with
    | .UConst _ .Bool => some (.defineGuarded c g rhs)
    | _ => none
  | .Apply (.Apply (.UOp .imp) b) c =>
    match __eo_to_smt c with
    | .UConst _ .Bool => some (.enables c [b])
    | _ => none
  | _ => none

/-- Constant name introduced by a `Step`, if any. -/
def stepConstName (st : Step) : Option native_String :=
  (asConst (__eo_to_smt st.const)).map Prod.fst

/-- Extracts Boolean cycle-eligible steps from `facts`, skipping constants in `used` and merging
multiple `(=> b c)` clauses targeting the same Boolean constant into a single `.enables c bs`
step. Never overwrites a `define`/`defineGuarded` with an `enables` or vice versa. -/
def coalesceFactSteps (used : Std.HashSet native_String) (facts : List Term) : List Step := Id.run do
  let mut order : Array native_String := #[]
  let mut byName : Std.HashMap native_String Step := {}
  let mut blockers : Std.HashMap native_String (Std.HashSet Term) := {}
  for t in facts do
    match factToCycleStep? t with
    | some st@(.enables c [b]) =>
      if let some s := stepConstName st then
        if !used.contains s then
          match byName.get? s with
          | none =>
            order := order.push s
            byName := byName.insert s st
            blockers := blockers.insert s (({} : Std.HashSet Term).insert b)
          | some (.enables c0 bs0) =>
            if c0 == c then
              let seen := blockers.getD s {}
              if !seen.contains b then
                byName := byName.insert s (.enables c0 (bs0 ++ [b]))
                blockers := blockers.insert s (seen.insert b)
          | some _ => pure ()
    | some st =>
      if let some s := stepConstName st then
        if !used.contains s && !byName.contains s then
          order := order.push s
          byName := byName.insert s st
    | none => pure ()
  return order.toList.filterMap byName.get?

/-- An entry tracking a step together with its original step before `r.facts` merging (if it came
from `r.fresh`) and any extra blockers appended from `r.facts`. -/
private structure StepProvenance where
  step : Step
  orig? : Option Step
  extraBlockers : List Term

/-- Merges `r.fresh` with eligible extra `(=> b c)` blockers from `r.facts` (for `.enables` targets
already in `r.fresh`) and fresh cycle-eligible steps extracted from `r.facts`. -/
private def mergeEnablesFacts (r : TermSteps) : List StepProvenance := Id.run do
  let baseNames := addClauseNames {} r.base
  let mut freshNames : Std.HashSet native_String := {}
  let mut enablesTarget : Std.HashMap native_String Term := {}
  let mut existingBlockers : Std.HashMap native_String (Std.HashSet Term) := {}
  for st in r.fresh do
    if let some s := stepConstName st then
      freshNames := freshNames.insert s
      match st with
      | .enables c bs =>
        if !enablesTarget.contains s && !baseNames.contains s then
          enablesTarget := enablesTarget.insert s c
          existingBlockers := existingBlockers.insert s (Std.HashSet.ofList bs)
      | _ => pure ()
  let mut extraByTarget : Std.HashMap native_String (Array Term) := {}
  let mut unmergedFacts : Array Term := #[]
  for t in r.facts do
    match t with
    | .Apply (.Apply (.UOp .imp) b) c =>
      match __eo_to_smt c with
      | .UConst s .Bool =>
        if enablesTarget.get? s == some c then
          let seen := existingBlockers.getD s {}
          if !seen.contains b then
            existingBlockers := existingBlockers.insert s (seen.insert b)
            extraByTarget := extraByTarget.insert s ((extraByTarget.getD s #[]).push b)
        else
          unmergedFacts := unmergedFacts.push t
      | _ => unmergedFacts := unmergedFacts.push t
    | _ => unmergedFacts := unmergedFacts.push t
  let mut out : Array StepProvenance := #[]
  let mut consumedExtra : Std.HashSet native_String := {}
  for st in r.fresh do
    match st with
    | .enables c bs =>
      let extra := match stepConstName st with
        | some s =>
          if enablesTarget.get? s == some c && !consumedExtra.contains s then
            (extraByTarget.getD s #[]).toList
          else []
        | none => []
      if !extra.isEmpty then
        if let some s := stepConstName st then
          consumedExtra := consumedExtra.insert s
      out := out.push ⟨.enables c (bs ++ extra), some st, extra⟩
    | _ => out := out.push ⟨st, some st, []⟩
  let factSteps := coalesceFactSteps (baseNames.union freshNames) unmergedFacts.toList
  for st in factSteps do
    out := out.push ⟨st, none, []⟩
  return out.toList

/-! ## Total strongly connected components in prerequisite order -/

/-- Computes strongly connected components of `steps` in topological prerequisite order using a
total iterative Kosaraju algorithm (bounded `for` loops, zero `partial`). If step `j`'s clauses
mention the constant introduced by step `k` (`k ≠ j`), `k`'s SCC appears before `j`'s SCC. -/
def sccOrder (steps : List Step) : List (List Step) := Id.run do
  let arr := steps.toArray
  let n := arr.size
  if n == 0 then return []
  let mut byName : Std.HashMap native_String (List Nat) := {}
  for h : j in [0:n] do
    if let some s := stepConstName arr[j] then
      byName := byName.insert s (j :: byName.getD s [])
  let mut adj : Array (List Nat) := Array.replicate n []
  let mut radj : Array (List Nat) := Array.replicate n []
  for h : j in [0:n] do
    let own := stepConstName arr[j]
    let mentioned := addClauseNames {} arr[j].clauses
    for s in mentioned.toList do
      if some s != own then
        for k in byName.getD s [] do
          if k != j then
            adj := adj.set! k (j :: adj[k]!)
            radj := radj.set! j (k :: radj[j]!)
  adj := adj.map List.reverse
  radj := radj.map List.reverse
  let edgeCount := adj.foldl (fun acc l => acc + l.length) 0
  let mut vis1 : Array Bool := Array.replicate n false
  let mut done1 : Array Bool := Array.replicate n false
  let mut finish : Array Nat := #[]
  let mut stack1 : List (Sum Nat Nat) := (List.range n).reverse.map Sum.inl
  for _ in [0 : 2 * n + edgeCount + 2] do
    match stack1 with
    | [] => break
    | .inl u :: rest =>
      if vis1[u]! then
        stack1 := rest
      else
        vis1 := vis1.set! u true
        let kids := (adj[u]!).filter (!vis1[·]!)
        stack1 := kids.map Sum.inl ++ (.inr u :: rest)
    | .inr u :: rest =>
      stack1 := rest
      if !done1[u]! then
        done1 := done1.set! u true
        finish := finish.push u
  let mut vis2 : Array Bool := Array.replicate n false
  let mut sccs : Array (List Nat) := #[]
  for root in finish.toList.reverse do
    if !vis2[root]! then
      vis2 := vis2.set! root true
      let mut stack2 : List Nat := [root]
      let mut comp : Array Nat := #[]
      for _ in [0 : n + edgeCount + 2] do
        match stack2 with
        | [] => break
        | u :: rest =>
          comp := comp.push u
          let mut nextStack := rest
          for v in radj[u]! do
            if !vis2[v]! then
              vis2 := vis2.set! v true
              nextStack := v :: nextStack
          stack2 := nextStack
      sccs := sccs.push (comp.toList.mergeSort (· ≤ ·))
  return sccs.toList.map (·.filterMap fun idx => arr[idx]?)

/-! ## Computable checkers and partitioners -/

/-- Facts of `r` not covered by any clause of `blocks`. -/
def remainingFacts (r : TermSteps) (blocks : List (List Step)) : List Term :=
  let covered := Std.HashSet.ofList (blocks.flatMap (List.flatMap Step.clauses))
  r.facts.filter fun t => !covered.contains t

/-- Facts of `r` not already covered by `extendStages r.base stages`. -/
def remainingStageFacts (r : TermSteps) (stages : List CycleStage) : List Term :=
  let defs := Std.HashSet.ofList (extendStages r.base stages)
  r.facts.filter fun t => !defs.contains t

/-- Validates a sequence of cycle blocks with `cycleBlockFreshB`, accumulating clauses via O(1)
prepend into `acc`. -/
def cycleBlocksFreshLoop (acc : List Term) : List (List Step) → Bool
  | [] => true
  | b :: rest =>
    !b.isEmpty && cycleBlockFreshB b acc && cycleBlocksFreshLoop (b.flatMap Step.clauses ++ acc) rest

/-- Computable check for an accepted `TermSteps` extended by cyclic fact blocks `blocks`. -/
def factCycleBlocksCheck (r : TermSteps) (blocks : List (List Step)) : Bool :=
  r.check && cycleBlocksFreshLoop (extend r.base r.fresh) blocks

/-- Partitions cycle-eligible steps extracted from `r.facts` (avoiding symbols already in
`extend r.base r.fresh`) into topological SCCs and keeps every block passing `cycleBlockFreshB`. -/
def partitionFactCycleBlocks (r : TermSteps) : List (List Step) := Id.run do
  let initAssums := extend r.base r.fresh
  let used := addClauseNames {} initAssums
  let cands := coalesceFactSteps used r.facts
  if cands.isEmpty then return []
  let sccs := sccOrder cands
  let mut acc := initAssums
  let mut names := used
  let mut out : Array (List Step) := #[]
  for blk in sccs do
    if !blk.isEmpty then
      let freshOk := blk.all fun st => match cycleStepConst st with
        | some s => !names.contains s
        | none => false
      if freshOk && cycleBlockFreshB blk acc then
        out := out.push blk
        let cls := blk.flatMap Step.clauses
        acc := cls ++ acc
        names := addClauseNames names cls
  return out.toList

/-- Validates a list of `CycleStage`s against `acc` (accumulated clauses) and `names` (constant
names mentioned in `acc`). -/
def stagesCheckLoop (acc : List Term) (names : Std.HashSet native_String) :
    List CycleStage → Bool
  | [] => true
  | .single st :: rest =>
    freshB st names && stagesCheckLoop (st.clauses ++ acc) (addClauseNames names st.clauses) rest
  | .block sts :: rest =>
    !sts.isEmpty && cycleBlockFreshB sts acc &&
      stagesCheckLoop (sts.flatMap Step.clauses ++ acc)
        (addClauseNames names (sts.flatMap Step.clauses)) rest

/-- Full computable check of a `CycleStage` sequence for `r`: checks all stages, derived clauses,
and that every assumption of `r.assums` is covered by stages, remaining facts, derived clauses, or
trusted steps. -/
def cycleBlocksCheck (r : TermSteps) (stages : List CycleStage) : Bool :=
  let defsList := extendStages r.base stages
  stagesCheckLoop r.base (addClauseNames {} r.base) stages &&
    (let defs := Std.HashSet.ofList defsList
     r.derived.all (derivedB defs)) &&
    (let rem := remainingStageFacts r stages
     let all := Std.HashSet.ofList
       (extend defsList (rem.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) ++ r.trusted)
     r.assums.all all.contains)

/-- Checks that every constant introduced by `stages` preserves `r.equations` (`keepsB`). -/
def cycleStagesKeeps (r : TermSteps) (stages : List CycleStage) : Bool :=
  stages.all fun stage =>
    stage.steps.all fun st => match asConst (__eo_to_smt st.const) with
      | some (s, T) => keepsB r.equations s T
      | none => true

/-- Result of `partitionCycleBlocks`: the ordered stages, extracted cycle blocks, and remaining
uncovered facts. -/
structure CyclePartition where
  stages : List CycleStage
  blocks : List (List Step)
  remainingFacts : List Term

/-- Strips tentative `r.facts` additions from a failing merged SCC component: first tries keeping
only monotonic extra blockers / valid fact steps, then falls back to `orig?` steps only. -/
private def sccOrderProv (provs : List StepProvenance) : List (List StepProvenance) :=
  let arr := provs.toArray
  let n := arr.size
  if n == 0 then [] else
  Id.run do
    let mut byName : Std.HashMap native_String (List Nat) := {}
    for h : j in [0:n] do
      if let some s := stepConstName arr[j].step then
        byName := byName.insert s (j :: byName.getD s [])
    let mut adj : Array (List Nat) := Array.replicate n []
    let mut radj : Array (List Nat) := Array.replicate n []
    for h : j in [0:n] do
      let own := stepConstName arr[j].step
      let mentioned := addClauseNames {} arr[j].step.clauses
      for s in mentioned.toList do
        if some s != own then
          for k in byName.getD s [] do
            if k != j then
              adj := adj.set! k (j :: adj[k]!)
              radj := radj.set! j (k :: radj[j]!)
    adj := adj.map List.reverse
    radj := radj.map List.reverse
    let edgeCount := adj.foldl (fun acc l => acc + l.length) 0
    let mut vis1 : Array Bool := Array.replicate n false
    let mut done1 : Array Bool := Array.replicate n false
    let mut finish : Array Nat := #[]
    let mut stack1 : List (Sum Nat Nat) := (List.range n).reverse.map Sum.inl
    for _ in [0 : 2 * n + edgeCount + 2] do
      match stack1 with
      | [] => break
      | .inl u :: rest =>
        if vis1[u]! then
          stack1 := rest
        else
          vis1 := vis1.set! u true
          let kids := (adj[u]!).filter (!vis1[·]!)
          stack1 := kids.map Sum.inl ++ (.inr u :: rest)
      | .inr u :: rest =>
        stack1 := rest
        if !done1[u]! then
          done1 := done1.set! u true
          finish := finish.push u
    let mut vis2 : Array Bool := Array.replicate n false
    let mut sccs : Array (List Nat) := #[]
    for root in finish.toList.reverse do
      if !vis2[root]! then
        vis2 := vis2.set! root true
        let mut stack2 : List Nat := [root]
        let mut comp : Array Nat := #[]
        for _ in [0 : n + edgeCount + 2] do
          match stack2 with
          | [] => break
          | u :: rest =>
            comp := comp.push u
            let mut nextStack := rest
            for v in radj[u]! do
              if !vis2[v]! then
                vis2 := vis2.set! v true
                nextStack := v :: nextStack
            stack2 := nextStack
        sccs := sccs.push (comp.toList.mergeSort (· ≤ ·))
    return sccs.toList.map (·.filterMap fun idx => arr[idx]?)

/-- Emits stages for a small sub-SCC after stripping tentative `r.facts` additions. -/
private def emitSimpleSccs (acc : List Term) (names : Std.HashSet native_String)
    (steps : List Step) : List CycleStage × List Term × Std.HashSet native_String := Id.run do
  let mut acc := acc
  let mut names := names
  let mut out : Array CycleStage := #[]
  for scc in sccOrder steps do
    match scc with
    | [] => pure ()
    | [st] =>
      if freshB st names then
        out := out.push (.single st)
        acc := st.clauses ++ acc
        names := addClauseNames names st.clauses
      else if cycleBlockFreshB [st] acc then
        out := out.push (.block [st])
        acc := st.clauses ++ acc
        names := addClauseNames names st.clauses
    | sts =>
      if cycleBlockFreshB sts acc then
        out := out.push (.block sts)
        let cls := sts.flatMap Step.clauses
        acc := cls ++ acc
        names := addClauseNames names cls
  return (out.toList, acc, names)

/-- Helper computing the ordered `CycleStage` list for `r`. -/
def partitionCycleStages (r : TermSteps) : List CycleStage := Id.run do
  let provs := mergeEnablesFacts r
  let sccs := sccOrderProv provs
  let mut acc := r.base
  let mut names := addClauseNames {} r.base
  let mut out : Array CycleStage := #[]
  for comp in sccs do
    let sts := comp.map (·.step)
    match sts with
    | [] => pure ()
    | [st] =>
      if freshB st names then
        out := out.push (.single st)
        acc := st.clauses ++ acc
        names := addClauseNames names st.clauses
      else if cycleBlockFreshB [st] acc then
        out := out.push (.block [st])
        acc := st.clauses ++ acc
        names := addClauseNames names st.clauses
      else
        -- Strip extra blockers/steps from `r.facts` if it came from `r.fresh`
        match comp with
        | [p] =>
          if let some orig := p.orig? then
            if freshB orig names then
              out := out.push (.single orig)
              acc := orig.clauses ++ acc
              names := addClauseNames names orig.clauses
            else if cycleBlockFreshB [orig] acc then
              out := out.push (.block [orig])
              acc := orig.clauses ++ acc
              names := addClauseNames names orig.clauses
        | _ => pure ()
    | _ =>
      if cycleBlockFreshB sts acc then
        out := out.push (.block sts)
        let cls := sts.flatMap Step.clauses
        acc := cls ++ acc
        names := addClauseNames names cls
      else
        -- Try stripping only non-monotonic extra blockers / fact steps first
        let cs := sts.filterMap cycleStepConst
        let pruned := comp.filterMap fun p => match p.orig?, p.step with
          | some (.enables c bs), .enables _ _ =>
            let goodExtra := p.extraBlockers.filter fun b => posInConsts cs (__eo_to_smt b)
            some (.enables c (bs ++ goodExtra))
          | some orig, _ => some orig
          | none, st => if cycleStepMonoB cs st then some st else none
        let (sub1, acc1, names1) := emitSimpleSccs acc names pruned
        let origOnly := comp.filterMap (·.orig?)
        if !sub1.isEmpty && sub1.length > 0 &&
            (pruned.length == origOnly.length ||
             stagesCheckLoop acc names sub1) then
          -- Verify all original steps of `comp` were emitted or fall back to originals only
          let emittedCount := sub1.foldl (fun k s => k + s.steps.length) 0
          if emittedCount >= origOnly.length then
            out := out ++ sub1.toArray
            acc := acc1
            names := names1
          else
            let (sub2, acc2, names2) := emitSimpleSccs acc names origOnly
            out := out ++ sub2.toArray
            acc := acc2
            names := names2
        else
          let (sub2, acc2, names2) := emitSimpleSccs acc names origOnly
          out := out ++ sub2.toArray
          acc := acc2
          names := names2
  let mut stages := out.toList
  if !cycleBlocksCheck r stages && r.check then
    let fallback := r.fresh.map CycleStage.single ++ (partitionFactCycleBlocks r).map CycleStage.block
    stages := if cycleBlocksCheck r fallback then fallback else r.fresh.map CycleStage.single
  return stages

/-- Full computable cycle partitioner over `TermSteps`: merges `r.fresh` with extra `Enables`
blockers and cycle-eligible definitions from `r.facts`, decomposes into topological SCCs, emits
`.single` / `.block` stages, safely strips non-monotone tentative additions per SCC, and falls
back to `r.fresh` + `partitionFactCycleBlocks r` if `r.check` holds and the merged pass failed. -/
def partitionCycleBlocks (r : TermSteps) : CyclePartition :=
  let stages := partitionCycleStages r
  let blocks := stages.filterMap fun
    | .block b => some b
    | .single _ => none
  { stages, blocks, remainingFacts := remainingStageFacts r stages }

/-! ## Soundness theorems -/

/-- `CycleBlockFresh` is downward closed under assumption inclusion. -/
theorem cycleBlockFresh_of_subset {block : List Step} {assums acc : List Term}
    (hsub : assums ⊆ acc) (h : CycleBlockFresh block acc) :
    CycleBlockFresh block assums := by
  obtain ⟨hlen, hnd, hall⟩ := h
  refine ⟨hlen, hnd, fun st hst => ?_⟩
  obtain ⟨s, hc, hu, ha, hty, hm⟩ := hall st hst
  exact ⟨s, hc, hu, fun a ha' => ha a (hsub ha'), hty, hm⟩

private theorem factsHold_of_ctx_sub {Good : SmtModel → Prop} :
    ∀ {a1 a2 ts : List Term}, a1 ⊆ a2 → FactsHold Good a1 ts → FactsHold Good a2 ts
  | _, _, [], _, _ => trivial
  | _, _, _ :: _, hsub, ⟨h1, h2⟩ =>
    ⟨fun M hM hsat => h1 M hM ⟨hsat.1, fun x hx => hsat.2 x (hsub hx)⟩,
      factsHold_of_ctx_sub (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (hsub hx)
        · exact List.mem_append_right _ hx) h2⟩

/-- Lifting `FactsHold` from filtered facts to all facts when filtered-out facts belong to `base`. -/
theorem factsHold_of_filter_mem {Good : SmtModel → Prop} {p : Term → Bool} :
    ∀ {base : List Term} {ts : List Term} {pref : List Term},
      (∀ t ∈ ts, p t = true → t ∈ base) →
      FactsHold Good (base ++ pref) (ts.filter fun t => !p t) →
      FactsHold Good (base ++ pref) ts
  | _, [], _, _, _ => trivial
  | base, t :: ts, pref, hmem, h => by
    cases hp : p t
    · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte] at h
      refine ⟨h.1, ?_⟩
      simpa [List.append_assoc] using
        factsHold_of_filter_mem (pref := pref ++ [t])
          (fun u hu hpu => hmem u (List.mem_cons_of_mem _ hu) hpu)
          (by simpa [List.append_assoc] using h.2)
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨?_, ?_⟩
      · intro M hgood hsat
        exact hsat.2 t (List.mem_append_left _ (hmem t List.mem_cons_self hp))
      · have hsub : base ++ pref ⊆ base ++ (pref ++ [t]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ hx
          · exact List.mem_append_right _ (List.mem_append_left _ hx)
        simpa [List.append_assoc] using
          factsHold_of_filter_mem (pref := pref ++ [t])
            (fun u hu hpu => hmem u (List.mem_cons_of_mem _ hu) hpu)
            (factsHold_of_ctx_sub hsub h)

private theorem mem_covered_of_remainingFacts_false {blocks : List (List Step)}
    {t : Term} (h : (Std.HashSet.ofList (blocks.flatMap (List.flatMap Step.clauses))).contains t = true) :
    t ∈ blocks.flatMap (List.flatMap Step.clauses) := by
  simpa [Std.HashSet.contains_ofList, List.contains_iff_mem] using h

/-- Single-block composition with `CycleBlock.no_good_model_of_accept_blockB`: cyclic facts
covered by `block` are discharged automatically, requiring `FactsHold` only on
`remainingFacts r [block]`. -/
theorem no_good_model_of_accept_cycleBlock (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold)
    (hkeep : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    {block : List Step} (hblock : cycleBlockFreshB block (extend r.base r.fresh) = true)
    (hbkeep : ∀ st ∈ block, KeepsConst Good st.const)
    (hfacts : FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ st ∈ block, st.Only M)
      (extend r.base r.fresh ++ block.flatMap Step.clauses) (remainingFacts r [block])) :
    ∀ M, Good M → ¬ Satisfies M r.base := by
  refine no_good_model_of_accept_blockB sound hty Good hAccept hr hcheck htrust hkeep hblock hbkeep ?_
  rw [remainingFacts] at hfacts
  have hfacts' :
      FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ st ∈ block, st.Only M)
        ((extend r.base r.fresh ++ block.flatMap Step.clauses) ++ [])
        (r.facts.filter fun t =>
          !(Std.HashSet.ofList ([block].flatMap (List.flatMap Step.clauses))).contains t) := by
    rw [List.append_nil]
    exact hfacts
  have hlift :
      FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ st ∈ block, st.Only M)
        ((extend r.base r.fresh ++ block.flatMap Step.clauses) ++ []) r.facts := by
    refine factsHold_of_filter_mem (pref := []) ?_ hfacts'
    intro t _ ht
    have hm : t ∈ [block].flatMap (List.flatMap Step.clauses) :=
      mem_covered_of_remainingFacts_false ht
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm
    exact List.mem_append_right _ hm
  simpa using hlift

private theorem mem_extend_step {st : Step} {assums : List Term} {sts : List Step}
    (hst : st ∈ sts) {t : Term} (ht : t ∈ st.clauses) :
    t ∈ extend assums sts := by
  induction sts generalizing assums with
  | nil => cases hst
  | cons st0 sts ih =>
    rcases List.mem_cons.mp hst with rfl | hst
    · change t ∈ extend (assums ++ st.clauses) sts
      exact mem_extend (List.mem_append_right _ ht)
    · exact ih hst

private theorem subset_of_extendBlocks_perm :
    ∀ {blocks : List (List Step)} {base acc : List Term},
      base ⊆ acc →
      (∀ b ∈ blocks, ∀ t ∈ b.flatMap Step.clauses, t ∈ acc) →
      extendBlocks base blocks ⊆ acc
  | [], _, _, hbase, _ => hbase
  | b :: blocks, base, acc, hbase, hblks => by
    have hsub1 : base ++ b.flatMap Step.clauses ⊆ acc := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hbase ht
      · exact hblks b List.mem_cons_self t ht
    simpa [extendBlocks, List.foldl_cons] using
      subset_of_extendBlocks_perm hsub1 fun b' hb' => hblks b' (List.mem_cons_of_mem _ hb')

/-- Multi-block model extension over `blocks : List (List Step)` validated by
`cycleBlocksFreshLoop`, invoking `extend_sat_cycleBlock` at each block. -/
theorem extend_sat_cycleBlocks (hty : LogosTyping) {Good : SmtModel → Prop} :
    ∀ (blocks : List (List Step)) (curAssums acc : List Term) (doneSteps : List Step),
      curAssums ⊆ acc →
      cycleBlocksFreshLoop acc blocks = true →
      (∀ b ∈ blocks, ∀ st ∈ b, KeepsConst Good st.const) →
      ∀ M, Good M → Satisfies M curAssums →
      (∀ st ∈ doneSteps, (∀ t ∈ st.clauses, t ∈ curAssums) ∧ st.Only M) →
      ∃ M', Good M' ∧ Satisfies M' (extendBlocks curAssums blocks) ∧
        ∀ st ∈ doneSteps ++ blocks.flatten, st.Only M'
  | [], curAssums, _, doneSteps, _, _, _, M, hgood, hsat, hdone =>
    ⟨M, hgood, hsat, fun st h => (hdone st (by simpa using h)).2⟩
  | b :: rest, curAssums, acc, doneSteps, hsub, hloop, hkeep, M, hgood, hsat, hdone => by
    simp only [cycleBlocksFreshLoop, Bool.and_eq_true] at hloop
    obtain ⟨⟨_, hblk⟩, hrest⟩ := hloop
    have hcf : CycleBlockFresh b curAssums := cycleBlockFresh_of_subset hsub (cycleBlockFresh_of_check hblk)
    have hbkeep : ∀ st ∈ b, KeepsConst Good st.const := hkeep b List.mem_cons_self
    obtain ⟨M1, hgood1, hsat1, honlyB, honlyOld, _⟩ :=
      extend_sat_cycleBlock hty hcf hbkeep hgood hsat
    have hsub' : curAssums ++ b.flatMap Step.clauses ⊆ b.flatMap Step.clauses ++ acc := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (hsub hx)
      · exact List.mem_append_left _ hx
    obtain ⟨M2, hgood2, hsat2, hall⟩ :=
      extend_sat_cycleBlocks hty rest (curAssums ++ b.flatMap Step.clauses) (b.flatMap Step.clauses ++ acc)
        (doneSteps ++ b) hsub' hrest (fun b' hb' => hkeep b' (List.mem_cons_of_mem _ hb'))
        M1 hgood1 hsat1 (by
          intro st0 h0
          rcases List.mem_append.mp h0 with h0 | h0
          · exact ⟨fun t ht => List.mem_append_left _ ((hdone st0 h0).1 t ht),
              honlyOld st0 (hdone st0 h0).1 (hdone st0 h0).2⟩
          · exact ⟨fun t ht => List.mem_append_right _ (List.mem_flatMap.mpr ⟨st0, h0, ht⟩),
              honlyB st0 h0⟩)
    refine ⟨M2, hgood2, ?_, fun st0 h0 => hall st0 ?_⟩
    · simpa [extendBlocks, List.foldl_cons] using hsat2
    · simpa [List.flatten_cons, List.append_assoc] using h0

/-- Multi-block certificate soundness for `factCycleBlocksCheck r blocks = true`, requiring
`FactsHold` only on `remainingFacts r blocks`. -/
theorem no_good_model_of_accept_cycleBlocks (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : factCycleBlocksCheck r blocks = true) (htrust : r.TrustedHold)
    (hkeep : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (hbkeep : ∀ b ∈ blocks, ∀ st ∈ b, KeepsConst Good st.const)
    (hfacts : FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧
        ∀ b ∈ blocks, ∀ st ∈ b, st.Only M)
      (extendBlocks (extend r.base r.fresh) blocks) (remainingFacts r blocks)) :
    ∀ M, Good M → ¬ Satisfies M r.base := by
  simp only [factCycleBlocksCheck, Bool.and_eq_true] at hcheck
  obtain ⟨hrcheck, hloop⟩ := hcheck
  obtain ⟨cmds, hParse⟩ := termSteps_parse hr
  have hrcheck' := hrcheck
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hrcheck'
  obtain ⟨⟨hfresh, hderived⟩, hmem⟩ := hrcheck'
  have hno0 := no_model_of_accept sound certificate checked r.assums cmds hAccept hParse
  have hno : ∀ M, ¬ Satisfies M (extend r.base r.steps) := fun M ⟨hwf, h⟩ =>
    hno0 M ⟨hwf, fun a ha => by
      have hm := hmem a ha
      simp only [List.mem_append] at hm
      exact hm.elim (h a) fun ht => htrust a ht M hwf⟩
  intro M hgood hsat
  obtain ⟨M1, hgood1, hsat1, honly1⟩ := extend_sat_only hty Good r.fresh r.base []
    (stepsOk_fresh (stepsFresh_of_stepsFreshB (namesCover_base r.base) hfresh) hkeep) M hgood
    hsat (by simp)
  obtain ⟨M2, hgood2, hsat2, honly2⟩ :=
    extend_sat_cycleBlocks hty blocks (extend r.base r.fresh) (extend r.base r.fresh) r.fresh
      (fun _ h => h) hloop hbkeep M1 hgood1 hsat1
      (fun st hst => ⟨fun _ ht => mem_extend_step hst ht, honly1 st (by simpa using hst)⟩)
  have hfactsAll :
      FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ b ∈ blocks, ∀ st ∈ b, st.Only M)
        (extendBlocks (extend r.base r.fresh) blocks) r.facts := by
    rw [remainingFacts] at hfacts
    have hfacts' :
        FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ b ∈ blocks, ∀ st ∈ b, st.Only M)
          (extendBlocks (extend r.base r.fresh) blocks ++ [])
          (r.facts.filter fun t =>
            !(Std.HashSet.ofList (blocks.flatMap (List.flatMap Step.clauses))).contains t) := by
      rw [List.append_nil]
      exact hfacts
    have hlift :
        FactsHold (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧ ∀ b ∈ blocks, ∀ st ∈ b, st.Only M)
          (extendBlocks (extend r.base r.fresh) blocks ++ []) r.facts := by
      refine factsHold_of_filter_mem (pref := []) ?_ hfacts'
      intro t _ ht
      have hm := mem_covered_of_remainingFacts_false ht
      rw [extendBlocks_eq_append]
      exact List.mem_append_right _ hm
    simpa using hlift
  have hrest : StepsOk (fun M => Good M ∧ (∀ st ∈ r.fresh, st.Only M) ∧
        ∀ b ∈ blocks, ∀ st ∈ b, st.Only M)
      (extendBlocks (extend r.base r.fresh) blocks)
      (r.facts.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) := by
    refine stepsOk_append (stepsOk_facts hfactsAll)
      (stepsOk_derived hty _ (fun t ht => mem_extend (mem_extendBlocks_base ht)) fun d hd =>
        ⟨(hderived d hd).1.1, (hderived d hd).1.2, (hderived d hd).2⟩)
  obtain ⟨M3, _, hsat3⟩ := extend_sat_good hty _ _ _ hrest M2
    ⟨hgood2,
      (fun st hst => honly2 st (List.mem_append_left _ hst)),
      (fun b hb st hst => honly2 st (List.mem_append_right _ (List.mem_flatten.mpr ⟨b, hb, hst⟩)))⟩
    hsat2
  apply hno M3
  refine ⟨hsat3.1, fun a ha => hsat3.2 a ?_⟩
  rw [TermSteps.steps, extend_append, extend_append] at ha
  have hsub1 : ∀ x ∈ extend (extend r.base r.fresh) (r.facts.map Step.fact),
      x ∈ extend (extendBlocks (extend r.base r.fresh) blocks) (r.facts.map Step.fact) := by
    intro x hx
    suffices hs : ∀ {a1 a2 : List Term} {ts : List Term},
        a1 ⊆ a2 → x ∈ extend a1 (ts.map Step.fact) → x ∈ extend a2 (ts.map Step.fact) from
      hs (fun z hz => mem_extendBlocks_base hz) hx
    intro a1 a2 ts hsub hx'
    induction ts generalizing a1 a2 with
    | nil => exact hsub hx'
    | cons _ _ ih =>
      exact ih (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (hsub hz)
        · exact List.mem_append_right _ hz) hx'
  have hsubAll :
      ∀ {a1 a2 : List Term} {ds : List Derived},
        a1 ⊆ a2 → ∀ y ∈ extend a1 (ds.map (Step.fact ∘ Derived.clause)),
        y ∈ extend a2 (ds.map (Step.fact ∘ Derived.clause)) := by
    intro a1 a2 ds hsub y hy
    induction ds generalizing a1 a2 with
    | nil => exact hsub hy
    | cons _ _ ih =>
      exact ih (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (hsub hz)
        · exact List.mem_append_right _ hz) hy
  rw [extend_append]
  exact hsubAll hsub1 a ha

/-- Inductive model extension over arbitrary `CycleStage`s validated by `stagesCheckLoop`. -/
theorem extend_sat_stages (hty : LogosTyping) {Good : SmtModel → Prop} :
    ∀ (stages : List CycleStage) (curAssums acc : List Term)
      (names : Std.HashSet native_String) (doneSteps : List Step),
      NamesCover names curAssums →
      curAssums ⊆ acc →
      stagesCheckLoop acc names stages = true →
      (∀ stage ∈ stages, ∀ st ∈ stage.steps, KeepsConst Good st.const) →
      ∀ M, Good M → Satisfies M curAssums →
      (∀ st ∈ doneSteps, (∀ t ∈ st.clauses, t ∈ curAssums) ∧ st.Only M) →
      ∃ M', Good M' ∧ Satisfies M' (extendStages curAssums stages) ∧
        ∀ st ∈ doneSteps ++ stages.flatMap CycleStage.steps, st.Only M'
  | [], curAssums, _, _, doneSteps, _, _, _, _, M, hgood, hsat, hdone =>
    ⟨M, hgood, hsat, fun st h => (hdone st (by simpa using h)).2⟩
  | .single st :: rest, curAssums, acc, names, doneSteps, hcov, hsub, hloop, hkeep, M, hgood, hsat, hdone => by
    simp only [stagesCheckLoop, Bool.and_eq_true] at hloop
    obtain ⟨hstFreshB, hrest⟩ := hloop
    have hfresh : st.Fresh curAssums := fresh_of_freshB hcov hstFreshB
    have hnf : st.isFact = false := hfresh.1
    have hstOk : st.Ok Good curAssums := by
      have hk := hkeep (.single st) List.mem_cons_self st (by simp [CycleStage.steps])
      cases st with
      | fact => simp [Step.isFact] at hnf
      | _ => exact ⟨hfresh, hk⟩
    obtain ⟨M1, hgood1, hsat1, honly1, honlyOld⟩ := st.extends_good_only hty hstOk hgood hsat
    have hcov' : NamesCover (addClauseNames names st.clauses) (curAssums ++ st.clauses) :=
      namesCover_append hcov st.clauses
    have hsub' : curAssums ++ st.clauses ⊆ st.clauses ++ acc := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (hsub hx)
      · exact List.mem_append_left _ hx
    obtain ⟨M2, hgood2, hsat2, hall⟩ :=
      extend_sat_stages hty rest (curAssums ++ st.clauses) (st.clauses ++ acc)
        (addClauseNames names st.clauses) (doneSteps ++ [st]) hcov' hsub' hrest
        (fun stage hs => hkeep stage (List.mem_cons_of_mem _ hs)) M1 hgood1 hsat1 (by
          intro st0 h0
          rcases List.mem_append.mp h0 with h0 | h0
          · exact ⟨fun t ht => List.mem_append_left _ ((hdone st0 h0).1 t ht),
              honlyOld st0 (hdone st0 h0).1 (hdone st0 h0).2⟩
          · rw [List.mem_singleton.mp h0]
            exact ⟨fun t ht => List.mem_append_right _ ht, honly1⟩)
    refine ⟨M2, hgood2, ?_, fun st0 h0 => hall st0 ?_⟩
    · simpa [extendStages, List.foldl_cons, CycleStage.clauses] using hsat2
    · simpa [List.flatMap_cons, CycleStage.steps, List.append_assoc] using h0
  | .block sts :: rest, curAssums, acc, names, doneSteps, hcov, hsub, hloop, hkeep, M, hgood, hsat, hdone => by
    simp only [stagesCheckLoop, Bool.and_eq_true] at hloop
    obtain ⟨⟨_, hblk⟩, hrest⟩ := hloop
    have hcf : CycleBlockFresh sts curAssums :=
      cycleBlockFresh_of_subset hsub (cycleBlockFresh_of_check hblk)
    have hbkeep : ∀ st ∈ sts, KeepsConst Good st.const :=
      fun st hst => hkeep (.block sts) List.mem_cons_self st hst
    obtain ⟨M1, hgood1, hsat1, honlyB, honlyOld, _⟩ :=
      extend_sat_cycleBlock hty hcf hbkeep hgood hsat
    have hcov' : NamesCover (addClauseNames names (sts.flatMap Step.clauses))
        (curAssums ++ sts.flatMap Step.clauses) :=
      namesCover_append hcov (sts.flatMap Step.clauses)
    have hsub' : curAssums ++ sts.flatMap Step.clauses ⊆ sts.flatMap Step.clauses ++ acc := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_right _ (hsub hx)
      · exact List.mem_append_left _ hx
    obtain ⟨M2, hgood2, hsat2, hall⟩ :=
      extend_sat_stages hty rest (curAssums ++ sts.flatMap Step.clauses)
        (sts.flatMap Step.clauses ++ acc) (addClauseNames names (sts.flatMap Step.clauses))
        (doneSteps ++ sts) hcov' hsub' hrest
        (fun stage hs => hkeep stage (List.mem_cons_of_mem _ hs)) M1 hgood1 hsat1 (by
          intro st0 h0
          rcases List.mem_append.mp h0 with h0 | h0
          · exact ⟨fun t ht => List.mem_append_left _ ((hdone st0 h0).1 t ht),
              honlyOld st0 (hdone st0 h0).1 (hdone st0 h0).2⟩
          · exact ⟨fun t ht => List.mem_append_right _ (List.mem_flatMap.mpr ⟨st0, h0, ht⟩),
              honlyB st0 h0⟩)
    refine ⟨M2, hgood2, ?_, fun st0 h0 => hall st0 ?_⟩
    · simpa [extendStages, List.foldl_cons, CycleStage.clauses] using hsat2
    · simpa [List.flatMap_cons, CycleStage.steps, List.append_assoc] using h0

/-- Full certificate soundness over arbitrary `CycleStage`s validated by `cycleBlocksCheck`:
does NOT require `r.check = true`, so it covers cyclic steps in `r.fresh`, merged `Enables` cycles
from `r.facts`, and arbitrary multi-SCC chains. -/
theorem no_good_model_of_accept_cycleStages (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    {stages : List CycleStage} (hcheck : cycleBlocksCheck r stages = true) (htrust : r.TrustedHold)
    (hkeep : ∀ stage ∈ stages, ∀ st ∈ stage.steps, KeepsConst Good st.const)
    (hfacts : FactsHold (fun M => Good M ∧ ∀ stage ∈ stages, ∀ st ∈ stage.steps, st.Only M)
      (extendStages r.base stages) (remainingStageFacts r stages)) :
    ∀ M, Good M → ¬ Satisfies M r.base := by
  simp only [cycleBlocksCheck, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hloop, hderived⟩, hmem⟩ := hcheck
  obtain ⟨cmds, hParse⟩ := termSteps_parse hr
  have hno0 := no_model_of_accept sound certificate checked r.assums cmds hAccept hParse
  let rem := remainingStageFacts r stages
  have hno : ∀ M, ¬ Satisfies M
      (extend (extendStages r.base stages) (rem.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause))) :=
    fun M ⟨hwf, h⟩ =>
      hno0 M ⟨hwf, fun a ha => by
        have hm := hmem a ha
        simp only [List.mem_append] at hm
        exact hm.elim (h a) fun ht => htrust a ht M hwf⟩
  intro M hgood hsat
  obtain ⟨M1, hgood1, hsat1, honly1⟩ :=
    extend_sat_stages hty stages r.base r.base (addClauseNames {} r.base) []
      (namesCover_base r.base) (fun _ h => h) hloop hkeep M hgood hsat (by simp)
  have hrest : StepsOk (fun M => Good M ∧ ∀ stage ∈ stages, ∀ st ∈ stage.steps, st.Only M)
      (extendStages r.base stages)
      (rem.map Step.fact ++ r.derived.map (Step.fact ∘ Derived.clause)) := by
    refine stepsOk_append (stepsOk_facts hfacts)
      (stepsOk_derived hty _ (fun t ht => mem_extend ht) fun d hd =>
        ⟨(hderived d hd).1.1, (hderived d hd).1.2, (hderived d hd).2⟩)
  obtain ⟨M2, _, hsat2⟩ := extend_sat_good hty _ _ _ hrest M1
    ⟨hgood1, fun stage hs st hst => honly1 st (by
      simpa using List.mem_flatMap.mpr ⟨stage, hs, hst⟩)⟩ hsat1
  exact hno M2 hsat2

/-- Direct specialization of `no_good_model_of_accept_cycleStages` to `partitionCycleBlocks r`. -/
theorem no_good_model_of_partitionCycleBlocks (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : cycleBlocksCheck r (partitionCycleBlocks r).stages = true) (htrust : r.TrustedHold)
    (hkeep : ∀ stage ∈ (partitionCycleBlocks r).stages, ∀ st ∈ stage.steps, KeepsConst Good st.const)
    (hfacts : FactsHold (fun M => Good M ∧
        ∀ stage ∈ (partitionCycleBlocks r).stages, ∀ st ∈ stage.steps, st.Only M)
      (extendStages r.base (partitionCycleBlocks r).stages) (partitionCycleBlocks r).remainingFacts) :
    ∀ M, Good M → ¬ Satisfies M r.base :=
  no_good_model_of_accept_cycleStages sound hty Good hAccept hr hcheck htrust hkeep hfacts

private theorem mem_extend_facts_map :
    ∀ {assums : List Term} {ts : List Term} {a : Term},
      a ∈ extend assums (ts.map Step.fact) → a ∈ assums ∨ a ∈ ts
  | _, [], _, h => .inl h
  | assums, t :: ts, a, h => by
    simp only [List.map_cons, extend, List.foldl_cons, Step.clauses] at h
    rcases mem_extend_facts_map h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact .inl h2
      · rw [List.mem_singleton.mp h2]; exact .inr List.mem_cons_self
    · exact .inr (List.mem_cons_of_mem _ h1)

private theorem mem_extend_derived_map :
    ∀ {assums : List Term} {ds : List Derived} {a : Term},
      a ∈ extend assums (ds.map (Step.fact ∘ Derived.clause)) →
      a ∈ assums ∨ a ∈ ds.map Derived.clause
  | _, [], _, h => .inl h
  | assums, d :: ds, a, h => by
    simp only [List.map_cons, Function.comp_apply, extend, List.foldl_cons, Step.clauses] at h
    rcases mem_extend_derived_map h with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact .inl h2
      · rw [List.mem_singleton.mp h2]; exact .inr (List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h1)

private theorem mem_extend_of_mem_derived :
    ∀ {assums : List Term} {ds : List Derived} {a : Term},
      a ∈ ds.map Derived.clause → a ∈ extend assums (ds.map (Step.fact ∘ Derived.clause))
  | _, [], _, h => by simp at h
  | assums, d :: ds, a, h => by
    change a ∈ extend (assums ++ [d.clause]) (ds.map (Step.fact ∘ Derived.clause))
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact mem_extend (List.mem_append_right _ List.mem_cons_self)
    · exact mem_extend_of_mem_derived h

private theorem mem_extend_of_mem_facts :
    ∀ {assums : List Term} {ts : List Term} {a : Term},
      a ∈ ts → a ∈ extend assums (ts.map Step.fact)
  | _, [], _, h => by simp at h
  | assums, t :: ts, a, h => by
    change a ∈ extend (assums ++ [t]) (ts.map Step.fact)
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_extend (List.mem_append_right _ List.mem_cons_self)
    · exact mem_extend_of_mem_facts h

private theorem stagesCheckLoop_map_single :
    ∀ {sts : List Step} {acc : List Term} {names : Std.HashSet native_String},
      stepsFreshB names sts = true →
      stagesCheckLoop acc names (sts.map CycleStage.single) = true
  | [], _, _, _ => rfl
  | st :: sts, acc, names, h => by
    simp only [stepsFreshB, Bool.and_eq_true] at h
    simp only [List.map_cons, stagesCheckLoop, Bool.and_eq_true]
    exact ⟨h.1, stagesCheckLoop_map_single h.2⟩

/-- Non-regression theorem: if `r.check = true`, then
`cycleBlocksCheck r (r.fresh.map CycleStage.single) = true`. -/
theorem cycleBlocksCheck_of_termSteps_check {r : TermSteps} (h : r.check = true) :
    cycleBlocksCheck r (r.fresh.map CycleStage.single) = true := by
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at h
  obtain ⟨⟨hfresh, hderived⟩, hmem⟩ := h
  simp only [cycleBlocksCheck, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq]
  refine ⟨⟨stagesCheckLoop_map_single hfresh, fun d hd => ?_⟩, fun a ha => ?_⟩
  · rw [extendStages_map_single]
    exact hderived d hd
  · have hm := hmem a ha
    rw [extendStages_map_single]
    simp only [TermSteps.steps, extend_append, List.mem_append] at hm ⊢
    rcases hm with hm | ht
    · left
      rcases mem_extend_derived_map hm with hm1 | hder
      · rcases mem_extend_facts_map hm1 with hbase | hfact
        · exact mem_extend (mem_extend hbase)
        · by_cases hc : a ∈ extend r.base r.fresh
          · exact mem_extend (mem_extend hc)
          · have hrem : a ∈ remainingStageFacts r (r.fresh.map CycleStage.single) := by
              simp only [remainingStageFacts, extendStages_map_single, List.mem_filter,
                Bool.not_eq_true', Std.HashSet.contains_ofList]
              refine ⟨hfact, ?_⟩
              cases hcnt : (extend r.base r.fresh).contains a
              · rfl
              · exact absurd (List.contains_iff_mem.mp hcnt) hc
            exact mem_extend (mem_extend_of_mem_facts hrem)
      · exact mem_extend_of_mem_derived hder
    · exact .inr ht

end Inox.Rules
