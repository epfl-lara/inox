/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval

@[expose] public section

/-!
# The facts that a proof uses, next to quotients

Where the proof of a certificate has only the assumptions that its steps use (`withUsed` of
`Inox/Certify/MissingDefs.lean`), the steps of the rules only need the facts among these (`usedSteps`). Next to
quotients the equations of the functions matter too: that of a function that reads a representation can have none of the
calls of the solver on a value that is built, whose read is the representation that it is built from. Here the steps
keep the equations of the functions that the facts unfold.

Nothing relies on this choice: the check of the steps is that what the proof assumes is among them.
-/

open SmtEval
open Inox.Fresh
open Inox.Extend
open Eo
open Smtm

open Logos (Sexp)

namespace Inox

/-- `names` with those of the constants that the steps and the equations of these mention, and so on: `fresh` and
`eqs` have the constant that each defines, with its terms. -/
def reachNames (fresh : List (SmtEval.native_String × List Term)) (eqs : List (SmtEval.native_String × List Term)) :
    Nat → Std.HashSet SmtEval.native_String → Std.HashSet SmtEval.native_String
  | 0, names => names
  | n + 1, names =>
    let names' := fresh.foldl (fun acc (c, ts) => if acc.contains c then addClauseNames acc ts else acc) names
    let names' := eqs.foldl (fun acc (c, t) => if acc.contains c then addClauseNames acc t else acc) names'
    if names'.size == names.size then names else reachNames fresh eqs n names'

/-- The functions whose calls `t` equates with something, `(= (f a) u)`, or that imply something, `(=> (f a) u)`
or `(=> (not (f a)) u)`, or so if something holds. -/
def equatedHeads : SmtTerm → List SmtEval.native_String
  | .imp (.not s) t => (headOf s).toList ++ equatedHeads t
  | .imp s t => (headOf s).toList ++ equatedHeads t
  | .eq l r => (headOf l).toList ++ (headOf r).toList
  | _ => []

/-- The steps with only the facts that the proof assumes, and the steps, the instances and the equations of the
constants that these and the query mention. The equation of a function that no fact unfolds (`equatedHeads`) is left
out where it mentions another function that nothing else does: the function can have any values there. -/
def TermSteps.used (r : TermSteps) : TermSteps :=
  let as := Std.HashSet.ofList r.assums
  let keep := (r.facts.zip (r.kinds.zip r.tags)).filter fun (t, _) => as.contains t
  if r.facts.length != r.kinds.length || r.facts.length != r.tags.length || keep.length == r.facts.length then r else
  let facts := keep.map (·.1)
  let constOf (t : Term) := ((asConst (__eo_to_smt t)).map (·.1)).getD default
  let headName (e : Equation) := (match __eo_to_smt e.term with
    | .eq l _ => headOf l
    | _ => none).getD default
  let F := r.fresh.map fun st => (constOf st.const, st.clauses)
  let unfolded := Std.HashSet.ofList (facts.flatMap fun t => equatedHeads (__eo_to_smt t))
  let heads := Std.HashSet.ofList (r.equations.map headName)
  let E := r.equations.map fun e => (headName e, if unfolded.contains (headName e) then [e.term] else [])
  let names := reachNames F E (F.length + E.length) (addClauseNames {} (r.base ++ r.query ++ facts ++ r.assums))
  let closed (e : Equation) := (addClauseNames {} [e.term]).all fun c => !heads.contains c || names.contains c
  let fs := Std.HashSet.ofList facts
  let fresh := (r.fresh.zip F).filterMap fun (st, c, _) => if names.contains c then some st else none
  let cls := fresh.foldl (fun acc st => acc.insertMany st.clauses) fs
  { r with facts, kinds := keep.map (·.2.1), tags := keep.map (·.2.2), fresh,
           derived := r.derived.filter fun d => as.contains d.clause
           equations := (r.equations.zip E).filterMap fun (e, c, _) => if names.contains c && (unfolded.contains c || closed e) then some e else none
           instances := r.instances.filter fun (_, cs) => cs.any cls.contains }

theorem TermSteps.used_same (r : TermSteps) : r.used.assums = r.assums ∧ r.used.trusted = r.trusted := by
  unfold used
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- The steps `r` of a certificate with quotients, only with what its proof uses (`TermSteps.used`) where it is marked as
one that assumes nothing else (`usedMark`). -/
def quotSteps (checked : Checked) (r : TermSteps) : TermSteps :=
  if checked.cpc.any fun
      | .expr (.atom "define" :: .atom "@inox.used" :: _) => true
      | _ => false then r.used else r

theorem quotSteps_same (checked : Checked) (r : TermSteps) :
    (quotSteps checked r).assums = r.assums ∧ (quotSteps checked r).trusted = r.trusted := by
  unfold quotSteps
  split
  · exact r.used_same
  · exact ⟨rfl, rfl⟩

end Inox
