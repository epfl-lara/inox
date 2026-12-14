/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.EnablesCheck

/-!
# The check of the intended model

What `Inox/Rules/Model.lean` needs of a certificate for its intended model to exist: each
`Enables` step's blockers make evaluation go through the calls of the instances that its target
starts (`intendedCheck`), the starts and the calls being those that the templates give
(`TermSteps.starts`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The pairs of the start of an `Unfold` instance of a template whose source is a call and that
call at the instance's values (`TermSteps.starts`). -/
def startCands (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  r.starts.map fun q => (__eo_to_smt q.1, __eo_to_smt q.2)

/-- The targets of the `Enables` steps of `r`: in the intended model, each has its semantic
meaning. -/
def allTargets (r : TermSteps) : List SmtTerm :=
  (targetsOf r.fresh).map __eo_to_smt

/-- The check of the intended model: the targets of the `Enables` steps are distinct, and under
each blocker of each of them, evaluation goes through each call of the instances that it starts,
given the steps before it (`enablesSemAll`). -/
def intendedCheck (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup &&
    enablesSemAll r (startCands r) (allTargets r) [] r.base r.fresh

/-- How many `Enables` steps of `sts` `enablesSemAllP` refuses, given the steps `done` and the
clauses `assums` before them: those whose calls mention constants that come later, and those
under whose blockers evaluation doesn't go through the calls. A diagnostic of `inox-solution`. -/
def enablesFailsP (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List Step → List Term → List Step → Nat × Nat
  | _, _, [] => (0, 0)
  | done, assums, st :: sts =>
    let here : Nat × Nat := match st with
      | .enables c bs =>
        if bs.isEmpty then (1, 0)
        else if isCyc cyc c then
          if !callsBefore cands c assums then (1, 0)
          else if !enablesSemBP p0 cands cyc done c bs then (0, 1) else (0, 0)
        else if termsBefore bs assums then (0, 0) else (1, 0)
      | _ => (0, 0)
    let rest := enablesFailsP p0 cands cyc (done ++ [st]) (assums ++ st.clauses) sts
    (here.1 + rest.1, here.2 + rest.2)

/-- `enablesFailsP` of the steps of `r` with the starts of its instances, every target meaning
them: the `Enables` steps that `intendedCheck` refuses, by why. -/
def intendedFails (r : TermSteps) : Nat × Nat :=
  enablesFailsP (pathsOf r) (startCands r) (allTargets r) [] r.base r.fresh

/-- How many targets of `Enables` steps of `r` start an instance whose call `TermSteps.starts`
gives. -/
def startedTargets (r : TermSteps) : Nat :=
  ((targetsOf r.fresh).filter fun c => (startCands r).any (·.1 == __eo_to_smt c)).length

end Inox.Rules
