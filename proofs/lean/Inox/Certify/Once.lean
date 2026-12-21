/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Check

/-!
# `certifyWhy`, parsing the certificate once

`inputSolutionWhy` reads the script with each of its hints (`hintsOf`), with and without the
conclusions of negated instances, and with and without the typings of the counterexamples closed
(`foldsWhy`, `hintedWhy`), and `termSteps` parses the proof and the clauses anew for each of these
readings, which on large certificates takes most of the time of the verdict. `inputSolutionWhyW`
parses them once (`Inox.parsed`) and reads the script once with each hint (`tableOf`), with these
parses (`Inox.termStepsP`), where `hintedWhy` reads it twice with the same hints;
`inox-solution` reports on the same readings.
`certifyWhy_eq_P` shows that this gives what `certifyWhy` gives, and has the compiler run it in its
place.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox Inox.Bridge Inox.Semantics Inox.Joined

/-- A reading of the script, and whether its steps are checked and in the fragment
(`TermSteps.check`, `sourceCheck`), which takes long on large certificates and which the verdict
and the reports both ask, each computed where it is first needed. -/
structure Reading where
  steps : Thunk (Except String TermSteps)
  ok : Thunk Bool

/-- The reading `t`, with whether its steps are checked and in the fragment. -/
def readingOf (t : Unit → Except String TermSteps) : Reading :=
  let s : Thunk (Except String TermSteps) := Thunk.mk t
  { steps := s
    ok := Thunk.mk fun _ => match s.get with
      | .ok r => r.check && sourceCheck r
      | .error _ => false }

/-- The readings of the script with the hints `tups` and `h`: as they are (`base`), with the
typings of the counterexamples closed (`fold`), and both without the conclusions of negated
instances as source expressions (`nbase`, `nfold`), each read where it is first needed. -/
structure Steps where
  base : Reading
  fold : Reading
  nbase : Reading
  nfold : Reading

/-- The readings of the script with the hints `tups` and `h`, with the parses `p`. -/
def stepsOf (p : Parsed) (tups : List SmtEval.native_String) (h : FnHints) : Steps :=
  { base := readingOf fun _ => termStepsP p tups h
    fold := readingOf fun _ => termStepsP p tups { h with fold := true }
    nbase := readingOf fun _ => termStepsP p tups { h with negs := false }
    nfold := readingOf fun _ => termStepsP p tups { h with negs := false, fold := true } }

/-- The readings of the script with each of its hints (`hintsOf`), the first of which is none. -/
def tableOf (certificate : Logos.Sexp) (checked : Checked) (p : Parsed) : List Steps :=
  stepsOf p [] {} :: ((hintsOf certificate checked).drop 1).map fun (tups, h) => stepsOf p tups h

/-- `termsWhy`, where `ok` says whether the steps `r` are checked and in the fragment. -/
def termsWhyC (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (ok : Bool) :
    Option String :=
  if !(r.trusted.isEmpty && ok) then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    (inputReadings R0 sigsAt plain).findSome? (linkedWhy certificate checked r) <|>
      bagsWhy certificate checked r R0
  | .error _ => none

theorem termsWhyC_eq (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) :
    termsWhyC certificate checked r (r.check && sourceCheck r) = termsWhy certificate checked r := by
  simp only [termsWhyC, termsWhy, Bool.and_assoc]
  rfl

/-- `foldsWhy` of the reading `b`, and `f` with the typings closed. -/
def foldsWhyS (certificate : Logos.Sexp) (checked : Checked) (b f : Reading) : Option String :=
  match b.steps.get with
  | .ok r =>
    termsWhyC certificate checked r b.ok.get <|>
      if !r.foldable then none else
      match f.steps.get with
      | .ok r' => termsWhyC certificate checked r' f.ok.get
      | .error _ => none
  | .error _ => none

/-- `hintedWhy` of the readings `s`. -/
def hintedWhyS (certificate : Logos.Sexp) (checked : Checked) (s : Steps) : Option String :=
  foldsWhyS certificate checked s.base s.fold <|>
    match s.base.steps.get with
    | .ok r => if r.negs == 0 then none else foldsWhyS certificate checked s.nbase s.nfold
    | .error _ => none

theorem foldsWhyS_eq (certificate : Logos.Sexp) (checked : Checked)
    (tups : List SmtEval.native_String) (h : FnHints) :
    foldsWhyS certificate checked (readingOf fun _ => termSteps checked tups h)
      (readingOf fun _ => termSteps checked tups { h with fold := true }) =
      foldsWhy certificate checked tups h := by
  simp only [foldsWhyS, foldsWhy, readingOf, Thunk.get]
  cases termSteps checked tups h with
  | error e => rfl
  | ok r =>
    simp only [termsWhyC_eq]
    cases termSteps checked tups { h with fold := true } <;> simp only [termsWhyC_eq]

theorem hintedWhyS_eq (certificate : Logos.Sexp) (checked : Checked)
    (tups : List SmtEval.native_String) (h : FnHints) :
    hintedWhyS certificate checked (stepsOf (parsed checked) tups h) =
      hintedWhy certificate checked tups h := by
  simp only [hintedWhyS, stepsOf, termSteps_eq_P, foldsWhyS_eq, hintedWhy]
  rfl

/-- `lamNeWhy` of the reading `b` of the script without hints. -/
def lamNeWhyS (certificate : Logos.Sexp) (b : Reading) : Option String :=
  match b.steps.get, readInput certificate with
  | .ok r, .ok R =>
    arm (r.trusted.isEmpty && r.check && sourceCheck r && Inox.LamInput.lamNeCheck R r)
      "the input has no solution: its two lambdas don't differ"
  | _, _ => none

/-- `cycleWhy` of the reading `b` of the script. -/
def cycleWhyS (certificate : Logos.Sexp) (checked : Checked) (b : Reading) : Option String :=
  match b.steps.get with
  | .ok r => cycleTermsWhy certificate checked r
  | .error _ => none

theorem cycleWhyS_eq (certificate : Logos.Sexp) (checked : Checked)
    (tups : List SmtEval.native_String) (h : FnHints) :
    cycleWhyS certificate checked (stepsOf (parsed checked) tups h).base =
      cycleWhy certificate checked tups h := by
  simp only [cycleWhyS, stepsOf, readingOf, Thunk.get, termSteps_eq_P, cycleWhy]
  rfl

/-- `inputSolutionWhy`, with what Logos accepts of the certificate and the readings of its
script with each of its hints (`tableOf`). -/
def inputSolutionWhyW (certificate : Logos.Sexp) (acc : Except String (Checked × List Steps)) :
    Option String :=
  match acc with
  | .ok (checked, ss) =>
    ss.findSome? (hintedWhyS certificate checked) <|>
      (match ss with
       | s :: _ => lamNeWhyS certificate s.base
       | [] => none) <|>
      ss.findSome? (fun s => cycleWhyS certificate checked s.base) <|>
      inputWhy certificate
  | .error _ => inputWhy certificate

/-- What Logos accepts of the certificate, with the readings of its script with each of its
hints. -/
def acceptTable (certificate : Logos.Sexp) : Except String (Checked × List Steps) :=
  (accept certificate).map fun checked => (checked, tableOf certificate checked (parsed checked))

/-- `certifyWhy`, parsing the certificate once and reading its script once with each hint. -/
def certifyWhyP (certificate : Logos.Sexp) : Option String :=
  inputSolutionWhyW certificate (acceptTable certificate)

theorem tableOf_eq (certificate : Logos.Sexp) (checked : Checked) (p : Parsed) :
    tableOf certificate checked p = (hintsOf certificate checked).map fun x => stepsOf p x.1 x.2 := by
  unfold tableOf hintsOf
  dsimp only
  split <;> rfl

theorem lamNeWhyS_eq (certificate : Logos.Sexp) (checked : Checked) :
    lamNeWhyS certificate (stepsOf (parsed checked) [] {}).base = lamNeWhy certificate checked :=
  rfl

theorem inputSolutionWhyW_eq (certificate : Logos.Sexp) :
    inputSolutionWhyW certificate (acceptTable certificate) = inputSolutionWhy certificate := by
  unfold inputSolutionWhyW acceptTable inputSolutionWhy
  cases accept certificate with
  | error e => rfl
  | ok checked =>
    simp only [Except.map]
    rw [show (match tableOf certificate checked (parsed checked) with
        | s :: _ => lamNeWhyS certificate s.base
        | [] => none) = lamNeWhy certificate checked from rfl,
      tableOf_eq, List.findSome?_map, List.findSome?_map]
    have h1 : (hintsOf certificate checked).findSome?
        ((hintedWhyS certificate checked) ∘ fun x => stepsOf (parsed checked) x.1 x.2) =
        (hintsOf certificate checked).findSome?
          (fun (tups, h) => hintedWhy certificate checked tups h) := by
      congr 1; funext x; exact hintedWhyS_eq certificate checked x.1 x.2
    have h2 : (hintsOf certificate checked).findSome?
        ((fun s => cycleWhyS certificate checked s.base) ∘
          fun x => stepsOf (parsed checked) x.1 x.2) =
        (hintsOf certificate checked).findSome?
          (fun (tups, h) => cycleWhy certificate checked tups h) := by
      congr 1
    rw [h1, h2]

@[csimp] theorem certifyWhy_eq_P : @certifyWhy = @certifyWhyP := by
  funext certificate
  simp only [certifyWhy, certifyWhyP, inputSolutionWhyW_eq]

end Inox.Certify
