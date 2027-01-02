/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Check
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

/-- A reading of the script, which the verdict and the reports both ask, computed where it is first
needed. -/
structure Reading where
  steps : Thunk (Except String TermSteps)

/-- The reading `t`. -/
def readingOf (t : Unit → Except String TermSteps) : Reading := ⟨Thunk.mk t⟩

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

/-- The readings of the script with each of its hints (`hintsOf`). -/
def tableOf (certificate : Logos.Sexp) (checked : Checked) (p : Parsed) : List Steps :=
  (hintsOf certificate checked).map fun (tups, h) => stepsOf p tups h

/-- `foldsWhy` of the reading `b`, and `f` with the typings closed. -/
def foldsWhyS [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool) (b f : Reading) :
    Option String :=
  match b.steps.get with
  | .ok r =>
    termsWhy certificate checked caps r <|>
      if !r.foldable then none else
      match f.steps.get with
      | .ok r' => termsWhy certificate checked caps r'
      | .error _ => none
  | .error _ => none

/-- `hintedWhy` of the readings `s`. -/
def hintedWhyS [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool) (s : Steps) :
    Option String :=
  foldsWhyS certificate checked caps s.base s.fold <|>
    match s.base.steps.get with
    | .ok r => if r.negs == 0 then none else foldsWhyS certificate checked caps s.nbase s.nfold
    | .error _ => none

theorem foldsWhyS_eq [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool)
    (tups : List SmtEval.native_String) (h : FnHints) :
    foldsWhyS certificate checked caps (readingOf fun _ => termSteps checked tups h)
      (readingOf fun _ => termSteps checked tups { h with fold := true }) =
      foldsWhy certificate checked caps tups h := by
  simp only [foldsWhyS, foldsWhy, readingOf, Thunk.get]
  cases termSteps checked tups h with
  | error e => rfl
  | ok r =>
    cases termSteps checked tups { h with fold := true } <;> rfl

theorem hintedWhyS_eq [ByResults] (certificate : Logos.Sexp) (checked : Checked) (caps : Option Bool)
    (tups : List SmtEval.native_String) (h : FnHints) :
    hintedWhyS certificate checked caps (stepsOf (parsed checked) tups h) =
      hintedWhy certificate checked caps tups h := by
  simp only [hintedWhyS, stepsOf, termSteps_eq_P, foldsWhyS_eq, hintedWhy]
  rfl

/-- `inputSolutionWhy`, with what Logos accepts of the certificate and the readings of its
script with each of its hints (`tableOf`). -/
def inputSolutionWhyW [_inst : ByResults] (certificate : Logos.Sexp) (acc : Thunk (Except String (Checked × List Steps))) :
    Option String :=
  inputWhy certificate <|> match acc.get with
    | .ok (checked, ss) => quotientWhy certificate checked <|>
        inOrder (comparesClasses certificate)
          ([some false, some true].findSome? fun caps => ss.findSome? (hintedWhyS certificate checked caps))
          (if _inst.on then none else encodedWhy certificate checked)
    | .error _ => none

/-- `solutionWhyWith`, with what `inputSolutionWhyW` takes. -/
def solutionWhyWithW (on : Bool) (certificate : Logos.Sexp) (acc : Thunk (Except String (Checked × List Steps))) :
    Option String :=
  let Ts := fullsOf on certificate
  let Ls := loosesOf on certificate
  let why (Ls : List Ty) := inputSolutionWhyW (_inst := ⟨on, Ts, Ls⟩) certificate acc <|>
    if Ts.isEmpty then none else inputSolutionWhyW (_inst := ⟨on, [], Ls⟩) certificate acc
  why Ls <|>
    (failTysOf on certificate).findSome? fun Fs => why (Ls ++ Fs)

/-- `partialWhy`, with what `inputSolutionWhyW` takes. -/
def partialWhyW (certificate : Logos.Sexp) (acc : Thunk (Except String (Checked × List Steps))) : Option String :=
  match partialFulls certificate with
  | some Ts => inputSolutionWhyW (_inst := ⟨true, Ts, allLoose⟩) certificate acc <|>
      if Ts.isEmpty then none else inputSolutionWhyW (_inst := ⟨true, [], allLoose⟩) certificate acc
  | none => none

/-- What `certifyWhy` says of one certificate, with what `inputSolutionWhyW` takes. -/
def certifyOneW (certificate : Logos.Sexp) (acc : Thunk (Except String (Checked × List Steps))) : Option String :=
  if partialFirst certificate then partialWhyW certificate acc <|> solutionWhyWithW false certificate acc
  else solutionWhyWithW false certificate acc <|> partialWhyW certificate acc

/-- What Logos accepts of the certificate, with the readings of its script with each of its
hints. -/
def acceptTable (certificate : Logos.Sexp) : Except String (Checked × List Steps) :=
  (accept certificate).map fun checked => (checked, tableOf certificate checked (parsed checked))

/-- `certifyWhy`, parsing the certificate once and reading its script once with each hint. -/
def certifyWhyP (certificate : Logos.Sexp) : Option String :=
  (certificatesOf certificate).findSome? fun certificate =>
    certifyOneW certificate (Thunk.mk fun _ => acceptTable certificate)

/-- `certifyWhyTotal`, parsing the certificate once and reading its script once with each hint. -/
def certifyWhyTotalP (certificate : Logos.Sexp) : Option String :=
  (certificatesOf certificate).findSome? fun certificate =>
    solutionWhyWithW true certificate (Thunk.mk fun _ => acceptTable certificate)

theorem inputSolutionWhyW_eq [ByResults] (certificate : Logos.Sexp) :
    inputSolutionWhyW certificate (Thunk.mk fun _ => acceptTable certificate) = inputSolutionWhy certificate := by
  unfold inputSolutionWhyW acceptTable inputSolutionWhy
  simp only [Thunk.get]
  cases accept certificate with
  | error e => rfl
  | ok checked =>
    simp only [Except.map]
    simp only [tableOf, List.findSome?_map]
    have h1 : ∀ caps, (hintsOf certificate checked).findSome?
        ((hintedWhyS certificate checked caps) ∘ fun x => stepsOf (parsed checked) x.1 x.2) =
        (hintsOf certificate checked).findSome?
          (fun (tups, h) => hintedWhy certificate checked caps tups h) := fun caps =>
      congrArg (fun f => (hintsOf certificate checked).findSome? f)
        (funext fun (tups, h) => hintedWhyS_eq certificate checked caps tups h)
    simp only [h1]

theorem partialWhyW_eq (certificate : Logos.Sexp) :
    partialWhyW certificate (Thunk.mk fun _ => acceptTable certificate) = partialWhy certificate := by
  unfold partialWhyW partialWhy
  cases partialFulls certificate <;> simp only [inputSolutionWhyW_eq]

@[csimp] theorem certifyWhy_eq_P : @certifyWhy = @certifyWhyP := by
  funext certificate
  unfold certifyWhy certifyWhyP
  refine congrArg (fun f => (certificatesOf certificate).findSome? f) (funext fun c => ?_)
  simp only [solutionWhyWith_eq_1, certifyOneW, solutionWhyWithW, partialWhyW_eq, inputSolutionWhyW_eq]

@[csimp] theorem certifyWhyTotal_eq_P : @certifyWhyTotal = @certifyWhyTotalP := by
  funext certificate
  unfold certifyWhyTotal certifyWhyTotalP
  refine congrArg (fun f => (certificatesOf certificate).findSome? f) (funext fun c => ?_)
  simp only [solutionWhyWith_eq_1, solutionWhyWithW, inputSolutionWhyW_eq]

end Inox.Certify
