/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Once
public import Inox.Certify.Reads
public import Inox.Certify.QuotReads
public import Inox.Rules.Coverage.Converse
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
# `certify`, with the first way to read each certificate first

`certify` tries the certificates of `certificatesOf` one after the other, each with all the ways to read its steps and its
input, and a certificate that one fact is refused of is refused in each of these ways. `certifyFirst` tries one way of each
certificate before (`firstWay`), where these start with those that only have what the proofs use (`withUsed`) because of
their lambdas: a certificate that needs the facts that the proof doesn't use doesn't wait for all the ways without them.
`isSome_certifyFirst` shows that it accepts what `certify` accepts.
-/

namespace Inox.Certify

open Inox.Semantics Inox.Bridge Inox.Joined

/-- Whether the first link of the steps `r` with the reading `R` of the input (`linkedStart`) is accepted with the first of
the choices of the meanings of the targets of the steps, or nothing where the steps aren't linked with the input. -/
def firstLink [ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) : Option Bool :=
  if !genericB R then none else
  let W := whyStart certificate checked r R [] (some (Thunk.mk fun _ => Link.choose certificate checked R r))
  let P := linkedStart R.vars.length W.1 W.2.1 W.2.2.1 (solverVarTys certificate checked) W.2.2.2
  if !(P.1.funTysOk && linkedCheck P.1 (markSafe P.1 W.1 P.2) P.2) then none else
  match choicesOf P.1 W.1 P.2 with
  | r' :: _ => some (rulesCheck P.1 r' P.2 && linkedCheck P.1 r' P.2 && r'.guards.all (P.2.guardSyms P.1 r').contains)
  | [] => none

read_once firstLink

/-- `firstLink` of the steps of the script with the hints of `s`, and of the first reading of the input that it is linked
with. -/
def firstReading [ByResults] (certificate : Logos.Sexp) (checked : Checked) (s : Steps) : Option Bool :=
  match s.base.steps.get, readInputKinds certificate with
  | .ok r, .ok (R0, sigsAt, plain) =>
    if !trustOk r then none else
    ((withTermLets (opReadings certificate (inputReadings R0 sigsAt plain))).map atLooses).findSome?
      (firstLink certificate checked (usedSteps checked r))
  | _, _ => none

/-- Whether the certificate is accepted with the first of its hints and the first reading of its input whose link
accepts the steps (`firstLink`). -/
def firstWay (certificate : Logos.Sexp) (acc : Thunk (Except String (Checked × List Steps))) : Bool :=
  letI : ByResults := ⟨false, fullsOf false certificate, loosesOf false certificate⟩
  match acc.get with
  | .ok (checked, ss) => ss.findSome? (firstReading certificate checked) == some true
  | .error _ => false

/-- The certificates of `certificatesOf`, each with what Logos accepts of it (`acceptTable`). -/
def acceptedOf (certificate : Logos.Sexp) : List (Logos.Sexp × Thunk (Except String (Checked × List Steps))) :=
  (certificatesOf certificate).map fun c => (c, Thunk.mk fun _ => acceptTable c)

/-- `certifyWhy` of the certificates `cs` of `acceptedOf certificate`, where the first way of each comes first if
the certificate has lambdas, and the input alone doesn't show that it has no solution (`inputWhy`), which is the same in each.
The facts about quotients and bags are slow to show: the certificates with all the facts come last where it has some. -/
def certifyFirst (certificate : Logos.Sexp) (cs : List (Logos.Sexp × Thunk (Except String (Checked × List Steps)))) :
    Option String :=
  let atoms := atomsInto {} certificate
  (if atoms.contains "lambda" && !atoms.toList.any (fun a => a == "quotient" || a == "Bag" || a.startsWith "bag.") then
    (match cs with
      | (c, _) :: _ => inputWhy c
      | [] => none) <|> if cs.any fun (c, acc) => firstWay c acc then some "the input has no solution" else none
  else none) <|> cs.findSome? fun (c, acc) => certifyOneW c acc

theorem certify_of_inputWhy {certificate c : Logos.Sexp} (hc : c ∈ certificatesOf certificate)
    (h : (inputWhy c).isSome = true) : certify certificate = true :=
  certify_of_inputSolutionWhy hc (isSome_orElse_left h)

theorem certify_of_firstWay {certificate c : Logos.Sexp} (hc : c ∈ certificatesOf certificate)
    (h : firstWay c (Thunk.mk fun _ => acceptTable c) = true) : certify certificate = true := by
  unfold firstWay acceptTable at h
  simp only [Thunk.get] at h
  cases ha : accept c with
  | error e => rw [ha] at h; cases h
  | ok checked =>
  rw [ha] at h
  simp only [Except.map, tableOf, beq_iff_eq] at h
  obtain ⟨s, hs, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨tups, hs⟩, hh, rfl⟩ := List.mem_map.mp hs
  simp only [firstReading, stepsOf, readingOf, termSteps_eq_P] at h
  split at h
  swap
  · cases h
  next r R0 sigsAt plain hr hi =>
  split at h
  · cases h
  next ht =>
  obtain ⟨R, hR, h⟩ := List.exists_of_findSome?_eq_some h
  unfold firstLink at h
  split at h
  · cases h
  next hg =>
  dsimp only at h
  split at h
  · cases h
  next h12 =>
  split at h
  swap
  · cases h
  next r' rs hrs =>
  simp only [Bool.not_eq_true', Bool.not_eq_false] at ht hg h12
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  obtain ⟨h34, -⟩ := Bool.and_eq_true_iff.mp (Option.some.inj h)
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h34
  let : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
  exact certify_accepts hc ha hi hh hr ht R hR hg
    (linkedAt_accepts h1 h2 (by rw [hrs]; exact List.mem_cons_self) h3 h4)

/-- **`certifyFirst` accepts the certificates that `certify` accepts**, and no others. -/
theorem isSome_certifyFirst (certificate : Logos.Sexp) :
    (certifyFirst certificate (acceptedOf certificate)).isSome = certify certificate := by
  have h0 : ((acceptedOf certificate).findSome? fun (c, acc) => certifyOneW c acc).isSome = certify certificate := by
    unfold certify
    rw [certifyWhy_eq_P]
    unfold certifyWhyP acceptedOf
    rw [List.findSome?_map]
    rfl
  have or : ∀ {a b : Option String}, (a <|> b).isSome = true → a.isSome = true ∨ b.isSome = true := fun {a b} h => by
    cases a with
    | none => exact .inr h
    | some _ => exact .inl rfl
  rw [Bool.eq_iff_iff]
  refine ⟨fun h => ?_, fun h => isSome_orElse_right (h0.trans h)⟩
  unfold certifyFirst at h
  rcases or h with h | h
  swap
  · exact h0.symm.trans h
  split at h
  swap
  · cases h
  rcases or h with h | h
  · split at h
    swap
    · cases h
    next c acc cs hcs =>
      have hm : (c, acc) ∈ acceptedOf certificate := by rw [hcs]; exact List.mem_cons_self
      obtain ⟨c', hc, he⟩ := List.mem_map.mp hm
      cases he
      exact certify_of_inputWhy hc h
  · split at h
    swap
    · cases h
    next hw =>
      obtain ⟨p, hp, h⟩ := List.any_eq_true.mp hw
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact certify_of_firstWay hc h

end Inox.Certify
