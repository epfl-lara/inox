/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Hints
import Inox.Joined
import Inox.LamInput
import Inox.LamExt
import Inox.LamSetMem
import Inox.LamClo
import Inox.BagInput.Check
import Inox.Certify.Rules
import Inox.Certify.Cover
import Inox.Rules.Arrange

/-!
# The verdict on a certificate

`certify certificate` says whether a theorem that trusts nothing applies to the certificate, so
that the input that it reads has no solution (`Inox.Certify.certify_sound`). It makes every
choice that the verdict needs:

- how the script is read (`termSteps`): with or without the hints of the certificate's tables for
  tuples and function values (`hintsOf`), with the conclusions of negated instances as source
  expressions or without (`FnHints.negs`), and with the typings of the counterexamples closed
  through their unrolling or without (`FnHints.fold`);
- how the input is read: with the kinds of each of its readings (`readInputKinds`, `SigsAt`),
  and through the encoding of its bags (`encodedInput`);
- the link of the input with the query: the certificate's lowering witness (`Link.choose`);
- which theorem: one arm for each theorem, whose checks are the hypotheses of the theorem that
  are computed.

Each choice is a hint. The theorems hold of any reading of the script and of any link, and the
readings of the input differ in their kinds only (`readInput_sigs`), so that the conclusion is of
one input, as `readInput` reads it.

`certifyWhy` is `certify` with what to say of the theorem that applies: `inox-solution` prints it.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox Inox.Bridge Inox.Semantics Inox.Joined

/-! ## The readings -/

/-- The hints of the readings of the script: none, and, where the certificate's tables name
datatypes of tuples or function values, these, with the names that Logos reads the symbols of
the function values with. -/
def hintsOf (certificate : Logos.Sexp) (checked : Checked) :
    List (List SmtEval.native_String × FnHints) :=
  let tups := tupleNames certificate
  let fns := fnHints certificate
  if tups.isEmpty && fns.vars.isEmpty && fns.apps.isEmpty && fns.ords.isEmpty &&
      fns.fields.isEmpty then [([], {})] else
  let names := logosNames checked
    ((fns.vars ++ fns.apps ++ fns.fails ++ fns.ords).map fun p => String.ofList (p.1.map Char.ofNat))
  let named (l : List (SmtEval.native_String × FnTy)) := l.filterMap fun p =>
    (names.lookup (String.ofList (p.1.map Char.ofNat))).map fun y => (y.toList.map Char.toNat, p.2)
  [([], {}), (tups.map fun s => s.toList.map Char.toNat,
    { vars := named fns.vars, apps := named fns.apps, fails := named fns.fails,
      ords := named fns.ords, fields := fns.fields })]

/-- The kinds of the readings of the input other than the default one (`readInput`): those of
sets and maps for the parameters and the results of its functions, of sets related member by
member, and of the datatypes of the instances of datatypes with type parameters. -/
def kindReadings : List (Bool × Bool × Bool) := [(true, false, false), (true, true, false), (true, false, true)]

/-- The readings of the input: the default one, `R0`, it with the steps of its simplifications
as they are written, `plain`, and it with the kinds of the others where they are read. -/
def inputReadings (R0 : InputRead) (sigsAt : SigsAt) (plain : List (Expr × List Simplified.Step)) :
    List InputRead :=
  R0 :: { R0 with simps := plain } :: kindReadings.filterMap fun (sk, ms, gd) => match sigsAt sk ms gd with
    | .ok sigs => some { R0 with sigs, reading := (sk, ms, gd) }
    | .error _ => none

/-! ## The arms -/

/-- `some why` where `b`. -/
def arm (b : Bool) (why : String) : Option String := if b then some why else none

/-- The choices of what the targets of the steps mean in the intended model: that the calls that
they start give values, where these are known, or, for none of them, that one of their blockers
holds. -/
def startChoices (r : TermSteps) : List (List (Term × Term)) :=
  if r.starts.isEmpty then [[]] else [r.starts, []]

/-- Whether the query of `r` reads as expressions of its program, and `L` links these with the input
`R`: what the rules theorem has of the input. -/
def linkedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  sourceCheck r && plainCheck r && linkCheck R r L && typedCheck R r L && fnTCheck R r L

/-- The steps of `r` as the rules read them, with the input `R` that `L` links with its query, for
each choice of the meanings of their targets (`startChoices`): with the typing symbols of the link
as guards of the instances of quantifiers, and in an order where each target comes with what it
means (`arranged`). The counterexamples of the query that aren't shown to be ones are read as any
constants. -/
def choicesOf (R : InputRead) (r : TermSteps) (L : Link) : List TermSteps :=
  let rg : TermSteps := { r with guards := L.tys.map (·.1) }
  let rk : TermSteps := { rg with skolems := if cxsOk R rg L then r.skolems else [] }
  (startChoices r).map fun starts => Inox.Rules.arranged { rk with starts }

/-- The arm of the input `R` linked with the query of `r` (`no_input_solution_rules`): each fact
holds in the intended model of the steps, for one of the choices of the meanings of their targets
(`choicesOf`). A fact holds because a rule covers it, or because it follows from the facts before
it, with the counterexamples of the query and the refinements of the members of the sets of the
input (`coverAll`). -/
def linkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  let L := Link.choose certificate checked R r
  -- the link of the steps as they are read, first, to give up early
  if !(R.funTysOk && linkedCheck R r L) then none else
  arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L)
    "the input has no solution"

/-- The arms of the input with bags: those of the encoded input `Re` (`linkedWhy`), where a solution
of the input `R0` gives one of `Re` (`Inox.BagInput.check`). -/
def bagsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  match readInput encoded false false true with
  | .ok Re =>
    if Inox.BagInput.check certificate R0 Re then
      (linkedWhy encoded checked r Re).map fun _ =>
        "the input has no solution, through the encoding of its bags"
    else none
  | .error _ => none

/-- The arms of the terms `r` that Logos reads from the certificate: those of each reading of the
input linked with the query, and that of its bags. -/
def termsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : Option String :=
  if !(r.trusted.isEmpty && sourceCheck r) then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    (inputReadings R0 sigsAt plain).findSome? (linkedWhy certificate checked r) <|>
      bagsWhy certificate checked r R0
  | .error _ => none

/-- `termsWhy` of the reading of the script with the hints `tups` and `h`, and, where its
counterexamples have typings that their unrolling closes, of the reading that closes them. -/
def foldsWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  match termSteps checked tups h with
  | .ok r =>
    termsWhy certificate checked r <|>
      if !r.foldable then none else
      match termSteps checked tups { h with fold := true } with
      | .ok r' => termsWhy certificate checked r'
      | .error _ => none
  | .error _ => none

/-- `foldsWhy` of the reading with the conclusions of negated instances as source expressions,
and, where it has some, of the reading without them. -/
def hintedWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  foldsWhy certificate checked tups h <|>
    match termSteps checked tups h with
    | .ok r => if r.negs == 0 then none else foldsWhy certificate checked tups { h with negs := false }
    | .error _ => none

/-- The arm of `Inox.LamInput.no_input_solution_lamNe`: the only constraint of the input is that
two lambdas differ, and the query says they don't. -/
def lamNeWhy (certificate : Logos.Sexp) (checked : Checked) : Option String :=
  match termSteps checked [], readInput certificate with
  | .ok r, .ok R =>
    arm (r.trusted.isEmpty && r.check && sourceCheck r && Inox.LamInput.lamNeCheck R r)
      "the input has no solution: its two lambdas don't differ"
  | _, _ => none

/-- The arms of the input alone, which need no certificate: a constraint simplifies to `false`
(`no_input_solution_of_false`), or the bodies of its lambdas or the outcomes of its functions
decide its constraint against it (`Inox.LamInput.no_input_solution_lamApp`,
`Inox.LamInput.no_input_solution_lamExt`, `Inox.LamInput.no_input_solution_lamSetMem`,
`Inox.LamInput.no_input_solution_lamClo`). -/
def inputWhy (certificate : Logos.Sexp) : Option String :=
  match readInput certificate with
  | .ok R =>
    arm R.isFalse "the input has no solution: a constraint simplifies to false" <|>
    arm (Inox.LamInput.lamAppCheck R)
      "the input has no solution: its lambda doesn't give the value of its application" <|>
    arm (Inox.LamInput.lamExtCheck R)
      "the input has no solution: the bodies of its lambdas decide their extensional equality against it" <|>
    arm (Inox.LamInput.lamSetMemCheck R)
      "the input has no solution: the bodies of its lambdas decide the membership of one in a set of the others against it" <|>
    arm (Inox.LamInput.lamCloCheck R)
      "the input has no solution: the outcomes of its functions decide their comparison against it"
  | .error _ => none

/-- Why the input of the certificate has no solution of the proofs (`InputSolution`), where a
theorem that trusts nothing says so: the first arm that applies, over the readings of the script
and of the input. -/
def inputSolutionWhy (certificate : Logos.Sexp) : Option String :=
  match accept certificate with
  | .ok checked =>
    (hintsOf certificate checked).findSome? (fun (tups, h) => hintedWhy certificate checked tups h) <|>
      lamNeWhy certificate checked <|>
      inputWhy certificate
  | .error _ => inputWhy certificate

/-- Why the input of the certificate has no solution, where a theorem that trusts nothing says
so (`inputSolutionWhy`), including on inputs that assume a proposition (`PropAssume`). -/
def certifyWhy (certificate : Logos.Sexp) : Option String :=
  inputSolutionWhy certificate

/-- Whether a theorem that trusts nothing says that the input of the certificate has no solution
(`certify_sound`, `certify_sound_sem`). -/
def certify (certificate : Logos.Sexp) : Bool := (certifyWhy certificate).isSome

end Inox.Certify
