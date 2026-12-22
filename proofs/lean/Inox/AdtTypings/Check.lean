/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedSolutions.Check

/-!
# The refinements of the fields of the datatypes that the source types

Inox types each free variable of the query with a typing of its source,
`((as typing!k T) "free" x)`. Where `T` is a datatype whose fields are refined, as
`(head (! Int :var y :restrict (> y 0)))`, or of a sort with an invariant, the typing says that
the value of `x` has its type in the program whose constructors carry these refinements.

`srcAdtRefs` reads these refinements from the certificate. It reads the datatypes of the
certificate's input, as the link does (`Inox.Joined.readInput`), and gives their refinements on the
constructors and fields of Logos through the link that the certificate chooses
(`Inox.Joined.Link.choose`, `Inox.Joined.Link.refinements`). They are those of `progT` for that
link (`Inox.AdtTypings.srcAdtRefs_eq`).

`AdtOk` is the hypothesis of the theorems of the kinds of facts that the values of the query's
variables have their types, over the environment of these variables (as `Inox.RaOk` and
`Inox.SetTypings.SetOkN`). The typed solutions satisfy it (`Inox.AdtTypings.adtOk_of_typed`,
in `Inox/AdtTypings/Sound.lean`).

Not read: the typings of fields of function values with dependent types (pi-typed fields), and
the invariants of the encoding of bags.
-/

namespace Inox.AdtTypings
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- The refinements of the fields of the constructors of Logos that the certificate's input
gives them through the link that the certificate chooses, or none where the input isn't read. -/
def srcAdtRefs (certificate : Sexp) (checked : Checked) (r : TermSteps) : List Refinement :=
  match readInput certificate with
  | .ok R => (Link.choose certificate checked R r).refinements R
  | .error _ => []

/-- The refinements read are those of the input through the chosen link. -/
theorem srcAdtRefs_eq {certificate : Sexp} {checked : Checked} {r : TermSteps} {R : InputRead}
    (hin : readInput certificate = .ok R) :
    srcAdtRefs certificate checked r = (Link.choose certificate checked R r).refinements R := by
  simp only [srcAdtRefs, hin]

/-- The program of the certificate whose constructors carry the refinements that it reads. -/
abbrev progA (certificate : Sexp) (checked : Checked) (r : TermSteps) (extra : List FunDef)
    (fe : FunctionEquality) : Program :=
  programWithR (dataOf r) (srcAdtRefs certificate checked r) r.equations extra fe

/-- `progA` is `progT` at the link that the certificate chooses. -/
theorem progA_eq {certificate : Sexp} {checked : Checked} {r : TermSteps} {R : InputRead}
    (hin : readInput certificate = .ok R) (extra : List FunDef) (fe : FunctionEquality) :
    progA certificate checked r extra fe =
      Inox.TypedSolutions.progT R r (Link.choose certificate checked R r) extra fe := by
  simp only [progA, Inox.TypedSolutions.progT, srcAdtRefs_eq hin]

/-- The values of the variables `Γ` in the environment `env` have their types in the program
`P`: each value `w` of a variable `x` of type `T` has type `T`, as determined by the oracle. -/
def AdtOk (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T w, Γ.lookup x = some T → lookup_var (env_vars env) x = .Ok w →
    O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) w T) true

theorem adtOk_nil (O : Oracle) (P : Program) (env : Env) : AdtOk O P [] env :=
  fun _ _ _ h => by cases h

/-- `AdtOk`, restricted to variables of non-function types (`∀ As B, T ≠ .FunctionType As B`). -/
def AdtOkNF (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T w, Γ.lookup x = some T → lookup_var (env_vars env) x = .Ok w →
    (∀ As B, T ≠ .FunctionType As B) →
    O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) w T) true

theorem adtOkNF_nil (O : Oracle) (P : Program) (env : Env) : AdtOkNF O P [] env :=
  fun _ _ _ h => by cases h

/-- Every `AdtOk` environment satisfies `AdtOkNF`. -/
theorem adtOkNF_of_adtOk {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {env : Env}
    (h : AdtOk O P Γ env) : AdtOkNF O P Γ env :=
  fun x T w hT hw _ => h x T w hT hw

end Inox.AdtTypings
