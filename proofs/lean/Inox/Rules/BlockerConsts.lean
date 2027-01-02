/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.ModelCheck
import all Cpc.SmtEval

@[expose] public section

/-!
# Whether the constants of the blockers come before them

What `Coverage/SemMeant.lean` (`enablesMeant_of_check`) takes of the certificate, as a check of its
steps that `inox-solution --blockers` runs (`blockerMisses`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- Whether the step is no `outside` step. -/
def notOutside : Step → Bool
  | .outside .. => false
  | _ => true

/-- **Whether the constants of the blockers come before them**: each constant of each blocker of an
`Enables` step of `r` is mentioned by a clause of `modelBase r`, or is the constant of a step of
`r.fresh` that is no `outside` step. -/
def blockerConstsB (r : TermSteps) : Bool :=
  r.fresh.all fun st => match st with
    | .enables _ bs => bs.all fun b => (addConsts [] (__eo_to_smt b)).all fun p =>
        (modelBase r).any (fun a => mentions p.1 p.2 (__eo_to_smt a)) ||
          r.fresh.any fun st' => notOutside st' && decide (__eo_to_smt st'.const = .UConst p.1 p.2)
    | _ => true

/-- Where else the constant `s` of a blocker is, for `blockerMisses`. -/
def whereConst (r : TermSteps) (s : native_String) (T : SmtType) : String :=
  let m (ts : List Term) := ts.any fun t => mentions s T (__eo_to_smt t)
  let tags := [("an outside step", r.fresh.any fun st => !notOutside st && decide (__eo_to_smt st.const = .UConst s T)),
    ("clauses of steps", m (r.fresh.flatMap Step.clauses)),
    ("facts", m r.facts), ("derived", m (r.derived.map Derived.clause)),
    ("instances", m (r.instances.flatMap fun q => q.1 ++ q.2)), ("shared", m r.shared),
    ("typing calls", m r.typingCalls), ("query", m r.query), ("assumptions", m r.assums),
    ("starts", m (r.starts.flatMap fun q => [q.1, q.2]))]
  match tags.filterMap fun (n, b) => if b then some n else none with
  | [] => " (nowhere else)"
  | ns => s!" (in {", ".intercalate ns})"

/-- The names of the constants of the blockers that `blockerConstsB` finds before none of them. -/
def blockerMisses (r : TermSteps) : List String :=
  (r.fresh.flatMap fun st => match st with
    | .enables _ bs => bs.flatMap fun b => (addConsts [] (__eo_to_smt b)).filterMap fun p =>
        if ((modelBase r).any (fun a => mentions p.1 p.2 (__eo_to_smt a)) ||
            r.fresh.any fun st' => notOutside st' && decide (__eo_to_smt st'.const = .UConst p.1 p.2)) then none
        else some (String.ofList (p.1.map Char.ofNat) ++ whereConst r p.1 p.2)
    | _ => []).eraseDups

end Inox.Rules
