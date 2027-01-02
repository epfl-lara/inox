/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.Generator
public import Inox.RuleSteps

@[expose] public section

/-!
# The printed clauses are the model's, renamed

What the proofs about the model of the generator (`Generator.lean`) need of a certificate: that the
clauses and the definitions that it prints for an instance are those of the model, seen through the view
`w` of the instance (`View`: the parameters replaced by the arguments of the call, and the symbols that
the model makes by those that the certificate prints).

- `PrintedAs.guarded`: each guarded clause `(b, e)` is printed as `(=> (w b) (w e))`;
- `PrintedAs.paths`: each definition of a path `(b, g, c)` is a `define` step of `(w b)` as
  `(w (and g c))` (`andC`), which the check reads as a definition (`doneDefs`);
- `PrintedAs.meanings`: each meaning `(l, m)` is a `define` step of `(w l)` as `(w m)`, as
  `addDefinitions` adds them.
-/

namespace Inox.Rules.Coverage.Gen

open Eo SmtEval Smtm Inox Inox.Fresh Inox.Extend

/-- The view of an instance on the terms of the model: `w`, which sends each symbol that the model makes
(`made`) to a constant of the certificate (`name`), one for one, each of those that the instance makes (`made'`) being
one of these, and whose names occur only where the model's do. -/
structure View (made : native_String → Bool) where
  w : SmtTerm → SmtTerm
  name : native_String → native_String
  made' : native_String → Bool
  const : ∀ d T, made d = true → w (.UConst d T) = .UConst (name d) T
  inj : ∀ d d', made d = true → made d' = true → name d = name d' → d = d'
  into : ∀ d, made d = true → made' (name d) = true
  onto : ∀ d', made' d' = true → ∃ d, made d = true ∧ name d = d'
  occurs : ∀ d t, made d = true → mentionsName (name d) (w t) = true → mentionsName d t = true

/-- The clauses `ts` and the steps `sts` of a certificate print the clauses `c` of the model, seen
through `w`. -/
structure PrintedAs (w : SmtTerm → SmtTerm) (c : Clauses) (ts : List Term) (sts : List Step) : Prop where
  guarded : ∀ x ∈ c.guarded, ∃ t ∈ ts, __eo_to_smt t = .imp (w x.1) (w x.2.1)
  paths : ∀ x ∈ c.paths, ∃ B R, Step.define B R ∈ sts ∧ __eo_to_smt B = w x.1 ∧
    __eo_to_smt R = w (andC [x.2.1, x.2.2.1])
  meanings : ∀ x ∈ c.meanings, ∃ B R, Step.define B R ∈ sts ∧ __eo_to_smt B = w x.1 ∧ __eo_to_smt R = w x.2

end Inox.Rules.Coverage.Gen
