/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Admissible closures

The semantics leaves to its users which closures are values of function types (`admits`, see
Admissible programs in `semantics.md`): a closure whose behaviour hangs on a proposition that holds
exactly when it fails has a function type in no fixed point of the questions, and, function types
being contravariant, it would leave undetermined the types of the closures that take it.

What the proofs assume of the closures that an oracle admits is that the questions of their types
are grounded (`Oracle.Grounded`): their definitions read only questions whose definitions read only
questions, and so on, down to questions that read none. This is the well-foundedness of the reads of
assumptions that `semantics.md` asks of admissible programs, as the reads of questions go through
the evaluation of closures to the assumptions that it decides. A grounded question is determined
(`Oracle.Grounded.wf`).
-/

namespace Inox.Semantics

variable {O : Oracle}

/-- Answers that agree on the questions of `S`. -/
def AgreeOn (S : Question → Prop) (qa qa' : Question → Bool) : Prop := ∀ q, S q → qa q = qa' q

/-- The definition of `q` reads only the questions of `S`: answers that agree on them give it the
same value. -/
def Oracle.Reads (O : Oracle) (q : Question) (S : Question → Prop) : Prop :=
  ∀ qa qa', AgreeOn S qa qa' → O.rhsWith qa q = O.rhsWith qa' q

/-- A question whose definition reads only grounded questions. The relation is inductive, so the
reads are well-founded: no chain of reads leads back to a question, nor down forever. -/
inductive Oracle.Grounded (O : Oracle) : Question → Prop
  | intro {q : Question} (S : Question → Prop) (hr : O.Reads q S)
      (hs : ∀ q', S q' → O.Grounded q') : O.Grounded q

/-- A question whose definition reads nothing is grounded. -/
theorem Oracle.Grounded.leaf {q : Question} (h : ∀ qa qa', O.rhsWith qa q = O.rhsWith qa' q) :
    O.Grounded q :=
  .intro (fun _ => False) (fun qa qa' _ => h qa qa') (fun _ h => h.elim)

/-- A grounded question is determined: the questions that it reads are, by induction, and the
answers consistent with determination agree on them. -/
theorem Oracle.Grounded.wf {q : Question} (h : O.Grounded q) : O.WF q := by
  induction h with
  | @intro q S hr _ ih =>
    refine ⟨O.rhsWith O.detAnswer q, Oracle.Det.step fun qa hqa => hr qa O.detAnswer fun q' hq' => ?_⟩
    obtain ⟨β, hβ⟩ := ih q' hq'
    rw [hqa q' β hβ, Oracle.detAnswer_eq hβ]

/-- The property that the proofs assume of the closures that `O` admits in `P`, at the erased
type `u`: the questions of their types and shapes are grounded, for the types without
refinements, whose predicates, unlike the invariants of the sorts of `P`, could be any
proposition. -/
structure Oracle.Admissible (O : Oracle) (P : Program) : Prop where
  has_type : ∀ env v t u, erase t = t → O.admits P u v = true → O.Grounded (.has_type P env v t)
  has_shape : ∀ env v t u, erase t = t → O.admits P u v = true → O.Grounded (.has_shape P env v t)

end Inox.Semantics
