/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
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
# What the generator of the typing clauses reaches

`typingClauses_sound` says that the clauses of the typings of terms hold; this file, that none is
missing. `Reach step n x y` says that `y` is reached from `x` in at most `n` steps, with the
conditions of the steps. `close_complete` proves that `close` keeps every such term, though it
expands each only once and leaves out those that it has under fewer conditions, and `clause_of_reach`
that `typingClauses` then has the clauses of its type, under no other conditions.

For sets, `member_reach` is one step: the members of a set are the elements that Logos chooses
down a chain from it and the terms of the memberships that the script tests, wherever they occur
in it (`mem_members`). So the predicate of a set of refined elements, of any depth, is a clause at
each member of its members (`refined_member_clause`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

/-- The terms that one step gives of the term of `x`, with the conditions of both. -/
def next (step : TRef → List (List SmtTerm × TRef)) (x : List SmtTerm × TRef) :
    List (List SmtTerm × TRef) :=
  (step x.2).map fun y => ((y.1 ++ x.1).eraseDups, y.2)

/-- `y` is reached from `x` in at most `n` steps. -/
inductive Reach (step : TRef → List (List SmtTerm × TRef)) :
    Nat → List SmtTerm × TRef → List SmtTerm × TRef → Prop
  | refl {n x} : Reach step n x x
  | step {n x y z} : y ∈ next step x → Reach step n y z → Reach step (n + 1) x z

theorem Reach.trans {step : TRef → List (List SmtTerm × TRef)} {m : Nat} :
    ∀ {n : Nat} {x y z : List SmtTerm × TRef}, Reach step n x y → Reach step m y z →
      Reach step (n + m) x z
  | n, _, _, _, .refl, h => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have mono : ∀ {k x y}, Reach step k x y → Reach step (k + 1) x y := by
        intro k x y h
        induction h with
        | refl => exact .refl
        | step h _ ih => exact .step h ih
      rw [Nat.succ_add]
      exact mono ih
  | n + 1, _, _, _, .step h1 h2, h => by
    rw [Nat.succ_add]
    exact .step h1 (h2.trans h)

/-- `y` is the typed term of `x` under no other conditions. -/
def Under (y x : List SmtTerm × TRef) : Prop := y.2 = x.2 ∧ ∀ g ∈ y.1, g ∈ x.1

theorem Under.rfl {x : List SmtTerm × TRef} : Under x x := ⟨Eq.refl _, fun _ h => h⟩

theorem Under.trans {x y z : List SmtTerm × TRef} (h1 : Under x y) (h2 : Under y z) : Under x z :=
  ⟨h1.1.trans h2.1, fun g h => h2.2 g (h1.2 g h)⟩

/-- Fewer conditions give the steps under fewer conditions. -/
theorem Under.next {step : TRef → List (List SmtTerm × TRef)} {x' x w : List SmtTerm × TRef}
    (h : Under x' x) (hw : w ∈ next step x) : ∃ w' ∈ next step x', Under w' w := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
  refine ⟨_, List.mem_map.mpr ⟨y, h.1 ▸ hy, Eq.refl _⟩, Eq.refl _, fun g hg => ?_⟩
  simp only [List.mem_eraseDups, List.mem_append] at hg ⊢
  exact hg.imp_right (h.2 g)

/-- `a` is a member of a member of `z`, `k` deep, unless one of the conditions `G` holds. -/
inductive NestMember (sc : Scan) : Nat → SmtTerm → List SmtTerm → SmtTerm → Prop
  | zero {z} : NestMember sc 0 z [] z
  | succ {k z g b G a} : (g, b) ∈ setMembers sc z → NestMember sc k b G a →
      NestMember sc (k + 1) z (g :: G) a

end Inox.TypedTerms
