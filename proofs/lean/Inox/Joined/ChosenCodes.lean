/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DefCodes
public import Inox.Lowered.QuotientTypes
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
# The codes and the source graph of a link

A link reads a program with quotients with a graph that reads the chosen members of the classes
(`srcGraph`), and lowers the values of quotients to these members (`linkCodes`). The members are the
least ones of the representations that have the types of their sorts (`leastRep`). In a program
without quotients the graph answers nothing and values are lowered as they are, so that the proofs
about features that aren't supported next to quotients keep the evaluator and the codes that they are
about (`srcGraph_of_noEq`, `linkCodes_of_noEq`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Quotient

variable (E : Bool → Id → Bool) (O : Oracle) (P : Program)

/-- The representations of the quotients of `P` that Stainless proves the laws for. -/
abbrev LinkRep : Id → List Ty → Value → Prop := TypedRep (CmpArgs E) O P

/-- The least member of the class of a value of a quotient of `P`, under `XEq`, where the equivalences
may be predicates. -/
noncomputable def leastRep : Value → Value := leastX O P (fieldShapes P) (LinkRep E O P)

/-- The graph that the program `P` is read with: it reads the least members of the classes and
answers the functions `A` and the function values `F` with their results. -/
noncomputable def srcGraph (A : Id → Option (List Ty)) (F : Value → Prop := fun _ => False) : Graph :=
  classGraph O P (leastRep E O P) A F

instance {A : Id → Option (List Ty)} : (srcGraph E O P A).Unfolds :=
  inferInstanceAs (classGraph O P (leastRep E O P) A).Unfolds

/-- A program without quotients is read with no graph. -/
theorem srcGraph_of_noEq (h : ¬ HasQuotients P) : srcGraph E O P (fun _ => none) = noGraph :=
  classGraph_of_noEq h _

variable [ByResults]

open Classical in
/-- The codes of the function values of `P` at the types `cd`, and the members that the values of its
quotients are lowered to. -/
noncomputable def linkCodes (cd : Ty → Value → Int) : Codes :=
  if HasQuotients P then
    repCodes (codesT O P cd).code (chosenRep O P (fieldShapes P) (LinkRep E O P))
  else codesT O P cd

variable {E O P}

theorem linkCodes_of_noEq (h : ¬ HasQuotients P) (cd : Ty → Value → Int) :
    linkCodes E O P cd = codesT O P cd := ite_eq_right h

theorem linkCodes_of_eq (h : HasQuotients P) (cd : Ty → Value → Int) :
    linkCodes E O P cd = repCodes (codesT O P cd).code
      (chosenRep O P (fieldShapes P) (LinkRep E O P)) := ite_eq_left h

/-- The codes of the function values are those of `codesT`. -/
theorem linkCodes_code (cd : Ty → Value → Int) : (linkCodes E O P cd).code = (codesT O P cd).code := by
  unfold linkCodes; split <;> rfl

/-- The values of a constructor that isn't of a quotient are lowered as they are. -/
theorem linkCodes_own {cd : Ty → Value → Int} {c : Id} (h : sort_equality P c = none)
    (tps : List Ty) (vs : List Value) : (linkCodes E O P cd).rep c tps vs = vs := by
  unfold linkCodes
  split
  · exact chosenRep_own h tps vs
  · rfl

/-- Every function value has a code at each type. -/
theorem linkCodes_all (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ B, linkCodes E O P cd (cd T v) = some B ∧ B v := by
  show ∃ B, (linkCodes E O P cd).code _ = some B ∧ B v
  rw [linkCodes_code]
  exact codesT_code cd T v

/-- The types that the link lowers to values of Logos, where none of them is a quotient. -/
theorem linkCodes_ownReps {cd : Ty → Value → Int} {cs : List Constructor} {M : List (Ty × Id)}
    (h : ∀ p ∈ M, ∀ c s args fs, p.1 = .ADTType s args →
      lookup_ctor cs c = .Ok (.Constructor c s fs) → sort_equality P c = none) :
    OwnReps cs M (linkCodes E O P cd) :=
  fun p hp c s args fs tps vs he hc => linkCodes_own (h p hp c s args fs he hc) tps vs

end Inox.Joined
