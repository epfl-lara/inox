/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Laws
import all Inox.Semantics

@[expose] public section


/-!
# The classes of a quotient, as the solver encodes them

The solver encodes a quotient `Q = abs(rep: R)` as a datatype of the underlying solver, whose
values stand both for the constructions of the program and for the classes, each the
construction of one of its members, and a function `abs_Q` (the symbol `quotient-class`) that
maps a construction to the representative of its class (`QuotientTemplates.scala`). Its clauses
hold in a model where, given the lowering `low` of the constructions of the program, a value of
the quotient is the lowering of the chosen member of its class (`lowQ`, from `canon`), and
`abs_Q` maps the lowering of a construction to that of its class (`absQ`):

- equal values, and only these, lower to the same value (`lowQ_eq_iff`), which is what lets the
  solver compare them with its own equality, as the elements of sets and bags and the keys of
  maps; for values `abs(x)` and `abs(y)`, that is when the equivalence holds of `x` and `y`
  (`lowQ_eq_iff_call`), the clause `a1 == a2 <==> eqv(r1, r2)` of the pairs of values;
- a construction is its class: `abs_Q(abs(r)) = abs(r)` as a value of `Q` (`absQ_low`);
- a class is its own representative, which is how a free value is read: `q == abs_Q(q)`
  (`absQ_lowQ`);
- the representative of a class is a value of the class (`canon_spec`), so that reading the
  representation of a value as that of its representative reads an equivalent representation.

`low` only needs to tell apart the constructions of different classes (`hinj`): the lowering of
the representations, followed by the constructor of the datatype, does, where it is injective.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {T : Shape} (low : Value → Value)

/-- A value of the shape `T` lowers to the lowering of the chosen member of its class. -/
noncomputable def lowQ (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (T : Shape) (a : Value) : Value :=
  low (canon O P F Rep T a)

open Classical in
/-- The class function: the lowering of a construction of the shape `T` is mapped to the lowering
of its class, and any other value to itself. -/
noncomputable def absQ (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (T : Shape) (t : Value) : Value :=
  if h : ∃ a, HasS O P F Rep T a ∧ low a = t then lowQ low O P F Rep T (Classical.choose h) else t

variable (hO : O.Sound) (hL : Laws O P Rep)
  (hinj : ∀ a b, HasS O P F Rep T a → HasS O P F Rep T b → low a = low b → Veq O P a b true)
include hO hL hinj

/-- Equal values, and only these, lower to the same value. -/
theorem lowQ_eq_iff {a b : Value} (ha : HasS O P F Rep T a) (hb : HasS O P F Rep T b) :
    lowQ low O P F Rep T a = lowQ low O P F Rep T b ↔ Veq O P a b true := by
  obtain ⟨hca, hac⟩ := canon_spec hO hL ha
  obtain ⟨hcb, hbc⟩ := canon_spec hO hL hb
  constructor
  · intro h
    have hcc := hinj _ _ hca hcb h
    exact veq_trans hO hL ha hca hb hac (veq_trans hO hL hca hcb hb hcc (veq_symm hO hL hb hcb hbc))
  · intro h; unfold lowQ; rw [(canon_eq_iff hO hL ha hb).2 h]

/-- The lowering of a construction is mapped to that of its class. -/
theorem absQ_low {a : Value} (ha : HasS O P F Rep T a) :
    absQ low O P F Rep T (low a) = lowQ low O P F Rep T a := by
  have h : ∃ a', HasS O P F Rep T a' ∧ low a' = low a := ⟨a, ha, rfl⟩
  unfold absQ
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact (lowQ_eq_iff low hO hL hinj h1 ha).2 (hinj _ _ h1 ha h2)

/-- A class is its own representative. -/
theorem absQ_lowQ {a : Value} (ha : HasS O P F Rep T a) :
    absQ low O P F Rep T (lowQ low O P F Rep T a) = lowQ low O P F Rep T a := by
  obtain ⟨hca, hac⟩ := canon_spec hO hL ha
  show absQ low O P F Rep T (low (canon O P F Rep T a)) = _
  rw [absQ_low low hO hL hinj hca]
  exact (lowQ_eq_iff low hO hL hinj hca ha).2 (veq_symm hO hL ha hca hac)

/-- Two values `abs(x)` and `abs(y)` of a quotient lower to the same value exactly when its
equivalence holds of `x` and `y`. -/
theorem lowQ_eq_iff_call {c d f : Id} {tps : List Ty} {x y : Value}
    (ha : HasS O P F Rep T (.ADTV c tps [x])) (hb : HasS O P F Rep T (.ADTV d tps [y]))
    (hc : sort_equality P c = some f) :
    lowQ low O P F Rep T (.ADTV c tps [x]) = lowQ low O P F Rep T (.ADTV d tps [y]) ↔
      ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true) :=
  (lowQ_eq_iff low hO hL hinj ha hb).trans (veq_quot_true hO hc)

end

end Inox.Quotient
