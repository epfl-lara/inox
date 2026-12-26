/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Data
public import Inox.Countable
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
# The integers of the classes of equivalent values

`classCode` is an integer per class of `Classes.lean`, the same for two values exactly when they
are in the same class, by the injection of the values into the integers of `Countable.lean`, and
`FunCodes.classes` is the coding of function values by these integers, the default one.

They are in a module of their own so that the modules of the bridge, whose theorems hold of every
coding (`FunCodes`), don't import `Countable.lean`, which takes long to build: only the modules
that use the coding by classes import this one.
-/

namespace Inox.Classes

open Inox.Semantics
open Inox.Equivalent

/-- The integer of the class of `v`. -/
noncomputable def classCode (v : Value) : Int := Inox.Countable.valueCode (rep v)

/-- Two values have the same integer exactly when they are in the same class. -/
theorem classCode_eq_iff {v w : Value} : classCode v = classCode w ↔ Same v w := by
  constructor
  · intro h
    have := Inox.Countable.valueCode_inj h
    exact .trans (rep_same v) (this ▸ .symm (rep_same w))
  · intro h; simp only [classCode, rep_eq h]

end Inox.Classes

namespace Inox.Bridge

open Inox.Semantics

/-- The coding by classes of equivalent values: two closures have the same code exactly when
they are in the same class, which they are when their lambdas are the same up to the names they
bind and they capture equivalent values (`Inox.Classes.classCode`). -/
noncomputable instance (priority := low) FunCodes.classes : FunCodes :=
  ⟨Inox.Classes.classCode, Inox.Classes.classCode_eq_iff.2⟩

/-- With the coding by classes, two function values have the same code exactly when they are in
the same class. -/
theorem funCode_eq_iff {a b : Value} :
    @funCode FunCodes.classes a = @funCode FunCodes.classes b ↔ Inox.Classes.Same a b :=
  Inox.Classes.classCode_eq_iff

end Inox.Bridge
