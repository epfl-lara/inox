/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Data
import Inox.Countable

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

/-- The integer of the class of `v`, at every type. -/
noncomputable abbrev classCodeT : Ty → Value → Int := fun _ => classCode

/-- Two values have the same integer exactly when they are in the same class. -/
theorem classCode_eq_iff {v w : Value} : classCode v = classCode w ↔ Same v w := by
  constructor
  · intro h
    have := Inox.Countable.valueCode_inj h
    exact .trans (rep_same v) (this ▸ .symm (rep_same w))
  · intro h; simp only [classCode, rep_eq h]

/-- A value that holds no other value has the integer of no other value. -/
theorem classCode_scalar {v w : Value} (h : classCode v = classCode w) (hv : scalar v = true) :
    w = v :=
  (classCode_eq_iff.1 h).scalar hv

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
