/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Init.ShareCommon
import all Init.ShareCommon

@[expose] public section

/-!
# Equal parts as one object

The terms of a certificate hold many copies of the same declarations of datatypes, as each translation of a
term makes its own. The comparisons look at the pointers first (`Inox.TermEq`), so that they take no time
where equal parts are one object. `oneObject` makes them so, in one pass.
-/

namespace Inox

/-- `a`, where the equal parts are one object. -/
@[inline] def oneObject {α : Type} (a : α) : α := ShareCommon.shareCommon' a

theorem oneObject_eq {α : Type} (a : α) : oneObject a = a := by
  unfold oneObject ShareCommon.shareCommon'
  rfl

end Inox
