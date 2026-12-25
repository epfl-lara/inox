/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section


/-!
# Lists of instances that `instances-ok` accepts

Each instance of a list that `instances-ok` accepts is accepted alone (`instances_ok_mem`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem instances_ok_mem {P : Program} {gt : List Inst} : ∀ {insts : List Inst},
    instances_ok P gt insts = true → ∀ i ∈ insts, instances_ok P gt [i] = true
  | [], _, _, hi => by cases hi
  | i :: rest, h, j, hj => by
    have h' : instances_ok P gt [i] = true ∧ instances_ok P gt rest = true := by
      cases i <;> simpa only [instances_ok, Bool.and_eq_true, Bool.and_true] using h
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h'.1
    · exact instances_ok_mem h'.2 j hj

end Inox.Joined
