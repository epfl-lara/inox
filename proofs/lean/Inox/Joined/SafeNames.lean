/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsm
import all Inox.Semantics

@[expose] public section

/-!
# The functions that assume nothing, whatever the interpretations are

`safeNames P` computes the functions and constructors of `P` whose evaluation comes to no
`PropAssume`, as `safeFns` does, but where no uninterpreted function is safe: the names don't depend
on the interpretations of the program (`safeIn_safeNames`). The rounds stop where they remove no name.
-/

namespace Inox.Semantics

/-- The program without its interpretations. -/
def noInterps : Program → Program
  | .Program fs cs ss _ eq ft => .Program fs cs ss [] eq ft

/-- The names of `L` that are left where `safeStep` removes none, or after `k` rounds. -/
def safeStop (P : Program) : Nat → SafeL → SafeL
  | 0, L => L
  | k + 1, L =>
    let L' := safeStep P L
    if L'.fn.length == L.fn.length && L'.ct.length == L.ct.length then L else safeStop P k L'

/-- The functions and constructors whose evaluation comes to no `PropAssume` and calls no
uninterpreted function, computed from all names, and checked. -/
def safeNames (P : Program) : Safe :=
  let N := progNames P
  let L : SafeL := { safeStop (noInterps P) (N.fn.length + N.ct.length + 1) ⟨N.fn, [], N.ct⟩ with it := [] }
  if safeOk L.toSafe (noInterps P) then L.toSafe else ⟨fun _ => false, fun _ => false, fun _ => false⟩

theorem safeNames_it (P : Program) (f : Id) : (safeNames P).it f = false := by
  unfold safeNames
  simp only
  split <;> simp [SafeL.toSafe]

/-- `safeNames P` is safe in `P`. -/
theorem safeIn_safeNames (P : Program) : SafeIn (safeNames P) P := by
  have h : safeOk (safeNames P) (noInterps P) = true := by
    unfold safeNames
    simp only
    split
    · assumption
    · exact safeOk_nil _
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  unfold SafeIn
  simp only [noInterps, safeOk, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, List.all_eq_true.mpr fun i _ => ?_⟩, h.2⟩
  obtain ⟨⟩ := i
  simp only [safeNames_it, Bool.not_false, Bool.true_or]

end Inox.Semantics
