/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Decide
import all Inox.Semantics

@[expose] public section

/-!
# The sorts whose values are compared, computed

`cmpSorts P` are the sorts of a program whose values hold no function (`SortsCmp`), found in rounds that
remove the sorts whose fields may hold some. They depend only on the constructors and the sorts of the
program (`cmpSorts_congr`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The fields of the constructor `c` hold no function, by the sorts of `E`, in `n` rounds of
removing the sorts whose fields may hold some. With `b`, those of representations of quotients
count too. -/
def cmpRound (P : Program) (E : Id → Bool) (b : Bool) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter fun s => allCtors P s fun c => (!b && (sort_equality P c).isSome) ||
      match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ _ fs) =>
        cmpA (fun b' s => if b' then (if b then S.contains s else E s) else S.contains s) b
          (param_types fs)
      | _ => true
    if S'.length == S.length then S else cmpRound P E b n S'

/-- The names of the sorts of a program. -/
def sortNames (P : Program) : List Id := (sorts P).map fun | .Sort s _ _ _ => s

/-- The sorts of a program whose values hold no function, in representations of quotients either
(`true`), or but for these (`false`). -/
def cmpDecls (P : Program) : Decls :=
  let S := sortNames P
  let S1 := cmpRound P (fun _ => false) true (S.length + 1) S
  { cmp := cmpRound P S1.contains false (S.length + 1) S, cmpS := S1, sigs := [], claws := []
    cons := [], ints := [], reps := [], data := [], ans := [] }

/-- The sorts of a program whose values are compared (`SortsCmp`), as `cmpDecls` computes them. -/
def cmpSorts (P : Program) : Bool → Id → Bool := (cmpDecls P).E

/-- `cmpSorts` depend only on the constructors and the sorts of the program. -/
theorem cmpSorts_congr {P P' : Program} (hc : ctors P = ctors P') (hs : sorts P = sorts P') :
    cmpSorts P = cmpSorts P' := by
  have h1 : allCtors P = allCtors P' := by
    cases P; cases P'
    simp only [ctors, sorts] at hc hs
    subst hc hs; rfl
  have h2 : sort_equality P = sort_equality P' := by
    cases P; cases P'
    simp only [ctors, sorts] at hc hs
    subst hc hs; rfl
  have h : ∀ E b n S, cmpRound P E b n S = cmpRound P' E b n S := by
    intro E b n
    induction n with
    | zero => intro S; rfl
    | succ n ih => intro S; simp only [cmpRound, h1, h2, hc, ih]
  simp only [cmpSorts, cmpDecls, sortNames, hs, h]

end Inox.Quotient
