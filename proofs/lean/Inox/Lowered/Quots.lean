/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section


/-!
# The functions that the quotients of the input are lowered to

`Quots` lists them, and gives the fields of a signature (`LSig`) that the lowering of quotients
reads. `Inox.Lowered.quotSig_of` checks that these are of the quotients of the input.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The functions that the quotients of the input are lowered to. -/
structure Quots where
  /-- each constructor of a quotient at type arguments, with its class function -/
  abs : List (Id × List Ty × Id) := []
  /-- each function that reads the representation of the values of an instance, with the field that
  it is lowered to and its kind -/
  reads : List (Id × Id × Id × LK) := []
  /-- each field of a quotient whose selections read the representation of the values of an
  instance, with the field that it is lowered to and its kind -/
  selReads : List (Id × Id × Id × LK) := []
  /-- the fields of the quotients -/
  sels : List Id := []
  /-- the functions that read representations, whose calls aren't inlined -/
  readFns : List Id := []
  /-- the functions of the query whose calls have the values that the calls of the input have, rather than
  those of their bodies (`ansGraph`) -/
  ans : List Id := []
  /-- the functions that the typings of the query state of the parts of a variable that are of a datatype,
  as the invariants of the input that hold there: the function, the variable and the datatype -/
  invs : List (Id × Id × Id) := []
  /-- the constructors whose class functions get stuck where the invariant of the sort fails (`LSig.partInv`) -/
  part : List Id := []

/-- The class function of the constructor `c` at `tps`, which no other entry has. -/
def Quots.absAt (Q : Quots) (c : Id) (tps : List Ty) : Option Id :=
  match Q.abs.find? fun e => e.1 == c && tysEqB e.2.1 tps with
  | some (_, _, g) => match Q.abs.find? (·.2.2 == g) with
    | some (c', tps', _) => if c' == c && tysEqB tps' tps then some g else none
    | none => none
  | none => none

theorem Quots.absAt_find {Q : Quots} {c g : Id} {tps : List Ty} (h : Q.absAt c tps = some g) :
    Q.abs.find? (·.2.2 == g) = some (c, tps, g) := by
  unfold absAt at h
  split at h
  · next g0 _ =>
    split at h
    · next c' tps' g' hf =>
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ht⟩ := hc
        have hg : g' = g := by simpa using List.find?_some hf
        rw [hf, tysEqB_eq ht, hg]
      · cases h
    · cases h
  · cases h

/-- The class function of `c` at `tps`, with the instance and the kind of the representation that
`kinds` gives. -/
def Quots.absf (Q : Quots) (kinds : Id → List Ty → Option (Id × List LK)) (c : Id) (tps : List Ty) :
    Option (Id × Id × LK) :=
  match kinds c tps with
  | some (s, [k]) => (Q.absAt c tps).map fun g => (g, s, k)
  | _ => none

/-- The field that `f` is lowered to at the instance `s`, with its kind. -/
def Quots.readAt (Q : Quots) (f s : Id) : Option (Id × LK) :=
  (Q.reads.find? fun e => e.1 == f && e.2.1 == s).map (·.2.2)

theorem Quots.readAt_mem {Q : Quots} {f s f' : Id} {k : LK} (h : Q.readAt f s = some (f', k)) :
    (f, s, f', k) ∈ Q.reads := by
  obtain ⟨⟨f0, s0, f1, k1⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  have := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact List.mem_of_find?_eq_some hf

/-- The field that the selection of the field `f` is lowered to at the instance `s`, with its kind. -/
def Quots.selReadAt (Q : Quots) (f s : Id) : Option (Id × LK) :=
  (Q.selReads.find? fun e => e.1 == f && e.2.1 == s).map (·.2.2)

theorem Quots.selReadAt_mem {Q : Quots} {f s f' : Id} {k : LK} (h : Q.selReadAt f s = some (f', k)) :
    (f, s, f', k) ∈ Q.selReads := by
  obtain ⟨⟨f0, s0, f1, k1⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  have := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact List.mem_of_find?_eq_some hf

/-- The fields of `S` that the lowering of quotients reads are those of `Q`, for the program `Ps`
of the input. -/
structure ReadsQuots (Ps : Program) (S : LSig) (Q : Quots) : Prop where
  hasQuots : S.hasQuots = true
  quots : ∀ c, S.quots c = (sort_equality Ps c).isSome
  quotf : ∀ f, S.quotf f = Q.sels.contains f
  absf : ∀ c tps, S.absf c tps = Q.absf S.kinds c tps
  reads : ∀ f s, S.reads f s = Q.readAt f s
  selReads : ∀ f s, S.selReads f s = Q.selReadAt f s

end Inox.Lowered
