/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PropCodes
public import Inox.Joined.ExtIn
public import Inox.Joined.WitFns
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
# The kinds of function values compared by their classes

The link lowers the function values whose extensional equalities it compares to the values of
their codes in the query: the codes of their classes at the erasure of the type of their
dispatcher (`chainCodeT`). Where the program compares functions by their values, function values
of such kinds are extensionally equal exactly when their codes are (`relK_eq`, `relK_code_eq`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program} [ByResults]

/-- The integer `j` stands for the function value `v` at the erased type `T`: it is the code of its
class there, or the code of no function value of the type, where `v` is of the class of the one of
`q`: the query quantifies over the integers of the types that `q` has one for. -/
def Stands (O : Oracle) (P : Program) (q : Ty → Option Value) (T : Ty) (v : Value) (j : Int) : Prop :=
  chainCodeT O P T v = j ∨ (∀ w, CVal O P T w → chainCodeT O P T w ≠ j) ∧
    ∃ d, q T = some d ∧ chainCodeT O P T v = chainCodeT O P T d

theorem Stands.of_none {q : Ty → Option Value} {T : Ty} {v : Value} {j : Int}
    (h : Stands O P q T v j) (hq : q T = none) : chainCodeT O P T v = j := by
  rcases h with h | ⟨-, d, hd, -⟩
  · exact h
  · rw [hq] at hd; cases hd

/-- Values of a type that one integer stands for are of one class. -/
theorem Stands.code_eq {q : Ty → Option Value} {T : Ty} {v w : Value} {j : Int}
    (hv : Stands O P q T v j) (hw : Stands O P q T w j) (tv : CVal O P T v) (tw : CVal O P T w) :
    chainCodeT O P T v = chainCodeT O P T w := by
  rcases hv with hv | ⟨nv, d, hd, hv⟩ <;> rcases hw with hw | ⟨nw, d', hd', hw⟩
  · exact hv.trans hw.symm
  · exact absurd hv (nw v tv)
  · exact absurd hw (nv w tw)
  · rw [hd] at hd'; cases hd'; exact hv.trans hw.symm

/-- How the link relates the function values of the variables whose extensional equalities it
lowers to their values in the query: the value of the kind of an integer that stands for them
(`Stands`) at the erasure of the type `Tk k` of the kind, a type of functions
whose values are compared by their results (`ResultTy`), and at which they are values that the classes speak
of (`CVal`). At the types of `ExtT`,
extensional equality is the equality of classes, and that of codes where `q` has no value (`noQ`). -/
def RelK (O : Oracle) (P : Program) (Tk : LK → Ty) (q : Ty → Option Value) (k : LK) (v v' : Value) :
    Prop :=
  (∃ j, v' = kindVal k j ∧ Stands O P q (erase (Tk k)) v j) ∧ (∃ ps b e, v = .ClosureV ps b e) ∧
    ResultTy P (erase (Tk k)) ∧ CVal O P (erase (Tk k)) v

/-- Only codes stand for function values. -/
def noQ : Ty → Option Value := fun _ => none

theorem relK_code {Tk : LK → Ty} {q : Ty → Option Value} {k : LK} {v v' : Value}
    (h : RelK O P Tk q k v v') (hq : q (erase (Tk k)) = none) :
    v' = kindVal k (chainCodeT O P (erase (Tk k)) v) := by
  obtain ⟨⟨j, rfl, hj⟩, -⟩ := h
  rw [hj.of_none hq]

theorem relK_strict {Tk : LK → Ty} {q : Ty → Option Value} {k : LK} {v v' : Value}
    (h : RelK O P Tk q k v v') (hv : v' = kindVal k (chainCodeT O P (erase (Tk k)) v)) :
    RelK O P Tk noQ k v v' := ⟨⟨_, hv, .inl rfl⟩, h.2⟩

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P)
include hO hTW hEC hE

theorem relK_eq [KeepsAdmitted O P] {Tk : LK → Ty} {q q' : Ty → Option Value} {k : LK}
    {v w v' w' : Value} (hT : ExtTo O P (erase (Tk k)))
    (hv : RelK O P Tk q k v v') (hw : RelK O P Tk q' k w w') (hq : q (erase (Tk k)) = none)
    (hq' : q' (erase (Tk k)) = none) (h : O.ext_equal P v w = true) : v' = w' := by
  rw [relK_code hv hq, relK_code hw hq',
    chainCodeT_eq (csame_of_ext hO hTW hEC hE hT hv.2.2.2 hw.2.2.2 h)]

/-- Function values related by `RelK` at kinds of one type to the values of one integer are
extensionally equal. -/
theorem relK_ext_of_code [KeepsAdmitted O P] {Tk : LK → Ty} {q : Ty → Option Value} {k k' : LK}
    {v w : Value} {j : Int} (hT : ExtIn O P (erase (Tk k))) (tv : CVal O P (erase (Tk k)) v)
    (tw : CVal O P (erase (Tk k')) w) (hk : Tk k = Tk k')
    (hv : Stands O P q (erase (Tk k)) v j) (hw : Stands O P q (erase (Tk k')) w j) :
    O.ext_equal P v w = true := by
  rw [← hk] at tw hw
  exact ext_of_csame hO hTW hEC hE hT (chainCodeT_inv hO.toSoundRest (erase_erase _) (erase_erase _)
    (erase_erase _) (hv.code_eq hw tv tw) tv.selfT tw.selfT)

/-- Function values related by `RelK` at a common code kind are extensionally equal exactly when
their lowered integer codes are equal. -/
theorem relK_code_eq [KeepsAdmitted O P] {Tk : LK → Ty} {q : Ty → Option Value} {g : Id}
    {v w : Value} {i j : Int} (hT : ExtT O P (erase (Tk (.code g))))
    (hv : RelK O P Tk q (.code g) v (.IntV i)) (hw : RelK O P Tk q (.code g) w (.IntV j))
    (hq : q (erase (Tk (.code g))) = none) : O.ext_equal P v w = true ↔ i = j := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := relK_eq hO hTW hEC hE hT.extTo hv hw hq hq h
    simpa using this
  · obtain ⟨⟨_, hi, si⟩, -, -, tv⟩ := hv
    obtain ⟨⟨_, hj, sj⟩, -, -, tw⟩ := hw
    simp only [kindVal, Value.IntV.injEq] at hi hj
    subst hi hj h
    exact relK_ext_of_code hO hTW hEC hE hT.extIn tv tw rfl si sj

end

/-- A function value related by `RelK` at a code kind is a closure whose lowered value is an
integer code. -/
theorem relK_code_closure {Tk : LK → Ty} {q : Ty → Option Value} {g : Id} {v v' : Value}
    (hv : RelK O P Tk q (.code g) v v') :
    (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ j : Int, v' = .IntV j := by
  obtain ⟨⟨_, rfl, -⟩, hc, -⟩ := hv
  exact ⟨hc, _, rfl⟩

/-- A function value at the type of the dispatcher of a kind, a type of `ResultTy`, is related by
`RelK` to the value of the kind of its code. -/
theorem relK_of_funPlain {R : Inox.Joined.InputRead} {L : Link} {k : LK} {T : Ty} {v : Value}
    (hk : kindTy R L k = T) (hT : ResultTy R.program (erase T)) (h : FunPlain O R T v)
    (hv : CVal O R.program (erase T) v)
    {q : Ty → Option Value} : RelK O R.program (kindTy R L) q k v
      (kindVal k (chainCodeT O R.program (erase (kindTy R L k)) v)) := by
  subst hk
  exact ⟨⟨_, rfl, .inl rfl⟩, funPlain_closure h, hT, hv⟩


end Inox.Joined
