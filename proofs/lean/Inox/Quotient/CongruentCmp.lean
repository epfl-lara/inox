/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.CongruentArgs
import all Inox.Semantics

@[expose] public section

/-!
# The congruence of function values at types of compared values

The congruence that the solver assumes of the function values of an input with quotients
(`CongruentArgsAt`) relates the values of datatypes that hold functions field by field (`FieldRel`).
Before it did, it only spoke of types of values that the program compares, of functions of these, and of
tuples of such results: `cmpArgC` and `cmpResC`, with the relations `ArgRelC` and `ResRelC`, as they
were. At these types it is the same (`congruentT_iff_cmp`), so that what is assumed of an input whose
function values are only of such types is the same (`congruentArgsAt_of_cmp`).
-/

namespace Inox.Quotient
open Inox.Semantics

section
variable (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)

mutual
/-- `ArgRel` as it was, without the fields of datatypes. -/
def ArgRelC : Ty → Value → Value → Prop
  | .FunctionType ts u, a, b => a = b ∧ ∀ vs vs' : List Value, ArgsRelC ts vs vs' →
      ∀ n v, fapply noGraph O P n a vs = .Ok v → ∃ m w, fapply noGraph O P m a vs' = .Ok w ∧
        ResRelC u v w
  | t, a, b => Alike O P (fieldShapes P) Rep (shapeT t) a b
/-- `ArgsRel` as it was. -/
def ArgsRelC : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | t :: ts, a :: vs, b :: vs' => ArgRelC t a b ∧ ArgsRelC ts vs vs'
  | _, _, _ => False
/-- `ResRel` as it was. -/
def ResRelC : Ty → Value → Value → Prop
  | .FunctionType ts u, a, b =>
      (∀ vs vs' : List Value, ArgsRelC ts vs vs' →
        ∀ n v, fapply noGraph O P n a vs = .Ok v → ∃ m w, fapply noGraph O P m a vs' = .Ok w ∧
          ResRelC u v w) ∧
      ∀ vs vs' : List Value, ArgsRelC ts vs vs' →
        ∀ n v, fapply noGraph O P n b vs = .Ok v → ∃ m w, fapply noGraph O P m b vs' = .Ok w ∧
          ResRelC u v w
  | .TupleType ts, .TupleV xs, .TupleV ys =>
      if fnFreeA ts then Alike O P (fieldShapes P) Rep (shapeT (.TupleType ts)) (.TupleV xs) (.TupleV ys)
      else ResRelsC ts xs ys
  | t, a, b => Alike O P (fieldShapes P) Rep (shapeT t) a b
/-- `ResRels` as it was. -/
def ResRelsC : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | t :: ts, a :: xs, b :: ys => ResRelC t a b ∧ ResRelsC ts xs ys
  | _, _, _ => False
end

/-- `CongruentT` as it was. -/
def CongruentTC (ts : List Ty) (u : Ty) (f : Value) : Prop :=
  ∀ vs vs' : List Value, ArgsRelC O P Rep ts vs vs' →
    ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
      ResRelC O P Rep u v w

end

mutual
/-- `cmpArg` as it was: datatypes only where the program compares their values. -/
def cmpArgC (E : Bool → Id → Bool) : Ty → Bool
  | .FunctionType ts u => cmpArgsC E ts && cmpT E false u
  | t => cmpT E false t
/-- `cmpArgs` as it was. -/
def cmpArgsC (E : Bool → Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpArgC E t && cmpArgsC E ts
end

mutual
/-- `cmpRes` as it was. -/
def cmpResC (E : Bool → Id → Bool) : Ty → Bool
  | .FunctionType ts u => cmpArgsC E ts && cmpResC E u
  | .TupleType ts => cmpRessC E ts
  | t => cmpT E false t
/-- `cmpRess` as it was. -/
def cmpRessC (E : Bool → Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpResC E t && cmpRessC E ts
end

/-- `CongruentArgsAt` as it was. -/
def CongruentArgsAtC (E : Bool → Id → Bool) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  ∀ T ts u, erase T = .FunctionType ts u → admitted O P T v = true →
    cmpArgsC E ts = true ∧ cmpResC E u = true ∧ CongruentTC O P Rep ts u v

variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

theorem cmpRes_of_cmpT_C {E : Bool → Id → Bool} {t : Ty} (h : cmpT E false t = true) : cmpResC E t = true := by
  cases t
  case TupleType ts =>
    simp only [cmpT] at h
    simp only [cmpResC]
    exact go h
  all_goals first | (simp [cmpT] at h; done) | simpa only [cmpResC] using h
where go : ∀ {ts : List Ty}, cmpA E false ts = true → cmpRessC E ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    simp only [cmpRessC, cmpRes_of_cmpT_C h.1, go h.2, Bool.and_self]

mutual
/-- The types of `cmpResC` without functions at the level of their tuples have datatypes that the program
compares only. -/
theorem adtCmp_of_resC : ∀ {t : Ty}, cmpResC (cmpSorts P) t = true → fnFreeT t = true → AdtCmp P t
  | .TupleType ts, h, hf => by
    simp only [cmpResC] at h
    simp only [fnFreeT] at hf
    exact adtCmps_of_resC h hf
  | .FunctionType _ _, _, hf | .PiType _ _, _, hf => by simp [fnFreeT] at hf
  | .ADTType _ _, h, _ => by simp only [cmpResC] at h; exact h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ | .SetType _, _, _ | .BagType _, _, _ | .MapType _ _, _, _
  | .RefinementType _ _ _, _, _ | .SigmaType _ _, _, _ | .PropType, _, _ => rfl
/-- `adtCmp_of_resC` of each type. -/
theorem adtCmps_of_resC : ∀ {ts : List Ty}, cmpRessC (cmpSorts P) ts = true → fnFreeA ts = true →
    adtsCmpA P ts = true
  | [], _, _ => rfl
  | _ :: _, h, hf => by
    simp only [cmpRessC, Bool.and_eq_true] at h
    simp only [fnFreeA, Bool.and_eq_true] at hf
    simp only [adtsCmpA, show adtsCmpT P _ = true from adtCmp_of_resC h.1 hf.1, adtCmps_of_resC h.2 hf.2,
      Bool.and_self]
end

mutual
/-- At the types of `cmpArgC`, `ArgRel` is as it was. -/
theorem argRel_iff_cmp : ∀ {t : Ty}, cmpArgC (cmpSorts P) t = true → ∀ {a b : Value},
    ArgRel O P Rep t a b ↔ ArgRelC O P Rep t a b
  | .FunctionType ts u, h, a, b => by
    simp only [cmpArgC, Bool.and_eq_true] at h
    simp only [ArgRel, ArgRelC]
    refine and_congr_right fun _ => ?_
    refine forall_congr' fun vs => forall_congr' fun vs' => ?_
    rw [argsRel_iff_cmp h.1]
    refine imp_congr_right fun _ => forall_congr' fun n => forall_congr' fun v => imp_congr_right fun _ => ?_
    refine exists_congr fun m => exists_congr fun w => and_congr_right fun _ => ?_
    exact resRel_iff_cmp (cmpRes_of_cmpT_C h.2)
  | .ADTType s tps, h, a, b => by
    simp only [cmpArgC] at h
    simp only [ArgRel, ArgRelC, h, ite_true]
  | .TupleType ts, h, a, b => by
    simp only [cmpArgC] at h
    have h1 : fnFreeA ts = true := by simpa only [fnFreeT] using fnFree_of_cmpT h
    simp only [ArgRel, ArgRelC, h1, show adtsCmpA P ts = true from adtCmp_of_cmpT h, Bool.and_self, ite_true]
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .TypeParameter _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .RefinementType _ _ _, _, _, _ | .PropType, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp only [ArgRel, ArgRelC]
/-- `argRel_iff_cmp` position by position. -/
theorem argsRel_iff_cmp : ∀ {ts : List Ty}, cmpArgsC (cmpSorts P) ts = true → ∀ {vs vs' : List Value},
    ArgsRel O P Rep ts vs vs' ↔ ArgsRelC O P Rep ts vs vs'
  | [], _, [], [] => by simp only [ArgsRel, ArgsRelC]
  | [], _, [], _ :: _ | [], _, _ :: _, _ => by simp only [ArgsRel, ArgsRelC]
  | _ :: _, _, [], _ | _ :: _, _, _ :: _, [] => by simp only [ArgsRel, ArgsRelC]
  | t :: ts, h, a :: vs, b :: vs' => by
    simp only [cmpArgsC, Bool.and_eq_true] at h
    simp only [ArgsRel, ArgsRelC]
    exact and_congr (argRel_iff_cmp h.1) (argsRel_iff_cmp h.2)
/-- At the types of `cmpResC`, `ResRel` is as it was. -/
theorem resRel_iff_cmp : ∀ {t : Ty}, cmpResC (cmpSorts P) t = true → ∀ {a b : Value},
    ResRel O P Rep t a b ↔ ResRelC O P Rep t a b
  | .FunctionType ts u, h, a, b => by
    simp only [cmpResC, Bool.and_eq_true] at h
    simp only [ResRel, ResRelC]
    have e : ∀ f : Value, (∀ vs vs' : List Value, ArgsRel O P Rep ts vs vs' →
        ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
          ResRel O P Rep u v w) ↔ (∀ vs vs' : List Value, ArgsRelC O P Rep ts vs vs' →
        ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
          ResRelC O P Rep u v w) := fun f => by
      refine forall_congr' fun vs => forall_congr' fun vs' => ?_
      rw [argsRel_iff_cmp h.1]
      refine imp_congr_right fun _ => forall_congr' fun n => forall_congr' fun v => imp_congr_right fun _ => ?_
      exact exists_congr fun m => exists_congr fun w => and_congr_right fun _ => resRel_iff_cmp h.2
    exact and_congr (e a) (e b)
  | .TupleType ts, h, a, b => by
    simp only [cmpResC] at h
    cases a <;> cases b <;> simp only [ResRel, ResRelC]
    by_cases hf : fnFreeA ts = true
    · simp only [hf, adtCmps_of_resC h hf, Bool.and_self, ite_true]
    · simp only [hf, Bool.false_and, Bool.false_eq_true, ite_false]
      exact resRels_iff_cmp h
  | .ADTType s tps, h, a, b => by
    simp only [cmpResC] at h
    simp only [ResRel, ResRelC, h, ite_true]
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .TypeParameter _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .RefinementType _ _ _, _, _, _ | .PropType, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp only [ResRel, ResRelC]
/-- `resRel_iff_cmp` position by position. -/
theorem resRels_iff_cmp : ∀ {ts : List Ty}, cmpRessC (cmpSorts P) ts = true → ∀ {xs ys : List Value},
    ResRels O P Rep ts xs ys ↔ ResRelsC O P Rep ts xs ys
  | [], _, [], [] => by simp only [ResRels, ResRelsC]
  | [], _, [], _ :: _ | [], _, _ :: _, _ => by simp only [ResRels, ResRelsC]
  | _ :: _, _, [], _ | _ :: _, _, _ :: _, [] => by simp only [ResRels, ResRelsC]
  | t :: ts, h, a :: xs, b :: ys => by
    simp only [cmpRessC, Bool.and_eq_true] at h
    simp only [ResRels, ResRelsC]
    exact and_congr (resRel_iff_cmp h.1) (resRels_iff_cmp h.2)
end

/-- **At the types of `cmpArgsC` and `cmpResC`, `CongruentT` is as it was.** -/
theorem congruentT_iff_cmp {ts : List Ty} {u : Ty} (hts : cmpArgsC (cmpSorts P) ts = true)
    (hu : cmpResC (cmpSorts P) u = true) {f : Value} : CongruentT O P Rep ts u f ↔ CongruentTC O P Rep ts u f := by
  unfold CongruentT CongruentTC
  refine forall_congr' fun vs => forall_congr' fun vs' => ?_
  rw [argsRel_iff_cmp hts]
  refine imp_congr_right fun _ => forall_congr' fun n => forall_congr' fun v => imp_congr_right fun _ => ?_
  exact exists_congr fun m => exists_congr fun w => and_congr_right fun _ => resRel_iff_cmp hu

/-- `GoodArg` as it was. -/
def GoodArgC (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (t : Ty) (a : Value) : Prop :=
  match t with
  | .FunctionType ts u => CongruentTC O P Rep ts u a
  | t => Good O P (fieldShapes P) Rep (shapeT t) a

/-- At the types of `cmpArgC`, `GoodArg` is as it was. -/
theorem goodArg_iff_cmp {t : Ty} (h : cmpArgC (cmpSorts P) t = true) {a : Value} :
    GoodArg O P Rep t a ↔ GoodArgC O P Rep t a := by
  cases t
  case FunctionType ts u =>
    simp only [cmpArgC, Bool.and_eq_true] at h
    exact congruentT_iff_cmp h.1 (cmpRes_of_cmpT_C h.2)
  case ADTType s tps =>
    simp only [cmpArgC] at h
    simp only [GoodArg, GoodArgC, h, ite_true]
  case TupleType ts =>
    simp only [cmpArgC] at h
    have h1 : fnFreeA ts = true := by simpa only [fnFreeT] using fnFree_of_cmpT h
    simp only [GoodArg, GoodArgC, h1, show adtsCmpA P ts = true from adtCmp_of_cmpT h, Bool.and_self, ite_true]
  all_goals exact Iff.rfl

mutual
theorem cmpArg_of_C {E : Bool → Id → Bool} : ∀ {t : Ty}, cmpArgC E t = true → cmpArg E t = true
  | .FunctionType ts u, h => by
    simp only [cmpArgC, Bool.and_eq_true] at h
    simp only [cmpArg, cmpArgs_of_C h.1, h.2, Bool.and_self]
  | .ADTType _ _, _ | .TupleType _, _ => rfl
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simpa only [cmpArg, cmpArgC] using h
theorem cmpArgs_of_C {E : Bool → Id → Bool} : ∀ {ts : List Ty}, cmpArgsC E ts = true → cmpArgs E ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [cmpArgsC, Bool.and_eq_true] at h
    simp only [cmpArgs, cmpArg_of_C h.1, cmpArgs_of_C h.2, Bool.and_self]
end

mutual
theorem cmpRes_of_C {E : Bool → Id → Bool} : ∀ {t : Ty}, cmpResC E t = true → cmpRes E t = true
  | .FunctionType ts u, h => by
    simp only [cmpResC, Bool.and_eq_true] at h
    simp only [cmpRes, cmpArgs_of_C h.1, cmpRes_of_C h.2, Bool.and_self]
  | .TupleType ts, h => by
    simp only [cmpResC] at h
    simp only [cmpRes]
    exact cmpRess_of_C h
  | .ADTType _ _, _ => rfl
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simpa only [cmpRes, cmpResC] using h
theorem cmpRess_of_C {E : Bool → Id → Bool} : ∀ {ts : List Ty}, cmpRessC E ts = true → cmpRess E ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [cmpRessC, Bool.and_eq_true] at h
    simp only [cmpRess, cmpRes_of_C h.1, cmpRess_of_C h.2, Bool.and_self]
end

/-- **What the solver assumed of a function value before, it assumes now**: where it was congruent at
each type that it is admitted at, of `cmpArgsC` and `cmpResC`, it is congruent at these types as
`CongruentArgsAt` says. -/
theorem congruentArgsAt_of_cmp {v : Value} (h : CongruentArgsAtC (cmpSorts P) O P Rep v) :
    CongruentArgsAt (cmpSorts P) O P Rep v := fun T ts u hT ha => by
  obtain ⟨h1, h2, h3⟩ := h T ts u hT ha
  exact ⟨cmpArgs_of_C h1, cmpRes_of_C h2, (congruentT_iff_cmp h1 h2).2 h3⟩

/-- **And conversely**, at the types that it is admitted at, where they are all of `cmpArgsC` and
`cmpResC`: what the solver assumes now of such a function value is what it assumed before. -/
theorem congruentArgsAt_iff_cmp {v : Value}
    (hT : ∀ T ts u, erase T = .FunctionType ts u → admitted O P T v = true →
      cmpArgsC (cmpSorts P) ts = true ∧ cmpResC (cmpSorts P) u = true) :
    CongruentArgsAt (cmpSorts P) O P Rep v ↔ CongruentArgsAtC (cmpSorts P) O P Rep v :=
  ⟨fun h T ts u he ha => by
    obtain ⟨h1, h2⟩ := hT T ts u he ha
    exact ⟨h1, h2, (congruentT_iff_cmp h1 h2).1 (h T ts u he ha).2.2⟩, congruentArgsAt_of_cmp⟩

end Inox.Quotient
