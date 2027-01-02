/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Congruent
public import Inox.Quotient.CmpSorts
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Congruent functions that take functions

`CongruentFn` says of a function value that equal arguments have equal results, where the arguments
are values that the program compares. Function values aren't compared, so it says nothing of a function
that takes functions. The lowering gives such a function the code of a function value, and one code
stands for one function value up to its class. `CongruentT` therefore asks for equal results where the
arguments that are functions are the same, and congruent themselves, and the other arguments are equal.
It is `CongruentFn` for functions that take none and whose results hold none (`congruentT_iff`).

Results that hold functions, as those of curried functions or tuples of functions, are compared by
`ResRel`: a function value in a result is congruent itself, and the other parts are equal values of
their shapes. Function values aren't compared, so `ResRel` asks of two function values only that both be
congruent, and leaves which function value it is to the classes of the codes.

Datatypes that hold functions in their fields, which the program doesn't compare (`cmpT`), are related
field by field (`FieldRel`): as arguments, by the same constructor with the same congruent function
values in the fields of functions, and equal values of the shapes of the other fields; as results, with
congruent function values there. The fields of functions take and give values that the program compares,
and datatypes nest. At the types of values that the program compares and of functions of these, the
relations are as before (`congruentT_iff_cmp`).

`assumption_of_check_answeredArgs` derives the assumption on quotients where the solver also answers such
functions by their results.
-/

namespace Inox.Quotient
open Inox.Semantics

mutual
/-- The type holds no function value at the level of its tuples: it is no type of functions, nor a
tuple type with a component that is. -/
def fnFreeT : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => false
  | .TupleType ts => fnFreeA ts
  | _ => true
/-- `fnFreeT` of each type. -/
def fnFreeA : List Ty → Bool
  | [] => true
  | t :: ts => fnFreeT t && fnFreeA ts
end

mutual
/-- The datatypes of the type, at the level of its tuples, are ones that the program compares. -/
def adtsCmpT (P : Program) : Ty → Bool
  | .ADTType s tps => cmpT (cmpSorts P) false (.ADTType s tps)
  | .TupleType ts => adtsCmpA P ts
  | _ => true
/-- `adtsCmpT` of each type. -/
def adtsCmpA (P : Program) : List Ty → Bool
  | [] => true
  | t :: ts => adtsCmpT P t && adtsCmpA P ts
end

section
variable (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)

mutual
/-- Two values of the erased type `t`, related field by field where `t` is a datatype or a tuple type that the program
doesn't compare: equal values of the shapes of the fields of types that the program compares, `Fn ts u`
of the fields of functions from such types `ts` to such a type `u`, and the same constructor, with
fields related so, of the fields of such datatypes. -/
inductive FieldRel (Fn : List Ty → Ty → Value → Value → Prop) : Ty → Value → Value → Prop
  | cmp {t : Ty} {a b : Value} : cmpT (cmpSorts P) false t = true →
      Alike O P (fieldShapes P) Rep (shapeT t) a b → FieldRel Fn t a b
  | fn {ts : List Ty} {u : Ty} {a b : Value} : cmpA (cmpSorts P) false ts = true →
      cmpT (cmpSorts P) false u = true → Fn ts u a b → FieldRel Fn (.FunctionType ts u) a b
  | data {s c : Id} {tps fts : List Ty} {xs ys : List Value} :
      cmpT (cmpSorts P) false (.ADTType s tps) = false → ctorSort P c = some s →
      sort_equality P c = none → fieldTys P c tps = some fts → FieldRels Fn fts xs ys →
      FieldRel Fn (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys)
  | tuple {ts : List Ty} {xs ys : List Value} : (fnFreeA ts && adtsCmpA P ts) = false → FieldRels Fn ts xs ys →
      FieldRel Fn (.TupleType ts) (.TupleV xs) (.TupleV ys)
/-- `FieldRel` position by position. -/
inductive FieldRels (Fn : List Ty → Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | nil : FieldRels Fn [] [] []
  | cons {t : Ty} {ts : List Ty} {a b : Value} {xs ys : List Value} : FieldRel Fn t a b →
      FieldRels Fn ts xs ys → FieldRels Fn (t :: ts) (a :: xs) (b :: ys)
end

/-- Two function values in the fields of arguments: the same congruent one. -/
def ArgFn (ts : List Ty) (u : Ty) (a b : Value) : Prop :=
  a = b ∧ CongruentFn O P Rep (shapeA ts) (shapeT u) a

/-- Two function values in the fields of results: congruent ones. -/
def ResFn (ts : List Ty) (u : Ty) (a b : Value) : Prop :=
  CongruentFn O P Rep (shapeA ts) (shapeT u) a ∧ CongruentFn O P Rep (shapeA ts) (shapeT u) b

mutual
/-- Two arguments of the erased type: the same congruent function value, values of a datatype or a tuple type that
holds functions related field by field (`FieldRel`), or equal values of the shape of the type. -/
def ArgRel : Ty → Value → Value → Prop
  | .FunctionType ts u, a, b => a = b ∧ ∀ vs vs' : List Value, ArgsRel ts vs vs' →
      ∀ n v, fapply noGraph O P n a vs = .Ok v → ∃ m w, fapply noGraph O P m a vs' = .Ok w ∧
        ResRel u v w
  | .ADTType s tps, a, b => if cmpT (cmpSorts P) false (.ADTType s tps) = true then
      Alike O P (fieldShapes P) Rep (shapeT (.ADTType s tps)) a b
    else FieldRel O P Rep (ArgFn O P Rep) (.ADTType s tps) a b
  | .TupleType ts, a, b => if fnFreeA ts && adtsCmpA P ts then
      Alike O P (fieldShapes P) Rep (shapeT (.TupleType ts)) a b
    else FieldRel O P Rep (ArgFn O P Rep) (.TupleType ts) a b
  | t, a, b => Alike O P (fieldShapes P) Rep (shapeT t) a b
/-- `ArgRel` position by position. -/
def ArgsRel : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | t :: ts, a :: vs, b :: vs' => ArgRel t a b ∧ ArgsRel ts vs vs'
  | _, _, _ => False
/-- Two results of the erased type: congruent function values, where it is one of functions, tuples of
such results, where it is one of tuples that hold functions, and otherwise equal values of the shape of
the type. -/
def ResRel : Ty → Value → Value → Prop
  | .FunctionType ts u, a, b =>
      (∀ vs vs' : List Value, ArgsRel ts vs vs' →
        ∀ n v, fapply noGraph O P n a vs = .Ok v → ∃ m w, fapply noGraph O P m a vs' = .Ok w ∧
          ResRel u v w) ∧
      ∀ vs vs' : List Value, ArgsRel ts vs vs' →
        ∀ n v, fapply noGraph O P n b vs = .Ok v → ∃ m w, fapply noGraph O P m b vs' = .Ok w ∧
          ResRel u v w
  | .TupleType ts, .TupleV xs, .TupleV ys =>
      if fnFreeA ts && adtsCmpA P ts then
        Alike O P (fieldShapes P) Rep (shapeT (.TupleType ts)) (.TupleV xs) (.TupleV ys)
      else ResRels ts xs ys
  | .ADTType s tps, a, b => if cmpT (cmpSorts P) false (.ADTType s tps) = true then
      Alike O P (fieldShapes P) Rep (shapeT (.ADTType s tps)) a b
    else FieldRel O P Rep (ResFn O P Rep) (.ADTType s tps) a b
  | t, a, b => Alike O P (fieldShapes P) Rep (shapeT t) a b
/-- `ResRel` position by position. -/
def ResRels : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | t :: ts, a :: xs, b :: ys => ResRel t a b ∧ ResRels ts xs ys
  | _, _, _ => False
end

/-- The function value `f` has results of the type `u`, related by `ResRel`, on arguments of the types `ts`
that `ArgsRel` relates. -/
def CongruentT (ts : List Ty) (u : Ty) (f : Value) : Prop :=
  ∀ vs vs' : List Value, ArgsRel O P Rep ts vs vs' →
    ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
      ResRel O P Rep u v w

end

/-- The type is not one of functions. -/
def dataT : Ty → Bool
  | .FunctionType _ _ => false
  | _ => true

variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

theorem shapeA_eq_map : ∀ ts : List Ty, shapeA ts = ts.map shapeT
  | [] => rfl
  | t :: ts => by rw [shapeA, shapeA_eq_map ts]; rfl

theorem argRel_fn {ts : List Ty} {u : Ty} {a b : Value} :
    ArgRel O P Rep (.FunctionType ts u) a b ↔ a = b ∧ CongruentT O P Rep ts u a := by
  rw [ArgRel]; rfl

/-- The datatypes of the type, at the level of its tuples, are ones that the program compares
(`adtsCmpT`). -/
def AdtCmp (P : Program) (t : Ty) : Prop := adtsCmpT P t = true

mutual
theorem adtCmp_of_cmpT : ∀ {t : Ty}, cmpT (cmpSorts P) false t = true → AdtCmp P t
  | .TupleType ts, h => by
    simp only [cmpT] at h
    show adtsCmpA P ts = true
    exact adtsCmpA_of_cmpA h
  | .ADTType _ _, h => h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .RefinementType _ _ _, _ | .SigmaType _ _, _ | .PropType, _
  | .FunctionType _ _, _ | .PiType _ _, _ => rfl
theorem adtsCmpA_of_cmpA : ∀ {ts : List Ty}, cmpA (cmpSorts P) false ts = true → adtsCmpA P ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    simp only [adtsCmpA, show adtsCmpT P _ = true from adtCmp_of_cmpT h.1, adtsCmpA_of_cmpA h.2,
      Bool.and_self]
end

theorem adtCmp_int : AdtCmp P .IntegerType := rfl

theorem adtCmp_bool : AdtCmp P .BooleanType := rfl

theorem argRel_data {t : Ty} (h : fnFreeT t = true) (hc : AdtCmp P t) {a b : Value} :
    ArgRel O P Rep t a b ↔ Alike O P (fieldShapes P) Rep (shapeT t) a b := by
  cases t
  case TupleType ts =>
    simp only [fnFreeT] at h
    simp only [ArgRel, h, show adtsCmpA P ts = true from hc, Bool.and_self, ite_true]
  case ADTType s tps => simp only [ArgRel, show cmpT (cmpSorts P) false (.ADTType s tps) = true from hc, ite_true]
  all_goals first | (simp [fnFreeT] at h; done) | simp only [ArgRel]

theorem resRel_fn {ts : List Ty} {u : Ty} {a b : Value} :
    ResRel O P Rep (.FunctionType ts u) a b ↔ CongruentT O P Rep ts u a ∧ CongruentT O P Rep ts u b := by
  rw [ResRel]; rfl

theorem resRel_data {t : Ty} (h : fnFreeT t = true) (hc : AdtCmp P t) {a b : Value} :
    ResRel O P Rep t a b ↔ Alike O P (fieldShapes P) Rep (shapeT t) a b := by
  cases t
  case TupleType ts =>
    cases a <;> cases b <;> simp only [ResRel]
    simp only [fnFreeT] at h
    have hc' : adtsCmpA P ts = true := hc
    simp [h, hc']
  case ADTType s tps => simp only [ResRel, show cmpT (cmpSorts P) false (.ADTType s tps) = true from hc, ite_true]
  all_goals first | (simp [fnFreeT] at h; done) | simp only [ResRel]

theorem resRels_iff : ∀ {ts : List Ty} {xs ys : List Value}, ResRels O P Rep ts xs ys ↔
    List.Forall₂ (fun p q => p.1 = q.1 ∧ ResRel O P Rep p.1 p.2 q.2) (ts.zip xs) (ts.zip ys) ∧
      xs.length = ts.length ∧ ys.length = ts.length
  | [], [], [] => by simp [ResRels]
  | [], _ :: _, _ => by simp [ResRels]
  | [], [], _ :: _ => by simp [ResRels]
  | _ :: _, [], _ => by simp [ResRels]
  | _ :: _, _ :: _, [] => by simp [ResRels]
  | t :: ts, a :: xs, b :: ys => by
    rw [ResRels, resRels_iff]
    simp only [List.zip_cons_cons, List.forall₂_cons, true_and, List.length_cons, Nat.add_right_cancel_iff]
    tauto

theorem argsRel_iff : ∀ {ts : List Ty} {vs vs' : List Value}, ArgsRel O P Rep ts vs vs' ↔
    vs.length = ts.length ∧ vs'.length = ts.length ∧ ∀ (i : Nat) t a b, ts[i]? = some t →
      vs[i]? = some a → vs'[i]? = some b → ArgRel O P Rep t a b
  | [], [], [] => by simp [ArgsRel]
  | [], _ :: _, _ => by simp [ArgsRel]
  | [], [], _ :: _ => by simp [ArgsRel]
  | _ :: _, [], _ => by simp [ArgsRel]
  | _ :: _, _ :: _, [] => by simp [ArgsRel]
  | t :: ts, a :: vs, b :: vs' => by
    rw [ArgsRel, argsRel_iff]
    constructor
    · rintro ⟨h, h1, h2, h3⟩
      refine ⟨by simp [h1], by simp [h2], fun i t' a' b' e1 e2 e3 => ?_⟩
      cases i with
      | zero => cases e1; cases e2; cases e3; exact h
      | succ i => exact h3 i _ _ _ e1 e2 e3
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3 0 _ _ _ rfl rfl rfl, by simpa using h1, by simpa using h2, fun i t' a' b' e1 e2 e3 =>
        h3 (i + 1) _ _ _ e1 e2 e3⟩

/-- For a function that takes no functions and whose results hold none, `CongruentT` is `CongruentFn`
at the shapes of the types. -/
theorem congruentT_iff {ts : List Ty} (hd : ∀ t ∈ ts, fnFreeT t = true ∧ AdtCmp P t) {u : Ty}
    (hu : fnFreeT u = true) (huc : AdtCmp P u) {f : Value} : CongruentT O P Rep ts u f ↔ CongruentFn O P Rep (shapeA ts) (shapeT u) f := by
  have h : ∀ {vs vs' : List Value}, ArgsRel O P Rep ts vs vs' ↔ vs.length = (shapeA ts).length ∧
      vs'.length = (shapeA ts).length ∧ ∀ (i : Nat) T a b, (shapeA ts)[i]? = some T → vs[i]? = some a →
        vs'[i]? = some b → Alike O P (fieldShapes P) Rep T a b := fun {vs vs'} => by
    rw [argsRel_iff, shapeA_length]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i T a b e1 e2 e3 => ?_,
      fun h i t a b e1 e2 e3 => ?_⟩
    · rw [shapeA_eq_map, List.getElem?_map, Option.map_eq_some_iff] at e1
      obtain ⟨t, e1, rfl⟩ := e1
      exact (argRel_data (hd t (List.mem_of_getElem? e1)).1 (hd t (List.mem_of_getElem? e1)).2).1
        (h i t a b e1 e2 e3)
    · exact (argRel_data (hd t (List.mem_of_getElem? e1)).1 (hd t (List.mem_of_getElem? e1)).2).2 (h i _ a b
        (by rw [shapeA_eq_map, List.getElem?_map, e1]; rfl) e2 e3)
  constructor
  · intro hc vs vs' h1 h2 h3 n v hv
    obtain ⟨m, w, hw, hr⟩ := hc vs vs' (h.2 ⟨h1, h2, h3⟩) n v hv
    exact ⟨m, w, hw, (resRel_data hu huc).1 hr⟩
  · intro hc vs vs' hr n v hv
    obtain ⟨h1, h2, h3⟩ := h.1 hr
    obtain ⟨m, w, hw, hr⟩ := hc vs vs' h1 h2 h3 n v hv
    exact ⟨m, w, hw, (resRel_data hu huc).2 hr⟩

/-- The argument `a` of the erased type `t` is a congruent function value, a value of a datatype or a tuple type that
holds functions whose fields are such arguments (`FieldRel` of `a` and itself), or a value of the shape of
the type. -/
def GoodArg (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (t : Ty) (a : Value) : Prop :=
  match t with
  | .FunctionType ts u => CongruentT O P Rep ts u a
  | .ADTType s tps => if cmpT (cmpSorts P) false (.ADTType s tps) = true then
      Good O P (fieldShapes P) Rep (shapeT (.ADTType s tps)) a
    else FieldRel O P Rep (ArgFn O P Rep) (.ADTType s tps) a a
  | .TupleType ts => if fnFreeA ts && adtsCmpA P ts then Good O P (fieldShapes P) Rep (shapeT (.TupleType ts)) a
    else FieldRel O P Rep (ArgFn O P Rep) (.TupleType ts) a a
  | t => Good O P (fieldShapes P) Rep (shapeT t) a

theorem goodArg_data {t : Ty} (h : fnFreeT t = true) (hc : AdtCmp P t) {a : Value} :
    GoodArg O P Rep t a ↔ Good O P (fieldShapes P) Rep (shapeT t) a := by
  cases t
  case TupleType ts =>
    simp only [fnFreeT] at h
    simp only [GoodArg, h, show adtsCmpA P ts = true from hc, Bool.and_self, ite_true]
  case ADTType s tps => simp only [GoodArg, show cmpT (cmpSorts P) false (.ADTType s tps) = true from hc, ite_true]
  all_goals first | (simp [fnFreeT] at h; done) | rfl

mutual
/-- The type is one of values that the program compares, of functions from such types to a type of
values that the program compares, or of a datatype or a tuple type, whose values `ArgRel` relates field by field where
the program doesn't compare them. -/
def cmpArg (E : Bool → Id → Bool) : Ty → Bool
  | .FunctionType ts u => cmpArgs E ts && cmpT E false u
  | .ADTType _ _ | .TupleType _ => true
  | t => cmpT E false t
/-- `cmpArg` of each type. -/
def cmpArgs (E : Bool → Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpArg E t && cmpArgs E ts
end

theorem dataT_of_cmpT {E : Bool → Id → Bool} {b : Bool} {t : Ty} (h : cmpT E b t = true) : dataT t = true := by
  cases t <;> first | rfl | (simp [cmpT] at h)

theorem cmpArg_of_cmpT {E : Bool → Id → Bool} {t : Ty} (h : cmpT E false t = true) : cmpArg E t = true := by
  cases t <;> first | rfl | exact h | (simp [cmpT] at h)

theorem fnFree_of_cmpT {E : Bool → Id → Bool} {b : Bool} : ∀ {t : Ty}, cmpT E b t = true → fnFreeT t = true
  | .TupleType ts, h => by simp only [cmpT] at h; simp only [fnFreeT]; exact fnFreeA_of_cmpA h
  | .FunctionType _ _, h | .PiType _ _, h => by simp [cmpT] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .ADTType _ _, _ | .RefinementType _ _ _, _ | .SigmaType _ _, _
  | .PropType, _ => rfl
where fnFreeA_of_cmpA : ∀ {ts : List Ty}, cmpA E b ts = true → fnFreeA ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    simp only [fnFreeA, fnFree_of_cmpT h.1, fnFreeA_of_cmpA h.2, Bool.and_self]

theorem cmpArgs_of_cmpA {E : Bool → Id → Bool} : ∀ {ts : List Ty}, cmpA E false ts = true →
    cmpArgs E ts = true ∧ ∀ t ∈ ts, fnFreeT t = true ∧ cmpT E false t = true
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | t :: ts, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := cmpArgs_of_cmpA h.2
    refine ⟨by simp only [cmpArgs, cmpArg_of_cmpT h.1, h1, Bool.and_self], fun t' ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨fnFree_of_cmpT h.1, h.1⟩
    · exact h2 _ ht

mutual
/-- The type is one of results that the congruence compares: of values that the program compares, of
functions from types of `cmpArgs` to such types, or of tuples of these. -/
def cmpRes (E : Bool → Id → Bool) : Ty → Bool
  | .FunctionType ts u => cmpArgs E ts && cmpRes E u
  | .TupleType ts => cmpRess E ts
  | .ADTType _ _ => true
  | t => cmpT E false t
/-- `cmpRes` of each type. -/
def cmpRess (E : Bool → Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpRes E t && cmpRess E ts
end

theorem cmpRes_of_cmpT {E : Bool → Id → Bool} : ∀ {t : Ty}, cmpT E false t = true → cmpRes E t = true
  | .TupleType ts, h => by simp only [cmpT] at h; simp only [cmpRes]; exact cmpRess_of_cmpA h
  | .FunctionType _ _, h => by simp [cmpT] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .RefinementType _ _ _, h | .SigmaType _ _, h
  | .PiType _ _, h | .PropType, h => by simpa only [cmpRes] using h
  | .ADTType _ _, _ => rfl
where cmpRess_of_cmpA : ∀ {ts : List Ty}, cmpA E false ts = true → cmpRess E ts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    simp only [cmpRess, cmpRes_of_cmpT h.1, cmpRess_of_cmpA h.2, Bool.and_self]

/-- The function value `v` is congruent at each type that it is admitted at, and these are of values
that the program compares, take functions of such types too, and give results of `cmpRes`. -/
def CongruentArgsAt (E : Bool → Id → Bool) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  ∀ T ts u, erase T = .FunctionType ts u → admitted O P T v = true →
    cmpArgs E ts = true ∧ cmpRes E u = true ∧ CongruentT O P Rep ts u v

theorem CongruentAt.args {v : Value} (h : CongruentAt (cmpSorts P) O P Rep v) :
    CongruentArgsAt (cmpSorts P) O P Rep v := fun T ts u hT ha => by
  obtain ⟨h1, h2, h3⟩ := h T ts u hT ha
  exact ⟨(cmpArgs_of_cmpA h1).1, cmpRes_of_cmpT h2,
    (congruentT_iff (fun t ht => ⟨((cmpArgs_of_cmpA h1).2 t ht).1,
      adtCmp_of_cmpT ((cmpArgs_of_cmpA h1).2 t ht).2⟩) (fnFree_of_cmpT h2) (adtCmp_of_cmpT h2)).2 h3⟩

/-- The value is a closure that is equivalent to a function value that is congruent at some type, which
may be one of functions that take functions, in a program with quotients. -/
def AnsweredArgsFn (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  HasQuotients P ∧ (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ w, Classes.Same v w ∧
    ((∃ Ss S, CongruentFn O P Rep Ss S w) ∨ ∃ ts u, CongruentT O P Rep ts u w)

/-- `assumption_of_check_answered`, where those that are equivalent to a function value that is congruent
at a type of functions that take functions are answered too. -/
theorem assumption_of_check_answeredArgs {dc : Decls} {P0 : Program} {vars : List (Id × Ty)} {qs : List Expr}
    (hc : dc.check P vars qs = true) (hq : dc.qfn = false) (hO : O.Sound) (hT : O.TypingWF P0)
    (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : (dc.congruent O P Rep (AnsweredArgsFn O P Rep)).Laws P O Rep)
    (hop : dc.opq = false)
    (hU : HasQuotients P → ∀ f θ Ts U i, dc.uint f θ = some (Ts, U) →
      lookup_interpretation (interps P) f θ = .Ok i →
        dc.opq = false ∧ CongruentIn O P Rep (AnsweredArgsFn O P Rep) Ts U (Inox.Joined.interpClo i)) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs (AnsweredArgsFn O P Rep)
      (CongruentAt dc.E O P Rep) := by
  refine assumption_of_check_congruent hc hq hO hT hL hS hE hD ?_ hop (fun _ h => h.2.1) hU ?_ ?_
  · rintro - v w h ⟨hQ, ⟨ps, b, e, rfl⟩, u, h1, h2⟩
    refine ⟨hQ, ?_, u, .trans (.symm (.step h)) h1, h2⟩
    obtain ⟨tys, vars⟩ := e
    unfold equiv_value at h
    cases w <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, _, _, rfl⟩
  · intro hQ; funext v; exact propext ⟨fun h => hQ h.1, False.elim⟩
  · intro hQ T v ts u hT' ha hv
    obtain ⟨h1, h2, h3⟩ := hv T ts u hT' ha
    exact .inl ⟨h1, h2, v, .refl v, .inl rfl, ⟨hQ, closure_of_admitted ha, v, .refl v, .inl ⟨_, _, h3⟩⟩, h3⟩

end Inox.Quotient
