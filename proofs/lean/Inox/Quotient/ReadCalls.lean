/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QaFree
import all Inox.Semantics

@[expose] public section


/-!
# Reading the representations of quotients through read functions

The solver's assumption of a program with quotients (`QuotientAssumption` of
`Inox/Quotient/Contract.lean`) is about the reads of representations through read functions,
functions whose body is the selection of a field of their one parameter (`readFn` of
`Inox/Quotient/Laws.lean`). Inputs often select the field of a representation directly, as in
`(a (rep q))`. `InputRead.readCalls R N` is the input `R` where each selection of a field `sel` that
`N` names, `(sel e)`, is the call `(r e)` of the function `r` that `N` gives it, a new function whose
body is that selection of its parameter (`readDef`): in the bodies of the functions (the invariants
of the sorts and their equalities among them), in the interpretations, in the constraints of the
query, and in the refinements of the types that the input declares (of its variables, of the fields
of its constructors and of the parameters and the results of its functions). The types written
inside expressions, such as the type arguments of a call, are left as they are: evaluation reads
them only through their erasures, which have no refinements.

`readCalls_solution` (`Inox/Quotient/ReadCallsSound.lean`) shows that a solution of `R` is one of
`R.readCalls N` too, for inputs of a first-order fragment.
-/

namespace Inox.Quotient
open Inox.Semantics

/-- The read functions of some fields: each field, with the name of the function that reads it. -/
abbrev ReadNames := List (Id × Id)

mutual
/-- `e` where each selection of a field that `N` names is a call of its read function. -/
def rwE (N : ReadNames) : Expr → Expr
  | .ADTSelector a sel =>
    match N.lookup sel with
    | some r => .FunctionInvocation r [] [rwE N a]
    | none => .ADTSelector (rwE N a) sel
  | .Assume x0 x1 => .Assume (rwE N x0) (rwE N x1)
  | .Variable x0 => .Variable x0
  | .Let x0 x1 x2 => .Let x0 (rwE N x1) (rwE N x2)
  | .Application x0 x1 => .Application (rwE N x0) (rwL N x1)
  | .Lambda x0 x1 => .Lambda x0 (rwE N x1)
  | .Forall x0 x1 => .Forall x0 (rwE N x1)
  | .UninterpretedCall x0 x1 x2 => .UninterpretedCall x0 x1 (rwL N x2)
  | .Error => .Error
  | .FunctionInvocation x0 x1 x2 => .FunctionInvocation x0 x1 (rwL N x2)
  | .IfExpr x0 x1 x2 => .IfExpr (rwE N x0) (rwE N x1) (rwE N x2)
  | .CharLiteral x0 => .CharLiteral x0
  | .BVLiteral x0 x1 x2 => .BVLiteral x0 x1 x2
  | .IntegerLiteral x0 => .IntegerLiteral x0
  | .FractionLiteral x0 x1 => .FractionLiteral x0 x1
  | .FPLiteral x0 x1 x2 => .FPLiteral x0 x1 x2
  | .BooleanLiteral x0 => .BooleanLiteral x0
  | .StringLiteral x0 => .StringLiteral x0
  | .UnitLiteral => .UnitLiteral
  | .RoundNearestTiesToEven => .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => .RoundNearestTiesToAway
  | .RoundTowardPositive => .RoundTowardPositive
  | .RoundTowardNegative => .RoundTowardNegative
  | .RoundTowardZero => .RoundTowardZero
  | .ADT x0 x1 x2 => .ADT x0 x1 (rwL N x2)
  | .IsConstructor x0 x1 => .IsConstructor (rwE N x0) x1
  | .Equals x0 x1 => .Equals (rwE N x0) (rwE N x1)
  | .And x0 => .And (rwL N x0)
  | .Or x0 => .Or (rwL N x0)
  | .Implies x0 x1 => .Implies (rwE N x0) (rwE N x1)
  | .Not x0 => .Not (rwE N x0)
  | .StringConcat x0 x1 => .StringConcat (rwE N x0) (rwE N x1)
  | .SubString x0 x1 x2 => .SubString (rwE N x0) (rwE N x1) (rwE N x2)
  | .StringLength x0 => .StringLength (rwE N x0)
  | .Plus x0 x1 => .Plus (rwE N x0) (rwE N x1)
  | .Minus x0 x1 => .Minus (rwE N x0) (rwE N x1)
  | .UMinus x0 => .UMinus (rwE N x0)
  | .Times x0 x1 => .Times (rwE N x0) (rwE N x1)
  | .Division x0 x1 => .Division (rwE N x0) (rwE N x1)
  | .Remainder x0 x1 => .Remainder (rwE N x0) (rwE N x1)
  | .Modulo x0 x1 => .Modulo (rwE N x0) (rwE N x1)
  | .LessThan x0 x1 => .LessThan (rwE N x0) (rwE N x1)
  | .GreaterThan x0 x1 => .GreaterThan (rwE N x0) (rwE N x1)
  | .LessEquals x0 x1 => .LessEquals (rwE N x0) (rwE N x1)
  | .GreaterEquals x0 x1 => .GreaterEquals (rwE N x0) (rwE N x1)
  | .BVNot x0 => .BVNot (rwE N x0)
  | .BVAnd x0 x1 => .BVAnd (rwE N x0) (rwE N x1)
  | .BVOr x0 x1 => .BVOr (rwE N x0) (rwE N x1)
  | .BVXor x0 x1 => .BVXor (rwE N x0) (rwE N x1)
  | .BVShiftLeft x0 x1 => .BVShiftLeft (rwE N x0) (rwE N x1)
  | .BVAShiftRight x0 x1 => .BVAShiftRight (rwE N x0) (rwE N x1)
  | .BVLShiftRight x0 x1 => .BVLShiftRight (rwE N x0) (rwE N x1)
  | .BVNarrowingCast x0 x1 => .BVNarrowingCast (rwE N x0) x1
  | .BVWideningCast x0 x1 => .BVWideningCast (rwE N x0) x1
  | .BVUnsignedToSigned x0 => .BVUnsignedToSigned (rwE N x0)
  | .BVSignedToUnsigned x0 => .BVSignedToUnsigned (rwE N x0)
  | .BVToInt x0 => .BVToInt (rwE N x0)
  | .IntToBV x0 x1 x2 => .IntToBV x0 x1 (rwE N x2)
  | .FPEquals x0 x1 => .FPEquals (rwE N x0) (rwE N x1)
  | .FPAdd x0 x1 x2 => .FPAdd (rwE N x0) (rwE N x1) (rwE N x2)
  | .FPSub x0 x1 x2 => .FPSub (rwE N x0) (rwE N x1) (rwE N x2)
  | .FPUMinus x0 => .FPUMinus (rwE N x0)
  | .FPFMA x0 x1 x2 x3 => .FPFMA (rwE N x0) (rwE N x1) (rwE N x2) (rwE N x3)
  | .FPMul x0 x1 x2 => .FPMul (rwE N x0) (rwE N x1) (rwE N x2)
  | .FPDiv x0 x1 x2 => .FPDiv (rwE N x0) (rwE N x1) (rwE N x2)
  | .FPAbs x0 => .FPAbs (rwE N x0)
  | .FPMax x0 x1 => .FPMax (rwE N x0) (rwE N x1)
  | .FPMin x0 x1 => .FPMin (rwE N x0) (rwE N x1)
  | .FPRound x0 x1 => .FPRound (rwE N x0) (rwE N x1)
  | .Sqrt x0 x1 => .Sqrt (rwE N x0) (rwE N x1)
  | .FPCast x0 x1 x2 x3 => .FPCast x0 x1 (rwE N x2) (rwE N x3)
  | .FPFromBinary x0 x1 x2 => .FPFromBinary x0 x1 (rwE N x2)
  | .FPToBV x0 x1 x2 x3 => .FPToBV x0 x1 (rwE N x2) (rwE N x3)
  | .FPToReal x0 => .FPToReal (rwE N x0)
  | .FPLessThan x0 x1 => .FPLessThan (rwE N x0) (rwE N x1)
  | .FPGreaterThan x0 x1 => .FPGreaterThan (rwE N x0) (rwE N x1)
  | .FPLessEquals x0 x1 => .FPLessEquals (rwE N x0) (rwE N x1)
  | .FPGreaterEquals x0 x1 => .FPGreaterEquals (rwE N x0) (rwE N x1)
  | .FPIsZero x0 => .FPIsZero (rwE N x0)
  | .FPIsInfinite x0 => .FPIsInfinite (rwE N x0)
  | .FPIsNaN x0 => .FPIsNaN (rwE N x0)
  | .FPIsNegative x0 => .FPIsNegative (rwE N x0)
  | .FPIsPositive x0 => .FPIsPositive (rwE N x0)
  | .FPIsNormal x0 => .FPIsNormal (rwE N x0)
  | .FPIsSubnormal x0 => .FPIsSubnormal (rwE N x0)
  | .Tuple x0 => .Tuple (rwL N x0)
  | .TupleSelect x0 x1 => .TupleSelect (rwE N x0) x1
  | .FiniteSet x0 x1 => .FiniteSet (rwL N x0) x1
  | .SetAdd x0 x1 => .SetAdd (rwE N x0) (rwE N x1)
  | .ElementOfSet x0 x1 => .ElementOfSet (rwE N x0) (rwE N x1)
  | .SubsetOf x0 x1 => .SubsetOf (rwE N x0) (rwE N x1)
  | .SetIntersection x0 x1 => .SetIntersection (rwE N x0) (rwE N x1)
  | .SetUnion x0 x1 => .SetUnion (rwE N x0) (rwE N x1)
  | .SetDifference x0 x1 => .SetDifference (rwE N x0) (rwE N x1)
  | .FiniteBag x0 x1 => .FiniteBag (rwP N x0) x1
  | .BagAdd x0 x1 => .BagAdd (rwE N x0) (rwE N x1)
  | .MultiplicityInBag x0 x1 => .MultiplicityInBag (rwE N x0) (rwE N x1)
  | .BagIntersection x0 x1 => .BagIntersection (rwE N x0) (rwE N x1)
  | .BagUnion x0 x1 => .BagUnion (rwE N x0) (rwE N x1)
  | .BagDifference x0 x1 => .BagDifference (rwE N x0) (rwE N x1)
  | .FiniteMap x0 x1 x2 x3 => .FiniteMap (rwP N x0) (rwE N x1) x2 x3
  | .MapApply x0 x1 => .MapApply (rwE N x0) (rwE N x1)
  | .MapUpdated x0 x1 x2 => .MapUpdated (rwE N x0) (rwE N x1) (rwE N x2)
  | .MapMerge x0 x1 x2 => .MapMerge (rwE N x0) (rwE N x1) (rwE N x2)
  | .PropAnd x0 => .PropAnd (rwL N x0)
  | .PropOr x0 => .PropOr (rwL N x0)
  | .PropImplies x0 x1 => .PropImplies (rwE N x0) (rwE N x1)
  | .PropNot x0 => .PropNot (rwE N x0)
  | .PropEquals x0 x1 => .PropEquals (rwE N x0) (rwE N x1)
  | .PropIf x0 x1 x2 => .PropIf (rwE N x0) (rwE N x1) (rwE N x2)
  | .PropAssume x0 x1 => .PropAssume (rwE N x0) (rwE N x1)
  | .ExtEquals x0 x1 => .ExtEquals (rwE N x0) (rwE N x1)
  | .ExtElementOfSet x0 x1 => .ExtElementOfSet (rwE N x0) (rwE N x1)
  | .ExtSubsetOf x0 x1 => .ExtSubsetOf (rwE N x0) (rwE N x1)

/-- `rwE` on each expression. -/
def rwL (N : ReadNames) : List Expr → List Expr
  | [] => []
  | e :: es => rwE N e :: rwL N es

/-- `rwE` on each side of each pair. -/
def rwP (N : ReadNames) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: es => .ExprPair (rwE N a) (rwE N b) :: rwP N es
end

theorem rwL_eq (N : ReadNames) : ∀ es : List Expr, rwL N es = es.map (rwE N)
  | [] => rfl
  | e :: es => by simp only [rwL, List.map_cons, rwL_eq N es]

mutual
/-- `T` with `rwE` in its refinements. -/
def rwTy (N : ReadNames) : Ty → Ty
  | .TupleType ts => .TupleType (rwTys N ts)
  | .SetType t => .SetType (rwTy N t)
  | .BagType t => .BagType (rwTy N t)
  | .MapType a b => .MapType (rwTy N a) (rwTy N b)
  | .FunctionType as b => .FunctionType (rwTys N as) (rwTy N b)
  | .ADTType s as => .ADTType s (rwTys N as)
  | .RefinementType x b p => .RefinementType x (rwTy N b) (rwE N p)
  | .PiType ps b => .PiType (rwPs N ps) (rwTy N b)
  | .SigmaType ps b => .SigmaType (rwPs N ps) (rwTy N b)
  | t => t

/-- `rwTy` on each type. -/
def rwTys (N : ReadNames) : List Ty → List Ty
  | [] => []
  | t :: ts => rwTy N t :: rwTys N ts

/-- `rwTy` on the type of each parameter. -/
def rwPs (N : ReadNames) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (rwTy N t) :: rwPs N ps
end

mutual
/-- The type has no refinements, and no dependent types. -/
def noRef : Ty → Bool
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => false
  | .TupleType ts => noRefs ts
  | .SetType t | .BagType t => noRef t
  | .MapType a b => noRef a && noRef b
  | .FunctionType as b => noRefs as && noRef b
  | .ADTType _ as => noRefs as
  | _ => true

/-- `noRef` of each type. -/
def noRefs : List Ty → Bool
  | [] => true
  | t :: ts => noRef t && noRefs ts
end

/-- The types of the parameters have no refinements. -/
def noRefPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noRef t && noRefPs ps

mutual
theorem rwTy_noRef (N : ReadNames) : ∀ {T : Ty}, noRef T = true → rwTy N T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [rwTy]
  | .TupleType ts, h => by
    simp only [noRef] at h; simp only [rwTy, rwTys_noRef N h]
  | .SetType t, h => by
    simp only [noRef] at h; simp only [rwTy, rwTy_noRef N h]
  | .BagType t, h => by
    simp only [noRef] at h; simp only [rwTy, rwTy_noRef N h]
  | .MapType a b, h => by
    simp only [noRef, Bool.and_eq_true] at h
    simp only [rwTy, rwTy_noRef N h.1, rwTy_noRef N h.2]
  | .FunctionType as b, h => by
    simp only [noRef, Bool.and_eq_true] at h
    simp only [rwTy, rwTys_noRef N h.1, rwTy_noRef N h.2]
  | .ADTType s as, h => by
    simp only [noRef] at h; simp only [rwTy, rwTys_noRef N h]
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by simp [noRef] at h

theorem rwTys_noRef (N : ReadNames) : ∀ {ts : List Ty}, noRefs ts = true → rwTys N ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noRefs, Bool.and_eq_true] at h
    simp only [rwTys, rwTy_noRef N h.1, rwTys_noRef N h.2]
end

theorem rwPs_noRef (N : ReadNames) : ∀ {ps : List Param}, noRefPs ps = true → rwPs N ps = ps
  | [], _ => rfl
  | .Param x t :: ps, h => by
    simp only [noRefPs, Bool.and_eq_true] at h
    simp only [rwPs, rwTy_noRef N h.1, rwPs_noRef N h.2]

/-- The function with `rwE` in its body and `rwTy` in its signature. -/
def rwFun (N : ReadNames) : FunDef → FunDef
  | .FunDef g tps ps pts r b => .FunDef g tps ps (rwTys N pts) (rwTy N r) (rwE N b)

/-- The constructor with `rwTy` in the types of its fields. -/
def rwCtor (N : ReadNames) : Constructor → Constructor
  | .Constructor c s fs => .Constructor c s (rwPs N fs)

/-- The interpretation with `rwTy` in its types and `rwE` in its body. -/
def rwInterp (N : ReadNames) : Interpretation → Interpretation
  | .Interpretation f tps ps pts r b => .Interpretation f tps ps (rwTys N pts) (rwTy N r) (rwE N b)

/-- The sort and the type of the field `sel`, where it is the one field of a constructor of `cs`. -/
def repField (cs : List Constructor) (sel : Id) : Option (Id × Ty) :=
  cs.findSome? fun
    | .Constructor _ s [.Param f T] => if f = sel then some (s, T) else none
    | _ => none

/-- The name of the parameter of the read functions. -/
def readParam : Id := "q"

/-- The sort of the constructor of `cs` whose one field is `sel`. -/
def readSort (cs : List Constructor) (sel : Id) : Id := ((repField cs sel).map Prod.fst).getD ""

/-- The type of the field `sel` of the constructor of `cs` whose one field it is. -/
def readTy (cs : List Constructor) (sel : Id) : Ty := ((repField cs sel).map Prod.snd).getD .UnitType

/-- The read function `r` of the field `sel`: its body is the selection of `sel` of its one
parameter, which has the sort of the constructor of `cs` whose one field is `sel`. -/
def readDef (cs : List Constructor) (sel r : Id) : FunDef :=
  .FunDef r [] [readParam] [.ADTType (readSort cs sel) []] (readTy cs sel)
    (.ADTSelector (.Variable readParam) sel)

/-- The name of the function `f`. -/
def funName : FunDef → Id
  | .FunDef g _ _ _ _ _ => g

/-- A name for the read function of `sel` that no function of `fs` has. -/
def freshRead (fs : List FunDef) (sel : Id) : Id :=
  let base := "read!" ++ sel
  let rec go : Nat → String → Id
    | 0, s => s
    | k + 1, s => if (fs.map funName).contains s then go k (s ++ "'") else s
  go (fs.length + 1) base

/-! ## The functions of the rewritten program -/

theorem lookup_fun_map_rw (N : ReadNames) (ext : List FunDef) {f : Id} :
    ∀ {fs : List FunDef} {d : FunDef}, lookup_fun fs f = .Ok d →
      lookup_fun (fs.map (rwFun N) ++ ext) f = .Ok (rwFun N d)
  | [], _, h => by simp [lookup_fun] at h
  | .FunDef g tps ps pts r b :: fs, d, h => by
    simp only [lookup_fun] at h
    simp only [List.map_cons, List.cons_append, rwFun, lookup_fun]
    by_cases e : f = g
    · simp only [e, dite_true] at h ⊢; cases h; rfl
    · simp only [e, dite_false] at h ⊢; exact lookup_fun_map_rw N ext h

theorem lookup_fun_map_none (N : ReadNames) (ext : List FunDef) {f : Id} :
    ∀ {fs : List FunDef}, (fs.map funName).contains f = false →
      lookup_fun (fs.map (rwFun N) ++ ext) f = lookup_fun ext f
  | [], _ => by simp
  | .FunDef g tps ps pts r b :: fs, h => by
    simp only [List.map_cons, funName, List.contains_cons, Bool.or_eq_false_iff] at h
    simp only [List.map_cons, List.cons_append, rwFun, lookup_fun]
    have hne : f ≠ g := by
      intro e; subst e; simp at h
    simp only [hne, dite_false]
    exact lookup_fun_map_none N ext h.2

theorem lookup_fun_reads (cs : List Constructor) {sel r : Id} :
    ∀ {N : ReadNames}, (N.map Prod.snd).Nodup → (sel, r) ∈ N →
      lookup_fun (N.map fun (sel, r) => readDef cs sel r) r = .Ok (readDef cs sel r)
  | [], _, h => by cases h
  | (sel', r') :: N, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, not_exists,
      not_and] at hn
    simp only [List.map_cons, readDef, lookup_fun]
    rcases List.mem_cons.mp h with e | hm
    · cases e; simp
    · have : r ≠ r' := by
        intro er; subst er
        exact hn.1 sel r hm rfl
      simp only [this, dite_false]
      exact lookup_fun_reads cs hn.2 hm

/-! ## The fragment of the simulation

The expressions of `rdE` compute with integers, Booleans, strings, tuples, datatypes and sets: they make
no closure and apply none, make no bag or map, no proposition and no quantifier, assume no
proposition and call no uninterpreted function. Their values, where those of the variables are
`plainV` (no closures, propositions, bags or maps), are `plainV` (`plain_eval`).
-/

mutual
/-- The expressions of the first-order fragment of the simulation. -/
def rdE : Expr → Bool
  | .Assume a b | .Let _ a b | .Equals a b | .Implies a b | .StringConcat a b | .Plus a b
  | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b | .LessThan a b
  | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b | .SetAdd a b | .ElementOfSet a b
  | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b => rdE a && rdE b
  | .IfExpr a b c | .SubString a b c => rdE a && rdE b && rdE c
  | .Not a | .UMinus a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _
  | .StringLength a => rdE a
  | .And es | .Or es | .Tuple es | .ADT _ _ es | .FunctionInvocation _ _ es | .FiniteSet es _ => rdL es
  | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _
  | .FractionLiteral _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral => true
  | _ => false

/-- `rdE` of each expression. -/
def rdL : List Expr → Bool
  | [] => true
  | e :: es => rdE e && rdL es
end

theorem rdL_iff : ∀ {es : List Expr}, rdL es = true ↔ ∀ e ∈ es, rdE e = true
  | [] => by simp [rdL]
  | e :: es => by simp [rdL, rdL_iff (es := es)]

theorem rdL_rwL {N : ReadNames} {es : List Expr} (h : ∀ e ∈ es, rdE (rwE N e) = true) :
    rdL (rwL N es) = true := by
  rw [rwL_eq, rdL_iff]
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact h a ha

set_option hygiene false in
/-- The steps of `rdE_rw` and `rdE_qaFree`. -/
macro "frag_auto" : tactic => `(tactic| repeat' (first
  | rfl
  | exact ih _ (by omega) (by assumption)
  | exact rdL_rwL fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (rdL_iff.mp (by assumption) a ha)
  | exact qaFreeL_all fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (rdL_iff.mp (by assumption) a ha)
  | constructor))

theorem qaFreeL_all {es : List Expr} (h : ∀ e ∈ es, Inox.QaFree.qaFree (fun _ => true) e = true) :
    Inox.QaFree.qaFreeL (fun _ => true) es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Inox.QaFree.qaFreeL, Bool.and_eq_true]
    exact ⟨h e List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

/-- The fragment is closed under `rwE`. -/
theorem rdE_rw (N : ReadNames) : ∀ {e : Expr}, rdE e = true → rdE (rwE N e) = true := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → rdE e = true → rdE (rwE N e) = true from
    fun {e} => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he
    cases e
    case ADTSelector a sel =>
      simp only [rdE] at he
      simp at hs
      simp only [rwE]
      split
      · simp only [rdE, rdL, Bool.and_true]; exact ih a (by omega) he
      · simp only [rdE]; exact ih a (by omega) he
    all_goals simp only [rdE, Bool.and_eq_true, Bool.false_eq_true] at he
    all_goals (try (casesm* _ ∧ _))
    all_goals simp at hs
    all_goals simp only [rwE, rdE, Bool.and_eq_true]
    all_goals frag_auto

/-- The fragment asks no questions as it evaluates. -/
theorem rdE_qaFree : ∀ {e : Expr}, rdE e = true → Inox.QaFree.qaFree (fun _ => true) e = true := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → rdE e = true →
      Inox.QaFree.qaFree (fun _ => true) e = true from
    fun {e} => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he
    cases e
    all_goals simp only [rdE, Bool.and_eq_true, Bool.false_eq_true] at he
    all_goals (try (casesm* _ ∧ _))
    all_goals simp at hs
    all_goals simp only [Inox.QaFree.qaFree, Bool.and_eq_true, Bool.true_and]
    all_goals frag_auto

mutual
/-- A value without closures, propositions, bags or maps. -/
def plainV : Value → Bool
  | .TupleV vs => plainVs vs
  | .ADTV _ _ vs => plainVs vs
  | .SetV _ vs => plainVs vs
  | .ClosureV _ _ _ | .PropV _ _ | .BagV _ _ | .MapV _ _ _ _ => false
  | _ => true

/-- `plainV` of each value. -/
def plainVs : List Value → Bool
  | [] => true
  | v :: vs => plainV v && plainVs vs
end

theorem plainVs_iff : ∀ {vs : List Value}, plainVs vs = true ↔ ∀ v ∈ vs, plainV v = true
  | [] => by simp [plainVs]
  | v :: vs => by simp [plainVs, plainVs_iff (vs := vs)]

/-- The variables have `plainV` values. -/
def PlainB (vs : List Binding) : Prop := ∀ x v, lookup_var vs x = .Ok v → plainV v = true

theorem PlainB.cons {vs : List Binding} (h : PlainB vs) {x : Id} {v : Value} (hv : plainV v = true) :
    PlainB (.Binding x v :: vs) := by
  intro y w hw
  simp only [lookup_var] at hw
  split at hw
  · cases hw; exact hv
  · exact h y w hw

theorem plainB_bind : ∀ {xs : List Id} {vs : List Value} {bs : List Binding},
    bind_all xs vs = .Ok bs → (∀ v ∈ vs, plainV v = true) → PlainB bs
  | [], [], bs, h, _ => by
    simp only [bind_all] at h; cases h; intro x v hv; simp [lookup_var] at hv
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, h, hv => by
    simp only [bind_all] at h
    split at h
    · rename_i bs' hb
      cases h
      exact (plainB_bind hb fun w hw => hv w (List.mem_cons_of_mem _ hw)).cons
        (hv v List.mem_cons_self)
    · cases h
    · cases h

theorem select_field_mem : ∀ {fields : List Param} {vs : List Value} {sel : Id} {w : Value},
    select_field fields vs sel = .Ok w → w ∈ vs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v :: vs, sel, w, h => by
    simp only [select_field] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (select_field_mem h)

theorem nth_mem : ∀ {vs : List Value} {i : Int} {w : Value}, nth vs i = .Ok w → w ∈ vs
  | [], _, _, h => by simp [nth] at h
  | v :: vs, i, w, h => by
    unfold nth at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (nth_mem h)

set_option hygiene false in
/-- Closes `plainV v = true` from a hypothesis `h` that a scalar operation has the value `v`. -/
macro "scalar_ok" : tactic => `(tactic| (repeat' (first
  | (cases h; done)
  | (cases h; simp [plainV, bv])
  | exact real_plain h
  | (dsimp only at h)
  | split at h)))

theorem real_plain {a b : Int} {v : Value} (h : real a b = .Ok v) : plainV v = true := by
  unfold real at h
  repeat' (first
    | (cases h; done)
    | (cases h; simp [plainV])
    | split at h)
theorem arith_plus_plain {a b v : Value} (h : arith_plus a b = .Ok v) : plainV v = true := by
  unfold arith_plus at h; scalar_ok
theorem arith_minus_plain {a b v : Value} (h : arith_minus a b = .Ok v) : plainV v = true := by
  unfold arith_minus at h; scalar_ok
theorem arith_neg_plain {a v : Value} (h : arith_neg a = .Ok v) : plainV v = true := by
  unfold arith_neg at h; scalar_ok
theorem arith_times_plain {a b v : Value} (h : arith_times a b = .Ok v) : plainV v = true := by
  unfold arith_times at h; scalar_ok
theorem arith_div_plain {a b v : Value} (h : arith_div a b = .Ok v) : plainV v = true := by
  unfold arith_div at h; scalar_ok
theorem arith_rem_plain {a b v : Value} (h : arith_rem a b = .Ok v) : plainV v = true := by
  unfold arith_rem at h; scalar_ok
theorem arith_mod_plain {a b v : Value} (h : arith_mod a b = .Ok v) : plainV v = true := by
  unfold arith_mod at h; scalar_ok

/-- The bodies of the functions of the program are of the fragment, and the invariants of its sorts give
Booleans (`boolInv`). -/
def RdBodies : Program → Prop
  | .Program fs _ ss _ _ _ => (∀ f h tps ps pts r b,
      lookup_fun fs f = .Ok (.FunDef h tps ps pts r b) → rdE b = true) ∧
    ∀ s s' tps i eq, lookup_sort ss s = .Ok (.Sort s' tps (some i) eq) → Inox.Joined.boolInv fs i = true

/-- Evaluation at fuel `n` of the expressions of the fragment, where the variables are `plainV`,
gives `plainV` values. -/
def PlainAt (O : Oracle) (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) : Prop :=
  ∀ e, rdE e = true → ∀ tys vs, PlainB vs → ∀ v,
    eval_with O qa P g n (.Env tys vs) e = .Ok v → plainV v = true

section
variable {O : Oracle} {qa : Question → Bool} {P : Program} {g : Bool} {n : Int} {env : Env}

theorem and_plain : ∀ {es : List Expr} {v : Value},
    eval_and_with O qa P g n env es = .Ok v → plainV v = true
  | [], v, h => by simp only [eval_and_with] at h; cases h; rfl
  | e :: es, v, h => by
    simp only [eval_and_with] at h
    split at h
    · split at h
      · exact and_plain h
      · cases h; rfl
    · cases h
    · cases h

theorem or_plain : ∀ {es : List Expr} {v : Value},
    eval_or_with O qa P g n env es = .Ok v → plainV v = true
  | [], v, h => by simp only [eval_or_with] at h; cases h; rfl
  | e :: es, v, h => by
    simp only [eval_or_with] at h
    split at h
    · split at h
      · cases h; rfl
      · exact or_plain h
    · cases h
    · cases h

theorem list_plain : ∀ {es : List Expr},
    (∀ e ∈ es, ∀ v, eval_with O qa P g n env e = .Ok v → plainV v = true) →
    ∀ {ws : List Value}, eval_list_with O qa P g n env es = .Ok ws → ∀ w ∈ ws, plainV w = true
  | [], _, ws, h => by simp only [eval_list_with] at h; cases h; simp
  | e :: es, H, ws, h => by
    simp only [eval_list_with] at h
    split at h
    · rename_i v hv
      split at h
      · rename_i vs hvs
        cases h
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact H e List.mem_cons_self w hv
        · exact list_plain (fun a ha => H a (List.mem_cons_of_mem _ ha)) hvs w hw
      · cases h
      · cases h
    · cases h
    · cases h

theorem call_plain (hB : RdBodies P) (hpred : 0 < n → PlainAt O qa P g (n - 1)) {f : Id}
    {tps : List Ty} {tenv : List TypeBinding} {ws : List Value} {v : Value}
    (hws : ∀ w ∈ ws, plainV w = true) (h : call_with O qa P g n f tps tenv ws = .Ok v) :
    plainV v = true := by
  cases P with
  | Program fs cs ss is eq ft =>
  rw [call_with] at h
  split at h
  · cases h
  · rename_i hn
    dsimp only at h
    split at h
    · rename_i fd hfd
      obtain ⟨h0, tparams, params, pts, r, body⟩ := fd
      dsimp only at h
      split at h
      · rename_i bs hbs
        exact hpred (by omega) body (hB.1 f h0 tparams params pts r body hfd) _ bs
          (plainB_bind hbs hws) v h
      · cases h
      · cases h
    · cases h
    · cases h

theorem construct_plain {c : Id} {tps : List Ty} {ws : List Value} {v : Value}
    (hws : ∀ w ∈ ws, plainV w = true) (h : construct_with O qa P g n env c tps ws = .Ok v) :
    plainV v = true := by
  have hp : ∀ tps', plainV (.ADTV c tps' ws) = true := fun _ => by
    simp only [plainV]; exact plainVs_iff.mpr hws
  cases P with
  | Program fs cs ss is eq ft =>
  unfold construct_with at h
  repeat' (first
    | (cases h; done)
    | (cases h; exact hp _)
    | split at h)

/-! ### The elements of sets -/

theorem without_functions_mem : ∀ {xs : List Value} {w : Value}, w ∈ without_functions xs → w ∈ xs
  | [], w, h => by simp [without_functions] at h
  | x :: xs, w, h => by
    rw [without_functions] at h
    split at h
    · exact List.mem_cons_of_mem _ (without_functions_mem h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (without_functions_mem h)

theorem set_insert_mem {xs ys : List Value} {v : Value} (h : set_insert O P n xs v = .Ok ys) :
    ∀ w ∈ ys, w = v ∨ w ∈ xs := by
  unfold set_insert at h
  intro w hw
  split at h
  · cases h; exact List.mem_cons.mp hw
  · split at h
    · split at h
      · cases h; exact .inr hw
      · cases h; exact List.mem_cons.mp hw
    · cases h
    · cases h

theorem set_insert_all_mem : ∀ {vs xs ys : List Value}, set_insert_all O P n xs vs = .Ok ys →
    ∀ w ∈ ys, w ∈ vs ∨ w ∈ xs
  | [], xs, ys, h, w, hw => by rw [set_insert_all] at h; cases h; exact .inr hw
  | v :: vs, xs, ys, h, w, hw => by
    rw [set_insert_all] at h
    split at h
    · rename_i zs hz
      rcases set_insert_all_mem h w hw with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases set_insert_mem hz w h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · cases h
    · cases h

theorem set_filter_mem {vs : List Value} {k : Bool} : ∀ {xs ys : List Value},
    set_filter O P n xs vs k = .Ok ys → ∀ w ∈ ys, w ∈ xs
  | [], ys, h, w, hw => by rw [set_filter] at h; cases h; cases hw
  | x :: xs, ys, h, w, hw => by
    rw [set_filter] at h
    split at h
    · split at h
      · rename_i zs hz
        split at h
        · cases h
          rcases List.mem_cons.mp hw with rfl | hw
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (set_filter_mem hz w hw)
        · cases h; exact List.mem_cons_of_mem _ (set_filter_mem hz w hw)
      · cases h
      · cases h
    · cases h
    · cases h

/-- An expression that has a value as a set has that value, which is a set. -/
theorem eval_set_inv {e : Expr} {v : Value} (h : eval_set_with O qa P g n env e = .Ok v) :
    eval_with O qa P g n env e = .Ok v ∧ ∃ B xs, v = .SetV B xs := by
  rw [eval_set_with] at h
  split at h
  · rename_i w hw
    split at h
    · cases h; exact ⟨hw, _, _, rfl⟩
    · cases h
  · cases h
  · cases h

set_option hygiene false in
/-- The steps of `plain_step`. -/
macro "plain_auto" : tactic => `(tactic| repeat' (first
  | (cases hv; done)
  | (cases hv; simp [plainV]; done)
  | exact ih _ (by omega) (by assumption) _ _ hvs _ hv
  | exact arith_plus_plain hv
  | exact arith_minus_plain hv
  | exact arith_neg_plain hv
  | exact arith_times_plain hv
  | exact arith_div_plain hv
  | exact arith_rem_plain hv
  | exact arith_mod_plain hv
  | exact real_plain hv
  | exact and_plain hv
  | exact or_plain hv
  | exact hvs _ _ hv
  | split at hv))

theorem plain_step (hB : RdBodies P) (hpred : 0 < n → PlainAt O qa P g (n - 1)) :
    PlainAt O qa P g n := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → rdE e = true → ∀ tys vs, PlainB vs → ∀ v,
      eval_with O qa P g n (.Env tys vs) e = .Ok v → plainV v = true from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he tys vs hvs v hv
    have hl : ∀ {es : List Expr}, sizeOf es < s → rdL es = true → ∀ {ws : List Value},
        eval_list_with O qa P g n (.Env tys vs) es = .Ok ws → ∀ w ∈ ws, plainV w = true :=
      fun {es} hs' hes => list_plain fun a ha w hw =>
        ih a (by have := List.sizeOf_lt_of_mem ha; omega) (rdL_iff.mp hes a ha) tys vs hvs w hw
    cases e
    case Let x a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i w hw
        simp only [env_bind] at hv
        exact ih b (by omega) he.2 _ _
          (hvs.cons (ih a (by omega) he.1 _ _ hvs w hw)) v hv
      · cases hv
      · cases hv
    case ADTSelector a sel =>
      simp only [rdE] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i w hw
        have hpw := ih a (by omega) he _ _ hvs w hw
        split at hv
        · rename_i c tps' ws
          simp only [plainV] at hpw
          split at hv
          split at hv
          · rename_i k _
            obtain ⟨_, _, fields⟩ := k
            exact plainVs_iff.mp hpw v (select_field_mem hv)
          · cases hv
          · cases hv
        · cases hv
      · cases hv
      · cases hv
    case TupleSelect a i =>
      simp only [rdE] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i w hw
        have hpw := ih a (by omega) he _ _ hvs w hw
        split at hv
        · simp only [plainV] at hpw
          exact plainVs_iff.mp hpw v (nth_mem hv)
        · cases hv
      · cases hv
      · cases hv
    case Tuple es =>
      simp only [rdE] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i ws hws
        cases hv
        simp only [plainV]
        exact plainVs_iff.mpr (hl (by omega) he hws)
      · cases hv
      · cases hv
    case ADT c tps es =>
      simp only [rdE] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i ws hws
        exact construct_plain (hl (by omega) he hws) hv
      · cases hv
      · cases hv
    case FunctionInvocation f tps es =>
      simp only [rdE] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i ws hws
        exact call_plain hB hpred (hl (by omega) he hws) hv
      · cases hv
      · cases hv
    case FiniteSet es B =>
      simp only [rdE] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i ws hws
        split at hv
        · rename_i zs hzs
          cases hv
          simp only [plainV]
          refine plainVs_iff.mpr fun w hw => ?_
          rcases set_insert_all_mem hzs w hw with h | h
          · exact hl (by omega) he hws w h
          · cases h
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetAdd a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i x hx
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := ih a (by omega) he.1 _ _ hvs _ hx
        split at hv
        · rename_i y hy
          split at hv
          · rename_i zs hzs
            cases hv
            simp only [plainV, set_with] at hpx ⊢
            refine plainVs_iff.mpr fun w hw => ?_
            rcases set_insert_mem hzs w hw with rfl | h
            · exact ih b (by omega) he.2 _ _ hvs _ hy
            · exact plainVs_iff.mp hpx w h
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetUnion a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i x hx
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := ih a (by omega) he.1 _ _ hvs _ hx
        split at hv
        · rename_i y hy
          obtain ⟨hy, B', ys, rfl⟩ := eval_set_inv hy
          have hpy := ih b (by omega) he.2 _ _ hvs _ hy
          split at hv
          · rename_i zs hzs
            cases hv
            simp only [plainV, set_with] at hpx hpy ⊢
            refine plainVs_iff.mpr fun w hw => ?_
            rcases set_insert_all_mem hzs w hw with h | h
            · exact plainVs_iff.mp hpy w h
            · exact plainVs_iff.mp hpx w h
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetIntersection a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i x hx
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := ih a (by omega) he.1 _ _ hvs _ hx
        split at hv
        · split at hv
          · rename_i zs hzs
            cases hv
            simp only [plainV, set_with] at hpx ⊢
            exact plainVs_iff.mpr fun w hw => plainVs_iff.mp hpx w (set_filter_mem hzs w hw)
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetDifference a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      rw [eval_with] at hv
      split at hv
      · rename_i x hx
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := ih a (by omega) he.1 _ _ hvs _ hx
        split at hv
        · split at hv
          · rename_i zs hzs
            cases hv
            simp only [plainV, set_with] at hpx ⊢
            exact plainVs_iff.mpr fun w hw => plainVs_iff.mp hpx w (set_filter_mem hzs w hw)
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    all_goals simp only [rdE, Bool.and_eq_true, Bool.false_eq_true] at he
    all_goals (try (casesm* _ ∧ _))
    all_goals simp at hs
    all_goals rw [eval_with] at hv
    all_goals (try simp only [env_vars] at hv)
    all_goals plain_auto

theorem plain_k (hB : RdBodies P) : ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → PlainAt O qa P g n
  | 0, _, hn => plain_step hB fun h => absurd h (by omega)
  | k + 1, _, hn => plain_step hB fun _ => plain_k hB k _ (by omega)

/-- **The values of the fragment are plain**, where those of the variables are. -/
theorem plain_eval (hB : RdBodies P) (n : Int) : PlainAt O qa P g n :=
  plain_k hB _ n (Nat.le_refl _)

end

/-! ## The simulation

Where `P` evaluates an expression of the fragment to a value at fuel `n`, the program `P'` of
`rwFun` and of the read functions evaluates it after `rwE` to the same value at fuel `n + 1`: a
read call `(r e)` takes one more unit of fuel than the selection `(sel e)` that it replaces, and
the calls of the functions, which `P'` evaluates with one more unit of fuel, have the same
results by induction on the fuel (`sim_eval`). The programs have the same constructors and sorts,
so they compare values alike, where the equalities of the sorts, which are functions of the
programs, give the same results (`veq_sim`).
-/

/-- `r'` has the value of `r`, where `r` has one. -/
def Sim {α : Type} (r r' : Result α) : Prop := ∀ v, r = .Ok v → r' = .Ok v

theorem Sim.refl {α : Type} (r : Result α) : Sim r r := fun _ h => h

/-- The functions of `fs'` are those of `fs` after `rwFun N`, and `fs'` has the read functions
of the fields that `N` names. -/
structure RwFuns (N : ReadNames) (fs fs' : List FunDef) : Prop where
  funs : ∀ f d, lookup_fun fs f = .Ok d → lookup_fun fs' f = .Ok (rwFun N d)
  reads : ∀ sel r, N.lookup sel = some r → ∃ g tparams x pts T,
    lookup_fun fs' r = .Ok (.FunDef g tparams [x] pts T (.ADTSelector (.Variable x) sel))

theorem call_eq_with {O : Oracle} {P : Program} {g : Bool} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} :
    call O P g n f tps tenv vs = call_with O O.answer P g n f tps tenv vs := by
  rw [call, call_with]; simp only [eval_with_answer]

section
variable {N : ReadNames} {O : Oracle} {fs fs' : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
  {n : Int}

/-- `P'` evaluates the expressions of the fragment after `rwE N` at fuel `n + 1` as `P` does at
fuel `n`, in environments of `plainV` values, whatever the answers. -/
def SimAt (N : ReadNames) (O : Oracle) (P P' : Program) (n : Int) : Prop :=
  0 ≤ n → ∀ qa g e, rdE e = true → ∀ tys vs, PlainB vs →
    Sim (eval_with O qa P g n (.Env tys vs) e) (eval_with O qa P' g (n + 1) (.Env tys vs) (rwE N e))

theorem sim_call (hX : RwFuns N fs fs')
    (hpred : 0 < n → SimAt N O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) (n - 1))
    (hB : RdBodies (.Program fs cs ss is eq ft)) {qa : Question → Bool} {g : Bool} {f : Id}
    {tps : List Ty} {tenv : List TypeBinding} {ws : List Value}
    (hws : ∀ w ∈ ws, plainV w = true) :
    Sim (call_with O qa (.Program fs cs ss is eq ft) g n f tps tenv ws)
      (call_with O qa (.Program fs' cs ss is' eq ft) g (n + 1) f tps tenv ws) := by
  intro v h
  rw [call_with] at h ⊢
  split at h
  · cases h
  · rename_i hn
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    dsimp only at h ⊢
    split at h
    · rename_i fd hfd
      rw [hX.funs f fd hfd]
      obtain ⟨h0, tparams, params, pts, r, body⟩ := fd
      dsimp only [rwFun] at h ⊢
      split at h
      · rename_i bs hbs
        have e1 : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [e1]
        exact hpred (by omega) (by omega) qa g body (hB.1 f h0 tparams params pts r body hfd) _ bs
          (plainB_bind hbs hws) v h
      · cases h
      · cases h
    · cases h
    · cases h

theorem sim_construct (hX : RwFuns N fs fs')
    (hpred : 0 < n → SimAt N O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) (n - 1))
    (hB : RdBodies (.Program fs cs ss is eq ft)) {qa : Question → Bool} {g : Bool} {env : Env}
    {c : Id} {tps : List Ty} {ws : List Value} (hws : ∀ w ∈ ws, plainV w = true) :
    Sim (construct_with O qa (.Program fs cs ss is eq ft) g n env c tps ws)
      (construct_with O qa (.Program fs' cs ss is' eq ft) g (n + 1) env c tps ws) := by
  intro v h
  unfold construct_with at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i k hk
    obtain ⟨_, s, _⟩ := k
    dsimp only at h ⊢
    split at h
    · rename_i srt hs
      obtain ⟨_, _, inv, _⟩ := srt
      cases inv with
      | none => exact h
      | some inv =>
        dsimp only at h ⊢
        split at h
        · rename_i w hw
          have hp : ∀ u ∈ [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) ws],
              plainV u = true := by
            intro u hu
            simp only [List.mem_singleton] at hu
            subst hu
            simp only [plainV]; exact plainVs_iff.mpr hws
          rw [sim_call hX hpred hB hp w hw]
          have hpw := call_plain hB (fun _ => plain_eval hB _) hp hw
          cases w <;> first | (simp [plainV] at hpw; done) | exact h | (rename_i b; cases b <;> exact h)
        · cases h
        · cases h
    · cases h
    · cases h
  · cases h
  · cases h

section
variable {P P' : Program} {qa : Question → Bool} {g : Bool} {env : Env}

theorem sim_bool {a a' : Expr} (h : Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env a')) :
    Sim (eval_bool_with O qa P g n env a) (eval_bool_with O qa P' g (n + 1) env a') := by
  intro v hv; rw [eval_bool_with] at hv ⊢
  split at hv
  · rename_i w hw; rw [h w hw]; exact hv
  · cases hv
  · cases hv

theorem sim_int {a a' : Expr} (h : Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env a')) :
    Sim (eval_int_with O qa P g n env a) (eval_int_with O qa P' g (n + 1) env a') := by
  intro v hv; rw [eval_int_with] at hv ⊢
  split at hv
  · rename_i w hw; rw [h w hw]; exact hv
  · cases hv
  · cases hv

theorem sim_string {a a' : Expr} (h : Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env a')) :
    Sim (eval_string_with O qa P g n env a) (eval_string_with O qa P' g (n + 1) env a') := by
  intro v hv; rw [eval_string_with] at hv ⊢
  split at hv
  · rename_i w hw; rw [h w hw]; exact hv
  · cases hv
  · cases hv

theorem sim_set {a a' : Expr} (h : Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env a')) :
    Sim (eval_set_with O qa P g n env a) (eval_set_with O qa P' g (n + 1) env a') := by
  intro v hv; rw [eval_set_with] at hv ⊢
  split at hv
  · rename_i w hw; rw [h w hw]; exact hv
  · cases hv
  · cases hv

theorem sim_list : ∀ {es : List Expr},
    (∀ a ∈ es, Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env (rwE N a))) →
    Sim (eval_list_with O qa P g n env es) (eval_list_with O qa P' g (n + 1) env (rwL N es))
  | [], _ => by intro v hv; simp only [eval_list_with, rwL] at hv ⊢; exact hv
  | e :: es, H => by
    intro v hv
    simp only [eval_list_with, rwL] at hv ⊢
    split at hv
    · rename_i w hw
      rw [H e List.mem_cons_self w hw]
      dsimp only
      split at hv
      · rename_i ws hws
        rw [sim_list (fun a ha => H a (List.mem_cons_of_mem _ ha)) ws hws]
        exact hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

theorem sim_and : ∀ {es : List Expr},
    (∀ a ∈ es, Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env (rwE N a))) →
    Sim (eval_and_with O qa P g n env es) (eval_and_with O qa P' g (n + 1) env (rwL N es))
  | [], _ => by intro v hv; simp only [eval_and_with, rwL] at hv ⊢; exact hv
  | e :: es, H => by
    intro v hv
    simp only [eval_and_with, rwL] at hv ⊢
    split at hv
    · rename_i b hb
      rw [sim_bool (H e List.mem_cons_self) b hb]
      dsimp only
      split at hv
      · rename_i hb'
        rw [dite_eq_left_of_eq_true (eq_true hb')]
        exact sim_and (fun a ha => H a (List.mem_cons_of_mem _ ha)) v hv
      · rename_i hb'
        rw [dite_eq_right_of_eq_false (eq_false hb')]
        exact hv
    · cases hv
    · cases hv

theorem sim_or : ∀ {es : List Expr},
    (∀ a ∈ es, Sim (eval_with O qa P g n env a) (eval_with O qa P' g (n + 1) env (rwE N a))) →
    Sim (eval_or_with O qa P g n env es) (eval_or_with O qa P' g (n + 1) env (rwL N es))
  | [], _ => by intro v hv; simp only [eval_or_with, rwL] at hv ⊢; exact hv
  | e :: es, H => by
    intro v hv
    simp only [eval_or_with, rwL] at hv ⊢
    split at hv
    · rename_i b hb
      rw [sim_bool (H e List.mem_cons_self) b hb]
      dsimp only
      split at hv
      · rename_i hb'
        rw [dite_eq_left_of_eq_true (eq_true hb')]
        exact hv
      · rename_i hb'
        rw [dite_eq_right_of_eq_false (eq_false hb')]
        exact sim_or (fun a ha => H a (List.mem_cons_of_mem _ ha)) v hv
    · cases hv
    · cases hv

end

/-! ### Comparisons -/

theorem values_eq_sim (hO : O.Sound) {P P' : Program} :
    ∀ {xs ys : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, Sim (O.value_eq P n x y) (O.value_eq P' (n + 1) x y)) →
      Sim (O.values_eq P n xs ys) (O.values_eq P' (n + 1) xs ys)
  | [], ys, _ => by intro v hv; rw [hO.values_eq] at hv ⊢; exact hv
  | x :: xr, [], _ => by intro v hv; rw [hO.values_eq] at hv ⊢; exact hv
  | x :: xr, y :: yr, h => by
    intro v hv
    rw [hO.values_eq] at hv ⊢
    dsimp only at hv ⊢
    split at hv
    · rename_i b hb
      rw [h x List.mem_cons_self y List.mem_cons_self b hb]
      dsimp only
      split at hv
      · rename_i hb'
        rw [dite_eq_left_of_eq_true (eq_true hb')]
        exact values_eq_sim hO (fun a ha c hc =>
          h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc)) v hv
      · rename_i hb'
        rw [dite_eq_right_of_eq_false (eq_false hb')]
        exact hv
    · cases hv
    · cases hv

theorem contains_sim (hO : O.Sound) {P P' : Program} {v : Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, Sim (O.value_eq P n x v) (O.value_eq P' (n + 1) x v)) →
      Sim (O.set_contains P n xs v) (O.set_contains P' (n + 1) xs v)
  | [], _ => by intro r hr; rw [hO.set_contains] at hr ⊢; exact hr
  | x :: xs, h => by
    intro r hr
    rw [hO.set_contains] at hr ⊢
    dsimp only at hr ⊢
    split at hr
    · rename_i b hb
      rw [h x List.mem_cons_self b hb]
      dsimp only
      split at hr
      · rename_i hb'
        rw [dite_eq_left_of_eq_true (eq_true hb')]
        exact hr
      · rename_i hb'
        rw [dite_eq_right_of_eq_false (eq_false hb')]
        exact contains_sim hO (fun a ha => h a (List.mem_cons_of_mem _ ha)) r hr
    · cases hr
    · cases hr

theorem subset_sim (hO : O.Sound) {P P' : Program} {ys : List Value} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, Sim (O.value_eq P n y x) (O.value_eq P' (n + 1) y x)) →
      Sim (O.subset P n xs ys) (O.subset P' (n + 1) xs ys)
  | [], _ => by intro r hr; rw [hO.subset] at hr ⊢; exact hr
  | x :: xs, h => by
    intro r hr
    rw [hO.subset] at hr ⊢
    dsimp only at hr ⊢
    split at hr
    · rename_i b hb
      rw [contains_sim hO (h x List.mem_cons_self) b hb]
      dsimp only
      split at hr
      · rename_i hb'
        rw [dite_eq_left_of_eq_true (eq_true hb')]
        exact subset_sim hO (fun a ha => h a (List.mem_cons_of_mem _ ha)) r hr
      · rename_i hb'
        rw [dite_eq_right_of_eq_false (eq_false hb')]
        exact hr
    · cases hr
    · cases hr

/-- Plain values are compared alike, where the equalities of the sorts give the results in `P'`
with one more unit of fuel that they give in `P`. -/
theorem veq_sim (hO : O.Sound)
    (hcall : ∀ f tps tenv ws, (∀ w ∈ ws, plainV w = true) →
      Sim (call O (.Program fs cs ss is eq ft) false n f tps tenv ws)
        (call O (.Program fs' cs ss is' eq ft) false (n + 1) f tps tenv ws)) :
    ∀ (M : Nat) (a b : Value), sizeOf a + sizeOf b < M → plainV a = true → plainV b = true →
      Sim (O.value_eq (.Program fs cs ss is eq ft) n a b)
        (O.value_eq (.Program fs' cs ss is' eq ft) (n + 1) a b)
  | 0, _, _, h, _, _ => by omega
  | M + 1, a, b, h, ha, hb => by
    have ih := veq_sim hO hcall M
    intro v hv
    rw [hO.value_eq] at hv ⊢
    cases a with
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        simp only [plainV] at ha hb
        simp only [Value.TupleV.sizeOf_spec] at h
        dsimp only at hv ⊢
        exact values_eq_sim hO (fun x hx y hy => ih x y (by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
          (plainVs_iff.mp ha x hx) (plainVs_iff.mp hb y hy)) v hv
      | _ => exact hv
    | ADTV c tps xs =>
      cases b with
      | ADTV d tps' ys =>
        simp only [plainV] at ha hb
        simp only [Value.ADTV.sizeOf_spec] at h
        have hse : sort_equality (.Program fs' cs ss is' eq ft) c =
            sort_equality (.Program fs cs ss is eq ft) c := rfl
        dsimp only at hv ⊢
        rw [hse]
        split at hv
        · rename_i f hf
          split at hv
          · rename_i x
            split at hv
            · rename_i y
              split at hv
              · rename_i r hr
                have hp : ∀ w ∈ [x, y], plainV w = true := by
                  intro w hw
                  simp only [plainVs, Bool.and_eq_true] at ha hb
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                  rcases hw with rfl | rfl
                  · exact ha.1
                  · exact hb.1
                rw [hcall f tps [] [x, y] hp r hr]
                exact hv
              · cases hv
              · cases hv
            · cases hv
          · cases hv
        · rename_i hf
          split at hv
          · rename_i hcd
            rw [dite_eq_left_of_eq_true (eq_true hcd)]
            exact values_eq_sim hO (fun x hx y hy => ih x y (by
              have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              (plainVs_iff.mp ha x hx) (plainVs_iff.mp hb y hy)) v hv
          · rename_i hcd
            rw [dite_eq_right_of_eq_false (eq_false hcd)]
            exact hv
      | _ => exact hv
    | SetV A xs =>
      cases b with
      | SetV B ys =>
        simp only [plainV] at ha hb
        simp only [Value.SetV.sizeOf_spec] at h
        have h1 : ∀ x ∈ xs, ∀ y ∈ ys, Sim (O.value_eq (.Program fs cs ss is eq ft) n y x)
            (O.value_eq (.Program fs' cs ss is' eq ft) (n + 1) y x) := fun x hx y hy => ih y x (by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
          (plainVs_iff.mp hb y hy) (plainVs_iff.mp ha x hx)
        have h2 : ∀ y ∈ ys, ∀ x ∈ xs, Sim (O.value_eq (.Program fs cs ss is eq ft) n x y)
            (O.value_eq (.Program fs' cs ss is' eq ft) (n + 1) x y) := fun y hy x hx => ih x y (by
          have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
          (plainVs_iff.mp ha x hx) (plainVs_iff.mp hb y hy)
        dsimp only at hv ⊢
        split at hv
        · rename_i r hr
          rw [subset_sim hO h1 r hr]
          dsimp only
          split at hv
          · rename_i hb'
            rw [dite_eq_left_of_eq_true (eq_true hb')]
            exact subset_sim hO h2 v hv
          · rename_i hb'
            rw [dite_eq_right_of_eq_false (eq_false hb')]
            exact hv
        · cases hv
        · cases hv
      | _ => exact hv
    | ClosureV _ _ _ | BagV _ _ | MapV _ _ _ _ | PropV _ _ => simp [plainV] at ha
    | _ => exact hv

/-- The comparisons of plain values in the programs `P` and `P'` agree (`veq_sim`). -/
def VeqSim (O : Oracle) (P P' : Program) (n : Int) : Prop :=
  ∀ a b, plainV a = true → plainV b = true → Sim (O.value_eq P n a b) (O.value_eq P' (n + 1) a b)

theorem insert_sim (hO : O.Sound) {P P' : Program} (H : VeqSim O P P' n) {xs : List Value} {v : Value}
    (hxs : ∀ x ∈ xs, plainV x = true) (hv : plainV v = true) :
    Sim (set_insert O P n xs v) (set_insert O P' (n + 1) xs v) := by
  intro r hr
  unfold set_insert at hr ⊢
  split at hr
  · rename_i hc
    rw [dite_eq_left_of_eq_true (eq_true hc)]
    exact hr
  · rename_i hc
    rw [dite_eq_right_of_eq_false (eq_false hc)]
    split at hr
    · rename_i b hb
      rw [contains_sim hO (fun x hx => H x v (hxs x (without_functions_mem hx)) hv) b hb]
      exact hr
    · cases hr
    · cases hr

theorem insert_all_sim (hO : O.Sound) {P P' : Program} (H : VeqSim O P P' n) :
    ∀ {vs xs : List Value}, (∀ x ∈ xs, plainV x = true) → (∀ x ∈ vs, plainV x = true) →
      Sim (set_insert_all O P n xs vs) (set_insert_all O P' (n + 1) xs vs)
  | [], xs, _, _ => by intro r hr; rw [set_insert_all] at hr ⊢; exact hr
  | v :: vs, xs, hxs, hvs => by
    intro r hr
    rw [set_insert_all] at hr ⊢
    split at hr
    · rename_i ys hy
      rw [insert_sim hO H hxs (hvs v List.mem_cons_self) ys hy]
      dsimp only
      refine insert_all_sim hO H (fun x hx => ?_) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) r hr
      rcases set_insert_mem hy x hx with rfl | h
      · exact hvs _ List.mem_cons_self
      · exact hxs x h
    · cases hr
    · cases hr

theorem filter_sim (hO : O.Sound) {P P' : Program} (H : VeqSim O P P' n) {ys : List Value} {k : Bool}
    (hys : ∀ y ∈ ys, plainV y = true) : ∀ {xs : List Value}, (∀ x ∈ xs, plainV x = true) →
      Sim (set_filter O P n xs ys k) (set_filter O P' (n + 1) xs ys k)
  | [], _ => by intro r hr; rw [set_filter] at hr ⊢; exact hr
  | x :: xs, hxs => by
    intro r hr
    rw [set_filter] at hr ⊢
    split at hr
    · rename_i b hb
      rw [contains_sim hO (fun y hy => H y x (hys y hy) (hxs x List.mem_cons_self)) b hb]
      dsimp only
      split at hr
      · rename_i zs hz
        rw [filter_sim hO H hys (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) zs hz]
        exact hr
      · cases hr
      · cases hr
    · cases hr
    · cases hr

theorem distinct_sim (hO : O.Sound) {P P' : Program} (H : VeqSim O P P' n) :
    ∀ {xs : List Value}, (∀ x ∈ xs, plainV x = true) →
      Sim (distinct_values O P n xs) (distinct_values O P' (n + 1) xs)
  | [], _ => by intro r hr; rw [distinct_values] at hr ⊢; exact hr
  | x :: xs, hxs => by
    have ih := distinct_sim hO H fun a ha => hxs a (List.mem_cons_of_mem _ ha)
    intro r hr
    rw [distinct_values] at hr ⊢
    split at hr
    · rename_i hc
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      exact ih r hr
    · rename_i hc
      rw [dite_eq_right_of_eq_false (eq_false hc)]
      split at hr
      · rename_i b hb
        rw [contains_sim hO (fun y hy => H y x (hxs y (List.mem_cons_of_mem _ (without_functions_mem hy)))
          (hxs x List.mem_cons_self)) b hb]
        dsimp only
        split at hr
        · rename_i hb'
          rw [dite_eq_left_of_eq_true (eq_true hb')]
          exact hr
        · rename_i hb'
          rw [dite_eq_right_of_eq_false (eq_false hb')]
          exact ih r hr
      · cases hr
      · cases hr

end

/-! ### Evaluation -/

/-- One step of `sim_step`: the first evaluation has a value, which the second one has too. -/
macro "rsim_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | (intro _ hc; cases hc; done)
  | (rw [$h _ heq]; dsimp only)))

section
variable {N : ReadNames} {O : Oracle} {fs fs' : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
  {n : Int}

set_option hygiene false in
/-- The steps of `sim_step`. -/
macro "rsim_auto" : tactic => `(tactic| repeat' (first
  | exact Sim.refl _
  | (intro _ hc; cases hc; done)
  | rsim_step (ih _ (by omega) (by assumption) _ _ hvs)
  | rsim_step (sim_bool (ih _ (by omega) (by assumption) _ _ hvs))
  | rsim_step (sim_int (ih _ (by omega) (by assumption) _ _ hvs))
  | rsim_step (sim_string (ih _ (by omega) (by assumption) _ _ hvs))
  | rsim_step (sim_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (rdL_iff.mp (by assumption) a ha) _ _ hvs)
  | exact ih _ (by omega) (by assumption) _ _ hvs
  | exact sim_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (rdL_iff.mp (by assumption) a ha) _ _ hvs
  | exact sim_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
      (rdL_iff.mp (by assumption) a ha) _ _ hvs
  | (intro _ hc; exact hc)
  | split
  | contradiction))

/-- `P'` evaluates the fragment after `rwE N` at fuel `n + 1` as `P` does at `n`, given that it
does so at `n - 1`. -/
theorem sim_step (hO : O.Sound) (hX : RwFuns N fs fs') (hB : RdBodies (.Program fs cs ss is eq ft))
    (hpred : 0 < n → SimAt N O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) (n - 1)) :
    SimAt N O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) n := by
  intro hn0 qa g
  have hcall := fun {f tps tenv ws} hws => sim_call (O := O) (qa := qa) (g := g) (f := f)
    (tps := tps) (tenv := tenv) (ws := ws) hX hpred hB hws
  have hcall0 : ∀ f tps tenv ws, (∀ w ∈ ws, plainV w = true) →
      Sim (call O (.Program fs cs ss is eq ft) false n f tps tenv ws)
        (call O (.Program fs' cs ss is' eq ft) false (n + 1) f tps tenv ws) := by
    intro f tps tenv ws hws
    rw [call_eq_with, call_eq_with]
    exact sim_call hX hpred hB hws
  have hveq : VeqSim O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) n :=
    fun a b ha hb => veq_sim hO hcall0 _ a b (Nat.lt_succ_self _) ha hb
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → rdE e = true → ∀ tys vs, PlainB vs →
      Sim (eval_with O qa (.Program fs cs ss is eq ft) g n (.Env tys vs) e)
        (eval_with O qa (.Program fs' cs ss is' eq ft) g (n + 1) (.Env tys vs) (rwE N e)) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he tys vs hvs
    have hpl := fun {a : Expr} (ha : rdE a = true) {w : Value}
        (hw : eval_with O qa (.Program fs cs ss is eq ft) g n (.Env tys vs) a = .Ok w) =>
      plain_eval hB n a ha tys vs hvs w hw
    have hl : ∀ {es : List Expr}, rdL es = true → ∀ {ws : List Value},
        eval_list_with O qa (.Program fs cs ss is eq ft) g n (.Env tys vs) es = .Ok ws →
          ∀ w ∈ ws, plainV w = true :=
      fun {es} hes => list_plain fun a ha w hw => hpl (rdL_iff.mp hes a ha) hw
    cases e
    case Let x a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i w hw
        rw [ih a (by omega) he.1 _ _ hvs w hw]
        dsimp only
        simp only [env_bind] at hv ⊢
        exact ih b (by omega) he.2 _ _ (hvs.cons (hpl he.1 hw)) v hv
      · cases hv
      · cases hv
    case ADTSelector a sel =>
      simp only [rdE] at he
      simp at hs
      simp only [rwE]
      split
      · rename_i r hr
        intro v hv
        rw [eval_with] at hv
        rw [eval_with, eval_list_with, eval_list_with]
        split at hv
        · rename_i w hw
          rw [ih a (by omega) he _ _ hvs w hw]
          dsimp only
          obtain ⟨g', tparams, x, pts, T, hr'⟩ := hX.reads sel r hr
          rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
          dsimp only
          rw [hr']
          dsimp only
          simp only [bind_all]
          rw [eval_with, eval_with]
          simp only [env_vars, lookup_var, dite_true]
          exact hv
        · cases hv
        · cases hv
      · rename_i hr
        intro v hv
        rw [eval_with] at hv ⊢
        split at hv
        · rename_i w hw
          rw [ih a (by omega) he _ _ hvs w hw]
          exact hv
        · cases hv
        · cases hv
    case Equals a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [ih a (by omega) he.1 _ _ hvs x hx]
        dsimp only
        split at hv
        · rename_i y hy
          rw [ih b (by omega) he.2 _ _ hvs y hy]
          dsimp only
          split at hv
          · rename_i r hr
            rw [veq_sim hO hcall0 _ x y (Nat.lt_succ_self _) (hpl he.1 hx) (hpl he.2 hy) r hr]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetAdd a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [sim_set (ih a (by omega) he.1 _ _ hvs) x hx]
        dsimp only
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := hpl he.1 hx
        split at hv
        · rename_i y hy
          rw [ih b (by omega) he.2 _ _ hvs y hy]
          dsimp only
          have hpy := hpl he.2 hy
          simp only [plainV, set_elems] at hv hpx hpy ⊢
          split at hv
          · rename_i zs hzs
            rw [insert_sim hO hveq (plainVs_iff.mp hpx) hpy zs hzs]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetUnion a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [sim_set (ih a (by omega) he.1 _ _ hvs) x hx]
        dsimp only
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := hpl he.1 hx
        split at hv
        · rename_i y hy
          rw [sim_set (ih b (by omega) he.2 _ _ hvs) y hy]
          dsimp only
          obtain ⟨hy, B', ys, rfl⟩ := eval_set_inv hy
          have hpy := hpl he.2 hy
          simp only [plainV, set_elems] at hv hpx hpy ⊢
          split at hv
          · rename_i zs hzs
            rw [insert_all_sim hO hveq (plainVs_iff.mp hpx) (plainVs_iff.mp hpy) zs hzs]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetIntersection a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [sim_set (ih a (by omega) he.1 _ _ hvs) x hx]
        dsimp only
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := hpl he.1 hx
        split at hv
        · rename_i y hy
          rw [sim_set (ih b (by omega) he.2 _ _ hvs) y hy]
          dsimp only
          obtain ⟨hy, B', ys, rfl⟩ := eval_set_inv hy
          have hpy := hpl he.2 hy
          simp only [plainV, set_elems] at hv hpx hpy ⊢
          split at hv
          · rename_i zs hzs
            rw [filter_sim hO hveq (plainVs_iff.mp hpy) (plainVs_iff.mp hpx) zs hzs]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SetDifference a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [sim_set (ih a (by omega) he.1 _ _ hvs) x hx]
        dsimp only
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := hpl he.1 hx
        split at hv
        · rename_i y hy
          rw [sim_set (ih b (by omega) he.2 _ _ hvs) y hy]
          dsimp only
          obtain ⟨hy, B', ys, rfl⟩ := eval_set_inv hy
          have hpy := hpl he.2 hy
          simp only [plainV, set_elems] at hv hpx hpy ⊢
          split at hv
          · rename_i zs hzs
            rw [filter_sim hO hveq (plainVs_iff.mp hpy) (plainVs_iff.mp hpx) zs hzs]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case ElementOfSet a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [ih a (by omega) he.1 _ _ hvs x hx]
        dsimp only
        have hpx := hpl he.1 hx
        split at hv
        · rename_i y hy
          rw [sim_set (ih b (by omega) he.2 _ _ hvs) y hy]
          dsimp only
          obtain ⟨hy, B', ys, rfl⟩ := eval_set_inv hy
          have hpy := hpl he.2 hy
          simp only [plainV, set_elems] at hv hpx hpy ⊢
          split at hv
          · rename_i zs hzs
            rw [contains_sim hO (fun z hz => hveq z x (plainVs_iff.mp hpy z hz) hpx) zs hzs]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case SubsetOf a b =>
      simp only [rdE, Bool.and_eq_true] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i x hx
        rw [sim_set (ih a (by omega) he.1 _ _ hvs) x hx]
        dsimp only
        obtain ⟨hx, B, xs, rfl⟩ := eval_set_inv hx
        have hpx := hpl he.1 hx
        split at hv
        · rename_i y hy
          rw [sim_set (ih b (by omega) he.2 _ _ hvs) y hy]
          dsimp only
          obtain ⟨hy, B', ys, rfl⟩ := eval_set_inv hy
          have hpy := hpl he.2 hy
          simp only [plainV, set_elems] at hv hpx hpy ⊢
          split at hv
          · rename_i zs hzs
            rw [subset_sim hO (fun z hz u hu => hveq u z (plainVs_iff.mp hpy u hu) (plainVs_iff.mp hpx z hz)) zs hzs]
            exact hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case FiniteSet es B =>
      simp only [rdE] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i ws hws
        rw [sim_list (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
          (rdL_iff.mp he a ha) _ _ hvs) ws hws]
        dsimp only
        split at hv
        · rename_i zs hzs
          rw [insert_all_sim hO hveq (by simp) (hl he hws) zs hzs]
          exact hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case ADT c tps es =>
      simp only [rdE] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i ws hws
        rw [sim_list (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
          (rdL_iff.mp he a ha) _ _ hvs) ws hws]
        exact sim_construct hX hpred hB (hl he hws) v hv
      · cases hv
      · cases hv
    case FunctionInvocation f tps es =>
      simp only [rdE] at he
      simp at hs
      simp only [rwE]
      intro v hv
      rw [eval_with] at hv ⊢
      split at hv
      · rename_i ws hws
        rw [sim_list (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
          (rdL_iff.mp he a ha) _ _ hvs) ws hws]
        exact hcall (hl he hws) v hv
      · cases hv
      · cases hv
    all_goals simp only [rdE, Bool.and_eq_true, Bool.false_eq_true] at he
    all_goals (try (casesm* _ ∧ _))
    all_goals simp at hs
    all_goals simp only [rwE]
    all_goals rw [eval_with, eval_with]
    all_goals (try simp only [env_vars])
    all_goals rsim_auto

theorem sim_k (hO : O.Sound) (hX : RwFuns N fs fs') (hB : RdBodies (.Program fs cs ss is eq ft)) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k →
      SimAt N O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) n
  | 0, _, hn => sim_step hO hX hB fun h => absurd h (by omega)
  | k + 1, _, hn => sim_step hO hX hB fun _ => sim_k hO hX hB k _ (by omega)

/-- **A read call has the value of the selection that it replaces**: `P'`, which has the functions
of `P` after `rwFun N` and the read functions of `N`, evaluates an expression of the fragment after
`rwE N` with one more unit of fuel to the value that `P` evaluates it to, in an environment of
`plainV` values, whatever the answers and the guard. -/
theorem sim_eval (hO : O.Sound) (hX : RwFuns N fs fs') (hB : RdBodies (.Program fs cs ss is eq ft))
    (n : Int) : SimAt N O (.Program fs cs ss is eq ft) (.Program fs' cs ss is' eq ft) n :=
  sim_k hO hX hB _ n (Nat.le_refl _)

end

/-! ## Typing

The values of the scalar types, of the sorts without type arguments, and of their tuples and sets (`dataTy`), where the
constructors have fields of such types (`DataCtors`), are typed by well-founded questions
(`data_wf`), and they are `plainV`. Where `P'` has the constructors and the sorts of `P`, they have
the types in `P'` that they have in `P` (`data_typed`): the invariants of the sorts hold of them in
`P'` with one more unit of fuel.
-/

mutual
/-- The scalar types, the sorts without type arguments, and the tuples and the sets of such types. -/
def dataTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .ADTType _ as => as.isEmpty
  | .TupleType ts => dataTys ts
  | .SetType t => dataTy t
  | _ => false

/-- `dataTy` of each type. -/
def dataTys : List Ty → Bool
  | [] => true
  | T :: ts => dataTy T && dataTys ts
end

/-- A data type is a scalar type, a sort without type arguments, or a tuple or a set of data types. -/
theorem dataTy_cases {T : Ty} (h : dataTy T = true) (hn : ∀ s, T ≠ .ADTType s [])
    (ht : ∀ ts, T ≠ .TupleType ts) (hs : ∀ t, T ≠ .SetType t) :
    T = .IntegerType ∨ T = .BooleanType ∨ T = .UnitType ∨ T = .CharType ∨ T = .RealType ∨
      T = .StringType ∨ (∃ s w, T = .BVType s w) ∨ (∃ e s, T = .FPType e s) ∨
      T = .RoundingModeType := by
  cases T with
  | ADTType s as =>
    simp only [dataTy, List.isEmpty_iff] at h
    exact absurd (by rw [h]) (hn s)
  | TupleType ts => exact absurd rfl (ht ts)
  | SetType t => exact absurd rfl (hs t)
  | _ => simp_all [dataTy]

/-- `dataTy` of the type of each parameter. -/
def dataPs : List Param → Bool
  | [] => true
  | .Param _ T :: ps => dataTy T && dataPs ps

/-- The constructors have fields of data types. -/
def DataCtors (cs : List Constructor) : Prop :=
  ∀ c c' s fs, lookup_ctor cs c = .Ok (.Constructor c' s fs) → dataPs fs = true

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}

theorem qaProg_of (hB : RdBodies (.Program fs cs ss is eq ft)) :
    Inox.QaFree.QaProg (fun _ => true) (.Program fs cs ss is eq ft) :=
  ⟨fun f g tps ps pts r b _ h => rdE_qaFree (hB.1 f g tps ps pts r b h),
    fun s s' tps i eq h => ⟨rfl, hB.2 s s' tps i eq h⟩⟩

/-- A call of a function of the fragment has the same results with any answers. -/
theorem call_answers (hO : O.Sound) (hB : RdBodies (.Program fs cs ss is eq ft))
    {qa qa' : Question → Bool} {g : Bool} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {r : Value}
    (h : call_with O qa (.Program fs cs ss is eq ft) g n f tps tenv vs = .Ok r) :
    call_with O qa' (.Program fs cs ss is eq ft) g n f tps tenv vs = .Ok r := by
  have hle := Inox.QaFree.le_call_qf (O := O) (qa := qa) (qa' := qa') (g := g) (qaProg_of hB)
    (Int.le_refl n) (fun _ e env he => Inox.QaFree.eval_qaFree hO (qaProg_of hB) (Int.le_refl _)
      env he) f rfl tps tenv vs
  rcases hle with h1 | h1
  · rw [h] at h1; cases h1
  · rw [h1, h]

open Classical in
/-- The truth of an invariant of the fragment, of a plain value, is well-founded. -/
theorem inv_wf_rd (hO : O.Sound) (hB : RdBodies (.Program fs cs ss is eq ft)) {f : Id}
    {args : List Ty} {tenv : List TypeBinding} {v : Value} (hv : plainV v = true) :
    O.WF (.invariant_holds (.Program fs cs ss is eq ft) f args tenv v) :=
  Oracle.WF.leaf fun qa qa' => by
    have key : ∀ (qa1 qa2 : Question → Bool) (fuel : Int) (r : Value),
        (decide (call_with O qa1 (.Program fs cs ss is eq ft) true fuel f args tenv [v] = .Ok r) &&
          value_holds_with O qa1 (.Program fs cs ss is eq ft) r) = true →
        (decide (call_with O qa2 (.Program fs cs ss is eq ft) true fuel f args tenv [v] = .Ok r) &&
          value_holds_with O qa2 (.Program fs cs ss is eq ft) r) = true := by
      intro qa1 qa2 fuel r h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hr : plainV r = true :=
        call_plain (ws := [v]) hB (fun _ => plain_eval hB _)
          (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hv) h.1
      refine ⟨call_answers hO hB h.1, ?_⟩
      have h2 := h.2
      cases r <;> simp_all [value_holds_with, plainV]
    simp only [Oracle.rhsWith]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨fuel, r, h⟩ => ⟨fuel, r, key qa qa' fuel r h⟩,
      fun ⟨fuel, r, h⟩ => ⟨fuel, r, key qa' qa fuel r h⟩⟩

theorem prim_plain {v : Value} {T : Ty} (hT : dataTy T = true)
    (hn : ∀ s, T ≠ .ADTType s []) (ht : ∀ ts, T ≠ .TupleType ts) (hs : ∀ t, T ≠ .SetType t)
    (h : prim_has_type v T = true) : plainV v = true := by
  rcases dataTy_cases hT hn ht hs with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
    cases v <;> simp_all [prim_has_type, plainV]

theorem lt_of_adtv {c : Id} {tps : List Ty} {ws : List Value} {w : Value} (h : w ∈ ws) :
    sizeOf w < sizeOf (Value.ADTV c tps ws) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.ADTV.sizeOf_spec]
  omega

theorem lt_of_setv {A : Ty} {ws : List Value} {w : Value} (h : w ∈ ws) :
    sizeOf w < sizeOf (Value.SetV A ws) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.SetV.sizeOf_spec]
  omega

theorem lt_of_tuplev {ws : List Value} {w : Value} (h : w ∈ ws) :
    sizeOf w < sizeOf (Value.TupleV ws) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Value.TupleV.sizeOf_spec]
  omega

/-- The typing of values of data types is well-founded, and the values of these types are plain. -/
theorem data_wf (hO : O.Sound) (hB : RdBodies (.Program fs cs ss is eq ft)) (hC : DataCtors cs) :
    ∀ (M : Nat) (v : Value), sizeOf v < M → ∀ T env, dataTy T = true →
      O.WF (.has_type (.Program fs cs ss is eq ft) env v T) ∧
        (O.has_type (.Program fs cs ss is eq ft) env v T = true → plainV v = true)
  | 0, _, h, _, _, _ => by omega
  | M + 1, v, hM, T, env, hT => by
    have ih := data_wf hO hB hC M
    -- the questions of the fields, of values smaller than `M`
    have hps : ∀ (ws : List Value), (∀ w ∈ ws, sizeOf w < M) → ∀ (fields : List Param) env',
        dataPs fields = true →
        O.WF (.params_have_types (.Program fs cs ss is eq ft) env' ws fields) ∧
          (O.params_have_types (.Program fs cs ss is eq ft) env' ws fields = true →
            ∀ w ∈ ws, plainV w = true) := by
      intro ws
      induction ws with
      | nil =>
        intro _ fields env' _
        refine ⟨?_, fun _ w hw => by cases hw⟩
        cases fields <;> wf_leaf
      | cons w rest ihw =>
        intro hws fields env' hf
        cases fields with
        | nil =>
          refine ⟨by wf_leaf, fun h => ?_⟩
          rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h
          cases h
        | cons p ps =>
          obtain ⟨x, t⟩ := p
          simp only [dataPs, Bool.and_eq_true] at hf
          have h1 := ih w (hws w List.mem_cons_self) t env' hf.1
          have h2 := ihw (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ps (env_bind env' x w) hf.2
          have hwf := Oracle.WF.params_cons h1.1 h2.1
          refine ⟨hwf, fun h => ?_⟩
          rw [hO.params_have_types _ _ _ _ hwf] at h
          simp only [Bool.and_eq_true] at h
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h1.2 h.1
          · exact h2.2 h.2 u hu
    -- the questions of the components, likewise
    have hts : ∀ (ws : List Value), (∀ w ∈ ws, sizeOf w < M) → ∀ (ts : List Ty),
        dataTys ts = true →
        O.WF (.have_types (.Program fs cs ss is eq ft) env ws ts) ∧
          (O.have_types (.Program fs cs ss is eq ft) env ws ts = true →
            ∀ w ∈ ws, plainV w = true) := by
      intro ws
      induction ws with
      | nil =>
        intro _ ts _
        refine ⟨?_, fun _ w hw => by cases hw⟩
        cases ts <;> wf_leaf
      | cons w rest ihw =>
        intro hws ts hf
        cases ts with
        | nil =>
          refine ⟨by wf_leaf, fun h => ?_⟩
          rw [hO.have_types _ _ _ _ (by wf_leaf)] at h
          cases h
        | cons t ts =>
          simp only [dataTys, Bool.and_eq_true] at hf
          have h1 := ih w (hws w List.mem_cons_self) t env hf.1
          have h2 := ihw (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ts hf.2
          have hwf := Oracle.WF.have_types_cons h1.1 h2.1
          refine ⟨hwf, fun h => ?_⟩
          rw [hO.have_types _ _ _ _ hwf] at h
          simp only [Bool.and_eq_true] at h
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h1.2 h.1
          · exact h2.2 h.2 u hu
    by_cases htup : ∃ ts, T = .TupleType ts
    · obtain ⟨ts, rfl⟩ := htup
      simp only [dataTy] at hT
      cases v
      case TupleV ws =>
        have hp := hts ws (fun w hw => by have := lt_of_tuplev hw; omega) ts hT
        have w := hp.1
        have hwf : O.WF (.has_type (.Program fs cs ss is eq ft) env (.TupleV ws) (.TupleType ts)) := by
          wf_of [w]
        refine ⟨hwf, fun h => ?_⟩
        rw [hO.has_type _ _ _ _ hwf] at h
        simp only [plainV]
        exact plainVs_iff.mpr (hp.2 h)
      all_goals refine ⟨by wf_leaf, fun h => ?_⟩
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
      all_goals cases h
    have hnt : ∀ ts, T ≠ .TupleType ts := fun ts e => htup ⟨ts, e⟩
    by_cases hset : ∃ t, T = .SetType t
    · obtain ⟨t, rfl⟩ := hset
      simp only [dataTy] at hT
      cases v
      case SetV B ws =>
        have hp : ∀ us : List Value, (∀ w ∈ us, sizeOf w < M) →
            O.WF (.all_have_type (.Program fs cs ss is eq ft) env us t) ∧
              (O.all_have_type (.Program fs cs ss is eq ft) env us t = true →
                ∀ w ∈ us, plainV w = true) := by
          intro us
          induction us with
          | nil => exact fun _ => ⟨by wf_leaf, fun _ w hw => by cases hw⟩
          | cons w rest ihw =>
            intro hws
            have h1 := ih w (hws w List.mem_cons_self) t env hT
            have h2 := ihw fun u hu => hws u (List.mem_cons_of_mem _ hu)
            have w1 := h1.1
            have w2 := h2.1
            have hwf : O.WF (.all_have_type (.Program fs cs ss is eq ft) env (w :: rest) t) := by
              wf_of [w1, w2]
            refine ⟨hwf, fun h => ?_⟩
            rw [hO.all_have_type _ _ _ _ hwf] at h
            simp only [Bool.and_eq_true] at h
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact h1.2 h.1
            · exact h2.2 h.2 u hu
        have hp := hp ws fun w hw => by have := lt_of_setv (A := B) hw; omega
        have w := hp.1
        have hwf : O.WF (.has_type (.Program fs cs ss is eq ft) env (.SetV B ws) (.SetType t)) := by
          wf_of [w]
        refine ⟨hwf, fun h => ?_⟩
        rw [hO.has_type _ _ _ _ hwf] at h
        simp only [Bool.and_eq_true] at h
        simp only [plainV]
        exact plainVs_iff.mpr (hp.2 h.2.1)
      all_goals refine ⟨by wf_leaf, fun h => ?_⟩
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
      all_goals cases h
    have hns : ∀ t, T ≠ .SetType t := fun t e => hset ⟨t, e⟩
    by_cases hadt : ∃ s, T = .ADTType s []
    · obtain ⟨s, rfl⟩ := hadt
      cases v
      case ADTV c tps ws =>
        have hws : ∀ w ∈ ws, sizeOf w < M := fun w hw => by
          have := lt_of_adtv (c := c) (tps := tps) hw; omega
        have hwf : O.WF (.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps ws) (.ADTType s [])) := by
          apply wf_adt
          intro c1 s2 fields s3 tparams inv eqf hc hs _ _
          have hp := hps ws hws fields (.Env (bind_types tparams [] (env_types env)) [])
            (hC c c1 s2 fields hc)
          obtain ⟨β, hd⟩ := hp.1
          refine ⟨β, hd, fun hβ f _ => inv_wf_rd hO hB ?_⟩
          subst hβ
          have ht := hO.det hd
          simp only [plainV]
          exact plainVs_iff.mpr (hp.2 ht)
        refine ⟨hwf, fun h => ?_⟩
        rw [hO.has_type _ _ _ _ hwf] at h
        dsimp only at h
        split at h
        · rename_i c1 s2 fields hc
          split at h
          · rename_i s3 tparams inv eqf hs
            simp only [Bool.and_eq_true] at h
            simp only [plainV]
            exact plainVs_iff.mpr ((hps ws hws fields _ (hC c c1 s2 fields hc)).2 h.2.1)
          · cases h
        · cases h
      all_goals refine ⟨by wf_leaf, fun h => ?_⟩
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
      all_goals cases h
    · have hn : ∀ s, T ≠ .ADTType s [] := fun s e => hadt ⟨s, e⟩
      have hwf : O.WF (.has_type (.Program fs cs ss is eq ft) env v T) := by
        rcases dataTy_cases hT hn hnt hns with
          rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;> wf_leaf
      refine ⟨hwf, fun h => ?_⟩
      rw [hO.has_type _ _ _ _ hwf] at h
      rcases dataTy_cases hT hn hnt hns with
        rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
        exact prim_plain hT hn hnt hns h


/-- **Typing of data carries over**: a value of a data type in `P` has this type in `P'`, which has
the constructors and the sorts of `P`, the functions of `P` after `rwFun N` and the read functions
of `N`. -/
theorem data_typed {N : ReadNames} {fs' : List FunDef} {is' : List Interpretation} (hO : O.Sound)
    (hX : RwFuns N fs fs') (hB : RdBodies (.Program fs cs ss is eq ft))
    (hB' : RdBodies (.Program fs' cs ss is' eq ft)) (hC : DataCtors cs) :
    ∀ (M : Nat) (v : Value), sizeOf v < M → ∀ T env, dataTy T = true →
      O.has_type (.Program fs cs ss is eq ft) env v T = true →
        O.has_type (.Program fs' cs ss is' eq ft) env v T = true
  | 0, _, h, _, _, _ => by omega
  | M + 1, v, hM, T, env, hT => by
    intro h
    have ih := data_typed hO hX hB hB' hC M
    have hps : ∀ (ws : List Value), (∀ w ∈ ws, sizeOf w < M) → ∀ (fields : List Param) env',
        dataPs fields = true →
        O.params_have_types (.Program fs cs ss is eq ft) env' ws fields = true →
        O.params_have_types (.Program fs' cs ss is' eq ft) env' ws fields = true := by
      intro ws
      induction ws with
      | nil =>
        intro _ fields env' _ h
        rw [hO.params_have_types _ _ _ _ (by cases fields <;> wf_leaf)] at h ⊢
        exact h
      | cons w rest ihw =>
        intro hws fields env' hf h
        cases fields with
        | nil =>
          rw [hO.params_have_types _ _ _ _ (by wf_leaf)] at h
          cases h
        | cons p ps =>
          obtain ⟨x, t⟩ := p
          simp only [dataPs, Bool.and_eq_true] at hf
          have hw : sizeOf w < M := hws w List.mem_cons_self
          have hr : ∀ u ∈ rest, sizeOf u < M := fun u hu => hws u (List.mem_cons_of_mem _ hu)
          -- the questions of the remaining fields
          have wfr : ∀ (Q : Program), (Q = .Program fs cs ss is eq ft ∨
              Q = .Program fs' cs ss is' eq ft) → ∀ ws (fl : List Param) env'',
              (∀ u ∈ ws, sizeOf u < M) → dataPs fl = true →
              O.WF (.params_have_types Q env'' ws fl) := by
            intro Q hQ ws
            induction ws with
            | nil => intro fl _ _ _; cases fl <;> wf_leaf
            | cons u us ihu =>
              intro fl env'' hus hfl
              cases fl with
              | nil => wf_leaf
              | cons q qs =>
                obtain ⟨y, t'⟩ := q
                simp only [dataPs, Bool.and_eq_true] at hfl
                apply Oracle.WF.params_cons
                · rcases hQ with rfl | rfl
                  · exact (data_wf hO hB hC M u (hus u List.mem_cons_self) t' env'' hfl.1).1
                  · exact (data_wf hO hB' hC M u (hus u List.mem_cons_self) t' env'' hfl.1).1
                · exact ihu qs _ (fun z hz => hus z (List.mem_cons_of_mem _ hz)) hfl.2
          have w1 := wfr _ (.inl rfl) (w :: rest) (.Param x t :: ps) env' hws (by simp [dataPs, hf.1, hf.2])
          have w2 := wfr _ (.inr rfl) (w :: rest) (.Param x t :: ps) env' hws (by simp [dataPs, hf.1, hf.2])
          rw [hO.params_have_types _ _ _ _ w1] at h
          rw [hO.params_have_types _ _ _ _ w2]
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨ih w hw t env' hf.1 h.1, ihw hr ps _ hf.2 h.2⟩
    have hts : ∀ (ws : List Value), (∀ w ∈ ws, sizeOf w < M) → ∀ (ts : List Ty),
        dataTys ts = true →
        O.have_types (.Program fs cs ss is eq ft) env ws ts = true →
        O.have_types (.Program fs' cs ss is' eq ft) env ws ts = true := by
      have wfr : ∀ (Q : Program), (Q = .Program fs cs ss is eq ft ∨
          Q = .Program fs' cs ss is' eq ft) → ∀ ws (tl : List Ty),
          (∀ u ∈ ws, sizeOf u < M) → dataTys tl = true → O.WF (.have_types Q env ws tl) := by
        intro Q hQ ws
        induction ws with
        | nil => intro tl _ _; cases tl <;> wf_leaf
        | cons u us ihu =>
          intro tl hus htl
          cases tl with
          | nil => wf_leaf
          | cons t tl =>
            simp only [dataTys, Bool.and_eq_true] at htl
            apply Oracle.WF.have_types_cons
            · rcases hQ with rfl | rfl
              · exact (data_wf hO hB hC M u (hus u List.mem_cons_self) t env htl.1).1
              · exact (data_wf hO hB' hC M u (hus u List.mem_cons_self) t env htl.1).1
            · exact ihu tl (fun z hz => hus z (List.mem_cons_of_mem _ hz)) htl.2
      intro ws
      induction ws with
      | nil =>
        intro _ ts _ h
        rw [hO.have_types _ _ _ _ (by cases ts <;> wf_leaf)] at h ⊢
        exact h
      | cons w rest ihw =>
        intro hws ts hf h
        rw [hO.have_types _ _ _ _ (wfr _ (.inl rfl) _ _ hws hf)] at h
        rw [hO.have_types _ _ _ _ (wfr _ (.inr rfl) _ _ hws hf)]
        cases ts with
        | nil => cases h
        | cons t ts =>
          simp only [dataTys, Bool.and_eq_true] at hf
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨ih w (hws w List.mem_cons_self) t env hf.1 h.1,
            ihw (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ts hf.2 h.2⟩
    by_cases htup : ∃ ts, T = .TupleType ts
    · obtain ⟨ts, rfl⟩ := htup
      have hwf := (data_wf hO hB hC (M + 1) v hM (.TupleType ts) env hT).1
      have hwf' := (data_wf hO hB' hC (M + 1) v hM (.TupleType ts) env hT).1
      rw [hO.has_type _ _ _ _ hwf] at h
      rw [hO.has_type _ _ _ _ hwf']
      simp only [dataTy] at hT
      cases v
      case TupleV ws => exact hts ws (fun w hw => by have := lt_of_tuplev hw; omega) ts hT h
      all_goals cases h
    have hnt : ∀ ts, T ≠ .TupleType ts := fun ts e => htup ⟨ts, e⟩
    by_cases hset : ∃ t, T = .SetType t
    · obtain ⟨t, rfl⟩ := hset
      have hwf := (data_wf hO hB hC (M + 1) v hM (.SetType t) env hT).1
      have hwf' := (data_wf hO hB' hC (M + 1) v hM (.SetType t) env hT).1
      rw [hO.has_type _ _ _ _ hwf] at h
      rw [hO.has_type _ _ _ _ hwf']
      simp only [dataTy] at hT
      cases v
      case SetV B ws =>
        have hws : ∀ w ∈ ws, sizeOf w < M := fun w hw => by have := lt_of_setv (A := B) hw; omega
        have wfs : ∀ (Q : Program), (Q = .Program fs cs ss is eq ft ∨ Q = .Program fs' cs ss is' eq ft) →
            ∀ us : List Value, (∀ u ∈ us, sizeOf u < M) → O.WF (.all_have_type Q env us t) := by
          intro Q hQ us
          induction us with
          | nil => intro _; wf_leaf
          | cons u us ihu =>
            intro hus
            have w1 : O.WF (.has_type Q env u t) := by
              rcases hQ with rfl | rfl
              · exact (data_wf hO hB hC M u (hus u List.mem_cons_self) t env hT).1
              · exact (data_wf hO hB' hC M u (hus u List.mem_cons_self) t env hT).1
            have w2 := ihu fun z hz => hus z (List.mem_cons_of_mem _ hz)
            wf_of [w1, w2]
        have hall : ∀ us : List Value, (∀ u ∈ us, sizeOf u < M) →
            O.all_have_type (.Program fs cs ss is eq ft) env us t = true →
              O.all_have_type (.Program fs' cs ss is' eq ft) env us t = true ∧ ∀ u ∈ us, plainV u = true := by
          intro us
          induction us with
          | nil =>
            intro hus _
            exact ⟨by rw [hO.all_have_type _ _ _ _ (wfs _ (.inr rfl) _ hus)], by simp⟩
          | cons u us ihu =>
            intro hus h
            rw [hO.all_have_type _ _ _ _ (wfs _ (.inl rfl) _ hus)] at h
            rw [hO.all_have_type _ _ _ _ (wfs _ (.inr rfl) _ hus)]
            simp only [Bool.and_eq_true] at h ⊢
            obtain ⟨g1, g2⟩ := ihu (fun z hz => hus z (List.mem_cons_of_mem _ hz)) h.2
            refine ⟨⟨ih u (hus u List.mem_cons_self) t env hT h.1, g1⟩, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz
            · exact (data_wf hO hB hC M _ (hus _ List.mem_cons_self) t env hT).2 h.1
            · exact g2 z hz
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨h1, h2, n, hn⟩ := h
        obtain ⟨g1, g2⟩ := hall ws hws h2
        refine ⟨h1, g1, n + 1, distinct_sim hO (fun a b ha hb => veq_sim hO (fun f tps tenv us hus => ?_) _ a b
          (Nat.lt_succ_self _) ha hb) g2 true hn⟩
        rw [call_eq_with, call_eq_with]
        exact sim_call hX (fun _ => sim_eval hO hX hB _) hB hus
      all_goals cases h
    have hns : ∀ t, T ≠ .SetType t := fun t e => hset ⟨t, e⟩
    by_cases hadt : ∃ s, T = .ADTType s []
    · obtain ⟨s, rfl⟩ := hadt
      have hwf := (data_wf hO hB hC (M + 1) v hM (.ADTType s []) env rfl).1
      have hwf' := (data_wf hO hB' hC (M + 1) v hM (.ADTType s []) env rfl).1
      rw [hO.has_type _ _ _ _ hwf] at h
      rw [hO.has_type _ _ _ _ hwf']
      dsimp only at h ⊢
      cases v
      case ADTV c tps ws =>
        have hws : ∀ w ∈ ws, sizeOf w < M := fun w hw => by
          have := lt_of_adtv (c := c) (tps := tps) hw; omega
        dsimp only at h ⊢
        split at h
        · rename_i c1 s2 fields hc
          split at h
          · rename_i s3 tparams inv eqf hs
            simp only [Bool.and_eq_true] at h ⊢
            refine ⟨h.1, hps ws hws fields _ (hC c c1 s2 fields hc) h.2.1, ?_⟩
            have hpl : plainV (.ADTV c tps ws) = true :=
              (data_wf hO hB hC (M + 1) _ hM (.ADTType s []) env rfl).2 (by
                rw [hO.has_type _ _ _ _ hwf]; dsimp only; rw [hc]; dsimp only; rw [hs]
                dsimp only; simp only [Bool.and_eq_true]; exact h)
            have h3 := h.2.2
            cases inv with
            | none => trivial
            | some f =>
              dsimp only at h3 ⊢
              rw [hO.invariant_holds _ _ _ _ _ (inv_wf_rd hO hB hpl)] at h3
              rw [hO.invariant_holds _ _ _ _ _ (inv_wf_rd hO hB' hpl)]
              simp only [decide_eq_true_eq, Bool.and_eq_true] at h3 ⊢
              obtain ⟨fuel, r, hc1, hv⟩ := h3
              rw [call_eq_with] at hc1
              have hr : plainV r = true :=
                call_plain (ws := [_]) hB (fun _ => plain_eval hB _)
                  (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hpl) hc1
              refine ⟨fuel + 1, r, ?_, ?_⟩
              · rw [call_eq_with]
                exact sim_call (fs := fs) hX (fun _ => sim_eval hO hX hB _) hB
                  (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hpl) r hc1
              · cases r <;> simp_all [value_holds, plainV]
          · cases h
        · cases h
      all_goals cases h
    · have hn : ∀ s, T ≠ .ADTType s [] := fun s e => hadt ⟨s, e⟩
      have hwf := (data_wf hO hB hC (M + 1) v hM T env hT).1
      have hwf' := (data_wf hO hB' hC (M + 1) v hM T env hT).1
      rw [hO.has_type _ _ _ _ hwf] at h
      rw [hO.has_type _ _ _ _ hwf']
      rcases dataTy_cases hT hn hnt hns with
        rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;> exact h

end

end Inox.Quotient
