/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.NoSolution

/-!
# The program and the query of a certificate, on a first-order fragment

`no_solution` (`Inox/NoSolution.lean`) is about a program `P` and a query `qs`, and asks that the
defining equations and the base clauses of the certificate are their translations (`EqFor`,
`BaseFor`). This file reads `P` and `qs` back from the certificate and checks that:

- `back` reads a term of Logos as an expression of the semantics. Nothing is proved of it: the
  check translates what it gives and compares the result with the term;
- `infer` types an expression of the fragment (`infer_sound`);
- `programOf`, `sigsOf`, `varsOf` and `queryOf` are the program, its signatures, the free
  variables and the query that the equations and the base clauses denote;
- `sourceCheck` holds when each equation is the translation of the body read from it, each base
  clause that of an expression of the query, which is read from the base clauses with the
  assumptions of the source expressions marked (`TermSteps.query`), and the names and the types
  are those of the fragment. It gives the hypotheses of `no_solution` on the program and the
  query (`no_solution_of_check`). When the check of the certificate covers every fact, nothing
  is assumed of its clauses (`no_solution_of_covered`).

The names are those that Logos gives the constants, and an n-ary operation is read as Logos
reads it: `(+ a b)` is `a + (b + 0)`. That this program and this query are the ones that Inox
answered about is not proved: it is what the certificate's sources state. A call of a function
without parameters is read as a variable, so the check refuses a certificate that has one.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## Reading terms back -/

/-- The identifier whose characters have the codes `s`. -/
def idOf (s : native_String) : Id := String.ofList (s.map Char.ofNat)

mutual
/-- The type of a sort of the fragment. A datatype of `tl`, the datatypes that the certificate
has for the tuples, is the type of the tuples of the types of the fields of its first
constructor. -/
def tyOf (tl : List native_String) : SmtType → Ty
  | .Int => .IntegerType
  | .Bool => .BooleanType
  | .Datatype s dd => if tl.contains s then .TupleType (tupTysDecl tl s dd) else .ADTType (idOf s) []
  | .TypeRef s => .ADTType (idOf s) []
  | .BitVec n => .BVType false n
  | .Real => .RealType
  | .Set T => .SetType (tyOf tl T)
  | .Map A B => .MapType (tyOf tl A) (tyOf tl B)
  | _ => .UnitType

/-- The types of the fields of the first constructor of the datatype `s` of a declaration. -/
def tupTysDecl (tl : List native_String) (s : native_String) : SmtDatatypeDecl → List Ty
  | .nil => []
  | .cons s' d dd => if s' = s then tupTysDt tl d else tupTysDecl tl s dd

def tupTysDt (tl : List native_String) : SmtDatatype → List Ty
  | .null => []
  | .sum c _ => tupTysCons tl c

def tupTysCons (tl : List native_String) : SmtDatatypeCons → List Ty
  | .unit => []
  | .cons T c => tyOf tl T :: tupTysCons tl c
end

/-- The name that the constructor of index `i` of the datatype `s` is read with. Logos has no
names for the constructors and for the fields. -/
def ctorName (s : native_String) (i : Nat) : Id := idOf s ++ "#" ++ toString i

/-- The name that the field of index `j` of the constructor of index `i` of the datatype `s` is
read with. -/
def fieldName (s : native_String) (i j : Nat) : Id := ctorName s i ++ "." ++ toString j

/-- The constructor that the head `f` of an application applies, if it applies one. -/
def backCtor : SmtTerm → Option (native_String × Nat)
  | .Apply f _ => backCtor f
  | .DtCons s _ i => some (s, i)
  | _ => none

/-- The width of the term `t`, when it is a bit-vector. -/
def widthOf (t : SmtTerm) : Int :=
  match __smtx_typeof t with
  | .BitVec n => n
  | _ => 0

/-- What the certificate names of its function values, for the reading of its terms: the
functions that apply function values, and the variables that are function values, with their
types. Nothing relies on these: the check decides that the terms are the translations of the
expressions that they are read as. -/
structure BackHints where
  apps : List Id := []
  vars : List (Id × Ty) := []

/-- The type of the function value that the term `a` is, where the hints name it. -/
def BackHints.fnOf (al : BackHints) : SmtTerm → Option Ty
  | .UConst s _ => al.vars.lookup (idOf s)
  | _ => none

/-- The set `e` with elements of the type `T`, where the term of the set has the sort of the
integers of function values. -/
def reBase (T : Ty) : Expr → Expr
  | .FiniteSet es _ => .FiniteSet es T
  | .SetAdd s a => .SetAdd (reBase T s) a
  | .SetUnion a b => .SetUnion (reBase T a) (reBase T b)
  | .SetIntersection a b => .SetIntersection (reBase T a) (reBase T b)
  | .SetDifference a b => .SetDifference (reBase T a) (reBase T b)
  | .IfExpr c a b => .IfExpr c (reBase T a) (reBase T b)
  | e => e

/-- `reBase` at the type of the function value that `a` is, if the hints name it. -/
def BackHints.reSet (al : BackHints) (a : SmtTerm) (e : Expr) : Expr :=
  match al.fnOf a with
  | some T => reBase T e
  | none => e

mutual
/-- The expression that the term `t` is read as. A term outside the fragment is read as `Error`,
which no check accepts. An assumption is read from its mark (`markAssumes` of
`Inox/Terms.lean`), and `mod` as `Modulo`, which is `Remainder` on integers. A constant of `gl`
is read as a call of the function of no parameters of its name, and a call of a function of `al`
as the application of its first argument, a function value, to the others. -/
def backG (tl : List native_String) (al : BackHints) (gl : List native_String) : SmtTerm → Expr
  | .UConst s _ => if gl.contains s then .FunctionInvocation (idOf s) [] [] else .Variable (idOf s)
  | .Numeral i => .IntegerLiteral i
  | .Boolean b => .BooleanLiteral b
  | .ite (.xor c (.Boolean false)) a _ => .Assume (backG tl al gl c) (backG tl al gl a)
  | .ite c a b => .IfExpr (backG tl al gl c) (backG tl al gl a) (backG tl al gl b)
  | .not (.exists s T (.exists s' T' (.exists s'' T'' (.not b)))) =>
    .Forall [.Param (idOf s) (tyOf tl T), .Param (idOf s') (tyOf tl T'), .Param (idOf s'') (tyOf tl T'')]
      (backG tl al gl b)
  | .not (.exists s T (.exists s' T' (.not b))) =>
    .Forall [.Param (idOf s) (tyOf tl T), .Param (idOf s') (tyOf tl T')] (backG tl al gl b)
  | .not (.exists s T (.not b)) => .Forall [.Param (idOf s) (tyOf tl T)] (backG tl al gl b)
  | .not a => .Not (backG tl al gl a)
  | .Var s _ => .Variable (idOf s)
  | .imp a b => .Implies (backG tl al gl a) (backG tl al gl b)
  | .eq a b => .Equals (backG tl al gl a) (backG tl al gl b)
  | .plus a b => .Plus (backG tl al gl a) (backG tl al gl b)
  | .neg a b => .Minus (backG tl al gl a) (backG tl al gl b)
  | .mult a b => .Times (backG tl al gl a) (backG tl al gl b)
  | .div a b => .Division (backG tl al gl a) (backG tl al gl b)
  | .qdiv (.Numeral n) (.Numeral d) => .FractionLiteral n d
  | .qdiv (.uneg (.Numeral n)) (.Numeral d) => .FractionLiteral (-n) d
  | .qdiv a b => .Division (backG tl al gl a) (backG tl al gl b)
  | .mod a b => .Modulo (backG tl al gl a) (backG tl al gl b)
  | .uneg a => .UMinus (backG tl al gl a)
  | .lt a b => .LessThan (backG tl al gl a) (backG tl al gl b)
  | .gt a b => .GreaterThan (backG tl al gl a) (backG tl al gl b)
  | .leq a b => .LessEquals (backG tl al gl a) (backG tl al gl b)
  | .geq a b => .GreaterEquals (backG tl al gl a) (backG tl al gl b)
  | .Binary w x => .BVLiteral false w x
  | .bvadd a b => .Plus (backG tl al gl a) (backG tl al gl b)
  | .bvsub a b => .Minus (backG tl al gl a) (backG tl al gl b)
  | .bvmul a b => .Times (backG tl al gl a) (backG tl al gl b)
  | .bvudiv a b => .Division (backG tl al gl a) (backG tl al gl b)
  | .bvurem a b => .Remainder (backG tl al gl a) (backG tl al gl b)
  | .bvneg a => .UMinus (backG tl al gl a)
  | .bvnot a => .BVNot (backG tl al gl a)
  | .ubv_to_int a => .BVToInt (backG tl al gl a)
  | .sbv_to_int a => .BVToInt (.BVUnsignedToSigned (backG tl al gl a))
  | .int_to_bv (.Numeral w) a => .IntToBV w false (backG tl al gl a)
  | .bvult a b => .LessThan (backG tl al gl a) (backG tl al gl b)
  | .bvugt a b => .GreaterThan (backG tl al gl a) (backG tl al gl b)
  | .bvule a b => .LessEquals (backG tl al gl a) (backG tl al gl b)
  | .bvuge a b => .GreaterEquals (backG tl al gl a) (backG tl al gl b)
  | .bvsdiv a b =>
    .BVSignedToUnsigned
      (.Division (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b)))
  | .bvsrem a b =>
    .BVSignedToUnsigned
      (.Remainder (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b)))
  | .bvsmod a b =>
    .BVSignedToUnsigned
      (.Modulo (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b)))
  | .bvslt a b => .LessThan (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b))
  | .bvsgt a b => .GreaterThan (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b))
  | .bvsle a b => .LessEquals (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b))
  | .bvsge a b =>
    .GreaterEquals (.BVUnsignedToSigned (backG tl al gl a)) (.BVUnsignedToSigned (backG tl al gl b))
  | .bvand a b => .BVAnd (backG tl al gl a) (backG tl al gl b)
  | .bvor a b => .BVOr (backG tl al gl a) (backG tl al gl b)
  | .bvxor a b => .BVXor (backG tl al gl a) (backG tl al gl b)
  | .bvshl a b => .BVShiftLeft (backG tl al gl a) (backG tl al gl b)
  | .bvashr a b => .BVAShiftRight (backG tl al gl a) (backG tl al gl b)
  | .bvlshr a b => .BVLShiftRight (backG tl al gl a) (backG tl al gl b)
  | .extract (.Numeral i) (.Numeral 0) a => .BVNarrowingCast (backG tl al gl a) (i + 1)
  | .zero_extend (.Numeral k) a => .BVWideningCast (backG tl al gl a) (k + widthOf a)
  | .sign_extend (.Numeral k) a =>
    .BVSignedToUnsigned (.BVWideningCast (.BVUnsignedToSigned (backG tl al gl a)) (k + widthOf a))
  | .and a r => .And (backG tl al gl a :: backAndG tl al gl r)
  | .or a r => .Or (backG tl al gl a :: backOrG tl al gl r)
  | .set_empty T => .FiniteSet [] (tyOf tl T)
  | .set_singleton a =>
    .FiniteSet [backG tl al gl a] ((al.fnOf a).getD (tyOf tl (__smtx_typeof a)))
  | .set_union (.set_singleton a) s => .SetAdd (al.reSet a (backG tl al gl s)) (backG tl al gl a)
  | .set_union a b => .SetUnion (backG tl al gl a) (backG tl al gl b)
  | .set_inter a b => .SetIntersection (backG tl al gl a) (backG tl al gl b)
  | .set_minus a b => .SetDifference (backG tl al gl a) (backG tl al gl b)
  | .set_member a s => .ElementOfSet (backG tl al gl a) (al.reSet a (backG tl al gl s))
  | .set_subset a b => .SubsetOf (backG tl al gl a) (backG tl al gl b)
  | .select m k => .MapApply (backG tl al gl m) (backG tl al gl k)
  | .store m k w => .MapUpdated (backG tl al gl m) (backG tl al gl k) (backG tl al gl w)
  | .DtCons s _ i => if tl.contains s then .Tuple [] else .ADT (ctorName s i) [] []
  | .Apply (.DtTester s _ i) a => .IsConstructor (backG tl al gl a) (ctorName s i)
  | .Apply (.DtSel s _ i j) a =>
    if tl.contains s then .TupleSelect (backG tl al gl a) (j + 1)
    else .ADTSelector (backG tl al gl a) (fieldName s i j)
  | .Apply f a =>
    match backCtor f with
    | some (s, i) =>
      if tl.contains s then .Tuple (backArgsG tl al gl f ++ [backG tl al gl a])
      else .ADT (ctorName s i) [] (backArgsG tl al gl f ++ [backG tl al gl a])
    | none =>
      if al.apps.contains (backHead f) then
        match backArgsG tl al gl f ++ [backG tl al gl a] with
        | g :: xs => .Application g xs
        | [] => .Error
      else .FunctionInvocation (backHead f) [] (backArgsG tl al gl f ++ [backG tl al gl a])
  | _ => .Error

/-- The conjuncts of the rest `r` of a conjunction, which ends with `true`. -/
def backAndG (tl : List native_String) (al : BackHints) (gl : List native_String) : SmtTerm → List Expr
  | .and a r => backG tl al gl a :: backAndG tl al gl r
  | _ => []

/-- The disjuncts of the rest `r` of a disjunction, which ends with `false`. -/
def backOrG (tl : List native_String) (al : BackHints) (gl : List native_String) : SmtTerm → List Expr
  | .or a r => backG tl al gl a :: backOrG tl al gl r
  | _ => []

/-- The function that the head `f` of an application applies. -/
def backHead : SmtTerm → Id
  | .Apply f _ => backHead f
  | .UConst s _ => idOf s
  | _ => ""

/-- The arguments that the head `f` of an application already has. -/
def backArgsG (tl : List native_String) (al : BackHints) (gl : List native_String) : SmtTerm → List Expr
  | .Apply f a => backArgsG tl al gl f ++ [backG tl al gl a]
  | _ => []
end

/-- The expression that the term `t` is read as, its constants as variables. -/
def back (tl : List native_String) (al : BackHints) : SmtTerm → Expr := backG tl al []

/-- The arguments that the head `f` of an application already has. -/
def backArgs (tl : List native_String) (al : BackHints) : SmtTerm → List Expr :=
  backArgsG tl al []

/-- The constants that `t` mentions other than as the function of an application, with their
sorts. -/
def consts : SmtTerm → List (native_String × SmtType)
  | .UConst s T => [(s, T)]
  | .ite c a b => consts c ++ consts a ++ consts b
  | .not a | .uneg a | .bvneg a | .bvnot a | .extract _ _ a | .zero_extend _ a
  | .sign_extend _ a | .set_singleton a | .exists _ _ a | .ubv_to_int a | .sbv_to_int a
  | .int_to_bv _ a => consts a
  | .xor a b => consts a ++ consts b
  | .imp a b | .eq a b | .plus a b | .neg a b | .mult a b | .div a b | .mod a b | .lt a b
  | .gt a b | .leq a b | .geq a b | .and a b | .or a b | .bvadd a b | .bvsub a b | .bvmul a b
  | .bvudiv a b | .bvurem a b | .bvult a b | .bvugt a b | .bvule a b | .bvuge a b
  | .qdiv a b | .bvsdiv a b | .bvsrem a b | .bvsmod a b | .bvslt a b | .bvsgt a b | .bvsle a b
  | .bvsge a b | .bvand a b | .bvor a b | .bvxor a b | .bvshl a b | .bvashr a b
  | .bvlshr a b | .set_union a b | .set_inter a b | .set_minus a b | .set_member a b
  | .set_subset a b | .select a b => consts a ++ consts b
  | .store a b c => consts a ++ consts b ++ consts c
  | .Apply (.UConst _ _) a => consts a
  | .Apply f a => consts f ++ consts a
  | _ => []

/-- The constants that `t` applies, with their sorts. -/
def heads : SmtTerm → List (native_String × SmtType)
  | .ite c a b => heads c ++ heads a ++ heads b
  | .not a | .uneg a | .bvneg a | .bvnot a | .extract _ _ a | .zero_extend _ a
  | .sign_extend _ a | .set_singleton a | .exists _ _ a | .ubv_to_int a | .sbv_to_int a
  | .int_to_bv _ a => heads a
  | .xor a b => heads a ++ heads b
  | .imp a b | .eq a b | .plus a b | .neg a b | .mult a b | .div a b | .mod a b | .lt a b
  | .gt a b | .leq a b | .geq a b | .and a b | .or a b | .bvadd a b | .bvsub a b | .bvmul a b
  | .bvudiv a b | .bvurem a b | .bvult a b | .bvugt a b | .bvule a b | .bvuge a b
  | .qdiv a b | .bvsdiv a b | .bvsrem a b | .bvsmod a b | .bvslt a b | .bvsgt a b | .bvsle a b
  | .bvsge a b | .bvand a b | .bvor a b | .bvxor a b | .bvshl a b | .bvashr a b
  | .bvlshr a b | .set_union a b | .set_inter a b | .set_minus a b | .set_member a b
  | .set_subset a b | .select a b => heads a ++ heads b
  | .store a b c => heads a ++ heads b ++ heads c
  | .Apply (.UConst s T) a => (s, T) :: heads a
  | .Apply f a => heads f ++ heads a
  | _ => []

/-! ## Typing -/

/-- The types of the fragment: the integers, the Booleans, the reals, the bit-vectors, the
datatypes, and the sets of these. -/
inductive K where
  | int
  | bool
  | real
  | bv (s : Bool) (w : Int)
  | data (s : Id)
  | set (k : K)
  | map (a b : K)
  /-- no kind: the end of the kinds of the components of a tuple -/
  | nil
  /-- a kind, then others: the kinds of the components of a tuple -/
  | cons (k ks : K)
  /-- the tuples of components of the kinds `ks`, which are `nil` or a `cons` -/
  | tuple (ks : K)
  /-- the functions from the kinds `as`, which are `nil` or a `cons`, to the kind `b` -/
  | fn (as b : K)
  deriving DecidableEq

mutual
/-- The type of a kind. -/
def K.ty : K → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .bv s w => .BVType s w
  | .data s => .ADTType s []
  | .set k => .SetType k.ty
  | .map a b => .MapType a.ty b.ty
  | .tuple ks => .TupleType (K.tys ks)
  | .fn as b => .FunctionType (K.tys as) b.ty
  | .nil | .cons _ _ => .UnitType

/-- The types of the kinds of components. -/
def K.tys : K → List Ty
  | .cons k ks => k.ty :: K.tys ks
  | _ => []
end

/-- The kind of the component of an index, from zero. -/
def K.nth : K → Nat → Option K
  | .cons k _, 0 => some k
  | .cons _ ks, j + 1 => K.nth ks j
  | _, _ => none

theorem K.tys_nth : ∀ (ks : K) (j : Nat) (k : K), K.nth ks j = some k →
    (K.tys ks)[j]? = some k.ty
  | .cons k' ks, 0, k, h => by
    simp only [K.nth, Option.some.injEq] at h; subst h; simp [K.tys]
  | .cons k' ks, j + 1, k, h => by
    simp only [K.nth] at h
    simpa [K.tys] using K.tys_nth ks j k h
  | .int, _, _, h | .bool, _, _, h | .real, _, _, h | .bv _ _, _, _, h | .data _, _, _, h
  | .set _, _, _, h | .map _ _, _, _, h | .nil, _, _, h | .tuple _, _, _, h
  | .fn _ _, _, _, h => by
    simp [K.nth] at h

/-- Whether the kind is of a type without a type of functions. -/
def K.isFo : K → Bool
  | .int | .bool | .real | .bv _ _ | .data _ | .nil => true
  | .set k => k.isFo
  | .map a b => a.isFo && b.isFo
  | .tuple ks => ks.isFo
  | .cons k ks => k.isFo && ks.isFo
  | .fn _ _ => false

mutual
theorem K.fo : ∀ k : K, k.isFo = true → Fo k.ty
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .data _, _ => trivial
  | .set k, h => k.fo h
  | .map a b, h => by
    simp only [K.isFo, Bool.and_eq_true] at h
    exact ⟨a.fo h.1, b.fo h.2⟩
  | .tuple ks, h => K.fos ks h
  | .nil, _ | .cons _ _, _ => trivial
  | .fn _ _, h => by simp [K.isFo] at h

theorem K.fos : ∀ ks : K, ks.isFo = true → Fos (K.tys ks)
  | .cons k ks, h => by
    simp only [K.isFo, Bool.and_eq_true] at h
    exact ⟨k.fo h.1, K.fos ks h.2⟩
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .data _, _ | .set _, _ | .map _ _, _ | .nil, _
  | .tuple _, _ | .fn _ _, _ => trivial
end

/-- Whether the kind is of a type of the elements of sets: one without a type of functions, or a
type of functions. -/
def K.isEl : K → Bool
  | .fn _ _ => true
  | k => k.isFo

mutual
/-- The kind of a type of the fragment. -/
def kind (D : List Data) : Ty → Option K
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .BVType s w => if 0 < w then some (.bv s w) else none
  | .ADTType s [] => if (findData D s).isSome then some (.data s) else none
  | .SetType A =>
    match kind D A with
    | some k => if k.isEl then some (.set k) else none
    | none => none
  | .MapType A B =>
    match kind D A, kind D B with
    | some a, some b => if infSort (trT D A) ∧ a.isFo = true ∧ b.isFo = true then some (.map a b) else none
    | _, _ => none
  | .FunctionType As B =>
    match kinds D As, kind D B with
    | some ks, some b => some (.fn ks b)
    | _, _ => none
  | .TupleType Ts =>
    match kinds D Ts with
    | some ks => if (findTuple D (trTs D Ts)).isSome then some (.tuple ks) else none
    | none => none
  | _ => none

/-- The kinds of types of the fragment. -/
def kinds (D : List Data) : List Ty → Option K
  | [] => some .nil
  | T :: Ts =>
    match kind D T, kinds D Ts with
    | some k, some ks => some (.cons k ks)
    | _, _ => none
end

mutual
theorem kind_spec' {D : List Data} : ∀ (T : Ty) (k : K), kind D T = some k → T = k.ty
  | .IntegerType, k, h => by simp only [kind, Option.some.injEq] at h; subst h; rfl
  | .BooleanType, k, h => by simp only [kind, Option.some.injEq] at h; subst h; rfl
  | .RealType, k, h => by simp only [kind, Option.some.injEq] at h; subst h; rfl
  | .BVType s w, k, h => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .ADTType s [], k, h => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .SetType A, k, h => by
    simp only [kind] at h
    split at h
    · rename_i k' hk
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.ty, ← kind_spec' A k' hk]
      · cases h
    · cases h
  | .FunctionType As B, k, h => by
    simp only [kind] at h
    split at h
    · rename_i ks b hks hb
      simp only [Option.some.injEq] at h; subst h
      simp only [K.ty, ← kinds_spec As ks hks, ← kind_spec' B b hb]
    · cases h
  | .MapType A B, k, h => by
    simp only [kind] at h
    split at h
    · rename_i a b ha hb
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.ty, ← kind_spec' A a ha, ← kind_spec' B b hb]
      · cases h
    · cases h
  | .TupleType Ts, k, h => by
    simp only [kind] at h
    split at h
    · rename_i ks hks
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.ty, ← kinds_spec Ts ks hks]
      · cases h
    · cases h
  | .ADTType _ (_ :: _), _, h | .UnitType, _, h | .CharType, _, h | .StringType, _, h
  | .FPType _ _, _, h | .RoundingModeType, _, h | .TypeParameter _, _, h
  | .BagType _, _, h
  | .RefinementType _ _ _, _, h | .PropType, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h => by simp [kind] at h

theorem kinds_spec {D : List Data} : ∀ (Ts : List Ty) (ks : K), kinds D Ts = some ks →
    Ts = K.tys ks
  | [], ks, h => by simp only [kinds, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, h => by
    simp only [kinds] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      simp only [K.tys, ← kind_spec' T k hk, ← kinds_spec Ts ks' hks]
    · cases h
end

theorem kind_spec {D : List Data} {T : Ty} {k : K} (h : kind D T = some k) : T = k.ty :=
  kind_spec' T k h

theorem fo_of_kind {D : List Data} {T : Ty} {k : K} (h : kind D T = some k)
    (hfo : k.isFo = true) : Fo T := by
  rw [kind_spec h]
  exact k.fo hfo

theorem eqTy_of_kind {D : List Data} (hF : FoData D) {T : Ty} {k : K} (h : kind D T = some k)
    (hfo : k.isFo = true) : EqTy D T :=
  ⟨fo_of_kind h hfo, .inr hF⟩

theorem setEl_of_kind {D : List Data} (hF : FoData D) {T : Ty} {k : K} (h : kind D T = some k)
    (hel : k.isEl = true) : SetEl D T := by
  cases k with
  | fn ks b => rw [kind_spec h]; exact .inr trivial
  | _ => exact .inl (eqTy_of_kind hF h hel)

mutual
theorem fragTy_of_kind' {D : List Data} (hF : FoData D) :
    ∀ T : Ty, (kind D T).isSome = true → FragTy D T
  | .IntegerType, _ => trivial
  | .BooleanType, _ => trivial
  | .RealType, _ => trivial
  | .BVType s w, h => by
    simp only [kind] at h
    split at h
    · rename_i hw; exact hw
    · cases h
  | .ADTType s [], h => by
    simp only [kind] at h
    split at h
    · rename_i hs; simpa [FragTy] using hs
    · cases h
  | .SetType A, h => by
    simp only [kind] at h
    split at h
    · rename_i k hk
      split at h
      · rename_i hfo
        exact ⟨fragTy_of_kind' hF A (by rw [hk]; rfl), setEl_of_kind hF hk hfo⟩
      · cases h
    · cases h
  | .FunctionType As B, h => by
    simp only [kind] at h
    split at h
    · rename_i ks b hks hb
      exact ⟨fragTys_of_kinds hF As (by rw [hks]; rfl), fragTy_of_kind' hF B (by rw [hb]; rfl)⟩
    · cases h
  | .MapType A B, h => by
    simp only [kind] at h
    split at h
    · rename_i a b ha hb
      split at h
      · rename_i hinf
        exact ⟨fragTy_of_kind' hF A (by rw [ha]; rfl), fragTy_of_kind' hF B (by rw [hb]; rfl),
          infSort_finite hinf.1, eqTy_of_kind hF ha hinf.2.1, eqTy_of_kind hF hb hinf.2.2⟩
      · cases h
    · cases h
  | .TupleType Ts, h => by
    simp only [kind] at h
    split at h
    · rename_i ks hks
      split at h
      · rename_i hf
        simp only [FragTy]
        exact ⟨fragTys_of_kinds hF Ts (by rw [hks]; rfl), hf⟩
      · cases h
    · cases h
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .StringType, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .BagType _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [kind] at h

theorem fragTys_of_kinds {D : List Data} (hF : FoData D) :
    ∀ Ts : List Ty, (kinds D Ts).isSome = true → FragTys D Ts
  | [], _ => trivial
  | T :: Ts, h => by
    simp only [kinds] at h
    split at h
    · rename_i k ks hk hks
      exact ⟨fragTy_of_kind' hF T (by rw [hk]; rfl), fragTys_of_kinds hF Ts (by rw [hks]; rfl)⟩
    · cases h
end

theorem fragTy_of_kind {D : List Data} (hF : FoData D) {T : Ty}
    (h : (kind D T).isSome = true) : FragTy D T :=
  fragTy_of_kind' hF T h

theorem kind_data {D : List Data} (hD : DataOk D) {d : Data} (hd : d ∈ D) :
    kind D (.ADTType d.name []) = some (.data d.name) := by
  simp [kind, findData_of_mem hD.nodup hd]

/-- Whether `T` is the type of a parameter of a quantifier: an integer, a Boolean, or a datatype
of `D` when the fields of the datatypes of `D` are integers, Booleans or datatypes. -/
def bindsTy (D : List Data) (T : Ty) : Bool :=
  simpleTy T && (kind D T).isSome && match T with
    | .IntegerType | .BooleanType => true
    | _ => simpleData D

theorem bindsTy_spec {D : List Data} (hF : FoData D) {S : List Sig} {x : Id} {T : Ty}
    (h : bindsTy D T = true)
    (hx : ∀ s ∈ S, x ≠ s.name) (hu : Unreserved (nm x)) : QBinder D S x T := by
  simp only [bindsTy, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hk⟩, hd⟩ := h
  refine ⟨⟨hs, fragTy_of_kind hF hk⟩, ?_, hx, hu⟩
  split at hd
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr hd)

/-- Whether the dispatchers of the script hold one for the functions of kind `k`: the
equality of two such functions is then read against that dispatcher's condition. -/
def fnEqB (S : List Sig) : K → Bool
  | .fn ks b => (findApp S (K.tys ks) b.ty).isSome
  | _ => false

/-- Whether `k` is the kind of the sets of functions that a dispatcher of the script applies:
two such sets are equal when each element of one is an element of the other. -/
def setFnEqB (S : List Sig) : K → Bool
  | .set k => fnEqB S k
  | _ => false

/-- The semantics compares the values of a kind that `infer` accepts in an equality. -/
theorem cmp_of_kind {D : List Data} (hF : FoData D) {S : List Sig} {k : K}
    (h : (k.isFo || fnEqB S k) = true) : EqTy D k.ty ∨ FunEq S k.ty := by
  rcases Bool.or_eq_true_iff.mp h with hfo | hfn
  · exact .inl ⟨K.fo _ hfo, .inr hF⟩
  · cases k with
    | fn ks b => exact .inr ⟨_, _, rfl, hfn⟩
    | _ => cases hfn

mutual
/-- The kind of the type of `e`, if it is an expression of the fragment. -/
def infer (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Option K
  | .Variable x => (Γ.lookup x).bind (kind D)
  | .IntegerLiteral _ => some .int
  | .BooleanLiteral _ => some .bool
  | .IfExpr c a b =>
    match infer D S Γ c, infer D S Γ a, infer D S Γ b with
    | some .bool, some k, some k' => if k = k' then some k else none
    | _, _, _ => none
  | .And es => if inferAll D S Γ es then some .bool else none
  | .Or es => if inferAll D S Γ es then some .bool else none
  | .Not a => if infer D S Γ a = some .bool then some .bool else none
  | .Implies a b =>
    if infer D S Γ a = some .bool ∧ infer D S Γ b = some .bool then some .bool else none
  | .Equals a b =>
    match infer D S Γ a, infer D S Γ b with
    | some k, some k' =>
      if k = k' ∧ (k.isFo || fnEqB S k || setFnEqB S k) = true then some .bool
      else none
    | _, _ => none
  | .BVLiteral s w x =>
    if 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat then some (.bv s w) else none
  | .FractionLiteral _ d => if d ≠ 0 then some .real else none
  | .Plus a b | .Minus a b | .Times a b | .Division a b =>
    match infer D S Γ a, infer D S Γ b with
    | some .int, some .int => some .int
    | some (.bv s w), some (.bv s' w') => if s = s' ∧ w = w' then some (.bv s w) else none
    | some .real, some .real => some .real
    | _, _ => none
  | .Remainder a b =>
    match infer D S Γ a, infer D S Γ b with
    | some .int, some .int => some .int
    | some (.bv s w), some (.bv s' w') => if s = s' ∧ w = w' then some (.bv s w) else none
    | _, _ => none
  | .Modulo a b =>
    match infer D S Γ a, infer D S Γ b with
    | some .int, some .int => some .int
    | some (.bv s w), some (.bv s' w') => if s = s' ∧ w = w' then some (.bv s w) else none
    | _, _ => none
  | .BVUnsignedToSigned a =>
    match infer D S Γ a with
    | some (.bv false w) => some (.bv true w)
    | _ => none
  | .BVSignedToUnsigned a =>
    match infer D S Γ a with
    | some (.bv true w) => some (.bv false w)
    | _ => none
  | .UMinus a =>
    match infer D S Γ a with
    | some .int => some .int
    | some (.bv s w) => some (.bv s w)
    | some .real => some .real
    | _ => none
  | .BVNot a =>
    match infer D S Γ a with
    | some (.bv s w) => some (.bv s w)
    | _ => none
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
  | .BVLShiftRight a b =>
    match infer D S Γ a, infer D S Γ b with
    | some (.bv s w), some (.bv s' w') => if s = s' ∧ w = w' then some (.bv s w) else none
    | _, _ => none
  | .BVNarrowingCast a v =>
    match infer D S Γ a with
    | some (.bv s w) => if 0 < v ∧ v < w then some (.bv s v) else none
    | _ => none
  | .BVWideningCast a v =>
    match infer D S Γ a with
    | some (.bv s w) => if w < v then some (.bv s v) else none
    | _ => none
  | .BVToInt a =>
    match infer D S Γ a with
    | some (.bv _ _) => some .int
    | _ => none
  | .IntToBV w s a =>
    match infer D S Γ a with
    | some .int => if 0 < w then some (.bv s w) else none
    | _ => none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    match infer D S Γ a, infer D S Γ b with
    | some .int, some .int => some .bool
    | some (.bv s w), some (.bv s' w') => if s = s' ∧ w = w' then some .bool else none
    | some .real, some .real => some .bool
    | _, _ => none
  | .FunctionInvocation f [] args =>
    match findSig S f with
    | some s => if inferArgs D S Γ args (s.params.map Prod.snd) then kind D s.ret else none
    | none => none
  | .Application f args =>
    match infer D S Γ f with
    | some (.fn ks b) =>
      if (findApp S (K.tys ks) b.ty).isSome ∧ inferArgs D S Γ args (K.tys ks) = true then some b
      else none
    | _ => none
  | .Assume p b =>
    if infer D S Γ p = some .bool || inferForall D S Γ p then infer D S Γ b else none
  | .ADT c [] args =>
    match findCtor D c with
    | some (d, _, fs) =>
      if inferArgs D S Γ args (fs.map Prod.snd) then some (.data d.name) else none
    | none => none
  | .IsConstructor a c =>
    match findCtor D c with
    | some (d, _, _) => if infer D S Γ a = some (.data d.name) then some .bool else none
    | none => none
  | .ADTSelector a x =>
    match findSel D x with
    | some (d, _, _, T) => if infer D S Γ a = some (.data d.name) then kind D T else none
    | none => none
  | .Tuple es =>
    match inferList D S Γ es with
    | some ks => if (kind D (.TupleType (K.tys ks))).isSome then some (.tuple ks) else none
    | none => none
  | .TupleSelect e i =>
    match infer D S Γ e with
    | some (.tuple ks) => if 1 ≤ i then K.nth ks (i - 1).toNat else none
    | _ => none
  | .FiniteSet es A =>
    match kind D A with
    | some k =>
      if (es.length ≤ 1 ∧ k.isEl = true) ∧ inferArgs D S Γ es (es.map fun _ => A) = true then
        some (.set k)
      else none
    | none => none
  | .SetAdd s a =>
    match infer D S Γ s, infer D S Γ a with
    | some (.set k), some k' =>
      if k = k' ∧ (k.isFo || fnEqB S k) = true then some (.set k) else none
    | _, _ => none
  | .ElementOfSet a s =>
    match infer D S Γ a, infer D S Γ s with
    | some k', some (.set k) => if k = k' ∧ (k.isFo || fnEqB S k) = true then some .bool else none
    | _, _ => none
  | .SubsetOf s u =>
    match infer D S Γ s, infer D S Γ u with
    | some (.set k), some (.set k') =>
      if k = k' ∧ (k.isFo || fnEqB S k) = true then some .bool else none
    | _, _ => none
  | .SetUnion s u | .SetIntersection s u | .SetDifference s u =>
    match infer D S Γ s, infer D S Γ u with
    | some (.set k), some (.set k') =>
      if k = k' ∧ (k.isFo || fnEqB S k) = true then some (.set k) else none
    | _, _ => none
  | .MapApply m k =>
    match infer D S Γ m, infer D S Γ k with
    | some (.map a b), some a' => if a = a' then some b else none
    | _, _ => none
  | .MapUpdated m k w =>
    match infer D S Γ m, infer D S Γ k, infer D S Γ w with
    | some (.map a b), some a', some b' => if a = a' ∧ b = b' then some (.map a b) else none
    | _, _, _ => none
  | _ => none

/-- The expressions `es` are Booleans. -/
def inferAll (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => infer D S Γ e = some .bool && inferAll D S Γ es

/-- The kinds of the expressions `es`. -/
def inferList (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Option K
  | [] => some .nil
  | e :: es =>
    match infer D S Γ e, inferList D S Γ es with
    | some k, some ks => some (.cons k ks)
    | _, _ => none

/-- The arguments `es` are of the types `Ts`. -/
def inferArgs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, T :: Ts => (infer D S Γ e).isSome && infer D S Γ e = kind D T && inferArgs D S Γ es Ts
  | _, _ => false

/-- `p` is an assumption of `HasTy.assumeAll`: the universal quantifier of a parameter of
`bindsTy`, named after no function, over a Boolean. -/
def inferForall (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Forall ps q =>
    match ps with
    | [.Param x T] =>
      bindsTy D T && S.all (fun s => x != s.name) && decide (Unreserved (nm x)) &&
        decide (infer D S ((x, T) :: Γ) q = some .bool)
    | _ => false
  | _ => false
end

theorem inferForall_spec {D : List Data} (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)} :
    ∀ {p : Expr}, inferForall D S Γ p = true → ∃ x T q, p = .Forall [.Param x T] q ∧
      QBinder D S x T ∧ infer D S ((x, T) :: Γ) q = some .bool := by
  intro p h
  cases p with
  | Forall ps q =>
    simp only [inferForall] at h
    split at h
    · rename_i x T
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨hb, hs⟩, hu⟩, hq⟩ := h
      exact ⟨x, T, q, rfl, bindsTy_spec hF hb hs hu, hq⟩
    · cases h
  | _ => simp [inferForall] at h

set_option maxHeartbeats 2000000 in
mutual
theorem infer_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (e : Expr) (k : K), infer D S Γ e = some k → HasTy D S Γ e (k.ty)
  | .Variable x, k, h => by
    simp only [infer] at h
    cases hx : Γ.lookup x with
    | none => simp [hx] at h
    | some T =>
      simp only [hx, Option.bind_some] at h
      have := kind_spec h
      subst this
      exact .var hx (fragTy_of_kind hF (by rw [h]; rfl))
  | .IntegerLiteral i, k, h => by
    simp only [infer, Option.some.injEq] at h; subst h; exact .int i
  | .BooleanLiteral b, k, h => by
    simp only [infer, Option.some.injEq] at h; subst h; exact .bool b
  | .IfExpr c a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 hc ha hb
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h
        subst hk; subst h
        exact .ite (infer_sound hD hF S Γ c .bool hc) (infer_sound hD hF S Γ a _ ha) (infer_sound hD hF S Γ
            b _ hb)
      · cases h
    · cases h
  | .And es, k, h => by
    simp only [infer] at h
    split at h
    · rename_i hall
      simp only [Option.some.injEq] at h; subst h
      exact .and (inferAll_sound hD hF S Γ es hall)
    · cases h
  | .Or es, k, h => by
    simp only [infer] at h
    split at h
    · rename_i hall
      simp only [Option.some.injEq] at h; subst h
      exact .or (inferAll_sound hD hF S Γ es hall)
    · cases h
  | .Not a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h; subst h
      exact .not (infer_sound hD hF S Γ a .bool ha)
    · cases h
  | .Implies a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h; subst h
      exact .implies (infer_sound hD hF S Γ a .bool hab.1) (infer_sound hD hF S Γ b .bool hab.2)
    · cases h
  | .Equals a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 ha hb
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h
        obtain ⟨hk, hfo⟩ := hk
        subst hk; subst h
        refine .equals (infer_sound hD hF S Γ a _ ha) (infer_sound hD hF S Γ b _ hb) ?_
        rcases Bool.or_eq_true_iff.mp hfo with hfo | hsn
        swap
        · cases k1 with
          | set k =>
            cases k with
            | fn ks b => exact .inr (.inr ⟨_, rfl, _, _, rfl, hsn⟩)
            | _ => cases hsn
          | _ => cases hsn
        rcases Bool.or_eq_true_iff.mp hfo with hfo | hfn
        · exact .inl ⟨K.fo _ hfo, .inr hF⟩
        · cases k1 with
          | fn ks b => exact .inr (.inl ⟨_, _, rfl, hfn⟩)
          | _ => cases hfn
      · cases h
    · cases h
  | .Plus a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .plus (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvPlus (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rPlus (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .Minus a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .minus (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvMinus (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rMinus (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .Times a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .times (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvTimes (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rTimes (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .Division a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .div (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvDiv (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sDiv (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rDiv (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .Remainder a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rem (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvRem (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sRem (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .Modulo a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .mod (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvMod (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sMod (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVUnsignedToSigned a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i w ha
      simp only [Option.some.injEq] at h; subst h
      exact .u2s (infer_sound hD hF S Γ a (.bv false w) ha)
    · cases h
  | .BVSignedToUnsigned a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i w ha
      simp only [Option.some.injEq] at h; subst h
      exact .s2u (infer_sound hD hF S Γ a (.bv true w) ha)
    · cases h
  | .UMinus a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h; subst h
      exact .uminus (infer_sound hD hF S Γ a .int ha)
    · rename_i s w ha
      simp only [Option.some.injEq] at h; subst h
      exact .bvNeg (infer_sound hD hF S Γ a (.bv s w) ha)
    · rename_i ha
      simp only [Option.some.injEq] at h; subst h
      exact .rNeg (infer_sound hD hF S Γ a .real ha)
    · cases h
  | .FiniteSet es A, k, h => by
    simp only [infer] at h
    split at h
    · rename_i kA hA
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨_, hall⟩ := inferArgs_sound hD hF S Γ es _ hc.2
        have hAT := kind_spec hA
        have hl := hc.1.1
        have hfo := hc.1.2
        simp only [K.ty]
        rw [← hAT]
        match es, hl, hall with
        | [], _, _ =>
          exact .setEmpty ⟨fragTy_of_kind hF (by rw [hA]; rfl), setEl_of_kind hF hA hfo⟩
        | [a], _, hall => exact .setOne (hall (a, A) (by simp)) (setEl_of_kind hF hA hfo)
        | _ :: _ :: _, hl, _ => simp at hl
      · cases h
    · cases h
  | .SetAdd s a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 hs ha
      split at h
      · rename_i hk
        obtain ⟨hk, hcmp⟩ := hk
        subst hk
        simp only [Option.some.injEq] at h; subst h
        exact .setAdd (infer_sound hD hF S Γ s (.set k1) hs) (infer_sound hD hF S Γ a k1 ha)
          (cmp_of_kind hF hcmp)
      · cases h
    · cases h
  | .MapApply m x, k, h => by
    simp only [infer] at h
    split at h
    · rename_i a b a' hm hx
      split at h
      · rename_i hab
        subst hab
        simp only [Option.some.injEq] at h; subst h
        exact .mapApply (infer_sound hD hF S Γ m (.map a b) hm) (infer_sound hD hF S Γ x a hx)
      · cases h
    · cases h
  | .MapUpdated m x w, k, h => by
    simp only [infer] at h
    split at h
    · rename_i a b a' b' hm hx hw
      split at h
      · rename_i hab
        obtain ⟨rfl, rfl⟩ := hab
        simp only [Option.some.injEq] at h; subst h
        exact .mapUpdated (infer_sound hD hF S Γ m (.map a b) hm) (infer_sound hD hF S Γ x a hx)
          (infer_sound hD hF S Γ w b hw)
      · cases h
    · cases h
  | .ElementOfSet a s, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k2 k1 ha hs
      split at h
      · rename_i hk
        obtain ⟨hk, hcmp⟩ := hk
        subst hk
        simp only [Option.some.injEq] at h; subst h
        exact .elementOf (infer_sound hD hF S Γ a k1 ha) (infer_sound hD hF S Γ s (.set k1) hs)
          (cmp_of_kind hF hcmp)
      · cases h
    · cases h
  | .SubsetOf s u, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 hs hu
      split at h
      · rename_i hk
        obtain ⟨hk, hcmp⟩ := hk
        subst hk
        simp only [Option.some.injEq] at h; subst h
        exact .subsetOf (infer_sound hD hF S Γ s (.set k1) hs) (infer_sound hD hF S Γ u (.set k1) hu)
          (cmp_of_kind hF hcmp)
      · cases h
    · cases h
  | .SetUnion s u, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 hs hu
      split at h
      · rename_i hk
        obtain ⟨hk, hcmp⟩ := hk
        subst hk
        simp only [Option.some.injEq] at h; subst h
        exact .setUnion (infer_sound hD hF S Γ s (.set k1) hs) (infer_sound hD hF S Γ u (.set k1) hu)
          (cmp_of_kind hF hcmp)
      · cases h
    · cases h
  | .SetIntersection s u, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 hs hu
      split at h
      · rename_i hk
        obtain ⟨hk, hcmp⟩ := hk
        subst hk
        simp only [Option.some.injEq] at h; subst h
        exact .setInter (infer_sound hD hF S Γ s (.set k1) hs) (infer_sound hD hF S Γ u (.set k1) hu)
          (cmp_of_kind hF hcmp)
      · cases h
    · cases h
  | .SetDifference s u, k, h => by
    simp only [infer] at h
    split at h
    · rename_i k1 k2 hs hu
      split at h
      · rename_i hk
        obtain ⟨hk, hcmp⟩ := hk
        subst hk
        simp only [Option.some.injEq] at h; subst h
        exact .setDiff (infer_sound hD hF S Γ s (.set k1) hs) (infer_sound hD hF S Γ u (.set k1) hu)
          (cmp_of_kind hF hcmp)
      · cases h
    · cases h
  | .BVAnd a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvAnd (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVOr a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvOr (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVXor a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvXor (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVShiftLeft a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvShl (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVAShiftRight a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvAShr (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVLShiftRight a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        exact .bvLShr (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · cases h
  | .BVNarrowingCast a v, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w ha
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h; subst h
        exact .narrow (infer_sound hD hF S Γ a (.bv s w) ha) hv.1 hv.2
      · cases h
    · cases h
  | .BVWideningCast a v, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w ha
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h; subst h
        exact .widen (infer_sound hD hF S Γ a (.bv s w) ha) hv
      · cases h
    · cases h
  | .BVToInt a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w ha
      simp only [Option.some.injEq] at h; subst h
      exact .bv2int (infer_sound hD hF S Γ a (.bv s w) ha)
    · cases h
  | .IntToBV w s a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha
      split at h
      · rename_i hw
        simp only [Option.some.injEq] at h; subst h
        exact .int2bv (infer_sound hD hF S Γ a .int ha) hw
      · cases h
    · cases h
  | .BVNot a, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s w ha
      simp only [Option.some.injEq] at h; subst h
      exact .bvNot (infer_sound hD hF S Γ a (.bv s w) ha)
    · cases h
  | .FractionLiteral n d, k, h => by
    simp only [infer] at h
    split at h
    · rename_i hd
      simp only [Option.some.injEq] at h; subst h
      exact .frac hd
    · cases h
  | .BVLiteral s w x, k, h => by
    simp only [infer] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact .bvLit hc.1 hc.2.1 hc.2.2
    · cases h
  | .LessThan a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .lt (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvLt (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sLt (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rLt (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .GreaterThan a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .gt (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvGt (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sGt (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rGt (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .LessEquals a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .le (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvLe (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sLe (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rLe (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .GreaterEquals a b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .ge (infer_sound hD hF S Γ a .int ha) (infer_sound hD hF S Γ b .int hb)
    · rename_i s w s' w' ha hb
      split at h
      · rename_i hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Option.some.injEq] at h; subst h
        cases s
        · exact .bvGe (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
        · exact .sGe (infer_sound hD hF S Γ a (.bv _ w) ha) (infer_sound hD hF S Γ b (.bv _ w) hb)
      · cases h
    · rename_i ha hb
      simp only [Option.some.injEq] at h; subst h
      exact .rGe (infer_sound hD hF S Γ a .real ha) (infer_sound hD hF S Γ b .real hb)
    · cases h
  | .FunctionInvocation f [] args, k, h => by
    simp only [infer] at h
    split at h
    · rename_i s hs
      split at h
      · rename_i hargs
        obtain ⟨_, rfl⟩ := findSig_spec hs
        have hr := kind_spec h
        obtain ⟨hlen, hall⟩ := inferArgs_sound hD hF S Γ args _ hargs
        rw [← hr]
        exact .invoke hs (by simpa using hlen) hall
      · cases h
    · cases h
  | .FunctionInvocation f (_ :: _) args, k, h => by simp [infer] at h
  | .Application f args, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ks b hf
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc.1
        obtain ⟨hlen, hall⟩ := inferArgs_sound hD hF S Γ args _ hc.2
        exact .app hs (infer_sound hD hF S Γ f _ hf) hlen hall
      · cases h
    · cases h
  | .Assume p b, k, h => by
    simp only [infer] at h
    split at h
    · rename_i hc
      by_cases hp : infer D S Γ p = some .bool
      · exact .assume (infer_sound hD hF S Γ p .bool hp) (infer_sound hD hF S Γ b k h)
      · have hf : inferForall D S Γ p = true := by simpa [hp] using hc
        obtain ⟨x, T, q, rfl, hB, hq⟩ := inferForall_spec hF hf
        have : sizeOf q < sizeOf (Expr.Assume (.Forall [.Param x T] q) b) := by
          simp only [Expr.Assume.sizeOf_spec, Expr.Forall.sizeOf_spec]; omega
        exact .assumeAll hB (infer_sound hD hF S ((x, T) :: Γ) q .bool hq) (infer_sound hD hF S Γ b k h)
    · cases h
  | .ADT c [] args, k, h => by
    simp only [infer] at h
    split at h
    · rename_i d i fs hc
      split at h
      · rename_i hargs
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hlen, hall⟩ := inferArgs_sound hD hF S Γ args _ hargs
        exact .adt hc (by simpa using hlen) hall
      · cases h
    · cases h
  | .ADT c (_ :: _) args, k, h => by simp [infer] at h
  | .Tuple es, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ks hks
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨hlen, hall⟩ := inferList_sound hD hF S Γ es ks hks
        simp only [K.ty]
        exact .tuple (fragTy_of_kind hF hk) hlen hall
      · cases h
    · cases h
  | .TupleSelect e i, k, h => by
    simp only [infer] at h
    split at h
    · rename_i ks he
      split at h
      · rename_i hi
        have := infer_sound hD hF S Γ e _ he
        simp only [K.ty] at this
        exact .tupSel this hi (K.tys_nth ks _ k h)
      · cases h
    · cases h
  | .IsConstructor a c, k, h => by
    simp only [infer] at h
    split at h
    · rename_i d i fs hc
      split at h
      · rename_i ha
        simp only [Option.some.injEq] at h; subst h
        exact .isCons hc (infer_sound hD hF S Γ a _ ha)
      · cases h
    · cases h
  | .ADTSelector a x, k, h => by
    simp only [infer] at h
    split at h
    · rename_i d i j T hx
      split at h
      · rename_i ha
        rw [← kind_spec h]
        exact .sel hx (infer_sound hD hF S Γ a _ ha)
      · cases h
    · cases h
  | .Let _ _ _, k, h | .Lambda _ _, k, h
  | .Forall _ _, k, h | .UninterpretedCall _ _ _, k, h | .Error, k, h | .CharLiteral _, k, h
  | .FPLiteral _ _ _, k, h
  | .StringLiteral _, k, h | .UnitLiteral, k, h | .RoundNearestTiesToEven, k, h
  | .RoundNearestTiesToAway, k, h | .RoundTowardPositive, k, h | .RoundTowardNegative, k, h
  | .RoundTowardZero, k, h
  | .StringConcat _ _, k, h | .SubString _ _ _, k, h | .StringLength _, k, h
  | .FPEquals _ _, k, h | .FPAdd _ _ _, k, h
  | .FPSub _ _ _, k, h | .FPUMinus _, k, h | .FPFMA _ _ _ _, k, h | .FPMul _ _ _, k, h
  | .FPDiv _ _ _, k, h | .FPAbs _, k, h | .FPMax _ _, k, h | .FPMin _ _, k, h
  | .FPRound _ _, k, h | .Sqrt _ _, k, h | .FPCast _ _ _ _, k, h | .FPFromBinary _ _ _, k, h
  | .FPToBV _ _ _ _, k, h | .FPToReal _, k, h | .FPLessThan _ _, k, h | .FPGreaterThan _ _, k, h
  | .FPLessEquals _ _, k, h | .FPGreaterEquals _ _, k, h | .FPIsZero _, k, h
  | .FPIsInfinite _, k, h | .FPIsNaN _, k, h | .FPIsNegative _, k, h | .FPIsPositive _, k, h
  | .FPIsNormal _, k, h | .FPIsSubnormal _, k, h
  | .FiniteBag _ _, k, h | .BagAdd _ _, k, h | .MultiplicityInBag _ _, k, h
  | .BagIntersection _ _, k, h | .BagUnion _ _, k, h | .BagDifference _ _, k, h
  | .FiniteMap _ _ _ _, k, h
  | .MapMerge _ _ _, k, h => by
    simp [infer] at h

theorem inferAll_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ es : List Expr, inferAll D S Γ es = true → ∀ e ∈ es, HasTy D S Γ e .BooleanType
  | [], _ => fun e he => by cases he
  | a :: es, h => fun e he => by
    simp only [inferAll, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with he | he
    · rw [he]; exact infer_sound hD hF S Γ a .bool h.1
    · exact inferAll_sound hD hF S Γ es h.2 e he

theorem inferList_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (es : List Expr) (ks : K), inferList D S Γ es = some ks →
      es.length = (K.tys ks).length ∧ ∀ p ∈ es.zip (K.tys ks), HasTy D S Γ p.1 p.2
  | [], ks, h => by
    simp only [inferList, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun p hp => by cases hp⟩
  | e :: es, ks, h => by
    simp only [inferList] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hlen, hall⟩ := inferList_sound hD hF S Γ es ks' hks
      refine ⟨by simp [K.tys, hlen], fun p hp => ?_⟩
      rw [K.tys, List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]; exact infer_sound hD hF S Γ e k hk
      · exact hall p hp
    · cases h

theorem inferArgs_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (es : List Expr) (Ts : List Ty), inferArgs D S Γ es Ts = true →
      es.length = Ts.length ∧ ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2
  | [], [], _ => ⟨rfl, fun p hp => by cases hp⟩
  | [], _ :: _, h => by simp [inferArgs] at h
  | _ :: _, [], h => by simp [inferArgs] at h
  | e :: es, T :: Ts, h => by
    simp only [inferArgs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hsome, hk⟩, hrest⟩ := h
    obtain ⟨k, hek⟩ := Option.isSome_iff_exists.mp hsome
    have hT := kind_spec (hek ▸ hk).symm
    obtain ⟨hlen, hall⟩ := inferArgs_sound hD hF S Γ es Ts hrest
    refine ⟨by simp [hlen], fun p hp => ?_⟩
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp, hT]; exact infer_sound hD hF S Γ e k hek
    · exact hall p hp
end

/-! ## The datatypes of a certificate -/

/-- The datatypes that the declaration `dd0` declares, from those of `dd` on. -/
def declNames (dd0 : SmtDatatypeDecl) : SmtDatatypeDecl → List (native_String × SmtDatatypeDecl)
  | .nil => []
  | .cons s _ dd => (s, dd0) :: declNames dd0 dd

mutual
/-- The datatypes that the sort `T` mentions, each with its declaration. -/
def declsOfType : SmtType → List (native_String × SmtDatatypeDecl)
  | .Datatype _ dd => declNames dd dd ++ declsOfDecl dd
  | .FunType A B => declsOfType A ++ declsOfType B
  | .Set A => declsOfType A
  | _ => []

def declsOfDecl : SmtDatatypeDecl → List (native_String × SmtDatatypeDecl)
  | .nil => []
  | .cons _ d dd => declsOfDt d ++ declsOfDecl dd

def declsOfDt : SmtDatatype → List (native_String × SmtDatatypeDecl)
  | .null => []
  | .sum c d => declsOfCons c ++ declsOfDt d

def declsOfCons : SmtDatatypeCons → List (native_String × SmtDatatypeDecl)
  | .unit => []
  | .cons T c => declsOfType T ++ declsOfCons c
end

/-- The sorts that `t` mentions: those of its constants, and the datatypes of its constructors,
testers and selectors. -/
def typesOf : SmtTerm → List SmtType
  | .UConst _ T => [T]
  | .DtCons s dd _ | .DtSel s dd _ _ | .DtTester s dd _ => [.Datatype s dd]
  | .ite c a b => typesOf c ++ typesOf a ++ typesOf b
  | .set_empty T => [T]
  | .not a | .uneg a | .bvneg a | .bvnot a | .extract _ _ a | .zero_extend _ a
  | .sign_extend _ a | .set_singleton a | .ubv_to_int a | .sbv_to_int a
  | .int_to_bv _ a => typesOf a
  | .xor a b | .imp a b | .eq a b | .plus a b | .neg a b | .mult a b | .div a b | .mod a b
  | .lt a b | .gt a b | .leq a b | .geq a b | .and a b | .or a b | .Apply a b | .bvadd a b
  | .bvsub a b | .bvmul a b | .bvudiv a b | .bvurem a b | .bvult a b | .bvugt a b | .bvule a b
  | .bvuge a b | .qdiv a b | .bvsdiv a b | .bvsrem a b | .bvsmod a b | .bvslt a b | .bvsgt a b
  | .bvsle a b | .bvsge a b | .bvand a b | .bvor a b | .bvxor a b | .bvshl a b | .bvashr a b
  | .bvlshr a b | .set_union a b | .set_inter a b | .set_minus a b | .set_member a b
  | .set_subset a b | .select a b => typesOf a ++ typesOf b
  | .store a b c => typesOf a ++ typesOf b ++ typesOf c
  | _ => []

/-- The fields of a constructor of the datatype `s`, of index `i`, from the field of index `j`
on. -/
def fieldsOfCons (tl : List native_String) (s : native_String) (i : Nat) :
    SmtDatatypeCons → Nat → List (Id × Ty)
  | .unit, _ => []
  | .cons U c, j => (fieldName s i j, tyOf tl U) :: fieldsOfCons tl s i c (j + 1)

/-- The constructors of the datatype `s`, from the constructor of index `i` on. -/
def ctorsOfDt (tl : List native_String) (s : native_String) :
    SmtDatatype → Nat → List (Id × List (Id × Ty))
  | .null, _ => []
  | .sum c d, i => (ctorName s i, fieldsOfCons tl s i c 0) :: ctorsOfDt tl s d (i + 1)

/-- The datatype `p.1` of the declaration `p.2`, with the names that its constructors and their
fields are read with. -/
def dataOfDecl (tl : List native_String) (p : native_String × SmtDatatypeDecl) : Data where
  name := idOf p.1
  decl := p.2
  ctors := ctorsOfDt tl p.1 (__smtx_dt_resolve (__smtx_dd_lookup p.1 p.2) p.2) 0
  tuple := tl.contains p.1

/-- The datatypes that the terms `ts` and the sorts `Ts` mention. -/
def datasOf (tl : List native_String) (ts : List SmtTerm) (Ts : List SmtType) : List Data :=
  ((ts.flatMap typesOf ++ Ts).flatMap declsOfType).eraseDups.map (dataOfDecl tl)

/-- The datatypes are as the bridge asks (`DataOk`). -/
def dataCheck (D : List Data) : Bool :=
  decide (D.map (·.name)).Nodup &&
    decide (D.flatMap fun d => d.ctors.map (·.1)).Nodup &&
    decide (D.flatMap fun d => d.ctors.flatMap fun c => c.2.map (·.1)).Nodup &&
    (D.all fun d => d.ctors.all fun c => c.2.all fun f =>
      (kind D f.2).isSome && (kind D f.2).all K.isFo) &&
    D.all fun d =>
      decide (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl =
        sumT D d.ctors) &&
      __smtx_type_wf (.Datatype (nm d.name) d.decl) &&
      (!d.tuple || d.ctors.length == 1)

theorem foData_of_check {D : List Data} (h : dataCheck D = true) : FoData D := by
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro d hd c hc f hf'
  obtain ⟨h1, h2⟩ := h.1.2 d hd c hc f hf'
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
  rw [hk] at h2
  exact fo_of_kind hk h2

theorem dataOk_of_check {D : List Data} (h : dataCheck D = true) : DataOk D := by
  have hF := foData_of_check h
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hc⟩, hs⟩, hf⟩, hr⟩ := h
  exact
    { nodup := hn
      ctors := hc
      sels := hs
      fields := fun d hd c hc f hf' => fragTy_of_kind hF (hf d hd c hc f hf').1
      resolved := fun d hd => (hr d hd).1.1
      wf := fun d hd => (hr d hd).1.2
      tuples := fun d hd ht => by simpa [ht] using (hr d hd).2 }

/-- The constructors of the datatype `d`, as those of a program. -/
def ctorsOfData (d : Data) : List Constructor :=
  d.ctors.map fun c => .Constructor c.1 d.name (c.2.map fun f => .Param f.1 f.2)

theorem lookup_ctor_data (name : Id) (rest : List Constructor) (c : Id) :
    ∀ cs : List (Id × List (Id × Ty)),
      lookup_ctor ((cs.map fun k => Constructor.Constructor k.1 name
        (k.2.map fun f => .Param f.1 f.2)) ++ rest) c =
      match lookupIdx c cs with
      | some r => .Ok (.Constructor c name (r.2.map fun f => .Param f.1 f.2))
      | none => lookup_ctor rest c
  | [] => by simp [lookupIdx]
  | k :: cs => by
    rw [List.map_cons, List.cons_append, lookup_ctor]
    by_cases hk : c = k.1
    · subst hk
      simp [lookupIdx]
    · rw [dite_eq_right_of_eq_false (eq_false hk), lookup_ctor_data name rest c cs]
      have hk' : ¬k.1 = c := fun e => hk e.symm
      simp only [lookupIdx, hk', ↓reduceIte]
      cases lookupIdx c cs <;> rfl

theorem lookup_ctor_of : ∀ {D : List Data} {c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)},
    findCtor D c = some (d, i, fs) →
    lookup_ctor (D.flatMap ctorsOfData) c =
      .Ok (.Constructor c d.name (fs.map fun f => .Param f.1 f.2))
  | [], _, _, _, _, h => by cases h
  | a :: D, c, d, i, fs, h => by
    rw [List.flatMap_cons, ctorsOfData, lookup_ctor_data]
    simp only [findCtor, List.findSome?_cons, ctorIn] at h
    cases hl : lookupIdx c a.ctors with
    | some r =>
      simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | none =>
      simp only [hl, Option.map_none] at h
      exact lookup_ctor_of h

theorem findCtor_of_lookup : ∀ {D : List Data} {c : Id} {k : Constructor},
    lookup_ctor (D.flatMap ctorsOfData) c = .Ok k → ∃ d i fs, findCtor D c = some (d, i, fs)
  | [], _, _, h => by simp [lookup_ctor] at h
  | a :: D, c, k, h => by
    rw [List.flatMap_cons, ctorsOfData, lookup_ctor_data] at h
    simp only [findCtor, List.findSome?_cons, ctorIn]
    cases hl : lookupIdx c a.ctors with
    | some r => exact ⟨a, r.1, r.2, by simp⟩
    | none =>
      simp only [hl] at h
      simpa [findCtor, ctorIn] using findCtor_of_lookup h

theorem lookup_sort_of : ∀ {D : List Data} {d : Data}, d ∈ D →
    lookup_sort (D.map fun d => ADTSort.Sort d.name [] none none) d.name =
      .Ok (.Sort d.name [] none none)
  | [], _, h => by cases h
  | a :: D, d, h => by
    rw [List.map_cons, lookup_sort]
    by_cases hn : d.name = a.name
    · rw [dite_eq_left_of_eq_true (eq_true hn), hn]
    · rw [dite_eq_right_of_eq_false (eq_false hn)]
      rcases List.mem_cons.mp h with rfl | h'
      · exact absurd rfl hn
      · exact lookup_sort_of h'

/-! ## Refinements of the fields -/

/-- A refinement of a field of a constructor: the constructor, the field, and the variable and the
predicate of the refinement. -/
abbrev Refinement := Id × Id × Id × Expr

/-- The type of the field `f` of the constructor `c`, of type `T` in its datatype, as the program
of the refinements `R` has it: refined when `R` refines it. -/
def refineTy (R : List Refinement) (c f : Id) (T : Ty) : Ty :=
  match R.find? (fun r => r.1 == c && r.2.1 == f) with
  | some (_, _, y, q) => .RefinementType y T q
  | none => T

/-- The parameters of the constructor `c` of fields `fs`, with the refinements `R`. -/
def refineParams (R : List Refinement) (c : Id) (fs : List (Id × Ty)) : List Param :=
  fs.map fun f => .Param f.1 (refineTy R c f.1 f.2)

theorem fieldParams_refine (R : List Refinement) (c : Id) :
    ∀ fs : List (Id × Ty), List.Forall₂ FieldParam (refineParams R c fs) fs
  | [] => .nil
  | f :: fs => by
    refine .cons ⟨rfl, ?_⟩ (fieldParams_refine R c fs)
    unfold refineTy
    split
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl rfl

theorem refineParams_nil (c : Id) (fs : List (Id × Ty)) :
    refineParams [] c fs = fs.map fun f => .Param f.1 f.2 := by
  simp [refineParams, refineTy]

/-- The constructors of the datatype `d`, as those of the program of the refinements `R`. -/
def ctorsOfDataR (R : List Refinement) (d : Data) : List Constructor :=
  d.ctors.map fun c => .Constructor c.1 d.name (refineParams R c.1 c.2)

theorem ctorsOfDataR_nil : ctorsOfDataR [] = ctorsOfData := by
  funext d
  simp [ctorsOfDataR, ctorsOfData, refineParams_nil]

theorem lookup_ctor_dataR (R : List Refinement) (name : Id) (rest : List Constructor) (c : Id) :
    ∀ cs : List (Id × List (Id × Ty)),
      lookup_ctor ((cs.map fun k => Constructor.Constructor k.1 name
        (refineParams R k.1 k.2)) ++ rest) c =
      match lookupIdx c cs with
      | some r => .Ok (.Constructor c name (refineParams R c r.2))
      | none => lookup_ctor rest c
  | [] => by simp [lookupIdx]
  | k :: cs => by
    rw [List.map_cons, List.cons_append, lookup_ctor]
    by_cases hk : c = k.1
    · subst hk
      simp [lookupIdx]
    · rw [dite_eq_right_of_eq_false (eq_false hk), lookup_ctor_dataR R name rest c cs]
      have hk' : ¬k.1 = c := fun e => hk e.symm
      simp only [lookupIdx, hk', ↓reduceIte]
      cases lookupIdx c cs <;> rfl

theorem lookup_ctor_ofR (R : List Refinement) :
    ∀ {D : List Data} {c : Id} {d : Data} {i : Nat} {fs : List (Id × Ty)},
    findCtor D c = some (d, i, fs) →
    lookup_ctor (D.flatMap (ctorsOfDataR R)) c = .Ok (.Constructor c d.name (refineParams R c fs))
  | [], _, _, _, _, h => by cases h
  | a :: D, c, d, i, fs, h => by
    rw [List.flatMap_cons, ctorsOfDataR, lookup_ctor_dataR]
    simp only [findCtor, List.findSome?_cons, ctorIn] at h
    cases hl : lookupIdx c a.ctors with
    | some r =>
      simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | none =>
      simp only [hl, Option.map_none] at h
      exact lookup_ctor_ofR R h

theorem findCtor_of_lookupR (R : List Refinement) : ∀ {D : List Data} {c : Id} {k : Constructor},
    lookup_ctor (D.flatMap (ctorsOfDataR R)) c = .Ok k → ∃ d i fs, findCtor D c = some (d, i, fs)
  | [], _, _, h => by simp [lookup_ctor] at h
  | a :: D, c, k, h => by
    rw [List.flatMap_cons, ctorsOfDataR, lookup_ctor_dataR] at h
    simp only [findCtor, List.findSome?_cons, ctorIn]
    cases hl : lookupIdx c a.ctors with
    | some r => exact ⟨a, r.1, r.2, by simp⟩
    | none =>
      simp only [hl] at h
      simpa [findCtor, ctorIn] using findCtor_of_lookupR R h

/-! ## The program and the query of a certificate -/

/-- The sort of the function that the head `f` of an application applies. -/
def headTy : SmtTerm → SmtType
  | .Apply f _ => headTy f
  | .UConst _ T => T
  | _ => .None

/-- The sort of the results of a function of sort `T` with `n` parameters. -/
def resultTy : Nat → SmtType → SmtType
  | 0, T => T
  | n + 1, .FunType _ R => resultTy n R
  | _ + 1, _ => .None

mutual
/-- The type of a function value that the hints name. -/
def fnTy (tl : List native_String) : FnTy → Ty
  | .base T => tyOf tl T
  | .fn as b => .FunctionType (fnTys tl as) (fnTy tl b)
  | .set a => .SetType (fnTy tl a)
/-- The types of `fnTy`. -/
def fnTys (tl : List native_String) : List FnTy → List Ty
  | [] => []
  | a :: as => fnTy tl a :: fnTys tl as
end

/-- The variables that the hints name as function values, with their types. -/
def fnVars (tl : List native_String) (fns : FnHints) : List (native_String × Ty) :=
  fns.vars.map fun p => (p.1, fnTy tl p.2)

/-- The functions that the hints name as dispatchers, with the types of the functions that they
apply. -/
def fnApps (tl : List native_String) (fns : FnHints) : List (native_String × Ty) :=
  fns.apps.map fun p => (p.1, fnTy tl p.2)

/-- The functions that the hints name as those of the failures of applications, with the types
of the functions whose applications they are about. -/
def fnFails (tl : List native_String) (fns : FnHints) : List (native_String × Ty) :=
  fns.fails.map fun p => (p.1, fnTy tl p.2)

/-- The functions that the hints name as the orders of the function values of a type, which
lambdas capture, with that type. -/
def fnOrds (tl : List native_String) (fns : FnHints) : List (native_String × Ty) :=
  fns.ords.map fun p => (p.1, fnTy tl p.2)

/-- The signature of the function that the equation `e` defines. -/
def sigOf (e : Equation) : Sig :=
  match __eo_to_smt e.term with
  | .eq lhs _ =>
    { name := backHead lhs
      params := e.params.map fun p => (idOf p.1, ((fnVars e.tuples e.fns).lookup p.1).getD (tyOf e.tuples p.2)),
      ret := tyOf e.tuples (resultTy e.params.length (headTy lhs)) }
  | _ => { name := "", params := [], ret := .UnitType }

/-- The constants that the body of the equation `e` mentions other than its parameters, as
the function of an application, and the variables that it captures (`Equation.locals`): the
functions of no parameters that it calls. -/
def globalsOf (e : Equation) : List (native_String × SmtType) :=
  match __eo_to_smt (e.source.getD e.term) with
  | .eq _ rhs => ((consts rhs).filter fun p =>
      !e.params.contains p && !e.locals.contains (idOf p.1)).eraseDups
  | _ => []

/-- The body of the function that the equation `e` defines, with its assumptions when the
equation has its source, and the calls of the functions of no parameters that it mentions
(`globalsOf`). -/
def bodyOf (e : Equation) : Expr :=
  match __eo_to_smt (e.source.getD e.term) with
  | .eq _ rhs =>
    backG e.tuples
      { apps := e.fns.apps.map fun p => idOf p.1
        vars := (fnVars e.tuples e.fns).map fun p => (idOf p.1, p.2) }
      ((globalsOf e).map Prod.fst) rhs
  | _ => .Error

/-- The function that the equation `e` defines. -/
def funOf (e : Equation) : FunDef :=
  .FunDef (sigOf e).name [] ((sigOf e).params.map Prod.fst) (bodyOf e)

/-- The signatures of the functions that the equations define. -/
def sigsOf (eqs : List Equation) : List Sig := eqs.map sigOf

/-- The sorts of the parameters of a function of sort `T`. -/
def argSorts : SmtType → List SmtType
  | .FunType A R => A :: argSorts R
  | _ => []

/-- The signature of a function that no equation defines, of the constant `h`: its parameters are
named after their positions. -/
def freeSig (tl : List native_String) (h : native_String × SmtType) : Sig where
  name := idOf h.1
  params := ((List.range (argSorts h.2).length).zip (argSorts h.2)).map fun p =>
    ("@p" ++ toString p.1, tyOf tl p.2)
  ret := tyOf tl (resultTy (argSorts h.2).length h.2)

/-- The signature of the constant `h` that no equation defines: that of a function that applies
the function values of a type, where `apps` gives it one, whose first parameter is the function
value, and that of `freeSig` otherwise. -/
def freeSigH (tl : List native_String) (apps : List (native_String × Ty))
    (h : native_String × SmtType) (fails : List (native_String × Ty) := [])
    (ords : List (native_String × Ty) := []) : Sig :=
  match apps.lookup h.1 with
  | some (.FunctionType As B) =>
    { name := idOf h.1
      params := ("@p0", .FunctionType As B) ::
        ((List.range As.length).zip As).map fun p => ("@p" ++ toString (p.1 + 1), p.2)
      ret := B
      app := true }
  | _ =>
    match fails.lookup h.1 with
    | some (.FunctionType As B) =>
      { name := idOf h.1
        params := ("@p0", .FunctionType As B) ::
          ((List.range As.length).zip As).map fun p => ("@p" ++ toString (p.1 + 1), p.2)
        ret := .BooleanType
        fail := true }
    | _ =>
      match ords.lookup h.1 with
      | some (.FunctionType As B) =>
        { name := idOf h.1
          params := [("@p0", .FunctionType As B)]
          ret := .IntegerType
          ord := true }
      | _ => freeSig tl h

/-- The definition `(= c rhs)` of `c` among the steps. -/
def defOf (r : TermSteps) (c : SmtTerm) : Option SmtTerm :=
  r.fresh.findSome? fun st => match st with
    | .define c' rhs => if __eo_to_smt c' = c then some (__eo_to_smt rhs) else none
    | _ => none

/-- The functions of the failures of the applications of lambdas: those of the definitions of
the two constants of a witness that two lambdas differ, `(=> g (or (not (= fa fb)) …))`. -/
def failHeads (r : TermSteps) : List (native_String × SmtType) :=
  (r.facts.map __eo_to_smt).flatMap fun φ => match φ with
    | .imp _ (.or (.not (.eq fa fb)) (.or (.and (.not _) _) (.Boolean false))) =>
      ([defOf r fa, defOf r fb].filterMap id).flatMap heads
    | _ => []

/-- The functions that the hints name as those of the failures of the applications of the
function values of a type. Their sorts are not read: their signatures are from the types of the
hints (`freeSigH`). -/
def failHints (r : TermSteps) : List (native_String × SmtType) :=
  (fnFails r.tuples r.fns).filterMap fun p => match p.2 with
    | .FunctionType _ _ => some (p.1, SmtType.Bool)
    | _ => none

/-- The functions that the hints name as dispatchers. Their sorts are not read: their signatures
are from the types of the hints (`freeSigH`). The query may not apply the function values of a
type that only the facts do, as the typing of a function value does. -/
def appHints (r : TermSteps) : List (native_String × SmtType) :=
  (fnApps r.tuples r.fns).filterMap fun p => match p.2 with
    | .FunctionType _ _ => some (p.1, SmtType.Bool)
    | _ => none

/-- The functions that the hints name as the orders of function values. Their sorts are not
read: their signatures are from the types of the hints (`freeSigH`). Only the facts apply them. -/
def ordHints (r : TermSteps) : List (native_String × SmtType) :=
  (fnOrds r.tuples r.fns).filterMap fun p => match p.2 with
    | .FunctionType _ _ => some (p.1, SmtType.Bool)
    | _ => none

/-- The signatures of the functions that the query and the equations of `r` call and that no
equation defines, those that only the assumptions of a body call (in the equation's source)
and those of no parameters that the bodies mention as constants included (`globalsOf`).
Nothing is known of them: the theorems hold whatever their bodies or their graphs are, among
those of their types. -/
def freeSigs (r : TermSteps) : List Sig :=
  let hs := ((r.query.map __eo_to_smt ++ r.equations.flatMap fun e =>
        __eo_to_smt e.term :: (e.source.map __eo_to_smt).toList).flatMap heads ++
      r.equations.flatMap globalsOf ++ failHeads r).eraseDups
  ((hs ++ (failHints r ++ appHints r ++ ordHints r).filter fun p => hs.all (·.1 != p.1)).filter fun h =>
    (sigsOf r.equations).all fun s => s.name != idOf h.1).map
      (freeSigH r.tuples (fnApps r.tuples r.fns) · (fnFails r.tuples r.fns) (fnOrds r.tuples r.fns))

/-- No function of an equation is a dispatcher. -/
theorem sigOf_app (e : Equation) : (sigOf e).app = false := by
  unfold sigOf
  split <;> rfl

/-- No function of an equation says where applications fail. -/
theorem sigOf_fail (e : Equation) : (sigOf e).fail = false := by
  unfold sigOf
  split <;> rfl

/-- No function of an equation orders function values. -/
theorem sigOf_ord (e : Equation) : (sigOf e).ord = false := by
  unfold sigOf
  split <;> rfl

/-- No function that no equation defines orders function values, without hints of those. -/
theorem freeSigs_ord {r : TermSteps} (hr : r.fns.ords = []) :
    ∀ s ∈ freeSigs r, s.ord = false := by
  intro s hs
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
  simp only [freeSigH, fnOrds, hr, List.map_nil, List.lookup_nil]
  repeat' split
  all_goals first | rfl | (unfold freeSig; rfl)

/-- No function that no equation defines is a dispatcher. -/
theorem freeSigs_app {r : TermSteps} (hr : r.fns.apps = []) :
    ∀ s ∈ freeSigs r, s.app = false := by
  intro s hs
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
  simp only [freeSigH, fnApps, hr, List.map_nil, List.lookup_nil]
  repeat' split
  all_goals first | rfl | (unfold freeSig; rfl)

/-- The signatures of the functions of `r`: those that its equations define, then the others. -/
def sigsR (r : TermSteps) : List Sig := sigsOf r.equations ++ freeSigs r

/-- No function that no equation defines says where applications fail, without hints of
those. -/
theorem freeSigs_fail {r : TermSteps} (hr : r.fns.fails = []) :
    ∀ s ∈ freeSigs r, s.fail = false := by
  intro s hs
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
  simp only [freeSigH, fnFails, hr, List.map_nil, List.lookup_nil]
  repeat' split
  all_goals first | rfl | (unfold freeSig; rfl)

/-- No function of `r` is a dispatcher. -/
theorem sigsR_app {r : TermSteps} (hr : r.fns.apps = []) : NoApp (sigsR r) := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
    exact sigOf_app e
  · exact freeSigs_app hr s hs

/-- The sorts of the functions that no equation defines (`freeSigs`): those that the query and
the equations apply, the functions of no parameters that the bodies mention, those of the
failures of applications, and those that the hints name (`failHints`, `appHints`, `ordHints`),
as the facts apply them. Their signatures may mention datatypes that no term of the equations,
the base clauses or the query has. -/
def freeSorts (r : TermSteps) : List SmtType :=
  let hs := ((r.query.map __eo_to_smt ++ r.equations.flatMap fun e =>
        __eo_to_smt e.term :: (e.source.map __eo_to_smt).toList).flatMap heads ++
      r.equations.flatMap globalsOf ++ failHeads r)
  let names := (failHints r ++ appHints r ++ ordHints r).map (·.1)
  let hinted := if names.isEmpty then [] else
    ((r.facts.map __eo_to_smt).flatMap fun t => heads t ++ consts t).filter fun p =>
      names.contains p.1
  ((hs ++ hinted).map (·.2)).eraseDups

/-- The datatypes of the certificate: those that its equations, with the sorts of their
parameters, its base clauses and its query mention, and those of the sorts of the functions that
no equation defines (`freeSorts`). -/
def dataOf (r : TermSteps) : List Data :=
  datasOf r.tuples
    ((r.equations.flatMap fun e =>
        __eo_to_smt e.term :: (e.source.map __eo_to_smt).toList) ++
      (r.base ++ r.query).map __eo_to_smt)
    (r.equations.flatMap (fun e => e.params.map (·.2)) ++ freeSorts r)

/-- The program of the functions that the equations define, with the datatypes `D`, which have no
type parameters and no invariants. -/
def programOf (D : List Data) (eqs : List Equation) : Program :=
  .Program (eqs.map funOf) (D.flatMap ctorsOfData) (D.map fun d => .Sort d.name [] none none) []
    .NoFunctionEquality .PartialFunctions

theorem progData_programOf (D : List Data) (eqs : List Equation) :
    ProgData D (programOf D eqs) := by
  simp only [programOf, ProgData]
  exact ⟨fun c d i fs h => ⟨⟨_, lookup_ctor_of h, fieldParams_map fs⟩,
      lookup_sort_of (findCtor_spec h).1⟩,
    fun c k h => findCtor_of_lookup h⟩

/-- The functions of the signatures `U`, with the bodies `bodies`. -/
def freeDefs (U : List Sig) (bodies : List Expr) : List FunDef :=
  (U.zip bodies).map fun p => .FunDef p.1.name [] (p.1.params.map Prod.fst) p.2

/-- The bodies `bodies` of the functions of `U` are of their types, where the functions have the
signatures `S`, or the graph `G` answers their calls with values of their types. -/
def FreeBodies (G : Graph) (D : List Data) (S U : List Sig) (bodies : List Expr) : Prop :=
  bodies.length = U.length ∧ ∀ p ∈ U.zip bodies,
    (G p.1.name = none ∧ HasTy D S p.1.params p.2 p.1.ret) ∨ GraphTy G D p.1

/-- The program of the functions that the equations define, then of the functions `extra`, with
the datatypes `D`. -/
def programWith (D : List Data) (eqs : List Equation) (extra : List FunDef) : Program :=
  .Program (eqs.map funOf ++ extra) (D.flatMap ctorsOfData)
    (D.map fun d => .Sort d.name [] none none) [] .NoFunctionEquality .PartialFunctions

/-- `programWith` where the fields of the constructors have the refinements `R`, which compares
function values as `fe` says: not at all unless it is given, or by their values. -/
def programWithR (D : List Data) (R : List Refinement) (eqs : List Equation)
    (extra : List FunDef) (fe : FunctionEquality := .NoFunctionEquality) : Program :=
  .Program (eqs.map funOf ++ extra) (D.flatMap (ctorsOfDataR R))
    (D.map fun d => .Sort d.name [] none none) [] fe .PartialFunctions

theorem programWithR_nil (D : List Data) (eqs : List Equation) (extra : List FunDef) :
    programWithR D [] eqs extra = programWith D eqs extra := by
  simp [programWithR, programWith, ctorsOfDataR_nil]

theorem progData_programWithR (D : List Data) (R : List Refinement) (eqs : List Equation)
    (extra : List FunDef) (fe : FunctionEquality := .NoFunctionEquality) :
    ProgData D (programWithR D R eqs extra fe) := by
  simp only [programWithR, ProgData]
  exact ⟨fun c d i fs h => ⟨⟨_, lookup_ctor_ofR R h, fieldParams_refine R c fs⟩,
      lookup_sort_of (findCtor_spec h).1⟩,
    fun c k h => findCtor_of_lookupR R h⟩

theorem progPlain_programWith (D : List Data) (eqs : List Equation) (extra : List FunDef) :
    ProgPlain D (programWith D eqs extra) := by
  simp only [programWith, ProgPlain]
  exact fun c d i fs h => lookup_ctor_of h

theorem programWith_nil (D : List Data) (eqs : List Equation) :
    programWith D eqs [] = programOf D eqs := by
  simp [programWith, programOf]

theorem progData_programWith (D : List Data) (eqs : List Equation) (extra : List FunDef) :
    ProgData D (programWith D eqs extra) := by
  simp only [programWith, ProgData]
  exact ⟨fun c d i fs h => ⟨⟨_, lookup_ctor_of h, fieldParams_map fs⟩,
      lookup_sort_of (findCtor_spec h).1⟩,
    fun c k h => findCtor_of_lookup h⟩

/-- The free variables of the clauses `base`: their constants, other than the functions of `S`. -/
def varsOf (tl : List native_String) (fv : List (native_String × Ty)) (S : List Sig)
    (base : List Term) : List (Id × Ty) :=
  (((base.flatMap fun t => consts (__eo_to_smt t)).eraseDups.map
    fun p => (idOf p.1, (fv.lookup p.1).getD (tyOf tl p.2))).filter fun p =>
      S.all fun s => p.1 != s.name)

/-- The names of the functions of `r` that apply function values, and its variables that are
function values, with their types. -/
def appIds (r : TermSteps) : BackHints :=
  { apps := r.fns.apps.map fun p => idOf p.1
    vars := (fnVars r.tuples r.fns).map fun p => (idOf p.1, p.2) }

/-- The query: the expressions that the clauses `query` read as, which are the base clauses with
the assumptions of the source expressions marked (`TermSteps.query`). -/
def queryOf (tl : List native_String) (al : BackHints) (query : List Term) : List Expr :=
  query.map fun t => back tl al (__eo_to_smt t)

/-- The signatures `S` are of the fragment, with distinct names. -/
def sigCheck (D : List Data) (S : List Sig) : Bool :=
  decide (S.map Sig.name).Nodup && S.all fun s =>
    (kind D s.ret).isSome && decide (s.params.map Prod.fst).Nodup &&
      s.params.all fun p => (kind D p.2).isSome && S.all fun s' => p.1 != s'.name

/-- The equation `e` is the translation of the function read from it, whose body is typed. -/
def eqCheck (D : List Data) (S : List Sig) (e : Equation) : Bool :=
  let s := sigOf e
  decide (e.params = ptys D s.params) &&
    decide (__eo_to_smt e.term = .eq
      (spine (.UConst (nm s.name) (s.toDef D).ty)
        ((ptys D s.params).map fun q => .UConst q.1 q.2))
      (tr D S s.params (bodyOf e))) &&
    (kind D s.ret).isSome && decide (infer D S s.params (bodyOf e) = kind D s.ret)

/-- The variables `Γ` are of the fragment, and named after no function of `S`. -/
def varsCheck (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Bool :=
  Γ.all fun p => (kind D p.2).isSome && S.all fun s => p.1 != s.name

/-- Whether `p` is an assumption of the query (`Formula`): a Boolean, or the universal
quantifier of parameters of types of `bindsTy`, of distinct names, named after no function, over
a Boolean. -/
def formulaCheck (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Forall [.Param x T] b =>
    bindsTy D T && S.all (fun s => x != s.name) &&
      decide (Unreserved (nm x)) && decide (infer D S ((x, T) :: Γ) b = some .bool)
  | .Forall ps b =>
    let qs := paramPairs ps
    !qs.isEmpty && decide (qs.map Prod.fst).Nodup &&
      qs.all (fun p => bindsTy D p.2 && S.all (fun s => p.1 != s.name) &&
        decide (Unreserved (nm p.1))) &&
      decide (infer D S (qs ++ Γ) b = some .bool)
  | p => decide (infer D S Γ p = some .bool)

mutual
/-- The expression of the fragment of the expression `e` of the query (`QTy`), if it is one. -/
def inferQ (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Expr) : Option Expr :=
  if infer D S Γ e = some .bool then some e else
  match e with
  | .Assume p b => if formulaCheck D S Γ p then inferQ D S Γ b else none
  | .IfExpr c a b =>
    if infer D S Γ c = some .bool then
      match inferQ D S Γ a, inferQ D S Γ b with
      | some a', some b' => some (.IfExpr c a' b')
      | _, _ => none
    else none
  | .And es => (inferQs D S Γ es).map .And
  | .Or es => (inferQs D S Γ es).map .Or
  | .Not a => (inferQ D S Γ a).map .Not
  | _ => none

/-- The expressions of the fragment of the expressions `es` of the query, if they are some. -/
def inferQs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es =>
    match inferQ D S Γ e, inferQs D S Γ es with
    | some e', some es' => some (e' :: es')
    | _, _ => none
end

/-- Each expression of the query is of `QTy`, and each base clause is the translation of one,
which leaves its assumptions out, or of a condition of its assumptions that holds where it is
true, which is a Boolean of the fragment. -/
def baseCheck (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (base query : List Term) :
    Bool :=
  (query.all fun s => (inferQ D S Γ (back tl al (__eo_to_smt s))).isSome) &&
    base.all fun t => query.any fun s =>
      decide (__eo_to_smt t = tr D S Γ (back tl al (__eo_to_smt s))) ||
        (condsE (back tl al (__eo_to_smt s))).any fun p =>
          decide (infer D S Γ p = some .bool) && decide (__eo_to_smt t = tr D S Γ p)

/-- The equations and the base clauses of `r` are the translations of the program and of the
query read from them, which are of the fragment, with the datatypes that they mention. -/
def sourceCheck (r : TermSteps) : Bool :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  dataCheck D && sigCheck D S && r.equations.all (eqCheck D S) && varsCheck D S Γ &&
    baseCheck r.tuples (appIds r) D S Γ r.base r.query

theorem sigOk_of_check {D : List Data} (hD : DataOk D) (hF : FoData D) {S : List Sig}
    (h : sigCheck D S = true) : SigOk D S := by
  simp only [sigCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨hnd, hall⟩ := h
  exact
    { data := hD
      params := fun s hs p hp => fragTy_of_kind hF ((hall s hs).2 p hp).1
      ret := fun s hs => fragTy_of_kind hF (hall s hs).1.1
      nodup := hnd
      pnodup := fun s hs => (hall s hs).1.2
      fresh := fun s hs p hp s' hs' => ((hall s hs).2 p hp).2 s' hs' }

/-- The program of the equations has the function of each, when their names are distinct. -/
theorem lookup_funOf : ∀ {eqs : List Equation}, ((sigsOf eqs).map Sig.name).Nodup →
    ∀ e ∈ eqs, lookup_fun (eqs.map funOf) (sigOf e).name = .Ok (funOf e)
  | [], _, e, he => by cases he
  | a :: eqs, hnd, e, he => by
    simp only [sigsOf, List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, lookup_fun]
    rcases List.mem_cons.mp he with rfl | he
    · simp [funOf]
    · have hne : (sigOf e).name ≠ (sigOf a).name := fun heq =>
        hnd.1 (heq ▸ List.mem_map_of_mem (List.mem_map_of_mem he))
      show (if _h : (sigOf e).name = (sigOf a).name then _ else _) = _
      split
      · rename_i heq; exact absurd heq hne
      · exact lookup_funOf hnd.2 e he

theorem lookup_fun_append_left {f : Id} {fd : FunDef} :
    ∀ {l : List FunDef} (l' : List FunDef), lookup_fun l f = .Ok fd →
      lookup_fun (l ++ l') f = .Ok fd
  | [], _, h => by rw [lookup_fun] at h; cases h
  | (.FunDef g _ _ _) :: l, l', h => by
    rw [List.cons_append, lookup_fun]
    rw [lookup_fun] at h
    split
    · rename_i hg; rw [dite_eq_left_of_eq_true (eq_true hg)] at h; exact h
    · rename_i hg; rw [dite_eq_right_of_eq_false (eq_false hg)] at h
      exact lookup_fun_append_left l' h

/-- The name of the function `fd`. -/
def fdName : FunDef → Id
  | .FunDef g _ _ _ => g

theorem lookup_fun_append_right {f : Id} :
    ∀ {l : List FunDef} (l' : List FunDef), (∀ fd ∈ l, fdName fd ≠ f) →
      lookup_fun (l ++ l') f = lookup_fun l' f
  | [], _, _ => rfl
  | (.FunDef g tps ps b) :: l, l', h => by
    rw [List.cons_append, lookup_fun]
    have hg : f ≠ g := fun hfg => h _ (.head _) (by simp [fdName, hfg])
    rw [dite_eq_right_of_eq_false (eq_false hg)]
    exact lookup_fun_append_right l' fun fd hfd => h fd (.tail _ hfd)

theorem lookup_freeDefs : ∀ {U : List Sig} {bodies : List Expr}, (U.map Sig.name).Nodup →
    ∀ p ∈ U.zip bodies, lookup_fun (freeDefs U bodies) p.1.name =
      .Ok (.FunDef p.1.name [] (p.1.params.map Prod.fst) p.2)
  | [], _, _, p, hp => by cases hp
  | _ :: _, [], _, p, hp => by cases hp
  | s :: U, b :: bodies, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [freeDefs, List.zip_cons_cons, List.map_cons, lookup_fun]
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have hne : p.1.name ≠ s.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map_of_mem (List.of_mem_zip hp).1)
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      exact lookup_freeDefs hnd.2 p hp

variable {G : Graph} {O : Oracle} {D : List Data}

/-- What the check gives for a function of the equations, in a program that has the functions
`extra` after them and the refinements `R`. -/
theorem eqCheck_specR (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation}
    (he : e ∈ eqs) (h : eqCheck D (sigsOf eqs ++ U) e = true) (hG : G (sigOf e).name = none)
    {fe : FunctionEquality} :
    EqFor G (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) (sigOf e) e := by
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  refine ⟨bodyOf e,
    ⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩, ?_, hp, ht⟩
  rw [kind_spec hk]
  exact infer_sound hD hF _ _ _ k (hi.trans hk)

theorem eqCheck_spec (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation}
    (he : e ∈ eqs) (h : eqCheck D (sigsOf eqs ++ U) e = true) (hG : G (sigOf e).name = none) :
    EqFor G (programWith D eqs extra) D (sigsOf eqs ++ U) (sigOf e) e := by
  simpa only [programWithR_nil] using eqCheck_specR [] (extra := extra) (fe := .NoFunctionEquality) hD hF hS he h hG

/-- The functions `U` that no equation defines have bodies of their types in `P`, or the graph
`G` answers their calls with values of their types, or they apply function values as the
semantics does (`AppSig`), or they say where these applications fail, which the model, and not
the graph, interprets (`FailSig`), as those marked so do, and those that order function values
are answered by a rank that decreases along captures (`OrdOk`). -/
def FreeOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S U : List Sig) : Prop :=
  (∀ s ∈ U, (s.app = false ∧
    ((∃ body, HasBody G P s body ∧ HasTy D S s.params body s.ret) ∨ GraphTy G D s ∨
      FailSig G O P D s)) ∨
      AppSig G O P D s) ∧ (∀ s ∈ U, s.fail = true → FailSig G O P D s) ∧ OrdOk G U

/-- No function orders function values: any rank does. -/
theorem ordOk_of_none {G : Graph} {U : List Sig} (h : ∀ s ∈ U, s.ord = false) : OrdOk G U :=
  ⟨fun _ => 0, fun s hs ho => by rw [h s hs] at ho; cases ho⟩

/-- The functions of the equations don't order function values. -/
theorem ordOk_append {G : Graph} {eqs : List Equation} {U : List Sig} (h : OrdOk G U) :
    OrdOk G (sigsOf eqs ++ U) := by
  obtain ⟨rank, h⟩ := h
  refine ⟨rank, fun s hs ho => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
    rw [sigOf_ord] at ho; cases ho
  · exact h s hs ho

theorem progTy_of_checkR (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (h : eqs.all (eqCheck D (sigsOf eqs ++ U)) = true)
    (hG : ∀ e ∈ eqs, G (sigOf e).name = none)
    {fe : FunctionEquality}
    (hU : FreeOk G O (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) U) :
    ProgTy G O D (sigsOf eqs ++ U) (programWithR D R eqs extra fe) := by
  refine ⟨fun s hs => ?_, progData_programWithR D R eqs _ fe, fun s hs hf => ?_, ordOk_append hU.2.2⟩
  swap
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
      rw [sigOf_fail] at hf; cases hf
    · exact hU.2.1 s hs hf
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    obtain ⟨body, hb, hty, _⟩ := eqCheck_specR R hD hF hS he (List.all_eq_true.mp h e he) (hG e he)
    exact .inl ⟨sigOf_app e, .inl ⟨body, hb, hty⟩⟩
  · exact hU.1 s hs

theorem progTy_of_check (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (h : eqs.all (eqCheck D (sigsOf eqs ++ U)) = true)
    (hG : ∀ e ∈ eqs, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith D eqs extra) D (sigsOf eqs ++ U) U) :
    ProgTy G O D (sigsOf eqs ++ U) (programWith D eqs extra) := by
  simpa only [programWithR_nil] using
    progTy_of_checkR [] (fe := .NoFunctionEquality) hD hF hS h hG (by simpa only [programWithR_nil] using hU)

/-- Bodies of their types for the functions that no equation defines, as functions of the
program, or a graph that answers their calls. -/
theorem freeOk_of_bodiesR (R : List Refinement) (hD : DataOk D) (hF : FoData D) {G : Graph} {eqs : List Equation}
    {U : List Sig} {bodies : List Expr} (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (hB : FreeBodies G D (sigsOf eqs ++ U) U bodies) (hA : ∀ s ∈ U, s.app = false)
    (hFl : ∀ s ∈ U, s.fail = false) (hOr : ∀ s ∈ U, s.ord = false) {fe : FunctionEquality} :
    FreeOk G O (programWithR D R eqs (freeDefs U bodies) fe) D (sigsOf eqs ++ U) U := by
  refine ⟨?_, (fun s hs hf => by rw [hFl s hs] at hf; cases hf), ordOk_of_none hOr⟩
  intro s hs
  refine .inl ⟨hA s hs, ?_⟩
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  obtain ⟨hnd1, hnd2, hdis⟩ := List.nodup_append.mp hnd
  obtain ⟨b, hp⟩ := exists_zip_left hB.1.symm hs
  rcases hB.2 _ hp with ⟨hG, hty⟩ | hgr
  swap
  · exact .inr (.inl hgr)
  refine .inl ⟨b, ⟨hG, ?_⟩, hty⟩
  show lookup_fun (eqs.map funOf ++ freeDefs U bodies) s.name = _
  rw [lookup_fun_append_right _ (fun fd hfd heq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
    exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
      (List.mem_map_of_mem hs) heq)]
  exact lookup_freeDefs hnd2 (s, b) hp

theorem freeOk_of_bodies (hD : DataOk D) (hF : FoData D) {G : Graph} {eqs : List Equation} {U : List Sig}
    {bodies : List Expr} (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (hB : FreeBodies G D (sigsOf eqs ++ U) U bodies) (hA : ∀ s ∈ U, s.app = false)
    (hFl : ∀ s ∈ U, s.fail = false) (hOr : ∀ s ∈ U, s.ord = false) :
    FreeOk G O (programWith D eqs (freeDefs U bodies)) D (sigsOf eqs ++ U) U := by
  simpa only [programWithR_nil] using freeOk_of_bodiesR (O := O) [] hD hF hS hB hA hFl hOr (fe := .NoFunctionEquality)

theorem varsFresh_of_check (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)}
    (h : varsCheck D S Γ = true) :
    VarsFresh D S Γ := by
  simp only [varsCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact ⟨fun p hp => fragTy_of_kind hF (h p hp).1, fun p hp s hs => (h p hp).2 s hs⟩

theorem map_paramPairs : ∀ ps : List Param,
    (paramPairs ps).map (fun p => Param.Param p.1 p.2) = ps
  | [] => rfl
  | .Param _ _ :: ps => by simp [paramPairs, map_paramPairs ps]

theorem formula_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (p : Expr)
    (h : formulaCheck D S Γ p = true) : Formula D S Γ p := by
  unfold formulaCheck at h
  split at h
  · rename_i x T b
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨hT, hx⟩, hu⟩, hb⟩ := h
    exact .forall_ (bindsTy_spec hF hT (fun s hs => hx s hs) hu) (infer_sound hD hF S _ b .bool hb)
  · next ps b _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨⟨hne, hn⟩, hall⟩, hb⟩ := h
    have hps : (paramPairs ps).map (fun p => Param.Param p.1 p.2) = ps := map_paramPairs ps
    rw [← hps]
    exact .foralls hne (fun p hp => bindsTy_spec hF (hall p hp).1.1 (fun s hs => (hall p hp).1.2 s hs)
      (hall p hp).2) hn (infer_sound hD hF S _ b .bool hb)
  · exact .leaf (infer_sound hD hF S Γ p .bool (by simpa using h))

mutual
theorem inferQ_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (e e' : Expr)
    (h : inferQ D S Γ e = some e') : QTy D S Γ e e' := by
  rw [inferQ.eq_def] at h
  split at h
  · rename_i hi
    cases h
    exact .leaf (infer_sound hD hF S Γ e .bool hi)
  · split at h
    · rename_i p b _
      split at h
      · rename_i hp
        exact .assume (formula_sound hD hF S Γ p hp) (inferQ_sound hD hF S Γ b e' h)
      · cases h
    · rename_i c a b _
      split at h
      · rename_i hc
        split at h
        · rename_i a' b' ha hb
          cases h
          exact .ite (infer_sound hD hF S Γ c .bool hc) (inferQ_sound hD hF S Γ a a' ha)
            (inferQ_sound hD hF S Γ b b' hb)
        · cases h
      · cases h
    · rename_i es _
      obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, hall⟩ := inferQs_sound hD hF S Γ es es' hes
      exact .and hl hall
    · rename_i es _
      obtain ⟨es', hes, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, hall⟩ := inferQs_sound hD hF S Γ es es' hes
      exact .or hl hall
    · rename_i a _
      obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .not (inferQ_sound hD hF S Γ a a' ha)
    · cases h
termination_by sizeOf e

theorem inferQs_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (es es' : List Expr)
    (h : inferQs D S Γ es = some es') :
    es.length = es'.length ∧ ∀ q ∈ es.zip es', QTy D S Γ q.1 q.2 := by
  match es, es', h with
  | [], es', h =>
    rw [inferQs] at h
    cases h
    exact ⟨rfl, fun q hq => by cases hq⟩
  | e :: es, es', h =>
    rw [inferQs] at h
    split at h
    · rename_i e' es'' he hes
      cases h
      obtain ⟨hl, hall⟩ := inferQs_sound hD hF S Γ es es'' hes
      refine ⟨by simp [hl], fun q hq => ?_⟩
      rw [List.zip_cons_cons] at hq
      rcases List.mem_cons.mp hq with hq | hq
      · rw [hq]; exact inferQ_sound hD hF S Γ e e' he
      · exact hall q hq
    · cases h
termination_by sizeOf es
end

theorem baseFor_of_check (hD : DataOk D) (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)}
    {tl : List native_String} {al : BackHints} {base query : List Term}
    (h : baseCheck tl al D S Γ base query = true) :
    BaseFor D S Γ (queryOf tl al query) base := by
  simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true] at h
  intro t ht
  obtain ⟨s, hs, hts⟩ := h.2 t ht
  refine ⟨_, List.mem_map_of_mem hs, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hts
  rcases hts with hts | ⟨p, hp, hpi, hpt⟩
  · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (h.1 s hs)
    exact .inl ⟨q', inferQ_sound hD hF S Γ _ _ hq', hts⟩
  · exact .inr ⟨p, hp, infer_sound hD hF S Γ p .bool hpi, hpt⟩

/-- The expressions of the query are of `QTy`. -/
theorem query_ty_of_check (hD : DataOk D) (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)}
    {tl : List native_String} {al : BackHints} {base query : List Term}
    (h : baseCheck tl al D S Γ base query = true) :
    ∀ q ∈ queryOf tl al query, ∃ q', QTy D S Γ q q' := by
  simp only [baseCheck, Bool.and_eq_true, List.all_eq_true] at h
  intro q hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (h.1 s hs)
  exact ⟨q', inferQ_sound hD hF S Γ _ _ hq'⟩

theorem foData_of_source {r : TermSteps} (h : sourceCheck r = true) : FoData (dataOf r) := by
  simp only [sourceCheck, Bool.and_eq_true] at h
  exact foData_of_check h.1.1.1.1

/-- The query of an accepted certificate has no solution in the program of the certificate, when
the check of this file holds (`hsrc`) and every call of the program gives a value (`htot`), given
that the facts that the check of the certificate doesn't cover hold in the models of the defining
equations (`hfacts`). The functions that no equation defines have bodies of their types in the
program, or the graph `G` answers their calls (`hU`). -/
theorem no_solution_of_check (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true) (hsrc : sourceCheck r = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r) (freeSigs r))
    (htot : Total G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r))
    (hfacts : FactsHoldExcept (Good r.equations) r.covered (extend r.base r.fresh) r.facts) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD, hS⟩, hE⟩, hΓ⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD
  have hD := dataOk_of_check hD
  exact no_solution sound hO hty (sigOk_of_check hD hF hS)
    (progTy_of_check hD hF hS hE hG hU) htot hAccept hr hcheck htrust hkeeps
    (fun e he => ⟨sigOf e, List.mem_append_left _ (List.mem_map_of_mem he),
      eqCheck_spec (U := freeSigs r) hD hF hS he (List.all_eq_true.mp hE e he) (hG e he)⟩)
    (varsFresh_of_check hF hΓ) (baseFor_of_check hD hF hB') hfacts

/-- As `no_solution_of_check`, for a certificate of which the check covers every fact
(`hcovered`): nothing is assumed of its clauses. -/
theorem no_solution_of_covered (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true) (hsrc : sourceCheck r = true)
    (hcovered : r.facts.all r.covered = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r) (freeSigs r))
    (htot : Total G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_check sound hO hty hAccept hr hcheck htrust hkeeps hsrc hG hU htot
    (factsHoldExcept_of_all hcovered)

end Inox.Bridge
