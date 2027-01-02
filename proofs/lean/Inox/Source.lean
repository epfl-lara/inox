/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PropSolution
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
without parameters is read as its invocation when the hints list it in `BackHints.calls`
(populated from the nullary signatures of `sigsR`); otherwise it is read as a variable.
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

/-- The sorts of the fields of the first constructor of a datatype. -/
def firstFields : SmtDatatype → List SmtType
  | .sum c _ => fields c
  | .null => []
where
  fields : SmtDatatypeCons → List SmtType
    | .unit => []
    | .cons T c => T :: fields c

/-- `tyOf`, `n` deep. -/
def tyOfN (tl : List native_String) : Nat → SmtType → Ty
  | 0, _ => .UnitType
  | n + 1, T => match T with
    | .Int => .IntegerType
    | .Bool => .BooleanType
    | .Datatype s dd =>
      if tl.contains s then
        .TupleType ((firstFields (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd)).map (tyOfN tl n))
      else .ADTType (idOf s) []
    | .TypeRef s => .ADTType (idOf s) []
    | .BitVec n => .BVType false n
    | .Real => .RealType
    | .Set T => .SetType (tyOfN tl n T)
    | .Map A B => .MapType (tyOfN tl n A) (tyOfN tl n B)
    | .Seq .Char => .StringType
    | _ => .UnitType

/-- The type of a sort of the fragment. A datatype of `tl`, the datatypes that the certificate
has for the tuples, is the type of the tuples of the types of the fields of its first
constructor, where those that its declaration refers to by their names, such as other tuples, are
the datatypes that it declares. -/
def tyOf (tl : List native_String) (T : SmtType) : Ty := tyOfN tl 1000 T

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
  /-- the functions of no parameters, whose constants are read as their calls -/
  calls : List native_String := []
  props : List Id := []

/-- The expression `e` is read as a proposition: a quantifier, a connective of propositions, a
call of a predicate that the hints `al` name, or an assumption around one. -/
def BackHints.propE (al : BackHints) : Expr → Bool
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropNot _ | .PropImplies _ _ | .PropEquals _ _
  | .PropIf _ _ _ => true
  | .FunctionInvocation f [] _ => al.props.contains f
  | .Assume _ b | .PropAssume _ b => al.propE b
  | _ => false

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

/-- The quantifier that the condition `p` of an assumption says holds: `p` itself, or that of
`p` where it is `true` under the assumption of one, as the source expressions name the truth of a
quantifier. -/
def forallOf : Expr → Option Expr
  | .Forall qs q | .PropAssume (.Forall qs q) (.BooleanLiteral true) => some (.Forall qs q)
  | _ => none

/-- The assumption of `p` around `b`: a `PropAssume` of a quantifier (`forallOf`) or of another
proposition (`BackHints.propE`), or of a Boolean around a proposition, and an `Assume` of a
Boolean around a Boolean. -/
def assumeOf (al : BackHints) (p b : Expr) : Expr :=
  match forallOf p with
  | some q => .PropAssume q b
  | none => if al.propE p || al.propE b then .PropAssume p b else .Assume p b

/-- The assumptions of the conjuncts `ps`, in turn, around `b` (`assumeOf`): those before the first
quantifier as assumptions of propositions too, as the input assumes them all at once. -/
def assumeEach (al : BackHints) : List Expr → Expr → Expr
  | [], b => b
  | p :: ps, b => match forallOf p with
    | some q => .PropAssume q (ps.foldr (assumeOf al) b)
    | none => .PropAssume p (assumeEach al ps b)

/-- Whether `p` says that a quantifier holds (`forallOf`). -/
def isForall (p : Expr) : Bool := (forallOf p).isSome

mutual
/-- The expression that the term `t` is read as. A term outside the fragment is read as `Error`,
which no check accepts. An assumption is read from its mark (`markAssumes` of
`Inox/Terms.lean`), as a `PropAssume` where it says that a proposition holds or its body is one
(`assumeOf`), and as
the assumptions of its conjuncts in turn where it is a conjunction of which one is (`assumeEach`),
and `mod` as `Modulo`, which is `Remainder` on integers. A constant of `gl` is read as a call of the
function of no parameters of its name, and a call of a function of `al` as the application of its
first argument, a function value, to the others. -/
def backG (tl : List native_String) (al : BackHints) (gl : List native_String) : SmtTerm → Expr
  | .UConst s _ => if gl.contains s then .FunctionInvocation (idOf s) [] [] else .Variable (idOf s)
  | .Numeral i => .IntegerLiteral i
  | .Boolean b => .BooleanLiteral b
  | .ite (.xor c (.Boolean false)) a _ =>
    match backG tl al gl c with
    | .And es =>
      if es.any isForall then assumeEach al es (backG tl al gl a)
      else assumeOf al (.And es) (backG tl al gl a)
    | .PropAnd es =>
      if es.any isForall then assumeEach al es (backG tl al gl a)
      else .PropAssume (.PropAnd es) (backG tl al gl a)
    | p => assumeOf al p (backG tl al gl a)
  -- a variable of a `let` (`markVar` of `Inox/Terms.lean`), whose value is marked with its name
  | .ite (.xor (.eq (.String x) (.String _)) (.Boolean true)) _ _ => .Variable (idOf x)
  -- the body of a `let` (`markBody`), marked with its variables, whose values are those of
  -- their marks
  | .ite (.xor c (.Boolean true)) b _ => backLets tl al gl c (backG tl al gl b)
  | .ite c a b =>
    let a' := backG tl al gl a
    let b' := backG tl al gl b
    let c' := backG tl al gl c
    if al.propE c' || al.propE a' || al.propE b' then .PropIf c' a' b'
    else .IfExpr c' a' b'
  | .not (.exists s T r) =>
    let (ps, b) := backExG tl al gl r
    .Forall (.Param (idOf s) (tyOf tl T) :: ps) b
  | .not a =>
    let a' := backG tl al gl a
    if al.propE a' then .PropNot a' else .Not a'
  | .Var s _ => .Variable (idOf s)
  | .imp a b =>
    let a' := backG tl al gl a
    let b' := backG tl al gl b
    if al.propE a' || al.propE b' then .PropImplies a' b' else .Implies a' b'
  | .eq a b =>
    let a' := backG tl al gl a
    let b' := backG tl al gl b
    if al.propE a' || al.propE b' then .PropEquals a' b' else .Equals a' b'
  | .plus a b => .Plus (backG tl al gl a) (backG tl al gl b)
  | .neg a b => .Minus (backG tl al gl a) (backG tl al gl b)
  | .mult a b => .Times (backG tl al gl a) (backG tl al gl b)
  | .div a b => .Division (backG tl al gl a) (backG tl al gl b)
  | .qdiv (.Numeral n) (.Numeral d) => .FractionLiteral n d
  | .qdiv (.uneg (.Numeral n)) (.Numeral d) => .FractionLiteral (-n) d
  | .qdiv a b => .Division (backG tl al gl a) (backG tl al gl b)
  -- a rational literal, which ends the sums and products of reals of Logos (`1/1` of a product),
  -- as the fraction of its negated numerator and denominator, which `tr` translates back to it
  | .Rational q => .FractionLiteral (-q.num) (-(q.den : Int))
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
  | .String s => .StringLiteral (s.map Int.ofNat)
  | .str_concat a b => .StringConcat (backG tl al gl a) (backG tl al gl b)
  | .str_len a => .StringLength (backG tl al gl a)
  | .str_substr a b (.neg c b') =>
    if b' = b then .SubString (backG tl al gl a) (backG tl al gl b) (backG tl al gl c)
    else .BooleanLiteral false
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
  | .and a r =>
    let es := backG tl al gl a :: backAndG tl al gl r
    if es.any al.propE then .PropAnd es else .And es
  | .or a r =>
    let es := backG tl al gl a :: backOrG tl al gl r
    if es.any al.propE then .PropOr es else .Or es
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

/-- The other parameters of the universal quantifier of which `r` is what one of them, negated, is
said to exist for, and its body: those of a quantifier that is the body of another, or the conclusion
of an implication that is, are parameters of the one quantifier over both. The quantifiers that the
query assumes are what the input is checked to give (`Inox.Joined.holdsCheck`), so any reading of
them is fine that the instances of the certificate are instances of. -/
def backExG (tl : List native_String) (al : BackHints) (gl : List native_String) :
    SmtTerm → List Param × Expr
  | .exists s T r =>
    let (ps, b) := backExG tl al gl r
    (.Param (idOf s) (tyOf tl T) :: ps, b)
  | .not b => match backG tl al gl b with
    | .Forall ps q => (ps, q)
    | .PropImplies p (.Forall ps q) => (ps, .Implies p q)
    | e => ([], e)
  | _ => ([], .Error)

/-- The `let`s of the variables marked in `c`, each `(= v v)` of the mark `v` of a variable and
its value, alone or in a conjunction, around the body `b`. -/
def backLets (tl : List native_String) (al : BackHints) (gl : List native_String) :
    SmtTerm → Expr → Expr
  | .and (.eq (.ite (.xor (.eq (.String x) (.String _)) (.Boolean true)) a _) _) r, b =>
    .Let (idOf x) (backG tl al gl a) (backLets tl al gl r b)
  | .eq (.ite (.xor (.eq (.String x) (.String _)) (.Boolean true)) a _) _, b =>
    .Let (idOf x) (backG tl al gl a) b
  | _, b => b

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

/-- The expression that the term `t` is read as, its constants as variables, except those of the
functions of no parameters of the hints, which are read as their calls. -/
def back (tl : List native_String) (al : BackHints) : SmtTerm → Expr := backG tl al al.calls

/-- The constants that `t` mentions other than as the function of an application, with their
sorts. -/
def consts : SmtTerm → List (native_String × SmtType)
  | .UConst s T => [(s, T)]
  | .ite c a b => consts c ++ consts a ++ consts b
  | .not a | .uneg a | .bvneg a | .bvnot a | .extract _ _ a | .zero_extend _ a
  | .sign_extend _ a | .set_singleton a | .exists _ _ a | .ubv_to_int a | .sbv_to_int a
  | .int_to_bv _ a | .str_len a => consts a
  | .xor a b | .str_concat a b => consts a ++ consts b
  | .str_substr a b c => consts a ++ consts b ++ consts c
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
  | .int_to_bv _ a | .str_len a => heads a
  | .xor a b | .str_concat a b => heads a ++ heads b
  | .str_substr a b c => heads a ++ heads b ++ heads c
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
  | str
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
  | .str => .StringType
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
  | .int, _, _, h | .bool, _, _, h | .real, _, _, h | .bv _ _, _, _, h | .str, _, _, h
  | .data _, _, _, h
  | .set _, _, _, h | .map _ _, _, _, h | .nil, _, _, h | .tuple _, _, _, h
  | .fn _ _, _, _, h => by
    simp [K.nth] at h

/-- Whether the kind is of a type without a type of functions. -/
def K.isFo : K → Bool
  | .int | .bool | .real | .bv _ _ | .str | .data _ | .nil => true
  | .set k => k.isFo
  | .map a b => a.isFo && b.isFo
  | .tuple ks => ks.isFo
  | .cons k ks => k.isFo && ks.isFo
  | .fn _ _ => false

mutual
theorem K.fo : ∀ k : K, k.isFo = true → Fo k.ty
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .data _, _ => trivial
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
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .data _, _ | .set _, _ | .map _ _, _
  | .nil, _
  | .tuple _, _ | .fn _ _, _ => trivial
end

/-- `K.isFo`, where the datatypes are of `fo`: those whose values the semantics compares
structurally (`foNames`). -/
def K.isFoD (fo : List Id) : K → Bool
  | .data s => fo.contains s
  | .int | .bool | .real | .bv _ _ | .str | .nil => true
  | .set k => k.isFoD fo
  | .map a b => a.isFoD fo && b.isFoD fo
  | .tuple ks => ks.isFoD fo
  | .cons k ks => k.isFoD fo && ks.isFoD fo
  | .fn _ _ => false

/-- `K.isEl`, where the datatypes are of `fo`. -/
def K.isElD (fo : List Id) : K → Bool
  | .fn _ _ => true
  | k => k.isFoD fo

mutual
theorem K.foD {fo : List Id} : ∀ k : K, k.isFoD fo = true → Fo k.ty ∧ FoIn fo k.ty
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ => ⟨trivial, trivial⟩
  | .data s, h => ⟨trivial, by simpa [K.isFoD, K.ty, FoIn] using h⟩
  | .set k, h => by
    have := K.foD k (by simpa [K.isFoD] using h)
    exact ⟨this.1, this.2⟩
  | .map a b, h => by
    simp only [K.isFoD, Bool.and_eq_true] at h
    have ha := K.foD a h.1
    have hb := K.foD b h.2
    exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  | .tuple ks, h => by
    have := K.fosD ks (by simpa [K.isFoD] using h)
    exact ⟨this.1, this.2⟩
  | .nil, _ | .cons _ _, _ => ⟨trivial, trivial⟩
  | .fn _ _, h => by simp [K.isFoD] at h

theorem K.fosD {fo : List Id} : ∀ ks : K, ks.isFoD fo = true → Fos (K.tys ks) ∧ FoIns fo (K.tys ks)
  | .cons k ks, h => by
    simp only [K.isFoD, Bool.and_eq_true] at h
    have h1 := K.foD k h.1
    have h2 := K.fosD ks h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .data _, _ | .set _, _ | .map _ _, _
  | .nil, _
  | .tuple _, _ | .fn _ _, _ => ⟨trivial, trivial⟩
end

mutual
/-- The kind of a type of the fragment. -/
def kind (D : List Data) : Ty → Option K
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .BVType s w => if 0 < w then some (.bv s w) else none
  | .StringType => some .str
  | .ADTType s [] => if (findData D s).isSome then some (.data s) else none
  | .SetType A =>
    match kind D A with
    | some k => if k.isElD (foNames D) then some (.set k) else none
    | none => none
  | .MapType A B =>
    match kind D A, kind D B with
    | some a, some b =>
      if (infSort (trT D A) = true ∨ (finKey (trT D A) = true ∧ simpleSort (trT D B) = true)) ∧
          a.isFoD (foNames D) = true ∧ b.isFoD (foNames D) = true ∧ finFreeD D A = true then
        some (.map a b) else none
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
  | .StringType, k, h => by simp only [kind, Option.some.injEq] at h; subst h; rfl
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
  | .ADTType _ (_ :: _), _, h | .UnitType, _, h | .CharType, _, h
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

theorem eqTy_of_kind {D : List Data} (hF : FoData D) {T : Ty} {k : K} (h : kind D T = some k)
    (hfo : k.isFoD (foNames D) = true) : EqTy D T := by
  rw [kind_spec h]
  exact ⟨(k.foD hfo).1, .inr ⟨hF, (k.foD hfo).2⟩⟩

theorem setEl_of_kind {D : List Data} (hF : FoData D) {T : Ty} {k : K} (h : kind D T = some k)
    (hel : k.isElD (foNames D) = true) : SetEl D T := by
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
          hinf.1, eqTy_of_kind hF ha hinf.2.1, eqTy_of_kind hF hb hinf.2.2.1, hinf.2.2.2⟩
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
  | .StringType, _ => trivial
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h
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

/-- Whether `T` is an integer, a Boolean, a bit vector, a string, or a datatype or a tuple of
these types when the fields of the datatypes it reaches are too, or sets and maps of them
(`fieldNames`). -/
def qBaseB (D : List Data) (T : Ty) : Bool :=
  match T with
    | .IntegerType | .BooleanType | .BVType _ _ | .StringType => true
    | _ => qTopN (fieldNames D) T && fieldDataN (fieldNames D) D

theorem qBaseB_spec {D : List Data} {T : Ty} (h : qBaseB D T = true) : QBaseTy D T := by
  unfold qBaseB at h
  split at h
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  · exact .inr (.inr (.inr (.inl rfl)))
  · simp only [Bool.and_eq_true] at h
    exact .inr (.inr (.inr (.inr ⟨_, h.1, h.2⟩)))

/-- Whether `T` is a type of `qBaseB`, the reals, or a set or a map of such types, nested. -/
def qTyB (D : List Data) : Ty → Bool
  | .SetType A => qTyB D A
  | .MapType A B => qTyB D A && qTyB D B
  | .RealType => true
  | T => qBaseB D T

theorem qTyB_spec {D : List Data} : ∀ {T : Ty}, qTyB D T = true → QBindTy D T
  | .SetType A, h => .set (qTyB_spec (by simpa [qTyB] using h))
  | .MapType A B, h => by
    simp only [qTyB, Bool.and_eq_true] at h
    exact .map (qTyB_spec h.1) (qTyB_spec h.2)
  | T, h => by
    cases T
    case SetType A => exact .set (qTyB_spec (by simpa [qTyB] using h))
    case MapType A B =>
      simp only [qTyB, Bool.and_eq_true] at h
      exact .map (qTyB_spec h.1) (qTyB_spec h.2)
    case RealType => exact .real
    all_goals exact .base (qBaseB_spec (by simpa [qTyB] using h))

/-- Whether `T` is the type of a parameter of a quantifier: a type of `qTyB` that the bridge
has. -/
def bindsTy (D : List Data) (T : Ty) : Bool :=
  (kind D T).isSome && qTyB D T

theorem bindsTy_spec {D : List Data} (hF : FoData D) {S : List Sig} {x : Id} {T : Ty}
    (h : bindsTy D T = true)
    (hx : ∀ s ∈ S, x ≠ s.name) (hu : Unreserved (nm x)) : QBinder D S x T := by
  simp only [bindsTy, Bool.and_eq_true] at h
  obtain ⟨hk, hd⟩ := h
  exact ⟨fragTy_of_kind hF hk, qTyB_spec hd, hx, hu⟩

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
    (h : (k.isFoD (foNames D) || fnEqB S k) = true) : EqTy D k.ty ∨ FunEq S k.ty := by
  rcases Bool.or_eq_true_iff.mp h with hfo | hfn
  · exact .inl ⟨(K.foD _ hfo).1, .inr ⟨hF, (K.foD _ hfo).2⟩⟩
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
      if k = k' ∧ (k.isFoD (foNames D) || fnEqB S k || setFnEqB S k) = true then some .bool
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
  | .StringLiteral cs => if cs.all (fun c => 0 ≤ c && c < 196608) then some .str else none
  | .StringConcat a b =>
    if infer D S Γ a = some .str ∧ infer D S Γ b = some .str then some .str else none
  | .StringLength a => if infer D S Γ a = some .str then some .int else none
  | .SubString a b c =>
    if infer D S Γ a = some .str ∧ infer D S Γ b = some .int ∧ infer D S Γ c = some .int then
      some .str
    else none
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
    | some s => if !s.prop && inferArgs D S Γ args (s.params.map Prod.snd) then kind D s.ret
      else none
    | none => none
  | .Application f args =>
    match infer D S Γ f with
    | some (.fn ks b) =>
      if (findApp S (K.tys ks) b.ty).isSome ∧ inferArgs D S Γ args (K.tys ks) = true then some b
      else none
    | _ => none
  | .Assume p b =>
    if infer D S Γ p = some .bool then infer D S Γ b else none
  | .PropAssume p b =>
    if !trackB D S Γ p || inferForall D S Γ p then infer D S Γ b else none
  | .Let x a b =>
    match infer D S Γ a with
    | some k =>
      if S.all (fun s => x != s.name) && decide (Unreserved (nm x)) then
        infer D S ((x, k.ty) :: Γ) b
      else none
    | none => none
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
      if (es.length ≤ 1 ∧ k.isElD (foNames D) = true) ∧ inferArgs D S Γ es (es.map fun _ => A) = true then
        some (.set k)
      else none
    | none => none
  | .SetAdd s a =>
    match infer D S Γ s, infer D S Γ a with
    | some (.set k), some k' =>
      if k = k' ∧ (k.isFoD (foNames D) || fnEqB S k) = true then some (.set k) else none
    | _, _ => none
  | .ElementOfSet a s =>
    match infer D S Γ a, infer D S Γ s with
    | some k', some (.set k) => if k = k' ∧ (k.isFoD (foNames D) || fnEqB S k) = true then some .bool else none
    | _, _ => none
  | .SubsetOf s u =>
    match infer D S Γ s, infer D S Γ u with
    | some (.set k), some (.set k') =>
      if k = k' ∧ (k.isFoD (foNames D) || fnEqB S k) = true then some .bool else none
    | _, _ => none
  | .SetUnion s u | .SetIntersection s u | .SetDifference s u =>
    match infer D S Γ s, infer D S Γ u with
    | some (.set k), some (.set k') =>
      if k = k' ∧ (k.isFoD (foNames D) || fnEqB S k) = true then some (.set k) else none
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

/-- `p` is an assumption of `HasTy.assumeAll` or `HasTy.assumeAlls`: the universal quantifier of
parameters of `bindsTy` of distinct names, named after no function, over a Boolean that can't get
stuck (`safeB`). -/
def inferForall (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Forall ps q =>
    match ps with
    | [.Param x T] =>
      bindsTy D T && S.all (fun s => x != s.name) && decide (Unreserved (nm x)) &&
        decide (infer D S ((x, T) :: Γ) q = some .bool) && safeB D S ((x, T) :: Γ) q
    | _ =>
      !(paramPairs ps).isEmpty && decide ((paramPairs ps).map Prod.fst).Nodup &&
        (paramPairs ps).all (fun p => bindsTy D p.2 && S.all (fun s => p.1 != s.name) &&
          decide (Unreserved (nm p.1))) &&
        decide (infer D S (paramPairs ps ++ Γ) q = some .bool) && safeB D S (paramPairs ps ++ Γ) q
  | _ => false
end

theorem map_paramPairs : ∀ ps : List Param,
    (paramPairs ps).map (fun p => Param.Param p.1 p.2) = ps
  | [] => rfl
  | .Param _ _ :: ps => by simp [paramPairs, map_paramPairs ps]

theorem inferForall_spec {D : List Data} (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)} :
    ∀ {p : Expr}, inferForall D S Γ p = true → (∃ x T q, p = .Forall [.Param x T] q ∧
      QBinder D S x T ∧ infer D S ((x, T) :: Γ) q = some .bool ∧
        safeB D S ((x, T) :: Γ) q = true) ∨
      ∃ ps q, p = .Forall (ps.map fun p => .Param p.1 p.2) q ∧ 1 < ps.length ∧
        (∀ p ∈ ps, QBinder D S p.1 p.2) ∧ (ps.map Prod.fst).Nodup ∧
        infer D S (ps ++ Γ) q = some .bool ∧ safeB D S (ps ++ Γ) q = true := by
  intro p h
  cases p with
  | Forall ps q =>
    simp only [inferForall] at h
    split at h
    · rename_i x T
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨hb, hs⟩, hu⟩, hq⟩, hsq⟩ := h
      exact .inl ⟨x, T, q, rfl, bindsTy_spec hF hb hs hu, hq, hsq⟩
    · next hps =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
        Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      obtain ⟨⟨⟨⟨hne, hn⟩, hall⟩, hq⟩, hsq⟩ := h
      have hl : ∀ qs : List Param, (paramPairs qs).length = qs.length := by
        intro qs; induction qs with
        | nil => rfl
        | cons a qs ih => cases a; simp [paramPairs, ih]
      have hlen : 1 < (paramPairs ps).length := by
        rw [hl]
        match ps, hps, hne with
        | [], _, hne => simp [paramPairs] at hne
        | [.Param x T], hps, _ => exact absurd rfl (hps x T)
        | _ :: _ :: _, _, _ => simp
      refine .inr ⟨paramPairs ps, q, by rw [map_paramPairs], hlen,
        fun p hp => bindsTy_spec hF (hall p hp).1.1 (fun s hs => (hall p hp).1.2 s hs)
          (hall p hp).2, hn, hq, hsq⟩
  | _ => simp [inferForall] at h

/-- The soundness of `infer`, `inferAll`, `inferList` and `inferArgs` below the size `n`. -/
structure SoundBelow (D : List Data) (S : List Sig) (n : Nat) : Prop where
  sInfer : ∀ (Γ : List (Id × Ty)) (e : Expr), sizeOf e < n → ∀ k : K,
    infer D S Γ e = some k → HasTy D S Γ e (k.ty)
  sAll : ∀ (Γ : List (Id × Ty)) (es : List Expr), sizeOf es < n →
    inferAll D S Γ es = true → ∀ e ∈ es, HasTy D S Γ e .BooleanType
  sList : ∀ (Γ : List (Id × Ty)) (es : List Expr), sizeOf es < n → ∀ ks : K,
    inferList D S Γ es = some ks →
      es.length = (K.tys ks).length ∧ ∀ p ∈ es.zip (K.tys ks), HasTy D S Γ p.1 p.2
  sArgs : ∀ (Γ : List (Id × Ty)) (es : List Expr), sizeOf es < n → ∀ Ts : List Ty,
    inferArgs D S Γ es Ts = true →
      es.length = Ts.length ∧ ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2

private theorem SoundBelow.mono {D : List Data} {S : List Sig} {m n : Nat}
    (h : SoundBelow D S n) (hmn : m ≤ n) : SoundBelow D S m :=
  ⟨fun Γ e hl => h.sInfer Γ e (Nat.lt_of_lt_of_le hl hmn),
   fun Γ es hl => h.sAll Γ es (Nat.lt_of_lt_of_le hl hmn),
   fun Γ es hl => h.sList Γ es (Nat.lt_of_lt_of_le hl hmn),
   fun Γ es hl => h.sArgs Γ es (Nat.lt_of_lt_of_le hl hmn)⟩

/-- `infer_sound` for `Expr.Variable`. -/
private theorem infer_sound_variable (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (h : infer D S Γ (Expr.Variable x) = some k) : HasTy D S Γ (Expr.Variable x) k.ty := by
  simp only [infer] at h
  cases hx : Γ.lookup x with
  | none => simp [hx] at h
  | some T =>
    simp only [hx, Option.bind_some] at h
    have := kind_spec h
    subst this
    exact .var hx (fragTy_of_kind hF (by rw [h]; rfl))

/-- `infer_sound` for `Expr.IntegerLiteral`. -/
private theorem infer_sound_integerLiteral (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (h : infer D S Γ (Expr.IntegerLiteral i) = some k) :
    HasTy D S Γ (Expr.IntegerLiteral i) k.ty := by
  simp only [infer, Option.some.injEq] at h; subst h; exact .int i

/-- `infer_sound` for `Expr.BooleanLiteral`. -/
private theorem infer_sound_booleanLiteral (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (h : infer D S Γ (Expr.BooleanLiteral b) = some k) :
    HasTy D S Γ (Expr.BooleanLiteral b) k.ty := by
  simp only [infer, Option.some.injEq] at h; subst h; exact .bool b

/-- `infer_sound` for `Expr.IfExpr`. -/
private theorem infer_sound_ifExpr (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.IfExpr c a b)))
    (h : infer D S Γ (Expr.IfExpr c a b) = some k) : HasTy D S Γ (Expr.IfExpr c a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hc ha hb
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst hk; subst h
      exact .ite (ih.sInfer Γ c (by simp; omega) .bool hc) (ih.sInfer Γ a (by simp; omega) _ ha)
          (ih.sInfer Γ b (by simp) _ hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.And`. -/
private theorem infer_sound_and (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.And es)))
    (h : infer D S Γ (Expr.And es) = some k) : HasTy D S Γ (Expr.And es) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h; subst h
    exact .and (ih.sAll Γ es (by simp) hall)
  · cases h

/-- `infer_sound` for `Expr.Or`. -/
private theorem infer_sound_or (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Or es)))
    (h : infer D S Γ (Expr.Or es) = some k) : HasTy D S Γ (Expr.Or es) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h; subst h
    exact .or (ih.sAll Γ es (by simp) hall)
  · cases h

/-- `infer_sound` for `Expr.StringLiteral`. -/
private theorem infer_sound_stringLiteral (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (h : infer D S Γ (Expr.StringLiteral cs) = some k) :
    HasTy D S Γ (Expr.StringLiteral cs) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    refine .strLit fun c hm => ?_
    have := List.all_eq_true.mp hc c hm
    simpa using this
  · cases h

/-- `infer_sound` for `Expr.StringConcat`. -/
private theorem infer_sound_stringConcat (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.StringConcat a b)))
    (h : infer D S Γ (Expr.StringConcat a b) = some k) :
    HasTy D S Γ (Expr.StringConcat a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h; subst h
    exact .strConcat (ih.sInfer Γ a (by simp; omega) .str hab.1)
      (ih.sInfer Γ b (by simp) .str hab.2)
  · cases h

/-- `infer_sound` for `Expr.StringLength`. -/
private theorem infer_sound_stringLength (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.StringLength a)))
    (h : infer D S Γ (Expr.StringLength a) = some k) :
    HasTy D S Γ (Expr.StringLength a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    exact .strLen (ih.sInfer Γ a (by simp) .str ha)
  · cases h

/-- `infer_sound` for `Expr.SubString`. -/
private theorem infer_sound_subString (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.SubString a b c)))
    (h : infer D S Γ (Expr.SubString a b c) = some k) :
    HasTy D S Γ (Expr.SubString a b c) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i habc
    simp only [Option.some.injEq] at h; subst h
    exact .substr (ih.sInfer Γ a (by simp; omega) .str habc.1)
      (ih.sInfer Γ b (by simp; omega) .int habc.2.1) (ih.sInfer Γ c (by simp) .int habc.2.2)
  · cases h

/-- `infer_sound` for `Expr.Not`. -/
private theorem infer_sound_not (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Not a)))
    (h : infer D S Γ (Expr.Not a) = some k) : HasTy D S Γ (Expr.Not a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    exact .not (ih.sInfer Γ a (by simp) .bool ha)
  · cases h

/-- `infer_sound` for `Expr.Implies`. -/
private theorem infer_sound_implies (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Implies a b)))
    (h : infer D S Γ (Expr.Implies a b) = some k) : HasTy D S Γ (Expr.Implies a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hab
    simp only [Option.some.injEq] at h; subst h
    exact .implies (ih.sInfer Γ a (by simp; omega) .bool hab.1)
        (ih.sInfer Γ b (by simp) .bool hab.2)
  · cases h

/-- `infer_sound` for `Expr.Equals`. -/
private theorem infer_sound_equals (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Equals a b)))
    (h : infer D S Γ (Expr.Equals a b) = some k) : HasTy D S Γ (Expr.Equals a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 ha hb
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      obtain ⟨hk, hfo⟩ := hk
      subst hk; subst h
      refine .equals (ih.sInfer Γ a (by simp; omega) _ ha) (ih.sInfer Γ b (by simp) _ hb) ?_
      rcases Bool.or_eq_true_iff.mp hfo with hfo | hsn
      swap
      · cases k1 with
        | set k =>
          cases k with
          | fn ks b => exact .inr (.inr ⟨_, rfl, _, _, rfl, hsn⟩)
          | _ => cases hsn
        | _ => cases hsn
      rcases Bool.or_eq_true_iff.mp hfo with hfo | hfn
      · exact .inl ⟨(K.foD _ hfo).1, .inr ⟨hF, (K.foD _ hfo).2⟩⟩
      · cases k1 with
        | fn ks b => exact .inr (.inl ⟨_, _, rfl, hfn⟩)
        | _ => cases hfn
    · cases h
  · cases h

/-- `infer_sound` for `Expr.Plus`. -/
private theorem infer_sound_plus (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Plus a b)))
    (h : infer D S Γ (Expr.Plus a b) = some k) : HasTy D S Γ (Expr.Plus a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .plus (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvPlus (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rPlus (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.Minus`. -/
private theorem infer_sound_minus (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Minus a b)))
    (h : infer D S Γ (Expr.Minus a b) = some k) : HasTy D S Γ (Expr.Minus a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .minus (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvMinus (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rMinus (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.Times`. -/
private theorem infer_sound_times (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Times a b)))
    (h : infer D S Γ (Expr.Times a b) = some k) : HasTy D S Γ (Expr.Times a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .times (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvTimes (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rTimes (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.Division`. -/
private theorem infer_sound_division (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Division a b)))
    (h : infer D S Γ (Expr.Division a b) = some k) : HasTy D S Γ (Expr.Division a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .div (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvDiv (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sDiv (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rDiv (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.Remainder`. -/
private theorem infer_sound_remainder (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Remainder a b)))
    (h : infer D S Γ (Expr.Remainder a b) = some k) : HasTy D S Γ (Expr.Remainder a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rem (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvRem (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sRem (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.Modulo`. -/
private theorem infer_sound_modulo (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Modulo a b)))
    (h : infer D S Γ (Expr.Modulo a b) = some k) : HasTy D S Γ (Expr.Modulo a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .mod (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvMod (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sMod (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVUnsignedToSigned`. -/
private theorem infer_sound_bvUnsignedToSigned (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVUnsignedToSigned a)))
    (h : infer D S Γ (Expr.BVUnsignedToSigned a) = some k) :
    HasTy D S Γ (Expr.BVUnsignedToSigned a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i w ha
    simp only [Option.some.injEq] at h; subst h
    exact .u2s (ih.sInfer Γ a (by simp) (.bv false w) ha)
  · cases h

/-- `infer_sound` for `Expr.BVSignedToUnsigned`. -/
private theorem infer_sound_bvSignedToUnsigned (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVSignedToUnsigned a)))
    (h : infer D S Γ (Expr.BVSignedToUnsigned a) = some k) :
    HasTy D S Γ (Expr.BVSignedToUnsigned a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i w ha
    simp only [Option.some.injEq] at h; subst h
    exact .s2u (ih.sInfer Γ a (by simp) (.bv true w) ha)
  · cases h

/-- `infer_sound` for `Expr.UMinus`. -/
private theorem infer_sound_uMinus (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.UMinus a)))
    (h : infer D S Γ (Expr.UMinus a) = some k) : HasTy D S Γ (Expr.UMinus a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    exact .uminus (ih.sInfer Γ a (by simp) .int ha)
  · rename_i s w ha
    simp only [Option.some.injEq] at h; subst h
    exact .bvNeg (ih.sInfer Γ a (by simp) (.bv s w) ha)
  · rename_i ha
    simp only [Option.some.injEq] at h; subst h
    exact .rNeg (ih.sInfer Γ a (by simp) .real ha)
  · cases h

/-- `infer_sound` for `Expr.FiniteSet`. -/
private theorem infer_sound_finiteSet (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.FiniteSet es A)))
    (h : infer D S Γ (Expr.FiniteSet es A) = some k) : HasTy D S Γ (Expr.FiniteSet es A) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i kA hA
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨_, hall⟩ := ih.sArgs Γ es (by simp; omega) _ hc.2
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

/-- `infer_sound` for `Expr.SetAdd`. -/
private theorem infer_sound_setAdd (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.SetAdd s a)))
    (h : infer D S Γ (Expr.SetAdd s a) = some k) : HasTy D S Γ (Expr.SetAdd s a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs ha
    split at h
    · rename_i hk
      obtain ⟨hk, hcmp⟩ := hk
      subst hk
      simp only [Option.some.injEq] at h; subst h
      exact .setAdd (ih.sInfer Γ s (by simp; omega) (.set k1) hs) (ih.sInfer Γ a (by simp) k1 ha)
        (cmp_of_kind hF hcmp)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.MapApply`. -/
private theorem infer_sound_mapApply (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.MapApply m x)))
    (h : infer D S Γ (Expr.MapApply m x) = some k) : HasTy D S Γ (Expr.MapApply m x) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i a b a' hm hx
    split at h
    · rename_i hab
      subst hab
      simp only [Option.some.injEq] at h; subst h
      exact .mapApply (ih.sInfer Γ m (by simp; omega) (.map a b) hm) (ih.sInfer Γ x (by simp) a hx)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.MapUpdated`. -/
private theorem infer_sound_mapUpdated (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.MapUpdated m x w)))
    (h : infer D S Γ (Expr.MapUpdated m x w) = some k) :
    HasTy D S Γ (Expr.MapUpdated m x w) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i a b a' b' hm hx hw
    split at h
    · rename_i hab
      obtain ⟨rfl, rfl⟩ := hab
      simp only [Option.some.injEq] at h; subst h
      exact .mapUpdated (ih.sInfer Γ m (by simp; omega) (.map a b) hm)
          (ih.sInfer Γ x (by simp; omega) a hx)
        (ih.sInfer Γ w (by simp) b hw)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.ElementOfSet`. -/
private theorem infer_sound_elementOfSet (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.ElementOfSet a s)))
    (h : infer D S Γ (Expr.ElementOfSet a s) = some k) :
    HasTy D S Γ (Expr.ElementOfSet a s) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k2 k1 ha hs
    split at h
    · rename_i hk
      obtain ⟨hk, hcmp⟩ := hk
      subst hk
      simp only [Option.some.injEq] at h; subst h
      exact .elementOf (ih.sInfer Γ a (by simp; omega) k1 ha) (ih.sInfer Γ s (by simp) (.set k1) hs)
        (cmp_of_kind hF hcmp)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.SubsetOf`. -/
private theorem infer_sound_subsetOf (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.SubsetOf s u)))
    (h : infer D S Γ (Expr.SubsetOf s u) = some k) : HasTy D S Γ (Expr.SubsetOf s u) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs hu
    split at h
    · rename_i hk
      obtain ⟨hk, hcmp⟩ := hk
      subst hk
      simp only [Option.some.injEq] at h; subst h
      exact .subsetOf (ih.sInfer Γ s (by simp; omega) (.set k1) hs)
          (ih.sInfer Γ u (by simp) (.set k1) hu)
        (cmp_of_kind hF hcmp)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.SetUnion`. -/
private theorem infer_sound_setUnion (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.SetUnion s u)))
    (h : infer D S Γ (Expr.SetUnion s u) = some k) : HasTy D S Γ (Expr.SetUnion s u) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs hu
    split at h
    · rename_i hk
      obtain ⟨hk, hcmp⟩ := hk
      subst hk
      simp only [Option.some.injEq] at h; subst h
      exact .setUnion (ih.sInfer Γ s (by simp; omega) (.set k1) hs)
          (ih.sInfer Γ u (by simp) (.set k1) hu)
        (cmp_of_kind hF hcmp)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.SetIntersection`. -/
private theorem infer_sound_setIntersection (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty))
    (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.SetIntersection s u)))
    (h : infer D S Γ (Expr.SetIntersection s u) = some k) :
    HasTy D S Γ (Expr.SetIntersection s u) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs hu
    split at h
    · rename_i hk
      obtain ⟨hk, hcmp⟩ := hk
      subst hk
      simp only [Option.some.injEq] at h; subst h
      exact .setInter (ih.sInfer Γ s (by simp; omega) (.set k1) hs)
          (ih.sInfer Γ u (by simp) (.set k1) hu)
        (cmp_of_kind hF hcmp)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.SetDifference`. -/
private theorem infer_sound_setDifference (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty))
    (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.SetDifference s u)))
    (h : infer D S Γ (Expr.SetDifference s u) = some k) :
    HasTy D S Γ (Expr.SetDifference s u) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs hu
    split at h
    · rename_i hk
      obtain ⟨hk, hcmp⟩ := hk
      subst hk
      simp only [Option.some.injEq] at h; subst h
      exact .setDiff (ih.sInfer Γ s (by simp; omega) (.set k1) hs)
          (ih.sInfer Γ u (by simp) (.set k1) hu)
        (cmp_of_kind hF hcmp)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVAnd`. -/
private theorem infer_sound_bvAnd (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVAnd a b)))
    (h : infer D S Γ (Expr.BVAnd a b) = some k) : HasTy D S Γ (Expr.BVAnd a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvAnd (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVOr`. -/
private theorem infer_sound_bvOr (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVOr a b)))
    (h : infer D S Γ (Expr.BVOr a b) = some k) : HasTy D S Γ (Expr.BVOr a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvOr (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVXor`. -/
private theorem infer_sound_bvXor (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVXor a b)))
    (h : infer D S Γ (Expr.BVXor a b) = some k) : HasTy D S Γ (Expr.BVXor a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvXor (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVShiftLeft`. -/
private theorem infer_sound_bvShiftLeft (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVShiftLeft a b)))
    (h : infer D S Γ (Expr.BVShiftLeft a b) = some k) :
    HasTy D S Γ (Expr.BVShiftLeft a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvShl (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVAShiftRight`. -/
private theorem infer_sound_bvaShiftRight (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVAShiftRight a b)))
    (h : infer D S Γ (Expr.BVAShiftRight a b) = some k) :
    HasTy D S Γ (Expr.BVAShiftRight a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvAShr (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVLShiftRight`. -/
private theorem infer_sound_bvlShiftRight (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVLShiftRight a b)))
    (h : infer D S Γ (Expr.BVLShiftRight a b) = some k) :
    HasTy D S Γ (Expr.BVLShiftRight a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      exact .bvLShr (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVNarrowingCast`. -/
private theorem infer_sound_bvNarrowingCast (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVNarrowingCast a v)))
    (h : infer D S Γ (Expr.BVNarrowingCast a v) = some k) :
    HasTy D S Γ (Expr.BVNarrowingCast a v) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h; subst h
      exact .narrow (ih.sInfer Γ a (by simp; omega) (.bv s w) ha) hv.1 hv.2
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVWideningCast`. -/
private theorem infer_sound_bvWideningCast (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVWideningCast a v)))
    (h : infer D S Γ (Expr.BVWideningCast a v) = some k) :
    HasTy D S Γ (Expr.BVWideningCast a v) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    split at h
    · rename_i hv
      simp only [Option.some.injEq] at h; subst h
      exact .widen (ih.sInfer Γ a (by simp; omega) (.bv s w) ha) hv
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVToInt`. -/
private theorem infer_sound_bvToInt (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVToInt a)))
    (h : infer D S Γ (Expr.BVToInt a) = some k) : HasTy D S Γ (Expr.BVToInt a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    simp only [Option.some.injEq] at h; subst h
    exact .bv2int (ih.sInfer Γ a (by simp) (.bv s w) ha)
  · cases h

/-- `infer_sound` for `Expr.IntToBV`. -/
private theorem infer_sound_intToBV (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.IntToBV w s a)))
    (h : infer D S Γ (Expr.IntToBV w s a) = some k) : HasTy D S Γ (Expr.IntToBV w s a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha
    split at h
    · rename_i hw
      simp only [Option.some.injEq] at h; subst h
      exact .int2bv (ih.sInfer Γ a (by simp) .int ha) hw
    · cases h
  · cases h

/-- `infer_sound` for `Expr.BVNot`. -/
private theorem infer_sound_bvNot (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.BVNot a)))
    (h : infer D S Γ (Expr.BVNot a) = some k) : HasTy D S Γ (Expr.BVNot a) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s w ha
    simp only [Option.some.injEq] at h; subst h
    exact .bvNot (ih.sInfer Γ a (by simp) (.bv s w) ha)
  · cases h

/-- `infer_sound` for `Expr.FractionLiteral`. -/
private theorem infer_sound_fractionLiteral (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (h : infer D S Γ (Expr.FractionLiteral n d) = some k) :
    HasTy D S Γ (Expr.FractionLiteral n d) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hd
    simp only [Option.some.injEq] at h; subst h
    exact .frac hd
  · cases h

/-- `infer_sound` for `Expr.BVLiteral`. -/
private theorem infer_sound_bvLiteral (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (h : infer D S Γ (Expr.BVLiteral s w x) = some k) :
    HasTy D S Γ (Expr.BVLiteral s w x) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h; subst h
    exact .bvLit hc.1 hc.2.1 hc.2.2
  · cases h

/-- `infer_sound` for `Expr.LessThan`. -/
private theorem infer_sound_lessThan (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.LessThan a b)))
    (h : infer D S Γ (Expr.LessThan a b) = some k) : HasTy D S Γ (Expr.LessThan a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .lt (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvLt (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sLt (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rLt (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.GreaterThan`. -/
private theorem infer_sound_greaterThan (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.GreaterThan a b)))
    (h : infer D S Γ (Expr.GreaterThan a b) = some k) :
    HasTy D S Γ (Expr.GreaterThan a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .gt (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvGt (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sGt (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rGt (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.LessEquals`. -/
private theorem infer_sound_lessEquals (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.LessEquals a b)))
    (h : infer D S Γ (Expr.LessEquals a b) = some k) : HasTy D S Γ (Expr.LessEquals a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .le (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvLe (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sLe (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rLe (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.GreaterEquals`. -/
private theorem infer_sound_greaterEquals (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.GreaterEquals a b)))
    (h : infer D S Γ (Expr.GreaterEquals a b) = some k) :
    HasTy D S Γ (Expr.GreaterEquals a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .ge (ih.sInfer Γ a (by simp; omega) .int ha) (ih.sInfer Γ b (by simp) .int hb)
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      simp only [Option.some.injEq] at h; subst h
      cases s
      · exact .bvGe (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
      · exact .sGe (ih.sInfer Γ a (by simp; omega) (.bv _ w) ha)
          (ih.sInfer Γ b (by simp) (.bv _ w) hb)
    · cases h
  · rename_i ha hb
    simp only [Option.some.injEq] at h; subst h
    exact .rGe (ih.sInfer Γ a (by simp; omega) .real ha) (ih.sInfer Γ b (by simp) .real hb)
  · cases h

/-- `infer_sound` for `Expr.FunctionInvocation`. -/
private theorem infer_sound_functionInvocation (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.FunctionInvocation f [] args)))
    (h : infer D S Γ (Expr.FunctionInvocation f [] args) = some k) :
    HasTy D S Γ (Expr.FunctionInvocation f [] args) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hargs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hargs
      obtain ⟨_, rfl⟩ := findSig_spec hs
      have hr := kind_spec h
      obtain ⟨hlen, hall⟩ := ih.sArgs Γ args (by simp) _ hargs.2
      rw [← hr]
      exact .invoke hs (by simpa using hlen) hall hargs.1
    · cases h
  · cases h

/-- `infer_sound` for `Expr.Application`. -/
private theorem infer_sound_application (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Application f args)))
    (h : infer D S Γ (Expr.Application f args) = some k) :
    HasTy D S Γ (Expr.Application f args) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ks b hf
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc.1
      obtain ⟨hlen, hall⟩ := ih.sArgs Γ args (by simp) _ hc.2
      exact .app hs (ih.sInfer Γ f (by simp; omega) _ hf) hlen hall
    · cases h
  · cases h

/-- `infer_sound` for `Expr.Assume`. -/
private theorem infer_sound_assume (_hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Assume p b)))
    (h : infer D S Γ (Expr.Assume p b) = some k) : HasTy D S Γ (Expr.Assume p b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hp
    exact .assume (ih.sInfer Γ p (by simp; omega) .bool hp) (ih.sInfer Γ b (by simp) k h)
  · cases h

/-- `infer_sound` for `Expr.PropAssume`. -/
private theorem infer_sound_propAssume (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty))
    (k : K) (ih : SoundBelow D S (sizeOf (Expr.PropAssume p b)))
    (h : infer D S Γ (Expr.PropAssume p b) = some k) :
    HasTy D S Γ (Expr.PropAssume p b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i hf
    rcases Bool.or_eq_true_iff.mp hf with hf | hf
    · exact .assumeP (by simpa using hf) (ih.sInfer Γ b (by simp) k h)
    rcases inferForall_spec hF hf with ⟨x, T, q, rfl, hB, hq, hsq⟩ | ⟨ps, q, rfl, hne, hB, hn, hq, hsq⟩
    · have : sizeOf q < sizeOf (Expr.PropAssume (.Forall [.Param x T] q) b) := by
        simp only [Expr.PropAssume.sizeOf_spec, Expr.Forall.sizeOf_spec]; omega
      exact .assumeAll hB (ih.sInfer ((x, T) :: Γ) q (by simp; omega) .bool hq) hsq
          (ih.sInfer Γ b (by simp) k h)
    · exact .assumeAlls hne hB hn (ih.sInfer (ps ++ Γ) q (by simp; omega) .bool hq) hsq
          (ih.sInfer Γ b (by simp) k h)
  · cases h

/-- `infer_sound` for `Expr.Let`. -/
private theorem infer_sound_letIn (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Let x a b)))
    (h : infer D S Γ (Expr.Let x a b) = some k) : HasTy D S Γ (Expr.Let x a b) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ka hka
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      exact .letIn hc.1 hc.2 (ih.sInfer Γ a (by simp; omega) ka hka)
        (ih.sInfer ((x, ka.ty) :: Γ) b (by simp) k h)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.ADT`. -/
private theorem infer_sound_adt (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.ADT c [] args)))
    (h : infer D S Γ (Expr.ADT c [] args) = some k) : HasTy D S Γ (Expr.ADT c [] args) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i d i fs hc
    split at h
    · rename_i hargs
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hlen, hall⟩ := ih.sArgs Γ args (by simp) _ hargs
      exact .adt hc (by simpa using hlen) hall
    · cases h
  · cases h

/-- `infer_sound` for `Expr.Tuple`. -/
private theorem infer_sound_tuple (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.Tuple es)))
    (h : infer D S Γ (Expr.Tuple es) = some k) : HasTy D S Γ (Expr.Tuple es) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ks hks
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hlen, hall⟩ := ih.sList Γ es (by simp) ks hks
      simp only [K.ty]
      exact .tuple (fragTy_of_kind hF hk) hlen hall
    · cases h
  · cases h

/-- `infer_sound` for `Expr.TupleSelect`. -/
private theorem infer_sound_tupleSelect (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.TupleSelect e i)))
    (h : infer D S Γ (Expr.TupleSelect e i) = some k) :
    HasTy D S Γ (Expr.TupleSelect e i) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i ks he
    split at h
    · rename_i hi
      have := ih.sInfer Γ e (by simp; omega) _ he
      simp only [K.ty] at this
      exact .tupSel this hi (K.tys_nth ks _ k h)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.IsConstructor`. -/
private theorem infer_sound_isConstructor (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.IsConstructor a c)))
    (h : infer D S Γ (Expr.IsConstructor a c) = some k) :
    HasTy D S Γ (Expr.IsConstructor a c) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i d i fs hc
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h; subst h
      exact .isCons hc (ih.sInfer Γ a (by simp; omega) _ ha)
    · cases h
  · cases h

/-- `infer_sound` for `Expr.ADTSelector`. -/
private theorem infer_sound_adtSelector (S : List Sig) (Γ : List (Id × Ty)) (k : K)
    (ih : SoundBelow D S (sizeOf (Expr.ADTSelector a x)))
    (h : infer D S Γ (Expr.ADTSelector a x) = some k) :
    HasTy D S Γ (Expr.ADTSelector a x) k.ty := by
  simp only [infer] at h
  split at h
  · rename_i d i j T hx
    split at h
    · rename_i ha
      rw [← kind_spec h]
      exact .sel hx (ih.sInfer Γ a (by simp; omega) _ ha)
    · cases h
  · cases h

private theorem infer_sound_step (_hD : DataOk D) (hF : FoData D) (S : List Sig)
    (Γ : List (Id × Ty)) {n : Nat} (ih : SoundBelow D S n) :
    ∀ (e : Expr), sizeOf e < n + 1 → ∀ (k : K), infer D S Γ e = some k → HasTy D S Γ e (k.ty)
  | .Variable _, _, k, h => infer_sound_variable hF S Γ k h
  | .IntegerLiteral _, _, k, h => infer_sound_integerLiteral S Γ k h
  | .BooleanLiteral _, _, k, h => infer_sound_booleanLiteral S Γ k h
  | .IfExpr _ _ _, hlt, k, h => infer_sound_ifExpr S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .And _, hlt, k, h => infer_sound_and S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Or _, hlt, k, h => infer_sound_or S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Not _, hlt, k, h => infer_sound_not S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .StringLiteral _, _, k, h => infer_sound_stringLiteral S Γ k h
  | .StringConcat _ _, hlt, k, h => infer_sound_stringConcat S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .StringLength _, hlt, k, h => infer_sound_stringLength S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .SubString _ _ _, hlt, k, h => infer_sound_subString S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Implies _ _, hlt, k, h => infer_sound_implies S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Equals _ _, hlt, k, h => infer_sound_equals hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Plus _ _, hlt, k, h => infer_sound_plus S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Minus _ _, hlt, k, h => infer_sound_minus S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Times _ _, hlt, k, h => infer_sound_times S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Division _ _, hlt, k, h => infer_sound_division S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Remainder _ _, hlt, k, h => infer_sound_remainder S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Modulo _ _, hlt, k, h => infer_sound_modulo S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .BVUnsignedToSigned _, hlt, k, h => infer_sound_bvUnsignedToSigned S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .BVSignedToUnsigned _, hlt, k, h => infer_sound_bvSignedToUnsigned S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .UMinus _, hlt, k, h => infer_sound_uMinus S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .FiniteSet _ A, hlt, k, h => infer_sound_finiteSet hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .SetAdd _ _, hlt, k, h => infer_sound_setAdd hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .MapApply _ _, hlt, k, h => infer_sound_mapApply S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .MapUpdated _ _ _, hlt, k, h => infer_sound_mapUpdated S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .ElementOfSet _ _, hlt, k, h => infer_sound_elementOfSet hF S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .SubsetOf _ _, hlt, k, h => infer_sound_subsetOf hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .SetUnion _ _, hlt, k, h => infer_sound_setUnion hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .SetIntersection _ _, hlt, k, h => infer_sound_setIntersection hF S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .SetDifference _ _, hlt, k, h => infer_sound_setDifference hF S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .BVAnd _ _, hlt, k, h => infer_sound_bvAnd S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .BVOr _ _, hlt, k, h => infer_sound_bvOr S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .BVXor _ _, hlt, k, h => infer_sound_bvXor S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .BVShiftLeft _ _, hlt, k, h => infer_sound_bvShiftLeft S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .BVAShiftRight _ _, hlt, k, h => infer_sound_bvaShiftRight S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .BVLShiftRight _ _, hlt, k, h => infer_sound_bvlShiftRight S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .BVNarrowingCast _ _, hlt, k, h => infer_sound_bvNarrowingCast S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .BVWideningCast _ _, hlt, k, h => infer_sound_bvWideningCast S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .BVToInt _, hlt, k, h => infer_sound_bvToInt S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .IntToBV _ _ _, hlt, k, h => infer_sound_intToBV S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .BVNot _, hlt, k, h => infer_sound_bvNot S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .FractionLiteral _ _, _, k, h => infer_sound_fractionLiteral S Γ k h
  | .BVLiteral _ _ _, _, k, h => infer_sound_bvLiteral S Γ k h
  | .LessThan _ _, hlt, k, h => infer_sound_lessThan S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .GreaterThan _ _, hlt, k, h => infer_sound_greaterThan S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .LessEquals _ _, hlt, k, h => infer_sound_lessEquals S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .GreaterEquals _ _, hlt, k, h => infer_sound_greaterEquals S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .FunctionInvocation _ [] _, hlt, k, h => infer_sound_functionInvocation S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .FunctionInvocation _ (_ :: _) _, _, k, h => by simp [infer] at h
  | .Application _ _, hlt, k, h => infer_sound_application S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Assume _ _, hlt, k, h => infer_sound_assume hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .PropAssume _ _, hlt, k, h =>
    infer_sound_propAssume hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .ADT _ [] _, hlt, k, h => infer_sound_adt S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .ADT _ (_ :: _) _, _, k, h => by simp [infer] at h
  | .Tuple _, hlt, k, h => infer_sound_tuple hF S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .TupleSelect _ _, hlt, k, h => infer_sound_tupleSelect S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
 
  | .IsConstructor _ _, hlt, k, h => infer_sound_isConstructor S Γ k
      (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .ADTSelector _ _, hlt, k, h => infer_sound_adtSelector S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Let _ _ _, hlt, k, h => infer_sound_letIn S Γ k (ih.mono (Nat.le_of_lt_succ hlt)) h
  | .Lambda _ _, _, k, h | .Forall _ _, _, k, h
  | .UninterpretedCall _ _ _, _, k, h | .Error, _, k, h | .CharLiteral _, _, k, h
  | .FPLiteral _ _ _, _, k, h | .UnitLiteral, _, k, h
  | .RoundNearestTiesToEven, _, k, h | .RoundNearestTiesToAway, _, k, h
  | .RoundTowardPositive, _, k, h | .RoundTowardNegative, _, k, h | .RoundTowardZero, _, k, h
  | .FPEquals _ _, _, k, h | .FPAdd _ _ _, _, k, h | .FPSub _ _ _, _, k, h | .FPUMinus _, _, k, h
  | .FPFMA _ _ _ _, _, k, h | .FPMul _ _ _, _, k, h | .FPDiv _ _ _, _, k, h | .FPAbs _, _, k, h
  | .FPMax _ _, _, k, h | .FPMin _ _, _, k, h | .FPRound _ _, _, k, h | .Sqrt _ _, _, k, h
  | .FPCast _ _ _ _, _, k, h | .FPFromBinary _ _ _, _, k, h | .FPToBV _ _ _ _, _, k, h
  | .FPToReal _, _, k, h | .FPLessThan _ _, _, k, h | .FPGreaterThan _ _, _, k, h
  | .FPLessEquals _ _, _, k, h | .FPGreaterEquals _ _, _, k, h | .FPIsZero _, _, k, h
  | .FPIsInfinite _, _, k, h | .FPIsNaN _, _, k, h | .FPIsNegative _, _, k, h
  | .FPIsPositive _, _, k, h | .FPIsNormal _, _, k, h | .FPIsSubnormal _, _, k, h
  | .FiniteBag _ _, _, k, h | .BagAdd _ _, _, k, h | .MultiplicityInBag _ _, _, k, h
  | .BagIntersection _ _, _, k, h | .BagUnion _ _, _, k, h | .BagDifference _ _, _, k, h
  | .FiniteMap _ _ _ _, _, k, h | .MapMerge _ _ _, _, k, h => by
    simp [infer] at h

private theorem inferAll_sound_step (S : List Sig) (Γ : List (Id × Ty)) {n : Nat}
    (ih : SoundBelow D S n) :
    ∀ es : List Expr, sizeOf es < n + 1 → inferAll D S Γ es = true →
      ∀ e ∈ es, HasTy D S Γ e .BooleanType
  | [], _, _ => fun e he => by cases he
  | a :: es, hlt, h => fun e he => by
    simp only [inferAll, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp he with he | he
    · rw [he]; exact ih.sInfer Γ a (by simp at hlt; omega) .bool h.1
    · exact ih.sAll Γ es (by simp at hlt; omega) h.2 e he

private theorem inferList_sound_step (S : List Sig) (Γ : List (Id × Ty)) {n : Nat}
    (ih : SoundBelow D S n) :
    ∀ (es : List Expr), sizeOf es < n + 1 → ∀ (ks : K), inferList D S Γ es = some ks →
      es.length = (K.tys ks).length ∧ ∀ p ∈ es.zip (K.tys ks), HasTy D S Γ p.1 p.2
  | [], _, ks, h => by
    simp only [inferList, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun p hp => by cases hp⟩
  | e :: es, hlt, ks, h => by
    simp only [inferList] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hlen, hall⟩ := ih.sList Γ es (by simp at hlt; omega) ks' hks
      refine ⟨by simp [K.tys, hlen], fun p hp => ?_⟩
      rw [K.tys, List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]; exact ih.sInfer Γ e (by simp at hlt; omega) k hk
      · exact hall p hp
    · cases h

private theorem inferArgs_sound_step (S : List Sig) (Γ : List (Id × Ty)) {n : Nat}
    (ih : SoundBelow D S n) :
    ∀ (es : List Expr), sizeOf es < n + 1 → ∀ (Ts : List Ty), inferArgs D S Γ es Ts = true →
      es.length = Ts.length ∧ ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2
  | [], _, [], _ => ⟨rfl, fun p hp => by cases hp⟩
  | [], _, _ :: _, h => by simp [inferArgs] at h
  | _ :: _, _, [], h => by simp [inferArgs] at h
  | e :: es, hlt, T :: Ts, h => by
    simp only [inferArgs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hsome, hk⟩, hrest⟩ := h
    obtain ⟨k, hek⟩ := Option.isSome_iff_exists.mp hsome
    have hT := kind_spec (hek ▸ hk).symm
    obtain ⟨hlen, hall⟩ := ih.sArgs Γ es (by simp at hlt; omega) Ts hrest
    refine ⟨by simp [hlen], fun p hp => ?_⟩
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp, hT]; exact ih.sInfer Γ e (by simp at hlt; omega) k hek
    · exact hall p hp

private theorem sound_below (hD : DataOk D) (hF : FoData D) (S : List Sig) :
    ∀ n : Nat, SoundBelow D S n
  | 0 => ⟨fun _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ hl => absurd hl (Nat.not_lt_zero _),
      fun _ _ hl => absurd hl (Nat.not_lt_zero _), fun _ _ hl => absurd hl (Nat.not_lt_zero _)⟩
  | n + 1 =>
    have ih := sound_below hD hF S n
    ⟨fun Γ e hl => infer_sound_step hD hF S Γ ih e hl,
     fun Γ es hl => inferAll_sound_step S Γ ih es hl,
     fun Γ es hl => inferList_sound_step S Γ ih es hl,
     fun Γ es hl => inferArgs_sound_step S Γ ih es hl⟩

theorem infer_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (e : Expr) (k : K), infer D S Γ e = some k → HasTy D S Γ e (k.ty) :=
  fun e => (sound_below hD hF S (sizeOf e + 1)).sInfer Γ e (Nat.lt_succ_self _)

theorem inferArgs_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (Γ : List (Id × Ty)) :
    ∀ (es : List Expr) (Ts : List Ty), inferArgs D S Γ es Ts = true →
      es.length = Ts.length ∧ ∀ p ∈ es.zip Ts, HasTy D S Γ p.1 p.2 :=
  fun es => (sound_below hD hF S (sizeOf es + 1)).sArgs Γ es (Nat.lt_succ_self _)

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
  | .Set A | .Seq A => declsOfType A
  | .Map A B => declsOfType A ++ declsOfType B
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
  -- the variables of quantifiers, whose sorts may be mentioned nowhere else, such as those of a
  -- quantifier that the query assumes over a type of which the script mentions no value
  | .Var _ T => [T]
  | .forall _ T b | .exists _ T b => T :: typesOf b
  | .DtCons s dd _ | .DtSel s dd _ _ | .DtTester s dd _ => [.Datatype s dd]
  | .ite c a b => typesOf c ++ typesOf a ++ typesOf b
  | .set_empty T => [T]
  | .not a | .uneg a | .bvneg a | .bvnot a | .extract _ _ a | .zero_extend _ a
  | .sign_extend _ a | .set_singleton a | .ubv_to_int a | .sbv_to_int a
  | .int_to_bv _ a | .str_len a => typesOf a
  | .str_concat a b | .xor a b | .imp a b | .eq a b | .plus a b | .neg a b | .mult a b | .div a b | .mod a b
  | .lt a b | .gt a b | .leq a b | .geq a b | .and a b | .or a b | .Apply a b | .bvadd a b
  | .bvsub a b | .bvmul a b | .bvudiv a b | .bvurem a b | .bvult a b | .bvugt a b | .bvule a b
  | .bvuge a b | .qdiv a b | .bvsdiv a b | .bvsrem a b | .bvsmod a b | .bvslt a b | .bvsgt a b
  | .bvsle a b | .bvsge a b | .bvand a b | .bvor a b | .bvxor a b | .bvshl a b | .bvashr a b
  | .bvlshr a b | .set_union a b | .set_inter a b | .set_minus a b | .set_member a b
  | .set_subset a b | .select a b => typesOf a ++ typesOf b
  | .store a b c | .str_substr a b c => typesOf a ++ typesOf b ++ typesOf c
  | _ => []

mutual
/-- The type of a function value that the hints name. -/
def fnTy (tl : List native_String) : FnTy → Ty
  | .base T => tyOf tl T
  | .fn as b => .FunctionType (fnTys tl as) (fnTy tl b)
  | .set a => .SetType (fnTy tl a)
  | .tup as => .TupleType (fnTys tl as)
  | .map a b => .MapType (fnTy tl a) (fnTy tl b)
/-- The types of `fnTy`. -/
def fnTys (tl : List native_String) : List FnTy → List Ty
  | [] => []
  | a :: as => fnTy tl a :: fnTys tl as
end

/-- The fields of a constructor of the datatype `s`, of index `i`, from the field of index `j`
on. A field that the hints `fh` give a type of function values has that type, whose values the
script's sort of the field (the integers) codes; the check of the datatypes compares the sorts
(`dataCheck`). -/
def fieldsOfCons (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (s : native_String) (i : Nat) : SmtDatatypeCons → Nat → List (Id × Ty)
  | .unit, _ => []
  | .cons U c, j =>
    (fieldName s i j, match fh.lookup (s, i, j) with
      | some t => fnTy tl t
      | none => tyOf tl U) :: fieldsOfCons tl fh s i c (j + 1)

/-- The constructors of the datatype `s`, from the constructor of index `i` on. -/
def ctorsOfDt (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (s : native_String) : SmtDatatype → Nat → List (Id × List (Id × Ty))
  | .null, _ => []
  | .sum c d, i => (ctorName s i, fieldsOfCons tl fh s i c 0) :: ctorsOfDt tl fh s d (i + 1)

/-- The datatype `p.1` of the declaration `p.2`, with the names that its constructors and their
fields are read with, and the types of function values that the hints `fh` give its fields. -/
def dataOfDecl (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (p : native_String × SmtDatatypeDecl) : Data where
  name := idOf p.1
  decl := p.2
  ctors := ctorsOfDt tl fh p.1 (__smtx_dt_resolve (__smtx_dd_lookup p.1 p.2) p.2) 0
  tuple := tl.contains p.1

/-- The datatypes that the terms `ts` and the sorts `Ts` mention. -/
def datasOf (tl : List native_String) (fh : List ((native_String × Nat × Nat) × FnTy))
    (ts : List SmtTerm) (Ts : List SmtType) : List Data :=
  ((ts.flatMap typesOf ++ Ts).flatMap declsOfType).eraseDups.map (dataOfDecl tl fh)

/-- The datatypes are as the bridge asks (`DataOk`). -/
def dataCheck (D : List Data) : Bool :=
  decide (D.map (·.name)).Nodup &&
    decide (D.flatMap fun d => d.ctors.map (·.1)).Nodup &&
    decide (D.flatMap fun d => d.ctors.flatMap fun c => c.2.map (·.1)).Nodup &&
    (D.all fun d => d.ctors.all fun c => c.2.all fun f =>
      (kind D f.2).isSome && (!(foNames D).contains d.name || foInB (foNames D) f.2)) &&
    D.all fun d =>
      decide (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl =
        sumT D d.ctors) &&
      __smtx_type_wf (.Datatype (nm d.name) d.decl) &&
      (!d.tuple || d.ctors.length == 1)

theorem foData_of_check {D : List Data} (h : dataCheck D = true) : FoData D := by
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro d hd hn c hc f hf'
  have h2 := (h.1.2 d hd c hc f hf').2
  have hmem : (foNames D).contains d.name = true := List.contains_iff_mem.mpr hn
  rw [hmem, Bool.not_true, Bool.false_or] at h2
  exact foInB_spec h2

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
        vars := (fnVars e.tuples e.fns).map fun p => (idOf p.1, p.2)
        props := e.props }
      ((globalsOf e).map Prod.fst) rhs
  | _ => .Error

/-- The type of the results of the function values of a type. -/
def fnRet : Ty → Option Ty
  | .FunctionType _ B => some B
  | _ => none

/-- The type of the results of the function that the equation `e` of the head `f` defines: that of the
function values that `f` applies, where the hints name it as a dispatcher (the equation of a
lambda), whose results may be function values too, and that of its sort elsewhere. -/
def retOf (e : Equation) (lhs : SmtTerm) : Ty :=
  (((fnApps e.tuples e.fns).find? fun p => idOf p.1 == backHead lhs).bind (fnRet ·.2)).getD
    (tyOf e.tuples (resultTy e.params.length (headTy lhs)))

/-- The signature of the function that the equation `e` defines. -/
def sigOf (e : Equation) : Sig :=
  match __eo_to_smt e.term with
  | .eq lhs _ =>
    { name := backHead lhs
      params := e.params.map fun p => (idOf p.1, ((fnVars e.tuples e.fns).lookup p.1).getD (tyOf e.tuples p.2)),
      ret := retOf e lhs
      prop := ({} : BackHints).propE (bodyOf e)
      safe := e.safe }
  | _ => { name := "", params := [], ret := .UnitType }

section
omit [FunTyping] [FunCodes]

/-- The variables that `backLets` binds around a body are some. -/
def isLets : SmtTerm → Bool
  | .and (.eq (.ite (.xor (.eq (.String _) (.String _)) (.Boolean true)) _ _) _) _ => true
  | .eq (.ite (.xor (.eq (.String _) (.String _)) (.Boolean true)) _ _) _ => true
  | _ => false

mutual
/-- Whether the term `t` is read as a proposition (`BackHints.propE` of `backG`), without the expression that it is
read as: where the hints have the functions `apps` and the predicates `qs`, `gl` are the constants that are read as calls, and the predicates are `ps` for `t`
itself. -/
def isProp (apps qs : List Id) (gl : Thunk (List native_String)) (ps : List Id) : SmtTerm → Bool
  | .ite (.xor _ (.Boolean false)) a _ => isProp apps qs gl ps a
  | .ite (.xor (.eq (.String _) (.String _)) (.Boolean true)) _ _ => false
  | .ite (.xor c (.Boolean true)) b _ => !isLets c && isProp apps qs gl ps b
  | .ite c a b => isProp apps qs gl qs c || isProp apps qs gl qs a || isProp apps qs gl qs b
  | .not (.exists _ _ _) => true
  | .not a => isProp apps qs gl qs a
  | .imp a b | .eq a b => isProp apps qs gl qs a || isProp apps qs gl qs b
  | .and a r => isProp apps qs gl qs a || isPropAnd apps qs gl r
  | .or a r => isProp apps qs gl qs a || isPropOr apps qs gl r
  | .UConst s _ => ps.contains (idOf s) && gl.get.contains s
  | .Apply (.DtTester _ _ _) _ | .Apply (.DtSel _ _ _ _) _ => false
  | .Apply f _ => ps.contains (backHead f) && ((backCtor f).isNone && !apps.contains (backHead f))
  | _ => false

/-- Whether a conjunct of the rest `r` of a conjunction is read as a proposition. -/
def isPropAnd (apps qs : List Id) (gl : Thunk (List native_String)) : SmtTerm → Bool
  | .and a r => isProp apps qs gl qs a || isPropAnd apps qs gl r
  | _ => false

/-- Whether a disjunct of the rest `r` of a disjunction is read as a proposition. -/
def isPropOr (apps qs : List Id) (gl : Thunk (List native_String)) : SmtTerm → Bool
  | .or a r => isProp apps qs gl qs a || isPropOr apps qs gl r
  | _ => false
end

theorem propE_backLets {tl al gl} (al' : BackHints) (c : SmtTerm) (e : Expr) :
    al'.propE (backLets tl al gl c e) = (!isLets c && al'.propE e) := by
  unfold backLets isLets
  split <;> simp [BackHints.propE]

theorem propE_props {al al' : BackHints} (h : al.props = al'.props) (e : Expr) :
    al.propE e = al'.propE e := by
  unfold BackHints.propE; rw [h]
  split <;> first | rfl | exact propE_props h _

/-- An assumption is read as a proposition where its body is. -/
theorem propE_assumeOf (al al' : BackHints) (p b : Expr) : al.propE (assumeOf al' p b) = al.propE b := by
  unfold assumeOf; repeat' split
  all_goals simp only [BackHints.propE]

theorem propE_foldr_assumeOf (al al' : BackHints) (es : List Expr) (b : Expr) :
    al.propE (es.foldr (assumeOf al') b) = al.propE b := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.foldr_cons, propE_assumeOf, ih]

theorem propE_assumeEach (al al' : BackHints) (es : List Expr) (b : Expr) :
    al.propE (assumeEach al' es b) = al.propE b := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold assumeEach; split
    · simp only [BackHints.propE]; exact propE_foldr_assumeOf al al' es b
    · simp only [BackHints.propE]; exact ih


mutual
theorem propE_backG {tl} (al al' : BackHints) (gl : Thunk (List native_String)) (t : SmtTerm) :
    al'.propE (backG tl al gl.get t) = isProp al.apps al.props gl al'.props t := by
  unfold backG
  split
  case h_1 => simp only [isProp]; split <;> simp_all [BackHints.propE]
  case h_4 c a x =>
    simp only [isProp]
    split
    · split
      · rw [propE_assumeEach]; exact propE_backG al al' gl a
      · rw [propE_assumeOf]; exact propE_backG al al' gl a
    · split
      · rw [propE_assumeEach]; exact propE_backG al al' gl a
      · simp only [BackHints.propE]; exact propE_backG al al' gl a
    · rw [propE_assumeOf]; exact propE_backG al al' gl a
  case h_6 c b x h =>
    rw [propE_backLets, propE_backG al al' gl b, isProp]
    exact h
  case h_7 c a b h1 h2 h3 =>
    rw [isProp]
    · simp only [← propE_backG (tl := tl) al al gl c, ← propE_backG (tl := tl) al al gl a,
        ← propE_backG (tl := tl) al al gl b]
      split <;> simp_all [BackHints.propE]
    all_goals assumption
  case h_9 a h =>
    rw [isProp]
    · simp only [← propE_backG (tl := tl) al al gl a]
      split <;> simp_all [BackHints.propE]
    assumption
  case h_11 a b =>
    rw [isProp, ← propE_backG (tl := tl) al al gl a, ← propE_backG (tl := tl) al al gl b]
    simp only []
    split <;> simp_all [BackHints.propE]
  case h_12 a b =>
    rw [isProp, ← propE_backG (tl := tl) al al gl a, ← propE_backG (tl := tl) al al gl b]
    simp only []
    split <;> simp_all [BackHints.propE]
  case h_62 a r =>
    rw [isProp, ← propE_backG (tl := tl) al al gl a, ← propE_backAndG (tl := tl) al gl r,
      ← List.any_cons]
    simp only []
    split <;> simp_all [BackHints.propE]
  case h_63 a r =>
    rw [isProp, ← propE_backG (tl := tl) al al gl a, ← propE_backOrG (tl := tl) al gl r,
      ← List.any_cons]
    simp only []
    split <;> simp_all [BackHints.propE]
  all_goals first
    | simp [isProp, BackHints.propE]; done
    | simp only [isProp]; repeat' split
      all_goals simp_all [BackHints.propE]
termination_by sizeOf t

theorem propE_backAndG {tl} (al : BackHints) (gl : Thunk (List native_String)) (t : SmtTerm) :
    (backAndG tl al gl.get t).any al.propE = isPropAnd al.apps al.props gl t := by
  unfold backAndG
  split
  · next a r => rw [List.any_cons, propE_backG al al gl a, propE_backAndG al gl r, isPropAnd]
  · next h => unfold isPropAnd; split <;> simp_all
termination_by sizeOf t

theorem propE_backOrG {tl} (al : BackHints) (gl : Thunk (List native_String)) (t : SmtTerm) :
    (backOrG tl al gl.get t).any al.propE = isPropOr al.apps al.props gl t := by
  unfold backOrG
  split
  · next a r => rw [List.any_cons, propE_backG al al gl a, propE_backOrG al gl r, isPropOr]
  · next h => unfold isPropOr; split <;> simp_all
termination_by sizeOf t
end

/-- Whether the body of `e`, the right side of `t`, is read as a proposition. -/
def isPropBody (e : Equation) : SmtTerm → Bool
  | .eq _ rhs =>
    isProp (e.fns.apps.map fun p => idOf p.1) e.props (Thunk.mk fun _ => (globalsOf e).map Prod.fst) [] rhs
  | _ => false

/-- `sigOf`, which reads only the form of the body. -/
def sigOfFast (e : Equation) : Sig :=
  match __eo_to_smt e.term with
  | .eq lhs rhs =>
    { name := backHead lhs
      params := match e.params with
        | [] => []
        | ps => let vs := fnVars e.tuples e.fns
          ps.map fun p => (idOf p.1, (vs.lookup p.1).getD (tyOf e.tuples p.2))
      ret := retOf e lhs
      prop := match e.source with
        | none => isPropBody e (.eq lhs rhs)
        | some s => isPropBody e (__eo_to_smt s)
      safe := e.safe }
  | _ => { name := "", params := [], ret := .UnitType }

@[csimp] theorem sigOf_eq_fast : @sigOf = @sigOfFast := by
  funext e
  unfold sigOf
  have hp : ({} : BackHints).propE (bodyOf e) = isPropBody e (__eo_to_smt (e.source.getD e.term)) := by
    unfold bodyOf
    cases __eo_to_smt (e.source.getD e.term) <;> first
      | exact propE_backG _ {} (Thunk.mk fun _ => (globalsOf e).map Prod.fst) _
      | rfl
  split
  · next lhs rhs h =>
    simp only [sigOfFast, h]
    congr 1
    · cases e.params <;> rfl
    · rw [hp]
      cases hs : e.source with
      | none => simp only [Option.getD_none, h]
      | some s => rfl
  · next h =>
    unfold sigOfFast
    split
    · next h' => exact absurd h' (h _ _)
    · rfl

end

/-- The checks of the refinements of the result of the function of `e`, as expressions of its
parameters and of the variable of the result (`wrapRefs`). -/
def refsOf (e : Equation) : List (Id × Expr) :=
  if e.bare then [] else e.refs.map fun (y, t) => (idOf y,
    backG e.tuples
      { apps := e.fns.apps.map fun p => idOf p.1
        vars := (fnVars e.tuples e.fns).map fun p => (idOf p.1, p.2)
        props := e.props }
      ((globalsOf e).map Prod.fst) (__eo_to_smt t))

/-- The function that the equation `e` defines: its body, with the checks of its result. -/
def funOf (e : Equation) : FunDef :=
  .FunDef (sigOf e).name [] ((sigOf e).params.map Prod.fst) ((sigOf e).params.map Prod.snd)
    (sigOf e).ret (wrapRefs (refsOf e) (bodyOf e))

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
value, that of one that says where their applications fail (`fails`) or that orders them
(`ords`), that of a function whose arguments hold function values (`fargs`), such as the typing of a function
value, whose parameters are of the types of these arguments, and that of `freeSig` otherwise. -/
def freeSigH (tl : List native_String) (apps : List (native_String × Ty))
    (h : native_String × SmtType) (fails : List (native_String × Ty) := [])
    (ords : List (native_String × Ty) := []) (fargs : List (native_String × List Ty) := []) : Sig :=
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
      | _ =>
        match fargs.lookup h.1 with
        | some As =>
          if As.length == (argSorts h.2).length then
            { name := idOf h.1
              params := ((List.range As.length).zip As).map fun p => ("@p" ++ toString p.1, p.2)
              ret := (freeSig tl h).ret }
          else freeSig tl h
        | none => freeSig tl h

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

/-- The functions of one argument that the conjuncts of the branches of `t` apply, with their sorts. -/
def callsUnder : SmtTerm → List (native_String × SmtType)
  | .ite _ a b | .and a b => callsUnder a ++ callsUnder b
  | .Apply (.UConst s T) _ => [(s, T)]
  | _ => []

/-- The typing symbols that the typings of terms in the unrollings of typings (`r.typingCalls`)
apply, as `c = g x`. Some, such as the typings of contract modes, which leave out the invariants
of the datatypes, only these mention: they are free functions too, which the link can then answer
with the typing of their type. So are those that the unrolling of the typing of a set or of a datatype
applies in its branches, such as that of the function values that are the elements of a set, which
nothing else may name. -/
def typingHeads (r : TermSteps) : List (native_String × SmtType) :=
  (r.typingCalls.filterMap fun t => match __eo_to_smt t with
    | .eq _ (.Apply (.UConst s T) _) => some (s, T)
    | _ => none) ++ r.fresh.flatMap fun
      | .define _ rhs => match __eo_to_smt rhs with
        | .ite _ a b => callsUnder a ++ callsUnder b
        | _ => []
      | _ => []

/-- The function that a call applies, or a constant, with its sort. -/
def callHead : SmtTerm → Option (native_String × SmtType)
  | .Apply f _ => callHead f
  | .UConst s T => some (s, T)
  | _ => none

/-- The functions that lift the lambdas of the query: those of the calls that define the constants
of the lambdas (`TermSteps.lambdas`), but not the constants of other lambdas, which are variables of
the query: the bodies of two lambdas are compared as those of constants that the lambdas define. That
of a lambda which only the body of another lambda creates is in no other equation of `r`. A constant of
the query that defines another is no function: the lambda that it names may capture constants of the
input, which a function takes as arguments. -/
def liftHeads (r : TermSteps) : List (native_String × SmtType) :=
  (r.lambdas.filterMap fun e => do
    let c ← e.args.head?
    r.fresh.findSome? fun
      | .define k rhs => if k == c && !r.lambdas.any (·.args.head? == some rhs) then
          match __eo_to_smt rhs with
          | .UConst s T =>
            if r.query.any fun q => (consts (__eo_to_smt q)).any (·.1 == s) then none else some (s, T)
          | u => callHead u
        else none
      | _ => none) ++
  -- the functions of no parameters that lift closed lambdas
  r.lifts.filterMap fun e => match __eo_to_smt e.term with
    | .eq (.UConst s T) _ => some (s, T)
    | _ => none

/-- The arguments of the call `t`, in order. -/
def callArgs : SmtTerm → List SmtTerm
  | .Apply f a => callArgs f ++ [a]
  | _ => []

/-- The function that the call `t` applies, with the types of its arguments, if it has all of them and
some are constants of `vs`: these have the types of `vs`, and the others those of their sorts. -/
def argTypes (tl : List native_String) (vs : List (native_String × Ty)) (t : SmtTerm) :
    Option (native_String × List Ty) :=
  match callHead t with
  | some (s, T) =>
    let ts := ((callArgs t).zip (argSorts T)).map fun (a, A) => match a with
      | .UConst v _ => (vs.lookup v, tyOf tl A)
      | _ => (none, tyOf tl A)
    if (callArgs t).length == (argSorts T).length && ts.any (·.1.isSome) then
      some (s, ts.map fun (U, A) => U.getD A) else none
  | none => none

/-- The functions that `t` applies to all their arguments, some of which are constants of `vs`, with
the types of these arguments (`argTypes`). -/
def fnArgHeads (tl : List native_String) (vs : List (native_String × Ty)) :
    SmtTerm → List (native_String × List Ty)
  | .ite c a b => fnArgHeads tl vs c ++ fnArgHeads tl vs a ++ fnArgHeads tl vs b
  | .not a | .uneg a | .bvneg a | .bvnot a | .extract _ _ a | .zero_extend _ a
  | .sign_extend _ a | .set_singleton a | .exists _ _ a | .ubv_to_int a | .sbv_to_int a
  | .int_to_bv _ a | .str_len a => fnArgHeads tl vs a
  | .xor a b | .str_concat a b => fnArgHeads tl vs a ++ fnArgHeads tl vs b
  | .str_substr a b c => fnArgHeads tl vs a ++ fnArgHeads tl vs b ++ fnArgHeads tl vs c
  | .imp a b | .eq a b | .plus a b | .neg a b | .mult a b | .div a b | .mod a b | .lt a b
  | .gt a b | .leq a b | .geq a b | .and a b | .or a b | .bvadd a b | .bvsub a b | .bvmul a b
  | .bvudiv a b | .bvurem a b | .bvult a b | .bvugt a b | .bvule a b | .bvuge a b
  | .qdiv a b | .bvsdiv a b | .bvsrem a b | .bvsmod a b | .bvslt a b | .bvsgt a b | .bvsle a b
  | .bvsge a b | .bvand a b | .bvor a b | .bvxor a b | .bvshl a b | .bvashr a b
  | .bvlshr a b | .set_union a b | .set_inter a b | .set_minus a b | .set_member a b
  | .set_subset a b | .select a b => fnArgHeads tl vs a ++ fnArgHeads tl vs b
  | .store a b c => fnArgHeads tl vs a ++ fnArgHeads tl vs b ++ fnArgHeads tl vs c
  | .Apply f a => (argTypes tl vs (.Apply f a)).toList ++ fnArgHeads tl vs f ++ fnArgHeads tl vs a
  | _ => []

/-- The functions that the query and the equations of `r` apply to variables of function values
(`fnArgHeads`), such as the typings of these, with the types of their parameters. -/
def fnArgs (r : TermSteps) : List (native_String × List Ty) :=
  (r.query.map __eo_to_smt ++ r.equations.map fun e => __eo_to_smt e.term).flatMap
    (fnArgHeads r.tuples (fnVars r.tuples r.fns))

/-- The constants of those that give the codes of uninterpreted functions (`FnHints.codes`) that the
query or the steps mention: the typing of a refined type may apply a function that the query doesn't. -/
def unintHeads (r : TermSteps) : List (native_String × SmtType) :=
  if r.fns.codes.isEmpty then [] else
  ((r.query ++ r.facts).flatMap fun t => consts (__eo_to_smt t)).filter fun p =>
    r.fns.codes.contains (idOf p.1)

/-- The signature `s`, marked as that of a function whose calls never get stuck where it is named
in `ns`, and as that of the failures of the applications of codes where it is named in `cf`. -/
def markSig (ns : List String) (cf : List Id) (s : Sig) : Sig :=
  { s with safe := ns.contains s.name, codeFail := cf.contains s.name }

/-- The sort of functions `T` with Booleans for its results. -/
def boolRes : SmtType → SmtType
  | .FunType A R => .FunType A (boolRes R)
  | _ => .Bool

/-- The functions that the hints name as those that apply codes of function values, and as those of
the failures of these applications, where only the facts and the definitions of the steps call them: the
instances of a quantifier may apply function values of types that the query applies none of, and so
may the definition of whether two function values differ at an argument. So may only these have constant
maps (`FnHints.consts`), such as that argument. -/
def codeHeads (r : TermSteps) : List (native_String × SmtType) :=
  if r.fns.codeFails.isEmpty && r.fns.consts.isEmpty then [] else
    ((r.base ++ r.facts ++ r.fresh.filterMap fun st => match st with
      | .define _ rhs | .defineGuarded _ _ rhs | .defineGuardedR _ _ rhs => some rhs
      | _ => none).flatMap fun t => heads (__eo_to_smt t)).filter fun p =>
      r.fns.consts.contains (idOf p.1) || r.fns.codeFails.any fun q => q.1 == p.1 || q.2 == p.1

/-! ### The functions of the terms of the certificate, before these are converted

`failHeads`, `typingHeads` and `codeHeads` look for a few functions in all the terms of the certificate, and
take longer to convert these to SMT terms than to look at them. -/

section
omit [FunTyping] [FunCodes]

/-- The term `t` is a constant, a constructor or a selector, or a call of one of these. -/
def appliesConst : Term → Bool
  | .UConst _ _ | .DtCons _ _ _ | .DtSel _ _ _ _ => true
  | .Apply f _ => appliesConst f
  | _ => false

theorem eo_to_smt_applies {f : Term} (h : appliesConst f = true) (a : Term) :
    __eo_to_smt (.Apply f a) = .Apply (__eo_to_smt f) (__eo_to_smt a) := by
  iterate 3
    cases f <;> first | rfl | simp only [appliesConst, Bool.false_eq_true] at h
    rename_i f _
  cases f <;> first | rfl | simp only [appliesConst, Bool.false_eq_true] at h

/-- The connective of a term: 1 for `not`, 2 for `and`, 3 for `or`, 4 for `imp`, 5 for `eq`, 6 for `ite`, and 7 for
others. -/
def connective : SmtTerm → Nat
  | .not _ => 1
  | .and _ _ => 2
  | .or _ _ => 3
  | .imp _ _ => 4
  | .eq _ _ => 5
  | .ite _ _ _ => 6
  | _ => 7

/-- The connective of the term that `t` is converted to (`connective`), or 0 where `t` doesn't show it. -/
def connectiveE : Term → Nat
  | .Apply (.UOp .not) _ => 1
  | .Apply (.Apply (.UOp .and) _) _ => 2
  | .Apply (.Apply (.UOp .or) _) _ => 3
  | .Apply (.Apply (.UOp .imp) _) _ => 4
  | .Apply (.Apply (.UOp .eq) _) _ => 5
  | .Apply (.Apply (.Apply (.UOp .ite) _) _) _ => 6
  | .UConst _ _ | .Boolean _ | .Numeral _ => 7
  | .Apply f _ => if appliesConst f then 7 else 0
  | _ => 0

theorem connectiveE_spec {t : Term} (h : connectiveE t ≠ 0) : connective (__eo_to_smt t) = connectiveE t := by
  unfold connectiveE at h ⊢
  split at h <;> try rfl
  · split at h
    · next hf => simp only [hf, ite_true, eo_to_smt_applies hf, connective]
    · exact absurd rfl h
  · exact absurd rfl h

theorem connectiveE_or {t : Term} (h : connectiveE t = 3) : ∃ x y, t = .Apply (.Apply (.UOp .or) x) y := by
  unfold connectiveE at h
  split at h <;> first | exact ⟨_, _, rfl⟩ | cases h | (split at h <;> cases h)

theorem connectiveE_imp {t : Term} (h : connectiveE t = 4) : ∃ x y, t = .Apply (.Apply (.UOp .imp) x) y := by
  unfold connectiveE at h
  split at h <;> first | exact ⟨_, _, rfl⟩ | cases h | (split at h <;> cases h)

theorem connectiveE_ite {t : Term} (h : connectiveE t = 6) :
    ∃ x y z, t = .Apply (.Apply (.Apply (.UOp .ite) x) y) z := by
  unfold connectiveE at h
  split at h <;> first | exact ⟨_, _, _, rfl⟩ | cases h | (split at h <;> cases h)

/-- The functions that the conversion of `t` calls whose names are in `p` (`heads`), before those of `acc`. -/
def headsP (p : native_String → Bool) : Term → List (native_String × SmtType) → List (native_String × SmtType)
  | .Apply (.UOp .not) a, acc => headsP p a acc
  | .Apply (.Apply (.UOp .and) a) b, acc | .Apply (.Apply (.UOp .or) a) b, acc
  | .Apply (.Apply (.UOp .imp) a) b, acc | .Apply (.Apply (.UOp .eq) a) b, acc
  | .Apply (.Apply (.UOp .plus) a) b, acc | .Apply (.Apply (.UOp .neg) a) b, acc
  | .Apply (.Apply (.UOp .mult) a) b, acc | .Apply (.Apply (.UOp .lt) a) b, acc
  | .Apply (.Apply (.UOp .leq) a) b, acc | .Apply (.Apply (.UOp .gt) a) b, acc
  | .Apply (.Apply (.UOp .geq) a) b, acc => headsP p a (headsP p b acc)
  | .Apply (.Apply (.Apply (.UOp .ite) c) a) b, acc => headsP p c (headsP p a (headsP p b acc))
  | .Apply (.UConst i T) a, acc =>
    let acc := headsP p a acc
    if p (native_uconst_id i) then (native_uconst_id i, __eo_to_smt_type T) :: acc else acc
  | .UConst _ _, acc | .DtCons _ _ _, acc | .DtSel _ _ _ _, acc | .Boolean _, acc | .Numeral _, acc => acc
  | .Apply f a, acc =>
    if appliesConst f then headsP p f (headsP p a acc)
    else (heads (__eo_to_smt (.Apply f a))).filter (fun q => p q.1) ++ acc
  | t, acc => (heads (__eo_to_smt t)).filter (fun q => p q.1) ++ acc

theorem applies_ne_uconst {f : Term} (h : appliesConst f = true) (hn : ∀ i T, f = .UConst i T → False)
    (s : native_String) (T : SmtType) : __eo_to_smt f ≠ .UConst s T := by
  cases f <;> try first | exact (hn _ _ rfl).elim | (simp only [appliesConst, Bool.false_eq_true] at h; done)
  · next f a =>
    rw [eo_to_smt_applies (show appliesConst f = true from h)]
    exact fun h => by cases h
  all_goals
    show native_ite (__eo_to_smt_reserved_datatype_name _) _ _ ≠ _
    cases __eo_to_smt_reserved_datatype_name _ <;> exact fun h => by cases h

theorem heads_apply {f : SmtTerm} (h : ∀ s T, f ≠ .UConst s T) (a : SmtTerm) :
    heads (.Apply f a) = heads f ++ heads a := by
  cases f <;> first | rfl | exact absurd rfl (h _ _)

theorem headsP_eq (p : native_String → Bool) (t : Term) (acc : List (native_String × SmtType)) :
    headsP p t acc = (heads (__eo_to_smt t)).filter (fun q => p q.1) ++ acc := by
  have h2 : ∀ {g : SmtTerm} {a b : Term} {acc l : List (native_String × SmtType)},
      heads g = heads (__eo_to_smt a) ++ heads (__eo_to_smt b) →
      l = (heads (__eo_to_smt a)).filter (fun q => p q.1) ++
        ((heads (__eo_to_smt b)).filter (fun q => p q.1) ++ acc) →
      l = (heads g).filter (fun q => p q.1) ++ acc := fun hg hl => by
    rw [hl, hg, List.filter_append, List.append_assoc]
  fun_induction headsP p t acc
  case case13 c a b acc ih1 ih2 ih3 =>
    rw [ih3, ih2, ih1]
    show _ = (heads (.ite (__eo_to_smt c) (__eo_to_smt a) (__eo_to_smt b))).filter _ ++ acc
    simp only [heads, List.filter_append, List.append_assoc]
  case case1 ih => exact ih
  case case14 i T a acc acc' hp ih =>
    show _ = (heads (.Apply (.UConst (native_uconst_id i) (__eo_to_smt_type T)) (__eo_to_smt a))).filter _ ++ acc
    simp only [acc', ih, heads, List.filter_cons, hp, ite_true, List.cons_append]
  case case15 i T a acc acc' hp ih =>
    show _ = (heads (.Apply (.UConst (native_uconst_id i) (__eo_to_smt_type T)) (__eo_to_smt a))).filter _ ++ acc
    simp only [acc', ih, heads, List.filter_cons, hp]
    rfl
  case case17 s d i acc =>
    show _ = (heads (native_ite (__eo_to_smt_reserved_datatype_name s) _ _)).filter _ ++ acc
    cases __eo_to_smt_reserved_datatype_name s <;> rfl
  case case18 s d i j acc =>
    show _ = (heads (native_ite (__eo_to_smt_reserved_datatype_name s) _ _)).filter _ ++ acc
    cases __eo_to_smt_reserved_datatype_name s <;> rfl
  case case21 f a acc _ _ _ _ _ _ _ _ _ _ _ _ _ hc hf ih1 ih2 =>
    refine h2 ?_ (ih2.trans (by rw [ih1]))
    rw [eo_to_smt_applies hf, heads_apply (applies_ne_uconst hf hc)]
  all_goals first
    | (next ih1 ih2 => exact h2 rfl (ih2.trans (by rw [ih1])))
    | rfl

/-- The constants of the conversion of `t` whose names are in `p` (`consts`), before those of `acc`. -/
def constsP (p : native_String → Bool) : Term → List (native_String × SmtType) → List (native_String × SmtType)
  | .Apply (.UOp .not) a, acc => constsP p a acc
  | .Apply (.Apply (.UOp .and) a) b, acc | .Apply (.Apply (.UOp .or) a) b, acc
  | .Apply (.Apply (.UOp .imp) a) b, acc | .Apply (.Apply (.UOp .eq) a) b, acc
  | .Apply (.Apply (.UOp .plus) a) b, acc | .Apply (.Apply (.UOp .neg) a) b, acc
  | .Apply (.Apply (.UOp .mult) a) b, acc | .Apply (.Apply (.UOp .lt) a) b, acc
  | .Apply (.Apply (.UOp .leq) a) b, acc | .Apply (.Apply (.UOp .gt) a) b, acc
  | .Apply (.Apply (.UOp .geq) a) b, acc => constsP p a (constsP p b acc)
  | .Apply (.Apply (.Apply (.UOp .ite) c) a) b, acc => constsP p c (constsP p a (constsP p b acc))
  | .Apply (.UConst _ _) a, acc => constsP p a acc
  | .UConst i T, acc => if p (native_uconst_id i) then (native_uconst_id i, __eo_to_smt_type T) :: acc else acc
  | .Boolean _, acc | .Numeral _, acc => acc
  | .Apply f a, acc =>
    if appliesConst f then constsP p f (constsP p a acc)
    else (consts (__eo_to_smt (.Apply f a))).filter (fun q => p q.1) ++ acc
  | t, acc => (consts (__eo_to_smt t)).filter (fun q => p q.1) ++ acc

theorem consts_apply {f a : SmtTerm} (h : ∀ s T, f ≠ .UConst s T) :
    consts (.Apply f a) = consts f ++ consts a := by
  cases f <;> first | rfl | exact absurd rfl (h _ _)

theorem constsP_eq (p : native_String → Bool) (t : Term) (acc : List (native_String × SmtType)) :
    constsP p t acc = (consts (__eo_to_smt t)).filter (fun q => p q.1) ++ acc := by
  have h2 : ∀ {g : SmtTerm} {a b : Term} {acc l : List (native_String × SmtType)},
      consts g = consts (__eo_to_smt a) ++ consts (__eo_to_smt b) →
      l = (consts (__eo_to_smt a)).filter (fun q => p q.1) ++
        ((consts (__eo_to_smt b)).filter (fun q => p q.1) ++ acc) →
      l = (consts g).filter (fun q => p q.1) ++ acc := fun hg hl => by
    rw [hl, hg, List.filter_append, List.append_assoc]
  fun_induction constsP p t acc
  case case13 c a b acc ih1 ih2 ih3 =>
    rw [ih3, ih2, ih1]
    show _ = (consts (.ite (__eo_to_smt c) (__eo_to_smt a) (__eo_to_smt b))).filter _ ++ acc
    simp only [consts, List.filter_append, List.append_assoc]
  case case1 ih => exact ih
  case case14 ih => exact ih
  case case15 i T acc hp =>
    show _ = (consts (.UConst (native_uconst_id i) (__eo_to_smt_type T))).filter _ ++ acc
    simp only [consts, List.filter_cons, hp, ite_true, List.filter_nil, List.cons_append, List.nil_append]
  case case16 i T acc hp =>
    show _ = (consts (.UConst (native_uconst_id i) (__eo_to_smt_type T))).filter _ ++ acc
    simp only [consts, List.filter_cons, hp, List.filter_nil]
    rfl
  case case19 f a acc _ _ _ _ _ _ _ _ _ _ _ _ _ hc hf ih1 ih2 =>
    refine h2 ?_ (ih2.trans (by rw [ih1]))
    rw [eo_to_smt_applies hf, consts_apply (applies_ne_uconst hf hc)]
  all_goals first
    | (next ih1 ih2 => exact h2 rfl (ih2.trans (by rw [ih1])))
    | rfl

/-- `unintHeads`, looking at the terms as they are. -/
def unintHeadsOnce (r : TermSteps) : List (native_String × SmtType) :=
  if r.fns.codes.isEmpty then [] else
  let p := fun s => r.fns.codes.contains (idOf s)
  r.query.foldr (constsP p) (r.facts.foldr (constsP p) [])

theorem foldr_constsP (p : native_String → Bool) (ts : List Term) (acc : List (native_String × SmtType)) :
    ts.foldr (constsP p) acc = (ts.flatMap fun t => consts (__eo_to_smt t)).filter (fun q => p q.1) ++ acc := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.foldr_cons, ih, constsP_eq, List.flatMap_cons, List.filter_append, List.append_assoc]

@[csimp] theorem unintHeads_eq_once : @unintHeads = @unintHeadsOnce := by
  funext r
  simp only [unintHeads, unintHeadsOnce, foldr_constsP, List.append_nil, List.flatMap_append, List.filter_append]

/-! ### Each of the functions, looking at the terms as they are -/

/-- `callsUnder` of the conversion of a term. -/
def callsUnderE : Term → List (native_String × SmtType)
  | .Apply (.Apply (.Apply (.UOp .ite) _) a) b | .Apply (.Apply (.UOp .and) a) b =>
    callsUnderE a ++ callsUnderE b
  | t =>
    match t with
    | .Apply (.UOp .not) _ | .Apply (.Apply (.UOp .or) _) _ | .Apply (.Apply (.UOp .imp) _) _
    | .Apply (.Apply (.UOp .eq) _) _ | .UConst _ _ | .Boolean _ | .Numeral _ => []
    | t => callsUnder (__eo_to_smt t)

theorem callsUnderE_eq (t : Term) : callsUnderE t = callsUnder (__eo_to_smt t) := by
  fun_induction callsUnderE t
  case case1 c a b ih1 ih2 => rw [ih1, ih2]; rfl
  case case2 a b ih1 ih2 => rw [ih1, ih2]; rfl
  all_goals rfl

/-- The functions of one argument that the branches of `t` apply. -/
def branchCalls : SmtTerm → List (native_String × SmtType)
  | .ite _ a b => callsUnder a ++ callsUnder b
  | _ => []

/-- `branchCalls` of the conversion of a term. -/
def branchCallsE : Term → List (native_String × SmtType)
  | .Apply (.Apply (.Apply (.UOp .ite) _) a) b => callsUnderE a ++ callsUnderE b
  | t => if connectiveE t != 0 then [] else branchCalls (__eo_to_smt t)

theorem branchCallsE_eq (t : Term) : branchCallsE t = branchCalls (__eo_to_smt t) := by
  unfold branchCallsE
  split
  · rw [callsUnderE_eq, callsUnderE_eq]; rfl
  · next hn =>
    split
    · next hc =>
      have h := connectiveE_spec (by simpa using hc)
      unfold branchCalls
      split
      · next he =>
        rw [he] at h
        obtain ⟨x, y, z, hx⟩ := connectiveE_ite h.symm
        exact (hn x y z hx).elim
      · rfl
    · rfl

/-- `typingHeads`, which converts only the definitions with branches. -/
def typingHeadsOnce (r : TermSteps) : List (native_String × SmtType) :=
  (r.typingCalls.filterMap fun t => match __eo_to_smt t with
    | .eq _ (.Apply (.UConst s T) _) => some (s, T)
    | _ => none) ++ r.fresh.flatMap fun
      | .define _ rhs => branchCallsE rhs
      | _ => []

@[csimp] theorem typingHeads_eq_once : @typingHeads = @typingHeadsOnce := by
  funext r
  unfold typingHeads typingHeadsOnce
  refine congrArg _ (congrArg (List.flatMap · r.fresh) (funext fun st => ?_))
  cases st <;> try rfl
  exact (branchCallsE_eq _).symm

/-- Whether the clause `t` may be one that `failHeads` reads. -/
def mayFail : Term → Bool
  | .Apply (.Apply (.UOp .imp) _) c => match c with
    | .Apply (.Apply (.UOp .or) x) _ => connectiveE x == 0 || connectiveE x == 1
    | c => connectiveE c == 0
  | t => connectiveE t == 0

/-- `failHeads`, which converts only the facts that may be of its form (`mayFail`). -/
def failHeadsOnce (r : TermSteps) : List (native_String × SmtType) :=
  r.facts.flatMap fun t => if !mayFail t then [] else match __eo_to_smt t with
    | .imp _ (.or (.not (.eq fa fb)) (.or (.and (.not _) _) (.Boolean false))) =>
      ([defOf r fa, defOf r fb].filterMap id).flatMap heads
    | _ => []

theorem mayFail_spec {t : Term} {g fa fb a b : SmtTerm}
    (h : __eo_to_smt t = .imp g (.or (.not (.eq fa fb)) (.or (.and (.not a) b) (.Boolean false)))) :
    mayFail t = true := by
  have key : ∀ {t : Term} {k : Nat}, connective (__eo_to_smt t) = k → connectiveE t = 0 ∨ connectiveE t = k :=
    fun {t k} hk => (Decidable.em (connectiveE t = 0)).imp_right fun h0 => (connectiveE_spec h0).symm.trans hk
  unfold mayFail
  split
  · next b' c =>
    have hc : __eo_to_smt c = .or (.not (.eq fa fb)) (.or (.and (.not a) b) (.Boolean false)) :=
      (SmtTerm.imp.inj h).2
    split
    · next x y =>
      have hx : __eo_to_smt x = .not (.eq fa fb) := (SmtTerm.or.inj hc).1
      simpa using key (t := x) (k := 1) (by rw [hx]; rfl)
    · next hn =>
      rcases key (t := c) (k := 3) (by rw [hc]; rfl) with h0 | h3
      · simp [h0]
      · exact (connectiveE_or h3).elim fun x hx => hx.elim fun y hy => (hn _ _ hy).elim
  · next hn =>
    rcases key (t := t) (k := 4) (by rw [h]; rfl) with h0 | h4
    · simp [h0]
    · exact (connectiveE_imp h4).elim fun x hx => hx.elim fun y hy => (hn _ _ hy).elim

@[csimp] theorem failHeads_eq_once : @failHeads = @failHeadsOnce := by
  funext r
  unfold failHeads failHeadsOnce
  rw [List.flatMap_map]
  refine congrArg (List.flatMap · r.facts) (funext fun t => ?_)
  split
  · next h => simp [mayFail_spec h]
  · split <;> rfl

/-- `codeHeads`, looking for its functions in the terms as they are (`headsP`). -/
def codeHeadsOnce (r : TermSteps) : List (native_String × SmtType) :=
  if r.fns.codeFails.isEmpty && r.fns.consts.isEmpty then [] else
    (r.base ++ r.facts ++ r.fresh.filterMap fun st => match st with
      | .define _ rhs | .defineGuarded _ _ rhs | .defineGuardedR _ _ rhs => some rhs
      | _ => none).foldr (headsP fun s =>
        r.fns.consts.contains (idOf s) || r.fns.codeFails.any fun q => q.1 == s || q.2 == s) []

@[csimp] theorem codeHeads_eq_once : @codeHeads = @codeHeadsOnce := by
  funext r
  unfold codeHeads codeHeadsOnce
  refine congrArg (ite _ _) ?_
  have key : ∀ (p : native_String → Bool) (ts : List Term),
      (ts.flatMap fun t => heads (__eo_to_smt t)).filter (fun q => p q.1) = ts.foldr (headsP p) [] := by
    intro p ts
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.flatMap_cons, List.filter_append, ih, List.foldr_cons, headsP_eq]
  exact key (fun s => r.fns.consts.contains (idOf s) || r.fns.codeFails.any fun q => q.1 == s || q.2 == s) _

end

/-- The functions that the hints name as those of the failures of the applications of codes of
function values, of the sorts of the arguments of the functions of `hs` that apply these codes. -/
def codeFailHints (r : TermSteps) (hs : List (native_String × SmtType)) :
    List (native_String × SmtType) :=
  r.fns.codeFails.filterMap fun p => (hs.lookup p.2).map fun T => (p.1, boolRes T)

/-- The functions that the query, the equations of `r` and the bodies of its
lambdas call, those that apply codes and give constant maps (`codeHeads`), those that only the assumptions of a body call (in the
equation's source), the typing symbols of the unrollings of typings (`typingHeads`), the functions
that lift lambdas (`liftHeads`) and those of no parameters that the bodies mention as constants
(`globalsOf`) and that give the codes of uninterpreted functions in these or in the steps (`unintHeads`)
included, with their sorts. -/
def freeHeads (r : TermSteps) : List (native_String × SmtType) :=
  ((r.query.map __eo_to_smt ++ (r.equations ++ r.lambdas).flatMap fun e =>
        __eo_to_smt e.term :: (e.source.map __eo_to_smt).toList).flatMap heads ++
      r.equations.flatMap globalsOf ++ unintHeads r ++ failHeads r ++ typingHeads r ++ codeHeads r ++
        liftHeads r).eraseDups

/-- The functions that the hints name as those that say where the calls of functions of `S` have no value
(`FnHints.noVals`): of Booleans, and of the parameters of these. -/
def noValSigs (ns : List (String × String)) (S : List Sig) : List Sig :=
  ns.filterMap fun (f, g) => (S.find? (·.name == g)).map fun s =>
    { name := f, params := s.params, ret := .BooleanType, noVal := some s.name }

theorem noValSigs_spec {ns : List (String × String)} {S : List Sig} {s : Sig} (h : s ∈ noValSigs ns S) :
    ∃ g ∈ S, s = { name := s.name, params := g.params, ret := .BooleanType, noVal := some g.name } := by
  obtain ⟨p, -, h⟩ := List.mem_filterMap.mp h
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, List.mem_of_find?_eq_some hg, rfl⟩

/-- The signatures of the functions of `freeHeads` that no equation defines, and those of the
failures of the applications of codes that the hints name (`codeFailHints`), and of those that the
certificate doesn't have (`FnHints.calls`), and those that say where the calls of the functions of the
equations have no value (`noValSigs`).
Nothing is known of them but which never get stuck (`TermSteps.safe`): the theorems hold whatever
their bodies or their graphs are, among those of their types. -/
def freeSigs (r : TermSteps) : List Sig :=
  let hs := freeHeads r
  -- shared by the functions, as reading the bodies of all equations again for each takes long
  let S := sigsOf r.equations
  let as := fnArgs r
  (((hs ++ (failHints r ++ appHints r ++ ordHints r ++ codeFailHints r hs ++ r.fns.calls).filter fun p => hs.all (·.1 != p.1)).filter fun h =>
    S.all fun s => s.name != idOf h.1).map fun h =>
      markSig r.safe (r.fns.codeFails.map fun p => idOf p.1) (freeSigH r.tuples (fnApps r.tuples r.fns) h (fnFails r.tuples r.fns)
        (fnOrds r.tuples r.fns) as)) ++ noValSigs r.fns.noVals S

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
  rcases List.mem_append.mp hs with hs | hs
  swap
  · obtain ⟨g, -, h⟩ := noValSigs_spec hs
    rw [h]
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
  simp only [markSig, freeSigH, fnOrds, hr, List.map_nil, List.lookup_nil]
  repeat' split
  all_goals first | rfl

/-- No function that no equation defines is a predicate. -/
theorem freeSigs_prop (r : TermSteps) : ∀ s ∈ freeSigs r, s.prop = false := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  swap
  · obtain ⟨g, -, h⟩ := noValSigs_spec hs
    rw [h]
  obtain ⟨h, -, rfl⟩ := List.mem_map.mp hs
  simp only [markSig, freeSigH]
  repeat' split
  all_goals first | rfl

/-- The functions of the equations that are predicates are those whose bodies read as
propositions. -/
theorem sigOf_prop_eq (e : Equation) (h : (sigOf e).prop = true) :
    ({} : BackHints).propE (bodyOf e) = true := by
  unfold sigOf at h
  split at h
  · exact h
  · cases h


/-- The signatures of the functions of `r`: those that its equations define, then the others. -/
def sigsR (r : TermSteps) : List Sig := sigsOf r.equations ++ freeSigs r

/-- The sorts of the functions that no equation defines (`freeSigs`): those of `freeHeads`, and those
that the hints name (`failHints`, `appHints`, `ordHints`), as the facts apply them, and those that the
certificate doesn't have (`FnHints.calls`). Their signatures may mention datatypes that no term of the equations, the base clauses or the query has. -/
def freeSorts (r : TermSteps) : List SmtType :=
  let hs := freeHeads r
  let names := (failHints r ++ appHints r ++ ordHints r).map (·.1)
  let hinted := if names.isEmpty then [] else
    ((r.facts.map __eo_to_smt).flatMap fun t => heads t ++ consts t).filter fun p =>
      names.contains p.1
  ((hs ++ hinted ++ r.fns.calls).map (·.2)).eraseDups

/-- The datatypes of the certificate: those that its equations and its lambdas, with the
sorts of their parameters, its base clauses and its query mention, and those of the sorts of the functions that
no equation defines (`freeSorts`). Where the script has function values, whose types may mention
others, or compares lambdas, those that the certificate declares are too (`TermSteps.sorts`), if the bridge reads them. -/
def dataOf (r : TermSteps) : List Data :=
  let datas (Ts : List SmtType) := datasOf r.tuples r.fns.fields
    (((r.equations ++ r.lambdas).flatMap fun e =>
        __eo_to_smt e.term :: (e.source.map __eo_to_smt).toList) ++
      (r.base ++ r.query).map __eo_to_smt)
    ((r.equations ++ r.lambdas).flatMap (fun e => e.params.map (·.2)) ++ freeSorts r ++ Ts)
  if r.sorts.isEmpty then datas [] else
    let D := datas r.sorts
    if dataCheck D then D else datas []

/-- The program of the functions that the equations define, with the datatypes `D`, which have no
type parameters and no invariants. -/
def programOf (D : List Data) (eqs : List Equation) : Program :=
  .Program (eqs.map funOf) (D.flatMap ctorsOfData) (D.map fun d => .Sort d.name [] none none) []
    .NoFunctionEquality .PartialFunctions

/-- The functions of the signatures `U`, with the bodies `bodies`, but for those that apply
function values (`Sig.app`), which the semantics applies itself (`AppSig`). -/
def freeDefs (U : List Sig) (bodies : List Expr) : List FunDef :=
  (U.zip bodies).filterMap fun p =>
    if p.1.app || p.1.fail then none else some (.FunDef p.1.name [] (p.1.params.map Prod.fst) (p.1.params.map Prod.snd) p.1.ret p.2)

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

/-- The free variables of the clauses `base`: their constants, other than the functions of `S`. -/
def varsOf (tl : List native_String) (fv : List (native_String × Ty)) (S : List Sig)
    (base : List Term) : List (Id × Ty) :=
  (((base.flatMap fun t => consts (__eo_to_smt t)).eraseDups.map
    fun p => (idOf p.1, (fv.lookup p.1).getD (tyOf tl p.2))).filter fun p =>
      S.all fun s => p.1 != s.name)

/-- The names of the functions of `r` that apply function values, its variables that are function
values, with their types, and its functions of no parameters. -/
def appIds (r : TermSteps) : BackHints :=
  { apps := r.fns.apps.map fun p => idOf p.1
    vars := (fnVars r.tuples r.fns).map fun p => (idOf p.1, p.2)
    calls := ((sigsR r).filter fun s => s.params.isEmpty).map fun s => nm s.name
    props := ((sigsOf r.equations).filter (·.prop)).map (·.name) }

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
a Boolean. The body may get stuck: `fsafeB` tells whether it can't. -/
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
  | .Assume p b => if infer D S Γ p = some .bool then inferQ D S Γ b else none
  | .PropAssume (.Forall ps q) b =>
    if formulaCheck D S Γ (.Forall ps q) then inferQ D S Γ b else none
  | .IfExpr c a b =>
    if infer D S Γ c = some .bool then
      match inferQ D S Γ a, inferQ D S Γ b with
      | some a', some b' => some (.IfExpr c a' b')
      | _, _ => none
    else none
  | .And es => (inferQs D S Γ es).map .And
  | .Or es => (inferQs D S Γ es).map .Or
  | .Not a => (inferQ D S Γ a).map .Not
  | .Implies a b => match inferQ D S Γ a, inferQ D S Γ b with
    | some a', some b' => some (.Implies a' b')
    | _, _ => none
  | _ => none

/-- The expressions of the fragment of the expressions `es` of the query, if they are some. -/
def inferQs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es =>
    match inferQ D S Γ e, inferQs D S Γ es with
    | some e', some es' => some (e' :: es')
    | _, _ => none
end

/-- `T` is the type of the Booleans. -/
def isBoolTy : Ty → Bool
  | .BooleanType => true
  | _ => false

theorem isBoolTy_eq {T : Ty} (h : isBoolTy T = true) : T = .BooleanType := by
  cases T <;> simp [isBoolTy] at h ⊢

/-- Whether the body of the quantifier `p` can't get stuck where the facts `Φ` hold (`FSafeF`). -/
def fsafeFB (D : List Data) (S : List Sig) (Φ : List (Expr × Bool)) (Γ : List (Id × Ty)) :
    Expr → Bool
  | .Forall ps b =>
    safeP D S (factsUnder ((paramPairs ps).map Prod.fst) Φ) (paramPairs ps ++ Γ) b
  | _ => true

theorem fsafeFB_spec {D : List Data} {S : List Sig} {Φ : List (Expr × Bool)} {Γ : List (Id × Ty)}
    {p : Expr} (h : fsafeFB D S Φ Γ p = true) : FSafeF D S Φ Γ p := by
  cases p <;> simp_all [fsafeFB, FSafeF]

mutual
/-- `e` is a proposition of the fragment (`PTyF`) where the facts `Φ` hold, which calls predicates
where `pc` is set. -/
def pinferF (D : List Data) (S : List Sig) (pc : Bool) (Φ : List (Expr × Bool))
    (Γ : List (Id × Ty)) : Expr → Bool
  | .Forall ps q => formulaCheck D S Γ (.Forall ps q) && fsafeFB D S Φ Γ (.Forall ps q) &&
      qNoReal (tr D S Γ (.Forall ps q))
  | .PropAnd es => pinferSeq D S pc true Φ Γ es
  | .PropOr es => pinferSeq D S pc false Φ Γ es
  | .PropNot a => pinferF D S pc Φ Γ a
  | .PropImplies a b => pinferF D S pc Φ Γ a && pinferF D S pc (propFacts a true ++ Φ) Γ b
  | .PropEquals a b => pinferF D S pc Φ Γ a && pinferF D S pc Φ Γ b
  | .PropIf c a b => pinferF D S pc Φ Γ c && pinferF D S pc (propFacts c true ++ Φ) Γ a &&
      pinferF D S pc (propFacts c false ++ Φ) Γ b
  | .FunctionInvocation f tps args =>
    decide (infer D S Γ (.FunctionInvocation f tps args) = some .bool) ||
      tps.isEmpty && pc && match findSig S f with
        | some s => s.prop && isBoolTy s.ret && inferArgs D S Γ args (s.params.map Prod.snd)
        | none => false
  | .PropAssume p b => decide (infer D S Γ (.PropAssume p b) = some .bool) || pinferF D S pc Φ Γ b
  | e => decide (infer D S Γ e = some .bool)

/-- The expressions `es` are propositions of the fragment, each where those before it have the truth
`r`. -/
def pinferSeq (D : List Data) (S : List Sig) (pc r : Bool) (Φ : List (Expr × Bool))
    (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => pinferF D S pc Φ Γ e && pinferSeq D S pc r (propFacts e r ++ Φ) Γ es
end

/-- `e` is a proposition of the fragment (`PTy`), which calls predicates where `pc` is set. -/
def pinfer (D : List Data) (S : List Sig) (pc : Bool) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  pinferF D S pc [] Γ e

/-- The equation `e` is the translation of the predicate read from it, whose body is a
proposition of the fragment that calls no predicate. -/
def peqCheck (D : List Data) (S : List Sig) (e : Equation) : Bool :=
  let s := sigOf e
  decide (e.params = ptys D s.params) &&
    decide (__eo_to_smt e.term = .eq
      (spine (.UConst (nm s.name) (s.toDef D).ty)
        ((ptys D s.params).map fun q => .UConst q.1 q.2))
      (tr D S s.params (bodyOf e))) &&
    isBoolTy s.ret && pinfer D S false s.params (bodyOf e)

/-- The calls of the function of the equation `e` never get stuck, where it is marked so: it
checks no result, and its body can't get stuck (`safeB`). -/
def safeCheck (D : List Data) (S : List Sig) (e : Equation) : Bool :=
  !(sigOf e).safe ||
    (!(sigOf e).prop && (e.refs.isEmpty || e.bare) && safeB D S (sigOf e).params (bodyOf e))

/-- The equation `e` is the translation of the function or of the predicate read from it, whose
calls never get stuck where it is marked so (`safeCheck`). -/
def eqCheckP (D : List Data) (S : List Sig) (e : Equation) : Bool :=
  (if (sigOf e).prop then peqCheck D S e && e.refs.isEmpty else eqCheck D S e) && safeCheck D S e

/-- An expression that reads as a proposition, without the hints of predicates, is no Boolean
nor any other value of the fragment. -/
theorem infer_of_propE {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {b : Expr}
    (hb : ({} : BackHints).propE b = true) : infer D S Γ b = none := by
  cases b
  case Assume p b =>
    simp only [BackHints.propE] at hb
    simp only [infer, infer_of_propE hb, ite_self]
  case PropAssume p b =>
    simp only [BackHints.propE] at hb
    simp only [infer, infer_of_propE hb, ite_self]
  case FunctionInvocation f tps args =>
    cases tps <;> simp [BackHints.propE] at hb
  all_goals (simp only [BackHints.propE, Bool.false_eq_true] at hb)
  all_goals simp [infer]

/-- A function whose equation is checked as that of a function is not a predicate: its body
reads as no proposition. -/
theorem sigOf_prop_of_check {D : List Data} {S : List Sig} {e : Equation}
    (h : eqCheck D S e = true) : (sigOf e).prop = false := by
  cases hp : (sigOf e).prop
  · rfl
  have hb := sigOf_prop_eq e hp
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hk⟩, hi⟩ := h
  have hn : infer D S (sigOf e).params (bodyOf e) = none := infer_of_propE hb
  rw [hn] at hi
  rw [← hi] at hk; cases hk

/-- The base clause `t` is the translation of an expression of the query of `QTy`, which leaves
its assumptions out, or of a condition of its assumptions that holds where it is true, which is a
Boolean of the fragment. -/
def plainBaseB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (query : List Term) (t : Term) : Bool :=
  query.any fun s => (inferQ D S Γ (back tl al (__eo_to_smt s))).isSome &&
    (decide (__eo_to_smt t = tr D S Γ (back tl al (__eo_to_smt s))) ||
      (condsE (back tl al (__eo_to_smt s))).any fun p =>
        decide (infer D S Γ p = some .bool) && decide (__eo_to_smt t = tr D S Γ p))

/-- The base clause `t` is the translation of an expression of the query that is a proposition
of the fragment (`PTy`), or of a proposition of the fragment that one assumes around it
(`pcondsE`), which holds where it does. -/
def propBaseB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (query : List Term) (t : Term) : Bool :=
  query.any fun s => pinfer D S true Γ (back tl al (__eo_to_smt s)) &&
    (decide (__eo_to_smt t = tr D S Γ (back tl al (__eo_to_smt s))) ||
      (pcondsE (back tl al (__eo_to_smt s))).any fun p =>
        pinfer D S true Γ p && decide (__eo_to_smt t = tr D S Γ p))

/-- Each expression of the query is of `QTy` or a proposition of the fragment, and each base
clause is a translation of one (`plainBaseB`, `propBaseB`). -/
def baseCheck (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (base query : List Term) :
    Bool :=
  (query.all fun s => (inferQ D S Γ (back tl al (__eo_to_smt s))).isSome ||
      pinfer D S true Γ (back tl al (__eo_to_smt s))) &&
    base.all fun t => plainBaseB tl al D S Γ query t || propBaseB tl al D S Γ query t

/-- The equations and the base clauses of `r` are the translations of the program and of the
query read from them, which are of the fragment, with the datatypes that they mention. -/
def sourceCheck (r : TermSteps) : Bool :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  dataCheck D && sigCheck D S && r.equations.all (eqCheckP D S) && varsCheck D S Γ &&
    baseCheck r.tuples (appIds r) D S Γ r.base r.query

/-- The equations of `r` that define functions, and not predicates. -/
def funEqs (r : TermSteps) : List Equation := r.equations.filter fun e => !(sigOf e).prop

/-- The functions of `funEqs r` that check no result, with their bodies: the ones whose calls get
the values of their bodies, which are unfolded (`Equation.unfolds`). -/
abbrev failBodies (r : TermSteps) : List (Sig × Expr) :=
  ((funEqs r).filter fun e => e.unfolds).map fun e => (sigOf e, bodyOf e)

/-- The expressions of the query of `r` of `QTy`, which are Booleans with assumptions. -/
def plainQuery (r : TermSteps) : List Expr :=
  (queryOf r.tuples (appIds r) r.query).filter fun q =>
    (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q).isSome

/-- The base clauses of `r` that are translations of expressions of the query of `QTy`
(`plainBaseB`). -/
def plainBase (r : TermSteps) : List Term :=
  r.base.filter (plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query)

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
  | (.FunDef g _ _ _ _ _) :: l, l', h => by
    rw [List.cons_append, lookup_fun]
    rw [lookup_fun] at h
    split
    · rename_i hg; rw [dite_eq_left_of_eq_true (eq_true hg)] at h; exact h
    · rename_i hg; rw [dite_eq_right_of_eq_false (eq_false hg)] at h
      exact lookup_fun_append_left l' h

/-- The name of the function `fd`. -/
def fdName : FunDef → Id
  | .FunDef g _ _ _ _ _ => g

theorem lookup_fun_append_right {f : Id} :
    ∀ {l : List FunDef} (l' : List FunDef), (∀ fd ∈ l, fdName fd ≠ f) →
      lookup_fun (l ++ l') f = lookup_fun l' f
  | [], _, _ => rfl
  | (.FunDef g tps ps _ _ b) :: l, l', h => by
    rw [List.cons_append, lookup_fun]
    have hg : f ≠ g := fun hfg => h _ (.head _) (by simp [fdName, hfg])
    rw [dite_eq_right_of_eq_false (eq_false hg)]
    exact lookup_fun_append_right l' fun fd hfd => h fd (.tail _ hfd)

theorem freeDefs_cons (t : Sig) (U : List Sig) (b : Expr) (bodies : List Expr) :
    freeDefs (t :: U) (b :: bodies) = if t.app || t.fail then freeDefs U bodies else
      .FunDef t.name [] (t.params.map Prod.fst) (t.params.map Prod.snd) t.ret b :: freeDefs U bodies := by
  simp only [freeDefs, List.zip_cons_cons, List.filterMap_cons]
  cases t.app <;> cases t.fail <;> rfl

theorem lookup_freeDefs : ∀ {U : List Sig} {bodies : List Expr}, (U.map Sig.name).Nodup →
    ∀ p ∈ U.zip bodies, (p.1.app || p.1.fail) = false → lookup_fun (freeDefs U bodies) p.1.name =
      .Ok (.FunDef p.1.name [] (p.1.params.map Prod.fst) (p.1.params.map Prod.snd) p.1.ret p.2)
  | [], _, _, p, hp, _ => by cases hp
  | _ :: _, [], _, p, hp, _ => by cases hp
  | s :: U, b :: bodies, hnd, p, hp, ha => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.zip_cons_cons] at hp
    rw [freeDefs_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only at ha
      rw [ha, ite_eq_right (by simp), lookup_fun]
      simp
    · have hne : p.1.name ≠ s.name := fun heq =>
        hnd.1 (heq ▸ List.mem_map_of_mem (List.of_mem_zip hp).1)
      have ih := lookup_freeDefs hnd.2 p hp ha
      split
      · exact ih
      · rw [lookup_fun, dite_eq_right_of_eq_false (eq_false hne)]
        exact ih

theorem lookup_fun_none_of {f : Id} (l : List FunDef) (h : ∀ fd ∈ l, fdName fd ≠ f) {fd : FunDef} :
    lookup_fun l f ≠ .Ok fd := by
  have := lookup_fun_append_right (f := f) (l := l) [] h
  rw [List.append_nil] at this
  rw [this]
  simp [lookup_fun]

theorem fdName_freeDefs : ∀ {U : List Sig} {bodies : List Expr} {fd : FunDef},
    fd ∈ freeDefs U bodies → fdName fd ∈ U.map Sig.name
  | [], _, _, h => by simp [freeDefs] at h
  | _ :: _, [], _, h => by simp [freeDefs] at h
  | t :: U, b :: bodies, fd, h => by
    rw [freeDefs_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (fdName_freeDefs h)
    · rcases List.mem_cons.mp h with rfl | h
      · simp [fdName]
      · exact List.mem_cons_of_mem _ (fdName_freeDefs h)

/-- The functions that apply function values are no functions of `freeDefs`. -/
theorem lookup_freeDefs_app : ∀ {U : List Sig} {bodies : List Expr}, (U.map Sig.name).Nodup →
    ∀ s ∈ U, (s.app || s.fail) = true → ∀ fd, lookup_fun (freeDefs U bodies) s.name ≠ .Ok fd
  | [], _, _, s, hs, _, _ => by cases hs
  | _ :: _, [], _, _, _, _, fd => by simp [freeDefs, lookup_fun]
  | t :: U, b :: bodies, hnd, s, hs, ha, fd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [freeDefs_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [ite_eq_left ha]
      exact lookup_fun_none_of _ fun fd' hfd' heq => hnd.1 (by rw [← heq]; exact fdName_freeDefs hfd')
    · have ih := lookup_freeDefs_app (bodies := bodies) hnd.2 s hs ha fd
      split
      · exact ih
      · have hne : s.name ≠ t.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hs)
        rw [lookup_fun, dite_eq_right_of_eq_false (eq_false hne)]
        exact ih

variable {G : Graph} {O : Oracle} {D : List Data}

/-- The calls of the function of `e` are unfolded: the graph `G` doesn't answer them; or `e` is
marked `answered` (`Equation.answered`), its function is no predicate, the graph answers its calls with
values of its type (`GraphTy`) that its body has where they have one (`BodyUnfold`), and, where the
function is marked safe, never gets stuck (`AnswersNS`). -/
def AnswerOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (e : Equation) : Prop :=
  G (sigOf e).name = none ∨ (e.answered = true ∧ (sigOf e).prop = false ∧
    ((sigOf e).safe = true → AnswersNS G D (sigOf e)) ∧ GraphTy G D (sigOf e) ∧ BodyUnfold G O P D (sigOf e) (refsOf e) (bodyOf e))

/-- What the typing of the program of the equations needs of `AnswerOk`: the values that the graph answers
have the type of the function. -/
def AnswerTy (G : Graph) (D : List Data) (e : Equation) : Prop :=
  G (sigOf e).name = none ∨ (e.answered = true ∧ (sigOf e).prop = false ∧
    ((sigOf e).safe = true → AnswersNS G D (sigOf e)) ∧ GraphTy G D (sigOf e))

theorem AnswerOk.ty {P : Program} {e : Equation} (h : AnswerOk G O P D e) : AnswerTy G D e :=
  h.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `AnswerOk`, where the body of each function that the graph answers has the values of the answers. -/
theorem AnswerTy.ok {P : Program} {e : Equation} (h : AnswerTy G D e)
    (hb : G (sigOf e).name ≠ none → BodyUnfold G O P D (sigOf e) (refsOf e) (bodyOf e)) :
    AnswerOk G O P D e :=
  h.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hb (by obtain ⟨g, hg, -⟩ := h.2.2.2; simp [hg])⟩

/-- The graph doesn't answer the calls of a predicate. -/
theorem AnswerTy.none_of_prop {e : Equation} (h : AnswerTy G D e)
    (hp : (sigOf e).prop = true) : G (sigOf e).name = none :=
  h.elim id fun h => by rw [h.2.1] at hp; cases hp

/-- Nor those of a function that is marked safe, or it answers them without getting stuck. -/
theorem AnswerTy.of_safe {e : Equation} (h : AnswerTy G D e)
    (hs : (sigOf e).safe = true) : G (sigOf e).name = none ∨ AnswersNS G D (sigOf e) :=
  h.imp id fun h => h.2.2.1 hs

/-- The equation of a function that the program defines satisfies `BodyOk`. -/
theorem AnswerOk.bodyOk {P : Program} {e : Equation} (h : AnswerOk G O P D e)
    (hl : G (sigOf e).name = none → HasBodyW G P (sigOf e) (refsOf e) (bodyOf e)) :
    BodyOk G O P D e.answered (sigOf e) (refsOf e) (bodyOf e) := by
  rcases h with h | ⟨ha, -, -, ⟨g, hg, -⟩, hu⟩
  · exact .inl (hl h)
  · exact .inr ⟨ha, by rw [hg]; simp, hu⟩

/-- What the check gives for a function of the equations, in a program that has the functions
`extra` after them and the refinements `R`. -/
theorem eqCheck_specR (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation}
    (he : e ∈ eqs) (h : eqCheck D (sigsOf eqs ++ U) e = true) {fe : FunctionEquality}
    (hG : AnswerOk G O (programWithR D R eqs extra fe) D e) :
    EqFor G O (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) (sigOf e) e := by
  have hpf := sigOf_prop_of_check h
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  refine ⟨hpf, refsOf e, bodyOf e,
    hG.bodyOk fun hG =>
      ⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩,
    ?_, hp, ht⟩
  rw [kind_spec hk]
  exact infer_sound hD hF _ _ _ k (hi.trans hk)

theorem eqCheck_spec (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation}
    (he : e ∈ eqs) (h : eqCheck D (sigsOf eqs ++ U) e = true) (hG : G (sigOf e).name = none) :
    EqFor G O (programWith D eqs extra) D (sigsOf eqs ++ U) (sigOf e) e := by
  simpa only [programWithR_nil] using
    eqCheck_specR [] (extra := extra) (fe := .NoFunctionEquality) hD hF hS he h (.inl hG)

/-- The functions `U` that no equation defines have bodies of their types in `P`, or the graph
`G` answers their calls with values of their types, or they apply function values as the
semantics does (`AppSig`), or they say where these applications fail, which the model, and not
the graph, interprets (`FailSig`), as those marked so do, and those that order function values
are answered by a rank that decreases along captures (`OrdOk`), and those that are marked so
have bodies that can't get stuck (`safeB`), or the graph answers them so (`AnswersNS`). -/
def FreeOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S U : List Sig) : Prop :=
  (∀ s ∈ U, (s.app = false ∧
    ((∃ ws body, HasBodyW G P s ws body ∧ HasTy D S s.params body s.ret) ∨ GraphTy G D s ∨
      FailSig G O P D s)) ∨
      AppSig G O P D s) ∧ (∀ s ∈ U, s.fail = true → FailSig G O P D s) ∧ OrdOk G U ∧
    ∀ s ∈ U, s.safe = true → (∃ body, HasBody G P s body ∧ HasTy D S s.params body s.ret ∧
      safeB D S s.params body = true) ∨ AnswersNS G D s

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

theorem eqCheck_of_P {D : List Data} {S : List Sig} {e : Equation} (h : eqCheckP D S e = true)
    (hp : (sigOf e).prop = false) : eqCheck D S e = true := by
  simp only [eqCheckP, hp, Bool.and_eq_true] at h
  exact h.1

theorem peqCheck_of_P {D : List Data} {S : List Sig} {e : Equation} (h : eqCheckP D S e = true)
    (hp : (sigOf e).prop = true) : peqCheck D S e = true := by
  simp only [eqCheckP, hp, ite_true, Bool.and_eq_true] at h
  exact h.1.1

/-- A predicate checks no result: its equation has no checks of its result. -/
theorem refsOf_nil_of_P {D : List Data} {S : List Sig} {e : Equation} (h : eqCheckP D S e = true)
    (hp : (sigOf e).prop = true) : refsOf e = [] := by
  simp only [eqCheckP, hp, ite_true, Bool.and_eq_true, List.isEmpty_iff] at h
  simp [refsOf, h.1.2]

theorem refsOf_eq_nil {e : Equation} (h : e.refs = []) : refsOf e = [] := by
  simp [refsOf, h]

theorem refsOf_of_bare {e : Equation} (h : e.bare = true) : refsOf e = [] := by
  simp [refsOf, h]

/-- A function that is marked so checks no result, and its body can't get stuck. -/
theorem safe_of_P {D : List Data} {S : List Sig} {e : Equation} (h : eqCheckP D S e = true)
    (hs : (sigOf e).safe = true) : (sigOf e).prop = false ∧ refsOf e = [] ∧
      safeB D S (sigOf e).params (bodyOf e) = true := by
  simp only [eqCheckP, Bool.and_eq_true] at h
  have h := h.2
  simp only [safeCheck, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2.elim refsOf_eq_nil refsOf_of_bare, h.2⟩

theorem hasBody_of_eq (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation}
    {U : List Sig} {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation}
    (he : e ∈ eqs) (hG : G (sigOf e).name = none) {fe : FunctionEquality} :
    HasBodyW G (programWithR D R eqs extra fe) (sigOf e) (refsOf e) (bodyOf e) := by
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  exact ⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩

/-- An equation whose function checks no result has the body read from it as its body. -/

theorem hasBody_of_refs {G : Graph} {P : Program} {e : Equation} {ws : List (Id × Expr)}
    {b : Expr} (hb : HasBodyW G P (sigOf e) ws b) (h : ws = []) : HasBody G P (sigOf e) b := by
  subst h; exact hb

theorem refs_of_unfolds {e : Equation} (h : e.unfolds = true) : e.refs = [] := by
  simp only [Equation.unfolds, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1

theorem answered_of_unfolds {e : Equation} (h : e.unfolds = true) : e.answered = false := by
  simp only [Equation.unfolds, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- The body of a function whose equation `unfolds`. -/
theorem hasBody_of_unfolds {G : Graph} {O : Oracle} {P : Program} {D : List Data} {e : Equation}
    {b : Expr} (hb : BodyOk G O P D e.answered (sigOf e) (refsOf e) b) (h : e.unfolds = true) :
    HasBody G P (sigOf e) b := by
  rw [answered_of_unfolds h] at hb
  exact hasBody_of_refs hb.hasBodyW (refsOf_eq_nil (refs_of_unfolds h))

/-- The body of a predicate, which checks no result. -/
theorem hasBody_of_eqP (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation}
    {U : List Sig} {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation}
    (he : e ∈ eqs) (hG : G (sigOf e).name = none) {fe : FunctionEquality}
    (h : eqCheckP D (sigsOf eqs ++ U) e = true) (hp : (sigOf e).prop = true) :
    HasBody G (programWithR D R eqs extra fe) (sigOf e) (bodyOf e) := by
  have hb := hasBody_of_eq R hD hF hS he hG (extra := extra) (fe := fe)
  rwa [refsOf_nil_of_P h hp] at hb

theorem progTy_of_checkR (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (h : eqs.all (eqCheckP D (sigsOf eqs ++ U)) = true)
    {fe : FunctionEquality}
    (hG : ∀ e ∈ eqs, AnswerTy G D e)
    (hU : FreeOk G O (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) U)
    (hUp : ∀ s ∈ U, s.prop = false) :
    ProgTy G O D (sigsOf eqs ++ U) (programWithR D R eqs extra fe) := by
  refine ⟨fun s hs => ?_, progData_programWithR D R eqs _ fe, fun s hs hf => ?_, ordOk_append hU.2.2.1,
    fun s hs hsf => ?_⟩
  rotate_left 2
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      have hc := List.all_eq_true.mp h e he
      obtain ⟨hp, hr, hsb⟩ := safe_of_P hc hsf
      rcases (hG e he).of_safe hsf with hGn | hns
      swap
      · exact .inr hns
      have hb := hasBody_of_eq R hD hF hS he hGn (extra := extra) (fe := fe)
      rw [hr] at hb
      have hq := eqCheck_of_P hc hp
      simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hq.1.2
      refine .inl ⟨bodyOf e, hb, ?_, hsb⟩
      rw [kind_spec hk]
      exact infer_sound hD hF _ _ _ k (hq.2.trans hk)
    · exact hU.2.2.2 s hs hsf
  swap
  · rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
      rw [sigOf_fail] at hf; cases hf
    · exact hU.2.1 s hs hf
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    have hc := List.all_eq_true.mp h e he
    cases hp : (sigOf e).prop
    · rcases hG e he with hGn | ⟨-, -, -, hgt⟩
      · obtain ⟨-, ws, body, hb, hty, _⟩ :=
          eqCheck_specR (O := O) R hD hF hS he (eqCheck_of_P hc hp) (.inl hGn)
        exact ⟨fun _ => .inl ⟨sigOf_app e, .inl ⟨ws, body, hb.hasBodyW_of_none hGn, hty⟩⟩,
          fun hp' => by cases hp'⟩
      · exact ⟨fun _ => .inl ⟨sigOf_app e, .inr (.inl hgt)⟩, fun hp' => by cases hp'⟩
    · have hq := peqCheck_of_P hc hp
      simp only [peqCheck, Bool.and_eq_true] at hq
      exact ⟨(fun hp' => by cases hp'), fun _ => ⟨sigOf_app e, hp, sigOf_fail e,
        isBoolTy_eq hq.1.2, bodyOf e,
        hasBody_of_eqP R hD hF hS he ((hG e he).none_of_prop hp) hc hp⟩⟩
  · exact ⟨fun _ => hU.1 s hs, fun hp => by rw [hUp s hs] at hp; cases hp⟩


theorem progTy_of_check (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (h : eqs.all (eqCheckP D (sigsOf eqs ++ U)) = true)
    (hG : ∀ e ∈ eqs, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith D eqs extra) D (sigsOf eqs ++ U) U)
    (hUp : ∀ s ∈ U, s.prop = false) :
    ProgTy G O D (sigsOf eqs ++ U) (programWith D eqs extra) := by
  simpa only [programWithR_nil] using
    progTy_of_checkR [] (fe := .NoFunctionEquality) hD hF hS h (fun e he => .inl (hG e he))
      (by simpa only [programWithR_nil] using hU) hUp

/-- The functions that apply function values are no functions of the program of the equations
and of `freeDefs`. -/
theorem noFun_app (R : List Refinement) (hD : DataOk D) (hF : FoData D) {eqs : List Equation}
    {U : List Sig} (bodies : List Expr) (hS : sigCheck D (sigsOf eqs ++ U) = true) {s : Sig}
    (hs : s ∈ U) (ha : (s.app || s.fail) = true) (fe : FunctionEquality) :
    match programWithR D R eqs (freeDefs U bodies) fe with
    | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs s.name ≠ .Ok fd := by
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  obtain ⟨-, hnd2, hdis⟩ := List.nodup_append.mp hnd
  show ∀ fd, lookup_fun (eqs.map funOf ++ freeDefs U bodies) s.name ≠ .Ok fd
  intro fd
  rw [lookup_fun_append_right _ (fun fd hfd heq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
    exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
      (List.mem_map_of_mem hs) heq)]
  exact lookup_freeDefs_app hnd2 s hs ha fd

/-- `freeOk_of_bodiesR` where some of the functions apply function values as the semantics
does (`AppSig`): the bodies are of their types, or the graph answers the calls, for the others. -/
theorem freeOk_of_bodiesApp (R : List Refinement) (hD : DataOk D) (hF : FoData D) {G : Graph}
    {eqs : List Equation} {U : List Sig} {bodies : List Expr}
    (hS : sigCheck D (sigsOf eqs ++ U) = true) {fe : FunctionEquality}
    (hB : bodies.length = U.length ∧ ∀ p ∈ U.zip bodies, p.1.app = false → p.1.fail = false →
      (G p.1.name = none ∧ HasTy D (sigsOf eqs ++ U) p.1.params (splitRefs p.2).2 p.1.ret) ∨
        GraphTy G D p.1)
    (hApp : ∀ s ∈ U, s.app = true →
      AppSig G O (programWithR D R eqs (freeDefs U bodies) fe) D s)
    (hFail : ∀ s ∈ U, s.fail = true →
      FailSig G O (programWithR D R eqs (freeDefs U bodies) fe) D s)
    (hOr : ∀ s ∈ U, s.ord = false)
    (hSf : ∀ p ∈ U.zip bodies, p.1.safe = true → (p.1.app = false ∧ p.1.fail = false ∧
      G p.1.name = none ∧ (splitRefs p.2).1 = [] ∧
      HasTy D (sigsOf eqs ++ U) p.1.params (splitRefs p.2).2 p.1.ret ∧
      safeB D (sigsOf eqs ++ U) p.1.params (splitRefs p.2).2 = true) ∨ AnswersNS G D p.1) :
    FreeOk G O (programWithR D R eqs (freeDefs U bodies) fe) D (sigsOf eqs ++ U) U := by
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  obtain ⟨hnd1, hnd2, hdis⟩ := List.nodup_append.mp hnd
  -- the bodies of the functions that don't apply function values are those of the program
  have hBody : ∀ {s : Sig} {b : Expr}, s ∈ U → (s, b) ∈ U.zip bodies → s.app = false →
      s.fail = false → G s.name = none →
      HasBodyW G (programWithR D R eqs (freeDefs U bodies) fe) s (splitRefs b).1 (splitRefs b).2 := by
    intro s b hs hp hA hFl hG
    refine ⟨hG, ?_⟩
    rw [wrapRefs_splitRefs]
    show lookup_fun (eqs.map funOf ++ freeDefs U bodies) s.name = _
    rw [lookup_fun_append_right _ (fun fd hfd heq => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
      exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
        (List.mem_map_of_mem hs) heq)]
    exact lookup_freeDefs hnd2 (s, b) hp (by simp [hA, hFl])
  refine ⟨?_, hFail, ordOk_of_none hOr, fun s hs hsf => ?_⟩
  swap
  · obtain ⟨b, hp⟩ := exists_zip_left hB.1.symm hs
    rcases hSf _ hp hsf with ⟨hA, hFl, hG, hr, hty, hsb⟩ | hns
    swap
    · exact .inr hns
    have hb := hBody hs hp hA hFl hG
    rw [hr] at hb
    exact .inl ⟨_, hb, hty, hsb⟩
  intro s hs
  by_cases hA' : s.app = true
  · exact .inr (hApp s hs hA')
  have hA : s.app = false := by simpa using hA'
  refine .inl ⟨hA, ?_⟩
  by_cases hFl' : s.fail = true
  · exact .inr (.inr (hFail s hs hFl'))
  have hFl : s.fail = false := by simpa using hFl'
  obtain ⟨b, hp⟩ := exists_zip_left hB.1.symm hs
  rcases hB.2 _ hp hA hFl with ⟨hG, hty⟩ | hgr
  swap
  · exact .inr (.inl hgr)
  exact .inl ⟨(splitRefs b).1, (splitRefs b).2, hBody hs hp hA hFl hG, hty⟩

theorem varsFresh_of_check (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)}
    (h : varsCheck D S Γ = true) :
    VarsFresh D S Γ := by
  simp only [varsCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact ⟨fun p hp => fragTy_of_kind hF (h p hp).1, fun p hp s hs => (h p hp).2 s hs⟩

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
        exact .assume (infer_sound hD hF S Γ p .bool hp) (inferQ_sound hD hF S Γ b e' h)
      · cases h
    · rename_i ps q b _
      split at h
      · rename_i hp
        exact .assumeQ (formula_sound hD hF S Γ _ hp) (inferQ_sound hD hF S Γ b e' h)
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
    · rename_i a b _
      split at h
      · rename_i a' b' ha hb
        cases h
        exact .implies (inferQ_sound hD hF S Γ a a' ha) (inferQ_sound hD hF S Γ b b' hb)
      · cases h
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
    {tl : List native_String} {al : BackHints} {query : List Term} {t : Term}
    (h : plainBaseB tl al D S Γ query t = true) :
    ∃ q ∈ queryOf tl al query, (inferQ D S Γ q).isSome ∧
      ((∃ q', QTy D S Γ q q' ∧ __eo_to_smt t = tr D S Γ q) ∨
        ∃ p ∈ condsE q, HasTy D S Γ p .BooleanType ∧ __eo_to_smt t = tr D S Γ p) := by
  simp only [plainBaseB, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨s, hs, hq, hts⟩ := h
  refine ⟨_, List.mem_map_of_mem hs, hq, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hts
  rcases hts with hts | ⟨p, hp, hpi, hpt⟩
  · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq
    exact .inl ⟨q', inferQ_sound hD hF S Γ _ _ hq', hts⟩
  · exact .inr ⟨p, hp, infer_sound hD hF S Γ p .bool hpi, hpt⟩

theorem pinferF_sound_lt (hD : DataOk D) (hF : FoData D) (S : List Sig) (pc : Bool)
    (Γ : List (Id × Ty)) : ∀ (k : Nat) (Φ : List (Expr × Bool)) (e : Expr), sizeOf e < k →
      pinferF D S pc Φ Γ e = true → PTyF D S pc Φ Γ e
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, Φ, e, hk, h => by
    have ih := fun {Φ} e => pinferF_sound_lt hD hF S pc Γ k Φ e
    cases e
    case Forall ps q =>
      simp only [pinferF, Bool.and_eq_true] at h
      exact .of_formula (formula_sound hD hF S Γ _ h.1.1) h.2 (fsafeFB_spec h.1.2)
    case PropAnd es =>
      simp only [pinferF] at h
      simp only [Expr.PropAnd.sizeOf_spec] at hk
      induction es generalizing Φ with
      | nil => exact .andNil
      | cons e es ihl =>
        simp only [pinferSeq, Bool.and_eq_true] at h
        simp only [List.cons.sizeOf_spec] at hk
        exact .andCons (ih e (by omega) h.1) (ihl _ h.2 (by omega))
    case PropOr es =>
      simp only [pinferF] at h
      simp only [Expr.PropOr.sizeOf_spec] at hk
      induction es generalizing Φ with
      | nil => exact .orNil
      | cons e es ihl =>
        simp only [pinferSeq, Bool.and_eq_true] at h
        simp only [List.cons.sizeOf_spec] at hk
        exact .orCons (ih e (by omega) h.1) (ihl _ h.2 (by omega))
    case PropNot a => exact .not (ih a (by simp at hk; omega) (by simpa only [pinferF] using h))
    case PropImplies a b =>
      simp only [pinferF, Bool.and_eq_true] at h
      exact .implies (ih a (by simp at hk; omega) h.1) (ih b (by simp at hk; omega) h.2)
    case PropEquals a b =>
      simp only [pinferF, Bool.and_eq_true] at h
      exact .equals (ih a (by simp at hk; omega) h.1) (ih b (by simp at hk; omega) h.2)
    case PropIf c a b =>
      simp only [pinferF, Bool.and_eq_true] at h
      exact .ite (ih c (by simp at hk; omega) h.1.1) (ih a (by simp at hk; omega) h.1.2)
        (ih b (by simp at hk; omega) h.2)
    case FunctionInvocation f tps args =>
      simp only [pinferF, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨htps, hpc⟩, h⟩
      · exact .bool (infer_sound hD hF S Γ _ .bool h)
      cases tps
      swap
      · simp at htps
      split at h
      · rename_i s hs
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hp, hr⟩, ha⟩ := h
        obtain ⟨_, rfl⟩ := findSig_spec hs
        obtain ⟨hlen, hall⟩ := inferArgs_sound hD hF S Γ _ _ ha
        exact .call hpc hs hp (isBoolTy_eq hr) (by simpa using hlen) hall
      · cases h
    case PropAssume p b =>
      simp only [pinferF, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact .bool (infer_sound hD hF S Γ _ .bool h)
      · exact .assume (ih b (by simp at hk; omega) h)
    all_goals exact .bool (infer_sound hD hF S Γ _ .bool (by simpa [pinferF] using h))

theorem pinfer_sound (hD : DataOk D) (hF : FoData D) (S : List Sig) (pc : Bool)
    (Γ : List (Id × Ty)) (e : Expr) (h : pinfer D S pc Γ e = true) : PTy D S pc Γ e :=
  pinferF_sound_lt hD hF S pc Γ _ _ e (Nat.lt_succ_self _) h

/-- The bodies of the predicates of the equations are propositions of the fragment that call no
predicate. -/
theorem predBodies_of_check (R : List Refinement) (hD : DataOk D) (hF : FoData D)
    {eqs : List Equation} {U : List Sig} {extra : List FunDef}
    (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (h : eqs.all (eqCheckP D (sigsOf eqs ++ U)) = true) {fe : FunctionEquality}
    (hG : ∀ e ∈ eqs, AnswerOk G O (programWithR D R eqs extra fe) D e)
    (hUp : ∀ s ∈ U, s.prop = false) :
    PredBodies G (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) := by
  intro s hs hp body hb
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    have hq := peqCheck_of_P (List.all_eq_true.mp h e he) hp
    simp only [peqCheck, Bool.and_eq_true] at hq
    rw [hb.unique (hasBody_of_eqP R hD hF hS he ((hG e he).ty.none_of_prop hp)
      (List.all_eq_true.mp h e he) hp)]
    exact pinfer_sound hD hF _ false _ _ hq.2
  · rw [hUp s hs] at hp; cases hp

/-- The expressions of the query of `QTy` that the check keeps. -/
theorem query_ty_of_check (hD : DataOk D) (hF : FoData D) {S : List Sig} {Γ : List (Id × Ty)}
    {qs : List Expr} :
    ∀ q ∈ qs.filter (fun q => (inferQ D S Γ q).isSome), q ∈ qs ∧ ∃ q', QTy D S Γ q q' := by
  intro q hq
  simp only [List.mem_filter] at hq
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq.2
  exact ⟨hq.1, q', inferQ_sound hD hF S Γ _ _ hq'⟩

/-- The certificate uses no predicate: no equation defines one, and every expression of the
query and every base clause are as before predicates (`QTy`, `plainBaseB`). -/
def plainCheck (r : TermSteps) : Bool :=
  (r.equations.all fun e => !(sigOf e).prop) &&
    ((queryOf r.tuples (appIds r) r.query).all fun q =>
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome) &&
    r.base.all (plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query)

theorem foData_of_source {r : TermSteps} (h : sourceCheck r = true) : FoData (dataOf r) := by
  simp only [sourceCheck, Bool.and_eq_true] at h
  exact foData_of_check h.1.1.1.1

/-- The query of an accepted certificate has no solution in the program of the certificate, when
the check of this file holds (`hsrc`) and every call of the program gives a value (`htot`), given
that the facts that the check of the certificate doesn't cover hold in the models of the defining
equations (`hfacts`). The functions that no equation defines have bodies of their types in the
program, or the graph `G` answers their calls (`hU`). -/
theorem no_solution_of_check [G.Reads] (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true) (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true)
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
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hplain
  obtain ⟨⟨hnp, hqp⟩, hbp⟩ := hplain
  exact no_solution sound hO hty (sigOk_of_check hD hF hS)
    (progTy_of_check hD hF hS hE hG hU (freeSigs_prop r)) htot hAccept hr hcheck htrust hkeeps
    (fun e he => ⟨sigOf e, List.mem_append_left _ (List.mem_map_of_mem he),
      eqCheck_spec (U := freeSigs r) hD hF hS he
        (eqCheck_of_P (List.all_eq_true.mp hE e he) (hnp e he)) (hG e he)⟩)
    (varsFresh_of_check hF hΓ) (fun t ht => by
      obtain ⟨q, hq, -, h⟩ := baseFor_of_check hD hF (hbp t ht)
      exact ⟨q, hq, h⟩)
    (fun q hq => by
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp (hqp q hq)
      exact ⟨q', inferQ_sound hD hF _ _ _ _ hq'⟩) hfacts

/-- As `no_solution_of_check`, for a certificate of which the check covers every fact
(`hcovered`): nothing is assumed of its clauses. -/
theorem no_solution_of_covered [G.Reads] (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hkeeps : r.keeps = true) (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true) (hcovered : r.facts.all r.covered = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r) (freeSigs r))
    (htot : Total G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_check sound hO hty hAccept hr hcheck htrust hkeeps hsrc hplain hG hU htot
    (factsHoldExcept_of_all hcovered)

end Inox.Bridge
