/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reading
public import Inox.ExprEq
import all Inox.Reading
import all Logos.Sexp

@[expose] public section

/-!
# The printer of the input

The input of a certificate holds the constraints and the definitions that Inox was given as the
text that Inox's printer of the sources prints (`CVC5Certificates.SourcePrinter`, which extends
`inox.smtlib3.Printer`, which extends `inox.tip.Printer`, which extends `SMTLIBTarget`), and
`Inox/Input.lean` reads them back (`readExpr`, `readSortTy`, `readPure`). This module defines that
printer over the types and the expressions of the semantics (`printTy`, `printExpr`), as an
s-expression, case for case as the Scala printers print them, the cases of a subclass before those
of its superclass.

What the printer needs besides the expression is in `Names`: the symbols of the identifiers, and
the type that Inox's `getType` gives an expression, which picks the operation of SMT-LIB that an
arithmetic operation, a comparison or a conversion is printed as. The sorts that the printer puts
on a symbol only to pick its symbol of the script (`(as @ S)`, `(as tuple S)`, the sort of a tester,
of a selector or of an error), which the reader doesn't read, are `Names.sortOf` of the type.

The printer is `none` where Inox doesn't print the expression in this syntax (an operation on
values of a type that it has no operation for). A bag of several elements is printed as
`SymbolOps.bagUnions` makes it, the unions of the empty bag with the singletons of its pairs under
conditions on their keys (`unionsFrom`). A sum (a product) whose operands are sums (products) of the same operation of SMT-LIB
is printed as one sum of all their operands, as `SMTLIBTarget.flattenPlus` makes it.
-/

namespace Inox.InputPrint

open Inox.Semantics Inox.Input Logos

/-- What the printer of the input prints besides the expressions: the symbols that it prints for
the identifiers of constructors, selectors, functions, sorts and uninterpreted functions (at their
type arguments, as each instantiation is a function of its own), the sort of each constructor,
whether the type of an uninterpreted function has type parameters, which `tip.Printer` qualifies
its calls without type arguments by, the type of an expression, as Inox's `getType` gives it, and
the sorts that the printer puts on symbols only to pick their symbol of the script. -/
structure Names where
  ctor : Id → String
  sel : Id → String
  fn : Id → String
  sort : Id → String
  unint : Id → List Ty → String
  ctorSort : Id → Id
  unintPoly : Id → Bool
  ty : Expr → Ty
  sortOf : Ty → Sexp

/-- A numeral. -/
def num (k : Nat) : Sexp := .atom (Nat.repr k)

/-- An integer literal, as SMT-LIB prints it: a numeral, or the negation of one. -/
def intLit (i : Int) : Sexp := if 0 ≤ i then num i.toNat else .expr [.atom "-", num i.natAbs]

/-- The literal of the bits of `v` at the width `w`, `#b…`. -/
def bitsLit (w : Nat) (v : Int) : Sexp := .atom (binOf w v)

/-- A bit-vector literal, signed or unsigned: `#b…`, or `(! #b… :unsigned)`. -/
def bvLit (s : Bool) (w : Nat) (v : Int) : Sexp :=
  if s then bitsLit w v else .expr [.atom "!", bitsLit w v, .atom ":unsigned"]

/-- A hexadecimal digit. -/
def hexDigit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (55 + d)

/-- The four hexadecimal digits of a character, as `Hexadecimal.fromShort` prints them. -/
def hex4 (c : Nat) : String :=
  "#x" ++ String.ofList ((List.range 4).reverse.map fun i => hexDigit (c / 16 ^ i % 16))

/-- The text of a character of a string literal, as `StringUtils.encode` makes it and the printer of
SMT-LIB prints it, which doubles the quotes: the printable characters but the backslash, and
`\u{…}` for the others. -/
def strChar (c : Int) : List Char :=
  if 0x20 ≤ c && c ≤ 0x7E && c != 92 then
    if c == 34 then ['"', '"'] else [Char.ofNat c.toNat]
  else "\\u{".toList ++ (Nat.toDigits 16 c.toNat) ++ ['}']

/-- A string literal. -/
def strLit (cs : List Int) : Sexp := .atom (String.ofList ('"' :: cs.flatMap strChar ++ ['"']))

/-- The name of a rounding mode. -/
def roundingName : Expr → Option String
  | .RoundNearestTiesToEven => some "roundNearestTiesToEven"
  | .RoundNearestTiesToAway => some "roundNearestTiesToAway"
  | .RoundTowardPositive => some "roundTowardPositive"
  | .RoundTowardNegative => some "roundTowardNegative"
  | .RoundTowardZero => some "roundTowardZero"
  | _ => none

/-- The operands of a sum, a product or another operation `h` that `s` is: those of `s` where `s`
applies `h`, as `SMTLIBTarget` flattens the sums and the products. -/
def spread (h : String) : Sexp → List Sexp
  | .expr (.atom h' :: xs) => if h' == h then xs else [.expr (.atom h' :: xs)]
  | s => [s]

/-- The insertion of the elements `xs` into the set `s`: `(insert s x …)`. -/
def inserts (s : Sexp) : List Sexp → Sexp
  | [] => s
  | xs => .expr (.atom "insert" :: s :: xs)

/-- The map `m` updated at the keys `ps`, from the first. -/
def stores (m : Sexp) : List (Sexp × Sexp) → Sexp
  | [] => m
  | (k, v) :: ps => stores (.expr [.atom "store", m, k, v]) ps

/-- The operation of SMT-LIB of an arithmetic operation, on the type of its first operand: the one
of the integers and the reals, of the signed and of the unsigned bit-vectors and of the characters,
or none. -/
def arith (t : Ty) (int real sbv ubv chr : Option String) : Option String :=
  match t with
  | .IntegerType => int
  | .RealType => real
  | .BVType true _ => sbv
  | .BVType false _ => ubv
  | .CharType => chr
  | _ => none

/-- The conversion of the floating-point number `x`, of `ne` and `ns` bits, to a bit-vector of `w`
bits, signed where `sg`, rounded by `m`, as `SMTLIBTarget` prints it: NaN is `0`, and the numbers out
of range saturate. -/
def fpToBVPrint (ne ns w : Nat) (sg : Bool) (m x : Sexp) : Sexp :=
  let lo : Int := if sg then -(2 ^ (w - 1) : Int) else 0
  let hi : Int := if sg then (2 ^ (w - 1) : Int) else 2 ^ w
  let toFP (rm : String) (v : Int) : Sexp :=
    .expr [.expr [.atom "_", .atom "to_fp", num ne, num ns], .atom rm, bitsLit (w + 2) v]
  let r := Sexp.expr [.atom "fp.roundToIntegral", m, x]
  let op := if sg then "fp.to_sbv" else "fp.to_ubv"
  .expr [.atom "ite", .expr [.atom "fp.isNaN", x], bvLit sg w 0,
    .expr [.atom "ite", .expr [.atom "fp.geq", r, toFP "roundTowardPositive" hi], bvLit sg w (hi - 1),
      .expr [.atom "ite", .expr [.atom "fp.lt", r, toFP "roundTowardNegative" lo], bvLit sg w lo,
        .expr [.expr [.atom "_", .atom op, num w], m, x]]]]

/-- The integer of the signed bit-vector `x` of `w` bits, as `SMTLIBTarget` prints it. -/
def signedToIntPrint (w : Nat) (x : Sexp) : Sexp :=
  .expr [.atom "ite", .expr [.atom "bvslt", x, bitsLit w 0],
    .expr [.atom "-", .expr [.atom "bv2nat", x], num (2 ^ w)], .expr [.atom "bv2nat", x]]

/-- An application of `h` to `args`, or `h` alone without them. -/
def appOrAtom (h : Sexp) : List Sexp → Sexp
  | [] => h
  | args => .expr (h :: args)

/-- The symbol `k` under the sort or sorts `key`, applied to `args`, as `SourcePrinter.Keyed`
prints it: `(as k key)` without arguments, `((as k key) args)` with. -/
def keyed (k key : Sexp) (args : List Sexp) : Sexp :=
  appOrAtom (.expr [.atom "as", k, key]) args

/-! ## Bags of several elements

Inox prints a bag of two or more pairs as `SymbolOps.bagUnions` makes it: the unions of the empty
bag with the singletons of its pairs, in order, where each union is under the condition that no
later key equals the pair's key (`(ite (or (= k' k) …) bag (bag.union bag (bag.singleton k v)))`),
as in a bag a later pair of a key overrides an earlier one. Which later keys it compares the key
with depends on the expressions only: those that `bagCompared` keeps. The unions are built over any
representation of the expressions (`UnionOps`): their print, and what the reader reads it as. -/

-- The structural equality of the expressions, as Scala compares case classes.
deriving instance BEq for Ty, Param, Expr, ExprPair

/-- Whether an expression is a literal that `bagUnions` tells apart from the other literals. -/
def isBagLit : Expr → Bool
  | .IntegerLiteral _ | .BVLiteral .. | .BooleanLiteral _ | .CharLiteral _ | .StringLiteral _
  | .UnitLiteral => true
  | _ => false

/-- Which of the later keys `later` `bagUnions` compares the key `key` with, given the keys `seen`
that it already compares it with: not a literal other than the literal `key`
(`filterNot`), and only the first of equal keys (`distinct`). The keys are compared structurally,
as Scala compares case classes (`exprBeq`). -/
def bagCompared (key : Expr) (seen : List Expr) : List Expr → List Bool
  | [] => []
  | k :: ks =>
    if (isBagLit k && isBagLit key && !exprBeq k key) || seen.any (exprBeq · k) then
      false :: bagCompared key seen ks
    else true :: bagCompared key (k :: seen) ks

/-- For each key, which of the later keys it is compared with. -/
def bagMasks : List Expr → List (List Bool)
  | [] => []
  | k :: ks => bagCompared k [] ks :: bagMasks ks

/-- The elements of a list that a mask keeps. -/
def select {α : Type} : List Bool → List α → List α
  | true :: ms, x :: xs => x :: select ms xs
  | false :: ms, _ :: xs => select ms xs
  | _, _ => []

/-- The operations that the unions of a bag are built with. -/
structure UnionOps (α : Type) where
  eq : α → α → α
  or : List α → α
  ite : α → α → α → α
  union : α → α → α
  single : α → α → α

/-- The unions of `bag` with the pairs of `ps`, each with the mask of the later keys that its key
is compared with, as `bagUnions` folds them: a pair whose key is compared with none is added, and
one whose key is compared with some is added where none equals it. -/
def unionsFrom {α : Type} (o : UnionOps α) (bag : α) : List (List Bool × α × α) → α
  | [] => bag
  | (m, k, v) :: ps =>
    let added := o.union bag (o.single k v)
    let next := match (select m (ps.map (·.2.1))).map (o.eq · k) with
      | [] => added
      | [x] => o.ite x bag added
      | xs => o.ite (o.or xs) bag added
    unionsFrom o next ps

/-- The operations of the print of the unions. -/
def printOps : UnionOps Sexp where
  eq a b := .expr [.atom "=", a, b]
  or xs := .expr (.atom "or" :: xs)
  ite c a b := .expr [.atom "ite", c, a, b]
  union a b := .expr [.atom "bag.union", a, b]
  single k v := .expr [.atom "bag.singleton", k, v]

/-- The key of a pair. -/
def pairKey : ExprPair → Expr
  | .ExprPair k _ => k

mutual
/-- The sort of a type, as `smtlib3.Printer.sortOf` prints it: dependent function and tuple types
with their parameters named, refinements with their variable and predicate, unsigned bit-vectors
annotated, and propositions as Booleans, as `SourcePrinter` prints them. -/
def printTy (N : Names) : Ty → Option Sexp
  | .IntegerType => some (.atom "Int")
  | .BooleanType => some (.atom "Bool")
  | .UnitType => some (.atom "UnitTuple")
  | .CharType => some (.atom "Char")
  | .RealType => some (.atom "Real")
  | .StringType => some (.atom "String")
  | .BVType s w =>
    if s then some (.expr [.atom "_", .atom "BitVec", num w.toNat])
    else some (.expr [.atom "!", .expr [.atom "_", .atom "BitVec", num w.toNat], .atom ":unsigned"])
  | .FPType e s => some (.expr [.atom "_", .atom "FloatingPoint", num e.toNat, num s.toNat])
  | .RoundingModeType => some (.atom "RoundingMode")
  | .TypeParameter a => some (.atom a)
  | .TupleType ts => do pure (.expr (.atom "Tuple" :: (← printTys N ts)))
  | .SetType t => do pure (.expr [.atom "Set", ← printTy N t])
  | .BagType t => do pure (.expr [.atom "Bag", ← printTy N t])
  | .MapType k v => do pure (.expr [.atom "Array", ← printTy N k, ← printTy N v])
  | .FunctionType ts t => do pure (.expr (.atom "->" :: ((← printTys N ts) ++ [← printTy N t])))
  | .ADTType s ts => do
    let ts ← printTys N ts
    pure (appOrAtom (.atom (N.sort s)) ts)
  | .RefinementType y b p => do
    pure (.expr [.atom "!", ← printTy N b, .atom ":var", .atom y, .atom ":restrict", ← printExpr N p])
  | .PropType => some (.atom "Bool")
  | .PiType ps t => do pure (.expr (.atom "->" :: ((← printBinders N ps) ++ [← printTy N t])))
  | .SigmaType ps t => do pure (.expr (.atom "Tuple" :: ((← printBinders N ps) ++ [← printTy N t])))

def printTys (N : Names) : List Ty → Option (List Sexp)
  | [] => some []
  | t :: ts => do pure ((← printTy N t) :: (← printTys N ts))

/-- A parameter of a dependent function or tuple type, which names its variable: `(! S :var x)`, or
`(! B :var x :restrict p)` for a refinement, which `smtlib3.Printer.binder` prints with the
variable of the parameter for that of the refinement, so that this is the print where they are the
same. -/
def printBinder (N : Names) : Param → Option Sexp
  | .Param x t =>
    match t with
    | .RefinementType _ b p => do
      pure (.expr [.atom "!", ← printTy N b, .atom ":var", .atom x, .atom ":restrict",
        ← printExpr N p])
    | t => do pure (.expr [.atom "!", ← printTy N t, .atom ":var", .atom x])

def printBinders (N : Names) : List Param → Option (List Sexp)
  | [] => some []
  | p :: ps => do pure ((← printBinder N p) :: (← printBinders N ps))

/-- A parameter of a lambda or a quantifier: `(x S)`. -/
def printSorted (N : Names) : Param → Option Sexp
  | .Param x t => do pure (.expr [.atom x, ← printTy N t])

def printSorteds (N : Names) : List Param → Option (List Sexp)
  | [] => some []
  | p :: ps => do pure ((← printSorted N p) :: (← printSorteds N ps))

/-- An expression, as `SourcePrinter.toSMT` prints it. -/
def printExpr (N : Names) : Expr → Option Sexp
  | .Assume p b | .PropAssume p b => do
    pure (.expr [.atom "assume", ← printExpr N p, ← printExpr N b])
  | .Variable x => some (.atom x)
  | .Let x v b => do
    pure (.expr [.atom "let", .expr [.expr [.atom x, ← printExpr N v]], ← printExpr N b])
  | .Application f as => do
    pure (.expr (.expr [.atom "as", .atom "@", N.sortOf (N.ty f)] :: (← printExpr N f) ::
      (← printExprs N as)))
  | .Lambda ps b => do pure (.expr [.atom "lambda", .expr (← printSorteds N ps), ← printExpr N b])
  | .Forall ps b => do pure (.expr [.atom "forall", .expr (← printSorteds N ps), ← printExpr N b])
  | .UninterpretedCall u tps args => do
    let args ← printExprs N args
    match tps with
    | [] =>
      if N.unintPoly u then
        pure (keyed (.atom (N.unint u [])) (N.sortOf (N.ty (.UninterpretedCall u [] []))) args)
      else pure (appOrAtom (.atom (N.unint u [])) args)
    | _ => pure (keyed (.atom (N.unint u tps)) (.expr (← printTys N tps)) args)
  | .Error => some (.expr [.atom "error", N.sortOf (N.ty .Error), .atom "\"error\""])
  | .FunctionInvocation f tps args => do
    let args ← printExprs N args
    match tps with
    | [] => pure (appOrAtom (.atom (N.fn f)) args)
    | _ => pure (keyed (.atom (N.fn f)) (.expr (← printTys N tps)) args)
  | .IfExpr c a b | .PropIf c a b => do
    pure (.expr [.atom "ite", ← printExpr N c, ← printExpr N a, ← printExpr N b])
  | .CharLiteral c => some (.expr [.atom "!", .atom (hex4 c.toNat), .atom ":char"])
  | .BVLiteral s w v => some (bvLit s w.toNat v)
  | .IntegerLiteral i => some (intLit i)
  | .FractionLiteral n d => some (.expr [.atom "/", intLit n, intLit d])
  | .FPLiteral e s v =>
    let m := (s - 1).toNat
    let e := e.toNat
    some (.expr [.atom "fp", bitsLit 1 (v / 2 ^ (e + m)), bitsLit e (v / 2 ^ m % 2 ^ e),
      bitsLit m (v % 2 ^ m)])
  | .BooleanLiteral b => some (.atom (if b then "true" else "false"))
  | .StringLiteral cs => some (strLit cs)
  | .UnitLiteral => some (.atom "tuple.unit")
  | .RoundNearestTiesToEven => some (.atom "roundNearestTiesToEven")
  | .RoundNearestTiesToAway => some (.atom "roundNearestTiesToAway")
  | .RoundTowardPositive => some (.atom "roundTowardPositive")
  | .RoundTowardNegative => some (.atom "roundTowardNegative")
  | .RoundTowardZero => some (.atom "roundTowardZero")
  | .ADT c tps es => do
    let es ← printExprs N es
    match tps with
    | [] => pure (appOrAtom (.atom (N.ctor c)) es)
    | _ => pure (keyed (.atom (N.ctor c)) (.expr (.atom (N.sort (N.ctorSort c)) :: (← printTys N tps))) es)
  | .IsConstructor e c => do
    let pe ← printExpr N e
    let tester := Sexp.expr [.atom "_", .atom "is", .atom (N.ctor c)]
    match N.ty e with
    | .ADTType _ (_ :: _) => pure (keyed tester (N.sortOf (N.ty e)) [pe])
    | _ => pure (.expr [tester, pe])
  | .ADTSelector e sel => do
    let pe ← printExpr N e
    match N.ty e with
    | .ADTType _ (_ :: _) => pure (keyed (.atom (N.sel sel)) (N.sortOf (N.ty e)) [pe])
    | _ => pure (.expr [.atom (N.sel sel), pe])
  | .Equals a b | .PropEquals a b | .ExtEquals a b => do
    pure (.expr [.atom "=", ← printExpr N a, ← printExpr N b])
  | .And es | .PropAnd es => do pure (.expr (.atom "and" :: (← printExprs N es)))
  | .Or es | .PropOr es => do pure (.expr (.atom "or" :: (← printExprs N es)))
  | .Implies a b | .PropImplies a b => do
    pure (.expr [.atom "=>", ← printExpr N a, ← printExpr N b])
  | .Not a | .PropNot a => do pure (.expr [.atom "not", ← printExpr N a])
  | .StringConcat a b => do pure (.expr [.atom "str.++", ← printExpr N a, ← printExpr N b])
  | .SubString a b c => do
    pure (.expr [.atom "str.substr", ← printExpr N a, ← printExpr N b, ← printExpr N c])
  | .StringLength a => do pure (.expr [.atom "str.len", ← printExpr N a])
  | .Plus a b => do
    let h ← arith (N.ty a) (some "+") (some "+") (some "bvadd") (some "bvadd") none
    pure (.expr (.atom h :: (spread h (← printExpr N a) ++ spread h (← printExpr N b))))
  | .Minus a b => do
    let h ← arith (N.ty a) (some "-") (some "-") (some "bvsub") (some "bvsub") none
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .UMinus a => do
    let h ← arith (N.ty a) (some "-") (some "-") (some "bvneg") (some "bvneg") none
    pure (.expr [.atom h, ← printExpr N a])
  | .Times a b => do
    let h ← arith (N.ty a) (some "*") (some "*") (some "bvmul") (some "bvmul") none
    pure (.expr (.atom h :: (spread h (← printExpr N a) ++ spread h (← printExpr N b))))
  | .Division a b => do
    let h ← arith (N.ty a) (some "div") (some "/") (some "bvsdiv") (some "bvudiv") none
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .Remainder a b => do
    let h ← arith (N.ty a) (some "mod") none (some "bvsrem") (some "bvurem") none
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .Modulo a b => do
    let h ← arith (N.ty a) (some "mod") none (some "bvsmod") (some "bvurem") none
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .LessThan a b => do
    let h ← arith (N.ty a) (some "<") (some "<") (some "bvslt") (some "bvult") (some "bvult")
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .GreaterThan a b => do
    let h ← arith (N.ty a) (some ">") (some ">") (some "bvsgt") (some "bvugt") (some "bvugt")
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .LessEquals a b => do
    let h ← arith (N.ty a) (some "<=") (some "<=") (some "bvsle") (some "bvule") (some "bvule")
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .GreaterEquals a b => do
    let h ← arith (N.ty a) (some ">=") (some ">=") (some "bvsge") (some "bvuge") (some "bvuge")
    pure (.expr [.atom h, ← printExpr N a, ← printExpr N b])
  | .BVNot a => do pure (.expr [.atom "bvnot", ← printExpr N a])
  | .BVAnd a b => do pure (.expr [.atom "bvand", ← printExpr N a, ← printExpr N b])
  | .BVOr a b => do pure (.expr [.atom "bvor", ← printExpr N a, ← printExpr N b])
  | .BVXor a b => do pure (.expr [.atom "bvxor", ← printExpr N a, ← printExpr N b])
  | .BVShiftLeft a b => do pure (.expr [.atom "bvshl", ← printExpr N a, ← printExpr N b])
  | .BVAShiftRight a b => do pure (.expr [.atom "bvashr", ← printExpr N a, ← printExpr N b])
  | .BVLShiftRight a b => do pure (.expr [.atom "bvlshr", ← printExpr N a, ← printExpr N b])
  | .BVNarrowingCast a w => do
    pure (.expr [.expr [.atom "_", .atom "extract", num (w - 1).toNat, num 0], ← printExpr N a])
  | .BVWideningCast a w => do
    let pa ← printExpr N a
    match N.ty a with
    | .BVType true v => pure (.expr [.expr [.atom "_", .atom "sign_extend", num (w - v).toNat], pa])
    | .BVType false v => pure (.expr [.expr [.atom "_", .atom "zero_extend", num (w - v).toNat], pa])
    | _ => none
  | .BVUnsignedToSigned a => do pure (.expr [.atom "!", ← printExpr N a, .atom ":signed"])
  | .BVSignedToUnsigned a => do pure (.expr [.atom "!", ← printExpr N a, .atom ":unsigned"])
  | .BVToInt a => do
    let pa ← printExpr N a
    match N.ty a with
    | .BVType false _ => pure (.expr [.atom "bv2nat", pa])
    | .BVType true w => pure (signedToIntPrint w.toNat pa)
    | _ => none
  | .IntToBV w s a => do
    let i := Sexp.expr [.expr [.atom "_", .atom "int2bv", num w.toNat], ← printExpr N a]
    pure (if s then i else .expr [.atom "!", i, .atom ":unsigned"])
  | .FPEquals a b => do pure (.expr [.atom "fp.eq", ← printExpr N a, ← printExpr N b])
  | .FPAdd m a b => do
    pure (.expr [.atom "fp.add", ← printExpr N m, ← printExpr N a, ← printExpr N b])
  | .FPSub m a b => do
    pure (.expr [.atom "fp.sub", ← printExpr N m, ← printExpr N a, ← printExpr N b])
  | .FPUMinus a => do pure (.expr [.atom "fp.neg", ← printExpr N a])
  | .FPFMA m a b c => do
    pure (.expr [.atom "fp.fma", ← printExpr N m, ← printExpr N a, ← printExpr N b,
      ← printExpr N c])
  | .FPMul m a b => do
    pure (.expr [.atom "fp.mul", ← printExpr N m, ← printExpr N a, ← printExpr N b])
  | .FPDiv m a b => do
    pure (.expr [.atom "fp.div", ← printExpr N m, ← printExpr N a, ← printExpr N b])
  | .FPAbs a => do pure (.expr [.atom "fp.abs", ← printExpr N a])
  | .FPMax a b => do pure (.expr [.atom "fp.max", ← printExpr N a, ← printExpr N b])
  | .FPMin a b => do pure (.expr [.atom "fp.min", ← printExpr N a, ← printExpr N b])
  | .FPRound m a => do pure (.expr [.atom "fp.roundToIntegral", ← printExpr N m, ← printExpr N a])
  | .Sqrt m a => do pure (.expr [.atom "fp.sqrt", ← printExpr N m, ← printExpr N a])
  | .FPCast ne ns m a => do
    let pm ← printExpr N m
    let pa ← printExpr N a
    let op := match N.ty a with
      | .BVType false _ => "to_fp_unsigned"
      | _ => "to_fp"
    pure (.expr [.expr [.atom "_", .atom op, num ne.toNat, num ns.toNat], pm, pa])
  | .FPFromBinary ne ns a => do
    pure (.expr [.expr [.atom "_", .atom "to_fp", num ne.toNat, num ns.toNat], ← printExpr N a])
  | .FPToBV w sg m a => do
    let pm ← printExpr N m
    let pa ← printExpr N a
    match N.ty a with
    | .FPType ne ns => pure (fpToBVPrint ne.toNat ns.toNat w.toNat sg pm pa)
    | _ => none
  | .FPToReal a => do pure (.expr [.atom "fp.to_real", ← printExpr N a])
  | .FPLessThan a b => do pure (.expr [.atom "fp.lt", ← printExpr N a, ← printExpr N b])
  | .FPGreaterThan a b => do pure (.expr [.atom "fp.gt", ← printExpr N a, ← printExpr N b])
  | .FPLessEquals a b => do pure (.expr [.atom "fp.leq", ← printExpr N a, ← printExpr N b])
  | .FPGreaterEquals a b => do pure (.expr [.atom "fp.geq", ← printExpr N a, ← printExpr N b])
  | .FPIsZero a => do pure (.expr [.atom "fp.isZero", ← printExpr N a])
  | .FPIsInfinite a => do pure (.expr [.atom "fp.isInfinite", ← printExpr N a])
  | .FPIsNaN a => do pure (.expr [.atom "fp.isNaN", ← printExpr N a])
  | .FPIsNegative a => do pure (.expr [.atom "fp.isNegative", ← printExpr N a])
  | .FPIsPositive a => do pure (.expr [.atom "fp.isPositive", ← printExpr N a])
  | .FPIsNormal a => do pure (.expr [.atom "fp.isNormal", ← printExpr N a])
  | .FPIsSubnormal a => do pure (.expr [.atom "fp.isSubnormal", ← printExpr N a])
  | .Tuple es => do
    pure (.expr (.expr [.atom "as", .atom "tuple", N.sortOf (N.ty (.Tuple es))] :: (← printExprs N es)))
  | .TupleSelect t i => do
    pure (.expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", num (i - 1).toNat],
      N.sortOf (N.ty t)], ← printExpr N t])
  | .FiniteSet es t => do pure (inserts (.expr [.atom "as", .atom "emptyset", ← printTy N t]) (← printExprs N es))
  | .SetAdd s e => do pure (.expr [.atom "insert", ← printExpr N s, ← printExpr N e])
  | .ElementOfSet e s | .ExtElementOfSet e s => do
    pure (.expr [.atom "member", ← printExpr N e, ← printExpr N s])
  | .SubsetOf a b | .ExtSubsetOf a b => do pure (.expr [.atom "subset", ← printExpr N a, ← printExpr N b])
  | .SetIntersection a b => do
    pure (.expr [.atom "intersection", ← printExpr N a, ← printExpr N b])
  | .SetUnion a b => do pure (.expr [.atom "union", ← printExpr N a, ← printExpr N b])
  | .SetDifference a b => do pure (.expr [.atom "setminus", ← printExpr N a, ← printExpr N b])
  | .FiniteBag ps t => do
    match ← printPairs N ps with
    | [] => pure (.expr [.atom "as", .atom "bag.empty", ← printTy N t])
    | [(k, v)] => pure (.expr [.atom "bag.singleton", k, v])
    | qs => do
      pure (unionsFrom printOps (.expr [.atom "as", .atom "bag.empty", ← printTy N t])
        ((bagMasks (ps.map pairKey)).zip qs))
  | .BagAdd b e => do pure (.expr [.atom "bag.insert", ← printExpr N b, ← printExpr N e])
  | .MultiplicityInBag e b => do
    pure (.expr [.atom "bag.multiplicity", ← printExpr N e, ← printExpr N b])
  | .BagIntersection a b => do
    pure (.expr [.atom "bag.intersection", ← printExpr N a, ← printExpr N b])
  | .BagUnion a b => do pure (.expr [.atom "bag.union", ← printExpr N a, ← printExpr N b])
  | .BagDifference a b => do
    pure (.expr [.atom "bag.difference", ← printExpr N a, ← printExpr N b])
  | .FiniteMap ps d k v => do
    let const := Sexp.expr [.expr [.atom "as", .atom "const",
      .expr [.atom "Array", ← printTy N k, ← printTy N v]], ← printExpr N d]
    pure (stores const (← printPairs N ps))
  | .MapApply m k => do pure (.expr [.atom "select", ← printExpr N m, ← printExpr N k])
  | .MapUpdated m k v => do
    pure (.expr [.atom "store", ← printExpr N m, ← printExpr N k, ← printExpr N v])
  | .MapMerge m a b => do
    pure (.expr [.atom "map.merge", ← printExpr N m, ← printExpr N a, ← printExpr N b])

def printExprs (N : Names) : List Expr → Option (List Sexp)
  | [] => some []
  | e :: es => do pure ((← printExpr N e) :: (← printExprs N es))

def printPairs (N : Names) : List ExprPair → Option (List (Sexp × Sexp))
  | [] => some []
  | .ExprPair a b :: ps => do pure ((← printExpr N a, ← printExpr N b) :: (← printPairs N ps))
end

/-! ## What a printed expression reads back as

`readBack` is the expression that `readExpr` reads the print of an expression as, where the
conditions of `ExprOk` hold (`read_print`, in `Inox/InputRoundTrip.lean`). It is the expression
itself but where the printer prints two expressions the same, and the reader reads the print as one
of them:

- a negative integer literal is the negation of a positive one, `(- k)`;
- a sum or a product is nested to the right, as the printer flattens them;
- the remainder of integers is their modulo, as both are `mod`, and the modulo of unsigned
  bit-vectors their remainder, as both are `bvurem`;
- an unsigned bit-vector literal, and the conversion of an integer to an unsigned bit-vector, are
  the unsigned view of the signed one, `(! … :unsigned)`;
- the connectives, conditions, equalities and assumptions are those of propositions where an
  operand is one as the reader tells it (`mkNot`, …), the equality and the membership and inclusion
  of sets of values with functions (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`) the ordinary ones;
- a set and a map with elements are the insertions and updates of the empty set and the constant
  map, and the type of the elements of a singleton bag is that of the context. A bag of several
  elements, which Inox prints as unions (`unionsFrom`), reads back as itself (`Input.readBag`).
-/

/-- The operation of SMT-LIB that a sum whose first operand is `a` is printed with. -/
def plusHead (N : Names) (a : Expr) : Option String :=
  arith (N.ty a) (some "+") (some "+") (some "bvadd") (some "bvadd") none

/-- The operation of SMT-LIB that a product whose first operand is `a` is printed with. -/
def timesHead (N : Names) (a : Expr) : Option String :=
  arith (N.ty a) (some "*") (some "*") (some "bvmul") (some "bvmul") none

/-- Whether `e` is a sum that is printed with `h`, whose operands a sum of `h` takes as its own. -/
def isSum (N : Names) (h : String) : Expr → Bool
  | .Plus a _ => plusHead N a == some h
  | _ => false

/-- Whether `e` is a product that is printed with `h`. -/
def isProduct (N : Names) (h : String) : Expr → Bool
  | .Times a _ => timesHead N a == some h
  | _ => false

/-- The operands of a sum nested to the right. -/
def plusSpine : Expr → List Expr
  | .Plus a b => a :: plusSpine b
  | e => [e]

/-- The operands of a product nested to the right. -/
def timesSpine : Expr → List Expr
  | .Times a b => a :: timesSpine b
  | e => [e]

/-- The sum of operands nested to the right, as the reader reads `(+ a b …)`. -/
def plusNest : List Expr → Expr
  | [] => .IntegerLiteral 0
  | [a] => a
  | a :: as => .Plus a (plusNest as)

/-- The product of operands nested to the right, as the reader reads `(* a b …)`. -/
def timesNest : List Expr → Expr
  | [] => .IntegerLiteral 1
  | [a] => a
  | a :: as => .Times a (timesNest as)

/-- The type of the elements of a bag of one element, which the reader takes from the context, as
Inox prints the bag without it. -/
def bagElemTy (c : Ctx) : Ty := c.elem.getD .IntegerType

/-- The operations of what the reader reads the unions of a bag as. -/
def readOps (c : Ctx) : UnionOps Expr where
  eq a b := Inox.Input.mkEquals a b
  or xs := Inox.Input.mkOr xs
  ite i a b := Inox.Input.mkIte i a b
  union := .BagUnion
  single k v := .FiniteBag [.ExprPair k v] (bagElemTy c)

/-- The key and the value of a pair. -/
def pairPair : ExprPair → Expr × Expr
  | .ExprPair k v => (k, v)

/-- The last pair that the read-back form `e` of the unions of a bag adds: that of the singleton
of a union, or the last of a bag that the reader read them as. -/
def lastPair : Expr → Option ExprPair
  | .BagUnion _ (.FiniteBag [p] _) => some p
  | .FiniteBag ps _ => ps.getLast?
  | _ => none

/-- The type of the elements and the pairs of the bag of the read-back form `e` of the unions of
a bag: a bag, the union of unions with a singleton, or a conditional whose branch where no later
key equals the key adds a pair to the other. -/
def rbPairs : Expr → Option (Ty × List ExprPair)
  | .FiniteBag ps t => some (t, ps)
  | .BagUnion a (.FiniteBag [p] _) => (rbPairs a).map fun (t, ps) => (t, ps ++ [p])
  | .IfExpr _ a b | .PropIf _ a b => do
    let (t, ps) ← rbPairs a
    let p ← lastPair b
    pure (t, ps ++ [p])
  | _ => none

/-- The bag of the pairs of the read-back form `r` of `e`, where the reader reads the print of `e`
as the unions of a bag of several pairs (`Input.bagChain`), and `r` otherwise. -/
def flatBag (N : Names) (e r : Expr) : Expr :=
  match (printExpr N e).bind bagChain, rbPairs r with
  | some _, some (t, ps) => .FiniteBag ps t
  | _, _ => r

/-- `e` doesn't print as the unions of a bag of several pairs, which the reader reads as the bag
of the pairs (`Input.bagChain`). -/
def NoChain (N : Names) (e : Expr) : Prop :=
  ∀ s, printExpr N e = some s → bagChain s = none

theorem flatBag_of_noChain {N : Names} {e : Expr} (r : Expr) (h : NoChain N e) :
    flatBag N e r = r := by
  unfold flatBag
  rcases hp : printExpr N e with _ | s
  · rfl
  · simp [h s hp]

theorem rbPairs_mkIte (i a b : Expr) (props vars : List Id) :
    rbPairs (Inox.Input.mkIte i a b props vars) =
      (do let (t, ps) ← rbPairs a; let p ← lastPair b; pure (t, ps ++ [p])) := by
  unfold Inox.Input.mkIte; split <;> rfl

theorem flatBag_none {N : Names} {e : Expr} {s : Sexp} (r : Expr) (hp : printExpr N e = some s)
    (h : bagChain s = none) : flatBag N e r = r := by
  simp [flatBag, hp, h]

theorem flatBag_some {N : Names} {e r : Expr} {s : Sexp} {x : Sexp × List (Sexp × Sexp)} {T : Ty}
    {ps : List ExprPair} (hp : printExpr N e = some s) (h : bagChain s = some x)
    (hr : rbPairs r = some (T, ps)) : flatBag N e r = .FiniteBag ps T := by
  simp [flatBag, hp, h, hr]

theorem rbPairs_flatBag {N : Names} {e r : Expr} {T : Ty} {ps : List ExprPair}
    (h : rbPairs r = some (T, ps)) : rbPairs (flatBag N e r) = some (T, ps) := by
  unfold flatBag
  split
  · rename_i heq
    rw [h] at heq
    cases heq
    rfl
  · exact h

theorem lastPair_flatBag {N : Names} {e r : Expr} {T : Ty} {ps : List ExprPair} {p : ExprPair}
    (h : rbPairs r = some (T, ps ++ [p])) (hl : lastPair r = some p) :
    lastPair (flatBag N e r) = some p := by
  unfold flatBag
  split
  · rename_i heq
    rw [h] at heq
    cases heq
    simp [lastPair]
  · exact hl

mutual
/-- What `readExpr` reads the print of an expression as (see above). -/
def readBack (N : Names) (c : Ctx) : Expr → Expr
  | .Assume p b | .PropAssume p b => Inox.Input.mkAssume (readBack N c p) (readBack N c b)
  | .Variable x => .Variable x
  | .Let x v b => .Let x (readBack N c v) (readBack N c b)
  | .Application f as => .Application (readBack N c f) (readBacks N c as)
  | .Lambda ps b => .Lambda ps (readBack N c b)
  | .Forall ps b => .Forall ps (readBack N c b)
  | .UninterpretedCall u tps args => .UninterpretedCall u tps (readBacks N c args)
  | .Error => .Error
  | .FunctionInvocation f tps args => .FunctionInvocation f tps (readBacks N c args)
  -- read as the bag of its pairs where it prints as the unions of a bag of several pairs
  | .IfExpr i a b => flatBag N (.IfExpr i a b)
      (Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b))
  | .PropIf i a b => flatBag N (.PropIf i a b)
      (Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b))
  | .CharLiteral k => .CharLiteral k
  | .BVLiteral s w v => if s then .BVLiteral true w v else .BVSignedToUnsigned (.BVLiteral true w v)
  | .IntegerLiteral i => if 0 ≤ i then .IntegerLiteral i else .UMinus (.IntegerLiteral (-i))
  | .FractionLiteral n d => .FractionLiteral n d
  | .FPLiteral e s v => .FPLiteral e s v
  | .BooleanLiteral b => .BooleanLiteral b
  | .StringLiteral cs => .StringLiteral cs
  | .UnitLiteral => .UnitLiteral
  | .RoundNearestTiesToEven => .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => .RoundNearestTiesToAway
  | .RoundTowardPositive => .RoundTowardPositive
  | .RoundTowardNegative => .RoundTowardNegative
  | .RoundTowardZero => .RoundTowardZero
  | .ADT k tps es => .ADT k tps (readBacks N c es)
  | .IsConstructor e k => .IsConstructor (readBack N c e) k
  | .ADTSelector e sel => .ADTSelector (readBack N c e) sel
  | .Equals a b | .PropEquals a b | .ExtEquals a b => Inox.Input.mkEquals (readBack N c a) (readBack N c b)
  | .And es | .PropAnd es => Inox.Input.mkAnd (readBacks N c es)
  | .Or es | .PropOr es => Inox.Input.mkOr (readBacks N c es)
  | .Implies a b | .PropImplies a b => Inox.Input.mkImplies (readBack N c a) (readBack N c b)
  | .Not a | .PropNot a => Inox.Input.mkNot (readBack N c a)
  | .StringConcat a b => .StringConcat (readBack N c a) (readBack N c b)
  | .SubString a b d => .SubString (readBack N c a) (readBack N c b) (readBack N c d)
  | .StringLength a => .StringLength (readBack N c a)
  | .Plus a b =>
    match plusHead N a with
    | some h =>
      plusNest ((if isSum N h a then plusSpine (readBack N c a) else [readBack N c a]) ++
        (if isSum N h b then plusSpine (readBack N c b) else [readBack N c b]))
    | none => .Plus (readBack N c a) (readBack N c b)
  | .Minus a b => .Minus (readBack N c a) (readBack N c b)
  | .UMinus a => .UMinus (readBack N c a)
  | .Times a b =>
    match timesHead N a with
    | some h =>
      timesNest ((if isProduct N h a then timesSpine (readBack N c a) else [readBack N c a]) ++
        (if isProduct N h b then timesSpine (readBack N c b) else [readBack N c b]))
    | none => .Times (readBack N c a) (readBack N c b)
  | .Division a b => .Division (readBack N c a) (readBack N c b)
  | .Remainder a b =>
    match N.ty a with
    | .IntegerType => .Modulo (readBack N c a) (readBack N c b)
    | _ => .Remainder (readBack N c a) (readBack N c b)
  | .Modulo a b =>
    match N.ty a with
    | .BVType false _ => .Remainder (readBack N c a) (readBack N c b)
    | _ => .Modulo (readBack N c a) (readBack N c b)
  | .LessThan a b => .LessThan (readBack N c a) (readBack N c b)
  | .GreaterThan a b => .GreaterThan (readBack N c a) (readBack N c b)
  | .LessEquals a b => .LessEquals (readBack N c a) (readBack N c b)
  | .GreaterEquals a b => .GreaterEquals (readBack N c a) (readBack N c b)
  | .BVNot a => .BVNot (readBack N c a)
  | .BVAnd a b => .BVAnd (readBack N c a) (readBack N c b)
  | .BVOr a b => .BVOr (readBack N c a) (readBack N c b)
  | .BVXor a b => .BVXor (readBack N c a) (readBack N c b)
  | .BVShiftLeft a b => .BVShiftLeft (readBack N c a) (readBack N c b)
  | .BVAShiftRight a b => .BVAShiftRight (readBack N c a) (readBack N c b)
  | .BVLShiftRight a b => .BVLShiftRight (readBack N c a) (readBack N c b)
  | .BVNarrowingCast a w => .BVNarrowingCast (readBack N c a) w
  | .BVWideningCast a w => .BVWideningCast (readBack N c a) w
  | .BVUnsignedToSigned a => .BVUnsignedToSigned (readBack N c a)
  | .BVSignedToUnsigned a => .BVSignedToUnsigned (readBack N c a)
  | .BVToInt a => .BVToInt (readBack N c a)
  | .IntToBV w s a =>
    if s then .IntToBV w true (readBack N c a)
    else .BVSignedToUnsigned (.IntToBV w true (readBack N c a))
  | .FPEquals a b => .FPEquals (readBack N c a) (readBack N c b)
  | .FPAdd m a b => .FPAdd (readBack N c m) (readBack N c a) (readBack N c b)
  | .FPSub m a b => .FPSub (readBack N c m) (readBack N c a) (readBack N c b)
  | .FPUMinus a => .FPUMinus (readBack N c a)
  | .FPFMA m a b d => .FPFMA (readBack N c m) (readBack N c a) (readBack N c b) (readBack N c d)
  | .FPMul m a b => .FPMul (readBack N c m) (readBack N c a) (readBack N c b)
  | .FPDiv m a b => .FPDiv (readBack N c m) (readBack N c a) (readBack N c b)
  | .FPAbs a => .FPAbs (readBack N c a)
  | .FPMax a b => .FPMax (readBack N c a) (readBack N c b)
  | .FPMin a b => .FPMin (readBack N c a) (readBack N c b)
  | .FPRound m a => .FPRound (readBack N c m) (readBack N c a)
  | .Sqrt m a => .Sqrt (readBack N c m) (readBack N c a)
  | .FPCast ne ns m a => .FPCast ne ns (readBack N c m) (readBack N c a)
  | .FPFromBinary ne ns a => .FPFromBinary ne ns (readBack N c a)
  | .FPToBV w sg m a => .FPToBV w sg (readBack N c m) (readBack N c a)
  | .FPToReal a => .FPToReal (readBack N c a)
  | .FPLessThan a b => .FPLessThan (readBack N c a) (readBack N c b)
  | .FPGreaterThan a b => .FPGreaterThan (readBack N c a) (readBack N c b)
  | .FPLessEquals a b => .FPLessEquals (readBack N c a) (readBack N c b)
  | .FPGreaterEquals a b => .FPGreaterEquals (readBack N c a) (readBack N c b)
  | .FPIsZero a => .FPIsZero (readBack N c a)
  | .FPIsInfinite a => .FPIsInfinite (readBack N c a)
  | .FPIsNaN a => .FPIsNaN (readBack N c a)
  | .FPIsNegative a => .FPIsNegative (readBack N c a)
  | .FPIsPositive a => .FPIsPositive (readBack N c a)
  | .FPIsNormal a => .FPIsNormal (readBack N c a)
  | .FPIsSubnormal a => .FPIsSubnormal (readBack N c a)
  | .Tuple es => .Tuple (readBacks N c es)
  | .TupleSelect t i => .TupleSelect (readBack N c t) i
  | .FiniteSet es t => (readBacks N c es).foldl .SetAdd (.FiniteSet [] t)
  | .SetAdd s e => .SetAdd (readBack N c s) (readBack N c e)
  | .ElementOfSet e s | .ExtElementOfSet e s => .ElementOfSet (readBack N c e) (readBack N c s)
  | .SubsetOf a b | .ExtSubsetOf a b => .SubsetOf (readBack N c a) (readBack N c b)
  | .SetIntersection a b => .SetIntersection (readBack N c a) (readBack N c b)
  | .SetUnion a b => .SetUnion (readBack N c a) (readBack N c b)
  | .SetDifference a b => .SetDifference (readBack N c a) (readBack N c b)
  | .FiniteBag ps t =>
    match readBackPairs N c ps with
    | [] => .FiniteBag [] t
    | [p] => .FiniteBag [p] (bagElemTy c)
    | qs => .FiniteBag qs t
  | .BagAdd b e => .BagAdd (readBack N c b) (readBack N c e)
  | .MultiplicityInBag e b => .MultiplicityInBag (readBack N c e) (readBack N c b)
  | .BagIntersection a b => .BagIntersection (readBack N c a) (readBack N c b)
  -- read as the bag of its pairs where it prints as the unions of a bag of several pairs
  | .BagUnion a b => flatBag N (.BagUnion a b) (.BagUnion (readBack N c a) (readBack N c b))
  | .BagDifference a b => .BagDifference (readBack N c a) (readBack N c b)
  | .FiniteMap ps d k v =>
    (readBackPairs N c ps).foldl (fun m (p : ExprPair) => match p with
      | .ExprPair a b => .MapUpdated m a b) (.FiniteMap [] (readBack N c d) k v)
  | .MapApply m k => .MapApply (readBack N c m) (readBack N c k)
  | .MapUpdated m k v => .MapUpdated (readBack N c m) (readBack N c k) (readBack N c v)
  | .MapMerge m a b => .MapMerge (readBack N c m) (readBack N c a) (readBack N c b)

def readBacks (N : Names) (c : Ctx) : List Expr → List Expr
  | [] => []
  | e :: es => readBack N c e :: readBacks N c es

def readBackPairs (N : Names) (c : Ctx) : List ExprPair → List ExprPair
  | [] => []
  | .ExprPair a b :: ps => .ExprPair (readBack N c a) (readBack N c b) :: readBackPairs N c ps
end

/-! ## The conditions of the round trip

`ExprOk N c e` lists what the reading of the print of `e` with the context `c` needs, node by
node. Each is a gap of the round trip: an expression that has it reads back as `readBack`, and one
that doesn't may not. The conditions on the symbols say that the table of the certificate describes
each symbol as what it is, and that the symbols are those of Inox (`isSym`: `name!n`); those on the
literals that they are in the range of their type; and the others name the prints that the reader
reads otherwise, or can't read. -/

/-- A variable that the reader reads as one: a symbol of Inox (with a `!`), which the table
doesn't describe as a function, a constructor or an uninterpreted function, and isn't the text of a
string, a bit-vector or a character. -/
def VarOk (c : Ctx) (x : Id) : Prop :=
  x.contains '!' = true ∧ x.startsWith "\"" = false ∧ x.startsWith "#b" = false ∧
    x.startsWith "#x" = false ∧ c.table.kind x ≠ "uninterpreted" ∧ c.table.kind x ≠ "function" ∧
    c.table.kind x ≠ "constructor"

/-- A symbol of the table of the kind `kind`, which stands for `id`. -/
def SymOk (c : Ctx) (kind : String) (k : String) (id : Id) : Prop :=
  isSym k = true ∧ k.startsWith "\"" = false ∧ k.startsWith "#b" = false ∧
    k.startsWith "#x" = false ∧ c.table.kind k = kind ∧ c.table.id k = id

/-- The table says which instantiations of the uninterpreted function `u` have no type arguments
(`Table.unkeyed`), as the rows of a certificate do: the row of an instantiation gives the sorts of
its type arguments where it has some, and none otherwise. The table must say so of the symbol of a
call without type arguments of a function whose type has type parameters, which is printed under
the sort of its result, and of the symbol of a call with type arguments, which is printed under
their sorts. -/
def UnkeyedOk (N : Names) (c : Ctx) (u : Id) (tps : List Ty) : Prop :=
  (tps = [] → N.unintPoly u = true → c.table.unkeyed.contains (N.unint u []) = true) ∧
    (tps ≠ [] → c.table.unkeyed.contains (N.unint u tps) = false)

/-- A type that a type argument reads back as: `tyOf` of its print is the type. -/
def TyArgOk (N : Names) (c : Ctx) (t : Ty) : Prop :=
  ∃ s, printTy N t = some s ∧ tyOf c s = some t

/-- A type of a parameter of a lambda or a quantifier that reads back as itself, also where the
predicates of refinements are read as expressions, as in the parameters of quantifiers. -/
def ParamTyOk (N : Names) (c : Ctx) (t : Ty) : Prop :=
  ∃ s, printTy N t = some s ∧ paramTyOf c s = some t ∧
    ∀ n, paramTyOf { c with pred := fun p => (readExpr c n p).toOption } s = some t

mutual
/-- The conditions under which the print of an expression reads back as `readBack` (see above). -/
def ExprOk (N : Names) (c : Ctx) : Expr → Prop
  | .Assume p b | .PropAssume p b => ExprOk N c p ∧ ExprOk N c b
  | .Variable x => VarOk c x
  -- a `let` whose body isn't the conversion of a floating-point number to a bit-vector of its
  -- variable, as Inox printed it before it repeated the number
  | .Let x v b => ExprOk N c v ∧ ExprOk N c b ∧
    ∀ s, printExpr N b = some s → fpToBVOf (.atom x) s = none
  | .Application f as => ExprOk N c f ∧ ExprsOk N c as
  | .Lambda ps b | .Forall ps b => ParamsOk N c ps ∧ ExprOk N c b
  | .UninterpretedCall u tps args =>
    SymOk c "uninterpreted" (N.unint u tps) u ∧ ExprsOk N c args ∧ UnkeyedOk N c u tps ∧
      ∀ t ∈ tps, TyArgOk N c t
  | .Error => True
  | .FunctionInvocation f tps args =>
    SymOk c "function" (N.fn f) f ∧ ExprsOk N c args ∧ ∀ t ∈ tps, TyArgOk N c t
  -- a conditional that isn't the conversion of a floating-point number to a bit-vector or the
  -- integer of a signed bit-vector, as Inox prints them
  | .IfExpr i a b | .PropIf i a b => ExprOk N c i ∧ ExprOk N c a ∧ ExprOk N c b ∧
    ∀ si sa sb, printExpr N i = some si → printExpr N a = some sa → printExpr N b = some sb →
      (∀ x, si = .expr [.atom "fp.isNaN", x] →
        fpToBVOf x (.expr [.atom "ite", si, sa, sb]) = none) ∧
      (∀ x z, si = .expr [.atom "bvslt", x, .atom z] → signedToIntOf x z sa sb = false)
  | .CharLiteral k => 0 ≤ k ∧ k < 65536
  | .BVLiteral _ w v => 0 < w ∧ 0 ≤ v ∧ v < 2 ^ w.toNat
  | .IntegerLiteral _ => True
  | .FractionLiteral _ d => 0 < d
  | .FPLiteral e s v => 0 ≤ e ∧ 1 ≤ s ∧ 0 ≤ v ∧ v < 2 ^ (e.toNat + s.toNat)
  | .BooleanLiteral _ => True
  -- a string of printable characters other than the quote and the backslash
  -- the characters of a string have code points of at most five hexadecimal digits, as the reader
  -- reads in an escape `\u{…}`
  | .StringLiteral cs => ∀ k ∈ cs, 0 ≤ k ∧ k < 16 ^ 5
  | .UnitLiteral | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => True
  | .ADT k tps es => SymOk c "constructor" (N.ctor k) k ∧ ExprsOk N c es ∧ ∀ t ∈ tps, TyArgOk N c t
  | .IsConstructor e k => ExprOk N c e ∧ c.table.id (N.ctor k) = k
  -- a selector of a datatype with type arguments is under the sort of the datatype
  | .ADTSelector e sel => ExprOk N c e ∧ SymOk c "selector" (N.sel sel) (c.table.id (N.sel sel)) ∧
    c.table.field (N.sel sel) = sel ∧ ∀ s ts, N.ty e = .ADTType s ts → ts ≠ [] →
      ∃ xs, N.sortOf (N.ty e) = .expr xs
  | .Equals a b | .PropEquals a b | .ExtEquals a b => ExprOk N c a ∧ ExprOk N c b
  | .And es | .PropAnd es | .Or es | .PropOr es => ExprsOk N c es
  | .Implies a b | .PropImplies a b => ExprOk N c a ∧ ExprOk N c b
  | .Not a | .PropNot a => ExprOk N c a
  | .StringConcat a b => ExprOk N c a ∧ ExprOk N c b
  | .SubString a b d => ExprOk N c a ∧ ExprOk N c b ∧ ExprOk N c d
  | .StringLength a => ExprOk N c a
  -- the operands of a sum of bit-vectors aren't sums of integers or reals, and those of a sum of
  -- integers or reals aren't sums of bit-vectors, which a typed sum has of its type
  | .Plus a b => ExprOk N c a ∧ ExprOk N c b ∧
    (plusHead N a = some "bvadd" → isSum N "+" a = false ∧ isSum N "+" b = false) ∧
    (plusHead N a = some "+" → isSum N "bvadd" a = false ∧ isSum N "bvadd" b = false)
  | .Times a b => ExprOk N c a ∧ ExprOk N c b ∧
    (timesHead N a = some "bvmul" → isProduct N "*" a = false ∧ isProduct N "*" b = false) ∧
    (timesHead N a = some "*" → isProduct N "bvmul" a = false ∧ isProduct N "bvmul" b = false)
  -- a division whose operands don't print as numerals, which the reader reads as a fraction
  | .Division a b => ExprOk N c a ∧ ExprOk N c b ∧
    ∀ sa sb, printExpr N a = some sa → printExpr N b = some sb → fracOf sa sb = none
  | .Minus a b | .Remainder a b | .Modulo a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b
  | .BVAShiftRight a b | .BVLShiftRight a b => ExprOk N c a ∧ ExprOk N c b
  | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a => ExprOk N c a
  | .BVNarrowingCast a w => ExprOk N c a ∧ 1 ≤ w
  -- the reader tells the width of the operand of a widening, which its print doesn't give
  | .BVWideningCast a w => ExprOk N c a ∧ ∀ s v sa, N.ty a = .BVType s v → printExpr N a = some sa →
    v ≤ w ∧ widthOf c 100 sa = some v
  -- the integer of an unsigned bit-vector that the reader doesn't take for a signed one
  | .BVToInt a => ExprOk N c a ∧ (∀ w, N.ty a = .BVType true w → 1 ≤ w) ∧
    ∀ w sa, N.ty a = .BVType false w → printExpr N a = some sa → signedOf c 100 sa ≠ some true
  | .IntToBV w _ a => ExprOk N c a ∧ 0 ≤ w
  | .FPEquals a b | .FPMax a b | .FPMin a b | .FPLessThan a b | .FPGreaterThan a b
  | .FPLessEquals a b | .FPGreaterEquals a b | .FPRound a b | .Sqrt a b => ExprOk N c a ∧ ExprOk N c b
  | .FPAdd m a b | .FPSub m a b | .FPMul m a b | .FPDiv m a b =>
    ExprOk N c m ∧ ExprOk N c a ∧ ExprOk N c b
  | .FPFMA m a b d => ExprOk N c m ∧ ExprOk N c a ∧ ExprOk N c b ∧ ExprOk N c d
  | .FPUMinus a | .FPAbs a | .FPToReal a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a
  | .FPIsNegative a | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a => ExprOk N c a
  | .FPCast ne ns m a => ExprOk N c m ∧ ExprOk N c a ∧ 0 ≤ ne ∧ 0 ≤ ns
  | .FPFromBinary ne ns a => ExprOk N c a ∧ 0 ≤ ne ∧ 0 ≤ ns
  | .FPToBV w _ m a => ExprOk N c m ∧ ExprOk N c a ∧ 0 < w ∧
    ∀ ne ns, N.ty a = .FPType ne ns → 0 ≤ ne ∧ 0 ≤ ns
  | .Tuple es => ExprsOk N c es
  | .TupleSelect t i => ExprOk N c t ∧ 1 ≤ i
  | .FiniteSet es t => ExprsOk N c es ∧ TyArgOk N c t
  | .SetAdd a b | .ElementOfSet a b | .ExtElementOfSet a b | .SubsetOf a b | .ExtSubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b
  | .MultiplicityInBag a b | .BagIntersection a b | .BagDifference a b
  | .MapApply a b => ExprOk N c a ∧ ExprOk N c b
  | .BagUnion a b => ExprOk N c a ∧ ExprOk N c b
  -- the type of the elements of a bag that isn't of one element, which Inox prints under the
  -- sort of its empty bag, reads back
  | .FiniteBag ps t => PairsOk N c ps ∧ (ps.length ≠ 1 → TyArgOk N c t) ∧
    -- the reader takes the type of the elements of a bag of one element from the context
    (ps.length = 1 → c.elem ≠ none)
  | .FiniteMap ps d k v => PairsOk N c ps ∧ ExprOk N c d ∧ TyArgOk N c k ∧ TyArgOk N c v
  | .MapUpdated m k v | .MapMerge m k v => ExprOk N c m ∧ ExprOk N c k ∧ ExprOk N c v

def ExprsOk (N : Names) (c : Ctx) : List Expr → Prop
  | [] => True
  | e :: es => ExprOk N c e ∧ ExprsOk N c es

def PairsOk (N : Names) (c : Ctx) : List ExprPair → Prop
  | [] => True
  | .ExprPair a b :: ps => ExprOk N c a ∧ ExprOk N c b ∧ PairsOk N c ps

def ParamsOk (N : Names) (c : Ctx) : List Param → Prop
  | [] => True
  | .Param _ t :: ps => ParamTyOk N c t ∧ ParamsOk N c ps
end

end Inox.InputPrint
