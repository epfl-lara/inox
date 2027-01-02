/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
public import Inox.ExprEq
public import Inox.CallPred
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# Reading the terms and the definitions of a certificate

`readExpr` reads a term of a certificate as an expression of the semantics, `readSortTy` a sort as a
type, and `sortsOf` and `funsOf` the datatypes and the functions of the input.
-/

namespace Inox.Input

open Inox.Semantics Inox.Typing Logos

/-- Whether an expression is a predicate on `x` of `PureExpr`. -/
def pureExprCheck (x : Id) : Expr → Bool
  | .Variable y => y == x
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Plus a b | .Minus a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => pureExprCheck x a && pureExprCheck x b
  | .Not a => pureExprCheck x a
  | .Times a b | .Implies a b | .Assume a b => pureExprCheck x a && pureExprCheck x b
  | .Equals a b => pureExprCheck x a && pureExprCheck x b &&
      (Inox.Typing.scalarOut a || Inox.Typing.scalarOut b)
  | _ => false

theorem pureExprCheck_sound {x : Id} : ∀ {e : Expr}, pureExprCheck x e = true → PureExpr x e
  | .Variable y, h => by simp only [pureExprCheck, beq_iff_eq] at h; subst h; exact .var
  | .IntegerLiteral _, _ => .int _
  | .BooleanLiteral _, _ => .bool _
  | .Plus a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .plus (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Minus a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .minus (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .LessThan a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .lt (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .GreaterThan a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .gt (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .LessEquals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .le (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .GreaterEquals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .ge (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Not a, h => by
    simp only [pureExprCheck] at h
    exact .not (pureExprCheck_sound h)
  | .Times a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .times (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Implies a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .implies (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Assume a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .assume (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Equals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    exact .eq (pureExprCheck_sound h.1.1) (pureExprCheck_sound h.1.2) h.2

/-! ## Propositions of the input

The semantics has terms of their own for the propositions, which evaluation doesn't decide: the
quantifiers, and the connectives, conditions, equalities and assumptions of propositions. The
reader makes them as the embedding of Inox in the semantics does (`Embedding.isProposition`). -/

/-- Whether an expression that is read is a proposition, where the functions of `props` are
those whose bodies are propositions, so that their calls are too, and the variables of `vars` are
bound to propositions. A conditional on a proposition is one whatever its branches, as the
semantics evaluates `PropIf` to a proposition value; another one is where a branch is. -/
def isProp (e : Expr) (props : List Id := []) (vars : List Id := []) : Bool := match e with
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .Variable x => vars.contains x
  | .FunctionInvocation f _ _ => props.contains f
  | .IfExpr _ t f => isProp t props vars || isProp f props vars
  | .Assume _ b | .PropAssume _ b => isProp b props vars
  | .Let x v b => isProp b props (letVars x (isProp v props vars) vars)
  | _ => false
where
  /-- The variables bound to propositions under a `let` of `x`, to one where `p`. -/
  letVars (x : Id) (p : Bool) (vars : List Id) : List Id :=
    if p then x :: vars else vars.filter (· != x)

def mkNot (a : Expr) (props vars : List Id := []) : Expr :=
  if isProp a props vars then .PropNot a else .Not a
def mkAnd (es : List Expr) (props vars : List Id := []) : Expr :=
  if es.any (isProp · props vars) then .PropAnd es else .And es
def mkOr (es : List Expr) (props vars : List Id := []) : Expr :=
  if es.any (isProp · props vars) then .PropOr es else .Or es
def mkImplies (a b : Expr) (props vars : List Id := []) : Expr :=
  if isProp a props vars || isProp b props vars then .PropImplies a b else .Implies a b
def mkEquals (a b : Expr) (props vars : List Id := []) : Expr :=
  if isProp a props vars || isProp b props vars then .PropEquals a b else .Equals a b
def mkIte (c a b : Expr) (props vars : List Id := []) : Expr :=
  if isProp c props vars then .PropIf c a b else .IfExpr c a b
def mkAssume (p b : Expr) (props vars : List Id := []) : Expr :=
  if isProp p props vars then .PropAssume p b else .Assume p b

/-! ## Reading the input -/

/-- The text of a string literal, up to a `[`. -/
def described (d : String) : String :=
  String.ofList (((d.toList.drop 1).dropLast).takeWhile (· != '['))

/-- A table of symbols: each symbol with its kind and what it is described with, and the sort
of each variable. -/
structure Table where
  rows : List (String × String × List String)
  sorts : List (String × Sexp) := []
  /-- The uninterpreted functions whose row gives no sorts of type arguments: the instantiations of
  uninterpreted functions without type arguments, even where their types have type parameters,
  which their calls are then qualified by the sort of their result for, `(as f R)`. -/
  unkeyed : List String := []

def Table.of (symbols : List Sexp) : Table :=
  ⟨symbols.filterMap fun
    | .expr (.atom a :: .atom kind :: rest) =>
      some (a, kind, rest.filterMap fun | .atom d => some (described d) | _ => none)
    | _ => none,
  symbols.filterMap fun
    | .expr (.atom a :: .atom "variable" :: rest) => rest.getLast?.map (a, ·)
    | _ => none,
  symbols.filterMap fun
    | .expr (.atom a :: .atom "uninterpreted" :: rest) =>
      if rest.all (fun | .atom _ => true | _ => false) then some a else none
    | _ => none⟩

def Table.kind (t : Table) (a : String) : String := ((t.rows.lookup a).map (·.1)).getD ""

/-- The identifier of a constructor, a sort or a function, and the symbol itself otherwise. -/
def Table.id (t : Table) (a : String) : Id :=
  match t.rows.lookup a with
  | some (kind, d :: _) => if kind == "variable" then a else d
  | _ => a

/-- The name of the field of a selector: its constructor and its index. -/
def Table.field (t : Table) (a : String) : Id :=
  match t.rows.lookup a with
  | some (_, c :: rest) => c ++ "." ++ rest.getLast!
  | _ => a

/-- A sort without its refinement. -/
def baseSort : Sexp → Sexp
  | .expr (.atom "!" :: s :: _) => baseSort s
  | s => s

/-- A sort without its refinements and those of its parts. -/
partial def eraseSort : Sexp → Sexp
  | .expr [.atom "!", s, .atom ":unsigned"] => .expr [.atom "!", s, .atom ":unsigned"]
  | .expr (.atom "!" :: s :: _) => eraseSort s
  | .expr xs => .expr (xs.map eraseSort)
  | s => s

/-- What an expression is read with: the table of its symbols, the type parameters in scope, and the
type of the element of a bag of one element, which Inox prints without its sort, where it is known. -/
structure Ctx where
  table : Table
  params : List String := []
  elem : Option Ty := none
  /-- How the predicates of refinements are read that `readPure` doesn't read, such as those with
  operations of bags. -/
  pred : Sexp → Option Expr := fun _ => none

/-- The type of a floating-point sort, `(_ FloatingPoint e s)` or one of its abbreviations, or of
`RoundingMode`. -/
def fpSortTy : Sexp → Option Ty
  | .expr [.atom "_", .atom "FloatingPoint", .atom e, .atom s] =>
    if !e.isEmpty && e.all Char.isDigit && !s.isEmpty && s.all Char.isDigit then
      some (.FPType e.toNat! s.toNat!)
    else none
  | .atom "Float16" => some (.FPType 5 11)
  | .atom "Float32" => some (.FPType 8 24)
  | .atom "Float64" => some (.FPType 11 53)
  | .atom "Float128" => some (.FPType 15 113)
  | .atom "RoundingMode" => some .RoundingModeType
  | _ => none

/-- The type that a sort is read as, where the checks compare types: `Int` and the atoms. -/
def readTy : Sexp → Ty
  | .atom "Int" => .IntegerType
  | .atom "Bool" => .BooleanType
  | .atom a => .TypeParameter a
  | _ => .UnitType

/-- Whether `d` is a hexadecimal digit. -/
def isHex (d : Char) : Bool := ('0' ≤ d && d ≤ '9') || ('a' ≤ d && d ≤ 'f') || ('A' ≤ d && d ≤ 'F')

/-- The value of the hexadecimal digits of a literal. -/
def hexValue (ds : List Char) : Int :=
  ds.foldl (fun n d => 16 * n +
    if '0' ≤ d && d ≤ '9' then (d.toNat - '0'.toNat : Nat)
    else if 'a' ≤ d && d ≤ 'f' then (d.toNat - 'a'.toNat + 10 : Nat)
    else if 'A' ≤ d && d ≤ 'F' then (d.toNat - 'A'.toNat + 10 : Nat) else 0) 0

mutual
/-- The characters of the text of a string literal between its quotes, as SMT-LIB 2.6 writes them
and Inox prints them: a printable character other than the quote and the backslash, a quote
doubled, or `\u{d…}` of one to five hexadecimal digits for any character. -/
def strBody : List Char → Option (List Int)
  | [] => some []
  | '"' :: '"' :: r => (34 :: ·) <$> strBody r
  | '\\' :: 'u' :: '{' :: r => strEsc [] r
  | ch :: r =>
    if ch != '"' && ch != '\\' && ' ' ≤ ch && ch ≤ '~' then ((ch.toNat : Int) :: ·) <$> strBody r
    else none

/-- The characters of the text of a string literal after the digits `ds` (the last first) of an
escape `\u{…`. -/
def strEsc (ds : List Char) : List Char → Option (List Int)
  | '}' :: r =>
    if 1 ≤ ds.length then (hexValue ds.reverse :: ·) <$> strBody r else none
  | d :: r => if isHex d && ds.length < 5 then strEsc (d :: ds) r else none
  | [] => none
end

/-- The characters of a string literal. -/
def strChars (a : String) : Option (List Int) :=
  if a.length ≥ 2 && a.startsWith "\"" && a.endsWith "\"" then strBody ((a.toList.drop 1).dropLast)
  else none

/-- The value of a numeral. -/
def numeral (a : String) : Option Int :=
  if !a.isEmpty && a.all Char.isDigit then some a.toNat! else none

/-- The bits of a binary literal `#b...`, with their number. -/
def binLit (a : String) : Option (Nat × Int) :=
  if a.startsWith "#b" then
    let bits := a.toList.drop 2
    some (bits.length, bits.foldl (fun n b => 2 * n + if b == '1' then 1 else 0) 0)
  else none

/-- The rounding modes, as Inox prints them. -/
def roundingMode : String → Option Expr
  | "roundNearestTiesToEven" | "RNE" => some .RoundNearestTiesToEven
  | "roundNearestTiesToAway" | "RNA" => some .RoundNearestTiesToAway
  | "roundTowardPositive" | "RTP" => some .RoundTowardPositive
  | "roundTowardNegative" | "RTN" => some .RoundTowardNegative
  | "roundTowardZero" | "RTZ" => some .RoundTowardZero
  | _ => none

/-- The literal of a scalar type other than the integers and the Booleans that `s` reads as. -/
def scalarLit : Sexp → Option Expr
  | .atom a =>
    if a == "tuple.unit" then some .UnitLiteral
    else if let some cs := strChars a then some (.StringLiteral cs)
    else if let some rm := roundingMode a then some rm
    else if let some (w, v) := binLit a then some (.BVLiteral true w v)
    else if a.startsWith "#x" then
      let ds := a.toList.drop 2
      some (.BVLiteral true (4 * ds.length) (hexValue ds))
    else none
  | .expr [.atom "!", .atom a, .atom ":char"] =>
    if a.startsWith "#x" && a.length == 6 then some (.CharLiteral (hexValue (a.toList.drop 2)))
    else none
  | .expr [.atom "/", .expr [.atom "-", .atom a], .atom b] => do
    pure (.FractionLiteral (-(← numeral a)) (← numeral b))
  | .expr [.atom "/", .atom a, .atom b] => do pure (.FractionLiteral (← numeral a) (← numeral b))
  -- the sign, the exponent and the significand, whose hidden bit is in its width
  | .expr [.atom "fp", .atom sg, .atom ex, .atom sig] =>
    match binLit sg, binLit ex, binLit sig with
    | some (1, b), some (e, x), some (m, y) =>
      some (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
    | _, _, _ => none
  | _ => none

/-- The operations of one operand on values of scalar types. -/
def scalarOp1 : String → Option (Expr → Expr)
  | "str.len" => some .StringLength
  | "bvneg" => some .UMinus
  | "bvnot" => some .BVNot
  | "bv2nat" => some .BVToInt
  | "fp.isZero" => some .FPIsZero
  | "fp.isInfinite" => some .FPIsInfinite
  | "fp.isNaN" => some .FPIsNaN
  | "fp.isNegative" => some .FPIsNegative
  | "fp.isPositive" => some .FPIsPositive
  | "fp.isNormal" => some .FPIsNormal
  | "fp.isSubnormal" => some .FPIsSubnormal
  | "fp.neg" => some .FPUMinus
  | "fp.abs" => some .FPAbs
  | "fp.to_real" => some .FPToReal
  | _ => none

/-- The operations of two operands on values of scalar types, sets, bags and maps. -/
def scalarOp2 : String → Option (Expr → Expr → Expr)
  | "div" | "/" | "bvudiv" | "bvsdiv" => some .Division
  | "mod" | "bvsmod" => some .Modulo
  | "bvurem" | "bvsrem" => some .Remainder
  | "str.++" => some .StringConcat
  | "bvadd" => some .Plus
  | "bvsub" => some .Minus
  | "bvmul" => some .Times
  | "bvand" => some .BVAnd
  | "bvor" => some .BVOr
  | "bvxor" => some .BVXor
  | "bvshl" => some .BVShiftLeft
  | "bvashr" => some .BVAShiftRight
  | "bvlshr" => some .BVLShiftRight
  | "bvult" | "bvslt" => some .LessThan
  | "bvule" | "bvsle" => some .LessEquals
  | "bvugt" | "bvsgt" => some .GreaterThan
  | "bvuge" | "bvsge" => some .GreaterEquals
  | "fp.eq" => some .FPEquals
  | "fp.lt" => some .FPLessThan
  | "fp.gt" => some .FPGreaterThan
  | "fp.leq" => some .FPLessEquals
  | "fp.geq" => some .FPGreaterEquals
  | "fp.max" => some .FPMax
  | "fp.min" => some .FPMin
  | "fp.sqrt" => some .Sqrt
  | "fp.roundToIntegral" => some .FPRound
  | "select" => some .MapApply
  | "insert" => some .SetAdd
  | "member" => some .ElementOfSet
  | "subset" => some .SubsetOf
  | "union" => some .SetUnion
  | "intersection" => some .SetIntersection
  | "setminus" => some .SetDifference
  | "bag.insert" => some .BagAdd
  | "bag.union" => some .BagUnion
  | "bag.difference" => some .BagDifference
  | "bag.intersection" => some .BagIntersection
  | "bag.multiplicity" => some .MultiplicityInBag
  | _ => none

/-- The operations of three operands on values of scalar types and maps. -/
def scalarOp3 : String → Option (Expr → Expr → Expr → Expr)
  | "str.substr" => some .SubString
  | "fp.add" => some .FPAdd
  | "fp.sub" => some .FPSub
  | "fp.mul" => some .FPMul
  | "fp.div" => some .FPDiv
  | "store" => some .MapUpdated
  | "map.merge" => some .MapMerge
  | _ => none

/-- The literal of a scalar type, or the operation on values of scalar types, that `s` reads as,
as `readExpr` reads it, where `rd` reads the operands. -/
def readScalar (rd : Sexp → Option Expr) (s : Sexp) : Option Expr :=
  match scalarLit s with
  | some e => some e
  | none => match s with
    | .expr [.atom "!", a, .atom ":unsigned"] => do pure (.BVSignedToUnsigned (← rd a))
    | .expr [.atom "!", a, .atom ":signed"] => do pure (.BVUnsignedToSigned (← rd a))
    | .expr [.atom op, a] => do pure ((← scalarOp1 op) (← rd a))
    | .expr [.atom op, a, b] => do pure ((← scalarOp2 op) (← rd a) (← rd b))
    | .expr [.atom op, a, b, d] => do pure ((← scalarOp3 op) (← rd a) (← rd b) (← rd d))
    | _ => none

/-- Whether the atom `a` occurs in `s`. -/
partial def sexpMentions (a : String) : Sexp → Bool
  | .atom b => b == a
  | .expr xs => xs.any (sexpMentions a)

/-- The operations on bit-vectors whose result has the width of their first operand. -/
def bvSameWidth : List String :=
  ["bvadd", "bvsub", "bvmul", "bvneg", "bvnot", "bvand", "bvor", "bvxor", "bvshl", "bvashr",
    "bvlshr", "bvudiv", "bvsdiv", "bvurem", "bvsrem", "bvsmod"]

/-- Whether the bit-vectors of a sort are signed: `(_ BitVec w)` or `(! (_ BitVec w) :unsigned)`, or
a refinement of either. -/
def sortSigned : Sexp → Option Bool
  | .expr [.atom "_", .atom "BitVec", _] => some true
  | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", _], .atom ":unsigned"] => some false
  | .expr (.atom "!" :: s :: _) => sortSigned s
  | _ => none

/-- Whether a term of the input is a signed bit-vector (`some true`) or an unsigned one (`some
false`), where the term tells it: the sort of a variable, a literal, a conversion between the two,
and the operations on bit-vectors that keep the signedness of their first operand. -/
def signedOf (c : Ctx) : Nat → Sexp → Option Bool
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if a.startsWith "#b" || a.startsWith "#x" then some true
      else (c.table.sorts.lookup a).bind sortSigned
    | .expr [.atom "!", _, .atom ":unsigned"] => some false
    | .expr [.atom "!", _, .atom ":signed"] => some true
    | .expr [.expr [.atom "_", .atom "int2bv", _], _] => some true
    | .expr [.expr [.atom "_", .atom "extract", _, _], e] => signedOf c n e
    | .expr [.expr [.atom "_", .atom "zero_extend", _], _] => some false
    | .expr [.expr [.atom "_", .atom "sign_extend", _], _] => some true
    | .expr [.atom "ite", _, a, _] => signedOf c n a
    | .expr (.atom op :: a :: _) => if bvSameWidth.contains op then signedOf c n a else none
    | _ => none

mutual
/-- Whether two s-expressions are the same, structurally: the derived `==` of `Sexp`, which is
opaque, so proofs can't unfold it. -/
def sexpEq : Sexp → Sexp → Bool
  | .atom a, .atom b => a == b
  | .expr xs, .expr ys => sexpsEq xs ys
  | _, _ => false

/-- `sexpEq` of lists. -/
def sexpsEq : List Sexp → List Sexp → Bool
  | [], [] => true
  | x :: xs, y :: ys => sexpEq x y && sexpsEq xs ys
  | _, _ => false
end

/-- The bits of `v` at the width `w`, as a binary literal. -/
def binOf (w : Nat) (v : Int) : String :=
  "#b" ++ String.ofList ((List.range w).reverse.map fun i =>
    if (v % (2 ^ w : Int)).toNat.testBit i then '1' else '0')

/-- Whether `(ite (bvslt x z) a b)` is the integer of the signed bit-vector `x`, as Inox prints it:
SMT-LIB's `bv2nat` is the integer of the unsigned bits, so the integer of a signed bit-vector `x` of
`w` bits is `(ite (bvslt x #b0…0) (- (bv2nat x) 2^w) (bv2nat x))`, with `z` the zero of `w` bits. -/
def signedToIntOf (x : Sexp) (z : String) : Sexp → Sexp → Bool
  | .expr [.atom "-", .expr [.atom "bv2nat", x1], .atom p], .expr [.atom "bv2nat", x2] =>
    let w := z.length - 2
    0 < w && z == binOf w 0 && sexpEq x1 x && sexpEq x2 x && numeral p == some (2 ^ w)
  | _, _ => false

/-- The width of the bit-vectors of a sort. -/
def sortWidth : Sexp → Option Int
  | .expr [.atom "_", .atom "BitVec", .atom w] =>
    if !w.isEmpty && w.all Char.isDigit then some w.toNat! else none
  | .expr (.atom "!" :: s :: _) => sortWidth s
  | _ => none

/-- Whether `l` is the literal of `v` at the width `w`, signed where `sg`, as Inox prints it. -/
def bvLitOf (sg : Bool) (w : Nat) (v : Int) : Sexp → Bool
  | .atom a => sg && a == binOf w v
  | .expr [.atom "!", .atom a, .atom ":unsigned"] => !sg && a == binOf w v
  | _ => false

/-- The width, the signedness and the rounding mode of a conversion of the floating-point number
`x` to a bit-vector, of which `b` is the term, as Inox prints it:
SMT-LIB leaves the conversion of NaN, of infinities and of the numbers out of range unspecified,
so Inox prints them as its semantics has them, NaN as `0` and the others saturated, around the
conversion of SMT-LIB. -/
def fpToBVOf (x : Sexp) : Sexp → Option (Int × Bool × Sexp)
  | .expr [.atom "ite", .expr [.atom "fp.isNaN", x1], z,
      .expr [.atom "ite", .expr [.atom "fp.geq", r1,
          .expr [.expr [.atom "_", .atom "to_fp", .atom ne1, .atom ns1], .atom "roundTowardPositive",
            hiB]], hiV,
        .expr [.atom "ite", .expr [.atom "fp.lt", r2,
            .expr [.expr [.atom "_", .atom "to_fp", .atom ne2, .atom ns2],
              .atom "roundTowardNegative", loB]], loV,
          .expr [.expr [.atom "_", .atom op, .atom ws], m, x2]]]] =>
    match numeral ws with
    | some w =>
      let sg := op == "fp.to_sbv"
      let wn := w.toNat
      let lo : Int := if sg then -(2 ^ (wn - 1) : Int) else 0
      let hi : Int := if sg then (2 ^ (wn - 1) : Int) else 2 ^ wn
      let r := Sexp.expr [.atom "fp.roundToIntegral", m, x]
      if (op == "fp.to_sbv" || op == "fp.to_ubv") && 0 < w && sexpEq x1 x && sexpEq x2 x &&
          sexpEq r1 r && sexpEq r2 r && ne1 == ne2 && ns1 == ns2 && bvLitOf sg wn 0 z &&
          bvLitOf sg wn (hi - 1) hiV &&
          bvLitOf sg wn lo loV && bvLitOf true (wn + 2) hi hiB && bvLitOf true (wn + 2) lo loB then
        some (w, sg, m)
      else none
    | none => none
  | _ => none

/-- The width of the bit-vectors that a term of the input is, where the term tells it: the
sort of a variable, the digits of a literal, and the operations on bit-vectors. -/
def widthOf (c : Ctx) : Nat → Sexp → Option Int
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if a.startsWith "#b" then some (a.length - 2)
      else if a.startsWith "#x" then some (4 * (a.length - 2))
      else (c.table.sorts.lookup a).bind sortWidth
    | .expr [.atom "!", e, .atom ":signed"] | .expr [.atom "!", e, .atom ":unsigned"] =>
      widthOf c n e
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], _] => (numeral i).map (· + 1)
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], _] => numeral w
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] => do
      pure ((← numeral k) + (← widthOf c n e))
    | .expr [.atom "ite", _, a, _] => widthOf c n a
    | .expr (.atom op :: a :: _) => if bvSameWidth.contains op then widthOf c n a else none
    | _ => none

/-- The later keys that the condition `i` of the union of the pair of the key `k` compares `k` with:
`(= k' k)`, or `(or (= k₁ k) … (= kₙ k))` of two or more. -/
def bagCompares (k : Sexp) : Sexp → Option (List Sexp)
  | .expr [.atom "=", a, b] => if sexpEq b k then some [a] else none
  | .expr (.atom "or" :: cs@(_ :: _ :: _)) =>
    cs.mapM fun
      | .expr [.atom "=", a, b] => if sexpEq b k then some a else none
      | _ => none
  | _ => none

/-- The sort of the empty bag that the unions `s` start from, and their pairs in order, each with
the later keys that its key is compared with. -/
def bagSteps : Sexp → Option (Sexp × List (List Sexp × Sexp × Sexp))
  | .expr [.atom "as", .atom "bag.empty", t] => some (t, [])
  | .expr [.atom "bag.union", b, .expr [.atom "bag.singleton", k, v]] => do
    let (t, ps) ← bagSteps b
    pure (t, ps ++ [([], k, v)])
  | .expr [.atom "ite", i, b, .expr [.atom "bag.union", b', .expr [.atom "bag.singleton", k, v]]] =>
    if sexpEq b b' then do
      let ss ← bagCompares k i
      let (t, ps) ← bagSteps b
      pure (t, ps ++ [(ss, k, v)])
    else none
  | _ => none

/-- Whether an atom is a literal of a type of literals that Inox's `bagUnions` tells apart: a
numeral, a Boolean, the unit, a bit-vector or a string. -/
def litAtom (a : String) : Bool :=
  (!a.isEmpty && a.all Char.isDigit) || a == "true" || a == "false" || a == "tuple.unit" ||
    a.startsWith "#b" || (strChars a).isSome

/-- Whether `s` is a literal that Inox's `bagUnions` tells apart from the other literals (`litAtom`,
a negated numeral, an unsigned bit-vector or a character). -/
def bagLitS : Sexp → Bool
  | .atom a => litAtom a
  | .expr [.atom "-", .atom a] => !a.isEmpty && a.all Char.isDigit
  | .expr [.atom "!", .atom a, .atom ":unsigned"] => a.startsWith "#b"
  | .expr [.atom "!", .atom _, .atom ":char"] => true
  | _ => false

/-- Whether the pairs of the unions are each compared with each later key that isn't a literal
other than their own literal key, and with later keys only. -/
def bagStepsOk : List (List Sexp × Sexp × Sexp) → Bool
  | [] => true
  | (ss, k, _) :: ps =>
    let later := ps.map (·.2.1)
    ss.all (fun s => later.any (sexpEq s)) &&
      later.all (fun k' => ss.any (sexpEq k') || (bagLitS k' && bagLitS k && !sexpEq k' k)) &&
      bagStepsOk ps

/-- The pairs of the unions that `s` is, with the sort of their empty bag, when they are the unions
of two or more pairs that the reader reads back as a bag (`bagStepsOk`). -/
def bagChain (s : Sexp) : Option (Sexp × List (Sexp × Sexp)) :=
  match bagSteps s with
  | some (t, ps@(_ :: _ :: _)) => if bagStepsOk ps then some (t, ps.map (·.2)) else none
  | _ => none

/-- The bag of the pairs of the unions `s` (`bagChain`), whose element type, keys and values `ty`
and `rd` read. -/
def readBagPure (ty : Sexp → Option Ty) (rd : Sexp → Option Expr) (s : Sexp) : Option Expr :=
  (bagChain s).bind fun (t, ps) => do
    let qs ← ps.mapM fun (k, v) => do pure (ExprPair.ExprPair (← rd k) (← rd v))
    pure (.FiniteBag qs (← ty t))

/-- The predicate of a refinement: one of `PureExpr`, or with equalities, connectives, lets,
assumptions, errors, calls, constructions, applications and selections, as the refinements of parameters
have, or of the literals and the operations of the scalar types, sets, bags and maps. `ty` reads the
types that it mentions. -/
def readPure (c : Ctx) (ty : Sexp → Option Ty) : Nat → Sexp → Option Expr
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then some (.IntegerLiteral a.toNat!)
      else if a == "true" then some (.BooleanLiteral true)
      else if a == "false" then some (.BooleanLiteral false)
      -- the variables of the input, and those of the refinements of the types of typing symbols,
      -- which their names name by their depth (`Inox.alphaType`)
      else if c.table.kind a == "uninterpreted" then some (.UninterpretedCall (c.table.id a) [] [])
      else if c.table.kind a == "function" then some (.FunctionInvocation (c.table.id a) [] [])
      else if c.table.kind a == "constructor" then some (.ADT (c.table.id a) [] [])
      else if let some cs := strChars a then some (.StringLiteral cs)
      else if a.contains '!' || a.startsWith "_r" then some (.Variable a)
      else readScalar (readPure c ty n) s
    | .expr [.atom "not", a] => do pure (.Not (← readPure c ty n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readPure c ty n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readPure c ty n a) (← readPure c ty n b))
    | .expr (.atom "+" :: a :: b :: d :: es) => do
      pure (.Plus (← readPure c ty n a) (← readPure c ty n (.expr (.atom "+" :: b :: d :: es))))
    | .expr (.atom "*" :: a :: b :: d :: es) => do
      pure (.Times (← readPure c ty n a) (← readPure c ty n (.expr (.atom "*" :: b :: d :: es))))
    | .expr (.atom "bvadd" :: a :: b :: d :: es) => do
      pure (.Plus (← readPure c ty n a) (← readPure c ty n (.expr (.atom "bvadd" :: b :: d :: es))))
    | .expr (.atom "bvmul" :: a :: b :: d :: es) => do
      pure (.Times (← readPure c ty n a) (← readPure c ty n (.expr (.atom "bvmul" :: b :: d :: es))))
    | .expr [.atom "ite", .expr [.atom "bvslt", x, .atom z], b, d] =>
      if signedToIntOf x z b d then do pure (.BVToInt (← readPure c ty n x))
      else do
        pure (.IfExpr (← readPure c ty n (.expr [.atom "bvslt", x, .atom z]))
          (← readPure c ty n b) (← readPure c ty n d))
    | e@(.expr [.atom "ite", .expr [.atom "fp.isNaN", x], b, d]) =>
      match fpToBVOf x e with
      | some (w, sg, m) => do pure (.FPToBV w sg (← readPure c ty n m) (← readPure c ty n x))
      | none => do
        pure (.IfExpr (← readPure c ty n (.expr [.atom "fp.isNaN", x]))
          (← readPure c ty n b) (← readPure c ty n d))
    | e@(.expr [.atom "ite", a, b, d]) =>
      (readBagPure ty (readPure c ty n) e).orElse fun _ => do
        pure (.IfExpr (← readPure c ty n a) (← readPure c ty n b) (← readPure c ty n d))
    | .expr [.atom "let", .expr [.expr [.atom x, a]], b] =>
      match fpToBVOf (.atom x) b with
      | some (w, sg, m) => do pure (.FPToBV w sg (← readPure c ty n m) (← readPure c ty n a))
      | none => do pure (.Let x (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "let", .expr (bs@(_ :: _)), b] => do
      let ps ← bs.mapM fun
        | .expr [.atom x, a] => some (x, a)
        | _ => none
      -- SMT-LIB `let` binds in parallel; nesting `Let` matches it when no later value mentions
      -- an earlier bound name
      if ps.zipIdx.any fun ((x, _), i) =>
          (ps.drop (i + 1)).any fun (_, a) => sexpMentions x a then
        none
      else
        ps.foldrM (fun (x, a) acc => do pure (.Let x (← readPure c ty n a) acc)) (← readPure c ty n b)
    | .expr [.atom "fp.fma", m, a, b, d] => do
      pure (.FPFMA (← readPure c ty n m) (← readPure c ty n a) (← readPure c ty n b)
        (← readPure c ty n d))
    | .expr [.atom "bv2nat", a] =>
      if signedOf c 100 a == some true then none else do pure (.BVToInt (← readPure c ty n a))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom ">=", a, b] => do pure (.GreaterEquals (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "=", a, b] => do pure (.Equals (← readPure c ty n a) (← readPure c ty n b))
    | .expr (.atom "and" :: as) => do pure (.And (← as.mapM (readPure c ty n)))
    | .expr (.atom "or" :: as) => do pure (.Or (← as.mapM (readPure c ty n)))
    | .expr [.atom "=>", a, b] => do pure (.Implies (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "assume", a, b] => do pure (.Assume (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "error", _, _] => some .Error
    | .expr [.atom "as", .atom "emptyset", t] => do pure (.FiniteSet [] (← ty t))
    | .expr [.atom "as", .atom "bag.empty", t] => do pure (.FiniteBag [] (← ty t))
    | .expr [.atom "bag.singleton", e, k] => do
      let t ← c.elem
      pure (.FiniteBag [.ExprPair (← readPure c ty n e) (← readPure c ty n k)] t)
    | .expr [.atom "bag.singletonOf", t, e, k] => do
      pure (.FiniteBag [.ExprPair (← readPure c ty n e) (← readPure c ty n k)] (← ty t))
    | .expr [.atom "as", .atom k, .expr (.atom t :: ts)] =>
      if c.table.kind k == "constructor" then do
        pure (.ADT (c.table.id k) (← ts.mapM ty) [])
      else if c.table.kind k == "function" then do
        pure (.FunctionInvocation (c.table.id k) (← (Sexp.atom t :: ts).mapM ty) [])
      else if c.table.kind k == "uninterpreted" then
        if c.table.unkeyed.contains k then some (.UninterpretedCall (c.table.id k) [] [])
        else do pure (.UninterpretedCall (c.table.id k) (← (Sexp.atom t :: ts).mapM ty) [])
      else none
    | .expr [.atom "as", .atom k, _] =>
      if c.table.kind k == "uninterpreted" && c.table.unkeyed.contains k then
        some (.UninterpretedCall (c.table.id k) [] [])
      else none
    | e@(.expr [.atom "bag.union", _, _]) =>
      (readBagPure ty (readPure c ty n) e).orElse fun _ => readScalar (readPure c ty n) e
    | .expr (.atom f :: args@(_ :: _)) =>
      if c.table.kind f == "function" then do
        pure (.FunctionInvocation (c.table.id f) [] (← args.mapM (readPure c ty n)))
      else if c.table.kind f == "uninterpreted" then do
        pure (.UninterpretedCall (c.table.id f) [] (← args.mapM (readPure c ty n)))
      else if c.table.kind f == "selector" then
        match c.table.rows.lookup f, args with
        -- a selector of the lowering of tuples, described by the tuple type and its index, as
        -- the meanings of the symbols of a template that a type mentions are lowered
        | some (_, [d, i]), [e] =>
          if d.startsWith "(" && !i.isEmpty && i.all Char.isDigit then do
            pure (.TupleSelect (← readPure c ty n e) (i.toNat! + 1))
          else do pure (.ADTSelector (← readPure c ty n e) (c.table.field f))
        | _, [e] => do pure (.ADTSelector (← readPure c ty n e) (c.table.field f))
        | _, _ => none
      else if c.table.kind f == "constructor" then do
        pure (.ADT (c.table.id f) [] (← args.mapM (readPure c ty n)))
      else if let ("insert", a :: e :: e' :: es) := (f, args) then do
        (e' :: es).foldlM (fun acc x => do pure (.SetAdd acc (← readPure c ty n x)))
          (.SetAdd (← readPure c ty n a) (← readPure c ty n e))
      else readScalar (readPure c ty n) s
    | .expr [.expr [.atom "as", .atom "const", .expr [.atom "Array", k, v]], d] => do
      pure (.FiniteMap [] (← readPure c ty n d) (← ty k) (← ty v))
    | .expr (.expr [.atom "as", .atom "tuple", _] :: args) => do
      pure (.Tuple (← args.mapM (readPure c ty n)))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readPure c ty n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readPure c ty n e) (c.table.id k))
    | .expr [.expr [.atom "as", .atom k, T], e] =>
      if c.table.kind k == "selector" then do
        pure (.ADTSelector (← readPure c ty n e) (c.table.field k))
      else if k == "@" then do pure (.Application (← readPure c ty n e) [])
      else if c.table.kind k == "uninterpreted" && c.table.unkeyed.contains k then do
        pure (.UninterpretedCall (c.table.id k) [] [← readPure c ty n e])
      else if let .expr ts := T then
        if c.table.kind k == "constructor" then do
          pure (.ADT (c.table.id k) (← (ts.drop 1).mapM ty) [← readPure c ty n e])
        else if c.table.kind k == "function" then do
          pure (.FunctionInvocation (c.table.id k) (← ts.mapM ty) [← readPure c ty n e])
        else if c.table.kind k == "uninterpreted" then do
          pure (.UninterpretedCall (c.table.id k) (← ts.mapM ty) [← readPure c ty n e])
        else none
      else none
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readPure c ty n f) (← args.mapM (readPure c ty n)))
    | .expr (.expr [.atom "as", .atom k, .expr ts] :: args) =>
      if c.table.kind k == "constructor" then do
        pure (.ADT (c.table.id k) (← (ts.drop 1).mapM ty) (← args.mapM (readPure c ty n)))
      else if c.table.kind k == "function" then do
        pure (.FunctionInvocation (c.table.id k) (← ts.mapM ty) (← args.mapM (readPure c ty n)))
      else if c.table.kind k == "uninterpreted" then
        if c.table.unkeyed.contains k then do
          pure (.UninterpretedCall (c.table.id k) [] (← args.mapM (readPure c ty n)))
        else do
          pure (.UninterpretedCall (c.table.id k) (← ts.mapM ty) (← args.mapM (readPure c ty n)))
      else none
    | .expr (.expr [.atom "as", .atom k, _] :: args) =>
      if c.table.kind k == "uninterpreted" && c.table.unkeyed.contains k then do
        pure (.UninterpretedCall (c.table.id k) [] (← args.mapM (readPure c ty n)))
      else none
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readPure c ty n e) (i.toNat! + 1))
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], m, a]
    | .expr [.expr [.atom "_", .atom "to_fp_unsigned", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readPure c ty n m) (← readPure c ty n a))
      | _, _ => none
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPFromBinary e s (← readPure c ty n a))
      | _, _ => none
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], a] =>
      match numeral w with
      | some w => do pure (.IntToBV w true (← readPure c ty n a))
      | none => none
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], e] =>
      match numeral i with
      | some i => do pure (.BVNarrowingCast (← readPure c ty n e) (i + 1))
      | none => none
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] =>
      match numeral k, widthOf c 100 e with
      | some k, some w => do pure (.BVWideningCast (← readPure c ty n e) (k + w))
      | _, _ => none
    | _ => none

/-- The predicate of a refinement: that of `readPure`, or what `c` reads it as. -/
def readPred (c : Ctx) (ty : Sexp → Option Ty) (p : Sexp) : Option Expr :=
  (readPure c ty 100 p).orElse fun _ => c.pred p

/-- No component of a tuple sort before the last is only named, and no later one mentions its name:
the names are those of the refinements of the components, on their own. -/
def ownRefinements (xs : List Sexp) : Bool :=
  !xs.dropLast.zipIdx.any fun
    | (.expr [.atom "!", _, .atom ":var", .atom _], _) => true
    | (.expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _], i) =>
      (xs.drop (i + 1)).any (sexpMentions y)
    | _ => false

mutual
/-- The type that a sort reads as, of integers, booleans, the type parameters `B` and those in scope,
sorts and refinements, where it is one of these. -/
def readSortTy (c : Ctx) (B : List String) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom "Int" => some .IntegerType
    | .atom "Bool" => some .BooleanType
    | .atom "Real" => some .RealType
    | .atom "String" => some .StringType
    | .atom "Char" => some .CharType
    | .atom "UnitTuple" => some .UnitType
    | .expr [.atom "_", .atom "BitVec", .atom w] =>
      if !w.isEmpty && w.all Char.isDigit then some (.BVType true w.toNat!) else none
    | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", .atom w], .atom ":unsigned"] =>
      if !w.isEmpty && w.all Char.isDigit then some (.BVType false w.toNat!) else none
    | .atom a =>
      if let some t := fpSortTy (.atom a) then some t else
      if B.contains a || c.params.contains a then some (.TypeParameter a)
      else if c.table.kind a == "sort" then some (.ADTType (c.table.id a) [])
      else if c.table.kind a == "usort" then some (.TypeParameter a)
      else none
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readSortTy c B n base) (← readPred c (readSortTy c B n) p))
    | .expr [.atom "_", .atom "FloatingPoint", e, s] =>
      fpSortTy (.expr [.atom "_", .atom "FloatingPoint", e, s])
    | .expr [.atom "Array", k, v] => do
      pure (.MapType (← readSortTy c B n k) (← readSortTy c B n v))
    | .expr [.atom "Set", a] => do pure (.SetType (← readSortTy c B n a))
    | .expr [.atom "Bag", a] => do pure (.BagType (← readElemTy c B n a))
    | .expr (.atom "Tuple" :: xs) => do
      -- a component that is named may be refined, and the components after it may depend on it
      let cs ← xs.mapM fun
        | .expr [.atom "!", base, .atom ":var", .atom y] => do
          pure (some y, ← readSortTy c B n base)
        | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
          pure (some y, .RefinementType y (← readSortTy c B n base) (← readPred c (readSortTy c B n) p))
        | s => do pure (none, ← readSortTy c B n s)
      match cs.reverse with
      | (_, U) :: rest =>
        -- as Inox reads it, the tuple is dependent where a component before the last is named
        if rest.all (·.1.isNone) then pure (.TupleType (cs.map (·.2)))
        else do
          let ps ← rest.reverse.mapM fun
            | (some y, T) => some (Param.Param y T)
            | (none, _) => none
          pure (.SigmaType ps U)
      | [] => pure (.TupleType [])
    | .expr (.atom "->" :: xs) =>
      -- a function sort with a parameter that is only named, or whose name a later sort mentions,
      -- is dependent: its parameters are all named, and the sorts after one may depend on it
      let named := fun (i : Nat) (p : Sexp) => match p with
        | .expr [.atom "!", _, .atom ":var", .atom _] => true
        | .expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _] =>
          (xs.drop (i + 1)).any (sexpMentions y)
        | _ => false
      if xs.dropLast.zipIdx.any (fun (p, i) => named i p)
      then do
        let ps ← xs.dropLast.mapM fun
          | .expr [.atom "!", base, .atom ":var", .atom y] => do
            pure (Param.Param y (← readSortTy c B n base))
          | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
            pure (Param.Param y (.RefinementType y (← readSortTy c B n base) (← readPred c (readSortTy c B n) p)))
          | _ => none
        pure (.PiType ps (← readSortTy c B n (← xs.getLast?)))
      else do
        let Ts ← xs.mapM (readSortTy c B n)
        match Ts.reverse with
        | U :: rest => pure (.FunctionType rest.reverse U)
        | [] => none
    | .expr (.atom a :: args) =>
      if c.table.kind a == "sort" then do
        -- the encoder's sorts of bags and of their trees have the sort of the elements
        let arg := if ["Bag", "BagTree"].contains (c.table.id a |>.takeWhile (· != '$')).toString
          then readElemTy c B n else readSortTy c B n
        pure (.ADTType (c.table.id a) (← args.mapM arg))
      else none
    | _ => none

/-- The type that a sort of the elements of bags reads as. Inox prints a tuple of refined types and a
dependent tuple alike, which have the same values: where no component depends on another, it is read as
the former, which `Inox.Encoded.Refines` relates to the type of the elements. -/
def readElemTy (c : Ctx) (B : List String) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .expr (.atom "Tuple" :: xs) =>
      if ownRefinements xs then do pure (.TupleType (← xs.mapM (readElemTy c B n)))
      else readSortTy c B n s
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readElemTy c B n base) (← readPred c (readSortTy c B n) p))
    | s => readSortTy c B n s
end

/-- The type that a type argument of a call reads as: a sort, or as `readTy` reads a symbol that isn't
one, or none for a compound sort that `readSortTy` doesn't read, such as one with a type parameter
that isn't in scope or a refinement whose predicate it doesn't read. -/
def tyOf (c : Ctx) (s : Sexp) : Option Ty :=
  match s with
  | .atom _ => some ((readSortTy c [] 100 s).getD (readTy s))
  | _ => readSortTy c [] 100 s

/-- The type that a sort reads as without its refinements. -/
def erasedTy (c : Ctx) (s : Sexp) : Option Ty := (readSortTy c [] 100 (eraseSort s)).map erase

/-- The type parameters in the sorts `s`, without refinements, that the table doesn't have. -/
partial def openAtoms (t : Table) : Sexp → List String
  | .atom a => if a.contains '!' && t.kind a == "" then [a] else []
  | .expr xs => xs.foldl (fun l x => (openAtoms t x).foldl (fun l a => l.insert a) l) []

/-- The type of a parameter of a lambda or of a quantifier. -/
def paramTyOf (c : Ctx) (sort : Sexp) : Option Ty :=
  (readSortTy c [] 100 sort).orElse fun _ =>
    readSortTy { c with params := c.params ++ openAtoms c.table (eraseSort sort) } [] 100 sort

/-- `tyOf`, refusing the input where it reads no type. -/
def tyRead (c : Ctx) (s : Sexp) : Except String Ty :=
  match tyOf c s with
  | some t => .ok t
  | none => .error s!"the sort {String.ofList (s.serialize.toList.take 60)}"

/-- The application of the symbol `k` of the table to `args`, which `rd` reads: the call of a
function or of an uninterpreted function, a construction or a selection. -/
def readCall (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (args : List Sexp) :
    Except String Expr :=
  if c.table.kind k == "function" then do
    pure (.FunctionInvocation (c.table.id k) [] (← args.mapM rd))
  else if c.table.kind k == "uninterpreted" then do
    pure (.UninterpretedCall (c.table.id k) [] (← args.mapM rd))
  else if c.table.kind k == "constructor" then do
    pure (.ADT (c.table.id k) [] (← args.mapM rd))
  else if c.table.kind k == "selector" then do
    match ← args.mapM rd with
    | [e] => pure (.ADTSelector e (c.table.field k))
    | _ => .error k
  else .error k

/-- The symbol `k` of the table under the sorts `ts` that pick its symbol of the script, applied
to `args`, which `rd` reads: `((as k ts) args)`. -/
def readKeyed (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (ts args : List Sexp) :
    Except String Expr := do
  let args ← args.mapM rd
  match c.table.kind k, args with
  | "constructor", _ => do pure (.ADT (c.table.id k) (← (ts.drop 1).mapM (tyRead c)) args)
  | "selector", [e] => pure (.ADTSelector e (c.table.field k))
  | "function", _ => do pure (.FunctionInvocation (c.table.id k) (← ts.mapM (tyRead c)) args)
  | "uninterpreted", _ =>
    -- without type arguments, the sort is that of the result (`Table.unkeyed`)
    if c.table.unkeyed.contains k then pure (.UninterpretedCall (c.table.id k) [] args)
    else do pure (.UninterpretedCall (c.table.id k) (← ts.mapM (tyRead c)) args)
  | kind, _ => .error (kind ++ " " ++ k)

/-- The symbol `k` of the table under the sorts `t :: ts`, applied to nothing: `(as k (t ts))`,
whose first sort may be any, of a constructor the sort of its datatype, and of a function the
first of its type arguments. -/
def readKeyed0 (c : Ctx) (k : String) (t : Sexp) (ts : List Sexp) : Except String Expr :=
  if c.table.kind k == "constructor" then do pure (.ADT (c.table.id k) (← ts.mapM (tyRead c)) [])
  else if c.table.kind k == "function" then do
    pure (.FunctionInvocation (c.table.id k) (← (t :: ts).mapM (tyRead c)) [])
  else if c.table.kind k == "uninterpreted" then
    if c.table.unkeyed.contains k then pure (.UninterpretedCall (c.table.id k) [] [])
    else do pure (.UninterpretedCall (c.table.id k) (← (t :: ts).mapM (tyRead c)) [])
  else .error (c.table.kind k ++ " " ++ k)

/-- Whether an atom may be a symbol of the table: Inox names its symbols `name!n`, while no
keyword that the reader reads has a `!`, but `!` itself, the head of annotations. -/
def isSym (k : String) : Bool := k.toList.contains '!' && k != "!"

/-- The application of a symbol of the table that `s` is, read as `readExpr` reads it, where `rd`
reads the arguments: before the keywords, which aren't symbols (`isSym`). -/
def readSym (c : Ctx) (rd : Sexp → Except String Expr) : Sexp → Option (Except String Expr)
  | .expr [.atom "as", .atom k, .expr (t :: ts)] =>
    if isSym k then some (readKeyed0 c k t ts) else none
  | .expr (.expr [.atom "as", .atom k, .expr ts] :: args) =>
    if isSym k then some (readKeyed c rd k ts args) else none
  -- an uninterpreted function without type arguments under the sort of its result, which is
  -- that of a type parameter (`Table.unkeyed`)
  | .expr [.atom "as", .atom k, _] =>
    if isSym k && c.table.unkeyed.contains k then some (readKeyed0 c k (.atom "") []) else none
  | .expr (.expr [.atom "as", .atom k, _] :: args) =>
    if isSym k && c.table.unkeyed.contains k then some (readKeyed c rd k [] args) else none
  | .expr (.atom k :: args) => if isSym k then some (readCall c rd k args) else none
  | _ => none

/-- The bag of the pairs of the unions `s` (`bagChain`), whose keys and values `rd` reads. -/
def readBag (c : Ctx) (rd : Sexp → Except String Expr) (s : Sexp) : Option (Except String Expr) :=
  (bagChain s).map fun (t, ps) => do
    let qs ← ps.mapM fun (k, v) => do pure (ExprPair.ExprPair (← rd k) (← rd v))
    pure (.FiniteBag qs (← tyRead c t))

/-- `(ite i a b)`, the whole of which is `e`, where `rd` reads its parts: a conditional, or the
conversion of a floating-point number to a bit-vector, which repeats the number (`fpToBVOf`), or
the integer of a signed bit-vector, which SMT-LIB's `bv2nat` reads as unsigned (`signedToIntOf`). -/
def readIte (rd : Sexp → Except String Expr) (e i a b : Sexp) : Except String Expr :=
  match i with
  | .expr [.atom "fp.isNaN", x] =>
    match fpToBVOf x e with
    | some (w, sg, m) => do pure (.FPToBV w sg (← rd m) (← rd x))
    | none => do pure (mkIte (← rd i) (← rd a) (← rd b))
  | .expr [.atom "bvslt", x, .atom z] =>
    if signedToIntOf x z a b then do pure (.BVToInt (← rd x))
    else do pure (mkIte (← rd i) (← rd a) (← rd b))
  | _ => do pure (mkIte (← rd i) (← rd a) (← rd b))

/-- The fraction that `(/ a b)` writes, where `a` and `b` are numerals, the first possibly negated. -/
def fracOf (a b : Sexp) : Option (Int × Int) :=
  match a, b with
  | .expr [.atom "-", .atom a], .atom b =>
    if !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit then
      some (-(a.toNat! : Int), b.toNat!)
    else none
  | .atom a, .atom b =>
    if !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit then
      some (a.toNat!, b.toNat!)
    else none
  | _, _ => none

/-- `(/ a b)`, where `rd` reads its operands: a fraction of numerals, or a division. -/
def readDivision (rd : Sexp → Except String Expr) (a b : Sexp) : Except String Expr :=
  match fracOf a b with
  | some (p, q) => pure (.FractionLiteral p q)
  | none => do pure (.Division (← rd a) (← rd b))

/-- `(! e kw)`, where `rd` reads `e`: a character literal, or a conversion between unsigned and
signed bit-vectors, and otherwise what `readCall` makes of it. -/
def readAnnotated (c : Ctx) (rd : Sexp → Except String Expr) (e : Sexp) (kw : String) :
    Except String Expr :=
  match e, kw with
  | .atom a, ":char" =>
    if a.startsWith "#x" && a.length == 6 then .ok (.CharLiteral (hexValue (a.toList.drop 2)))
    else .error "a character"
  | e, ":unsigned" => do pure (.BVSignedToUnsigned (← rd e))
  | e, ":signed" => do pure (.BVUnsignedToSigned (← rd e))
  | e, kw => readCall c rd "!" [e, .atom kw]

/-- The expression that `s` reads as, or what it has that isn't read. A sum or a product of more
than two operands, which the printer and the lowering make of nested ones, is read nested to the
right, which is the same where they are integers. -/
def readExpr (c : Ctx) : Nat → Sexp → Except String Expr
  | 0, _ => .error "a term too deep"
  | n + 1, s =>
    -- the applications of the symbols of the table, which are read before the keywords as no
    -- keyword is a symbol (`isSym`)
    match readSym c (readExpr c n) s with
    | some r => r
    | none =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then .ok (.IntegerLiteral a.toNat!)
      else if a == "true" then .ok (.BooleanLiteral true)
      else if a == "false" then .ok (.BooleanLiteral false)
      -- the value of the unit type, which the certificate writes `tuple.unit`
      else if a == "tuple.unit" then .ok .UnitLiteral
      else if let some cs := strChars a then .ok (.StringLiteral cs)
      else if a.startsWith "#b" then
        let bits := a.toList.drop 2
        .ok (.BVLiteral true bits.length
          (bits.foldl (fun n b => 2 * n + if b == '1' then 1 else 0) 0))
      else if let some rm := roundingMode a then .ok rm
      else if a.startsWith "#x" then
        let ds := a.toList.drop 2
        .ok (.BVLiteral true (4 * ds.length) (hexValue ds))
      else if c.table.kind a == "uninterpreted" then .ok (.UninterpretedCall (c.table.id a) [] [])
      else if c.table.kind a == "function" then .ok (.FunctionInvocation (c.table.id a) [] [])
      else if c.table.kind a == "constructor" then .ok (.ADT (c.table.id a) [] [])
      else if a.contains '!' then .ok (.Variable a)
      else .error a
    | .expr [.atom "not", a] => do pure (mkNot (← readExpr c n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readExpr c n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvadd", a, b] => do pure (.Plus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "str.++", a, b] => do
      pure (.StringConcat (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "str.len", a] => do pure (.StringLength (← readExpr c n a))
    | .expr [.atom "str.substr", a, b, d] => do
      pure (.SubString (← readExpr c n a) (← readExpr c n b) (← readExpr c n d))
    | .expr (.atom "+" :: a :: b :: d :: es) => do
      pure (.Plus (← readExpr c n a) (← readExpr c n (.expr (.atom "+" :: b :: d :: es))))
    | .expr (.atom "*" :: a :: b :: d :: es) => do
      pure (.Times (← readExpr c n a) (← readExpr c n (.expr (.atom "*" :: b :: d :: es))))
    -- a sum or a product of bit-vectors of more than two operands, which the printer makes of
    -- nested ones, read nested to the right, which is the same as SMT-LIB's to the left
    | .expr (.atom "bvadd" :: a :: b :: d :: es) => do
      pure (.Plus (← readExpr c n a) (← readExpr c n (.expr (.atom "bvadd" :: b :: d :: es))))
    | .expr (.atom "bvmul" :: a :: b :: d :: es) => do
      pure (.Times (← readExpr c n a) (← readExpr c n (.expr (.atom "bvmul" :: b :: d :: es))))
    | .expr [.atom "div", a, b] => do pure (.Division (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "mod", a, b] => do pure (.Modulo (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom ">=", a, b] => do
      pure (.GreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "=", a, b] => do pure (mkEquals (← readExpr c n a) (← readExpr c n b))
    | .expr (.atom "and" :: as) => do pure (mkAnd (← as.mapM (readExpr c n)))
    | .expr (.atom "or" :: as) => do pure (mkOr (← as.mapM (readExpr c n)))
    | .expr [.atom "=>", a, b] => do pure (mkImplies (← readExpr c n a) (← readExpr c n b))
    | e@(.expr [.atom "ite", i, a, b]) =>
      match readBag c (readExpr c n) e with
      | some r => r
      | none => readIte (readExpr c n) e i a b
    | .expr [.atom "let", .expr [.expr [.atom x, a]], b] =>
      -- as Inox printed the conversion before it repeated the number
      match fpToBVOf (.atom x) b with
      | some (w, sg, m) => do pure (.FPToBV w sg (← readExpr c n m) (← readExpr c n a))
      | none => do pure (.Let x (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "let", .expr (bs@(_ :: _)), b] => do
      let ps ← bs.mapM fun
        | .expr [.atom x, a] => .ok (x, a)
        | _ => .error "a let binding"
      -- SMT-LIB `let` binds in parallel; nesting `Let` matches it when no later value mentions
      -- an earlier bound name
      if ps.zipIdx.any fun ((x, _), i) =>
          (ps.drop (i + 1)).any fun (_, a) => sexpMentions x a then
        .error "a parallel let binding"
      else
        ps.foldrM (fun (x, a) acc => do pure (.Let x (← readExpr c n a) acc)) (← readExpr c n b)
    | .expr [.atom "assume", p, b] => do pure (mkAssume (← readExpr c n p) (← readExpr c n b))
    | .expr [.atom "as", .atom "bag.empty", t] => do pure (.FiniteBag [] (← tyRead c t))
    -- a bag of one element, which Inox prints without its sort (`annotate`)
    | .expr [.atom "bag.singleton", e, k] => do
      match c.elem with
      | some t => pure (.FiniteBag [.ExprPair (← readExpr c n e) (← readExpr c n k)] t)
      | none => .error "a bag of one element of an unknown sort"
    | .expr [.atom "bag.singletonOf", t, e, k] => do
      pure (.FiniteBag [.ExprPair (← readExpr c n e) (← readExpr c n k)] (← tyRead c t))
    | .expr [.atom "as", .atom "emptyset", t] => do pure (.FiniteSet [] (← tyRead c t))
    | .expr [.atom "/", a, b] => readDivision (readExpr c n) a b
    | .expr [.atom "bvudiv", a, b] | .expr [.atom "bvsdiv", a, b] => do
      pure (.Division (← readExpr c n a) (← readExpr c n b))
    -- floating point: a literal of its sign, exponent and significand, whose integer is that of
    -- their bits in this order, with the hidden bit in the width of the significand
    | .expr [.atom "fp", .atom sg, .atom ex, .atom sig] =>
      match binLit sg, binLit ex, binLit sig with
      | some (1, b), some (e, x), some (m, y) =>
        pure (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
      | _, _, _ => .error "fp"
    | .expr [.atom "fp.eq", a, b] => do pure (.FPEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.lt", a, b] => do pure (.FPLessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.gt", a, b] => do
      pure (.FPGreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.leq", a, b] => do
      pure (.FPLessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.geq", a, b] => do
      pure (.FPGreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.isZero", a] => do pure (.FPIsZero (← readExpr c n a))
    | .expr [.atom "fp.isInfinite", a] => do pure (.FPIsInfinite (← readExpr c n a))
    | .expr [.atom "fp.isNaN", a] => do pure (.FPIsNaN (← readExpr c n a))
    | .expr [.atom "fp.isNegative", a] => do pure (.FPIsNegative (← readExpr c n a))
    | .expr [.atom "fp.isPositive", a] => do pure (.FPIsPositive (← readExpr c n a))
    | .expr [.atom "fp.isNormal", a] => do pure (.FPIsNormal (← readExpr c n a))
    | .expr [.atom "fp.isSubnormal", a] => do pure (.FPIsSubnormal (← readExpr c n a))
    | .expr [.atom "fp.add", m, a, b] => do
      pure (.FPAdd (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.sub", m, a, b] => do
      pure (.FPSub (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.mul", m, a, b] => do
      pure (.FPMul (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.div", m, a, b] => do
      pure (.FPDiv (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.fma", m, a, b, d] => do
      pure (.FPFMA (← readExpr c n m) (← readExpr c n a) (← readExpr c n b) (← readExpr c n d))
    | .expr [.atom "fp.neg", a] => do pure (.FPUMinus (← readExpr c n a))
    | .expr [.atom "fp.abs", a] => do pure (.FPAbs (← readExpr c n a))
    | .expr [.atom "fp.max", a, b] => do pure (.FPMax (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.min", a, b] => do pure (.FPMin (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.sqrt", m, a] => do pure (.Sqrt (← readExpr c n m) (← readExpr c n a))
    | .expr [.atom "fp.roundToIntegral", m, a] => do
      pure (.FPRound (← readExpr c n m) (← readExpr c n a))
    | .expr [.atom "fp.to_real", a] => do pure (.FPToReal (← readExpr c n a))
    -- a conversion from another format, or from a bit-vector, and the bits of a bit-vector
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c n m) (← readExpr c n a))
      | _, _ => .error "to_fp"
    | .expr [.expr [.atom "_", .atom "to_fp_unsigned", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c n m) (← readExpr c n a))
      | _, _ => .error "to_fp_unsigned"
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPFromBinary e s (← readExpr c n a))
      | _, _ => .error "to_fp"
    -- the operations on bit-vectors, of operands of the signedness of the operation, as Inox
    -- prints them
    | .expr [.atom "bvsub", a, b] => do pure (.Minus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvmul", a, b] => do pure (.Times (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvneg", a] => do pure (.UMinus (← readExpr c n a))
    | .expr [.atom "bvurem", a, b] | .expr [.atom "bvsrem", a, b] => do
      pure (.Remainder (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvsmod", a, b] => do pure (.Modulo (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvult", a, b] | .expr [.atom "bvslt", a, b] => do
      pure (.LessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvule", a, b] | .expr [.atom "bvsle", a, b] => do
      pure (.LessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvugt", a, b] | .expr [.atom "bvsgt", a, b] => do
      pure (.GreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvuge", a, b] | .expr [.atom "bvsge", a, b] => do
      pure (.GreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvnot", a] => do pure (.BVNot (← readExpr c n a))
    | .expr [.atom "bvand", a, b] => do pure (.BVAnd (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvor", a, b] => do pure (.BVOr (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvxor", a, b] => do pure (.BVXor (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvshl", a, b] => do
      pure (.BVShiftLeft (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvashr", a, b] => do
      pure (.BVAShiftRight (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvlshr", a, b] => do
      pure (.BVLShiftRight (← readExpr c n a) (← readExpr c n b))
    -- the conversions between bit-vectors and integers
    -- the integer of an unsigned bit-vector: that of a signed one is printed as the conditional
    -- above (`signedToIntOf`), and `bv2nat` of a signed one is the integer of its unsigned bits,
    -- which `BVToInt` isn't
    | .expr [.atom "bv2nat", a] =>
      if signedOf c 100 a == some true then .error "bv2nat of a signed bit-vector"
      else do pure (.BVToInt (← readExpr c n a))
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], a] =>
      match numeral w with
      | some w => do pure (.IntToBV w true (← readExpr c n a))
      | none => .error "int2bv"
    -- a narrowing, which Inox prints as the extraction of the low bits
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], e] =>
      match numeral i with
      | some i => do pure (.BVNarrowingCast (← readExpr c n e) (i + 1))
      | none => .error "extract"
    -- a widening, by the sign of a signed bit-vector and by zeros of an unsigned one, to the
    -- width of the operand and the extension
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] =>
      match numeral k, widthOf c 100 e with
      | some k, some w => do pure (.BVWideningCast (← readExpr c n e) (k + w))
      | _, _ => .error "an extension of a bit-vector of unknown width"
    | .expr [.atom "!", e, .atom kw] => readAnnotated c (readExpr c n) e kw
    | .expr [.expr [.atom "as", .atom "const", .expr [.atom "Array", k, v]], d] => do
      pure (.FiniteMap [] (← readExpr c n d) (← tyRead c k) (← tyRead c v))
    | .expr [.atom "select", m, k] => do pure (.MapApply (← readExpr c n m) (← readExpr c n k))
    | .expr [.atom "store", m, k, w] => do
      pure (.MapUpdated (← readExpr c n m) (← readExpr c n k) (← readExpr c n w))
    | .expr [.atom "insert", a, e] => do pure (.SetAdd (← readExpr c n a) (← readExpr c n e))
    | .expr (.atom "insert" :: a :: e :: e' :: es) => do
      (e' :: es).foldlM (fun acc x => do pure (.SetAdd acc (← readExpr c n x)))
        (.SetAdd (← readExpr c n a) (← readExpr c n e))
    | .expr [.atom "member", e, a] => do
      pure (.ElementOfSet (← readExpr c n e) (← readExpr c n a))
    | .expr [.atom "subset", a, b] => do pure (.SubsetOf (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "union", a, b] => do pure (.SetUnion (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "intersection", a, b] => do
      pure (.SetIntersection (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "setminus", a, b] => do
      pure (.SetDifference (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.insert", b, e] => do
      pure (.BagAdd (← readExpr c n b) (← readExpr c n e))
    | e@(.expr [.atom "bag.union", a, b]) =>
      match readBag c (readExpr c n) e with
      | some r => r
      | none => do pure (.BagUnion (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.difference", a, b] => do
      pure (.BagDifference (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.intersection", a, b] => do
      pure (.BagIntersection (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "map.merge", m, a, b] => do
      pure (.MapMerge (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.multiplicity", e, b] => do
      pure (.MultiplicityInBag (← readExpr c n e) (← readExpr c n b))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readExpr c n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readExpr c n e) (c.table.id k))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readExpr c n e) (i.toNat! + 1))
    | .expr (.expr [.atom "as", .atom "tuple", _] :: args) => do
      pure (.Tuple (← args.mapM (readExpr c n)))
    | .expr [.atom "lambda", .expr ps, b] => do
      let ps ← ps.mapM fun
        | .expr [.atom x, sort] =>
          -- a sort with refinements is read with them: without, the lambda would take more values
          match paramTyOf c sort with
          | some t => pure (Param.Param x t)
          | none => .error s!"the sort of the parameter {x}"
        | _ => .error "a parameter"
      pure (.Lambda ps (← readExpr c n b))
    | .expr [.atom "forall", .expr ps, b] | .expr [.atom "exists", .expr ps, b] => do
      let q := match s with
        | .expr (.atom q :: _) => q
        | _ => ""
      let ps ← ps.mapM fun
        | .expr [.atom x, sort] =>
          -- the values of a sort without its refinements aren't all those that the quantifier is of
          match paramTyOf { c with pred := fun p => (readExpr c n p).toOption } sort with
          | some t => pure (Param.Param x t)
          | none => .error s!"the sort of the parameter {x}"
        | _ => .error "a parameter"
      let b ← readExpr c n b
      -- an existential quantifier is the negation of the universal one of the negation
      pure (if q == "forall" then .Forall ps b else .PropNot (.Forall ps (mkNot b)))
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readExpr c n f) (← args.mapM (readExpr c n)))
    | .expr [.atom "as", .atom k, .expr (.atom t :: ts)] => readKeyed0 c k (.atom t) ts
    | .expr (.expr [.atom "as", .atom k, .expr ts] :: args) => readKeyed c (readExpr c n) k ts args
    | .expr [.atom "error", _, _] => pure .Error
    | .expr (.atom k :: args) => readCall c (readExpr c n) k args
    | .expr (.expr [.atom "as", .atom a, _] :: _) => .error a
    | .expr (.expr [.atom "as", .expr (.atom "_" :: .atom a :: _), _] :: _) => .error a
    | _ => .error s!"the term {String.ofList (s.serialize.toList.take 60)}"

/-- The types of the parameters of the quantifiers of a term, as `readExpr` reads them, in order. -/
partial def quantTysIn (c : Ctx) : Sexp → List (Option Ty)
  | .expr [.atom q, .expr ps, b] =>
    (if q == "forall" || q == "exists" then ps.filterMap fun
        | .expr [.atom _, sort] =>
          some (paramTyOf { c with pred := fun p => (readExpr c 1000 p).toOption } sort)
        | _ => none
      else quantTysIn c (.expr ps)) ++ quantTysIn c b
  | .expr xs => xs.flatMap (quantTysIn c)
  | .atom _ => []

/-! ## The definitions of the input -/

/-- The sections of a certificate of the given name. -/
def sectionOf (certificate : Sexp) (name : String) : List Sexp :=
  match certificate with
  | .expr sections => sections.flatMap fun
    | .expr (.atom a :: rest) => if a == name then rest else []
    | _ => []
  | _ => []

/-- The declaration of datatypes `(declare-datatypes (S₁ … Sₙ) (D₁ … Dₙ))` as the declarations
`(declare-datatypes (Sᵢ) (Dᵢ))` of each of its datatypes, which `sortsOf` reads as it reads those
of a single datatype: the fields of a datatype refer to the others by their symbols, whatever
declaration declares them. Any other command is left as it is. -/
def splitSorts : Sexp → List Sexp
  | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
    if sorts.length == decls.length then
      (sorts.zip decls).map fun (s, d) => .expr [.atom "declare-datatypes", .expr [s], .expr [d]]
    else [.expr [.atom "declare-datatypes", .expr sorts, .expr decls]]
  | d => [d]

/-- The sorts of the input whose fields are read as types, with their type parameters and
their constructors. The datatypes of a declaration of several are read one by one
(`splitSorts`). -/
def sortsOf (c : Ctx) (definitions : List Sexp) :
    List (Id × List Id × List (Id × List Param)) :=
  (definitions.flatMap splitSorts).filterMap fun
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom sort, _]], .expr [decl]] =>
      let (tps, ctors) : List String × List Sexp := match decl with
        | .expr [.atom "par", .expr tps, .expr ctors] =>
          (tps.filterMap fun | .atom a => some a | _ => none, ctors)
        | .expr ctors => ([], ctors)
        | _ => ([], [])
      let c := { c with params := tps ++ c.params }
      let c := { c with pred := fun p => (readExpr c 1000 p).toOption }
      let ctors := ctors.mapM fun (ctor : Sexp) => match ctor with
        | .expr (.atom k :: fields) => do
          let ps ← fields.mapM fun (field : Sexp) => match field with
            | .expr [.atom f, s] => (readSortTy c tps 100 s).map (Param.Param (c.table.field f))
            | _ => none
          pure (c.table.id k, ps)
        | _ => none
      ctors.map fun ctors => (c.table.id sort, tps, ctors)
    | _ => none

/-- A function of the input as it is read: its name, its type parameters, its parameters and its
body. -/
structure Fun where
  name : Id
  tparams : List Id
  params : List Id
  body : Sexp
  ctx : Ctx
  /-- The sorts of its parameters and its result, as the definition gives them. -/
  sorts : List Sexp
  ret : Sexp

/-- The definition `(define-fun-rec F')` of the function of the signature `dec` and of the body
`body` (see `splitFuns`). -/
def recDef : Sexp → Sexp → Option Sexp
  | .expr [.atom "par", tps, .expr [f, params, ret]], body =>
    some (.expr [.atom "define-fun-rec", .expr [.atom "par", tps, .expr [f, params, ret, body]]])
  | .expr [f, params, ret], body => some (.expr [.atom "define-fun-rec", f, params, ret, body])
  | _, _ => none

/-- The definition `(define-funs-rec (F₁ … Fₙ) (b₁ … bₙ))` of mutually recursive functions as the
definitions `(define-fun-rec Fᵢ')` of each, where `Fᵢ'` is the signature `Fᵢ`, `(f ((x S) …) R)`
or `(par (A …) (f ((x S) …) R))`, with the body `bᵢ` after its result, which `funsOf` reads as it
reads those of a single function. A signature of another shape, and every signature where there
aren't as many bodies, define nothing. Any other command is left as it is. -/
def splitFuns : Sexp → List Sexp
  | .expr [.atom "define-funs-rec", .expr decs, .expr bodies] =>
    if decs.length == bodies.length then (decs.zip bodies).filterMap fun (dec, body) => recDef dec body
    else []
  | d => [d]

/-- The functions that the definitions of the input give. The functions of a definition of mutually
recursive functions are read one by one (`splitFuns`). -/
def funsOf (c : Ctx) (definitions : List Sexp) : List Fun :=
  (definitions.flatMap splitFuns).filterMap fun d =>
    let read (tparams : List String) (f : String) (params : List Sexp) (ret body : Sexp) :
        Option Fun :=
      -- the sorts of the parameters, which give the widths of the bit-vectors (`widthOf`)
      do
        let ss : List (String × Sexp) ← params.mapM fun
          | .expr [.atom p, sort] => some (p, sort)
          | _ => none
        let elem := match tparams with
          | [] => c.elem
          | [a] => some (.TypeParameter a)
          | _ => none
        let table := { c.table with sorts := ss ++ c.table.sorts }
        pure ⟨c.table.id f, tparams, ss.map (·.1), body,
          { c with table := table, params := tparams ++ c.params, elem := elem }, ss.map (·.2), ret⟩
    match d with
    | .expr [.atom def_, .expr [.atom "par", .expr tps,
        .expr [.atom f, .expr params, ret, body]]] =>
      if def_ == "define-fun" || def_ == "define-fun-rec" then
        read (tps.filterMap fun | .atom a => some a | _ => none) f params ret body
      else none
    | .expr [.atom def_, .atom f, .expr params, ret, body] =>
      if def_ == "define-fun" || def_ == "define-fun-rec" then read [] f params ret body
      else none
    | _ => none

/-- The invariants that the definitions give, by the symbols of their sorts, as functions with the names
of the sorts. -/
def invsOf (c : Ctx) (definitions : List Sexp) : List (String × Fun) :=
  definitions.filterMap fun d =>
    let read (tparams : List Sexp) (x sort body : Sexp) : Option (String × Fun) := do
      let s ← match sort with
        | .atom s | .expr (.atom s :: _) => some s
        | _ => none
      let head : Sexp := .expr [.atom s, .expr [.expr [x, sort]], .atom "Bool", body]
      let f ← (funsOf c [.expr [.atom "define-fun", .expr [.atom "par", .expr tparams, head]]]).head?
      pure (s, f)
    match d with
    | .expr [.atom "datatype-invariant", .expr [.atom "par", .expr tps, x, sort, body]] =>
      read tps x sort body
    | .expr [.atom "datatype-invariant", x, sort, body] => read [] x sort body
    | _ => none

/-- The body of each function after the encoders, as the `function` lines of the input give
it, by the symbol of the function. -/
def encodedBodies (input : List Sexp) : List (String × Sexp) :=
  input.filterMap fun
    | .expr (.atom "function" :: head :: .expr [.atom "encoded", body] :: _) =>
      let name := match head with
        | .expr (.expr [.atom "as", .atom f, _] :: _) => some f
        | .expr [.atom "as", .atom f, _] => some f
        | .expr (.atom f :: _) => some f
        | .atom f => some f
        | _ => none
      name.map fun f => (f, body)
    | _ => none

/-- The symbols that the certificate says the encoders made. -/
def encoderSymbols (certificate : Sexp) : List String :=
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (_ :: symbols) => symbols.filterMap fun | .atom a => some a | _ => none
      | _ => []
    | _ => []

/-- A term where the calls of the uninterpreted functions of `us` have the type parameters of their
declarations as type arguments. Inox declares such a function for each of the type arguments that it
is called at, with the type parameters in these, and prints a call with the sort of its result, or with
its type arguments. -/
partial def unintArgs (us : List (String × List Sexp)) : Sexp → Sexp
  | .expr [.atom "as", .atom f, s] => match us.lookup f with
    | some [] => .atom f
    | some tps => .expr [.atom "as", .atom f, if isArgs s then s else .expr tps]
    | none => .expr [.atom "as", .atom f, unintArgs us s]
  | .expr (.expr [.atom "as", .atom f, s] :: args) =>
    .expr (unintArgs us (.expr [.atom "as", .atom f, s]) :: args.map (unintArgs us))
  | .expr xs => .expr (xs.map (unintArgs us))
  | s => s
where
  /-- Whether this is a list of sorts, and not the application of one. -/
  isArgs : Sexp → Bool
    | .expr [_] => true
    | .expr (.atom a :: _) => ["Int", "Bool", "Real", "String", "Char"].contains a
    | .expr _ => true
    | _ => false

/-- The uninterpreted functions of a table that others have the names of. -/
def Table.sameUnints (t : Table) : List String :=
  let us := t.rows.filter (·.2.1 == "uninterpreted")
  (us.filter fun (a, _, ds) => us.any fun (b, _, es) => b != a && es.head? == ds.head?).map (·.1)

/-- The table where the uninterpreted functions `us` are named by their symbols. -/
def Table.unints (t : Table) (us : List String) : Table :=
  { t with rows := t.rows.map fun (a, k, ds) =>
      if k == "uninterpreted" && us.contains a then (a, k, [a]) else (a, k, ds) }

/-- The uninterpreted functions that are declared without type parameters, which are functions of their own: Inox
declares one for each of the type arguments that a function with type parameters is called at. The printer of
the sources of total programs also declares the function with its type parameters, and those at its instances
aren't of their own then. -/
def instUnints (symbols definitions : List Sexp) : List String :=
  let t := Table.of symbols
  let pars := definitions.filterMap fun
    | .expr [.atom "declare-fun", .expr [.atom "par", _, .expr (.atom f :: _)]] => some (t.id f)
    | _ => none
  definitions.filterMap fun
    | .expr [.atom "declare-fun", .atom f, _, _] => if pars.contains (t.id f) then none else some f
    | _ => none

/-- The certificate that the input is read from: its sections that the input is read from, with the symbols that
the encoders made, where the uninterpreted functions of `instUnints` have no type arguments, neither in their
calls nor in the table of symbols, and are named by their symbols where several are instances of the same one. -/
def instInput (certificate : Sexp) : Sexp :=
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let insts := instUnints symbols (input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => [])
  let same := (Table.of symbols).sameUnints.filter insts.contains
  let calls := unintArgs (insts.map (·, []))
  let row : Sexp → Sexp
    | .expr (.atom f :: .atom "uninterpreted" :: d :: sorts) =>
      .expr (.atom f :: .atom "uninterpreted" :: (if same.contains f then .atom ("\"" ++ f ++ "\"") else d) :: sorts)
    | s => s
  let part (name : String) (items : List Sexp) : Sexp := .expr (.atom name :: items)
  .expr [
    part "input" (input.map fun
      | .expr (.atom "symbols" :: rows) => .expr (.atom "symbols" :: rows.map row)
      | s => calls s),
    part "simplifications" ((sectionOf certificate "simplifications").map calls),
    part "source-symbols" ((sectionOf certificate "source-symbols").map row),
    part "source-definitions" ((sectionOf certificate "source-definitions").map calls),
    part "lowering" [.expr [.atom "encoders", .expr (.atom "symbols" :: (encoderSymbols certificate).map .atom)]]]

end Inox.Input
