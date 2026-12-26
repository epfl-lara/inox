/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputPrint
import all Inox.InputPrint
import all Inox.Reading
import all Logos.Sexp
import Std.Data.String.ToNat
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.Repr

@[expose] public section

namespace Inox.InputPrint

open Inox.Semantics Inox.Input Logos

theorem read_StringLength (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "str.len", sa]) = (do pure (.StringLength (← readExpr c m sa))) := rfl

theorem read_BVNot (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvnot", sa]) = (do pure (.BVNot (← readExpr c m sa))) := rfl

theorem read_FPUMinus (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.neg", sa]) = (do pure (.FPUMinus (← readExpr c m sa))) := rfl

theorem read_FPAbs (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.abs", sa]) = (do pure (.FPAbs (← readExpr c m sa))) := rfl

theorem read_FPToReal (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.to_real", sa]) = (do pure (.FPToReal (← readExpr c m sa))) := rfl

theorem read_FPIsZero (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isZero", sa]) = (do pure (.FPIsZero (← readExpr c m sa))) := rfl

theorem read_FPIsInfinite (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isInfinite", sa]) = (do pure (.FPIsInfinite (← readExpr c m sa))) := rfl

theorem read_FPIsNaN (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isNaN", sa]) = (do pure (.FPIsNaN (← readExpr c m sa))) := rfl

theorem read_FPIsNegative (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isNegative", sa]) = (do pure (.FPIsNegative (← readExpr c m sa))) := rfl

theorem read_FPIsPositive (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isPositive", sa]) = (do pure (.FPIsPositive (← readExpr c m sa))) := rfl

theorem read_FPIsNormal (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isNormal", sa]) = (do pure (.FPIsNormal (← readExpr c m sa))) := rfl

theorem read_FPIsSubnormal (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.isSubnormal", sa]) = (do pure (.FPIsSubnormal (← readExpr c m sa))) := rfl

theorem read_BVUnsignedToSigned (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "!", sa, .atom ":signed"]) = (do pure (.BVUnsignedToSigned (← readExpr c m sa))) := by cases sa <;> rfl

theorem read_BVSignedToUnsigned (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "!", sa, .atom ":unsigned"]) = (do pure (.BVSignedToUnsigned (← readExpr c m sa))) := by cases sa <;> rfl

theorem read_StringConcat (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "str.++", sa, sb]) = (do pure (.StringConcat (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVAnd (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvand", sa, sb]) = (do pure (.BVAnd (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVOr (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvor", sa, sb]) = (do pure (.BVOr (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVXor (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvxor", sa, sb]) = (do pure (.BVXor (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVShiftLeft (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvshl", sa, sb]) = (do pure (.BVShiftLeft (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVAShiftRight (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvashr", sa, sb]) = (do pure (.BVAShiftRight (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BVLShiftRight (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvlshr", sa, sb]) = (do pure (.BVLShiftRight (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPEquals (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.eq", sa, sb]) = (do pure (.FPEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPLessThan (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.lt", sa, sb]) = (do pure (.FPLessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPGreaterThan (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.gt", sa, sb]) = (do pure (.FPGreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPLessEquals (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.leq", sa, sb]) = (do pure (.FPLessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPGreaterEquals (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.geq", sa, sb]) = (do pure (.FPGreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPMax (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.max", sa, sb]) = (do pure (.FPMax (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPMin (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.min", sa, sb]) = (do pure (.FPMin (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_FPRound (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.roundToIntegral", sa, sb]) = (do pure (.FPRound (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_Sqrt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.sqrt", sa, sb]) = (do pure (.Sqrt (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_MapApply (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "select", sa, sb]) = (do pure (.MapApply (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetAdd (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "insert", sa, sb]) = (do pure (.SetAdd (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_ElementOfSet (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "member", sa, sb]) = (do pure (.ElementOfSet (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SubsetOf (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "subset", sa, sb]) = (do pure (.SubsetOf (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetUnion (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "union", sa, sb]) = (do pure (.SetUnion (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetIntersection (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "intersection", sa, sb]) = (do pure (.SetIntersection (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SetDifference (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "setminus", sa, sb]) = (do pure (.SetDifference (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagAdd (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.insert", sa, sb]) = (do pure (.BagAdd (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_MultiplicityInBag (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.multiplicity", sa, sb]) = (do pure (.MultiplicityInBag (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagUnion (c : Ctx) (m : Nat) (sa sb : Sexp)
    (h : bagChain (.expr [.atom "bag.union", sa, sb]) = none) :
    readExpr c (m + 1) (.expr [.atom "bag.union", sa, sb]) = (do pure (.BagUnion (← readExpr c m sa) (← readExpr c m sb))) := by
  have e : readExpr c (m + 1) (.expr [.atom "bag.union", sa, sb]) =
      match readBag c (readExpr c m) (.expr [.atom "bag.union", sa, sb]) with
      | some r => r
      | none => (do pure (.BagUnion (← readExpr c m sa) (← readExpr c m sb))) := rfl
  rw [e, readBag, h]; rfl

/-- The unions of a bag of several pairs read back as the bag of the pairs. -/
theorem read_bagChain (c : Ctx) (m : Nat) (sa sb : Sexp) {t : Sexp} {ps : List (Sexp × Sexp)}
    (h : bagChain (.expr [.atom "bag.union", sa, sb]) = some (t, ps)) :
    readExpr c (m + 1) (.expr [.atom "bag.union", sa, sb]) = (do
      let qs ← ps.mapM fun (k, v) => do pure (ExprPair.ExprPair (← readExpr c m k) (← readExpr c m v))
      pure (.FiniteBag qs (← tyRead c t))) := by
  have e : readExpr c (m + 1) (.expr [.atom "bag.union", sa, sb]) =
      match readBag c (readExpr c m) (.expr [.atom "bag.union", sa, sb]) with
      | some r => r
      | none => (do pure (.BagUnion (← readExpr c m sa) (← readExpr c m sb))) := rfl
  rw [e, readBag, h]; rfl

theorem read_BagIntersection (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.intersection", sa, sb]) = (do pure (.BagIntersection (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_BagDifference (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.difference", sa, sb]) = (do pure (.BagDifference (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_SubString (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "str.substr", sa, sb, sd]) = (do pure (.SubString (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPAdd (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.add", sa, sb, sd]) = (do pure (.FPAdd (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPSub (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.sub", sa, sb, sd]) = (do pure (.FPSub (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPMul (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.mul", sa, sb, sd]) = (do pure (.FPMul (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPDiv (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.div", sa, sb, sd]) = (do pure (.FPDiv (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_MapUpdated (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "store", sa, sb, sd]) = (do pure (.MapUpdated (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_MapMerge (c : Ctx) (m : Nat) (sa sb sd : Sexp) :
    readExpr c (m + 1) (.expr [.atom "map.merge", sa, sb, sd]) = (do pure (.MapMerge (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd))) := rfl

theorem read_FPFMA (c : Ctx) (m : Nat) (sa sb sd sf : Sexp) :
    readExpr c (m + 1) (.expr [.atom "fp.fma", sa, sb, sd, sf]) = (do pure (.FPFMA (← readExpr c m sa) (← readExpr c m sb) (← readExpr c m sd) (← readExpr c m sf))) := rfl

theorem read_op_minus (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "-", sa, sb]) =
      (do pure (.Minus (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsub (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsub", sa, sb]) =
      (do pure (.Minus (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_neg (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "-", sa]) = (do pure (.UMinus (← readExpr c m sa))) := rfl

theorem read_op_bvneg (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvneg", sa]) = (do pure (.UMinus (← readExpr c m sa))) := rfl

theorem read_op_div (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "div", sa, sb]) =
      (do pure (.Division (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsdiv (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsdiv", sa, sb]) =
      (do pure (.Division (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvudiv (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvudiv", sa, sb]) =
      (do pure (.Division (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_mod (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "mod", sa, sb]) =
      (do pure (.Modulo (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsrem (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsrem", sa, sb]) =
      (do pure (.Remainder (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvurem (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvurem", sa, sb]) =
      (do pure (.Remainder (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsmod (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsmod", sa, sb]) =
      (do pure (.Modulo (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_lt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "<", sa, sb]) =
      (do pure (.LessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvslt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvslt", sa, sb]) =
      (do pure (.LessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvult (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvult", sa, sb]) =
      (do pure (.LessThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_gt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom ">", sa, sb]) =
      (do pure (.GreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsgt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsgt", sa, sb]) =
      (do pure (.GreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvugt (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvugt", sa, sb]) =
      (do pure (.GreaterThan (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_le (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "<=", sa, sb]) =
      (do pure (.LessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsle (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsle", sa, sb]) =
      (do pure (.LessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvule (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvule", sa, sb]) =
      (do pure (.LessEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_ge (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom ">=", sa, sb]) =
      (do pure (.GreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvsge (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvsge", sa, sb]) =
      (do pure (.GreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_bvuge (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bvuge", sa, sb]) =
      (do pure (.GreaterEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_op_slash (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "/", sa, sb]) = readDivision (readExpr c m) sa sb := rfl

theorem readDivision_none {rd : Sexp → Except String Expr} {a b : Sexp} (h : fracOf a b = none) :
    readDivision rd a b = (do pure (.Division (← rd a) (← rd b))) := by
  simp only [readDivision, h]

theorem read_assume (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "assume", sa, sb]) =
      (do pure (Inox.Input.mkAssume (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_eq (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "=", sa, sb]) =
      (do pure (Inox.Input.mkEquals (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_implies (c : Ctx) (m : Nat) (sa sb : Sexp) :
    readExpr c (m + 1) (.expr [.atom "=>", sa, sb]) =
      (do pure (Inox.Input.mkImplies (← readExpr c m sa) (← readExpr c m sb))) := rfl

theorem read_not (c : Ctx) (m : Nat) (sa : Sexp) :
    readExpr c (m + 1) (.expr [.atom "not", sa]) =
      (do pure (Inox.Input.mkNot (← readExpr c m sa))) := rfl

theorem read_and (c : Ctx) (m : Nat) (ss : List Sexp) :
    readExpr c (m + 1) (.expr (.atom "and" :: ss)) =
      (do pure (Inox.Input.mkAnd (← ss.mapM (readExpr c m)))) := by cases ss <;> rfl

theorem read_or (c : Ctx) (m : Nat) (ss : List Sexp) :
    readExpr c (m + 1) (.expr (.atom "or" :: ss)) =
      (do pure (Inox.Input.mkOr (← ss.mapM (readExpr c m)))) := by cases ss <;> rfl

theorem toNat!_of_toNat? {s : String} {k : Nat} (h : s.toNat? = some k) : s.toNat! = k := by
  simp only [String.toNat?, String.Slice.toNat?] at h
  simp only [String.toNat!, String.Slice.toNat!]
  split at h <;> simp_all

theorem toNat!_repr (k : Nat) : (Nat.repr k).toNat! = k := toNat!_of_toNat? (Nat.toNat?_repr k)

theorem repr_all_isDigit (k : Nat) : (Nat.repr k).all Char.isDigit = true := by
  rw [String.all_bool_eq, Nat.toList_repr, List.all_eq_true]
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc

theorem repr_isEmpty (k : Nat) : (Nat.repr k).isEmpty = false := by
  simp [← String.toList_inj, Nat.toList_repr]

theorem numeral_repr (k : Nat) : numeral (Nat.repr k) = some (k : Int) := by
  simp only [numeral, repr_all_isDigit, repr_isEmpty, toNat!_repr]
  rfl

theorem repr_zero : Nat.repr 0 = "0" := by
  simp [← String.toList_inj, Nat.toList_repr, Nat.toDigits_zero]

theorem read_error (c : Ctx) (m : Nat) (x : Sexp) :
    readExpr c (m + 1) (.expr [.atom "error", x, .atom "\"error\""]) = .ok .Error := by
  cases x <;> rfl

theorem read_extract (c : Ctx) (m : Nat) (i : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], e]) =
      match numeral i with
      | some i => do pure (.BVNarrowingCast (← readExpr c m e) (i + 1))
      | none => .error "extract" := rfl

theorem read_int2bv (c : Ctx) (m : Nat) (w : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "int2bv", .atom w], e]) =
      match numeral w with
      | some w => do pure (.IntToBV w true (← readExpr c m e))
      | none => .error "int2bv" := rfl

theorem read_unsigned (c : Ctx) (m : Nat) (e : Sexp) :
    readExpr c (m + 1) (.expr [.atom "!", e, .atom ":unsigned"]) =
      (do pure (.BVSignedToUnsigned (← readExpr c m e))) := by cases e <;> rfl

theorem read_to_fp1 (c : Ctx) (m : Nat) (e s : String) (a : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], a]) =
      match numeral e, numeral s with
      | some e, some s => do pure (.FPFromBinary e s (← readExpr c m a))
      | _, _ => .error "to_fp" := rfl

theorem read_to_fp2 (c : Ctx) (m : Nat) (e s : String) (r a : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], r, a]) =
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c m r) (← readExpr c m a))
      | _, _ => .error "to_fp" := rfl

theorem read_to_fp_unsigned (c : Ctx) (m : Nat) (e s : String) (r a : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "to_fp_unsigned", .atom e, .atom s], r, a]) =
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c m r) (← readExpr c m a))
      | _, _ => .error "to_fp_unsigned" := rfl

theorem read_tuple (c : Ctx) (m : Nat) (t : Sexp) (args : List Sexp) :
    readExpr c (m + 1) (.expr (.expr [.atom "as", .atom "tuple", t] :: args)) =
      (do pure (.Tuple (← args.mapM (readExpr c m)))) := by
  cases t <;> cases args <;> rfl

theorem read_tuple_select (c : Ctx) (m : Nat) (i : String) (t e : Sexp) :
    readExpr c (m + 1)
        (.expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], t], e]) =
      (do pure (.TupleSelect (← readExpr c m e) (i.toNat! + 1))) := by
  cases t <;> rfl

theorem read_is_keyed (c : Ctx) (m : Nat) (k : String) (t e : Sexp) :
    readExpr c (m + 1)
        (.expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], t], e]) =
      (do pure (.IsConstructor (← readExpr c m e) (c.table.id k))) := by
  cases t <;> rfl

theorem read_is (c : Ctx) (m : Nat) (k : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "is", .atom k], e]) =
      (do pure (.IsConstructor (← readExpr c m e) (c.table.id k))) := rfl

theorem read_app (c : Ctx) (m : Nat) (t f : Sexp) (args : List Sexp) :
    readExpr c (m + 1) (.expr (.expr [.atom "as", .atom "@", t] :: f :: args)) =
      (do pure (.Application (← readExpr c m f) (← args.mapM (readExpr c m)))) := by
  cases t <;> rfl

theorem read_let (c : Ctx) (m : Nat) (x : String) (v b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "let", .expr [.expr [.atom x, v]], b]) =
      match fpToBVOf (.atom x) b with
      | some (w, sg, r) => do pure (.FPToBV w sg (← readExpr c m r) (← readExpr c m v))
      | none => (do pure (.Let x (← readExpr c m v) (← readExpr c m b))) := rfl

theorem read_atom (c : Ctx) (m : Nat) (a : String) :
    readExpr c (m + 1) (.atom a) =
      if !a.isEmpty && a.all Char.isDigit then .ok (.IntegerLiteral a.toNat!)
      else if a == "true" then .ok (.BooleanLiteral true)
      else if a == "false" then .ok (.BooleanLiteral false)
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
      else .error a := rfl

theorem read_true (c : Ctx) (m : Nat) : readExpr c (m + 1) (.atom "true") = .ok (.BooleanLiteral true) := by
  rw [read_atom]; simp [String.all_bool_eq]

theorem all_digit_of_bang {a : String} (h : '!' ∈ a.toList) : a.all Char.isDigit = false := by
  rw [String.all_bool_eq]
  simp only [List.all_eq_false]
  exact ⟨'!', h, by decide⟩

theorem roundingMode_of_bang {a : String} (h : '!' ∈ a.toList) : roundingMode a = none := by
  unfold roundingMode
  split <;> simp_all

theorem strChars_of_quote {a : String} (h : a.startsWith "\"" = false) : strChars a = none := by
  simp [strChars, h]

theorem read_bang (c : Ctx) (m : Nat) (a : String) (h : '!' ∈ a.toList)
    (h1 : a.startsWith "\"" = false) (h2 : a.startsWith "#b" = false)
    (h3 : a.startsWith "#x" = false) :
    readExpr c (m + 1) (.atom a) =
      if c.table.kind a == "uninterpreted" then .ok (.UninterpretedCall (c.table.id a) [] [])
      else if c.table.kind a == "function" then .ok (.FunctionInvocation (c.table.id a) [] [])
      else if c.table.kind a == "constructor" then .ok (.ADT (c.table.id a) [] [])
      else .ok (.Variable a) := by
  have ht : a ≠ "true" := by rintro rfl; simp at h
  have hf : a ≠ "false" := by rintro rfl; simp at h
  have hu : a ≠ "tuple.unit" := by rintro rfl; simp at h
  have hc : a.contains '!' = true := by simp [String.contains_char_eq, h]
  rw [read_atom]
  simp [all_digit_of_bang h, ht, hf, hu, strChars_of_quote h1, h2, h3, roundingMode_of_bang h, hc]

theorem read_var (c : Ctx) (m : Nat) (x : String) (h : VarOk c x) :
    readExpr c (m + 1) (.atom x) = .ok (.Variable x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  rw [read_bang c m x (by simpa [String.contains_char_eq] using h0) h1 h2 h3]
  simp [h4, h5, h6]

theorem int_sizeOf_pos (i : Int) : 1 ≤ sizeOf i := by
  cases i <;> simp only [Int.ofNat.sizeOf_spec, Int.negSucc.sizeOf_spec] <;> omega

theorem read_num (c : Ctx) (m : Nat) (k : Nat) :
    readExpr c (m + 1) (num k) = .ok (.IntegerLiteral k) := by
  rw [num, read_atom]
  simp only [repr_isEmpty, repr_all_isDigit, toNat!_repr, Bool.not_false, Bool.and_self, ite_true]

theorem read_intLit (c : Ctx) (m : Nat) (i : Int) :
    readExpr c (m + 2) (intLit i) =
      .ok (if 0 ≤ i then .IntegerLiteral i else .UMinus (.IntegerLiteral (-i))) := by
  unfold intLit
  by_cases h : 0 ≤ i
  · simp only [h, ite_true]
    rw [read_num]; congr 2; omega
  · simp only [h, ite_false]
    rw [read_op_neg, read_num]
    show Except.ok (Expr.UMinus _) = _
    congr 3; omega

theorem fracOf_num (a b : Nat) : fracOf (num a) (num b) = some ((a : Int), (b : Int)) := by
  simp only [num, fracOf, repr_isEmpty, repr_all_isDigit, toNat!_repr, Bool.not_false,
    Bool.and_self, ite_true]

theorem fracOf_neg (a b : Nat) :
    fracOf (.expr [.atom "-", num a]) (num b) = some (-(a : Int), (b : Int)) := by
  simp only [num, fracOf, repr_isEmpty, repr_all_isDigit, toNat!_repr, Bool.not_false,
    Bool.and_self, ite_true]

theorem fracOf_intLit (n d : Int) (hd : 0 < d) : fracOf (intLit n) (intLit d) = some (n, d) := by
  have hd' : 0 ≤ d := by omega
  unfold intLit
  by_cases h : 0 ≤ n
  · simp only [h, hd', ite_true]
    rw [fracOf_num, Int.toNat_of_nonneg h, Int.toNat_of_nonneg hd']
  · simp only [h, hd', ite_true, ite_false, fracOf_neg, Int.toNat_of_nonneg hd']
    congr 2; omega

/-- The bits of `x` at the width `w`, the highest first. -/
def bitsOf (x w : Nat) : List Char :=
  (List.range w).reverse.map fun i => if x.testBit i then '1' else '0'

theorem bitsOf_succ (x w : Nat) :
    bitsOf x (w + 1) = (if x.testBit w then '1' else '0') :: bitsOf x w := by
  simp [bitsOf, List.range_succ]

theorem bitsOf_length (x w : Nat) : (bitsOf x w).length = w := by simp [bitsOf]

theorem fold_bits (x : Nat) : ∀ (w : Nat) (acc : Int),
    (bitsOf x w).foldl (fun n b => 2 * n + if b == '1' then 1 else 0) acc =
      acc * 2 ^ w + ((x % 2 ^ w : Nat) : Int)
  | 0, acc => by simp [bitsOf, Nat.mod_one]
  | w + 1, acc => by
    rw [bitsOf_succ, List.foldl_cons, fold_bits x w, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases x.testBit w <;> simp <;> grind

theorem binOf_toList (w : Nat) (v : Int) :
    (binOf w v).toList = '#' :: 'b' :: bitsOf (v % (2 ^ w : Int)).toNat w := by
  simp [binOf, bitsOf]

theorem read_binOf (c : Ctx) (m : Nat) (w : Nat) (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ w) :
    readExpr c (m + 1) (.atom (binOf w v)) = .ok (.BVLiteral true w v) := by
  have hl := binOf_toList w v
  have hd : (binOf w v).all Char.isDigit = false := by
    rw [String.all_bool_eq, hl]; simp
  have ht : binOf w v ≠ "true" := by intro e; have := congrArg String.toList e; simp [hl] at this
  have hf : binOf w v ≠ "false" := by intro e; have := congrArg String.toList e; simp [hl] at this
  have hu : binOf w v ≠ "tuple.unit" := by
    intro e; have := congrArg String.toList e; simp [hl] at this
  have hq : (binOf w v).startsWith "\"" = false := by
    simp [hl]
  have hb : (binOf w v).startsWith "#b" = true := by
    simp [hl]
  have hv : (v % (2 ^ w : Int)).toNat = v.toNat := by rw [Int.emod_eq_of_lt h0 h1]
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hx : (v.toNat % 2 ^ w : Nat) = v.toNat := Nat.mod_eq_of_lt (by omega)
  rw [read_atom]
  simp only [hd, Bool.and_false, Bool.false_eq_true, ite_false]
  simp only [strChars_of_quote hq, hb, hl, ite_true]
  simp only [List.drop_succ_cons, List.drop_zero, bitsOf_length, fold_bits, hv, hx]
  simp only [ht, hf, hu, beq_iff_eq, ite_false]
  congr 2; omega

/-- The value of a hexadecimal digit, as `hexValue` reads it. -/
def hexVal (d : Char) : Nat :=
  if '0' ≤ d && d ≤ '9' then d.toNat - '0'.toNat
  else if 'a' ≤ d && d ≤ 'f' then d.toNat - 'a'.toNat + 10
  else if 'A' ≤ d && d ≤ 'F' then d.toNat - 'A'.toNat + 10 else 0

theorem hexVal_hexDigit : ∀ d, d < 16 → hexVal (hexDigit d) = d := by decide

/-- The hexadecimal digits of `x` at the width `w`, the highest first. -/
def hexsOf (x w : Nat) : List Char := (List.range w).reverse.map fun i => hexDigit (x / 16 ^ i % 16)

theorem hexsOf_succ (x w : Nat) : hexsOf x (w + 1) = hexDigit (x / 16 ^ w % 16) :: hexsOf x w := by
  simp [hexsOf, List.range_succ]

theorem fold_hexs (x : Nat) : ∀ (w : Nat) (acc : Int),
    (hexsOf x w).foldl (fun n d => 16 * n + (hexVal d : Int)) acc = acc * 16 ^ w + ((x % 16 ^ w : Nat) : Int)
  | 0, acc => by simp [hexsOf, Nat.mod_one]
  | w + 1, acc => by
    rw [hexsOf_succ, List.foldl_cons, fold_hexs x w, Nat.mod_pow_succ,
      hexVal_hexDigit _ (Nat.mod_lt _ (by omega))]
    push_cast
    grind

theorem hex4_toList (k : Nat) : (hex4 k).toList = '#' :: 'x' :: hexsOf k 4 := by
  simp [hex4, hexsOf]

theorem hexValue_eq (ds : List Char) :
    hexValue ds = ds.foldl (fun n d => 16 * n + (hexVal d : Int)) 0 := rfl

theorem read_char (c : Ctx) (m : Nat) (k : Nat) (hk : k < 65536) :
    readExpr c (m + 1) (.expr [.atom "!", .atom (hex4 k), .atom ":char"]) =
      .ok (.CharLiteral k) := by
  have hl := hex4_toList k
  have h6 : (hex4 k).length = 6 := by rw [← String.length_toList, hl]; simp [hexsOf]
  have hx : (hex4 k).startsWith "#x" = true := by simp [hl]
  show readAnnotated c (readExpr c m) (.atom (hex4 k)) ":char" = _
  simp only [readAnnotated, hx, h6, Bool.and_self, ite_true, beq_self_eq_true, hl,
    List.drop_succ_cons, List.drop_zero, hexValue_eq, fold_hexs]
  congr 2
  have : k % 16 ^ 4 = k := Nat.mod_eq_of_lt (by omega)
  omega

theorem binLit_binOf (w : Nat) (v : Int) (h0 : 0 ≤ v) (h1 : v < 2 ^ w) :
    binLit (binOf w v) = some (w, v) := by
  have hl := binOf_toList w v
  have hb : (binOf w v).startsWith "#b" = true := by simp [hl]
  have hv : (v % (2 ^ w : Int)).toNat = v.toNat := by rw [Int.emod_eq_of_lt h0 h1]
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have hx : (v.toNat % 2 ^ w : Nat) = v.toNat := Nat.mod_eq_of_lt (by omega)
  simp only [binLit, hb, ite_true, hl, List.drop_succ_cons, List.drop_zero, bitsOf_length,
    fold_bits, hv, hx]
  congr 2; omega

theorem fp_bits (v : Int) (e m : Nat) (_h0 : 0 ≤ v) :
    ((v / 2 ^ (e + m)) * 2 ^ e + v / 2 ^ m % 2 ^ e) * 2 ^ m + v % 2 ^ m = v := by
  have h1 : v / 2 ^ (e + m) = v / 2 ^ m / 2 ^ e := by
    rw [Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)), ← Int.pow_add, Nat.add_comm]
  rw [h1]
  have := Int.ediv_mul_add_emod (v / 2 ^ m) (2 ^ e)
  have := Int.ediv_mul_add_emod v (2 ^ m)
  grind

theorem read_fp (c : Ctx) (m : Nat) (a b d : String) :
    readExpr c (m + 1) (.expr [.atom "fp", .atom a, .atom b, .atom d]) =
      match binLit a, binLit b, binLit d with
      | some (1, b), some (e, x), some (m, y) =>
        pure (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
      | _, _, _ => .error "fp" := rfl

theorem toNat_ofNat_small : ∀ n, n < 128 → (Char.ofNat n).toNat = n := by decide

theorem digitChar_hex : ∀ d, d < 16 →
    isHex (Nat.digitChar d) = true ∧ Nat.digitChar d ≠ '}' ∧ hexVal (Nat.digitChar d) = d := by
  decide

theorem hexValue_snoc (ds : List Char) (d : Char) :
    hexValue (ds ++ [d]) = 16 * hexValue ds + (hexVal d : Int) := by
  simp only [hexValue_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The hexadecimal digits that Inox prints for a code point, as `Integer.toHexString`: digits of
which the reader reads the code point. -/
theorem toDigits_hex (n : Nat) :
    (∀ d ∈ Nat.toDigits 16 n, isHex d = true ∧ d ≠ '}') ∧ hexValue (Nat.toDigits 16 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by omega)]
    split
    · next h =>
      obtain ⟨h1, h2, h3⟩ := digitChar_hex n h
      refine ⟨by simp [h1, h2], ?_⟩
      simp [hexValue_eq, h3]
    · next h =>
      obtain ⟨i1, i2⟩ := ih (n / 16) (by omega)
      obtain ⟨h1, h2, h3⟩ := digitChar_hex (n % 16) (Nat.mod_lt _ (by omega))
      refine ⟨fun d hd => ?_, ?_⟩
      · rcases List.mem_append.1 hd with hd | hd
        · exact i1 d hd
        · simp only [List.mem_singleton] at hd; subst hd; exact ⟨h1, h2⟩
      · rw [hexValue_snoc, i2, h3]
        omega

theorem strEsc_digits : ∀ (ds acc r : List Char), (∀ d ∈ ds, isHex d = true ∧ d ≠ '}') →
    acc.length + ds.length ≤ 5 → 1 ≤ acc.length + ds.length →
    strEsc acc (ds ++ '}' :: r) = (hexValue (acc.reverse ++ ds) :: ·) <$> strBody r
  | [], acc, r, _, _, h1 => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at h1 ⊢
    simp [strEsc, h1]
  | d :: ds, acc, r, H, h5, _ => by
    obtain ⟨hx, hn⟩ := H d (by simp)
    have ih := strEsc_digits ds (d :: acc) r (fun d' hd => H d' (by simp [hd]))
      (by simp at h5 ⊢; omega) (by simp; omega)
    have hl : acc.length < 5 := by simp at h5; omega
    have e : (acc.reverse ++ d :: ds) = (d :: acc).reverse ++ ds := by simp
    rw [List.cons_append, strEsc.eq_def, e, ← ih]
    split
    · next e' => simp only [List.cons.injEq] at e'; exact absurd e'.1 hn
    · next e' =>
      simp only [List.cons.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      simp [hx, hl]
    · next e' => simp at e'

theorem strBody_strChar (k : Int) (hk : 0 ≤ k ∧ k < 16 ^ 5) (r : List Char) :
    strBody (strChar k ++ r) = (k :: ·) <$> strBody r := by
  unfold strChar
  by_cases hp : (0x20 ≤ k && k ≤ 0x7E && k != 92) = true
  · simp only [hp, ite_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    by_cases hq : k = 34
    · subst hq
      rfl
    · simp only [show (k == 34) = false by simpa using hq, Bool.false_eq_true, ite_false]
      have e2 : (Char.ofNat k.toNat).toNat = k.toNat := toNat_ofNat_small _ (by omega)
      have nq : Char.ofNat k.toNat ≠ '"' := by
        intro e'; rw [e'] at e2; simp at e2; omega
      have nb : Char.ofNat k.toNat ≠ '\\' := by
        intro e'; rw [e'] at e2; simp at e2; omega
      have lo : ' ' ≤ Char.ofNat k.toNat := by
        rw [Char.le_def, UInt32.le_iff_toNat_le]
        change (' ').toNat ≤ (Char.ofNat k.toNat).toNat
        rw [e2]; simp; omega
      have hi : Char.ofNat k.toNat ≤ '~' := by
        rw [Char.le_def, UInt32.le_iff_toNat_le]
        change (Char.ofNat k.toNat).toNat ≤ ('~').toNat
        rw [e2]; simp; omega
      have ek : ((Char.ofNat k.toNat).toNat : Int) = k := by rw [e2]; omega
      rw [List.singleton_append, strBody.eq_def]
      split <;> simp_all
  · simp only [hp, Bool.false_eq_true, ite_false]
    obtain ⟨i1, i2⟩ := toDigits_hex k.toNat
    have l1 := (Nat.length_toDigits_le_iff (b := 16) (n := k.toNat) (k := 5) (by omega)
      (by omega)).2 (by omega)
    have l0 : 0 < (Nat.toDigits 16 k.toNat).length := Nat.length_toDigits_pos
    have e : "\\u{".toList ++ Nat.toDigits 16 k.toNat ++ ['}'] ++ r =
        '\\' :: 'u' :: '{' :: (Nat.toDigits 16 k.toNat ++ '}' :: r) := by simp
    rw [e]
    change strEsc [] (Nat.toDigits 16 k.toNat ++ '}' :: r) = _
    rw [strEsc_digits _ [] r i1 (by simpa using l1) (by simp; omega)]
    simp only [List.reverse_nil, List.nil_append, i2, Int.toNat_of_nonneg hk.1]

theorem strBody_strChars : ∀ (cs : List Int), (∀ k ∈ cs, 0 ≤ k ∧ k < 16 ^ 5) →
    strBody (cs.flatMap strChar) = some cs
  | [], _ => by simp [strBody]
  | k :: ks, h => by
    rw [List.flatMap_cons, strBody_strChar k (h k (by simp)),
      strBody_strChars ks (fun k hk => h k (by simp [hk]))]
    rfl

theorem strChars_strLit (cs : List Int) (h : ∀ k ∈ cs, 0 ≤ k ∧ k < 16 ^ 5) :
    strChars (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])) = some cs := by
  have hL : ∀ L : List Char, (List.drop 1 ('"' :: L ++ ['"'])).dropLast = L := by simp
  have hend : (String.ofList ('"' :: cs.flatMap strChar ++ ['"'])).endsWith "\"" = true := by
    rw [String.endsWith_eq_endsWith_toSlice]
    exact String.Slice.endsWith_string_iff.mpr (by simp)
  have hq : "\"".length = 1 := rfl
  simp only [strChars, String.toList_ofList, hL, hend, strBody_strChars cs h]
  simp [hq]; omega

/-- The reading of a parameter of a lambda, or of a quantifier with the context that its sort is read
with, as `readExpr` reads it. -/
def paramF (c : Ctx) : Sexp → Except String Param
  | .expr [.atom x, sort] =>
    match paramTyOf c sort with
    | some t => pure (Param.Param x t)
    | none => .error s!"the sort of the parameter {x}"
  | _ => .error "a parameter"

theorem read_lambda (c : Ctx) (m : Nat) (ps : List Sexp) (b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "lambda", .expr ps, b]) =
      (do let ps ← ps.mapM (paramF c); pure (.Lambda ps (← readExpr c m b))) := rfl

theorem read_forall (c : Ctx) (m : Nat) (ps : List Sexp) (b : Sexp) :
    readExpr c (m + 1) (.expr [.atom "forall", .expr ps, b]) =
      (do let ps ← ps.mapM (paramF { c with pred := fun p => (readExpr c m p).toOption })
          pure (.Forall ps (← readExpr c m b))) := rfl

theorem paramF_ok (c : Ctx) (x : String) (s : Sexp) (t : Ty)
    (h : paramTyOf c s = some t) : paramF c (.expr [.atom x, s]) = .ok (.Param x t) := by
  simp only [paramF, h]; rfl

theorem read_params (N : Names) (c : Ctx) : ∀ (ps : List Param) (ss : List Sexp),
    ParamsOk N c ps → printSorteds N ps = some ss → ss.mapM (paramF c) = .ok ps ∧
      ∀ n, ss.mapM (paramF { c with pred := fun p => (readExpr c n p).toOption }) = .ok ps
  | [], ss, _, hp => by simp [printSorteds] at hp; subst hp; exact ⟨rfl, fun _ => rfl⟩
  | .Param x t :: ps, ss, hok, hp => by
    rcases ht : printTy N t with _ | st <;> rcases hss : printSorteds N ps with _ | ss' <;>
      simp [printSorteds, printSorted, ht, hss] at hp
    subst hp
    simp only [ParamsOk] at hok
    obtain ⟨⟨s', hs', hr, hq⟩, hok⟩ := hok
    rw [ht] at hs'; cases hs'
    have ih := read_params N c ps ss' hok hss
    refine ⟨?_, fun n => ?_⟩
    · rw [List.mapM_cons, paramF_ok c x _ t hr, ih.1]; rfl
    · rw [List.mapM_cons, paramF_ok _ x _ t (hq n), ih.2 n]; rfl

theorem read_of_sym {c : Ctx} {m : Nat} {s : Sexp} {r : Except String Expr}
    (h : readSym c (readExpr c m) s = some r) : readExpr c (m + 1) s = r := by
  show (match readSym c (readExpr c m) s with | some r => r | none => _) = r
  rw [h]

theorem isSym_ne {k : String} (h : isSym k = true) (t : String) (ht : '!' ∉ t.toList) : k ≠ t := by
  rintro rfl
  simp [isSym] at h
  exact ht h.1

theorem readSym_call (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (args : List Sexp)
    (h : isSym k = true) : readSym c rd (.expr (.atom k :: args)) = some (readCall c rd k args) := by
  have := isSym_ne h "as" (by simp)
  simp [readSym, h, this]

theorem readSym_keyed (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (ts args : List Sexp)
    (h : isSym k = true) :
    readSym c rd (.expr (.expr [.atom "as", .atom k, .expr ts] :: args)) =
      some (readKeyed c rd k ts args) := by
  simp [readSym, h]

theorem readSym_keyed0 (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (t : Sexp)
    (ts : List Sexp) (h : isSym k = true) :
    readSym c rd (.expr [.atom "as", .atom k, .expr (t :: ts)]) = some (readKeyed0 c k t ts) := by
  simp [readSym, h]

theorem readSym_unkeyed0 (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (r : Sexp)
    (h : isSym k = true) (hu : c.table.unkeyed.contains k = true)
    (hr : ∀ t ts, r ≠ .expr (t :: ts)) :
    readSym c rd (.expr [.atom "as", .atom k, r]) = some (readKeyed0 c k (.atom "") []) := by
  have hu : k ∈ c.table.unkeyed := by simpa using hu
  match r, hr with
  | .atom _, _ => simp [readSym, h, hu]
  | .expr [], _ => simp [readSym, h, hu]
  | .expr (t :: ts), hr => exact absurd rfl (hr t ts)

theorem readSym_unkeyed (c : Ctx) (rd : Sexp → Except String Expr) (k : String) (r : Sexp)
    (args : List Sexp) (h : isSym k = true) (hu : c.table.unkeyed.contains k = true)
    (hr : ∀ ts, r ≠ .expr ts) :
    readSym c rd (.expr (.expr [.atom "as", .atom k, r] :: args)) =
      some (readKeyed c rd k [] args) := by
  have hu : k ∈ c.table.unkeyed := by simpa using hu
  match r, hr with
  | .atom _, _ => simp [readSym, h, hu]
  | .expr ts, hr => exact absurd rfl (hr ts)

theorem tyRead_of {c : Ctx} {s : Sexp} {t : Ty} (h : tyOf c s = some t) : tyRead c s = .ok t := by
  simp only [tyRead, h]

theorem tys_read (N : Names) (c : Ctx) : ∀ (tps : List Ty) (ss : List Sexp),
    (∀ t ∈ tps, TyArgOk N c t) → printTys N tps = some ss → ss.mapM (tyRead c) = .ok tps
  | [], ss, _, hp => by simp [printTys] at hp; subst hp; rfl
  | t :: tps, ss, hok, hp => by
    rcases ht : printTy N t with _ | st <;> rcases hss : printTys N tps with _ | ss' <;>
      simp [printTys, ht, hss] at hp
    subst hp
    obtain ⟨s', hs', hr⟩ := hok t (by simp)
    rw [ht] at hs'; cases hs'
    rw [List.mapM_cons, tyRead_of hr, tys_read N c tps ss' (fun t ht => hok t (by simp [ht])) hss]
    rfl

theorem printExprs_nil {N : Names} {es : List Expr} (h : printExprs N es = some []) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es =>
    rcases h1 : printExpr N e with _ | s <;> rcases h2 : printExprs N es with _ | ss <;>
      simp [printExprs, h1, h2] at h

theorem bang_of_sym {k : String} (h : isSym k = true) : '!' ∈ k.toList := by
  simp [isSym] at h; exact h.1

theorem read_ite (c : Ctx) (m : Nat) (i a b : Sexp)
    (h : bagChain (.expr [.atom "ite", i, a, b]) = none) :
    readExpr c (m + 1) (.expr [.atom "ite", i, a, b]) =
      readIte (readExpr c m) (.expr [.atom "ite", i, a, b]) i a b := by
  have e : readExpr c (m + 1) (.expr [.atom "ite", i, a, b]) =
      match readBag c (readExpr c m) (.expr [.atom "ite", i, a, b]) with
      | some r => r
      | none => readIte (readExpr c m) (.expr [.atom "ite", i, a, b]) i a b := rfl
  rw [e, readBag, h]; rfl

/-- The unions of a bag of several pairs, under a condition, read back as the bag of the pairs. -/
theorem read_iteChain (c : Ctx) (m : Nat) (i a b : Sexp) {t : Sexp} {ps : List (Sexp × Sexp)}
    (h : bagChain (.expr [.atom "ite", i, a, b]) = some (t, ps)) :
    readExpr c (m + 1) (.expr [.atom "ite", i, a, b]) = (do
      let qs ← ps.mapM fun (k, v) => do pure (ExprPair.ExprPair (← readExpr c m k) (← readExpr c m v))
      pure (.FiniteBag qs (← tyRead c t))) := by
  have e : readExpr c (m + 1) (.expr [.atom "ite", i, a, b]) =
      match readBag c (readExpr c m) (.expr [.atom "ite", i, a, b]) with
      | some r => r
      | none => readIte (readExpr c m) (.expr [.atom "ite", i, a, b]) i a b := rfl
  rw [e, readBag, h]; rfl

theorem readIte_plain (rd : Sexp → Except String Expr) (e i a b : Sexp)
    (h1 : ∀ x, i = .expr [.atom "fp.isNaN", x] → fpToBVOf x e = none)
    (h2 : ∀ x z, i = .expr [.atom "bvslt", x, .atom z] → signedToIntOf x z a b = false) :
    readIte rd e i a b = (do pure (Inox.Input.mkIte (← rd i) (← rd a) (← rd b))) := by
  unfold readIte
  split
  · rw [h1 _ rfl]
  · rw [h2 _ _ rfl]; rfl
  · rfl

mutual
theorem sexpEq_refl : ∀ s : Sexp, sexpEq s s = true
  | .atom a => by simp [sexpEq]
  | .expr xs => by simp only [sexpEq]; exact sexpsEq_refl xs
theorem sexpsEq_refl : ∀ xs : List Sexp, sexpsEq xs xs = true
  | [] => rfl
  | x :: xs => by simp only [sexpsEq, sexpEq_refl x, sexpsEq_refl xs, Bool.and_self]
end

theorem binOf_length (w : Nat) (v : Int) : (binOf w v).length = w + 2 := by
  rw [← String.length_toList, binOf_toList]; simp [bitsOf_length]

theorem read_zero_extend (c : Ctx) (m : Nat) (k : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]) =
      match numeral k, widthOf c 100 e with
      | some k, some w => do pure (.BVWideningCast (← readExpr c m e) (k + w))
      | _, _ => .error "an extension of a bit-vector of unknown width" := rfl

theorem read_sign_extend (c : Ctx) (m : Nat) (k : String) (e : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "_", .atom "sign_extend", .atom k], e]) =
      match numeral k, widthOf c 100 e with
      | some k, some w => do pure (.BVWideningCast (← readExpr c m e) (k + w))
      | _, _ => .error "an extension of a bit-vector of unknown width" := rfl

theorem read_bv2nat (c : Ctx) (m : Nat) (a : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bv2nat", a]) =
      if signedOf c 100 a == some true then .error "bv2nat of a signed bit-vector"
      else (do pure (.BVToInt (← readExpr c m a))) := rfl

theorem readIte_signed (rd : Sexp → Except String Expr) (e x a b : Sexp) (z : String)
    (h : signedToIntOf x z a b = true) :
    readIte rd e (.expr [.atom "bvslt", x, .atom z]) a b = (do pure (.BVToInt (← rd x))) := by
  simp only [readIte, h, ite_true]

theorem signedToIntOf_print (w : Nat) (x : Sexp) (hw : 0 < w) :
    signedToIntOf x (binOf w 0) (.expr [.atom "-", .expr [.atom "bv2nat", x], num (2 ^ w)])
      (.expr [.atom "bv2nat", x]) = true := by
  simp only [num, signedToIntOf, binOf_length, Nat.add_sub_cancel, sexpEq_refl, numeral_repr]
  simp [hw]

theorem fpToBVOf_print (ne ns w : Nat) (sg : Bool) (m x : Sexp) (hw : 0 < w) :
    fpToBVOf x (fpToBVPrint ne ns w sg m x) = some ((w : Int), sg, m) := by
  cases sg <;>
    simp [fpToBVOf, fpToBVPrint, bvLit, bitsLit, bvLitOf, num, numeral_repr, sexpEq_refl, hw]

theorem readIte_fp (rd : Sexp → Except String Expr) (e x a b : Sexp) (w : Int) (sg : Bool)
    (m : Sexp) (h : fpToBVOf x e = some (w, sg, m)) :
    readIte rd e (.expr [.atom "fp.isNaN", x]) a b = (do pure (.FPToBV w sg (← rd m) (← rd x))) := by
  simp only [readIte, h]

theorem read_emptyset (c : Ctx) (m : Nat) (t : Sexp) :
    readExpr c (m + 1) (.expr [.atom "as", .atom "emptyset", t]) =
      (do pure (.FiniteSet [] (← tyRead c t))) := by
  cases t with
  | atom => rfl
  | expr l => cases l <;> rfl

theorem read_bagempty (c : Ctx) (m : Nat) (t : Sexp) :
    readExpr c (m + 1) (.expr [.atom "as", .atom "bag.empty", t]) =
      (do pure (.FiniteBag [] (← tyRead c t))) := by
  cases t with
  | atom => rfl
  | expr l => cases l <;> rfl

theorem read_singleton (c : Ctx) (m : Nat) (e k : Sexp) :
    readExpr c (m + 1) (.expr [.atom "bag.singleton", e, k]) =
      match c.elem with
      | some t => do pure (.FiniteBag [.ExprPair (← readExpr c m e) (← readExpr c m k)] t)
      | none => .error "a bag of one element of an unknown sort" := rfl

theorem read_const (c : Ctx) (m : Nat) (k v d : Sexp) :
    readExpr c (m + 1) (.expr [.expr [.atom "as", .atom "const", .expr [.atom "Array", k, v]], d]) =
      (do pure (.FiniteMap [] (← readExpr c m d) (← tyRead c k) (← tyRead c v))) := rfl

theorem read_insert_many (c : Ctx) (m : Nat) (a e e' : Sexp) (es : List Sexp) :
    readExpr c (m + 1) (.expr (.atom "insert" :: a :: e :: e' :: es)) =
      (do
        (e' :: es).foldlM (fun acc x => do pure (.SetAdd acc (← readExpr c m x)))
          (.SetAdd (← readExpr c m a) (← readExpr c m e))) := rfl

theorem foldlM_setAdd (rd : Sexp → Except String Expr) : ∀ (xs : List Sexp) (ys : List Expr)
    (acc : Expr), xs.mapM rd = .ok ys →
    xs.foldlM (fun acc x => do pure (Expr.SetAdd acc (← rd x))) acc = .ok (ys.foldl .SetAdd acc)
  | [], ys, acc, h => by
    change Except.ok [] = Except.ok ys at h
    injection h with h; subst h; rfl
  | x :: xs, ys, acc, h => by
    rw [List.mapM_cons] at h
    rcases hx : rd x with ex | ex <;> rw [hx] at h
    · exact absurd h (by intro h; cases h)
    rcases hxs : xs.mapM rd with exs | exs <;> rw [hxs] at h
    · exact absurd h (by intro h; cases h)
    cases h
    rw [List.foldlM_cons]
    simp only [hx]
    exact foldlM_setAdd rd xs exs _ hxs

theorem read_inserts (c : Ctx) (m : Nat) (b : Sexp) (B : Expr) (xs : List Sexp) (ys : List Expr)
    (hb : readExpr c m b = .ok B) (hxs : xs.mapM (readExpr c m) = .ok ys) (hne : xs ≠ []) :
    readExpr c (m + 1) (inserts b xs) = .ok (ys.foldl .SetAdd B) := by
  match xs, hne with
  | [x], _ =>
    rw [inserts.eq_2 _ _ (by simp), read_SetAdd, hb]
    rw [List.mapM_cons] at hxs
    rcases hx : readExpr c m x with ex | ex <;> rw [hx] at hxs
    · exact absurd hxs (by intro h; cases h)
    change Except.ok [ex] = Except.ok ys at hxs
    injection hxs with h; subst h; rfl
  | x :: y :: zs, _ =>
    rw [List.mapM_cons] at hxs
    rcases hx : readExpr c m x with ex | ex <;> rw [hx] at hxs
    · exact absurd hxs (by intro h; cases h)
    rcases hzs : (y :: zs).mapM (readExpr c m) with ezs | ezs <;> rw [hzs] at hxs
    · exact absurd hxs (by intro h; cases h)
    cases hxs
    rw [inserts.eq_2 _ _ (by simp), read_insert_many, hb, hx]
    exact foldlM_setAdd _ (y :: zs) ezs _ hzs

theorem ty_sizeOf_pos (t : Ty) : 1 ≤ sizeOf t := by
  cases t <;> simp <;> omega

theorem printExprs_ne {N : Names} {e : Expr} {es : List Expr} {ss : List Sexp}
    (h : printExprs N (e :: es) = some ss) : ss ≠ [] := by
  rintro rfl; exact absurd (printExprs_nil h) (by simp)

/-- What holds of a bag, of every union and of every conditional holds of the unions of the
bag. -/
theorem unionsFrom_of {α : Type} (o : UnionOps α) (P : α → Prop) (hu : ∀ a b, P (o.union a b))
    (hi : ∀ i a b, P (o.ite i a b)) : ∀ (bag : α) (xs : List (List Bool × α × α)), P bag →
      P (unionsFrom o bag xs)
  | _, [], h => h
  | _, (_, _, _) :: xs, _ => unionsFrom_of o P hu hi _ xs (by split <;> first | exact hu _ _ | exact hi _ _ _)

theorem fuel_succ {n k : Nat} (h : k < n) : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩

end Inox.InputPrint
