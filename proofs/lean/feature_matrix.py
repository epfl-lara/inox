#!/usr/bin/env python3
# Copyright 2009-2026 EPFL, Lausanne
"""Combinatorial SMT-LIB 3 feature matrix generator for Inox certificates.

Covers `Ty × Expr × theories × (function-types partial|total)` (and `function-equality` modes
where functions appear), explicitly excluding `GenericValue` (out of scope for certificates).

    feature_matrix.py                check the matrix and print a summary
    feature_matrix.py --check        same as default; exits non-zero on validation errors
    feature_matrix.py --write DIR    emit one `.smt3` script per matrix cell into DIR
    feature_matrix.py --json         print the matrix metadata as JSON

The emitted `.smt3` scripts use the exact syntax accepted by `inox.smtlib3.Parser` and
`proofs/lean/answers.sh`, so they can be fed directly to `inox --solvers=smt-cvc5` with
`(get-proof)` without slowing down default CI.
"""
import argparse
import json
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent.parent

FUNCTION_TYPES = ("partial", "total")
FUNCTION_EQUALITIES = ("none", "intensional", "extensional")

# Each entry: (name, theory, tys, exprs, declarations_and_assertions, eq_modes)
# `GenericValue` is intentionally excluded (out of scope).
MATRIX_CASES = [
    (
        "core-bool",
        "core",
        ("BooleanType",),
        ("Variable", "BooleanLiteral", "Not", "And", "Or", "Implies", "Equals", "IfExpr", "Let"),
        """(declare-const a Bool)
(declare-const b Bool)
(assert (not (= (let ((c (and a b))) (ite c b (=> a (or (not a) b)))) true)))""",
        ("none",),
    ),
    (
        "core-error-assume",
        "core",
        ("IntegerType", "BooleanType"),
        ("Assume", "Error", "IntegerLiteral", "GreaterThan"),
        """(declare-const x Int)
(assert (> x 0))
(assert (not (assume (> x 0) (> x 0))))""",
        ("none",),
    ),
    (
        "arith-int",
        "arithmetic",
        ("IntegerType", "BooleanType"),
        ("IntegerLiteral", "Plus", "Minus", "UMinus", "Times", "Division", "Modulo",
         "LessThan", "GreaterThan", "LessEquals", "GreaterEquals"),
        """(declare-const x Int)
(declare-const y Int)
(assert (and (>= x 1) (<= y 1)))
(assert (not (= (+ (- (* x 2) (- y)) y) (+ (* 2 x) (* 2 y)))))""",
        ("none",),
    ),
    (
        "arith-real",
        "real",
        ("RealType", "BooleanType"),
        ("FractionLiteral", "Plus", "Minus", "Times", "Division", "LessEquals"),
        """(declare-const r Real)
(assert (not (= (+ r 0.5) (/ (+ (* 2.0 r) 1.0) 2.0))))""",
        ("none",),
    ),
    (
        "bitvectors-unsigned-signed",
        "bitvectors",
        ("BVType", "IntegerType", "BooleanType"),
        ("BVLiteral", "BVNot", "BVAnd", "BVOr", "BVXor", "BVShiftLeft", "BVAShiftRight",
         "BVLShiftRight", "BVNarrowingCast", "BVWideningCast", "BVUnsignedToSigned",
         "BVSignedToUnsigned", "BVToInt", "IntToBV", "Remainder"),
        """(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 8))
(assert (not (= ((_ extract 7 0) ((_ zero_extend 8) (bvand x (bvor x y)))) x)))""",
        ("none",),
    ),
    (
        "strings-chars-unit",
        "strings",
        ("StringType", "CharType", "UnitType", "IntegerType", "BooleanType"),
        ("StringLiteral", "StringConcat", "SubString", "StringLength",
         "CharLiteral", "UnitLiteral", "UninterpretedCall"),
        """(declare-const s String)
(declare-const c Char)
(declare-const u UnitTuple)
(declare-const v UnitTuple)
(declare-fun f (UnitTuple) Int)
(assert (or (not (= (str.len (str.++ s "a")) (+ (str.len s) 1)))
            (not (= (f u) (f v)))
            (and (= c (! #x0041 :char)) (= c (! #x0042 :char)))))""",
        ("none",),
    ),
    (
        "floating-point-rounding",
        "floating-point",
        ("FPType", "RoundingModeType", "RealType", "BVType", "BooleanType"),
        ("FPLiteral", "RoundNearestTiesToEven", "RoundNearestTiesToAway",
         "RoundTowardPositive", "RoundTowardNegative", "RoundTowardZero",
         "FPEquals", "FPAdd", "FPSub", "FPUMinus", "FPMul", "FPDiv", "FPFMA",
         "FPAbs", "FPMax", "FPMin", "FPRound", "Sqrt", "FPCast", "FPFromBinary",
         "FPToBV", "FPToReal", "FPLessThan", "FPGreaterThan", "FPLessEquals",
         "FPGreaterEquals", "FPIsZero", "FPIsInfinite", "FPIsNaN",
         "FPIsNegative", "FPIsPositive", "FPIsNormal", "FPIsSubnormal"),
        """(assert (not (fp.eq (fp.neg (fp.neg (fp #b0 #x7f #b00000000000000000000000)))
                      (fp #b0 #x7f #b00000000000000000000000))))""",
        ("none",),
    ),
    (
        "adt-and-type-parameter",
        "adt",
        ("ADTType", "TypeParameter", "IntegerType", "BooleanType"),
        ("ADT", "IsConstructor", "ADTSelector", "FunctionInvocation"),
        """(declare-datatypes ((Nat 0)) (((Z) (S (p Nat)))))
(declare-sort Elem 0)
(define-fun idElem ((e Elem)) Elem e)
(declare-const n Nat)
(declare-const e Elem)
(assert (not (and (= (p (S n)) n) ((_ is S) (S n)) (= (idElem e) e))))""",
        ("none",),
    ),
    (
        "tuples-and-sigma",
        "tuples",
        ("TupleType", "SigmaType", "IntegerType", "BooleanType"),
        ("Tuple", "TupleSelect", "Equals"),
        """(declare-const p (Tuple Int Bool))
(declare-const s (Tuple (! Int :var k :restrict (> k 0)) Bool))
(assert (not (and (= p (tuple ((_ tuple.select 0) p) ((_ tuple.select 1) p)))
                  (> ((_ tuple.select 0) s) 0))))""",
        ("none",),
    ),
    (
        "sets-basic",
        "sets",
        ("SetType", "IntegerType", "BooleanType"),
        ("FiniteSet", "SetAdd", "ElementOfSet", "SubsetOf",
         "SetIntersection", "SetUnion", "SetDifference"),
        """(declare-const s (Set Int))
(declare-const t (Set Int))
(declare-const x Int)
(assert (or (not (subset (intersection s t) (union s t)))
            (member x (setminus s (insert s x)))
            (member x (as emptyset Int))))""",
        ("none",),
    ),
    (
        "bags-basic",
        "bags",
        ("BagType", "IntegerType", "BooleanType"),
        ("FiniteBag", "BagAdd", "MultiplicityInBag",
         "BagIntersection", "BagUnion", "BagDifference"),
        """(declare-const b (Bag Int))
(declare-const x Int)
(assert (not (= (bag.multiplicity x (bag.insert b x))
                (+ (bag.multiplicity x b) 1))))""",
        ("none",),
    ),
    (
        "maps-basic",
        "maps",
        ("MapType", "SetType", "IntegerType", "BooleanType"),
        ("FiniteMap", "MapApply", "MapUpdated", "MapMerge"),
        """(declare-const m (Array Int Int))
(declare-const k (Array Int Int))
(declare-const s (Set Int))
(declare-const x Int)
(assert (or (not (= (select (store m x 1) x) 1))
            (not (= (select ((as const (Array Int Int)) 0) x) 0))
            (and (not (member x s)) (not (= (select (map.merge s m k) x) (select k x))))))""",
        ("none",),
    ),
    (
        "functions-and-pi",
        "functions",
        ("FunctionType", "PiType", "RefinementType", "IntegerType", "BooleanType"),
        ("Lambda", "Application", "FunctionInvocation", "Equals"),
        """(define-fun applyInt ((f (-> Int Int)) (x Int)) Int (f x))
(declare-const y Int)
(assert (not (= (applyInt (lambda ((z Int)) (+ z 1)) y) (+ y 1))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "functions-extensional-sets",
        "functions",
        ("FunctionType", "SetType", "IntegerType", "BooleanType"),
        ("Lambda", "Application", "ExtEquals", "ExtElementOfSet", "ExtSubsetOf"),
        """(declare-const f (-> Int Int))
(assert (not (= (lambda ((x Int)) (+ x 1)) (lambda ((z Int)) (+ 1 z)))))""",
        ("extensional",),
    ),
    (
        "quantifiers-and-propositions",
        "quantifiers",
        ("PropType", "IntegerType", "BooleanType"),
        ("Forall", "PropAnd", "PropOr", "PropImplies", "PropNot",
         "PropEquals", "PropIf", "PropAssume"),
        """(declare-const x Int)
(assert (and (forall ((n Int)) (=> (>= n 0) (>= (+ n 1) 1)))
             (not (=> (>= x 0) (>= (+ x 1) 1)))))""",
        ("none",),
    ),
    (
        "quotient-sorts",
        "quotients",
        ("ADTType", "RefinementType", "IntegerType", "BooleanType"),
        ("ADT", "ADTSelector", "FunctionInvocation", "Equals", "Times", "GreaterThan"),
        """(declare-datatype Ratio ((ratio (num Int) (den (! Int :var d :restrict (> d 0))))))
(declare-datatype Frac ((frac (rep Ratio))))
(define-fun same ((a Ratio) (b Ratio)) Bool (= (* (num a) (den b)) (* (num b) (den a))))
(datatype-equality Frac same)
(declare-const a Frac)
(declare-const b Frac)
(assert (and (= (num (rep a)) 1) (= (den (rep a)) 2)
             (= (num (rep b)) 2) (= (den (rep b)) 4)
             (not (= a b))))""",
        ("none",),
    ),
    (
        "higher-order-functions",
        "functions",
        ("FunctionType", "IntegerType", "BooleanType"),
        ("Lambda", "Application", "FunctionInvocation", "Plus", "Equals"),
        """(define-fun compose ((f (-> Int Int)) (g (-> Int Int))) (-> Int Int)
  (lambda ((x Int)) (f (g x))))
(define-fun mkAdd ((k Int)) (-> Int Int)
  (lambda ((y Int)) (+ k y)))
(declare-const z Int)
(assert (not (= (@ (compose (mkAdd 1) (mkAdd 2)) z) (+ z 3))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "let-bound-refinements",
        "refinements",
        ("RefinementType", "IntegerType", "BooleanType"),
        ("Let", "Variable", "IntegerLiteral", "Plus", "GreaterThan",
         "FunctionInvocation", "Equals"),
        """(define-fun incPos ((x (! Int :var v :restrict (let ((a!0 (+ v 1)) (b!0 1)) (> a!0 b!0)))))
  (! Int :var r :restrict (let ((z!0 (+ r 1))) (> z!0 1)))
  (+ x 1))
(declare-const n Int)
(assert (and (> n 0) (not (= (incPos n) (+ n 1)))))""",
        ("none",),
    ),
    (
        "finite-key-maps",
        "maps",
        ("MapType", "BooleanType", "IntegerType", "BVType"),
        ("FiniteMap", "MapApply", "MapUpdated", "Equals",
         "BooleanLiteral", "IntegerLiteral", "BVLiteral"),
        """(declare-const m1 (Array Bool Int))
(declare-const m2 (Array Bool Int))
(declare-const mb (Array (_ BitVec 2) Int))
(assert (or (not (= (store (store m1 true 1) false 2) (store (store m2 false 2) true 1)))
            (and (= (select mb #b00) 0) (= (select mb #b01) 0)
                 (= (select mb #b10) 0) (= (select mb #b11) 0)
                 (not (= mb ((as const (Array (_ BitVec 2) Int)) 0))))))""",
        ("none",),
    ),
    (
        "quotients-lambda-captures",
        "quotients",
        ("ADTType", "RefinementType", "FunctionType", "IntegerType", "BooleanType"),
        ("ADT", "ADTSelector", "Lambda", "Application", "FunctionInvocation",
         "Equals", "Plus", "Times", "GreaterThan"),
        """(declare-datatype Ratio ((ratio (num Int) (den (! Int :var d :restrict (> d 0))))))
(declare-datatype Frac ((frac (rep Ratio))))
(define-fun same ((a Ratio) (b Ratio)) Bool (= (* (num a) (den b)) (* (num b) (den a))))
(datatype-equality Frac same)
(define-fun scale ((k Int) (q Frac)) (-> Int Int)
  (lambda ((x Int)) (+ (* k x) (num (rep q)))))
(declare-const a Frac)
(declare-const b Frac)
(declare-const k Int)
(declare-const x Int)
(assert (and (= (num (rep a)) 1) (= (den (rep a)) 2)
             (= (num (rep b)) 2) (= (den (rep b)) 4)
             (= a b)
             (not (= (@ (scale k a) x) (+ (* k x) (num (rep a)))))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "refined-uninterpreted-calls",
        "refinements",
        ("RefinementType", "IntegerType", "BooleanType"),
        ("UninterpretedCall", "FunctionInvocation", "GreaterThan", "GreaterEquals", "Equals"),
        """(declare-fun g ((! Int :var x :restrict (> x 0))) (! Int :var r :restrict (>= r 0)))
(define-fun h ((x (! Int :var v :restrict (> (g v) 0)))) Int (g x))
(declare-const a Int)
(assert (and (> a 0) (> (g a) 0) (not (= (h a) (g a)))))""",
        ("none",),
    ),
    (
        "scalar-refinement-literals",
        "refinements",
        ("RefinementType", "UnitType", "CharType", "RealType", "BVType",
         "FPType", "RoundingModeType", "StringType", "BooleanType"),
        ("UnitLiteral", "CharLiteral", "FractionLiteral", "BVLiteral", "FPLiteral",
         "RoundNearestTiesToEven", "StringLiteral", "Equals", "FPEquals", "StringLength"),
        """(declare-const u (! UnitTuple :var v :restrict (= v tuple.unit)))
(declare-const c (! Char :var v :restrict (= v (! #x0041 :char))))
(declare-const r (! Real :var v :restrict (= v (/ 1 2))))
(declare-const b (! (_ BitVec 4) :var v :restrict (= v #b0101)))
(declare-const f (! Float32 :var v :restrict (fp.eq v (fp #b0 #b01111111 #b00000000000000000000000))))
(declare-const m (! RoundingMode :var v :restrict (= v roundNearestTiesToEven)))
(declare-const s (! String :var v :restrict (= (str.len v) 1)))
(assert (not (= u tuple.unit)))""",
        ("none",),
    ),
    (
        "polymorphic-bags-and-functions",
        "bags",
        ("BagType", "ADTType", "TypeParameter", "IntegerType", "BooleanType"),
        ("FiniteBag", "BagAdd", "BagUnion", "ADT", "ADTSelector",
         "IsConstructor", "FunctionInvocation", "IfExpr", "Equals"),
        """(declare-datatypes (T) ((L (Nil) (Cons (hd T) (tl (L T))))))
(define-fun (par (T) (emptyBag () (Bag T) (as bag.empty T))))
(define-fun-rec (par (T) (toBag ((xs (L T))) (Bag T)
  (ite (is-Nil xs) (as emptyBag (Bag T)) (bag.insert (toBag (tl xs)) (hd xs))))))
(declare-const xs (L Int))
(assert (not (= (toBag xs) (bag.union (toBag xs) (as emptyBag (Bag Int))))))""",
        ("none",),
    ),
    (
        "abstract-sort-unused-variable",
        "adt",
        ("TypeParameter", "FunctionType", "ADTType", "BooleanType"),
        ("Variable", "UninterpretedCall", "ADT", "Equals"),
        """(declare-sort Abs 0)
(declare-fun idAbs (Abs) Abs)
(declare-const a Abs)
(declare-const unusedPred (-> Abs Bool))
(assert (not (= (idAbs a) (idAbs a))))""",
        ("none",),
    ),
    (
        "error-in-refinement",
        "refinements",
        ("RefinementType", "IntegerType", "BooleanType"),
        ("Error", "IfExpr", "GreaterThan", "IntegerLiteral", "FunctionInvocation", "Equals"),
        """(define-fun checked ((x (! Int :var v :restrict (ite (> v 0) true (error "neg" Bool))))) Int x)
(declare-const n Int)
(assert (and (> n 0) (not (= (checked n) n))))""",
        ("none",),
    ),
    (
        "bv-signed-unsigned-conversions",
        "bitvectors",
        ("BVType", "IntegerType", "BooleanType"),
        ("BVLiteral", "BVUnsignedToSigned", "BVSignedToUnsigned", "BVToInt",
         "IntToBV", "BVWideningCast", "BVNarrowingCast", "Division",
         "Remainder", "Modulo", "LessThan", "Equals"),
        """(declare-const x (_ BitVec 8))
(declare-const y (! (_ BitVec 8) :unsigned))
(assert (not (= ((_ extract 7 0) ((_ sign_extend 8) ((_ int2bv 8) (bv2nat y))))
                ((_ int2bv 8) (bv2nat y)))))""",
        ("none",),
    ),
    (
        "quotients-in-maps-and-sets",
        "quotients",
        ("ADTType", "RefinementType", "MapType", "SetType", "IntegerType", "BooleanType"),
        ("ADT", "ADTSelector", "FiniteMap", "MapApply", "MapUpdated",
         "FiniteSet", "SetAdd", "ElementOfSet", "FunctionInvocation",
         "Equals", "Times", "GreaterThan"),
        """(declare-datatype Ratio ((ratio (num Int) (den (! Int :var d :restrict (> d 0))))))
(declare-datatype Frac ((frac (rep Ratio))))
(define-fun same ((a Ratio) (b Ratio)) Bool (= (* (num a) (den b)) (* (num b) (den a))))
(datatype-equality Frac same)
(declare-const a Frac)
(declare-const b Frac)
(declare-const m (Array Frac Int))
(declare-const s (Set Frac))
(assert (and (= a b)
             (member a (insert s b))
             (not (= (select (store m a 1) b) 1))))""",
        ("none",),
    ),
    (
        "nested-tuples-sigma-and-pi",
        "tuples",
        ("TupleType", "SigmaType", "PiType", "RefinementType", "IntegerType", "BooleanType"),
        ("Tuple", "TupleSelect", "Let", "Variable", "Plus", "GreaterThan", "Equals"),
        """(declare-const s (Tuple (! Int :var k :restrict (let ((m!0 (+ k 1))) (> m!0 1)))
                                (Tuple Int Bool)))
(assert (not (> ((_ tuple.select 0) s) 0)))""",
        ("none",),
    ),
    (
        "bag-refined-elements",
        "bags",
        ("BagType", "RefinementType", "IntegerType", "BooleanType"),
        ("FiniteBag", "BagAdd", "MultiplicityInBag", "BagIntersection",
         "BagUnion", "BagDifference", "GreaterEquals", "Plus", "Equals"),
        """(declare-const b (Bag (! Int :var e :restrict (>= e 0))))
(declare-const x (! Int :var v :restrict (>= v 0)))
(assert (not (= (bag.multiplicity x (bag.difference (bag.insert b x) b)) 1)))""",
        ("none",),
    ),
    (
        "quotient-key-counts-maps",
        "quotients",
        ("ADTType", "RefinementType", "MapType", "IntegerType", "BooleanType"),
        ("ADT", "ADTSelector", "FiniteMap", "MapApply", "MapUpdated",
         "FunctionInvocation", "Equals", "Times", "GreaterThan", "IntegerLiteral"),
        """(declare-datatype Ratio ((ratio (num Int) (den (! Int :var d :restrict (> d 0))))))
(declare-datatype Frac ((frac (rep Ratio))))
(define-fun same ((a Ratio) (b Ratio)) Bool (= (* (num a) (den b)) (* (num b) (den a))))
(datatype-equality Frac same)
(declare-const a Frac)
(declare-const b Frac)
(declare-const m (Array Frac Bool))
(assert (and (= (num (rep a)) 1) (= (den (rep a)) 2)
             (= (num (rep b)) 2) (= (den (rep b)) 4)
             (= a b)
             (not (= (select (store (store m a true) b false) a) false))))""",
        ("none",),
    ),
    (
        "finite-key-map-unit-and-bool",
        "maps",
        ("MapType", "UnitType", "BooleanType", "TupleType", "IntegerType"),
        ("FiniteMap", "MapApply", "MapUpdated", "UnitLiteral", "Tuple",
         "BooleanLiteral", "IntegerLiteral", "Equals"),
        """(declare-const mu1 (Array UnitTuple Int))
(declare-const mu2 (Array UnitTuple Int))
(declare-const mt (Array (Tuple Bool Bool) Int))
(assert (or (and (= (select mu1 tuple.unit) (select mu2 tuple.unit)) (not (= mu1 mu2)))
            (and (= (select mt (tuple true true)) 0) (= (select mt (tuple true false)) 0)
                 (= (select mt (tuple false true)) 0) (= (select mt (tuple false false)) 0)
                 (not (= mt ((as const (Array (Tuple Bool Bool) Int)) 0))))))""",
        ("none",),
    ),
    (
        "refined-uninterpreted-domain-and-result",
        "refinements",
        ("RefinementType", "IntegerType", "BooleanType"),
        ("UninterpretedCall", "GreaterThan", "GreaterEquals", "LessEquals",
         "IntegerLiteral", "Equals", "Implies"),
        """(declare-fun rf ((! Int :var x :restrict (> x 0))) (! Int :var r :restrict (>= r 0)))
(declare-const a Int)
(declare-const b Int)
(assert (or (and (> a 0) (not (>= (rf a) 0)))
            (and (<= b 0) (not (=> (>= (rf b) 0) (>= (rf b) 0))))))""",
        ("none",),
    ),
    (
        "error-in-nested-refinements",
        "refinements",
        ("RefinementType", "IntegerType", "BooleanType"),
        ("Error", "Let", "Assume", "IfExpr", "GreaterThan", "Plus",
         "IntegerLiteral", "BooleanLiteral", "FunctionInvocation", "Equals"),
        """(define-fun guardPos ((x (! Int :var v :restrict
  (let ((w!0 (+ v 1))) (ite (> w!0 1) true (error "non-pos" Bool)))))) Int
  (assume (> x 0) x))
(declare-const n Int)
(assert (and (> n 0) (not (= (guardPos n) n))))""",
        ("none",),
    ),
    (
        "fraction-and-nan-literal-eq",
        "floating-point",
        ("RealType", "FPType", "BooleanType"),
        ("FractionLiteral", "FPLiteral", "FPIsNaN", "Equals"),
        """(assert (or (not (= (/ 1 2) (/ 2 4)))
            (not (and (fp.isNaN (fp #b0 #b11111111 #b10000000000000000000000))
                      (fp.isNaN (fp #b1 #b11111111 #b01000000000000000000000))
                      (= (fp #b0 #b11111111 #b10000000000000000000000)
                         (fp #b1 #b11111111 #b01000000000000000000000))))))""",
        ("none",),
    ),
    (
        "prop-quantifiers-nested",
        "quantifiers",
        ("PropType", "IntegerType", "BooleanType"),
        ("Forall", "PropAnd", "PropOr", "PropImplies", "PropNot",
         "PropEquals", "PropIf", "PropAssume", "GreaterEquals", "Plus", "IntegerLiteral"),
        """(declare-const x Int)
(declare-const y Int)
(assert (and (forall ((n Int))
               (forall ((m Int))
                 (=> (and (>= n 0) (>= m 0)) (>= (+ n m) 0))))
             (not (=> (and (>= x 0) (>= y 0)) (>= (+ x y) 0)))))""",
        ("none",),
    ),
    (
        "outside-sets-extensional",
        "sets",
        ("SetType", "FunctionType", "IntegerType", "BooleanType"),
        ("FiniteSet", "SetAdd", "ElementOfSet", "SubsetOf", "SetIntersection",
         "SetUnion", "SetDifference", "Lambda", "ExtElementOfSet", "ExtSubsetOf"),
        """(declare-const s (Set (-> Int Int)))
(declare-const f (-> Int Int))
(assert (and (not (member f s))
             (member f (setminus s (insert (as emptyset (-> Int Int)) (lambda ((x Int)) x))))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "quotient-lambda-capture-tuple-hof",
        "quotients",
        ("ADTType", "RefinementType", "FunctionType", "TupleType", "IntegerType", "BooleanType"),
        ("ADT", "ADTSelector", "Tuple", "TupleSelect", "Lambda", "Application",
         "FunctionInvocation", "Equals", "Plus", "Times", "GreaterThan"),
        """(declare-datatype Ratio ((ratio (num Int) (den (! Int :var d :restrict (> d 0))))))
(declare-datatype Frac ((frac (rep Ratio))))
(define-fun same ((a Ratio) (b Ratio)) Bool (= (* (num a) (den b)) (* (num b) (den a))))
(datatype-equality Frac same)
(define-fun pack ((q Frac)) (Tuple Frac (-> Int Int))
  (tuple q (lambda ((x Int)) (+ x (num (rep q))))))
(declare-const a Frac)
(declare-const x Int)
(assert (not (= (@ ((_ tuple.select 1) (pack a)) x) (+ x (num (rep a))))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "guarded-unint-refinement-chain",
        "refinements",
        ("RefinementType", "TupleType", "IntegerType", "BooleanType"),
        ("UninterpretedCall", "FunctionInvocation", "Tuple", "TupleSelect",
         "GreaterThan", "GreaterEquals", "And", "Not", "Equals"),
        """(declare-fun g ((! Int :var x :restrict (> x 0))) (! Int :var r :restrict (>= r 0)))
(declare-fun h ((! Int :var y :restrict (>= y 0))) (! Int :var s :restrict (> s 0)))
(define-fun pair ((x (! Int :var v :restrict (> v 0)))) (Tuple Int Int)
  (tuple (g x) (h (g x))))
(declare-const a Int)
(assert (and (> a 0) (not (and (>= ((_ tuple.select 0) (pair a)) 0)
                                (> ((_ tuple.select 1) (pair a)) 0)))))""",
        ("none",),
    ),
    (
        "transitive-congruence-hof-adt",
        "adt",
        ("ADTType", "FunctionType", "TupleType", "IntegerType", "BooleanType"),
        ("ADT", "ADTSelector", "Tuple", "TupleSelect", "Lambda", "Application",
         "FunctionInvocation", "Equals", "Plus", "And", "Not"),
        """(declare-datatypes ((Box 0)) (((MkBox (unbox Int)))))
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(define-fun step ((f (-> Int Int)) (x Int)) Int (f (unbox (MkBox x))))
(assert (and (= a b) (= b c)
             (not (= (tuple (MkBox a) (step (lambda ((z Int)) (+ z 1)) a))
                     (tuple (MkBox c) (+ c 1))))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "called-predicate-existential-witness",
        "quantifiers",
        ("PropType", "ADTType", "RefinementType", "IntegerType", "BooleanType"),
        ("Forall", "PropNot", "PropAnd", "FunctionInvocation", "ADT", "ADTSelector",
         "GreaterEquals", "Equals"),
        """(declare-datatypes ((Wrap 0)) (((MkWrap (val (! Int :var v :restrict (>= v 0)))))))
(define-fun isPos ((w Wrap)) Bool (>= (val w) 0))
(declare-const n Int)
(assert (and (>= n 0)
             (not (exists ((w Wrap)) (and (isPos w) (= (val w) n))))))""",
        ("none",),
    ),
    (
        "disjunctive-blockers-sets-maps",
        "sets",
        ("SetType", "MapType", "ADTType", "IntegerType", "BooleanType"),
        ("FiniteSet", "SetAdd", "ElementOfSet", "FiniteMap", "MapApply",
         "MapUpdated", "MapMerge", "ADT", "ADTSelector", "IsConstructor",
         "IfExpr", "Or", "And", "Not", "Equals"),
        """(declare-datatypes ((Opt 0)) (((None) (Some (get Int)))))
(declare-const s (Set Int))
(declare-const m (Array Int Int))
(declare-const k (Array Int Int))
(declare-const o Opt)
(declare-const x Int)
(assert (or (and (is-Some o) (= (get o) x) (not (member x (insert s (get o)))))
            (and (not (is-Some o)) (not (is-None o)))
            (and (member x s)
                 (not (= (select (map.merge s (store m x 1) k) x)
                         (ite (member x s) 1 (select k x)))))))""",
        ("none",),
    ),
    (
        "drop-inhabty-prop-pi-sigma",
        "quantifiers",
        ("PropType", "RefinementType", "FunctionType", "PiType", "SigmaType",
         "MapType", "TupleType", "IntegerType", "BooleanType"),
        ("Forall", "PropImplies", "PropAnd", "PropNot", "Lambda", "Application",
         "TupleSelect", "MapApply", "MapUpdated", "BooleanLiteral",
         "IntegerLiteral", "GreaterEquals", "Equals"),
        """(declare-const x Int)
(declare-const m (Array Int Bool))
(declare-const p (Tuple (! Int :var k :restrict (>= k 0)) Bool))
(assert (and (forall ((q Bool) (u (! Int :var v :restrict (= v v)))
                      (f (-> (! Int :var a) (! Int :var r :restrict (= r r))))
                      (t (Tuple (! Int :var w) Bool))
                      (n (Array Int Int)))
               (=> (and (>= x 0) (not (not true)))
                   (= (select (store m x true) x) (@ (lambda ((z Int)) true) ((_ tuple.select 0) p)))))
             (>= x 0)
             (not (= (select (store m x true) x) true))))""",
        FUNCTION_EQUALITIES,
    ),
    (
        "quotient-count-bisim-bag-map",
        "quotients",
        ("ADTType", "RefinementType", "BagType", "MapType", "BooleanType",
         "BVType", "IntegerType"),
        ("ADT", "ADTSelector", "FiniteBag", "BagAdd", "MultiplicityInBag",
         "FiniteMap", "MapApply", "MapUpdated", "FunctionInvocation",
         "BVLiteral", "Times", "GreaterThan", "GreaterEquals", "Equals"),
        """(declare-datatype Ratio ((ratio (num Int) (den (! Int :var d :restrict (> d 0))))))
(declare-datatype Frac ((frac (rep Ratio))))
(define-fun same ((a Ratio) (b Ratio)) Bool (= (* (num a) (den b)) (* (num b) (den a))))
(datatype-equality Frac same)
(declare-const a Frac)
(declare-const b Frac)
(declare-const bg (Bag (! Int :var e :restrict (>= e 0))))
(declare-const mb (Array (_ BitVec 2) Bool))
(assert (and (= (num (rep a)) 1) (= (den (rep a)) 2)
             (= (num (rep b)) 2) (= (den (rep b)) 4)
             (= a b)
             (not (and (= (bag.multiplicity 0 (bag.insert bg 0))
                          (+ (bag.multiplicity 0 bg) 1))
                       (= (select (store mb #b01 true) #b01) true)))))""",
        ("none",),
    ),
    (
        "multi-bag-literal-in-refinement",
        "bags",
        ("BagType", "RefinementType", "IntegerType", "BooleanType"),
        ("FiniteBag", "BagUnion", "MultiplicityInBag", "FunctionInvocation",
         "Equals", "Plus", "IntegerLiteral"),
        """(define-fun hasTwo ((b (! (Bag Int) :var x :restrict
  (= x (bag.union (bag.union (as bag.empty Int) (bag.singleton 1 1)) (bag.singleton 2 1))))))
  Int
  (+ (bag.multiplicity 1 b) (bag.multiplicity 2 b)))
(declare-const b (Bag Int))
(assert (and (= b (bag.union (bag.union (as bag.empty Int) (bag.singleton 1 1)) (bag.singleton 2 1)))
             (not (= (hasTwo b) 2))))""",
        ("none",),
    ),
    (
        "lift-conn-left-assume-let",
        "refinements",
        ("RefinementType", "IntegerType", "BooleanType"),
        ("Assume", "Let", "And", "Or", "Not", "Implies", "Error",
         "Plus", "GreaterThan", "GreaterEquals", "BooleanLiteral", "IntegerLiteral"),
        """(declare-const x Int)
(declare-const y Int)
(assert (not (=> (and (assume (>= x 0) (> (+ x 1) 0)) (>= y 0))
                 (let ((s (+ x y)))
                   (or (and (>= s 0) (not (and false (error "dead" Bool))))
                       false)))))""",
        ("none",),
    ),
]


# The shapes of formulas that a quantifier over any type `@T@` may be in, whether it holds or fails:
# the checker accepts one at every type or misses a case. `p` is a predicate of the type.
QUANTIFIER_SHAPES = {
    "disjunct": ("(or (forall ((x @T@)) (p x)) q)", "(not q)", "(not (p c))"),
    "named-true": ("(= q (forall ((x @T@)) (p x)))", "q", "(not (p c))"),
    "named-false": ("(= q (forall ((x @T@)) (p x)))", "(not q)", "(forall ((y @T@)) (p y))"),
    "premise": ("(=> (forall ((x @T@)) (p x)) q)", "(not q)", "(forall ((y @T@)) (p y))"),
    "ground": ("(p c)", "(not (p d))", "(= c d)"),
    "holds": ("(forall ((x @T@)) (p x))", "(not (p c))"),
    "fails": ("(not (forall ((x @T@)) (p x)))", "(forall ((y @T@)) (p y))"),
    "body-disjunct": ("(forall ((x @T@)) (or (p x) q))", "(not q)", "(not (p c))"),
    # a quantifier of the body of another, which holds where the outer one is instantiated, or fails
    "nested-holds": ("(forall ((x @T@)) (or (p x) (forall ((y @T@)) (r x y))))", "(not (p c))", "(not (r c d))"),
    "nested-fails": ("(forall ((x @T@)) (or (p x) (not (forall ((y @T@)) (r x y)))))", "(not (p c))",
                     "(forall ((y @T@)) (r c y))"),
    # one whose body is only read where the operands before it fail, and one with a quantifier in the
    # body of the nested one, whose counterexample depends on that of the nested one
    "nested-known": ("(forall ((x @T@)) (or (p x) (not (forall ((y @T@)) (or (r x y) (not (forall ((z @T@)) "
                     "(=> (r x y) (r y z)))))))))", "(not (p c))", "(forall ((y @T@)) (r c y))"),
    "nested-twice": ("(forall ((x @T@)) (or (p x) (not (forall ((y @T@)) (ite (p y) (forall ((z @T@)) (r y z)) "
                     "(r x y))))))", "(not (p c))", "(forall ((y @T@) (z @T@)) (r y z))"),
}

# The types of the quantifiers of `QUANTIFIER_SHAPES`: name, type, its constructors in the semantics,
# and the declarations it needs.
QUANTIFIER_TYPES = [
    ("int", "Int", ("IntegerType",), ""),
    ("bool", "Bool", ("BooleanType",), ""),
    ("real", "Real", ("RealType",), ""),
    ("string", "String", ("StringType",), ""),
    ("bitvector", "(_ BitVec 8)", ("BVType",), ""),
    ("datatype", "Lst", ("ADTType", "IntegerType"),
     "(declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))"),
    ("instance", "(Box Int)", ("ADTType", "IntegerType"),
     "(declare-datatypes ((Box 1)) ((par (A) ((box (val A))))))"),
    ("tuple", "(Tuple Int Bool)", ("TupleType", "IntegerType", "BooleanType"), ""),
    ("set", "(Set Int)", ("SetType", "IntegerType"), ""),
    ("map", "(Array Int Int)", ("MapType", "IntegerType"), ""),
    ("function", "(-> Int Int)", ("FunctionType", "IntegerType"), ""),
    # types with reals inside, which SMT has more values of than Inox
    ("set-of-reals", "(Set Real)", ("SetType", "RealType"), ""),
    ("tuple-of-reals", "(Tuple Real Int)", ("TupleType", "RealType", "IntegerType"), ""),
    ("map-of-reals", "(Array Real Real)", ("MapType", "RealType"), ""),
    ("list-of-reals", "RLst", ("ADTType", "RealType"),
     "(declare-datatypes ((RLst 0)) (((rnil) (rcons (rhd Real) (rtl RLst)))))"),
    # types with function values inside, whose typings a quantifier asks for where not all functions are total: Inox rejects
    # those of sets of functions, and answers none of those of maps to functions
    ("tuple-of-functions", "(Tuple Int (-> Int Int))", ("TupleType", "IntegerType"), ""),
    ("tuple-of-reals-and-functions", "(Tuple Real (-> Int Int))", ("TupleType", "RealType", "IntegerType"), ""),
    ("list-of-functions", "FLst", ("ADTType", "IntegerType"),
     "(declare-datatypes ((FLst 0)) (((fnil) (fcons (fhd (-> Int Int)) (ftl FLst)))))"),
]


def quantifier_cases():
    """The cells of `QUANTIFIER_SHAPES` at each of `QUANTIFIER_TYPES`, as those of `MATRIX_CASES`."""
    for shape, formulas in QUANTIFIER_SHAPES.items():
        for name, ty, tys, decls in QUANTIFIER_TYPES:
            text = " ".join(formulas)
            exprs = ["Variable", "Application", "Not"]
            exprs += [e for e, s in (("Forall", "forall"), ("Or", "(or "), ("Implies", "(=> "),
                                     ("Equals", "(= ")) if s in text]
            body = [decls, "(declare-fun p (@T@) Bool)", "(declare-fun r (@T@ @T@) Bool)" if "(r " in text else "",
                    "(declare-const q Bool)",
                    "(declare-const c @T@)", "(declare-const d @T@)"]
            body += [f"(assert {f})" for f in formulas]
            yield (f"quantifier-{shape}-{name}", "quantified-types",
                   tuple(dict.fromkeys(tys + ("BooleanType", "FunctionType"))), tuple(exprs),
                   "\n".join(line for line in body if line).replace("@T@", ty), ("none",))


def balanced_sexps(text):
    """Return True if parentheses in `text` (ignoring comments/strings/quoted symbols) balance."""
    lines = [line.split(";", 1)[0] for line in text.splitlines()]
    stripped = "\n".join(lines)
    depth = 0
    for token in re.findall(r'"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()]+', stripped):
        if token == "(":
            depth += 1
        elif token == ")":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def semantics_types():
    text = (ROOT / "proofs" / "semantics" / "Inox" / "Semantics.lean").read_text(encoding="utf-8")
    m = re.search(r"^inductive Ty : Type where\n(.*?)^(?!\s*(\||/--|--|$))", text, re.S | re.M)
    if not m:
        sys.exit("feature_matrix: `inductive Ty` not found in Semantics.lean")
    return re.findall(r"^\s*\| (\w+)", m.group(1), re.M)


def semantics_exprs():
    text = (ROOT / "proofs" / "semantics" / "Inox" / "Semantics.lean").read_text(encoding="utf-8")
    m = re.search(r"^inductive Expr : Type where\n(.*?)^(?!\s*(\||/--|--|$))", text, re.S | re.M)
    if not m:
        sys.exit("feature_matrix: `inductive Expr` not found in Semantics.lean")
    return re.findall(r"^\s*\| (\w+)", m.group(1), re.M)


def build_cells():
    cells = []
    for name, theory, tys, exprs, body, eq_modes in [*MATRIX_CASES, *quantifier_cases()]:
        for ft in FUNCTION_TYPES:
            assume_checked = "true" if ft == "total" else "false"
            for eq in eq_modes:
                cell_name = f"{name}__{ft}__{eq}"
                lines = [
                    f"; Feature matrix cell: {cell_name}",
                    f"; Theory: {theory} | function-types: {ft} | function-equality: {eq}",
                    f"; Ty: {', '.join(tys)}",
                    f"; Expr: {', '.join(exprs)}",
                    f"(set-option :assume-checked {assume_checked})",
                    f"(set-option :function-equality {eq})",
                ]
                if theory == "quantifiers":
                    lines.append("(set-option :quantifiers propositional)")
                lines += [
                    "(set-info :status unsat)",
                    body.strip(),
                    "(check-sat)",
                    "",
                ]
                cells.append({
                    "name": cell_name,
                    "base": name,
                    "theory": theory,
                    "tys": list(tys),
                    "exprs": list(exprs),
                    "function_types": ft,
                    "function_equality": eq,
                    "script": "\n".join(lines),
                })
    return cells


def validate(cells):
    errors = []
    sem_tys = semantics_types()
    sem_exprs = semantics_exprs()
    seen_names = set()
    covered_tys = set()
    covered_exprs = set()

    for cell in cells:
        name = cell["name"]
        if name in seen_names:
            errors.append(f"duplicate cell name: {name}")
        seen_names.add(name)
        if "GenericValue" in name or "GenericValue" in cell["script"] or "GenericValue" in cell["tys"] or "GenericValue" in cell["exprs"]:
            errors.append(f"GenericValue must be excluded from feature matrix (found in {name})")
        if not balanced_sexps(cell["script"]):
            errors.append(f"unbalanced S-expression in cell {name}")
        for t in cell["tys"]:
            if t not in sem_tys:
                errors.append(f"unknown Ty {t} in cell {name}")
            covered_tys.add(t)
        for e in cell["exprs"]:
            if e not in sem_exprs:
                errors.append(f"unknown Expr {e} in cell {name}")
            covered_exprs.add(e)

    missing_tys = [t for t in sem_tys if t not in covered_tys]
    missing_exprs = [e for e in sem_exprs if e not in covered_exprs]
    if missing_tys:
        errors.append(f"Ty constructors missing from feature matrix: {missing_tys}")
    if missing_exprs:
        errors.append(f"Expr constructors missing from feature matrix: {missing_exprs}")

    return errors, sem_tys, sem_exprs, covered_tys, covered_exprs


def main():
    parser = argparse.ArgumentParser(description="Combinatorial certificate feature matrix generator")
    parser.add_argument("--check", action="store_true", help="validate matrix and exit non-zero on errors")
    parser.add_argument("--write", type=Path, metavar="DIR", help="write .smt3 scripts to DIR")
    parser.add_argument("--json", action="store_true", help="print summary as JSON")
    args = parser.parse_args()

    cells = build_cells()
    errors, sem_tys, sem_exprs, covered_tys, covered_exprs = validate(cells)
    theories = sorted({c["theory"] for c in cells})

    if args.write is not None and not errors:
        args.write.mkdir(parents=True, exist_ok=True)
        for cell in cells:
            (args.write / f"{cell['name']}.smt3").write_text(cell["script"], encoding="utf-8")

    summary = {
        "cells": len(cells),
        "cases": len({c["base"] for c in cells}),
        "theories": theories,
        "function_types": list(FUNCTION_TYPES),
        "function_equalities": list(FUNCTION_EQUALITIES),
        "ty_covered": len(covered_tys),
        "ty_total": len(sem_tys),
        "expr_covered": len(covered_exprs),
        "expr_total": len(sem_exprs),
        "generic_value_excluded": True,
        "errors": errors,
    }

    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print(
            f"feature_matrix: {summary['cells']} cells ({summary['cases']} base cases, "
            f"{len(theories)} theories, function-types={list(FUNCTION_TYPES)}), "
            f"Ty {summary['ty_covered']}/{summary['ty_total']}, "
            f"Expr {summary['expr_covered']}/{summary['expr_total']}, "
            f"GenericValue excluded"
        )
        if args.write is not None and not errors:
            print(f"feature_matrix: wrote {len(cells)} .smt3 files to {args.write}")

    for e in errors:
        print(f"feature_matrix: ERROR: {e}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
