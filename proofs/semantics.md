# Inox semantics

This file defines what an Inox expression means, independently of any proof
checker. Proofs of Inox's answers state their theorems against it: an UNSAT
answer means that no values of the free variables make the query evaluate to
`true`.

It is written to be read by people and by a code generator. Only the fenced
blocks tagged `inox-sem` are normative; the prose around them is commentary.
The generator (`inox.semantics.Codegen`) reads those blocks and writes the
semantics for each checker or tool that needs it: today, a Scala evaluator that
the tests compare with Inox's `RecursiveEvaluator`, and Lean definitions that
proofs are stated against. The language of the blocks
is described at the end of this file.

This version covers integers, Booleans, unit, characters, reals, strings,
bit-vectors, tuples, algebraic datatypes (with their invariants), recursive
functions, first-class functions, `let`, `if`, `assume` and
`error`, sets, bags and maps, quantifiers, and the uninterpreted functions of
models, floating point, and the dependent types (`PiType` and `SigmaType`).
`--function-equality=intensional`, which compares normalized lambdas, stays
outside the semantics.

## Evaluation with fuel

Evaluation is a function `eval P guarded fuel env e` of a program `P`, whether
it is guarded, an amount of fuel, an environment `env` that gives values to the free variables, and an
expression `e`. Its result is one of:

- `(Ok v)`: `e` evaluates to the value `v`;
- `Stuck`: evaluation fails, at an `error`, an assumption that doesn't hold,
  an invariant that doesn't hold, a division by zero, or a selector applied to
  a value built with another constructor;
- `OutOfFuel`: evaluation needs more fuel.

Fuel bounds the depth of nested function calls and applications: a call
evaluates the callee's body with one less fuel, and so does the application of
a first-class function, since a function stored in a value can apply itself,
and the call of an uninterpreted function, whose interpretation in a model can
call it again; nothing else consumes fuel. Inox has no
non-deterministic construct, so evaluation is a function, and more fuel never
changes a result other than `OutOfFuel`. An expression whose evaluation
diverges is one that runs out of fuel for every amount of fuel. Like one that
gets stuck, it has no value, and the two differ only where functions are
compared: comparing a function that diverges on some input diverges too. The
fuel a call needs is its rank, the measure that Inox's termination clauses
use.

Types play a role in three places only: a quantifier ranges over the values of
its parameters' types, so does the extensional equality of functions, and a
set, a bag or a map carries the types of its elements or of its keys and
values, as Inox's do, which is what tells two empty ones of different types
apart. The expressions below keep the types that these need, and evaluation
carries the types that the type parameters in scope stand for. The values of a type
parameter that nothing instantiates can only be compared for equality, so
they are read as integers: Inox's generic value `T#n` is the integer `n`.

```inox-sem
(datatype (List T)
  (Nil)
  (Cons (head T) (tail (List T))))

(datatype (Option T)
  (None)
  (Some (value T)))

(datatype (Result T)
  (Ok (value T))
  (Stuck)
  (OutOfFuel))
```

## Values

A value is an integer, a Boolean, the unit value, a character (its code), a
real (a fraction in lowest terms with a positive denominator), a string (the
list of its characters' codes), a bit-vector, a floating-point number, a
rounding mode, a tuple, a closure, a set, a
bag, a map, a constructor applied to values, or a proposition.

A bit-vector of `width` bits holds them as the integer `bits`, with
`0 <= bits < 2^width`; whether it is `signed` decides how operations read it.
A closure is a function value: the parameters and body of a `Lambda`, and the
part of the environment in which it was evaluated that the lambda uses: its
free variables, and the types (see Captured environments below). A
proposition is, in the same way, a propositional term and that part of its
environment: evaluation doesn't decide whether it holds (see Propositions
below).

A set is the list of its elements, without repetitions, in any order. A bag
is a list of elements, without repetitions, each with its multiplicity, which
is positive. A map is a list of keys, without repetitions, each with its
value, and the default value of the other keys. Since their order is
arbitrary, they are compared by their contents rather than structurally (see
Equality below). The values of a type parameter that is bound to nothing are
its own, one for each integer, as Inox's `GenericValue`s are: they hold the
type parameter, so that each value says which type it is of.

```inox-sem
(datatype Value
  (IntV (value Int))
  (BoolV (value Bool))
  (UnitV)
  (CharV (code Int))
  (RealV (num Int) (den Int))
  (StringV (chars (List Int)))
  (BVV (signed Bool) (width Int) (bits Int))
  (FPV (exponent Int) (significand Int) (bits Int))
  (RoundingModeV (mode RoundingMode))
  (GenericV (tp Id) (id Int))
  (TupleV (elems (List Value)))
  (ClosureV (params (List Param)) (body Expr) (env Env))
  (SetV (base Type) (elems (List Value)))
  (BagV (base Type) (entries (List BagEntry)))
  (MapV (keys Type) (values Type) (entries (List MapEntry)) (default Value))
  (ADTV (ctor Id) (tps (List Type)) (args (List Value)))
  (PropV (term Expr) (env Env)))

(datatype BagEntry
  (BagEntry (elem Value) (count Int)))

(datatype MapEntry
  (MapEntry (key Value) (value Value)))
```

## Expressions and programs

The expressions, with the fields of Inox's trees that evaluation uses, in the
same order (`inox.ast.Expressions`), and the types (`inox.ast.Types`). The
connectives, conditions, equalities and assumptions on propositions (Inox's
expressions of type `PropType`) are expressions of their own, the `Prop`
ones, and a quantifier is always one: evaluation never decides a quantifier.
The quantifiers of Inox's Boolean quantifier mode are these propositions too. A
refinement type `{x: base | prop}` holds the values of `base` for which
`prop` evaluates to `true`.

```inox-sem
(datatype Type
  (IntegerType)
  (BooleanType)
  (UnitType)
  (CharType)
  (RealType)
  (StringType)
  (BVType (signed Bool) (width Int))
  (FPType (exponent Int) (significand Int))
  (RoundingModeType)
  (TypeParameter (id Id))
  (TupleType (elems (List Type)))
  (SetType (elem Type))
  (BagType (elem Type))
  (MapType (from Type) (to Type))
  (FunctionType (from (List Type)) (to Type))
  (ADTType (sort Id) (args (List Type)))
  (RefinementType (id Id) (base Type) (prop Expr))
  (PropType)
  (PiType (params (List Param)) (to Type))
  (SigmaType (params (List Param)) (to Type)))

(datatype Param
  (Param (id Id) (tpe Type)))
```

```inox-sem
(datatype Expr
  (Assume (pred Expr) (body Expr))
  (Variable (id Id))
  (Let (id Id) (value Expr) (body Expr))
  (Application (callee Expr) (args (List Expr)))
  (Lambda (params (List Param)) (body Expr))
  (Forall (params (List Param)) (body Expr))
  (UninterpretedCall (id Id) (tps (List Type)) (args (List Expr)))
  (Error)
  (FunctionInvocation (id Id) (tps (List Type)) (args (List Expr)))
  (IfExpr (cond Expr) (thenn Expr) (elze Expr))
  (CharLiteral (code Int))
  (BVLiteral (signed Bool) (width Int) (bits Int))
  (IntegerLiteral (value Int))
  (FractionLiteral (num Int) (den Int))
  (FPLiteral (exponent Int) (significand Int) (bits Int))
  (BooleanLiteral (value Bool))
  (StringLiteral (chars (List Int)))
  (UnitLiteral)
  (RoundNearestTiesToEven)
  (RoundNearestTiesToAway)
  (RoundTowardPositive)
  (RoundTowardNegative)
  (RoundTowardZero)
  (ADT (id Id) (tps (List Type)) (args (List Expr)))
  (IsConstructor (expr Expr) (id Id))
  (ADTSelector (adt Expr) (selector Id))
  (Equals (lhs Expr) (rhs Expr))
  (And (exprs (List Expr)))
  (Or (exprs (List Expr)))
  (Implies (lhs Expr) (rhs Expr))
  (Not (expr Expr))
  (StringConcat (lhs Expr) (rhs Expr))
  (SubString (expr Expr) (start Expr) (end Expr))
  (StringLength (expr Expr))
  (Plus (lhs Expr) (rhs Expr))
  (Minus (lhs Expr) (rhs Expr))
  (UMinus (expr Expr))
  (Times (lhs Expr) (rhs Expr))
  (Division (lhs Expr) (rhs Expr))
  (Remainder (lhs Expr) (rhs Expr))
  (Modulo (lhs Expr) (rhs Expr))
  (LessThan (lhs Expr) (rhs Expr))
  (GreaterThan (lhs Expr) (rhs Expr))
  (LessEquals (lhs Expr) (rhs Expr))
  (GreaterEquals (lhs Expr) (rhs Expr))
  (BVNot (expr Expr))
  (BVAnd (lhs Expr) (rhs Expr))
  (BVOr (lhs Expr) (rhs Expr))
  (BVXor (lhs Expr) (rhs Expr))
  (BVShiftLeft (lhs Expr) (rhs Expr))
  (BVAShiftRight (lhs Expr) (rhs Expr))
  (BVLShiftRight (lhs Expr) (rhs Expr))
  (BVNarrowingCast (expr Expr) (width Int))
  (BVWideningCast (expr Expr) (width Int))
  (BVUnsignedToSigned (expr Expr))
  (BVSignedToUnsigned (expr Expr))
  (BVToInt (expr Expr))
  (IntToBV (width Int) (signed Bool) (expr Expr))
  (FPEquals (lhs Expr) (rhs Expr))
  (FPAdd (rm Expr) (lhs Expr) (rhs Expr))
  (FPSub (rm Expr) (lhs Expr) (rhs Expr))
  (FPUMinus (expr Expr))
  (FPFMA (rm Expr) (e1 Expr) (e2 Expr) (e3 Expr))
  (FPMul (rm Expr) (lhs Expr) (rhs Expr))
  (FPDiv (rm Expr) (lhs Expr) (rhs Expr))
  (FPAbs (expr Expr))
  (FPMax (lhs Expr) (rhs Expr))
  (FPMin (lhs Expr) (rhs Expr))
  (FPRound (rm Expr) (expr Expr))
  (Sqrt (rm Expr) (expr Expr))
  (FPCast (exponent Int) (significand Int) (rm Expr) (expr Expr))
  (FPFromBinary (exponent Int) (significand Int) (expr Expr))
  (FPToBV (width Int) (signed Bool) (rm Expr) (expr Expr))
  (FPToReal (expr Expr))
  (FPLessThan (lhs Expr) (rhs Expr))
  (FPGreaterThan (lhs Expr) (rhs Expr))
  (FPLessEquals (lhs Expr) (rhs Expr))
  (FPGreaterEquals (lhs Expr) (rhs Expr))
  (FPIsZero (expr Expr))
  (FPIsInfinite (expr Expr))
  (FPIsNaN (expr Expr))
  (FPIsNegative (expr Expr))
  (FPIsPositive (expr Expr))
  (FPIsNormal (expr Expr))
  (FPIsSubnormal (expr Expr))
  (Tuple (exprs (List Expr)))
  (TupleSelect (tuple Expr) (index Int))
  (FiniteSet (elems (List Expr)) (base Type))
  (SetAdd (set Expr) (elem Expr))
  (ElementOfSet (elem Expr) (set Expr))
  (SubsetOf (lhs Expr) (rhs Expr))
  (SetIntersection (lhs Expr) (rhs Expr))
  (SetUnion (lhs Expr) (rhs Expr))
  (SetDifference (lhs Expr) (rhs Expr))
  (FiniteBag (elems (List ExprPair)) (base Type))
  (BagAdd (bag Expr) (elem Expr))
  (MultiplicityInBag (elem Expr) (bag Expr))
  (BagIntersection (lhs Expr) (rhs Expr))
  (BagUnion (lhs Expr) (rhs Expr))
  (BagDifference (lhs Expr) (rhs Expr))
  (FiniteMap (pairs (List ExprPair)) (default Expr) (keys Type) (values Type))
  (MapApply (map Expr) (key Expr))
  (MapUpdated (map Expr) (key Expr) (value Expr))
  (MapMerge (mask Expr) (map1 Expr) (map2 Expr))
  (PropAnd (exprs (List Expr)))
  (PropOr (exprs (List Expr)))
  (PropImplies (lhs Expr) (rhs Expr))
  (PropNot (expr Expr))
  (PropEquals (lhs Expr) (rhs Expr))
  (PropIf (cond Expr) (thenn Expr) (elze Expr))
  (PropAssume (pred Expr) (body Expr))
  (ExtEquals (lhs Expr) (rhs Expr))
  (ExtElementOfSet (elem Expr) (set Expr))
  (ExtSubsetOf (lhs Expr) (rhs Expr)))

(datatype ExprPair
  (ExprPair (fst Expr) (snd Expr)))
```

A program gives each function its type parameters, parameters, the declared
types of its parameters and of its result, and its body, each
constructor its sort and fields, and each sort its type parameters and its
invariant, a function of one argument, if it has one, and its equality, a
function of two arguments, if it has one: the sort is then a quotient (Inox's `IsQuotient`),
whose values are compared by their representations (see Equality). It also
gives the uninterpreted functions of a model, one function of the arguments for
each instantiation, with the types of its parameters and of its result there, and how functions are compared, which is a proposition:
under `NoFunctionEquality` (Inox's default) no two functions are equal, and
under `ExtensionalEquality` they are equal when they agree on every input. Last, it
says whether the values of function types are partial or total (see Types
below): under `PartialFunctions` (Inox's default), a function value may get
stuck or diverge on the inputs of its type, and under `TotalFunctions` (Inox's
`--assume-checked`, under which the front-end has checked that functions
terminate on their domains) it has a value on each of them.

```inox-sem
(datatype FunDef
  (FunDef (id Id) (tparams (List Id)) (params (List Id)) (ptypes (List Type)) (result Type) (body Expr)))

(datatype Constructor
  (Constructor (id Id) (sort Id) (fields (List Param))))

(datatype Sort
  (Sort (id Id) (tparams (List Id)) (invariant (Option Id)) (equality (Option Id))))

(datatype Interpretation
  (Interpretation (id Id) (tps (List Type)) (params (List Id)) (ptypes (List Type)) (result Type) (body Expr)))

(datatype FunctionEquality
  (NoFunctionEquality)
  (ExtensionalEquality))

(datatype FunctionTypes
  (PartialFunctions)
  (TotalFunctions))

(datatype Program
  (Program
    (functions (List FunDef))
    (constructors (List Constructor))
    (sorts (List Sort))
    (interpretations (List Interpretation))
    (equality FunctionEquality)
    (function-types FunctionTypes)))
```

An environment gives values to the variables in scope, and types to the type
parameters in scope. A type is given with the environment of type parameters
in which it was written, so that types are never substituted.

```inox-sem
(datatype Binding
  (Binding (id Id) (value Value)))

(datatype TypeBinding
  (TypeBinding (id Id) (tpe Type) (env (List TypeBinding))))

(datatype Env
  (Env (types (List TypeBinding)) (vars (List Binding))))
```

## Looking things up

Bindings are listed most recent first. A variable without a binding, or a
name that the program doesn't define, gets evaluation stuck; a well-typed
program never does.

```inox-sem
(define (lookup-var (vars (List Binding)) (x Id)) (Result Value)
  (match vars
    ((Nil) (Stuck))
    ((Cons (Binding y v) rest) (if (= x y) (Ok v) (lookup-var rest x)))))

(define (lookup-type (types (List TypeBinding)) (x Id)) (Option TypeBinding)
  (match types
    ((Nil) (None))
    ((Cons b rest)
      (match b
        ((TypeBinding y _ _) (if (= x y) (Some b) (lookup-type rest x)))))))

(define (bind-types (ids (List Id)) (tps (List Type)) (env (List TypeBinding))) (List TypeBinding)
  (match ids
    ((Nil) (Nil))
    ((Cons x xs)
      (match tps
        ((Nil) (Nil))
        ((Cons t ts) (Cons (TypeBinding x t env) (bind-types xs ts env)))))))

(define (env-types (env Env)) (List TypeBinding)
  (match env
    ((Env tys _) tys)))

(define (env-vars (env Env)) (List Binding)
  (match env
    ((Env _ vars) vars)))

(define (env-bind (env Env) (x Id) (v Value)) Env
  (match env
    ((Env tys vars) (Env tys (Cons (Binding x v) vars)))))

(define (param-ids (ps (List Param))) (List Id)
  (match ps
    ((Nil) (Nil))
    ((Cons (Param x _) rest) (Cons x (param-ids rest)))))

(define (bind-all (ids (List Id)) (vs (List Value))) (Result (List Binding))
  (match ids
    ((Nil)
      (match vs
        ((Nil) (Ok (Nil)))
        (_ (Stuck))))
    ((Cons x xs)
      (match vs
        ((Nil) (Stuck))
        ((Cons v rest)
          (let! ((bs (bind-all xs rest)))
            (Ok (Cons (Binding x v) bs))))))))

(define (lookup-fun (fs (List FunDef)) (f Id)) (Result FunDef)
  (match fs
    ((Nil) (Stuck))
    ((Cons fd rest)
      (match fd
        ((FunDef g _ _ _ _ _) (if (= f g) (Ok fd) (lookup-fun rest f)))))))

(define (lookup-ctor (cs (List Constructor)) (c Id)) (Result Constructor)
  (match cs
    ((Nil) (Stuck))
    ((Cons k rest)
      (match k
        ((Constructor d _ _) (if (= c d) (Ok k) (lookup-ctor rest c)))))))

(define (lookup-sort (ss (List Sort)) (s Id)) (Result Sort)
  (match ss
    ((Nil) (Stuck))
    ((Cons srt rest)
      (match srt
        ((Sort t _ _ _) (if (= s t) (Ok srt) (lookup-sort rest s)))))))

(define (select-field (fields (List Param)) (args (List Value)) (sel Id)) (Result Value)
  (match fields
    ((Nil) (Stuck))
    ((Cons (Param f _) fs)
      (match args
        ((Nil) (Stuck))
        ((Cons v vs) (if (= f sel) (Ok v) (select-field fs vs sel)))))))
```

## Calls

A call evaluates its callee's body in an environment that binds only its type
parameters, to the type arguments as written in the caller's environment
`tenv`, and its parameters, with one less fuel. Inox functions have no free
variables other than their parameters.

```inox-sem
(define (call (P Program) (guarded Bool) (fuel Int) (f Id) (tps (List Type)) (tenv (List TypeBinding)) (vs (List Value))) (Result Value)
  (if (<= fuel 0)
    (OutOfFuel)
    (match P
      ((Program fs _ _ _ _ _)
        (let! ((fd (lookup-fun fs f)))
          (match fd
            ((FunDef _ tparams params _ _ body)
              (let! ((bs (bind-all params vs)))
                (eval P guarded (- fuel 1) (Env (bind-types tparams tps tenv) bs) body)))))))))
```

## Evaluation

Each Inox expression form has one equation. The arguments of an operation and
of a call are evaluated from left to right, and `And`, `Or` and `Implies`
evaluate their operands only as far as they need.

```inox-sem
(define (eval (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result Value)
  :cases e)

(define (eval-list (P Program) (guarded Bool) (fuel Int) (env Env) (es (List Expr))) (Result (List Value))
  (match es
    ((Nil) (Ok (Nil)))
    ((Cons e rest)
      (let! ((v (eval P guarded fuel env e))
             (vs (eval-list P guarded fuel env rest)))
        (Ok (Cons v vs))))))

(define (eval-int (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result Int)
  (let! ((v (eval P guarded fuel env e)))
    (match v
      ((IntV i) (Ok i))
      (_ (Stuck)))))

(define (eval-bool (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result Bool)
  (let! ((v (eval P guarded fuel env e)))
    (match v
      ((BoolV b) (Ok b))
      (_ (Stuck)))))
```

Variables, literals, `let`, `if`, `assume` and `error`:

```inox-sem
(case eval (Variable x)
  (lookup-var (env-vars env) x))

(case eval (IntegerLiteral i)
  (Ok (IntV i)))

(case eval (BooleanLiteral b)
  (Ok (BoolV b)))

(case eval (UnitLiteral)
  (Ok (UnitV)))

(case eval (Let x value body)
  (let! ((v (eval P guarded fuel env value)))
    (eval P guarded fuel (env-bind env x v) body)))

(case eval (IfExpr cond thenn elze)
  (let! ((b (eval-bool P guarded fuel env cond)))
    (if b (eval P guarded fuel env thenn) (eval P guarded fuel env elze))))

(case eval (Assume pred body)
  (let! ((b (eval-bool P guarded fuel env pred)))
    (if b (eval P guarded fuel env body) (Stuck))))

(case eval (Error)
  (Stuck))
```

A function call evaluates its arguments, then the call (see Calls above).

```inox-sem
(case eval (FunctionInvocation f tps args)
  (let! ((vs (eval-list P guarded fuel env args)))
    (call P guarded fuel f tps (env-types env) vs)))
```

Building a value of a sort that has an invariant calls the invariant on it,
and gets stuck unless it is `true`, or a proposition that holds. Where the
invariant is a proposition, evaluation decides it as it decides an assumption
of it in the environment that the proposition holds (see Propositions below): guarded, the value is built where the
proposition holds, evaluation is stuck where it fails, and has no value where
it does neither; unguarded, the value is built without deciding the
proposition. So a value that guarded evaluation builds satisfies its sort's
invariant, whether it is a Boolean or a proposition, as Inox's queries assume
of each value that they construct. The value holds its type arguments without
their refinements (`erase-all`), as Inox's evaluator builds it (`tps.map(_.getType)`):
the values of `List[{y: Int | y > 0}]` are values of `List[Int]` whose
elements are positive, and `Nil[{y: Int | y > 0}]` is `Nil[Int]`. Testing a constructor never gets stuck, and
selecting a field of a value built with a constructor that doesn't have it
does.

```inox-sem
(case eval (ADT c tps args)
  (let! ((vs (eval-list P guarded fuel env args)))
    (construct P guarded fuel env c tps vs)))

(define (construct (P Program) (guarded Bool) (fuel Int) (env Env) (c Id) (tps (List Type)) (vs (List Value))) (Result Value)
  (match P
    ((Program _ cs ss _ _ _)
      (let! ((k (lookup-ctor cs c)))
        (match k
          ((Constructor _ s _)
            (let! ((srt (lookup-sort ss s)))
              (match srt
                ((Sort _ _ (None) _) (Ok (ADTV c (erase-all (resolve-all (env-types env) tps)) vs)))
                ((Sort _ _ (Some inv) _)
                  (let! ((holds (call P guarded fuel inv tps (env-types env)
                                  (Cons (ADTV c (erase-all (resolve-all (env-types env) tps)) vs) (Nil)))))
                    (match holds
                      ((BoolV true) (Ok (ADTV c (erase-all (resolve-all (env-types env) tps)) vs)))
                      ;; an invariant that is a proposition is decided as an assumption of it
                      ((PropV t penv)
                        (if guarded
                          (if (assumption-holds P (capture penv t) t)
                            (Ok (ADTV c (erase-all (resolve-all (env-types env) tps)) vs))
                            (if (assumption-fails P (capture penv t) t) (Stuck) (OutOfFuel)))
                          (Ok (ADTV c (erase-all (resolve-all (env-types env) tps)) vs))))
                      (_ (Stuck)))))))))))))

(case eval (IsConstructor adt c)
  (let! ((v (eval P guarded fuel env adt)))
    (match v
      ((ADTV d _ _) (Ok (BoolV (= c d))))
      (_ (Stuck)))))

(case eval (ADTSelector adt sel)
  (let! ((v (eval P guarded fuel env adt)))
    (match v
      ((ADTV c _ vs)
        (match P
          ((Program _ cs _ _ _ _)
            (let! ((k (lookup-ctor cs c)))
              (match k
                ((Constructor _ _ fields) (select-field fields vs sel)))))))
      (_ (Stuck)))))
```

Equality compares values structurally, from left to right, and stops at the
first difference, except for sets, bags and maps, which are equal when they
have the same contents, functions, which are compared as the program says
(see Quantifiers below), and the values of a quotient. A quotient is a sort
that has an equivalence, a function over the type of the one field of its one
constructor: a value of the sort stands for the class of the field it was
built with, its representation. Two of its values are compared by calling the
equivalence on their representations, at the type arguments of the first one,
with the fuel of the evaluation: they are equal when it evaluates to `true`
and differ when it evaluates to `false`. Comparing them runs out of fuel when
the call does, and gets stuck when it gives anything else, or when a value
doesn't have one field. Selecting the field of a value gives the
representation that it was built with, so a function can tell equal values
apart: it is congruent when it doesn't. Values of
different kinds, such as an integer and a boolean, or a tuple and a value of a
sort, are not compared: comparing them gets stuck, since a program that has
its types never compares them. So
evaluation compares values at its fuel, and the questions of types and truth,
which have no fuel, ask whether the comparison has its answer for some fuel. A value of a sort
holds the type arguments that it was built with, as Inox's values do, in the
environment of type parameters where it was built.

```inox-sem
(define (value-eq (P Program) (fuel Int) (a Value) (b Value)) (Result Bool)
  :cases a)

(case value-eq (IntV _)
  (match b
    ((IntV _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (BoolV _)
  (match b
    ((BoolV _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (UnitV)
  (match b
    ((UnitV) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (CharV _)
  (match b
    ((CharV _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (RealV _ _)
  (match b
    ((RealV _ _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (StringV _)
  (match b
    ((StringV _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (BVV _ _ _)
  (match b
    ((BVV _ _ _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (FPV _ _ _)
  (match b
    ((FPV _ _ _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (RoundingModeV _)
  (match b
    ((RoundingModeV _) (Ok (= a b)))
    (_ (Stuck))))
(case value-eq (GenericV _ _)
  (match b
    ((GenericV _ _) (Ok (= a b)))
    (_ (Stuck))))

(case value-eq (PropV _ _) (Stuck))

(case value-eq (ClosureV _ _ _) (Stuck))

(case value-eq (ADTV c tps xs)
  (match b
    ((ADTV d _ ys)
      (match (sort-equality P c)
        ((Some f)
          (match xs
            ((Cons x (Nil))
              (match ys
                ((Cons y (Nil))
                  (let! ((r (call P false fuel f tps (Nil) (Cons x (Cons y (Nil))))))
                    (match r
                      ((BoolV same) (Ok same))
                      (_ (Stuck)))))
                (_ (Stuck))))
            (_ (Stuck))))
        ((None) (if (= c d) (values-eq P fuel xs ys) (Ok false)))))
    (_ (Stuck))))

(case value-eq (TupleV xs)
  (match b
    ((TupleV ys) (values-eq P fuel xs ys))
    (_ (Stuck))))

(case value-eq (SetV _ xs)
  (match b
    ((SetV _ ys)
      (let! ((sub (subset P fuel xs ys)))
        (if sub (subset P fuel ys xs) (Ok false))))
    (_ (Stuck))))

(case value-eq (BagV _ xs)
  (match b
    ((BagV _ ys)
      (let! ((sub (sub-bag P fuel xs ys)))
        (if sub (sub-bag P fuel ys xs) (Ok false))))
    (_ (Stuck))))

(case value-eq (MapV kt _ xs d)
  (match b
    ((MapV _ _ ys e)
      (let! ((same (value-eq P fuel d e)))
        (if same
          (let! ((l (same-entries P fuel xs xs d ys e)))
            (if l (same-entries P fuel ys xs d ys e) (Ok false)))
          (let! ((all (keys-cover P fuel kt xs ys)))
            (if all
              (let! ((l (same-entries P fuel xs xs d ys e)))
                (if l (same-entries P fuel ys xs d ys e) (Ok false)))
              (Ok false))))))
    (_ (Stuck))))

(define (sort-equality (P Program) (c Id)) (Option Id)
  (match P
    ((Program _ cs ss _ _ _)
      (match (lookup-ctor cs c)
        ((Ok (Constructor _ s _))
          (match (lookup-sort ss s)
            ((Ok (Sort _ _ _ eq)) eq)
            (_ (None))))
        (_ (None))))))

(define (values-eq (P Program) (fuel Int) (xs (List Value)) (ys (List Value))) (Result Bool)
  (match xs
    ((Nil)
      (match ys
        ((Nil) (Ok true))
        (_ (Ok false))))
    ((Cons x xr)
      (match ys
        ((Nil) (Ok false))
        ((Cons y yr)
          (let! ((same (value-eq P fuel x y)))
            (if same (values-eq P fuel xr yr) (Ok false))))))))

(case eval (Equals lhs rhs)
  (let! ((a (eval P guarded fuel env lhs))
         (b (eval P guarded fuel env rhs))
         (same (value-eq P fuel a b)))
    (Ok (BoolV same))))
```

The Boolean connectives:

```inox-sem
(define (eval-and (P Program) (guarded Bool) (fuel Int) (env Env) (es (List Expr))) (Result Value)
  (match es
    ((Nil) (Ok (BoolV true)))
    ((Cons e rest)
      (let! ((b (eval-bool P guarded fuel env e)))
        (if b (eval-and P guarded fuel env rest) (Ok (BoolV false)))))))

(define (eval-or (P Program) (guarded Bool) (fuel Int) (env Env) (es (List Expr))) (Result Value)
  (match es
    ((Nil) (Ok (BoolV false)))
    ((Cons e rest)
      (let! ((b (eval-bool P guarded fuel env e)))
        (if b (Ok (BoolV true)) (eval-or P guarded fuel env rest))))))

(case eval (And es)
  (eval-and P guarded fuel env es))

(case eval (Or es)
  (eval-or P guarded fuel env es))

(case eval (Implies lhs rhs)
  (let! ((a (eval-bool P guarded fuel env lhs)))
    (if a (let! ((b (eval-bool P guarded fuel env rhs))) (Ok (BoolV b))) (Ok (BoolV true)))))

(case eval (Not expr)
  (let! ((a (eval-bool P guarded fuel env expr)))
    (Ok (BoolV (not a)))))
```

Literals evaluate to themselves. A fraction literal is put in lowest terms.

```inox-sem
(case eval (CharLiteral c)
  (Ok (CharV c)))

(case eval (BVLiteral s w x)
  (Ok (BVV s w x)))

(case eval (FractionLiteral n d)
  (real n d))

(case eval (StringLiteral cs)
  (Ok (StringV cs)))
```

### First-class functions

A `Lambda` evaluates to a closure, which captures the part of the environment
that it uses (see Captured environments below). Applying a
closure evaluates the callee, then the arguments, then the closure's body in
its environment extended with its parameters, with one less fuel.

```inox-sem
(case eval (Lambda params body)
  (Ok (ClosureV params body (capture env e))))

(define (apply (P Program) (guarded Bool) (fuel Int) (f Value) (vs (List Value))) (Result Value)
  (match f
    ((ClosureV params body (Env tys vars))
      (if (<= fuel 0)
        (OutOfFuel)
        (let! ((bs (bind-all (param-ids params) vs)))
          (eval P guarded (- fuel 1) (Env tys (append-env bs vars)) body))))
    (_ (Stuck))))

(case eval (Application callee args)
  (let! ((f (eval P guarded fuel env callee))
         (vs (eval-list P guarded fuel env args)))
    (apply P guarded fuel f vs)))

(define (append-env (bs (List Binding)) (env (List Binding))) (List Binding)
  (match bs
    ((Nil) env)
    ((Cons b rest) (Cons b (append-env rest env)))))
```

### Tuples

`TupleSelect` counts from 1.

```inox-sem
(case eval (Tuple es)
  (let! ((vs (eval-list P guarded fuel env es)))
    (Ok (TupleV vs))))

(case eval (TupleSelect tuple i)
  (let! ((t (eval P guarded fuel env tuple)))
    (match t
      ((TupleV vs) (nth vs i))
      (_ (Stuck)))))

(define (nth (vs (List Value)) (i Int)) (Result Value)
  (match vs
    ((Nil) (Stuck))
    ((Cons v rest) (if (= i 1) (Ok v) (nth rest (- i 1))))))
```

### Integer helpers

Euclid's algorithm, powers of two, and the bitwise operations on non-negative
integers, one bit at a time.

```inox-sem
(define (abs (a Int)) Int
  (if (< a 0) (- 0 a) a))

(define (gcd (a Int) (b Int)) Int
  (if (= b 0) a (gcd b (mod a b))))

(define (pow2 (n Int)) Int
  (if (<= n 0) 1 (* 2 (pow2 (- n 1)))))

(define (bit (a Int)) Int
  (mod a 2))

(define (bit-and (a Int) (b Int)) Int
  (if (or (<= a 0) (<= b 0))
    0
    (+ (* 2 (bit-and (div a 2) (div b 2))) (* (bit a) (bit b)))))

(define (bit-or (a Int) (b Int)) Int
  (if (<= a 0)
    b
    (if (<= b 0)
      a
      (+ (* 2 (bit-or (div a 2) (div b 2))) (- (+ (bit a) (bit b)) (* (bit a) (bit b)))))))

(define (bit-xor (a Int) (b Int)) Int
  (if (<= a 0)
    b
    (if (<= b 0)
      a
      (+ (* 2 (bit-xor (div a 2) (div b 2))) (mod (+ (bit a) (bit b)) 2)))))
```

The quotient of a division rounded toward zero, and its remainder, which has
the sign of the dividend:

```inox-sem
(define (tdiv (a Int) (b Int)) Int
  (if (<= 0 a) (div a b) (- 0 (div (- 0 a) b))))

(define (trem (a Int) (b Int)) Int
  (- a (* b (tdiv a b))))
```

### Reals

A real is a fraction in lowest terms with a positive denominator, so that
equal reals are structurally equal.

```inox-sem
(define (real (n Int) (d Int)) (Result Value)
  (if (= d 0)
    (Stuck)
    (let ((g (gcd (abs n) (abs d)))
          (s (if (< d 0) (- 0 1) 1)))
      (Ok (RealV (* s (div n g)) (* s (div d g)))))))
```

### Bit-vectors

A bit-vector's integer value is its bits read as an unsigned number, or for a
signed one as a two's complement number. The arithmetic operations wrap
around: they compute on the integer values and keep the low `width` bits.

```inox-sem
(define (bv (s Bool) (w Int) (x Int)) Value
  (BVV s w (mod x (pow2 w))))

(define (twos (w Int) (x Int)) Int
  (if (<= (pow2 (- w 1)) x) (- x (pow2 w)) x))

(define (bv-int (s Bool) (w Int) (x Int)) Int
  (if s (twos w x) x))

(define (same-bv (s Bool) (w Int) (t Bool) (v Int)) Bool
  (and (= s t) (= w v)))
```

### Arithmetic

`Plus`, `Minus`, `Times`, `Division`, `Remainder`, `Modulo`, `UMinus` and the
comparisons apply to integers, reals and bit-vectors of the same signedness
and width, and the comparisons to characters too.

On integers, arithmetic is on mathematical integers. Division is SMT-LIB's
euclidean division, and `Remainder` and `Modulo` both give its remainder, which
is never negative; all three get stuck on a zero divisor. Real division also
gets stuck on zero.

On bit-vectors, as in SMT-LIB, division rounds toward zero and `Remainder`
has the sign of the dividend, while `Modulo` has the sign of the divisor.
Dividing by zero is defined: an unsigned quotient has all its bits set, a
signed one is `-1` for a non-negative dividend and `1` otherwise, and both
remainders are the dividend.

```inox-sem
(define (arith-plus (a Value) (b Value)) (Result Value)
  (match a
    ((IntV x) (match b ((IntV y) (Ok (IntV (+ x y)))) (_ (Stuck))))
    ((RealV n d) (match b ((RealV m e) (real (+ (* n e) (* m d)) (* d e))) (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y) (if (same-bv s w t v) (Ok (bv s w (+ x y))) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-minus (a Value) (b Value)) (Result Value)
  (match a
    ((IntV x) (match b ((IntV y) (Ok (IntV (- x y)))) (_ (Stuck))))
    ((RealV n d) (match b ((RealV m e) (real (- (* n e) (* m d)) (* d e))) (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y) (if (same-bv s w t v) (Ok (bv s w (- x y))) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-times (a Value) (b Value)) (Result Value)
  (match a
    ((IntV x) (match b ((IntV y) (Ok (IntV (* x y)))) (_ (Stuck))))
    ((RealV n d) (match b ((RealV m e) (real (* n m) (* d e))) (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y) (if (same-bv s w t v) (Ok (bv s w (* x y))) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-div (a Value) (b Value)) (Result Value)
  (match a
    ((IntV x)
      (match b
        ((IntV y) (if (= y 0) (Stuck) (Ok (IntV (div x y)))))
        (_ (Stuck))))
    ((RealV n d)
      (match b
        ((RealV m e) (if (= m 0) (Stuck) (real (* n e) (* d m))))
        (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y)
          (if (same-bv s w t v)
            (let ((i (bv-int s w x)) (j (bv-int s w y)))
              (if (= j 0)
                (if s
                  (Ok (bv s w (if (<= 0 i) (- 0 1) 1)))
                  (Ok (bv s w (- (pow2 w) 1))))
                (Ok (bv s w (tdiv i j)))))
            (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-rem (a Value) (b Value)) (Result Value)
  (match a
    ((IntV x)
      (match b
        ((IntV y) (if (= y 0) (Stuck) (Ok (IntV (mod x y)))))
        (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y)
          (if (same-bv s w t v)
            (let ((i (bv-int s w x)) (j (bv-int s w y)))
              (if (= j 0) (Ok a) (Ok (bv s w (trem i j)))))
            (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-mod (a Value) (b Value)) (Result Value)
  (match a
    ((IntV x)
      (match b
        ((IntV y) (if (= y 0) (Stuck) (Ok (IntV (mod x y)))))
        (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y)
          (if (same-bv s w t v)
            (let ((i (bv-int s w x)) (j (bv-int s w y)))
              (if (= j 0)
                (Ok a)
                (let ((r (mod i j)))
                  (Ok (bv s w (if (and (< j 0) (not (= r 0))) (+ r j) r))))))
            (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-neg (a Value)) (Result Value)
  (match a
    ((IntV x) (Ok (IntV (- 0 x))))
    ((RealV n d) (Ok (RealV (- 0 n) d)))
    ((BVV s w x) (Ok (bv s w (- 0 x))))
    (_ (Stuck))))

(define (arith-lt (a Value) (b Value)) (Result Bool)
  (match a
    ((IntV x) (match b ((IntV y) (Ok (< x y))) (_ (Stuck))))
    ((RealV n d) (match b ((RealV m e) (Ok (< (* n e) (* m d)))) (_ (Stuck))))
    ((CharV x) (match b ((CharV y) (Ok (< x y))) (_ (Stuck))))
    ((BVV s w x)
      (match b
        ((BVV t v y) (if (same-bv s w t v) (Ok (< (bv-int s w x) (bv-int s w y))) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(define (arith-le (a Value) (b Value)) (Result Bool)
  (let! ((lt (arith-lt b a)))
    (Ok (not lt))))

(case eval (Plus lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (arith-plus a b)))

(case eval (Minus lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (arith-minus a b)))

(case eval (UMinus expr)
  (let! ((a (eval P guarded fuel env expr)))
    (arith-neg a)))

(case eval (Times lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (arith-times a b)))

(case eval (Division lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (arith-div a b)))

(case eval (Remainder lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (arith-rem a b)))

(case eval (Modulo lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (arith-mod a b)))

(case eval (LessThan lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)) (r (arith-lt a b)))
    (Ok (BoolV r))))

(case eval (GreaterThan lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)) (r (arith-lt b a)))
    (Ok (BoolV r))))

(case eval (LessEquals lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)) (r (arith-le a b)))
    (Ok (BoolV r))))

(case eval (GreaterEquals lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)) (r (arith-le b a)))
    (Ok (BoolV r))))
```

### Bitwise operations and conversions

The bitwise operations and shifts take bit-vectors of the same signedness and
width. As in SMT-LIB, a shift amount is read as an unsigned number, and
shifting by `width` or more vacates every bit. An arithmetic right shift
copies the most significant bit, whatever the signedness. Casts keep the
integer value modulo the new width, so they sign-extend a signed bit-vector
and zero-extend an unsigned one.

```inox-sem
(datatype BitOp
  (AndOp)
  (OrOp)
  (XorOp)
  (ShiftLeftOp)
  (AShiftRightOp)
  (LShiftRightOp))

(define (shift-amount (w Int) (y Int)) Int
  (if (<= w y) w y))

(define (bit-op (op BitOp) (s Bool) (w Int) (x Int) (y Int)) Value
  (let ((k (pow2 (shift-amount w y))))
    (match op
      ((AndOp) (BVV s w (bit-and x y)))
      ((OrOp) (BVV s w (bit-or x y)))
      ((XorOp) (BVV s w (bit-xor x y)))
      ((ShiftLeftOp) (bv s w (* x k)))
      ((AShiftRightOp) (bv s w (div (twos w x) k)))
      ((LShiftRightOp) (BVV s w (div x k))))))

(define (bv-binary (op BitOp) (a Value) (b Value)) (Result Value)
  (match a
    ((BVV s w x)
      (match b
        ((BVV t v y) (if (same-bv s w t v) (Ok (bit-op op s w x y)) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(case eval (BVNot expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((BVV s w x) (Ok (BVV s w (- (- (pow2 w) 1) x))))
      (_ (Stuck)))))

(case eval (BVAnd lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (bv-binary (AndOp) a b)))

(case eval (BVOr lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (bv-binary (OrOp) a b)))

(case eval (BVXor lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (bv-binary (XorOp) a b)))

(case eval (BVShiftLeft lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (bv-binary (ShiftLeftOp) a b)))

(case eval (BVAShiftRight lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (bv-binary (AShiftRightOp) a b)))

(case eval (BVLShiftRight lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (bv-binary (LShiftRightOp) a b)))

(define (bv-cast (a Value) (v Int)) (Result Value)
  (match a
    ((BVV s w x) (Ok (bv s v (bv-int s w x))))
    (_ (Stuck))))

(case eval (BVNarrowingCast expr w)
  (let! ((a (eval P guarded fuel env expr)))
    (bv-cast a w)))

(case eval (BVWideningCast expr w)
  (let! ((a (eval P guarded fuel env expr)))
    (bv-cast a w)))

(case eval (BVUnsignedToSigned expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((BVV false w x) (Ok (BVV true w x)))
      (_ (Stuck)))))

(case eval (BVSignedToUnsigned expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((BVV true w x) (Ok (BVV false w x)))
      (_ (Stuck)))))

(case eval (BVToInt expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((BVV s w x) (Ok (IntV (bv-int s w x))))
      (_ (Stuck)))))

(case eval (IntToBV w s expr)
  (let! ((i (eval-int P guarded fuel env expr)))
    (Ok (bv s w i))))
```

### Floating point

A floating-point number of `e` exponent bits and `s` significand bits (the
hidden bit included, as in SMT-LIB) is held as its `e + s` bits, in IEEE 754's
layout: the sign, then the biased exponent, then the fraction. There is a
single NaN, the quiet NaN with only the top fraction bit set, as in SMT-LIB and
as the JVM gives it. Every operation that IEEE 754 defines as rounding an exact
result computes the exact result as a fraction, or for the square root as an
integer square root with enough bits, and rounds it with the rounding mode.

```inox-sem
(datatype RoundingMode
  (RNE)
  (RNA)
  (RTP)
  (RTN)
  (RTZ))

(datatype Rat
  (Rat (num Int) (den Int)))

(define (rat-add (a Rat) (b Rat)) Rat
  (match a ((Rat n d) (match b ((Rat m k) (Rat (+ (* n k) (* m d)) (* d k)))))))

(define (rat-mul (a Rat) (b Rat)) Rat
  (match a ((Rat n d) (match b ((Rat m k) (Rat (* n m) (* d k)))))))

(define (rat-div (a Rat) (b Rat)) Rat
  (match a
    ((Rat n d)
      (match b
        ((Rat m k) (if (< m 0) (Rat (- 0 (* n k)) (- 0 (* d m))) (Rat (* n k) (* d m))))))))

(define (rat-num (a Rat)) Int
  (match a ((Rat n _) n)))

(define (rat-cmp (a Rat) (b Rat)) Int
  (match a
    ((Rat n d)
      (match b
        ((Rat m k) (if (< (* n k) (* m d)) (- 0 1) (if (= (* n k) (* m d)) 0 1)))))))

(define (bitlen (n Int)) Int
  (if (<= n 0) 0 (+ 1 (bitlen (div n 2)))))

(define (rat-ilog2 (a Rat)) Int
  (match a
    ((Rat n d)
      (let ((k (- (bitlen n) (bitlen d))))
        (if (< k 0)
          (if (< (* n (pow2 (- 0 k))) d) (- k 1) k)
          (if (< n (* d (pow2 k))) (- k 1) k))))))

(define (isqrt-from (n Int) (x Int)) Int
  (let ((y (div (+ x (div n x)) 2)))
    (if (and (< 0 y) (< y x)) (isqrt-from n y) x)))

(define (isqrt (n Int)) Int
  (if (<= n 0) 0 (isqrt-from n (pow2 (div (+ (bitlen n) 1) 2)))))

(define (fp-bias (e Int)) Int
  (- (pow2 (- e 1)) 1))

(define (fp-max-exp (e Int)) Int
  (- (pow2 e) 1))

(define (fp-sign (e Int) (s Int) (x Int)) Bool
  (<= (pow2 (- (+ e s) 1)) x))

(define (fp-exp (e Int) (s Int) (x Int)) Int
  (mod (div x (pow2 (- s 1))) (pow2 e)))

(define (fp-frac (s Int) (x Int)) Int
  (mod x (pow2 (- s 1))))

(define (fp-nan (e Int) (s Int) (x Int)) Bool
  (and (= (fp-exp e s x) (fp-max-exp e)) (not (= (fp-frac s x) 0))))

(define (fp-inf (e Int) (s Int) (x Int)) Bool
  (and (= (fp-exp e s x) (fp-max-exp e)) (= (fp-frac s x) 0)))

(define (fp-zero (e Int) (s Int) (x Int)) Bool
  (and (= (fp-exp e s x) 0) (= (fp-frac s x) 0)))

(define (fp-bits (e Int) (s Int) (neg Bool) (be Int) (f Int)) Int
  (+ (if neg (pow2 (- (+ e s) 1)) 0) (+ (* be (pow2 (- s 1))) f)))

(define (fp-nan-bits (e Int) (s Int)) Int
  (fp-bits e s false (fp-max-exp e) (pow2 (- s 2))))

(define (fp-inf-bits (e Int) (s Int) (neg Bool)) Int
  (fp-bits e s neg (fp-max-exp e) 0))

(define (fp-zero-bits (e Int) (s Int) (neg Bool)) Int
  (fp-bits e s neg 0 0))

(define (fp-canonical (e Int) (s Int) (x Int)) Int
  (if (fp-nan e s x) (fp-nan-bits e s) x))

(define (fp-rat (e Int) (s Int) (x Int)) Rat
  (let ((be (fp-exp e s x))
        (f (fp-frac s x)))
    (let ((m (if (= be 0) f (+ f (pow2 (- s 1)))))
          (k (- (- (if (= be 0) 1 be) (fp-bias e)) (- s 1)))
          (sg (if (fp-sign e s x) (- 0 1) 1)))
      (if (< k 0) (Rat (* sg m) (pow2 (- 0 k))) (Rat (* sg (* m (pow2 k))) 1)))))
```

Rounding: `c` compares the dropped fraction with one half, and `inexact` says
whether anything was dropped.

```inox-sem
(define (round-up (rm RoundingMode) (neg Bool) (i Int) (c Int) (inexact Bool)) Bool
  (if (not inexact)
    false
    (match rm
      ((RNE) (or (< 0 c) (and (= c 0) (= (mod i 2) 1))))
      ((RNA) (<= 0 c))
      ((RTP) (not neg))
      ((RTN) neg)
      ((RTZ) false))))

(define (sign-cmp (a Int) (b Int)) Int
  (if (< a b) (- 0 1) (if (= a b) 0 1)))

(define (fp-overflow (rm RoundingMode) (e Int) (s Int) (neg Bool)) Int
  (if (match rm ((RNE) true) ((RNA) true) ((RTP) (not neg)) ((RTN) neg) ((RTZ) false))
    (fp-inf-bits e s neg)
    (fp-bits e s neg (- (fp-max-exp e) 1) (- (pow2 (- s 1)) 1))))

(define (fp-pack (rm RoundingMode) (e Int) (s Int) (neg Bool) (qe Int) (m Int)) Int
  (let ((carry (= m (pow2 s))))
    (let ((m2 (if carry (pow2 (- s 1)) m))
          (qe2 (if carry (+ qe 1) qe)))
      (if (= m2 0)
        (fp-zero-bits e s neg)
        (if (< m2 (pow2 (- s 1)))
          (fp-bits e s neg 0 m2)
          (let ((be (+ (+ qe2 (- s 1)) (fp-bias e))))
            (if (<= (fp-max-exp e) be)
              (fp-overflow rm e s neg)
              (fp-bits e s neg be (- m2 (pow2 (- s 1)))))))))))

(define (scaled (n Int) (d Int) (p Int)) Rat
  (if (< p 0) (Rat n (* d (pow2 (- 0 p)))) (Rat (* n (pow2 p)) d)))

(define (fp-round (rm RoundingMode) (e Int) (s Int) (q Rat)) Int
  (match q
    ((Rat n d)
      (let ((neg (< n 0)))
        (let ((a (Rat (abs n) d))
              (emin (- 1 (fp-bias e))))
          (let ((k (rat-ilog2 a)))
            (let ((qe (- (if (< k emin) emin k) (- s 1))))
              (match (scaled (abs n) d (- 0 qe))
                ((Rat sn sd)
                  (let ((i (div sn sd)) (r (mod sn sd)))
                    (fp-pack rm e s neg qe
                      (+ i (if (round-up rm neg i (sign-cmp (* 2 r) sd) (not (= r 0))) 1 0)))))))))))))

(define (fp-of-rat (rm RoundingMode) (e Int) (s Int) (q Rat)) Int
  (if (= (rat-num q) 0) (fp-zero-bits e s false) (fp-round rm e s q)))

(define (round-rat-int (rm RoundingMode) (q Rat)) Int
  (match q
    ((Rat n d)
      (let ((neg (< n 0)))
        (let ((i (div (abs n) d)) (r (mod (abs n) d)))
          (let ((m (+ i (if (round-up rm neg i (sign-cmp (* 2 r) d) (not (= r 0))) 1 0))))
            (if neg (- 0 m) m)))))))
```

The operations. A sum or difference that is exactly zero is `+0`, or `-0`
when rounding toward negative, unless both operands are zeros of the same
sign. `min` and `max` ignore a NaN operand unless both are NaN, and order `-0`
below `+0`.

```inox-sem
(define (is-rtn (rm RoundingMode)) Bool
  (match rm ((RTN) true) (_ false)))

(define (fp-add (rm RoundingMode) (e Int) (s Int) (x Int) (y Int)) Int
  (if (or (fp-nan e s x) (fp-nan e s y))
    (fp-nan-bits e s)
    (if (fp-inf e s x)
      (if (and (fp-inf e s y) (not (= (fp-sign e s x) (fp-sign e s y)))) (fp-nan-bits e s) x)
      (if (fp-inf e s y)
        y
        (let ((q (rat-add (fp-rat e s x) (fp-rat e s y))))
          (if (= (rat-num q) 0)
            (if (and (and (fp-zero e s x) (fp-zero e s y)) (= (fp-sign e s x) (fp-sign e s y)))
              x
              (fp-zero-bits e s (is-rtn rm)))
            (fp-round rm e s q)))))))

(define (fp-neg (e Int) (s Int) (x Int)) Int
  (if (fp-nan e s x)
    (fp-nan-bits e s)
    (if (fp-sign e s x) (- x (pow2 (- (+ e s) 1))) (+ x (pow2 (- (+ e s) 1))))))

(define (fp-abs (e Int) (s Int) (x Int)) Int
  (if (fp-sign e s x) (fp-neg e s x) (fp-canonical e s x)))

(define (fp-mul (rm RoundingMode) (e Int) (s Int) (x Int) (y Int)) Int
  (let ((neg (not (= (fp-sign e s x) (fp-sign e s y)))))
    (if (or (fp-nan e s x) (fp-nan e s y))
      (fp-nan-bits e s)
      (if (or (fp-inf e s x) (fp-inf e s y))
        (if (or (fp-zero e s x) (fp-zero e s y)) (fp-nan-bits e s) (fp-inf-bits e s neg))
        (if (or (fp-zero e s x) (fp-zero e s y))
          (fp-zero-bits e s neg)
          (fp-round rm e s (rat-mul (fp-rat e s x) (fp-rat e s y))))))))

(define (fp-div (rm RoundingMode) (e Int) (s Int) (x Int) (y Int)) Int
  (let ((neg (not (= (fp-sign e s x) (fp-sign e s y)))))
    (if (or (or (fp-nan e s x) (fp-nan e s y))
            (or (and (fp-inf e s x) (fp-inf e s y)) (and (fp-zero e s x) (fp-zero e s y))))
      (fp-nan-bits e s)
      (if (fp-inf e s x)
        (fp-inf-bits e s neg)
        (if (fp-inf e s y)
          (fp-zero-bits e s neg)
          (if (fp-zero e s y)
            (fp-inf-bits e s neg)
            (if (fp-zero e s x)
              (fp-zero-bits e s neg)
              (fp-round rm e s (rat-div (fp-rat e s x) (fp-rat e s y))))))))))

(define (fp-fma (rm RoundingMode) (e Int) (s Int) (x Int) (y Int) (z Int)) Int
  (let ((neg (not (= (fp-sign e s x) (fp-sign e s y)))))
    (if (or (or (fp-nan e s x) (fp-nan e s y)) (fp-nan e s z))
      (fp-nan-bits e s)
      (if (or (fp-inf e s x) (fp-inf e s y))
        (if (or (or (fp-zero e s x) (fp-zero e s y))
                (and (fp-inf e s z) (not (= (fp-sign e s z) neg))))
          (fp-nan-bits e s)
          (fp-inf-bits e s neg))
        (if (fp-inf e s z)
          z
          (let ((q (rat-add (rat-mul (fp-rat e s x) (fp-rat e s y)) (fp-rat e s z))))
            (if (= (rat-num q) 0)
              (if (and (or (fp-zero e s x) (fp-zero e s y)) (and (fp-zero e s z) (= (fp-sign e s z) neg)))
                z
                (fp-zero-bits e s (is-rtn rm)))
              (fp-round rm e s q))))))))

(define (fp-sqrt (rm RoundingMode) (e Int) (s Int) (x Int)) Int
  (if (fp-nan e s x)
    (fp-nan-bits e s)
    (if (fp-zero e s x)
      x
      (if (fp-sign e s x)
        (fp-nan-bits e s)
        (if (fp-inf e s x)
          x
          (match (fp-rat e s x)
            ((Rat n d)
              (let ((k (div (rat-ilog2 (Rat n d)) 2))
                    (emin (- 1 (fp-bias e))))
                (let ((qe (- (if (< k emin) emin k) (- s 1))))
                  (match (scaled n d (- 2 (* 2 qe)))
                    ((Rat sn sd)
                      (let ((m (div sn sd)) (exact (= (mod sn sd) 0)))
                        (let ((t (isqrt m)))
                          (let ((i (div t 2))
                                (half (= (mod t 2) 1))
                                (sticky (or (not exact) (not (= (* t t) m)))))
                            (let ((c (if half (if sticky 1 0) (- 0 1))))
                              (fp-pack rm e s false qe
                                (+ i (if (round-up rm false i c (or half sticky)) 1 0))))))))))))))))))

(define (fp-round-integral (rm RoundingMode) (e Int) (s Int) (x Int)) Int
  (if (or (or (fp-nan e s x) (fp-inf e s x)) (fp-zero e s x))
    (fp-canonical e s x)
    (let ((m (round-rat-int rm (fp-rat e s x))))
      (if (= m 0) (fp-zero-bits e s (fp-sign e s x)) (fp-round rm e s (Rat m 1))))))

(define (fp-cmp (e Int) (s Int) (x Int) (y Int)) Int
  (if (fp-inf e s x)
    (if (and (fp-inf e s y) (= (fp-sign e s x) (fp-sign e s y))) 0 (if (fp-sign e s x) (- 0 1) 1))
    (if (fp-inf e s y)
      (if (fp-sign e s y) 1 (- 0 1))
      (rat-cmp (fp-rat e s x) (fp-rat e s y)))))

(define (fp-max (e Int) (s Int) (x Int) (y Int) (max Bool)) Int
  (if (fp-nan e s x)
    (fp-canonical e s y)
    (if (fp-nan e s y)
      x
      (if (and (fp-zero e s x) (fp-zero e s y))
        (if (= max (fp-sign e s x)) y x)
        (if (= max (< (fp-cmp e s x y) 0)) y x)))))
```

Conversions. Casting to a floating-point format rounds the value of a
floating-point number, a bit-vector (read as signed or unsigned, as its type
says) or a real. Converting to a bit-vector rounds to an integer and saturates
at the bounds of the target, with NaN converting to zero, as on the JVM, where
SMT-LIB leaves these cases open. Converting NaN or an infinity to a real gets
stuck.

```inox-sem
(define (fp-to-int (rm RoundingMode) (e Int) (s Int) (x Int) (lo Int) (hi Int)) Int
  (if (fp-nan e s x)
    0
    (if (fp-inf e s x)
      (if (fp-sign e s x) lo hi)
      (let ((m (round-rat-int rm (fp-rat e s x))))
        (if (< m lo) lo (if (< hi m) hi m))))))

(define (fp-cast (rm RoundingMode) (e Int) (s Int) (v Value)) (Result Int)
  (match v
    ((FPV e2 s2 x)
      (if (fp-nan e2 s2 x)
        (Ok (fp-nan-bits e s))
        (if (fp-inf e2 s2 x)
          (Ok (fp-inf-bits e s (fp-sign e2 s2 x)))
          (if (fp-zero e2 s2 x)
            (Ok (fp-zero-bits e s (fp-sign e2 s2 x)))
            (Ok (fp-round rm e s (fp-rat e2 s2 x)))))))
    ((BVV sg w x) (Ok (fp-of-rat rm e s (Rat (bv-int sg w x) 1))))
    ((RealV n d) (Ok (fp-of-rat rm e s (Rat n d))))
    (_ (Stuck))))
```

```inox-sem
(define (eval-rm (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result RoundingMode)
  (let! ((v (eval P guarded fuel env e)))
    (match v
      ((RoundingModeV rm) (Ok rm))
      (_ (Stuck)))))

(datatype FPOp
  (FPAddOp)
  (FPSubOp)
  (FPMulOp)
  (FPDivOp)
  (FPMinOp)
  (FPMaxOp))

(define (fp-op (op FPOp) (rm RoundingMode) (e Int) (s Int) (x Int) (y Int)) Int
  (match op
    ((FPAddOp) (fp-add rm e s x y))
    ((FPSubOp) (fp-add rm e s x (fp-neg e s y)))
    ((FPMulOp) (fp-mul rm e s x y))
    ((FPDivOp) (fp-div rm e s x y))
    ((FPMinOp) (fp-max e s x y false))
    ((FPMaxOp) (fp-max e s x y true))))

(define (fp-binary (op FPOp) (rm RoundingMode) (a Value) (b Value)) (Result Value)
  (match a
    ((FPV e s x)
      (match b
        ((FPV e2 s2 y)
          (if (and (= e e2) (= s s2)) (Ok (FPV e s (fp-op op rm e s x y))) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(datatype FPRel
  (FPEqRel)
  (FPLtRel)
  (FPLeRel))

(define (fp-rel (rel FPRel) (a Value) (b Value)) (Result Value)
  (match a
    ((FPV e s x)
      (match b
        ((FPV e2 s2 y)
          (if (and (= e e2) (= s s2))
            (if (or (fp-nan e s x) (fp-nan e s y))
              (Ok (BoolV false))
              (let ((c (fp-cmp e s x y)))
                (match rel
                  ((FPEqRel) (Ok (BoolV (= c 0))))
                  ((FPLtRel) (Ok (BoolV (< c 0))))
                  ((FPLeRel) (Ok (BoolV (<= c 0)))))))
            (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(datatype FPClass
  (ZeroClass)
  (InfiniteClass)
  (NaNClass)
  (NegativeClass)
  (PositiveClass)
  (NormalClass)
  (SubnormalClass))

(define (fp-class (k FPClass) (v Value)) (Result Value)
  (match v
    ((FPV e s x)
      (let ((be (fp-exp e s x)) (nan (fp-nan e s x)))
        (match k
          ((ZeroClass) (Ok (BoolV (fp-zero e s x))))
          ((InfiniteClass) (Ok (BoolV (fp-inf e s x))))
          ((NaNClass) (Ok (BoolV nan)))
          ((NegativeClass) (Ok (BoolV (and (not nan) (fp-sign e s x)))))
          ((PositiveClass) (Ok (BoolV (and (not nan) (not (fp-sign e s x))))))
          ((NormalClass) (Ok (BoolV (and (not (= be 0)) (not (= be (fp-max-exp e)))))))
          ((SubnormalClass) (Ok (BoolV (and (= be 0) (not (fp-zero e s x)))))))))
    (_ (Stuck))))

(case eval (FPLiteral e s x)
  (Ok (FPV e s (fp-canonical e s x))))

(case eval (RoundNearestTiesToEven)
  (Ok (RoundingModeV (RNE))))

(case eval (RoundNearestTiesToAway)
  (Ok (RoundingModeV (RNA))))

(case eval (RoundTowardPositive)
  (Ok (RoundingModeV (RTP))))

(case eval (RoundTowardNegative)
  (Ok (RoundingModeV (RTN))))

(case eval (RoundTowardZero)
  (Ok (RoundingModeV (RTZ))))

(case eval (FPEquals lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-rel (FPEqRel) a b)))

(case eval (FPAdd rm lhs rhs)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-binary (FPAddOp) m a b)))

(case eval (FPSub rm lhs rhs)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-binary (FPSubOp) m a b)))

(case eval (FPMul rm lhs rhs)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-binary (FPMulOp) m a b)))

(case eval (FPDiv rm lhs rhs)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-binary (FPDivOp) m a b)))

(case eval (FPMin lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-binary (FPMinOp) (RNE) a b)))

(case eval (FPMax lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-binary (FPMaxOp) (RNE) a b)))

(case eval (FPUMinus expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((FPV e s x) (Ok (FPV e s (fp-neg e s x))))
      (_ (Stuck)))))

(case eval (FPAbs expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((FPV e s x) (Ok (FPV e s (fp-abs e s x))))
      (_ (Stuck)))))

(case eval (FPFMA rm e1 e2 e3)
  (let! ((m (eval-rm P guarded fuel env rm))
         (a (eval P guarded fuel env e1))
         (b (eval P guarded fuel env e2))
         (c (eval P guarded fuel env e3)))
    (match a
      ((FPV e s x)
        (match b
          ((FPV e2 s2 y)
            (match c
              ((FPV e3 s3 z)
                (if (and (and (= e e2) (= s s2)) (and (= e e3) (= s s3)))
                  (Ok (FPV e s (fp-fma m e s x y z)))
                  (Stuck)))
              (_ (Stuck))))
          (_ (Stuck))))
      (_ (Stuck)))))

(case eval (FPRound rm expr)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env expr)))
    (match a
      ((FPV e s x) (Ok (FPV e s (fp-round-integral m e s x))))
      (_ (Stuck)))))

(case eval (Sqrt rm expr)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env expr)))
    (match a
      ((FPV e s x) (Ok (FPV e s (fp-sqrt m e s x))))
      (_ (Stuck)))))

(case eval (FPCast e s rm expr)
  (let! ((m (eval-rm P guarded fuel env rm))
         (a (eval P guarded fuel env expr))
         (x (fp-cast m e s a)))
    (Ok (FPV e s x))))

(case eval (FPFromBinary e s expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((BVV _ w x) (if (= w (+ e s)) (Ok (FPV e s (fp-canonical e s x))) (Stuck)))
      (_ (Stuck)))))

(case eval (FPToBV w sg rm expr)
  (let! ((m (eval-rm P guarded fuel env rm)) (a (eval P guarded fuel env expr)))
    (match a
      ((FPV e s x)
        (let ((lo (if sg (- 0 (pow2 (- w 1))) 0))
              (hi (if sg (- (pow2 (- w 1)) 1) (- (pow2 w) 1))))
          (Ok (bv sg w (fp-to-int m e s x lo hi)))))
      (_ (Stuck)))))

(case eval (FPToReal expr)
  (let! ((a (eval P guarded fuel env expr)))
    (match a
      ((FPV e s x)
        (if (or (fp-nan e s x) (fp-inf e s x))
          (Stuck)
          (match (fp-rat e s x) ((Rat n d) (real n d)))))
      (_ (Stuck)))))

(case eval (FPLessThan lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-rel (FPLtRel) a b)))

(case eval (FPGreaterThan lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-rel (FPLtRel) b a)))

(case eval (FPLessEquals lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-rel (FPLeRel) a b)))

(case eval (FPGreaterEquals lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (fp-rel (FPLeRel) b a)))

(case eval (FPIsZero expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (ZeroClass) a)))

(case eval (FPIsInfinite expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (InfiniteClass) a)))

(case eval (FPIsNaN expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (NaNClass) a)))

(case eval (FPIsNegative expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (NegativeClass) a)))

(case eval (FPIsPositive expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (PositiveClass) a)))

(case eval (FPIsNormal expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (NormalClass) a)))

(case eval (FPIsSubnormal expr)
  (let! ((a (eval P guarded fuel env expr))) (fp-class (SubnormalClass) a)))
```

### Strings

A string is the list of its characters' codes. As SMT-LIB's `str.substr`,
`SubString` gives the characters from `start` up to `end`, excluded, and the
empty string when `start` is out of bounds or `end` isn't after it.

```inox-sem
(define (append-chars (xs (List Int)) (ys (List Int))) (List Int)
  (match xs
    ((Nil) ys)
    ((Cons x rest) (Cons x (append-chars rest ys)))))

(define (length (xs (List Int))) Int
  (match xs
    ((Nil) 0)
    ((Cons _ rest) (+ 1 (length rest)))))

(define (take (n Int) (xs (List Int))) (List Int)
  (if (<= n 0)
    (Nil)
    (match xs
      ((Nil) (Nil))
      ((Cons x rest) (Cons x (take (- n 1) rest))))))

(define (drop (n Int) (xs (List Int))) (List Int)
  (if (<= n 0)
    xs
    (match xs
      ((Nil) (Nil))
      ((Cons _ rest) (drop (- n 1) rest)))))

(define (eval-string (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result (List Int))
  (let! ((v (eval P guarded fuel env e)))
    (match v
      ((StringV cs) (Ok cs))
      (_ (Stuck)))))

(case eval (StringConcat lhs rhs)
  (let! ((a (eval-string P guarded fuel env lhs)) (b (eval-string P guarded fuel env rhs)))
    (Ok (StringV (append-chars a b)))))

(case eval (SubString expr start end)
  (let! ((cs (eval-string P guarded fuel env expr))
         (b (eval-int P guarded fuel env start))
         (c (eval-int P guarded fuel env end)))
    (if (or (< b 0) (<= c b))
      (Ok (StringV (Nil)))
      (Ok (StringV (take (- c b) (drop b cs)))))))

(case eval (StringLength expr)
  (let! ((cs (eval-string P guarded fuel env expr)))
    (Ok (IntV (length cs)))))
```

### Sets, bags and maps

Elements and keys are compared with `value-eq`, so a bag or a map of functions
gets stuck as soon as two of them are compared. A set doesn't compare an
element that contains a function, itself or in one of its parts, with the
others when it is built: it keeps it, even if an equal one is already in, so
the elements of a set must be distinct only among those without functions
(`distinct-values`). Checking whether such an element is in a set is the
proposition `ExtElementOfSet`, and whether a set of such elements is a subset of
another the proposition `ExtSubsetOf` (see below). The other operations still
compare such elements and keys with `value-eq`, and get stuck on them, or not,
depending on the order in which a set in them lists its elements: `type-of`
gives them no type (`comparable-type`). The arguments of an operation are
evaluated from left to right, so `ElementOfSet` and `MultiplicityInBag`
evaluate the element before the collection. A collection carries the types
that its literal gives, with the type parameters in scope replaced by what
they stand for, and an operation gives a collection of the types of its first
operand. Equality doesn't look at them.

```inox-sem
(define (set-contains (P Program) (fuel Int) (xs (List Value)) (v Value)) (Result Bool)
  (match xs
    ((Nil) (Ok false))
    ((Cons x rest)
      (let! ((same (value-eq P fuel x v)))
        (if same (Ok true) (set-contains P fuel rest v))))))

(define (contains-function (v Value)) Bool
  (match v
    ((ClosureV _ _ _) true)
    ((TupleV xs) (any-contains-function xs))
    ((ADTV _ _ xs) (any-contains-function xs))
    ((SetV _ xs) (any-contains-function xs))
    ((BagV _ xs) (any-contains-function-bag xs))
    ((MapV _ _ xs d) (or (any-contains-function-map xs) (contains-function d)))
    (_ false)))

(define (any-contains-function (xs (List Value))) Bool
  (match xs
    ((Nil) false)
    ((Cons x rest) (or (contains-function x) (any-contains-function rest)))))

(define (any-contains-function-bag (xs (List BagEntry))) Bool
  (match xs
    ((Nil) false)
    ((Cons (BagEntry x _) rest) (or (contains-function x) (any-contains-function-bag rest)))))

(define (any-contains-function-map (xs (List MapEntry))) Bool
  (match xs
    ((Nil) false)
    ((Cons (MapEntry k v) rest)
      (or (or (contains-function k) (contains-function v)) (any-contains-function-map rest)))))

;; the values of `xs` that contain no function
(define (without-functions (xs (List Value))) (List Value)
  (match xs
    ((Nil) (Nil))
    ((Cons x rest)
      (if (contains-function x) (without-functions rest) (Cons x (without-functions rest))))))

(define (set-insert (P Program) (fuel Int) (xs (List Value)) (v Value)) (Result (List Value))
  (if (contains-function v)
    (Ok (Cons v xs))
    (let! ((in (set-contains P fuel (without-functions xs) v)))
      (if in (Ok xs) (Ok (Cons v xs))))))

(define (set-insert-all (P Program) (fuel Int) (xs (List Value)) (vs (List Value))) (Result (List Value))
  (match vs
    ((Nil) (Ok xs))
    ((Cons v rest)
      (let! ((ys (set-insert P fuel xs v)))
        (set-insert-all P fuel ys rest)))))

(define (subset (P Program) (fuel Int) (xs (List Value)) (ys (List Value))) (Result Bool)
  (match xs
    ((Nil) (Ok true))
    ((Cons x rest)
      (let! ((in (set-contains P fuel ys x)))
        (if in (subset P fuel rest ys) (Ok false))))))

(define (set-filter (P Program) (fuel Int) (xs (List Value)) (ys (List Value)) (keep Bool)) (Result (List Value))
  (match xs
    ((Nil) (Ok (Nil)))
    ((Cons x rest)
      (let! ((in (set-contains P fuel ys x))
             (zs (set-filter P fuel rest ys keep)))
        (if (= in keep) (Ok (Cons x zs)) (Ok zs))))))

(define (eval-set (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result Value)
  (let! ((v (eval P guarded fuel env e)))
    (match v
      ((SetV _ _) (Ok v))
      (_ (Stuck)))))

(define (set-elems (v Value)) (List Value)
  (match v
    ((SetV _ xs) xs)
    (_ (Nil))))

(define (set-with (v Value) (xs (List Value))) Value
  (match v
    ((SetV base _) (SetV base xs))
    (_ v)))

(case eval (FiniteSet es base)
  (let! ((vs (eval-list P guarded fuel env es))
         (xs (set-insert-all P fuel (Nil) vs)))
    (Ok (SetV (resolve (env-types env) base) xs))))

(case eval (SetAdd set elem)
  (let! ((s (eval-set P guarded fuel env set))
         (v (eval P guarded fuel env elem))
         (ys (set-insert P fuel (set-elems s) v)))
    (Ok (set-with s ys))))

(case eval (ElementOfSet elem set)
  (let! ((v (eval P guarded fuel env elem))
         (s (eval-set P guarded fuel env set))
         (in (set-contains P fuel (set-elems s) v)))
    (Ok (BoolV in))))

(case eval (SubsetOf lhs rhs)
  (let! ((s (eval-set P guarded fuel env lhs))
         (u (eval-set P guarded fuel env rhs))
         (sub (subset P fuel (set-elems s) (set-elems u))))
    (Ok (BoolV sub))))

(case eval (SetIntersection lhs rhs)
  (let! ((s (eval-set P guarded fuel env lhs))
         (u (eval-set P guarded fuel env rhs))
         (zs (set-filter P fuel (set-elems s) (set-elems u) true)))
    (Ok (set-with s zs))))

(case eval (SetUnion lhs rhs)
  (let! ((s (eval-set P guarded fuel env lhs))
         (u (eval-set P guarded fuel env rhs))
         (zs (set-insert-all P fuel (set-elems s) (set-elems u))))
    (Ok (set-with s zs))))

(case eval (SetDifference lhs rhs)
  (let! ((s (eval-set P guarded fuel env lhs))
         (u (eval-set P guarded fuel env rhs))
         (zs (set-filter P fuel (set-elems s) (set-elems u) false)))
    (Ok (set-with s zs))))
```

A bag maps each element to its multiplicity, and leaves out the elements of
multiplicity zero or less. Building a bag keeps the last multiplicity given
for an element: setting the multiplicity of an element drops every entry equal
to it, as Inox does, so that the entries stay distinct whatever the equality. The union adds multiplicities, the intersection takes the
smaller one, and the difference subtracts them.

```inox-sem
(define (bag-get (P Program) (fuel Int) (xs (List BagEntry)) (v Value)) (Result Int)
  (match xs
    ((Nil) (Ok 0))
    ((Cons (BagEntry x n) rest)
      (let! ((same (value-eq P fuel x v)))
        (if same (Ok n) (bag-get P fuel rest v))))))

(define (bag-remove (P Program) (fuel Int) (xs (List BagEntry)) (v Value)) (Result (List BagEntry))
  (match xs
    ((Nil) (Ok (Nil)))
    ((Cons (BagEntry x n) rest)
      (let! ((same (value-eq P fuel x v)))
        (if same
          (bag-remove P fuel rest v)
          (let! ((ys (bag-remove P fuel rest v)))
            (Ok (Cons (BagEntry x n) ys))))))))

(define (bag-set (P Program) (fuel Int) (xs (List BagEntry)) (v Value) (n Int)) (Result (List BagEntry))
  (let! ((ys (bag-remove P fuel xs v)))
    (if (< 0 n) (Ok (Cons (BagEntry v n) ys)) (Ok ys))))

(define (min (a Int) (b Int)) Int
  (if (< a b) a b))

(datatype BagOp
  (IntersectionOp)
  (UnionOp)
  (DifferenceOp))

(define (bag-combine (op BagOp) (a Int) (b Int)) Int
  (match op
    ((IntersectionOp) (min a b))
    ((UnionOp) (+ a b))
    ((DifferenceOp) (- a b))))

(define (bag-merge (P Program) (fuel Int) (op BagOp) (acc (List BagEntry)) (xs (List BagEntry)) (ys (List BagEntry))) (Result (List BagEntry))
  (match xs
    ((Nil) (Ok acc))
    ((Cons (BagEntry x n) rest)
      (let! ((m (bag-get P fuel ys x))
             (acc2 (bag-set P fuel acc x (bag-combine op n m))))
        (bag-merge P fuel op acc2 rest ys)))))

(define (bag-add-all (P Program) (fuel Int) (acc (List BagEntry)) (xs (List BagEntry))) (Result (List BagEntry))
  (match xs
    ((Nil) (Ok acc))
    ((Cons (BagEntry x n) rest)
      (let! ((m (bag-get P fuel acc x))
             (acc2 (bag-set P fuel acc x (+ m n))))
        (bag-add-all P fuel acc2 rest)))))

(define (sub-bag (P Program) (fuel Int) (xs (List BagEntry)) (ys (List BagEntry))) (Result Bool)
  (match xs
    ((Nil) (Ok true))
    ((Cons (BagEntry x n) rest)
      (let! ((m (bag-get P fuel ys x)))
        (if (= n m) (sub-bag P fuel rest ys) (Ok false))))))

(define (eval-bag (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result Value)
  (let! ((v (eval P guarded fuel env e)))
    (match v
      ((BagV _ _) (Ok v))
      (_ (Stuck)))))

(define (bag-entries (v Value)) (List BagEntry)
  (match v
    ((BagV _ xs) xs)
    (_ (Nil))))

(define (bag-with (v Value) (xs (List BagEntry))) Value
  (match v
    ((BagV base _) (BagV base xs))
    (_ v)))

(define (eval-bag-entries (P Program) (guarded Bool) (fuel Int) (env Env) (acc (List BagEntry)) (es (List ExprPair))) (Result (List BagEntry))
  (match es
    ((Nil) (Ok acc))
    ((Cons (ExprPair k c) rest)
      (let! ((v (eval P guarded fuel env k))
             (n (eval-int P guarded fuel env c))
             (acc2 (bag-set P fuel acc v n)))
        (eval-bag-entries P guarded fuel env acc2 rest)))))

(case eval (FiniteBag es base)
  (let! ((xs (eval-bag-entries P guarded fuel env (Nil) es)))
    (Ok (BagV (resolve (env-types env) base) xs))))

(case eval (BagAdd bag elem)
  (let! ((b (eval-bag P guarded fuel env bag))
         (v (eval P guarded fuel env elem))
         (n (bag-get P fuel (bag-entries b) v))
         (ys (bag-set P fuel (bag-entries b) v (+ n 1))))
    (Ok (bag-with b ys))))

(case eval (MultiplicityInBag elem bag)
  (let! ((v (eval P guarded fuel env elem))
         (b (eval-bag P guarded fuel env bag))
         (n (bag-get P fuel (bag-entries b) v)))
    (Ok (IntV n))))

(case eval (BagIntersection lhs rhs)
  (let! ((b (eval-bag P guarded fuel env lhs))
         (c (eval-bag P guarded fuel env rhs))
         (zs (bag-merge P fuel (IntersectionOp) (Nil) (bag-entries b) (bag-entries c))))
    (Ok (bag-with b zs))))

(case eval (BagUnion lhs rhs)
  (let! ((b (eval-bag P guarded fuel env lhs))
         (c (eval-bag P guarded fuel env rhs))
         (zs (bag-add-all P fuel (bag-entries b) (bag-entries c))))
    (Ok (bag-with b zs))))

(case eval (BagDifference lhs rhs)
  (let! ((b (eval-bag P guarded fuel env lhs))
         (c (eval-bag P guarded fuel env rhs))
         (zs (bag-merge P fuel (DifferenceOp) (Nil) (bag-entries b) (bag-entries c))))
    (Ok (bag-with b zs))))
```

A map gives each key its value, or the default value. Building a map keeps
the last value given for a key: setting the value of a key drops every entry
of a key equal to it, as Inox does. Building a map evaluates the pairs before the default.
`MapMerge` takes the keys of the set `mask` from the first map, and the
others, and the default, from the second. Two maps are equal when they
give each key of either the same value, and their defaults are equal unless
these keys are all the values of the type of the keys, which is then finite:
their defaults are then the value of no key. That comparison checks every
key, and gets stuck if any check does, so the order in which a map lists its
entries doesn't change the result. The keys are counted without their
refinements, and the values of a type are counted only up to one more than
the number of keys, so that a wide type, such as that of the 64-bit vectors,
costs no more than a narrow one. A floating-point type has one NaN, and a sort
is finite when it has no equality of its own and isn't recursive.

```inox-sem
(define (map-get (P Program) (fuel Int) (xs (List MapEntry)) (k Value) (d Value)) (Result Value)
  (match xs
    ((Nil) (Ok d))
    ((Cons (MapEntry x v) rest)
      (let! ((same (value-eq P fuel x k)))
        (if same (Ok v) (map-get P fuel rest k d))))))

(define (map-remove (P Program) (fuel Int) (xs (List MapEntry)) (k Value)) (Result (List MapEntry))
  (match xs
    ((Nil) (Ok (Nil)))
    ((Cons (MapEntry x v) rest)
      (let! ((same (value-eq P fuel x k)))
        (if same
          (map-remove P fuel rest k)
          (let! ((ys (map-remove P fuel rest k)))
            (Ok (Cons (MapEntry x v) ys))))))))

(define (map-put (P Program) (fuel Int) (xs (List MapEntry)) (k Value) (v Value)) (Result (List MapEntry))
  (let! ((ys (map-remove P fuel xs k)))
    (Ok (Cons (MapEntry k v) ys))))

(define (same-entries (P Program) (fuel Int) (ks (List MapEntry)) (xs (List MapEntry)) (d Value) (ys (List MapEntry)) (e Value)) (Result Bool)
  (match ks
    ((Nil) (Ok true))
    ((Cons (MapEntry k _) rest)
      (let! ((a (map-get P fuel xs k d))
             (b (map-get P fuel ys k e))
             (same (value-eq P fuel a b))
             (others (same-entries P fuel rest xs d ys e)))
        (Ok (and same others))))))

;; the number of values of the erased type `t` where it is finite, or `c` where it has at least
;; `c` of them; the sorts are unfolded at most `k` times, so that a recursive sort is infinite
(define (count-upto (ss (List Sort)) (cs (List Constructor)) (k Int) (c Int) (t Type)) (Option Int)
  (match t
    ((BooleanType) (Some (min 2 c)))
    ((UnitType) (Some (min 1 c)))
    ((CharType) (Some (min 65536 c)))
    ((RoundingModeType) (Some (min 5 c)))
    ((BVType _ w) (Some (pow-upto 1 2 w c)))
    ;; 2^(e + s) bit patterns, of which the 2^s - 2 of NaN are one value
    ((FPType e s) (Some (min (+ (pow-upto (- (pow-upto 1 2 e c) 1) 2 s c) 3) c)))
    ((TupleType ts) (count-product ss cs k c ts))
    ((SetType u)
      (match (count-upto ss cs k c u)
        ((Some n) (Some (pow-upto 1 2 n c)))
        ((None) (None))))
    ((MapType u w)
      (match (count-upto ss cs k c u)
        ((Some n)
          (match (count-upto ss cs k c w)
            ((Some m) (Some (pow-upto 1 m n c)))
            ((None) (None))))
        ((None) (None))))
    ((ADTType s tps)
      (match (lookup-sort ss s)
        ((Ok (Sort _ tparams _ (None))) (count-ctors ss cs k c s (zip-params tparams tps) cs))
        (_ (None))))
    (_ (None))))

;; the product of the numbers of values of the types `ts`, up to `c`
(define (count-product (ss (List Sort)) (cs (List Constructor)) (k Int) (c Int) (ts (List Type))) (Option Int)
  (match ts
    ((Nil) (Some (min 1 c)))
    ((Cons t rest)
      (match (count-upto ss cs k c t)
        ((Some n)
          (match (count-product ss cs k c rest)
            ((Some m) (Some (min (* n m) c)))
            ((None) (None))))
        ((None) (None))))))

;; the sum, over the constructors of `xs` of the sort `s`, of the numbers of values of their fields
;; at the type arguments `targs`, up to `c`, unfolding the sorts at most `k` times
(define (count-ctors (ss (List Sort)) (cs (List Constructor)) (k Int) (c Int) (s Id) (targs (List Param)) (xs (List Constructor))) (Option Int)
  (if (<= k 0)
    (None)
    (match xs
      ((Nil) (Some 0))
      ((Cons (Constructor _ s2 fs) rest)
        (match (count-ctors ss cs k c s targs rest)
          ((Some m)
            (if (= s2 s)
              (match (count-product ss cs (- k 1) c (erase-all (subst-types targs (param-types fs))))
                ((Some n) (Some (min (+ n m) c)))
                ((None) (None)))
              (Some m)))
          ((None) (None)))))))

;; `acc` times `b` to the power `e`, or `c` if that is at least `c`, for `acc` and `b` not negative
(define (pow-upto (acc Int) (b Int) (e Int) (c Int)) Int
  (if (<= c acc)
    c
    (if (<= e 0)
      acc
      (if (<= b 1)
        (* acc b)
        (pow-upto (* acc b) b (- e 1) c)))))

;; the entries `xs` followed by the entries `ys`
(define (append-entries (xs (List MapEntry)) (ys (List MapEntry))) (List MapEntry)
  (match xs
    ((Nil) ys)
    ((Cons e rest) (Cons e (append-entries rest ys)))))

;; the number of different keys of the entries `es` that are not among `acc`
(define (distinct-keys (P Program) (fuel Int) (acc (List Value)) (es (List MapEntry))) (Result Int)
  (match es
    ((Nil) (Ok 0))
    ((Cons (MapEntry k _) rest)
      (let! ((in (set-contains P fuel acc k)))
        (if in
          (distinct-keys P fuel acc rest)
          (let! ((m (distinct-keys P fuel (Cons k acc) rest)))
            (Ok (+ m 1))))))))

;; the greater of two depths, where both are known
(define (depth-max (a (Option Int)) (b (Option Int))) (Option Int)
  (match a
    ((None) (None))
    ((Some x)
      (match b
        ((None) (None))
        ((Some y) (if (<= x y) (Some y) (Some x)))))))

;; a type of fields that has no count, whatever the type arguments
(define (countless-field (t Type)) Bool
  (match t
    ((IntegerType) true)
    ((RealType) true)
    ((StringType) true)
    ((FunctionType _ _) true)
    (_ false)))

(define (any-countless-field (ts (List Type))) Bool
  (match ts
    ((Nil) false)
    ((Cons t rest) (or (countless-field t) (any-countless-field rest)))))

;; one of the constructors `xs` of the sort `s` has a field without a count
(define (ctors-countless (s Id) (xs (List Constructor))) Bool
  (match xs
    ((Nil) false)
    ((Cons (Constructor _ s2 fs) rest)
      (or (and (= s2 s) (any-countless-field (param-types fs))) (ctors-countless s rest)))))

;; count-upto counts no value of the sort `s`: it doesn't unfold it, as it isn't a sort of `ss` or
;; has an equality, or one of its constructors has a field without a count
(define (sort-uncounted (ss (List Sort)) (cs (List Constructor)) (s Id)) Bool
  (match (lookup-sort ss s)
    ((Ok (Sort _ _ _ (None))) (ctors-countless s cs))
    (_ true)))

(datatype SortDepth
  (SortDepth (sort Id) (depth Int)))

(define (lookup-depth (ds (List SortDepth)) (s Id)) (Option Int)
  (match ds
    ((Nil) (None))
    ((Cons (SortDepth s2 d) rest) (if (= s2 s) (Some d) (lookup-depth rest s)))))

;; a depth at which count-upto counts the values of `t` exactly, given the depths `ds` of the sorts
;; that it counts: that of the sort of a datatype plus the greatest depth of its type arguments;
;; none where one of these sorts has no depth
(define (key-depth (ss (List Sort)) (cs (List Constructor)) (ds (List SortDepth)) (t Type)) (Option Int)
  (match t
    ((TupleType ts) (keys-depth ss cs ds ts))
    ((SetType u) (key-depth ss cs ds u))
    ((MapType u w) (depth-max (key-depth ss cs ds u) (key-depth ss cs ds w)))
    ((ADTType s ts)
      (if (sort-uncounted ss cs s)
        (Some 0)
        (match (lookup-depth ds s)
          ((None) (None))
          ((Some d)
            (match (keys-depth ss cs ds ts)
              ((None) (None))
              ((Some m) (Some (+ d m))))))))
    ((RefinementType _ u _) (key-depth ss cs ds u))
    ((SigmaType ps u) (depth-max (params-key-depth ss cs ds ps) (key-depth ss cs ds u)))
    (_ (Some 0))))

(define (keys-depth (ss (List Sort)) (cs (List Constructor)) (ds (List SortDepth)) (ts (List Type))) (Option Int)
  (match ts
    ((Nil) (Some 0))
    ((Cons t rest) (depth-max (key-depth ss cs ds t) (keys-depth ss cs ds rest)))))

(define (params-key-depth (ss (List Sort)) (cs (List Constructor)) (ds (List SortDepth)) (ps (List Param))) (Option Int)
  (match ps
    ((Nil) (Some 0))
    ((Cons (Param _ t) rest) (depth-max (key-depth ss cs ds t) (params-key-depth ss cs ds rest)))))

;; the greatest depth of the types of the fields of the constructors `xs` of the sort `s`
(define (ctors-depth (ss (List Sort)) (cs (List Constructor)) (ds (List SortDepth)) (s Id) (xs (List Constructor))) (Option Int)
  (match xs
    ((Nil) (Some 0))
    ((Cons (Constructor _ s2 fs) rest)
      (if (= s2 s)
        (depth-max (keys-depth ss cs ds (param-types fs)) (ctors-depth ss cs ds s rest))
        (ctors-depth ss cs ds s rest)))))

;; the depths of the sorts `ids` after one more iteration: one more than the greatest depth of the
;; types of their fields, where those are known
(define (step-depths (ss (List Sort)) (cs (List Constructor)) (ds (List SortDepth)) (ids (List Id))) (List SortDepth)
  (match ids
    ((Nil) (Nil))
    ((Cons s rest)
      (match (ctors-depth ss cs ds s cs)
        ((None) (step-depths ss cs ds rest))
        ((Some d) (Cons (SortDepth s (+ d 1)) (step-depths ss cs ds rest)))))))

(define (iter-depths (ss (List Sort)) (cs (List Constructor)) (k Int) (ds (List SortDepth))) (List SortDepth)
  (if (<= k 0) ds (iter-depths ss cs (- k 1) (step-depths ss cs ds (sort-ids ss)))))

;; the depths of the sorts: a sort that reaches itself through the types of its fields has none,
;; and the others have one after as many iterations as there are sorts
(define (sort-depths (ss (List Sort)) (cs (List Constructor))) (List SortDepth)
  (iter-depths ss cs (+ (sort-count ss) 1) (Nil)))

;; the number of values of the erased type `t`, up to `c`, counted at its depth; none where it has
;; no depth, as one of its sorts reaches itself through the types of its fields
(define (bounded-count (ss (List Sort)) (cs (List Constructor)) (c Int) (t Type)) (Option Int)
  (match (key-depth ss cs (sort-depths ss cs) t)
    ((None) (None))
    ((Some d) (count-upto ss cs d c t))))

;; the keys of the maps of the entries `xs` and `ys` are all the values of the type `t`: it is
;; finite, and has no more values than they have different keys. Where it is infinite, no key is
;; compared. The values of `t` are counted at a depth that is always deep enough (bounded-count).
(define (keys-cover (P Program) (fuel Int) (t Type) (xs (List MapEntry)) (ys (List MapEntry))) (Result Bool)
  (match P
    ((Program _ cs ss _ _ _)
      (match (bounded-count ss cs 1 (erase t))
        ((None) (Ok false))
        ((Some _)
          (let! ((n (distinct-keys P fuel (Nil) (append-entries xs ys))))
            (match (bounded-count ss cs (+ n 1) (erase t))
              ((Some c) (Ok (<= c n)))
              ((None) (Ok false)))))))))

(define (map-without (P Program) (fuel Int) (xs (List MapEntry)) (ks (List Value))) (Result (List MapEntry))
  (match xs
    ((Nil) (Ok (Nil)))
    ((Cons (MapEntry k v) rest)
      (let! ((in (set-contains P fuel ks k))
             (ys (map-without P fuel rest ks)))
        (if in (Ok ys) (Ok (Cons (MapEntry k v) ys)))))))

(define (map-take (P Program) (fuel Int) (acc (List MapEntry)) (ks (List Value)) (xs (List MapEntry)) (d Value)) (Result (List MapEntry))
  (match ks
    ((Nil) (Ok acc))
    ((Cons k rest)
      (let! ((v (map-get P fuel xs k d))
             (acc2 (map-put P fuel acc k v)))
        (map-take P fuel acc2 rest xs d)))))

(define (eval-map-entries (P Program) (guarded Bool) (fuel Int) (env Env) (acc (List MapEntry)) (es (List ExprPair))) (Result (List MapEntry))
  (match es
    ((Nil) (Ok acc))
    ((Cons (ExprPair k v) rest)
      (let! ((kv (eval P guarded fuel env k))
             (vv (eval P guarded fuel env v))
             (acc2 (map-put P fuel acc kv vv)))
        (eval-map-entries P guarded fuel env acc2 rest)))))

(case eval (FiniteMap pairs default kt vt)
  (let! ((xs (eval-map-entries P guarded fuel env (Nil) pairs))
         (d (eval P guarded fuel env default)))
    (Ok (MapV (resolve (env-types env) kt) (resolve (env-types env) vt) xs d))))

(case eval (MapApply map key)
  (let! ((m (eval P guarded fuel env map))
         (k (eval P guarded fuel env key)))
    (match m
      ((MapV _ _ xs d) (map-get P fuel xs k d))
      (_ (Stuck)))))

(case eval (MapUpdated map key value)
  (let! ((m (eval P guarded fuel env map))
         (k (eval P guarded fuel env key))
         (v (eval P guarded fuel env value)))
    (match m
      ((MapV kt vt xs d)
        (let! ((ys (map-put P fuel xs k v)))
          (Ok (MapV kt vt ys d))))
      (_ (Stuck)))))

(case eval (MapMerge mask map1 map2)
  (let! ((ks (eval-set P guarded fuel env mask))
         (m1 (eval P guarded fuel env map1))
         (m2 (eval P guarded fuel env map2)))
    (match m1
      ((MapV _ _ xs d1)
        (match m2
          ((MapV kt vt ys d2)
            (let! ((rest (map-without P fuel ys (set-elems ks)))
                   (zs (map-take P fuel rest (set-elems ks) xs d1)))
              (Ok (MapV kt vt zs d2))))
          (_ (Stuck))))
      (_ (Stuck)))))
```

### Uninterpreted functions

A model gives each instantiation of an uninterpreted function as a function of
its arguments, whose body is evaluated in an environment that binds only its
parameters. An instantiation is given by its resolved type arguments without
their refinements, which the sorts of a model don't have. Calling one doesn't consume fuel, as its body is fixed by the
model rather than by the program.

```inox-sem
(define (resolve (tenv (List TypeBinding)) (t Type)) Type
  :cases t)

(case resolve (IntegerType) t)
(case resolve (BooleanType) t)
(case resolve (UnitType) t)
(case resolve (CharType) t)
(case resolve (RealType) t)
(case resolve (StringType) t)
(case resolve (BVType _ _) t)
(case resolve (FPType _ _) t)
(case resolve (RoundingModeType) t)
(case resolve (TypeParameter x)
  (match (lookup-type tenv x)
    ((Some (TypeBinding _ u uenv)) (resolve uenv u))
    ((None) t)))
(case resolve (TupleType ts) (TupleType (resolve-all tenv ts)))
(case resolve (SetType u) (SetType (resolve tenv u)))
(case resolve (BagType u) (BagType (resolve tenv u)))
(case resolve (MapType u w) (MapType (resolve tenv u) (resolve tenv w)))
(case resolve (FunctionType ts u) (FunctionType (resolve-all tenv ts) (resolve tenv u)))
(case resolve (ADTType s ts) (ADTType s (resolve-all tenv ts)))
(case resolve (RefinementType x u prop) (RefinementType x (resolve tenv u) prop))
(case resolve (PropType) t)
(case resolve (PiType ps u) (PiType (resolve-params tenv ps) (resolve tenv u)))
(case resolve (SigmaType ps u) (SigmaType (resolve-params tenv ps) (resolve tenv u)))

(define (resolve-params (tenv (List TypeBinding)) (ps (List Param))) (List Param)
  (match ps
    ((Nil) (Nil))
    ((Cons (Param x t) rest) (Cons (Param x (resolve tenv t)) (resolve-params tenv rest)))))

(define (resolve-all (tenv (List TypeBinding)) (ts (List Type))) (List Type)
  (match ts
    ((Nil) (Nil))
    ((Cons t rest) (Cons (resolve tenv t) (resolve-all tenv rest)))))

(define (erase (t Type)) Type
  :cases t)

(case erase (IntegerType) t)
(case erase (BooleanType) t)
(case erase (UnitType) t)
(case erase (CharType) t)
(case erase (RealType) t)
(case erase (StringType) t)
(case erase (BVType _ _) t)
(case erase (FPType _ _) t)
(case erase (RoundingModeType) t)
(case erase (TypeParameter _) t)
(case erase (TupleType ts) (TupleType (erase-all ts)))
(case erase (SetType u) (SetType (erase u)))
(case erase (BagType u) (BagType (erase u)))
(case erase (MapType u w) (MapType (erase u) (erase w)))
(case erase (FunctionType ts u) (FunctionType (erase-all ts) (erase u)))
(case erase (ADTType s ts) (ADTType s (erase-all ts)))
(case erase (RefinementType _ u _) (erase u))
(case erase (PropType) t)
(case erase (PiType ps u) (FunctionType (erase-params ps) (erase u)))
(case erase (SigmaType ps u) (TupleType (append-types (erase-params ps) (Cons (erase u) (Nil)))))

(define (erase-all (ts (List Type))) (List Type)
  (match ts
    ((Nil) (Nil))
    ((Cons t rest) (Cons (erase t) (erase-all rest)))))

(define (erase-params (ps (List Param))) (List Type)
  (match ps
    ((Nil) (Nil))
    ((Cons (Param _ t) rest) (Cons (erase t) (erase-params rest)))))

(define (append-types (ts (List Type)) (us (List Type))) (List Type)
  (match ts
    ((Nil) us)
    ((Cons t rest) (Cons t (append-types rest us)))))

(define (lookup-interpretation (is (List Interpretation)) (f Id) (tps (List Type))) (Result Interpretation)
  (match is
    ((Nil) (Stuck))
    ((Cons i rest)
      (match i
        ((Interpretation g us _ _ _ _)
          (if (and (= f g) (= tps us)) (Ok i) (lookup-interpretation rest f tps)))))))

(case eval (UninterpretedCall f tps args)
  (let! ((vs (eval-list P guarded fuel env args)))
    (if (<= fuel 0)
      (OutOfFuel)
      (match P
        ((Program _ _ _ is _ _)
          (let! ((i (lookup-interpretation is f (erase-all (resolve-all (env-types env) tps)))))
            (match i
              ((Interpretation _ _ params _ _ body)
                (let! ((bs (bind-all params vs)))
                  (eval P guarded (- fuel 1) (Env (Nil) bs) body))))))))))
```

### Types

A value has a type when it has the type's shape, and is in the canonical form
that the operations above build: a real in lowest terms, a set, a bag or a map
without repeated elements or keys, a bag with positive multiplicities, a
character code below 2^16, and string characters at most `0x2FFFF`, as in
SMT-LIB. A value of an ADT type holds the type arguments of the type without
their refinements, has fields of the field types at the type arguments,
refinements included, also satisfies its sort's invariant, and a value of a refinement type its predicate,
for some fuel. A type parameter stands for the type it is bound to, and for a
type of its own values, as many as the integers, if it isn't bound. `PropType`, the type of propositions, has the
Booleans and the propositions as values.

A value of a function type is a closure whose parameters have the parameter
types of the function type, up to their refinements and with the type
parameters of each replaced by what they stand for where it was written
(`resolve`), and whose value on an
input of these types, where it has one, is of its result type. Outside of
these types, its value on an input of the parameter types without their
refinements (`erase`), where it has one, is of the result type without its
refinements. These types are erased once their type parameters are replaced by
what they stand for, so that a type parameter bound to a refinement loses it as
the refinement written out would, and are read without type bindings, where the
type parameters that are bound to nothing stand for the values of their own that they stand for
everywhere: the erased types read neither variables nor bound type parameters,
and mean the same wherever they are read: a lambda of `{x: Int | x > 0} => {y: Int | y > 0}` applied to `0`
may return `0`, but not a Boolean, as the body of a lambda is of the type of
its result whatever the refinements say. The types of the parameters matter
because the extensional equality of closures compares them on the inputs of
the types of the first one's parameters, without their refinements: a closure
of other parameter types would equal a lambda while disagreeing with it on
the inputs of the function type. The refinements of the parameters don't
matter to the equality: two lambdas that agree where the refinements hold
and differ elsewhere are different. Under `PartialFunctions`, function values
are partial, as Inox's lambdas are, which can get stuck or diverge when
applied: quantifiers and free variables range over these too. A function type
therefore always has values, also when its result type has none: the closure
that has no value on any input is one. An expression that applies a function
value where it has no value has no value either.

A value of a function type or of a dependent function type is also a closure
whose body type checks (`admissible`, under "Type-checked closures"), at the
type with its type parameters resolved, as do the closures it captures and
reads, and that the users of the semantics admit there (`admitted`, under
"Admissible programs"): quantifiers and free variables range over the closures
that a program can write, at their types without refinements.

Under `TotalFunctions`, termination is part of the type: a value of a function
type also has a value, for some fuel, on every input of its parameter types,
refinements included, which is then of its result type. Quantifiers and free
variables range over these total functions only, so that a function type whose
result type has no value has none either, unless its parameter types have none.
Outside of the parameter types, a value of the type may still get stuck or
diverge: the refinements of the parameters are the function's precondition.
The definitions of the program are not typed, and their termination is not part
of this mode: a proof that relies on it takes it as a hypothesis.

In both modes, a value of a function type or of a dependent function type is
also congruent (`congruent`): it gives equal results on equal inputs of its
parameter types without their refinements. Inputs are equal when their
elements are the same values (`same-upto`): functions extensionally, whatever
the equality of functions of the program, propositions when they hold alike
and fail alike, the values of a quotient by its equivalence, tuples, sets, bags,
maps and the values of the other sorts by their parts, and the others as
`value-eq` says. On two equal inputs, either neither has a value, whatever the fuel, or
both have one and these are the same. Sameness is a definition, by recursion
on the number `n` of applications that compare functions, and two values are
the same when they are the same for every `n`. It is not a question: the
answers that fix holds and types fix it too, so a hypothesis of sameness says
what the functions compared give. Two closures are then the same exactly when
no sequence of applications tells them apart, also for sorts that are recursive
through functions, and each closure is the same as itself. Sameness is not
`ext-equal`, which
finds no two functions equal under `NoFunctionEquality` and no two
propositions equal: compared with it, a function that returns a function
would be congruent in no program of Inox's default mode. The values of a sort
with an equality of its own are compared by calling that equality, so
sameness is reflexive on them only where the equality evaluates to `true`
on equal representations: an equality that gets stuck, or isn't reflexive,
leaves the functions that return such values without a type. A closure that tells equal values apart,
such as one that reads the representation of a quotient's value, is then of no
function type, and quantifiers and free variables range over congruent
functions only. Congruence is asked on the inputs without refinements, as Inox's
solver gives a function one result per class of inputs on all of them, not only
where the refinements of its parameters hold. A lambda that a query
writes may still tell equal values apart: its closure is then of no function
type, as one whose result has the wrong type is.

Types are checked in an environment, as the predicates of refinements can
refer to variables. The dependent types bind their parameters in it: a value
of `(PiType params to)` is a closure whose parameters have the types of
`params` and whose value on an input of these types, where it has one, is of
`to` with the parameters bound to the input (and of `to` without its
refinements on an input of the types without theirs), under `TotalFunctions`
has a value on each input of the types of `params`, and a value of `(SigmaType params to)` is a
tuple whose first elements have the parameters' types, each with the previous
ones bound, and whose last element has type `to` with all of them bound. A
type that a type parameter is bound to is checked in the environment of its
binding, without variables. A set, a bag or a map has its type only when the
types that it was built with are those of the type, as a closure's parameters
are, without refinements: its elements alone don't tell, an empty set has none,
and the values that a quantifier over its type ranges over are then those that
evaluation builds.

The quantifiers over values and fuel are in their own functions, so that
`has-type` itself is computable from them.

An evaluation that doesn't end has no value: a function that calls itself
forever runs out of fuel for every amount of fuel. Whether a value has a type
is not evaluated that way. A value has a refinement type when the predicate
holds of it, whatever fuel that takes, and a quantifier asks which values have
the types of its parameters: where the predicate of a refinement is a
proposition that quantifies over this refinement, these definitions are an
equation rather than a recursion, and the equation can have several
solutions, or none. With

    h(g) = not (forall x: {y: Int | h(g)}. false)

`h(g)` may hold (the type has values, and the quantifier doesn't hold) or not
(the type is empty, and the quantifier holds), and with

    h(g) = forall x: {y: Int | h(g)}. false

it can do neither. A closure that applies its parameter to itself gives such
an equation without any function of the program: with
`g = (s => forall x: {y: Unit | s(s)}. false)`, `g(g)` can neither hold nor
not hold. Inox treats the first two alike: it finds the first satisfiable with
`h(g)` true, and the second unsatisfiable with `h(g)` asserted as well as with
its negation.

A closure whose behaviour hangs on such a proposition can then have a
function type and not have it: with `Q = exists g: Unit => Bool. g == f` and
`f = (u => assume(Q) 0)`, `f` returns `0` and is not of `Unit => Bool` where
`Q` holds, which makes `Q` fail, and gets stuck and is of it where `Q` fails,
which makes `Q` hold. As a function type is contravariant, the type of a
closure on inputs of a function type then can't be decided either, which is
no closure of an actual program's concern. So the values of a function type
are the closures that are admitted (`admitted`, see Admissible programs):
the semantics declares the predicate and doesn't define it, and the proofs
assume of it only that the questions that admitted closures make are
well-founded.

```inox-sem
;; the values of the types without parameters, predicates or functions
(define (prim-has-type (v Value) (t Type)) Bool
  (match t
    ((IntegerType) (match v ((IntV _) true) (_ false)))
    ((BooleanType) (match v ((BoolV _) true) (_ false)))
    ((UnitType) (match v ((UnitV) true) (_ false)))
    ((CharType) (match v ((CharV c) (and (<= 0 c) (< c 65536))) (_ false)))
    ((RealType) (match v ((RealV n d) (and (< 0 d) (= (gcd (abs n) d) 1))) (_ false)))
    ((StringType) (match v ((StringV cs) (valid-chars cs)) (_ false)))
    ((BVType s w)
      (match v
        ((BVV s2 w2 x) (and (and (= s s2) (= w w2)) (and (<= 0 x) (< x (pow2 w)))))
        (_ false)))
    ((FPType e s)
      (match v
        ((FPV e2 s2 x)
          (and (and (= e e2) (= s s2)) (and (and (<= 0 x) (< x (pow2 (+ e s)))) (= x (fp-canonical e s x)))))
        (_ false)))
    ((RoundingModeType) (match v ((RoundingModeV _) true) (_ false)))
    (_ false)))

(define (has-type (P Program) (env Env) (v Value) (t Type)) Bool
  :cases t)

(case has-type (IntegerType) (prim-has-type v t))

(case has-type (BooleanType) (prim-has-type v t))

(case has-type (PropType)
  (match v ((BoolV _) true) ((PropV _ _) true) (_ false)))

(case has-type (UnitType) (prim-has-type v t))

(case has-type (CharType) (prim-has-type v t))

(case has-type (RealType) (prim-has-type v t))

(case has-type (StringType) (prim-has-type v t))

(case has-type (BVType s w) (prim-has-type v t))

(case has-type (FPType e s) (prim-has-type v t))

(case has-type (RoundingModeType) (prim-has-type v t))

(case has-type (TypeParameter x)
  (match (lookup-type (env-types env) x)
    ((Some (TypeBinding _ u uenv)) (transparent (has-type P (Env uenv (Nil)) v u)))
    ((None) (match v ((GenericV y _) (= x y)) (_ false)))))

(case has-type (TupleType ts)
  (match v ((TupleV vs) (have-types P env vs ts)) (_ false)))

(case has-type (SetType u)
  (match v
    ((SetV base xs)
      (and (= (erase base) (erase (resolve (env-types env) u)))
        (and (all-have-type P env xs u) (exists ((fuel Int)) (= (distinct-values P fuel xs) (Ok true))))))
    (_ false)))

(case has-type (BagType u)
  (match v
    ((BagV base xs)
      (and (= (erase base) (erase (resolve (env-types env) u)))
        (and (bag-has-type P env xs u) (exists ((fuel Int)) (= (distinct-values P fuel (bag-elems xs)) (Ok true))))))
    (_ false)))

(case has-type (MapType u w)
  (match v
    ((MapV kt vt xs d)
      (and (and (= (erase kt) (erase (resolve (env-types env) u))) (= (erase vt) (erase (resolve (env-types env) w))))
       (and (has-type P env d w)
        (and (map-has-type P env xs u w) (exists ((fuel Int)) (= (distinct-values P fuel (map-keys xs)) (Ok true)))))))
    (_ false)))

(case has-type (FunctionType from to)
  (match v
    ((ClosureV params _ cenv)
      (and (and (= (erase-all (resolve-all (env-types cenv) (param-types params))) (erase-all (resolve-all (env-types env) from)))
                (function-has-type P env v from to))
        (and (and (function-terminates P env v from) (congruent P v))
          (admitted P (resolve (env-types env) t) v))))
    (_ false)))

(case has-type (PiType ps to)
  (match v
    ((ClosureV params _ cenv)
      (and (and (= (erase-all (resolve-all (env-types cenv) (param-types params))) (erase-params (resolve-params (env-types env) ps)))
                (pi-has-type P env v ps to))
        (and (and (pi-terminates P env v ps) (congruent P v))
          (admitted P (resolve (env-types env) t) v))))
    (_ false)))

(case has-type (SigmaType ps to)
  (match v
    ((TupleV vs) (sigma-has-type P env vs ps to))
    (_ false)))

(case has-type (ADTType s args)
  (match v
    ((ADTV c tps vs)
      (match P
        ((Program _ cs ss _ _ _)
          (match (lookup-ctor cs c)
            ((Ok (Constructor _ s2 fields))
              (match (lookup-sort ss s)
                ((Ok (Sort _ tparams inv _))
                  (and (and (= s s2) (= tps (erase-all (resolve-all (env-types env) args))))
                    (and (params-have-types P (Env (bind-types tparams args (env-types env)) (Nil)) vs fields)
                      (match inv
                        ((None) true)
                        ((Some f) (invariant-holds P f args (env-types env) v))))))
                (_ false)))
            (_ false)))))
    (_ false)))

(case has-type (RefinementType x u prop)
  (and (has-type P env v u) (holds P (env-bind env x v) prop)))

(define (holds (P Program) (env Env) (prop Expr)) Bool
  (exists ((fuel Int) (v Value))
    (and (= (eval P true fuel env prop) (Ok v)) (value-holds P v))))

(define (invariant-holds (P Program) (f Id) (args (List Type)) (tenv (List TypeBinding)) (v Value)) Bool
  (exists ((fuel Int) (r Value))
    (and (= (call P true fuel f args tenv (Cons v (Nil))) (Ok r)) (value-holds P r))))

(define (function-has-type (P Program) (env Env) (f Value) (from (List Type)) (to Type)) Bool
  (forall ((vs (List Value)) (fuel Int) (r Value))
    (or (not (= (apply P true fuel f vs) (Ok r)))
      (and (or (not (have-types P (Env (Nil) (env-vars env)) vs (erase-all (resolve-all (env-types env) from))))
             (has-type P (Env (Nil) (env-vars env)) r (erase (resolve (env-types env) to))))
        (or (not (have-types P env vs from)) (has-type P env r to))))))

(define (pi-has-type (P Program) (env Env) (f Value) (ps (List Param)) (to Type)) Bool
  (forall ((vs (List Value)) (fuel Int) (r Value) (bs (List Binding)))
    (or (not (and (= (bind-all (param-ids ps) vs) (Ok bs)) (= (apply P true fuel f vs) (Ok r))))
      (and
        (or (not (have-types P (Env (Nil) (env-vars env)) vs (erase-params (resolve-params (env-types env) ps))))
          (has-type P (Env (Nil) (env-vars env)) r (erase (resolve (env-types env) to))))
        (or (not (params-have-types P env vs ps))
          (has-type P (Env (env-types env) (append-env bs (env-vars env))) r to))))))

;; under `TotalFunctions`, `f` has a value on every input of the types `from`
(define (function-terminates (P Program) (env Env) (f Value) (from (List Type))) Bool
  (match P
    ((Program _ _ _ _ _ (PartialFunctions)) true)
    ((Program _ _ _ _ _ (TotalFunctions))
      (forall ((vs (List Value)))
        (or (not (have-types P env vs from))
          (exists ((fuel Int) (r Value)) (= (apply P true fuel f vs) (Ok r))))))))

;; under `TotalFunctions`, `f` has a value on every input of the types of the parameters `ps`
(define (pi-terminates (P Program) (env Env) (f Value) (ps (List Param))) Bool
  (match P
    ((Program _ _ _ _ _ (PartialFunctions)) true)
    ((Program _ _ _ _ _ (TotalFunctions))
      (forall ((vs (List Value)))
        (or (not (params-have-types P env vs ps))
          (exists ((fuel Int) (r Value)) (= (apply P true fuel f vs) (Ok r))))))))

;; the closure `f` gives the same results on the same inputs of its parameter types without
;; their refinements, with its type parameters replaced by what they stand for: on two inputs
;; whose elements are, one by one, the same values at every depth (`same-upto`), either neither
;; has a value, whatever the fuel, or both have values that are the same at every depth
(define (congruent (P Program) (f Value)) Bool
  (match f
    ((ClosureV params _ cenv)
      (forall ((vs (List Value)) (ws (List Value)))
        (or (not (and (and (have-types P (Env (Nil) (Nil)) vs (erase-all (resolve-all (env-types cenv) (param-types params))))
                           (have-types P (Env (Nil) (Nil)) ws (erase-all (resolve-all (env-types cenv) (param-types params)))))
                      (forall ((n Int)) (all-same-upto P n vs ws))))
          (or
            (forall ((fuel Int) (x Value))
              (and (not (= (apply P true fuel f vs) (Ok x))) (not (= (apply P true fuel f ws) (Ok x)))))
            (exists ((fuel Int) (x Value) (y Value))
              (and (and (= (apply P true fuel f vs) (Ok x)) (= (apply P true fuel f ws) (Ok y)))
                (forall ((n Int)) (same-upto P n x y))))))))
    (_ false)))

;; whether `a` and `b` are the same as far as a congruent function can tell in `n` applications:
;; always when `n` is not positive; closures when, on each input of the first one's parameter
;; types without their refinements, neither has a value, whatever the fuel, or both have values
;; that are the same in `n - 1` applications, whatever the equality of functions of the program;
;; propositions when they hold alike and fail alike; tuples, and values of sorts without an
;; equality of their own, part by part; sets when each element of one is the same as one of the
;; other, bags when each element occurs in both as many times, maps when the values of their keys
;; are the same, and so are their defaults unless their keys are all the values of their key type;
;; and the other values, those of quotients included, as
;; `value-eq` says
(define (same-upto (P Program) (n Int) (a Value) (b Value)) Bool
  (if (<= n 0)
    true
    (match a
      ((ClosureV params _ cenv)
        (match b
          ((ClosureV _ _ _)
            (forall ((vs (List Value)))
              (or (not (have-types P (Env (Nil) (Nil)) vs
                         (erase-all (resolve-all (env-types cenv) (param-types params)))))
                (or
                  (forall ((fuel Int) (x Value))
                    (and (not (= (apply P true fuel a vs) (Ok x))) (not (= (apply P true fuel b vs) (Ok x)))))
                  (exists ((fuel Int) (x Value) (y Value))
                    (and (and (= (apply P true fuel a vs) (Ok x)) (= (apply P true fuel b vs) (Ok y)))
                      (same-upto P (- n 1) x y)))))))
          (_ false)))
      ((PropV _ _)
        (match b
          ((PropV _ _) (and (= (value-holds P a) (value-holds P b)) (= (value-fails P a) (value-fails P b))))
          (_ false)))
      ((TupleV xs) (match b ((TupleV ys) (all-same-upto P n xs ys)) (_ false)))
      ((SetV _ xs) (match b ((SetV _ ys) (and (same-subset P n xs ys) (same-subset P n ys xs))) (_ false)))
      ((BagV _ xs) (match b ((BagV _ ys) (and (same-counts P n (Nil) xs ys) (same-counts P n (Nil) ys xs))) (_ false)))
      ((MapV kt _ xs d)
        (match b
          ((MapV _ _ ys e)
            (and (or (same-upto P n d e) (exists ((fuel Int)) (= (keys-cover P fuel kt xs ys) (Ok true))))
              (and (same-entries-of P n (Nil) xs ys e) (same-entries-of P n (Nil) ys xs d))))
          (_ false)))
      ((ADTV c _ xs)
        (match (sort-equality P c)
          ((Some _) (exists ((fuel Int)) (= (value-eq P fuel a b) (Ok true))))
          ((None) (match b ((ADTV d _ ys) (and (= c d) (all-same-upto P n xs ys))) (_ false)))))
      (_ (exists ((fuel Int)) (= (value-eq P fuel a b) (Ok true)))))))

(define (all-same-upto (P Program) (n Int) (xs (List Value)) (ys (List Value))) Bool
  (match xs
    ((Nil) (match ys ((Nil) true) (_ false)))
    ((Cons x rest)
      (match ys
        ((Nil) false)
        ((Cons y more) (and (same-upto P n x y) (all-same-upto P n rest more)))))))

(define (same-member (P Program) (n Int) (xs (List Value)) (v Value)) Bool
  (match xs
    ((Nil) false)
    ((Cons x rest) (or (same-upto P n v x) (same-member P n rest v)))))

(define (same-subset (P Program) (n Int) (xs (List Value)) (ys (List Value))) Bool
  (match xs
    ((Nil) true)
    ((Cons x rest) (and (same-member P n ys x) (same-subset P n rest ys)))))

;; each element of `xs` that is not the same as one of `seen` occurs as many times in what
;; follows it in `xs` and in `ys`, counting the elements that are the same: an element of a bag
;; that occurs in several entries is counted once, with all of them
(define (same-counts (P Program) (n Int) (seen (List BagEntry)) (xs (List BagEntry)) (ys (List BagEntry))) Bool
  (match xs
    ((Nil) true)
    ((Cons (BagEntry x k) rest)
      (and (or (same-element P n seen x) (= (+ k (same-count P n rest x)) (same-count P n ys x)))
        (same-counts P n (Cons (BagEntry x k) seen) rest ys)))))

;; one of the elements of `seen` is the same as `x`
(define (same-element (P Program) (n Int) (seen (List BagEntry)) (x Value)) Bool
  (match seen
    ((Nil) false)
    ((Cons (BagEntry y _) rest) (or (same-upto P n x y) (same-element P n rest x)))))

(define (same-count (P Program) (n Int) (ys (List BagEntry)) (v Value)) Int
  (match ys
    ((Nil) 0)
    ((Cons (BagEntry y k) rest) (if (same-upto P n v y) (+ k (same-count P n rest v)) (same-count P n rest v)))))

;; each key of `xs` that is not the same as one of the keys of `seen` has the same value in the
;; map of the entries `ys` and the default `e`: an entry that an earlier one of the same key hides
;; isn't compared
(define (same-entries-of (P Program) (n Int) (seen (List MapEntry)) (xs (List MapEntry)) (ys (List MapEntry)) (e Value)) Bool
  (match xs
    ((Nil) true)
    ((Cons (MapEntry k v) rest)
      (and (or (same-key P n seen k) (same-entry P n ys e k v))
        (same-entries-of P n (Cons (MapEntry k v) seen) rest ys e)))))

;; one of the keys of `seen` is the same as `k`
(define (same-key (P Program) (n Int) (seen (List MapEntry)) (k Value)) Bool
  (match seen
    ((Nil) false)
    ((Cons (MapEntry k2 _) rest) (or (same-upto P n k k2) (same-key P n rest k)))))

;; `v` is the same as the value of the first key of `ys` that is the same as `k`, or as `e`
(define (same-entry (P Program) (n Int) (ys (List MapEntry)) (e Value) (k Value) (v Value)) Bool
  (match ys
    ((Nil) (same-upto P n v e))
    ((Cons (MapEntry k2 v2) rest) (if (same-upto P n k k2) (same-upto P n v v2) (same-entry P n rest e k v)))))

(define (sigma-has-type (P Program) (env Env) (vs (List Value)) (ps (List Param)) (to Type)) Bool
  (match ps
    ((Nil) (match vs ((Cons v (Nil)) (has-type P env v to)) (_ false)))
    ((Cons (Param x t) more)
      (match vs
        ((Cons v rest) (and (has-type P env v t) (sigma-has-type P (env-bind env x v) rest more to)))
        (_ false)))))

(define (param-types (ps (List Param))) (List Type)
  (match ps
    ((Nil) (Nil))
    ((Cons (Param _ t) rest) (Cons t (param-types rest)))))

(define (have-types (P Program) (env Env) (vs (List Value)) (ts (List Type))) Bool
  (match vs
    ((Nil) (match ts ((Nil) true) (_ false)))
    ((Cons v rest)
      (match ts
        ((Nil) false)
        ((Cons t more) (and (has-type P env v t) (have-types P env rest more)))))))

;; each parameter is bound for the types of the next ones, which may depend on it
(define (params-have-types (P Program) (env Env) (vs (List Value)) (ps (List Param))) Bool
  (match vs
    ((Nil) (match ps ((Nil) true) (_ false)))
    ((Cons v rest)
      (match ps
        ((Nil) false)
        ((Cons (Param x t) more) (and (has-type P env v t) (params-have-types P (env-bind env x v) rest more)))))))

(define (all-have-type (P Program) (env Env) (vs (List Value)) (t Type)) Bool
  (match vs
    ((Nil) true)
    ((Cons v rest) (and (has-type P env v t) (all-have-type P env rest t)))))

(define (bag-has-type (P Program) (env Env) (xs (List BagEntry)) (t Type)) Bool
  (match xs
    ((Nil) true)
    ((Cons (BagEntry x n) rest) (and (and (< 0 n) (has-type P env x t)) (bag-has-type P env rest t)))))

(define (map-has-type (P Program) (env Env) (xs (List MapEntry)) (t Type) (u Type)) Bool
  (match xs
    ((Nil) true)
    ((Cons (MapEntry k v) rest)
      (and (and (has-type P env k t) (has-type P env v u)) (map-has-type P env rest t u)))))

(define (valid-chars (cs (List Int))) Bool
  (match cs
    ((Nil) true)
    ((Cons c rest) (and (and (<= 0 c) (<= c 196607)) (valid-chars rest)))))

;; the formats of floating-point numbers that the operations are defined on, as in SMT-LIB
(define (fp-format (e Int) (s Int)) Bool
  (and (<= 1 e) (<= 2 s)))

;; the bits of a floating-point number of a format of the operations
(define (fp-bits-ok (e Int) (s Int) (x Int)) Bool
  (and (fp-format e s) (and (<= 0 x) (< x (pow2 (+ e s))))))

;; the scalars within the ranges of their types: characters, strings of valid characters,
;; normalized fractions, the bits of bit-vectors of positive widths, and the bits of
;; floating-point numbers of their formats, with the one NaN that the operations give
(define (value-in-range (v Value)) Bool
  (match v
    ((CharV c) (and (<= 0 c) (< c 65536)))
    ((RealV n d) (and (< 0 d) (= (gcd (abs n) d) 1)))
    ((StringV cs) (valid-chars cs))
    ((BVV _ w x) (and (< 0 w) (and (<= 0 x) (< x (pow2 w)))))
    ((FPV e s x) (and (fp-bits-ok e s x) (= (fp-canonical e s x) x)))
    (_ true)))

(define (distinct-values (P Program) (fuel Int) (xs (List Value))) (Result Bool)
  (match xs
    ((Nil) (Ok true))
    ((Cons x rest)
      (if (contains-function x)
        (distinct-values P fuel rest)
        (let! ((in (set-contains P fuel (without-functions rest) x)))
          (if in (Ok false) (distinct-values P fuel rest)))))))

(define (bag-elems (xs (List BagEntry))) (List Value)
  (match xs
    ((Nil) (Nil))
    ((Cons (BagEntry x _) rest) (Cons x (bag-elems rest)))))

(define (map-keys (xs (List MapEntry))) (List Value)
  (match xs
    ((Nil) (Nil))
    ((Cons (MapEntry k _) rest) (Cons k (map-keys rest)))))

;; the values that equality compares as values: integers, Booleans, reals, bit-vectors, strings
;; and the values of type parameters
(define (eq-prim (v Value)) Bool
  (match v
    ((IntV _) true)
    ((BoolV _) true)
    ((RealV _ _) true)
    ((BVV _ _ _) true)
    ((StringV _) true)
    ((GenericV _ _) true)
    (_ false)))

(define (mem-value (v Value) (xs (List Value))) Bool
  (match xs
    ((Nil) false)
    ((Cons y rest) (or (= v y) (mem-value v rest)))))

;; the values of `eq-prim` among `xs` are distinct, as the set and map operations keep them
(define (prims-distinct (xs (List Value))) Bool
  (match xs
    ((Nil) true)
    ((Cons x rest) (and (or (not (eq-prim x)) (not (mem-value x rest))) (prims-distinct rest)))))
```

### Type-checked closures

A closure's body *type checks* when `type-of` gives it a type, in the context
of the types of the closure's parameters and of the captured values that it
reads (those that `trim-vars` keeps, under "Captured environments"), so that equivalent closures check alike. The
check is of types without refinements: the types it gives have none (it erases
those of variables, fields, parameters and results), and it never evaluates a
predicate. It covers the forms whose
values the proofs relate by their types; on any other form it gives no type.
A lambda type checks only where the variables that it captures are variables
of the context (`ctx-vars`) of declared types (`free-ctx`, `declared-type`): a function may return a
proposition, which a `Let` may bind, and a closure that captured it would
have a context that no type of the program gives.
The check takes the functions of a program as
*instances*: a function at type arguments, with the types of its parameters and
of its result. A call type checks at an instance whose parameter types are
those of the arguments, and the instances are consistent when their types are
the declared types of the function's parameters and result, with its type
parameters standing for the instance's type arguments, and the body of each
type checks at its result type, in the context of its parameter types, and
the type arguments of each are as many as the function's type parameters and are types of
the program's sorts (`instances-ok`). An instance is thus determined by the function and its type
arguments, so that consistent instances of different values agree.
The check takes the uninterpreted functions likewise, as instances of another
kind (`Interp`): an uninterpreted function at type arguments, with the types of
its parameters and of its result. A call of an uninterpreted function type
checks at such an instance as a call of a function does, and the instance is
consistent when the program has an interpretation at these type arguments,
the one that evaluation calls, whose types are those of the instance, and its
body type checks at the result type, in the context of its parameter types and
of no type parameters, as evaluation binds only its parameters. An instance of
an uninterpreted function is thus determined by it and its type arguments too. A type parameter of the closure's environment stands for the
type it is bound to (`subst-type`, which also erases the type, as the check never
looks inside refinements and dependent types: a type parameter in the base of a
refinement stands for its type as well).

Some forms are checked more strictly than their values need, as the proofs
relate the values of a type by their parts. A constructor of a sort with an
equality of its own has fields of types with an equality (`eq-type`), the types
that bags hold: not functions nor propositions, which the custom equality could
tell apart where they are related, and its equality has an instance that
compares two such lists of fields to Booleans (`equality-ok`), as `value-eq`
calls it on the fields of the values it compares. A proposition's assumption has free
variables of types whose related values are the same, without sets and maps,
which related values may list in another order, so that the assumption tells
apart only values that are the same anyway; or it is an instance of a third
kind, under "Assumptions about function values" below. An operation that compares values
other than the elements of bags has values to compare of a type whose values
hold no functions (`comparable-type`): equality, the operations of maps, and
those of sets but for literals, insertions and unions. Two related sets of
functions may list them in another order, or one of them a different number of
times, and comparing such sets gets stuck, or not, depending on that. A merge of
maps has keys that its mask, a set, may list in another order, so they hold no
bags, propositions or data of a sort with an equality of its own either
(`fo-type`). A proposition is checked only for its free variables being in the
context.

#### Assumptions about function values

A function may assume a proposition about function values, such as
`h(f) = assume(forall x: Int. f(x) > 0) f(0)`, or about sets, maps and data that
hold some, or whose elements related values list in another order. Such an assumption type checks at an instance of its own kind
(`Assumption`): the proposition, with the types of its type parameters and of
its free variables. The instance is consistent when the proposition type checks
(`prop-checks`): the bodies of its quantifiers, its operands and the predicates in
the types that it quantifies over are Booleans that `type-of` gives a type, or
such propositions. So an assumption may call functions that make assumptions of
their own, or the function that makes it.

Only what the body of a function of the program assumes, at any depth
(`functions-assume`), of values that `eq-vars` leaves out, has such an instance, and what is
the same up to the names of variables and of type parameters (`same-assumption`), as the bodies of
equivalent closures may differ in them ("Equivalent values").
Programs without one type check as if there were none.

Two functions with equal results are related, and so must be what is assumed of
them: `h(f)` and `h(g)` have to give equal results where `f` and `g` do. That a
proposition holds is asked of the oracle, and an oracle may answer a question
that its definition doesn't determine as it likes, differently for `f` and `g`: for
`h(f) = assume(h(f) = 0) 0`, both answers fit. So for programs with
such instances the proofs assume that the results of code that type checks don't depend
on questions that aren't determined, and, under `PartialFunctions`, that its evaluation
ends, as a quantifier holds where an instance is stuck and not where it diverges. The first is so
where the recursion that goes through assumptions decreases, whatever other
recursion does ("Admissible programs"). Programs without such instances need
neither.

`value-checks` says that a value is of a type as far as the check goes: a
scalar of the type within its range (`value-in-range`), a value of its own at a
type parameter (which the substitution of the check leaves only where the
environment doesn't bind it), data of the type arguments of the type, as evaluation records them in
the value, tuples and collections whose parts check at the types of their
parts, propositions whose captured values check, and closures whose bodies type
check at the type, in some context of types of the variables that their
environment binds, at which their captured values check, and whose bodies are
pure: without propositions nor assumptions of propositions (`pure-expr`), which
have no type of their own that a function could return. Such a closure has no
type bindings, as one with its types substituted is equivalent, and its context,
the types of the parameters that its body reads (`reads-declared`) and those that
annotate its body are of the sorts of the program (`declared-type`) and without
propositions: a value that names other sorts, such as an empty set of elements
of an unknown sort, is left out, as is a type parameter bound inside it. The
closures of a list of lambdas `L` check whatever their bodies, in the context of their entry, with
type bindings of the sorts of the program: those
of the program and of what is asked of it (`lambdas`), which evaluation makes,
each with the types of the variables of its scope, resolved in the type
bindings of the closure and without their refinements (a lambda of a generic function has type parameters in
its scope); a lambda fixes the types of its free variables, as an empty set
checks at any element type. Either context gives a type to each captured
variable that the lambda reads (`ctx-covers`), and binds no variable that the
closure doesn't capture (`ctx-bound`), as type annotations of a body may read
variables that its type doesn't depend on. The context is not
inferred from the values: a value doesn't tell the type it is used at (an
empty set checks at any element type). Collections are annotated with the
erasure of their type, and the elements of sets and the keys of maps that
equality compares as values are distinct (`prims-distinct`), as the operations
keep them, and multiplicities are positive; the elements of sets and bags
and the keys of maps are distinct by the equality of the program
(`distinct-values`), as `has-type` asks of them and the operations keep them
(a bag's multiplicity reads its first entry where equality compares them all); bags hold elements of types with an
equality (`bag-elem-type`), as `type-of` asks of their operations; data of a
sort with a custom equality has an instance of it at its type arguments
(`equality-ok`) and fields of types with an equality (`eq-types`), as
`type-of` asks of its constructor.

A value is admissible at a type where an equivalent value (`equiv-value`)
checks at it, under instances whose bodies type check. Two closures that read
one captured value through two variables, such as `() => (x1, x2)` with both
`3`, may type it at an integer and a type parameter, which one variable can't:
so that equivalent values are admissible alike, the closure that reads it
through one variable is admissible where the other is.

```inox-sem
(define (scalar-type (t Type)) Bool
  (match t
    ((IntegerType) true)
    ((BooleanType) true)
    ((UnitType) true)
    ((CharType) true)
    ((RealType) true)
    ((StringType) true)
    ((BVType _ _) true)
    ((FPType _ _) true)
    ((RoundingModeType) true)
    (_ false)))

;; the type of an operator of a scalar type on one operand of that type
(define (scalar-1 (a (Option Type))) (Option Type)
  (match a
    ((Some t) (if (scalar-type t) (Some t) (None)))
    ((None) (None))))

;; the type of an operator of a scalar type on two operands of that type
(define (scalar-2 (a (Option Type)) (b (Option Type))) (Option Type)
  (match a
    ((Some t)
      (match b
        ((Some u) (if (and (scalar-type t) (= u t)) (Some t) (None)))
        ((None) (None))))
    ((None) (None))))

(define (is-type (u Type) (a (Option Type))) Bool
  (match a
    ((Some t) (= t u))
    ((None) false)))

(define (is-some-type (a (Option Type))) Bool
  (match a
    ((Some _) true)
    ((None) false)))

(define (erase-type (a (Option Type))) (Option Type)
  (match a
    ((Some t) (Some (erase t)))
    ((None) (None))))

;; the type of the variable `x` in the context `ctx`, the first binding of `x`
(define (ctx-type (ctx (List Param)) (x Id)) (Option Type)
  (match ctx
    ((Nil) (None))
    ((Cons (Param y t) rest) (if (= x y) (Some t) (ctx-type rest x)))))

(define (zip-params (xs (List Id)) (ts (List Type))) (List Param)
  (match xs
    ((Nil) (Nil))
    ((Cons x rest)
      (match ts
        ((Nil) (Nil))
        ((Cons t more) (Cons (Param x t) (zip-params rest more)))))))

(define (append-params (ps (List Param)) (qs (List Param))) (List Param)
  (match ps
    ((Nil) qs)
    ((Cons p rest) (Cons p (append-params rest qs)))))

(define (subst-type (s (List Param)) (t Type)) Type
  :cases t)

(case subst-type (TypeParameter x)
  (match (ctx-type s x)
    ((Some u) u)
    ((None) (TypeParameter x))))

(case subst-type (TupleType ts) (TupleType (subst-types s ts)))

(case subst-type (SetType u) (SetType (subst-type s u)))

(case subst-type (BagType u) (BagType (subst-type s u)))

(case subst-type (MapType u w) (MapType (subst-type s u) (subst-type s w)))

(case subst-type (FunctionType ts u) (FunctionType (subst-types s ts) (subst-type s u)))

(case subst-type (ADTType srt ts) (ADTType srt (subst-types s ts)))

(case subst-type (RefinementType _ u _) (subst-type s u))

(case subst-type (PiType ps u) (FunctionType (subst-params s ps) (subst-type s u)))

(case subst-type (SigmaType ps u)
  (TupleType (append-types (subst-params s ps) (Cons (subst-type s u) (Nil)))))

(case subst-type (IntegerType) (IntegerType))

(case subst-type (BooleanType) (BooleanType))

(case subst-type (UnitType) (UnitType))

(case subst-type (CharType) (CharType))

(case subst-type (RealType) (RealType))

(case subst-type (StringType) (StringType))

(case subst-type (BVType sg w) (BVType sg w))

(case subst-type (FPType ex m) (FPType ex m))

(case subst-type (RoundingModeType) (RoundingModeType))

(case subst-type (PropType) (PropType))

(define (subst-types (s (List Param)) (ts (List Type))) (List Type)
  (match ts
    ((Nil) (Nil))
    ((Cons t rest) (Cons (subst-type s t) (subst-types s rest)))))

(define (subst-params (s (List Param)) (ps (List Param))) (List Type)
  (match ps
    ((Nil) (Nil))
    ((Cons (Param _ t) rest) (Cons (subst-type s t) (subst-params s rest)))))

(define (ctor-sort (cs (List Constructor)) (c Id)) (Option Id)
  (match (lookup-ctor cs c)
    ((Ok (Constructor _ s _)) (Some s))
    (_ (None))))

;; the type parameters `xs` and the type arguments `ts` are as many
(define (same-arity (xs (List Id)) (ts (List Type))) Bool
  (match xs
    ((Nil) (match ts ((Nil) true) (_ false)))
    ((Cons _ rest) (match ts ((Nil) false) ((Cons _ more) (same-arity rest more))))))

;; the types of the fields of the constructor `c` of the sort `s` at the type arguments `tps`,
;; as many as the type parameters of the sort
(define (field-types (cs (List Constructor)) (ss (List Sort)) (s Id) (tps (List Type)) (c Id)) (Option (List Type))
  (match (lookup-ctor cs c)
    ((Ok (Constructor _ s2 fields))
      (match (lookup-sort ss s)
        ((Ok (Sort _ tparams _ _))
          (if (and (= s2 s) (same-arity tparams tps)) (Some (subst-types (zip-params tparams tps) (param-types fields))) (None)))
        (_ (None))))
    (_ (None))))

(define (field-type (sel Id) (fs (List Param))) (Option Type)
  (match fs
    ((Nil) (None))
    ((Cons (Param f t) rest) (if (= f sel) (Some t) (field-type sel rest)))))

;; the types of the field `sel` in the constructors of the sort `s` that have it, without
;; refinements
(define (selector-types (cs (List Constructor)) (s Id) (sub (List Param)) (sel Id)) (List Type)
  (match cs
    ((Nil) (Nil))
    ((Cons (Constructor _ s2 fs) rest)
      (if (= s2 s)
        (match (field-type sel fs)
          ((Some t) (Cons (erase (subst-type sub t)) (selector-types rest s sub sel)))
          ((None) (selector-types rest s sub sel)))
        (selector-types rest s sub sel)))))

(define (all-same-type (t Type) (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons u rest) (and (= u t) (all-same-type t rest)))))

;; the type of the field `sel` of the sort `s` at `tps`, as many as the parameters of `s`: the same in
;; every constructor that has it
(define (selector-type (cs (List Constructor)) (ss (List Sort)) (s Id) (tps (List Type)) (sel Id)) (Option Type)
  (match (lookup-sort ss s)
    ((Ok (Sort _ tparams _ _))
      (if (same-arity tparams tps)
        (match (selector-types cs s (zip-params tparams tps) sel)
          ((Cons t rest) (if (all-same-type t rest) (Some t) (None)))
          ((Nil) (None)))
        (None)))
    (_ (None))))

(define (sort-has-equality (ss (List Sort)) (s Id)) Bool
  (match (lookup-sort ss s)
    ((Ok (Sort _ _ _ eq))
      (match eq
        ((Some _) true)
        ((None) false)))
    (_ false)))

(define (ids-fit (xs (List Id)) (ts (List Type))) Bool
  (match xs
    ((Nil) true)
    ((Cons _ rest)
      (match ts
        ((Nil) false)
        ((Cons _ more) (ids-fit rest more))))))

(define (sort-arity-fits (ss (List Sort)) (s Id) (tps (List Type))) Bool
  (match (lookup-sort ss s)
    ((Ok (Sort _ tparams _ _)) (ids-fit tparams tps))
    (_ false)))

;; each data type in the type, at any depth, is of one of the sorts `ss`, at as many type
;; arguments as the sort has type parameters, and the type has no propositions
(define (declared-type (ss (List Sort)) (t Type)) Bool
  :cases t)

(case declared-type (TupleType ts) (declared-types ss ts))

(case declared-type (SetType u) (declared-type ss u))

(case declared-type (BagType u) (declared-type ss u))

(case declared-type (MapType u w) (and (declared-type ss u) (declared-type ss w)))

(case declared-type (FunctionType ts u) (and (declared-types ss ts) (declared-type ss u)))

(case declared-type (ADTType srt ts)
  (and (match (lookup-sort ss srt) ((Ok (Sort _ tparams _ _)) (same-arity tparams ts)) (_ false))
    (declared-types ss ts)))

(case declared-type (RefinementType _ u _) (declared-type ss u))

(case declared-type (PiType ps u) (and (declared-params ss ps) (declared-type ss u)))

(case declared-type (SigmaType ps u) (and (declared-params ss ps) (declared-type ss u)))

(case declared-type (TypeParameter _) true)

(case declared-type (IntegerType) true)

(case declared-type (BooleanType) true)

(case declared-type (UnitType) true)

(case declared-type (CharType) true)

(case declared-type (RealType) true)

(case declared-type (StringType) true)

(case declared-type (BVType _ _) true)

(case declared-type (FPType _ _) true)

(case declared-type (RoundingModeType) true)

(case declared-type (PropType) false)

(define (declared-types (ss (List Sort)) (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons t rest) (and (declared-type ss t) (declared-types ss rest)))))

(define (declared-params (ss (List Sort)) (ps (List Param))) Bool
  (match ps
    ((Nil) true)
    ((Cons (Param _ t) rest) (and (declared-type ss t) (declared-params ss rest)))))

;; the variables of `rest` that occur free in `e`, at the erasures of their types in `ctx`, of
;; which `rest` is a suffix: those that a lambda `e` captures in the context `ctx`
(define (free-ctx (e Expr) (ctx (List Param)) (rest (List Param))) (List Param)
  (match rest
    ((Nil) (Nil))
    ((Cons (Param x _) more)
      (if (occurs-free x e)
        (match (ctx-type ctx x)
          ((Some t) (Cons (Param x (erase t)) (free-ctx e ctx more)))
          ((None) (free-ctx e ctx more)))
        (free-ctx e ctx more)))))

;; the types with an equality: those whose values `value-eq` compares, given the sorts `es` whose
;; fields are of such types: scalars, type parameters, which the substitution of the check leaves
;; only where they are unbound, of integers, tuples, sets, bags and maps of such types, and data of
;; a sort with a custom equality or of a sort of `es` at such type arguments; not functions nor
;; propositions. Without `sets`, not sets and maps either, nor data of a sort with a custom
;; equality unless its fields are of such types: the types whose related values are the same, as
;; related sets and maps may list their elements in another order
(define (eq-type (ss (List Sort)) (es (List Id)) (sets Bool) (t Type)) Bool
  (match t
    ((IntegerType) true)
    ((BooleanType) true)
    ((UnitType) true)
    ((CharType) true)
    ((RealType) true)
    ((StringType) true)
    ((BVType _ _) true)
    ((FPType _ _) true)
    ((RoundingModeType) true)
    ((TypeParameter _) true)
    ((TupleType ts) (eq-types ss es sets ts))
    ((SetType u) (and sets (eq-type ss es sets u)))
    ((BagType u) (eq-type ss es sets u))
    ((MapType k w) (and sets (and (eq-type ss es sets k) (eq-type ss es sets w))))
    ((ADTType s tps)
      (or (and sets (sort-has-equality ss s))
        (and (and (mem-id s es) (sort-arity-fits ss s tps)) (eq-types ss es sets tps))))
    (_ false)))

(define (eq-types (ss (List Sort)) (es (List Id)) (sets Bool) (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons t rest) (and (eq-type ss es sets t) (eq-types ss es sets rest)))))

(define (all-eq-types (ss (List Sort)) (es (List Id)) (sets Bool) (ts (List Type))) Bool
  (eq-types ss es sets ts))

;; the fields of every constructor of the sort `s` are, without refinements, of `eq-type` types, given
;; the sorts `es`
(define (ctors-fields-eq (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (sets Bool) (s Id)) Bool
  (match cs
    ((Nil) true)
    ((Cons (Constructor _ s2 fs) rest)
      (and (or (not (= s2 s)) (all-eq-types ss es sets (erase-all (param-types fs))))
        (ctors-fields-eq rest ss es sets s)))))

(define (sort-fields-eq (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (sets Bool) (s Id)) Bool
  (match (lookup-sort ss s)
    ((Ok _) (ctors-fields-eq cs ss es sets s))
    (_ false)))

(define (filter-fields-eq (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (sets Bool) (xs (List Id))) (List Id)
  (match xs
    ((Nil) (Nil))
    ((Cons x rest)
      (if (sort-fields-eq cs ss es sets x)
        (Cons x (filter-fields-eq cs ss es sets rest))
        (filter-fields-eq cs ss es sets rest)))))

(define (all-fields-eq (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (sets Bool) (xs (List Id))) Bool
  (match xs
    ((Nil) true)
    ((Cons x rest) (and (sort-fields-eq cs ss es sets x) (all-fields-eq cs ss es sets rest)))))

;; removes, `k` times, the sorts of `es` whose fields are not of `eq-type` types given `es`
(define (eq-sorts-iter (cs (List Constructor)) (ss (List Sort)) (sets Bool) (k Int) (es (List Id))) (List Id)
  (if (<= k 0) es (eq-sorts-iter cs ss sets (- k 1) (filter-fields-eq cs ss es sets es))))

(define (sort-ids (ss (List Sort))) (List Id)
  (match ss
    ((Nil) (Nil))
    ((Cons (Sort s _ _ _) rest) (Cons s (sort-ids rest)))))

(define (sort-count (ss (List Sort))) Int
  (match ss
    ((Nil) 0)
    ((Cons _ rest) (+ 1 (sort-count rest)))))

;; the sorts whose fields are of `eq-type` types given these sorts: the greatest such set,
;; computed from all sorts, and checked
(define (eq-sorts (cs (List Constructor)) (ss (List Sort)) (sets Bool)) (List Id)
  (let ((es (eq-sorts-iter cs ss sets (+ (sort-count ss) 1) (sort-ids ss))))
    (if (all-fields-eq cs ss es sets es) es (Nil))))

;; types whose values hold no functions, propositions, bags or data of a sort with an equality of
;; its own, given the sorts `es` whose fields are of such types
(define (fo-type (ss (List Sort)) (es (List Id)) (t Type)) Bool
  (match t
    ((IntegerType) true)
    ((BooleanType) true)
    ((UnitType) true)
    ((CharType) true)
    ((RealType) true)
    ((StringType) true)
    ((BVType _ _) true)
    ((FPType _ _) true)
    ((RoundingModeType) true)
    ((TypeParameter _) true)
    ((TupleType ts) (fo-types ss es ts))
    ((SetType u) (fo-type ss es u))
    ((MapType k v) (and (fo-type ss es k) (fo-type ss es v)))
    ((ADTType s tps)
      (and (and (not (sort-has-equality ss s)) (mem-id s es)) (fo-types ss es tps)))
    ((RefinementType _ u _) (fo-type ss es u))
    (_ false)))

(define (fo-types (ss (List Sort)) (es (List Id)) (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons t rest) (and (fo-type ss es t) (fo-types ss es rest)))))

;; the fields of every constructor of the sort `s` are of `fo-type` types, given the sorts `es`
(define (sort-fields-fo (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (s Id)) Bool
  (match cs
    ((Nil) true)
    ((Cons (Constructor _ s2 fs) rest)
      (and (or (not (= s2 s)) (fo-types ss es (param-types fs))) (sort-fields-fo rest ss es s)))))

(define (filter-fields-fo (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (xs (List Id))) (List Id)
  (match xs
    ((Nil) (Nil))
    ((Cons x rest)
      (if (sort-fields-fo cs ss es x)
        (Cons x (filter-fields-fo cs ss es rest))
        (filter-fields-fo cs ss es rest)))))

(define (all-fields-fo (cs (List Constructor)) (ss (List Sort)) (es (List Id)) (xs (List Id))) Bool
  (match xs
    ((Nil) true)
    ((Cons x rest) (and (sort-fields-fo cs ss es x) (all-fields-fo cs ss es rest)))))

;; removes, `k` times, the sorts of `es` whose fields are not of `fo-type` types given `es`
(define (fo-sorts-iter (cs (List Constructor)) (ss (List Sort)) (k Int) (es (List Id))) (List Id)
  (if (<= k 0) es (fo-sorts-iter cs ss (- k 1) (filter-fields-fo cs ss es es))))

;; the sorts whose fields are of `fo-type` types given these sorts: the greatest such set,
;; computed from all sorts, and checked
(define (fo-sorts (cs (List Constructor)) (ss (List Sort))) (List Id)
  (let ((es (fo-sorts-iter cs ss (+ (sort-count ss) 1) (sort-ids ss))))
    (if (all-fields-fo cs ss es es) es (Nil))))

;; erased types whose values hold no functions, so that they can be compared, given the sorts `es`
;; whose fields are of such types
(define (comparable-type (es (List Id)) (t Type)) Bool
  (match t
    ((IntegerType) true)
    ((BooleanType) true)
    ((UnitType) true)
    ((CharType) true)
    ((RealType) true)
    ((StringType) true)
    ((BVType _ _) true)
    ((FPType _ _) true)
    ((RoundingModeType) true)
    ((PropType) true)
    ((TypeParameter _) true)
    ((TupleType ts) (comparable-types es ts))
    ((SetType u) (comparable-type es u))
    ((BagType u) (comparable-type es u))
    ((MapType k v) (and (comparable-type es k) (comparable-type es v)))
    ((ADTType s tps) (and (mem-id s es) (comparable-types es tps)))
    (_ false)))

(define (comparable-types (es (List Id)) (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons t rest) (and (comparable-type es t) (comparable-types es rest)))))

;; the fields of every constructor of the sort `s` are of `comparable-type` types, given the sorts `es`
(define (sort-fields-comparable (cs (List Constructor)) (es (List Id)) (s Id)) Bool
  (match cs
    ((Nil) true)
    ((Cons (Constructor _ s2 fs) rest)
      (and (or (not (= s2 s)) (comparable-types es (erase-all (param-types fs)))) (sort-fields-comparable rest es s)))))

(define (filter-fields-comparable (cs (List Constructor)) (es (List Id)) (xs (List Id))) (List Id)
  (match xs
    ((Nil) (Nil))
    ((Cons x rest)
      (if (sort-fields-comparable cs es x)
        (Cons x (filter-fields-comparable cs es rest))
        (filter-fields-comparable cs es rest)))))

(define (all-fields-comparable (cs (List Constructor)) (es (List Id)) (xs (List Id))) Bool
  (match xs
    ((Nil) true)
    ((Cons x rest) (and (sort-fields-comparable cs es x) (all-fields-comparable cs es rest)))))

;; removes, `k` times, the sorts of `es` whose fields are not of `comparable-type` types given `es`
(define (comparable-sorts-iter (cs (List Constructor)) (k Int) (es (List Id))) (List Id)
  (if (<= k 0) es (comparable-sorts-iter cs (- k 1) (filter-fields-comparable cs es es))))

;; the sorts whose fields are of `comparable-type` types given these sorts: the greatest such set,
;; computed from all sorts, and checked
(define (comparable-sorts (cs (List Constructor)) (ss (List Sort))) (List Id)
  (let ((es (comparable-sorts-iter cs (+ (sort-count ss) 1) (sort-ids ss))))
    (if (all-fields-comparable cs es es) es (Nil))))

;; the type `t` of an operation that compares values of the type `k`
(define (comparing (cs (List Constructor)) (ss (List Sort)) (k Type) (t Type)) (Option Type)
  (if (comparable-type (comparable-sorts cs ss) k) (Some t) (None)))

(datatype Inst
  (Instance (id Id) (tps (List Type)) (params (List Type)) (result Type))
  (Interp (id Id) (tps (List Type)) (params (List Type)) (result Type))
  (Assumption (prop Expr) (sub (List Param)) (ctx (List Param))))

(define (find-instance (gt (List Inst)) (g Id) (tps (List Type))) (Option Inst)
  (match gt
    ((Nil) (None))
    ((Cons i rest)
      (match i
        ((Instance h us _ _) (if (and (= h g) (= (erase-all us) tps)) (Some i) (find-instance rest g tps)))
        ((Interp _ _ _ _) (find-instance rest g tps))
        ((Assumption _ _ _) (find-instance rest g tps))))))

(define (find-interp (gt (List Inst)) (f Id) (tps (List Type))) (Option Inst)
  (match gt
    ((Nil) (None))
    ((Cons i rest)
      (match i
        ((Instance _ _ _ _) (find-interp rest f tps))
        ((Interp h us _ _) (if (and (= h f) (= (erase-all us) tps)) (Some i) (find-interp rest f tps)))
        ((Assumption _ _ _) (find-interp rest f tps))))))

;; the sort `s` has no invariant, or one with an instance at `tps` from the sort to Booleans
(define (invariant-ok (ss (List Sort)) (gt (List Inst)) (s Id) (tps (List Type))) Bool
  (match (lookup-sort ss s)
    ((Ok (Sort _ _ inv _))
      (match inv
        ((None) true)
        ((Some f)
          (match (find-instance gt f tps)
            ((Some (Instance _ _ ts r))
              (and (= (erase r) (BooleanType)) (= (erase-all ts) (Cons (ADTType s tps) (Nil)))))
            (_ false)))))
    (_ false)))

;; the custom equality of the sort `s`, if any, has an instance at `tps` that compares two
;; lists of fields of the types `fs`: value-eq calls it on the fields of the values it compares
(define (equality-ok (ss (List Sort)) (gt (List Inst)) (s Id) (tps (List Type)) (fs (List Type))) Bool
  (match (lookup-sort ss s)
    ((Ok (Sort _ _ _ eq))
      (match eq
        ((None) true)
        ((Some f)
          (match (find-instance gt f tps)
            ((Some (Instance _ _ ts r))
              (and (= (erase r) (BooleanType))
                (= (erase-all ts) (append-types (erase-all fs) (erase-all fs)))))
            (_ false)))))
    (_ false)))

(define (is-error (e Expr)) Bool
  (match e
    ((Error) true)
    (_ false)))

;; the free variables of `e` are variables of `ctx`
(define (ctx-vars (ctx (List Param)) (e Expr)) Bool
  (forall ((z Id))
    (or (not (occurs-free z e)) (is-some-type (ctx-type ctx z)))))

;; the free variables of `e` are variables of `ctx` of types whose related values are the same
(define (eq-vars (cs (List Constructor)) (ss (List Sort)) (ctx (List Param)) (e Expr)) Bool
  (forall ((z Id))
    (or (not (occurs-free z e))
      (match (ctx-type ctx z)
        ((Some t) (eq-type ss (eq-sorts cs ss false) false t))
        ((None) false)))))

;; the type parameters stand for the same types in both, up to refinements
(define (same-subst (sub (List Param)) (sub2 (List Param))) Bool
  (forall ((x Id))
    (= (erase (subst-type sub (TypeParameter x))) (erase (subst-type sub2 (TypeParameter x))))))

;; the free variables of `e` are variables of both contexts, of the same types up to refinements
(define (same-ctx (ctx (List Param)) (ctx2 (List Param)) (e Expr)) Bool
  (forall ((z Id))
    (or (not (occurs-free z e))
      (match (ctx-type ctx z)
        ((Some t)
          (match (ctx-type ctx2 z)
            ((Some u) (= (erase t) (erase u)))
            ((None) false)))
        ((None) false)))))

;; the assumption of `p` is an instance of `gt`, at the types of `sub` and `ctx`
(define (assumed-at (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (p Expr)) Bool
  (match gt
    ((Nil) false)
    ((Cons i rest)
      (or
        (match i
          ((Assumption q sub2 ctx2) (and (= q p) (and (same-subst sub2 sub) (same-ctx ctx2 ctx p))))
          (_ false))
        (assumed-at rest sub ctx p)))))

(define (all-boolean (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons t rest) (and (= t (BooleanType)) (all-boolean rest)))))

(define (map-tuple-type (a (Option (List Type)))) (Option Type)
  (match a
    ((Some ts) (Some (TupleType ts)))
    ((None) (None))))

(define (type-at (ts (List Type)) (i Int)) (Option Type)
  (match ts
    ((Nil) (None))
    ((Cons t rest) (if (= i 1) (Some t) (type-at rest (- i 1))))))

(define (boolean-of (a (Option Type))) (Option Type)
  (match a
    ((Some _) (Some (BooleanType)))
    ((None) (None))))

;; the types of the elements of bags: the types with an equality
(define (bag-elem-type (P Program) (t Type)) Bool
  (match P ((Program _ cs ss _ _ _) (eq-type ss (eq-sorts cs ss true) true t))))

(define (type-of (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (e Expr)) (Option Type)
  (match P
    ((Program _ cs ss _ _ _)
      (match e
        ((IntegerLiteral _) (Some (IntegerType)))
        ((BooleanLiteral _) (Some (BooleanType)))
        ((UnitLiteral) (Some (UnitType)))
        ((Variable x) (erase-type (ctx-type ctx x)))
        ((Let y v b)
          (match (type-of P gt sub ctx v)
            ((Some t) (type-of P gt sub (Cons (Param y t) ctx) b))
            ((None) (None))))
        ((IfExpr c t f)
          (if (is-type (BooleanType) (type-of P gt sub ctx c))
            (if (is-error t) (type-of P gt sub ctx f)
              (if (is-error f) (type-of P gt sub ctx t)
                (match (type-of P gt sub ctx t)
                  ((Some a)
                    (match (type-of P gt sub ctx f)
                      ((Some b) (if (= a b) (Some a) (None)))
                      ((None) (None))))
                  ((None) (None)))))
            (None)))
        ((Assume p b)
          (if (is-type (BooleanType) (type-of P gt sub ctx p)) (type-of P gt sub ctx b) (None)))
        ((And es)
          (match (type-of-list P gt sub ctx es)
            ((Some ts) (if (all-boolean ts) (Some (BooleanType)) (None)))
            ((None) (None))))
        ((Or es)
          (match (type-of-list P gt sub ctx es)
            ((Some ts) (if (all-boolean ts) (Some (BooleanType)) (None)))
            ((None) (None))))
        ((ADTSelector a sel)
          (match (type-of P gt sub ctx a)
            ((Some (ADTType s tps)) (selector-type cs ss s tps sel))
            (_ (None))))
        ((CharLiteral c) (if (value-in-range (CharV c)) (Some (CharType)) (None)))
        ((BVLiteral sg w x) (if (value-in-range (BVV sg w x)) (Some (BVType sg w)) (None)))
        ((FractionLiteral _ _) (Some (RealType)))
        ((FPLiteral ex m x) (if (fp-bits-ok ex m x) (Some (FPType ex m)) (None)))
        ((StringLiteral cs) (if (value-in-range (StringV cs)) (Some (StringType)) (None)))
        ((RoundNearestTiesToEven) (Some (RoundingModeType)))
        ((RoundNearestTiesToAway) (Some (RoundingModeType)))
        ((RoundTowardPositive) (Some (RoundingModeType)))
        ((RoundTowardNegative) (Some (RoundingModeType)))
        ((RoundTowardZero) (Some (RoundingModeType)))
        ((Plus a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((Minus a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((Times a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((Division a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((Remainder a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((Modulo a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BVAnd a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BVOr a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BVXor a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BVShiftLeft a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BVAShiftRight a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BVLShiftRight a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((FPMax a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((FPMin a b) (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((UMinus a) (scalar-1 (type-of P gt sub ctx a)))
        ((BVNot a) (scalar-1 (type-of P gt sub ctx a)))
        ((FPUMinus a) (scalar-1 (type-of P gt sub ctx a)))
        ((FPAbs a) (scalar-1 (type-of P gt sub ctx a)))
        ((LessThan a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((LessEquals a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((GreaterThan a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((GreaterEquals a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FPEquals a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FPLessThan a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FPGreaterThan a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FPLessEquals a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FPGreaterEquals a b) (boolean-of (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FPIsZero a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((FPIsInfinite a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((FPIsNaN a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((FPIsNegative a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((FPIsPositive a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((FPIsNormal a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((FPIsSubnormal a) (boolean-of (scalar-1 (type-of P gt sub ctx a))))
        ((BVNarrowingCast a w)
          (match (type-of P gt sub ctx a)
            ((Some (BVType sg _)) (if (< 0 w) (Some (BVType sg w)) (None)))
            (_ (None))))
        ((BVWideningCast a w)
          (match (type-of P gt sub ctx a)
            ((Some (BVType sg _)) (if (< 0 w) (Some (BVType sg w)) (None)))
            (_ (None))))
        ((BVUnsignedToSigned a)
          (match (type-of P gt sub ctx a)
            ((Some (BVType _ w)) (Some (BVType true w)))
            (_ (None))))
        ((BVSignedToUnsigned a)
          (match (type-of P gt sub ctx a)
            ((Some (BVType _ w)) (Some (BVType false w)))
            (_ (None))))
        ((BVToInt a)
          (match (type-of P gt sub ctx a)
            ((Some (BVType _ _)) (Some (IntegerType)))
            (_ (None))))
        ((IntToBV w sg a)
          (if (and (< 0 w) (is-type (IntegerType) (type-of P gt sub ctx a))) (Some (BVType sg w)) (None)))
        ((StringConcat a b)
          (if (and (is-type (StringType) (type-of P gt sub ctx a)) (is-type (StringType) (type-of P gt sub ctx b)))
            (Some (StringType)) (None)))
        ((SubString a b c)
          (if (and (and (is-type (StringType) (type-of P gt sub ctx a)) (is-type (IntegerType) (type-of P gt sub ctx b)))
                (is-type (IntegerType) (type-of P gt sub ctx c)))
            (Some (StringType)) (None)))
        ((StringLength a)
          (if (is-type (StringType) (type-of P gt sub ctx a)) (Some (IntegerType)) (None)))
        ((FPAdd r a b)
          (if (is-type (RoundingModeType) (type-of P gt sub ctx r))
            (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)) (None)))
        ((FPSub r a b)
          (if (is-type (RoundingModeType) (type-of P gt sub ctx r))
            (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)) (None)))
        ((FPMul r a b)
          (if (is-type (RoundingModeType) (type-of P gt sub ctx r))
            (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)) (None)))
        ((FPDiv r a b)
          (if (is-type (RoundingModeType) (type-of P gt sub ctx r))
            (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)) (None)))
        ((FPFMA r a b c)
          (if (and (is-type (RoundingModeType) (type-of P gt sub ctx r))
                (is-some-type (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx c))))
            (scalar-2 (type-of P gt sub ctx a) (type-of P gt sub ctx b)) (None)))
        ((FPRound r a)
          (if (is-type (RoundingModeType) (type-of P gt sub ctx r)) (scalar-1 (type-of P gt sub ctx a)) (None)))
        ((Sqrt r a)
          (if (is-type (RoundingModeType) (type-of P gt sub ctx r)) (scalar-1 (type-of P gt sub ctx a)) (None)))
        ((FPCast ex m r a)
          (if (and (fp-format ex m) (and (is-type (RoundingModeType) (type-of P gt sub ctx r)) (is-some-type (scalar-1 (type-of P gt sub ctx a)))))
            (Some (FPType ex m)) (None)))
        ((FPFromBinary ex m a)
          (if (and (fp-format ex m) (is-some-type (scalar-1 (type-of P gt sub ctx a)))) (Some (FPType ex m)) (None)))
        ((FPToBV w sg r a)
          (if (and (< 0 w) (and (is-type (RoundingModeType) (type-of P gt sub ctx r)) (is-some-type (scalar-1 (type-of P gt sub ctx a)))))
            (Some (BVType sg w)) (None)))
        ((FPToReal a)
          (if (is-some-type (scalar-1 (type-of P gt sub ctx a))) (Some (RealType)) (None)))
        ((Implies a b)
          (if (and (is-type (BooleanType) (type-of P gt sub ctx a)) (is-type (BooleanType) (type-of P gt sub ctx b)))
            (Some (BooleanType)) (None)))
        ((Equals a b)
          (match (type-of P gt sub ctx a)
            ((Some t)
              (match (type-of P gt sub ctx b)
                ((Some u) (if (= u t) (comparing cs ss t (BooleanType)) (None)))
                ((None) (None))))
            ((None) (None))))
        ((Not a)
          (match (type-of P gt sub ctx a)
            ((Some (BooleanType)) (Some (BooleanType)))
            (_ (None))))
        ((Tuple es) (map-tuple-type (type-of-list P gt sub ctx es)))
        ((TupleSelect t i)
          (match (type-of P gt sub ctx t)
            ((Some (TupleType ts)) (if (<= 1 i) (type-at ts i) (None)))
            (_ (None))))
        ((ADT c tps args)
          (let ((tps2 (erase-all (subst-types sub tps))))
            (match (ctor-sort cs c)
              ((Some s)
                (match (field-types cs ss s tps2 c)
                  ((Some fs)
                    (match (type-of-list P gt sub ctx args)
                      ((Some ats)
                        (if (and (and (and (invariant-ok ss gt s tps2) (equality-ok ss gt s tps2 fs))
                                (= ats (erase-all fs)))
                              (or (not (sort-has-equality ss s)) (eq-types ss (eq-sorts cs ss true) true (erase-all fs))))
                          (Some (ADTType s tps2)) (None)))
                      ((None) (None))))
                  ((None) (None))))
              ((None) (None)))))
        ((IsConstructor a _)
          (match (type-of P gt sub ctx a)
            ((Some (ADTType _ _)) (Some (BooleanType)))
            (_ (None))))
        ((Lambda ps b)
          ;; a lambda captures variables of the context, of declared types only, not propositions
          (if (and (ctx-vars ctx e) (declared-params ss (free-ctx e ctx ctx)))
            (let ((ts (subst-types sub (param-types ps))))
              (match (type-of P gt sub (append-params (zip-params (param-ids ps) (erase-all ts)) ctx) b)
                ((Some u) (Some (FunctionType (erase-all ts) u)))
                ((None) (None))))
            (None)))
        ((Application f args)
          (match (type-of P gt sub ctx f)
            ((Some (FunctionType ts u))
              (match (type-of-list P gt sub ctx args)
                ((Some ats) (if (= ats ts) (Some u) (None)))
                ((None) (None))))
            (_ (None))))
        ((FunctionInvocation g tps args)
          (match (find-instance gt g (erase-all (subst-types sub tps)))
            ((Some (Instance _ _ ts u))
              (match (type-of-list P gt sub ctx args)
                ((Some ats) (if (= ats (erase-all ts)) (Some (erase u)) (None)))
                ((None) (None))))
            (_ (None))))
        ((UninterpretedCall f tps args)
          (match (find-interp gt f (erase-all (subst-types sub tps)))
            ((Some (Interp _ _ ts u))
              (match (type-of-list P gt sub ctx args)
                ((Some ats) (if (= ats (erase-all ts)) (Some (erase u)) (None)))
                ((None) (None))))
            (_ (None))))
        ((FiniteSet es base)
          (let ((t (erase (subst-type sub base))))
            (match (type-of-list P gt sub ctx es)
              ((Some ats) (if (all-same-type t ats) (Some (SetType t)) (None)))
              ((None) (None)))))
        ((SetAdd a b)
          (match (type-of P gt sub ctx a)
            ((Some (SetType t))
              (match (type-of P gt sub ctx b)
                ((Some u) (if (= u t) (Some (SetType t)) (None)))
                ((None) (None))))
            (_ (None))))
        ((ElementOfSet a b)
          (match (type-of P gt sub ctx a)
            ((Some u)
              (match (type-of P gt sub ctx b)
                ((Some (SetType t)) (if (= u t) (comparing cs ss t (BooleanType)) (None)))
                (_ (None))))
            ((None) (None))))
        ((SubsetOf a b)
          (match (type-of P gt sub ctx a)
            ((Some (SetType t))
              (match (type-of P gt sub ctx b)
                ((Some (SetType u)) (if (= u t) (comparing cs ss t (BooleanType)) (None)))
                (_ (None))))
            (_ (None))))
        ((SetIntersection a b) (comparing-set cs ss (set-op-type (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((SetUnion a b) (set-op-type (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((SetDifference a b) (comparing-set cs ss (set-op-type (type-of P gt sub ctx a) (type-of P gt sub ctx b))))
        ((FiniteBag es base)
          (let ((t (erase (subst-type sub base))))
            (if (and (bag-elem-type P t) (type-of-pairs P gt sub ctx t (IntegerType) es)) (Some (BagType t)) (None))))
        ((BagAdd a b)
          (match (type-of P gt sub ctx a)
            ((Some (BagType t))
              (match (type-of P gt sub ctx b)
                ((Some u) (if (and (= u t) (bag-elem-type P t)) (Some (BagType t)) (None)))
                ((None) (None))))
            (_ (None))))
        ((MultiplicityInBag a b)
          (match (type-of P gt sub ctx a)
            ((Some u)
              (match (type-of P gt sub ctx b)
                ((Some (BagType t)) (if (and (= u t) (bag-elem-type P t)) (Some (IntegerType)) (None)))
                (_ (None))))
            ((None) (None))))
        ((BagIntersection a b) (bag-op-type P (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BagUnion a b) (bag-op-type P (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((BagDifference a b) (bag-op-type P (type-of P gt sub ctx a) (type-of P gt sub ctx b)))
        ((FiniteMap es d kt vt)
          (let ((k (erase (subst-type sub kt))) (v (erase (subst-type sub vt))))
            (match (type-of P gt sub ctx d)
              ((Some v2) (if (and (type-of-pairs P gt sub ctx k v es) (= v2 v)) (comparing cs ss k (MapType k v)) (None)))
              ((None) (None)))))
        ((MapApply a b)
          (match (type-of P gt sub ctx a)
            ((Some (MapType k v))
              (match (type-of P gt sub ctx b)
                ((Some k2) (if (= k2 k) (comparing cs ss k v) (None)))
                ((None) (None))))
            (_ (None))))
        ((MapUpdated a b c)
          (match (type-of P gt sub ctx a)
            ((Some (MapType k v))
              (match (type-of P gt sub ctx b)
                ((Some k2)
                  (match (type-of P gt sub ctx c)
                    ((Some v2) (if (and (= k2 k) (= v2 v)) (comparing cs ss k (MapType k v)) (None)))
                    ((None) (None))))
                ((None) (None))))
            (_ (None))))
        ((MapMerge a b c)
          (match (type-of P gt sub ctx a)
            ((Some (SetType k0))
              (match (type-of P gt sub ctx b)
                ((Some (MapType k v))
                  (match (type-of P gt sub ctx c)
                    ((Some (MapType k2 v2))
                      (if (and (and (and (= k0 k) (= k2 k)) (= v2 v)) (fo-type ss (fo-sorts cs ss) k))
                        (Some (MapType k v))
                        (None)))
                    (_ (None))))
                (_ (None))))
            (_ (None))))
        ((PropAnd _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((PropOr _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((PropImplies _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((PropNot _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((PropEquals _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((PropIf _ _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((Forall _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((ExtEquals _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((ExtElementOfSet _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((ExtSubsetOf _ _) (if (ctx-vars ctx e) (Some (PropType)) (None)))
        ((PropAssume p b)
          (if (or (eq-vars cs ss ctx p) (assumed-at gt sub ctx p)) (type-of P gt sub ctx b) (None)))
        (_ (None))))))

(define (set-op-type (a (Option Type)) (b (Option Type))) (Option Type)
  (match a
    ((Some (SetType t))
      (match b
        ((Some (SetType u)) (if (= u t) (Some (SetType t)) (None)))
        (_ (None))))
    (_ (None))))

;; the type `a` of an operation that compares the elements of a set of the type `a`
(define (comparing-set (cs (List Constructor)) (ss (List Sort)) (a (Option Type))) (Option Type)
  (match a
    ((Some (SetType t)) (comparing cs ss t (SetType t)))
    (_ (None))))

(define (bag-op-type (P Program) (a (Option Type)) (b (Option Type))) (Option Type)
  (match a
    ((Some (BagType t))
      (match b
        ((Some (BagType u)) (if (and (= u t) (bag-elem-type P t)) (Some (BagType t)) (None)))
        (_ (None))))
    (_ (None))))

(define (type-of-list (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (es (List Expr))) (Option (List Type))
  (match es
    ((Nil) (Some (Nil)))
    ((Cons e rest)
      (match (type-of P gt sub ctx e)
        ((Some t)
          (match (type-of-list P gt sub ctx rest)
            ((Some ts) (Some (Cons t ts)))
            ((None) (None))))
        ((None) (None))))))

;; the pairs `es` have keys of the type `k` and values of the type `v`
(define (type-of-pairs (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (k Type) (v Type) (es (List ExprPair))) Bool
  (match es
    ((Nil) true)
    ((Cons (ExprPair a b) rest)
      (and (and (is-type k (type-of P gt sub ctx a)) (is-type v (type-of P gt sub ctx b)))
        (type-of-pairs P gt sub ctx k v rest)))))

;; the variables of the parameters `ps`, of their types up to refinements
(define (param-ctx (sub (List Param)) (ps (List Param))) (List Param)
  (zip-params (param-ids ps) (erase-all (subst-types sub (param-types ps)))))

;; the context `ctx` with the variables of the parameters `ps` bound one after the other
(define (bind-params (sub (List Param)) (ctx (List Param)) (ps (List Param))) (List Param)
  (match ps
    ((Nil) ctx)
    ((Cons (Param x t) rest) (bind-params sub (Cons (Param x (erase (subst-type sub t))) ctx) rest))))

;; the proposition `p` type checks: its operands, the bodies of its quantifiers, and the predicates in the
;; types of what these quantify over are Booleans that type check, or such propositions
(define (prop-checks (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (p Expr)) Bool
  (match p
    ((Forall ps b)
      (and (params-check P gt sub ctx ps) (operand-checks P gt sub (append-params (param-ctx sub ps) ctx) b)))
    ((PropAnd es) (operands-check P gt sub ctx es))
    ((PropOr es) (operands-check P gt sub ctx es))
    ((PropNot a) (operand-checks P gt sub ctx a))
    ((PropImplies a b) (and (operand-checks P gt sub ctx a) (operand-checks P gt sub ctx b)))
    ((PropEquals a b) (and (operand-checks P gt sub ctx a) (operand-checks P gt sub ctx b)))
    ((PropIf c a b)
      (and (and (operand-checks P gt sub ctx c) (operand-checks P gt sub ctx a)) (operand-checks P gt sub ctx b)))
    (_ false)))

;; `e` is a Boolean that type checks, or a proposition that does
(define (operand-checks (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (e Expr)) Bool
  (or (is-type (BooleanType) (type-of P gt sub ctx e)) (prop-checks P gt sub ctx e)))

(define (operands-check (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (es (List Expr))) Bool
  (match es
    ((Nil) true)
    ((Cons e rest) (and (operand-checks P gt sub ctx e) (operands-check P gt sub ctx rest)))))

;; the predicates in the type `t` type check
(define (preds-check (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (t Type)) Bool
  (match t
    ((RefinementType x u p)
      (and (preds-check P gt sub ctx u)
        (operand-checks P gt sub (Cons (Param x (erase (subst-type sub u))) ctx) p)))
    ((TupleType ts) (all-preds-check P gt sub ctx ts))
    ((SetType u) (preds-check P gt sub ctx u))
    ((BagType u) (preds-check P gt sub ctx u))
    ((MapType k v) (and (preds-check P gt sub ctx k) (preds-check P gt sub ctx v)))
    ((FunctionType ts u) (and (all-preds-check P gt sub ctx ts) (preds-check P gt sub ctx u)))
    ((PiType ps u)
      (and (params-check P gt sub ctx ps) (preds-check P gt sub (append-params (param-ctx sub ps) ctx) u)))
    ((SigmaType ps u)
      (and (params-check P gt sub ctx ps) (preds-check P gt sub (bind-params sub ctx ps) u)))
    (_ true)))

(define (all-preds-check (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (ts (List Type))) Bool
  (match ts
    ((Nil) true)
    ((Cons t rest) (and (preds-check P gt sub ctx t) (all-preds-check P gt sub ctx rest)))))

;; the predicates in the types of the parameters type check, each in the context of those before it
(define (params-check (P Program) (gt (List Inst)) (sub (List Param)) (ctx (List Param)) (ps (List Param))) Bool
  (match ps
    ((Nil) true)
    ((Cons (Param x t) rest)
      (and (preds-check P gt sub ctx t)
        (params-check P gt sub (Cons (Param x (erase (subst-type sub t))) ctx) rest)))))

;; the body of one of the functions `fs` assumes `p`
(define (functions-assume (p Expr) (fs (List FunDef))) Bool
  (match fs
    ((Nil) false)
    ((Cons (FunDef _ _ _ _ _ body) rest) (or (assumes p body) (functions-assume p rest)))))

;; types that match (`pair-type`) under `tys` and `tys2` are the same with the types of `sub` and `sub2`
(define (same-types (tys (List TypeBinding)) (tys2 (List TypeBinding)) (sub (List Param)) (sub2 (List Param))) Bool
  (forall ((rho (List IdPair)) (t Type) (u Type))
    (or (= (pair-type tys tys2 rho t u) (None))
      (= (erase (subst-type sub t)) (erase (subst-type sub2 u))))))

;; the variables of each pair are of the same type in both contexts, up to refinements
(define (same-pairs (ctx (List Param)) (ctx2 (List Param)) (pairs (List IdPair))) Bool
  (match pairs
    ((Nil) true)
    ((Cons (IdPair x y) rest)
      (and (= (erase-type (ctx-type ctx x)) (erase-type (ctx-type ctx2 y))) (same-pairs ctx ctx2 rest)))))

;; the assumptions of `p` and of `q` are the same, up to the names of variables and of type parameters
(define (same-assumption (p Expr) (sub (List Param)) (ctx (List Param)) (q Expr) (sub2 (List Param)) (ctx2 (List Param))) Bool
  (exists ((tys (List TypeBinding)) (tys2 (List TypeBinding)))
    (and (same-types tys tys2 sub sub2)
      (match (pair-expr tys tys2 (Nil) p q)
        ((Some pairs) (same-pairs ctx ctx2 pairs))
        ((None) false)))))

;; a function of the program assumes `p`, about values that `eq-vars` leaves out, and `p` type checks, or
;; the first of `steps` is the same assumption, and such a one with the others
(define (assumption-ok (P Program) (gt (List Inst)) (steps (List Inst)) (p Expr) (sub (List Param)) (ctx (List Param))) Bool
  (match steps
    ((Nil)
      (match P
        ((Program fs cs ss _ _ _)
          (and (and (not (eq-vars cs ss ctx p)) (functions-assume p fs)) (prop-checks P gt sub ctx p)))))
    ((Cons i rest)
      (match i
        ((Assumption q sub2 ctx2)
          (and (same-assumption q sub2 ctx2 p sub ctx) (assumption-ok P gt rest q sub2 ctx2)))
        (_ false)))))

(define (some-assumption-ok (P Program) (gt (List Inst)) (p Expr) (sub (List Param)) (ctx (List Param))) Bool
  (exists ((steps (List Inst))) (assumption-ok P gt steps p sub ctx)))

;; the instances of `gt` are of functions of the program, at their declared types, and their
;; bodies type check at their result types; those of uninterpreted functions are at the types of
;; their interpretations, whose bodies type check at their result types; those of assumptions are
;; of propositions that type check, which a function of the program assumes about values that `eq-vars`
;; leaves out, up to the names of variables
(define (instances-ok (P Program) (gt (List Inst)) (insts (List Inst))) Bool
  (match insts
    ((Nil) true)
    ((Cons (Instance g tps ts u) rest)
      (and
        (match P
          ((Program fs _ _ _ _ _)
            (match (lookup-fun fs g)
              ((Ok (FunDef _ tparams ids pts r body))
                (let ((sub (zip-params tparams tps)))
                  (and
                    (and (and (and (ids-fit-exactly ids ts) (ids-fit-exactly tparams tps))
                        (declared-types (program-sorts P) tps))
                      (and (= (erase-all ts) (erase-all (subst-types sub pts)))
                        (= (erase u) (erase (subst-type sub r)))))
                    (is-type (erase u) (type-of P gt sub (zip-params ids ts) body)))))
              (_ false))))
        (instances-ok P gt rest)))
    ((Cons (Interp f tps ts u) rest)
      (and
        (and (declared-types (program-sorts P) tps)
          (match P
            ((Program _ _ _ is _ _)
              (match (lookup-interpretation is f (erase-all tps))
                ((Ok (Interpretation _ _ params pts r body))
                  (and
                    (and (ids-fit-exactly params ts)
                      (and (= (erase-all ts) (erase-all pts)) (= (erase u) (erase r))))
                    (is-type (erase u) (type-of P gt (Nil) (zip-params params ts) body))))
                (_ false)))))
        (instances-ok P gt rest)))
    ((Cons (Assumption p sub ctx) rest)
      (and
        (some-assumption-ok P gt p sub ctx)
        (instances-ok P gt rest)))))

(define (ids-fit-exactly (xs (List Id)) (ts (List Type))) Bool
  (match xs
    ((Nil) (match ts ((Nil) true) (_ false)))
    ((Cons _ rest)
      (match ts
        ((Nil) false)
        ((Cons _ more) (ids-fit-exactly rest more))))))
```

```inox-sem
;; the type parameters of an environment, each standing for the type it is bound to
(define (env-subst (tys (List TypeBinding))) (List Param)
  (match tys
    ((Nil) (Nil))
    ((Cons (TypeBinding x u uenv) rest) (Cons (Param x (resolve uenv u)) (env-subst rest)))))

;; the expression `e` assumes the proposition `q`, at any depth: the bodies of the lambdas in it
;; included, but not the predicates in types
(define (assumes (q Expr) (e Expr)) Bool
  :cases e)

(case assumes (Assume x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Variable _) false)

(case assumes (Let _ x1 x2) (or (assumes q x1) (assumes q x2)))

(case assumes (Application x0 x1) (or (assumes q x0) (list-assumes q x1)))

(case assumes (Lambda _ x1) (assumes q x1))

(case assumes (Forall _ x1) (assumes q x1))

(case assumes (UninterpretedCall _ _ x2) (list-assumes q x2))

(case assumes (Error) false)

(case assumes (FunctionInvocation _ _ x2) (list-assumes q x2))

(case assumes (IfExpr x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (CharLiteral _) false)

(case assumes (BVLiteral _ _ _) false)

(case assumes (IntegerLiteral _) false)

(case assumes (FractionLiteral _ _) false)

(case assumes (FPLiteral _ _ _) false)

(case assumes (BooleanLiteral _) false)

(case assumes (StringLiteral _) false)

(case assumes (UnitLiteral) false)

(case assumes (RoundNearestTiesToEven) false)

(case assumes (RoundNearestTiesToAway) false)

(case assumes (RoundTowardPositive) false)

(case assumes (RoundTowardNegative) false)

(case assumes (RoundTowardZero) false)

(case assumes (ADT _ _ x2) (list-assumes q x2))

(case assumes (IsConstructor x0 _) (assumes q x0))

(case assumes (ADTSelector x0 _) (assumes q x0))

(case assumes (Equals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (And x0) (list-assumes q x0))

(case assumes (Or x0) (list-assumes q x0))

(case assumes (Implies x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Not x0) (assumes q x0))

(case assumes (StringConcat x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (SubString x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (StringLength x0) (assumes q x0))

(case assumes (Plus x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Minus x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (UMinus x0) (assumes q x0))

(case assumes (Times x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Division x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Remainder x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Modulo x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (LessThan x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (GreaterThan x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (LessEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (GreaterEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVNot x0) (assumes q x0))

(case assumes (BVAnd x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVOr x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVXor x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVShiftLeft x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVAShiftRight x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVLShiftRight x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BVNarrowingCast x0 _) (assumes q x0))

(case assumes (BVWideningCast x0 _) (assumes q x0))

(case assumes (BVUnsignedToSigned x0) (assumes q x0))

(case assumes (BVSignedToUnsigned x0) (assumes q x0))

(case assumes (BVToInt x0) (assumes q x0))

(case assumes (IntToBV _ _ x2) (assumes q x2))

(case assumes (FPEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPAdd x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (FPSub x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (FPUMinus x0) (assumes q x0))

(case assumes (FPFMA x0 x1 x2 x3) (or (or (or (assumes q x0) (assumes q x1)) (assumes q x2)) (assumes q x3)))

(case assumes (FPMul x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (FPDiv x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (FPAbs x0) (assumes q x0))

(case assumes (FPMax x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPMin x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPRound x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (Sqrt x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPCast _ _ x2 x3) (or (assumes q x2) (assumes q x3)))

(case assumes (FPFromBinary _ _ x2) (assumes q x2))

(case assumes (FPToBV _ _ x2 x3) (or (assumes q x2) (assumes q x3)))

(case assumes (FPToReal x0) (assumes q x0))

(case assumes (FPLessThan x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPGreaterThan x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPLessEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPGreaterEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FPIsZero x0) (assumes q x0))

(case assumes (FPIsInfinite x0) (assumes q x0))

(case assumes (FPIsNaN x0) (assumes q x0))

(case assumes (FPIsNegative x0) (assumes q x0))

(case assumes (FPIsPositive x0) (assumes q x0))

(case assumes (FPIsNormal x0) (assumes q x0))

(case assumes (FPIsSubnormal x0) (assumes q x0))

(case assumes (Tuple x0) (list-assumes q x0))

(case assumes (TupleSelect x0 _) (assumes q x0))

(case assumes (FiniteSet x0 _) (list-assumes q x0))

(case assumes (SetAdd x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (ElementOfSet x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (SubsetOf x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (SetIntersection x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (SetUnion x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (SetDifference x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FiniteBag x0 _) (pairs-assume q x0))

(case assumes (BagAdd x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (MultiplicityInBag x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BagIntersection x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BagUnion x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (BagDifference x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (FiniteMap x0 x1 _ _) (or (pairs-assume q x0) (assumes q x1)))

(case assumes (MapApply x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (MapUpdated x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (MapMerge x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (PropAnd x0) (list-assumes q x0))

(case assumes (PropOr x0) (list-assumes q x0))

(case assumes (PropImplies x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (PropNot x0) (assumes q x0))

(case assumes (PropEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (PropIf x0 x1 x2) (or (or (assumes q x0) (assumes q x1)) (assumes q x2)))

(case assumes (PropAssume x0 x1) (or (or (= x0 q) (assumes q x0)) (assumes q x1)))

(case assumes (ExtEquals x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (ExtElementOfSet x0 x1) (or (assumes q x0) (assumes q x1)))

(case assumes (ExtSubsetOf x0 x1) (or (assumes q x0) (assumes q x1)))

(define (list-assumes (q Expr) (es (List Expr))) Bool
  (match es
    ((Nil) false)
    ((Cons e rest) (or (assumes q e) (list-assumes q rest)))))

(define (pairs-assume (q Expr) (es (List ExprPair))) Bool
  (match es
    ((Nil) false)
    ((Cons (ExprPair a b) rest) (or (or (assumes q a) (assumes q b)) (pairs-assume q rest)))))

;; the expression has no propositions nor assumptions of propositions, at any depth: the
;; bodies of the lambdas in it included, and the types that annotate it are of the sorts `ss`
(define (pure-expr (ss (List Sort)) (e Expr)) Bool
  :cases e)

(case pure-expr (Assume x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Variable _) true)

(case pure-expr (Let _ x1 x2) (and (pure-expr ss x1) (pure-expr ss x2)))

(case pure-expr (Application x0 x1) (and (pure-expr ss x0) (pure-exprs ss x1)))

(case pure-expr (Lambda x0 x1) (and (declared-params ss x0) (pure-expr ss x1)))

(case pure-expr (Forall _ x1) false)

(case pure-expr (UninterpretedCall _ x1 x2) (and (declared-types ss x1) (pure-exprs ss x2)))

(case pure-expr (Error) true)

(case pure-expr (FunctionInvocation _ x1 x2) (and (declared-types ss x1) (pure-exprs ss x2)))

(case pure-expr (IfExpr x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (CharLiteral _) true)

(case pure-expr (BVLiteral _ _ _) true)

(case pure-expr (IntegerLiteral _) true)

(case pure-expr (FractionLiteral _ _) true)

(case pure-expr (FPLiteral _ _ _) true)

(case pure-expr (BooleanLiteral _) true)

(case pure-expr (StringLiteral _) true)

(case pure-expr (UnitLiteral) true)

(case pure-expr (RoundNearestTiesToEven) true)

(case pure-expr (RoundNearestTiesToAway) true)

(case pure-expr (RoundTowardPositive) true)

(case pure-expr (RoundTowardNegative) true)

(case pure-expr (RoundTowardZero) true)

(case pure-expr (ADT _ x1 x2) (and (declared-types ss x1) (pure-exprs ss x2)))

(case pure-expr (IsConstructor x0 _) (pure-expr ss x0))

(case pure-expr (ADTSelector x0 _) (pure-expr ss x0))

(case pure-expr (Equals x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (And x0) (pure-exprs ss x0))

(case pure-expr (Or x0) (pure-exprs ss x0))

(case pure-expr (Implies x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Not x0) (pure-expr ss x0))

(case pure-expr (StringConcat x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (SubString x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (StringLength x0) (pure-expr ss x0))

(case pure-expr (Plus x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Minus x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (UMinus x0) (pure-expr ss x0))

(case pure-expr (Times x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Division x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Remainder x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Modulo x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (LessThan x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (GreaterThan x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (LessEquals x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (GreaterEquals x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVNot x0) (pure-expr ss x0))

(case pure-expr (BVAnd x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVOr x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVXor x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVShiftLeft x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVAShiftRight x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVLShiftRight x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BVNarrowingCast x0 _) (pure-expr ss x0))

(case pure-expr (BVWideningCast x0 _) (pure-expr ss x0))

(case pure-expr (BVUnsignedToSigned x0) (pure-expr ss x0))

(case pure-expr (BVSignedToUnsigned x0) (pure-expr ss x0))

(case pure-expr (BVToInt x0) (pure-expr ss x0))

(case pure-expr (IntToBV _ _ x2) (pure-expr ss x2))

(case pure-expr (FPEquals x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPAdd x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (FPSub x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (FPUMinus x0) (pure-expr ss x0))

(case pure-expr (FPFMA x0 x1 x2 x3) (and (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)) (pure-expr ss x3)))

(case pure-expr (FPMul x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (FPDiv x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (FPAbs x0) (pure-expr ss x0))

(case pure-expr (FPMax x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPMin x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPRound x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (Sqrt x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPCast _ _ x2 x3) (and (pure-expr ss x2) (pure-expr ss x3)))

(case pure-expr (FPFromBinary _ _ x2) (pure-expr ss x2))

(case pure-expr (FPToBV _ _ x2 x3) (and (pure-expr ss x2) (pure-expr ss x3)))

(case pure-expr (FPToReal x0) (pure-expr ss x0))

(case pure-expr (FPLessThan x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPGreaterThan x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPLessEquals x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPGreaterEquals x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FPIsZero x0) (pure-expr ss x0))

(case pure-expr (FPIsInfinite x0) (pure-expr ss x0))

(case pure-expr (FPIsNaN x0) (pure-expr ss x0))

(case pure-expr (FPIsNegative x0) (pure-expr ss x0))

(case pure-expr (FPIsPositive x0) (pure-expr ss x0))

(case pure-expr (FPIsNormal x0) (pure-expr ss x0))

(case pure-expr (FPIsSubnormal x0) (pure-expr ss x0))

(case pure-expr (Tuple x0) (pure-exprs ss x0))

(case pure-expr (TupleSelect x0 _) (pure-expr ss x0))

(case pure-expr (FiniteSet x0 x1) (and (pure-exprs ss x0) (declared-type ss x1)))

(case pure-expr (SetAdd x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (ElementOfSet x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (SubsetOf x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (SetIntersection x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (SetUnion x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (SetDifference x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FiniteBag x0 x1) (and (pure-entries ss x0) (declared-type ss x1)))

(case pure-expr (BagAdd x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (MultiplicityInBag x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BagIntersection x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BagUnion x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (BagDifference x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (FiniteMap x0 x1 x2 x3) (and (and (pure-entries ss x0) (pure-expr ss x1)) (and (declared-type ss x2) (declared-type ss x3))))

(case pure-expr (MapApply x0 x1) (and (pure-expr ss x0) (pure-expr ss x1)))

(case pure-expr (MapUpdated x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (MapMerge x0 x1 x2) (and (and (pure-expr ss x0) (pure-expr ss x1)) (pure-expr ss x2)))

(case pure-expr (PropAnd x0) false)

(case pure-expr (PropOr x0) false)

(case pure-expr (PropImplies x0 x1) false)

(case pure-expr (PropNot x0) false)

(case pure-expr (PropEquals x0 x1) false)

(case pure-expr (PropIf x0 x1 x2) false)

(case pure-expr (PropAssume x0 x1) false)

(case pure-expr (ExtEquals x0 x1) false)

(case pure-expr (ExtElementOfSet x0 x1) false)

(case pure-expr (ExtSubsetOf x0 x1) false)


(define (pure-exprs (ss (List Sort)) (es (List Expr))) Bool
  (match es
    ((Nil) true)
    ((Cons e rest) (and (pure-expr ss e) (pure-exprs ss rest)))))

(define (pure-entries (ss (List Sort)) (es (List ExprPair))) Bool
  (match es
    ((Nil) true)
    ((Cons (ExprPair a b) rest) (and (and (pure-expr ss a) (pure-expr ss b)) (pure-entries ss rest)))))

;; each variable of the context has a value in the environment
(define (ctx-bound (ctx (List Param)) (bs (List Binding))) Bool
  (match ctx
    ((Nil) true)
    ((Cons (Param x _) rest)
      (and (match (lookup-var bs x) ((Ok _) true) (_ false)) (ctx-bound rest bs)))))

;; the variables that `bs` binds and that are free in `e` are variables of `ctx`
(define (ctx-covers (ctx (List Param)) (bs (List Binding)) (e Expr)) Bool
  (match bs
    ((Nil) true)
    ((Cons (Binding y _) rest)
      (and (or (not (occurs-free y e)) (is-some-type (ctx-type ctx y))) (ctx-covers ctx rest e)))))

;; the values of the scalar types and of the type parameters
(define (base-value (t Type) (v Value)) Bool
  (match t
    ((IntegerType) (match v ((IntV _) true) (_ false)))
    ((BooleanType) (match v ((BoolV _) true) (_ false)))
    ((UnitType) (match v ((UnitV) true) (_ false)))
    ((CharType) (match v ((CharV _) true) (_ false)))
    ((RealType) (match v ((RealV _ _) true) (_ false)))
    ((StringType) (match v ((StringV _) true) (_ false)))
    ((RoundingModeType) (match v ((RoundingModeV _) true) (_ false)))
    ((TypeParameter x) (match v ((GenericV y _) (= x y)) (_ false)))
    ((BVType sg w) (match v ((BVV sg2 w2 _) (and (= sg sg2) (= w w2))) (_ false)))
    ((FPType ex m) (match v ((FPV ex2 m2 _) (and (= ex ex2) (= m m2))) (_ false)))
    (_ false)))

;; a lambda of the program or of what is asked of it, with the types of the variables of its
;; scope; a lambda that occurs in several scopes has several entries
(datatype LambdaEntry
  (LambdaEntry (params (List Param)) (body Expr) (ctx (List Param))))

;; `L` has an entry for the lambda of parameters `ps` and body `b` in the scope `ctx`
(define (mem-lambda (ps (List Param)) (b Expr) (ctx (List Param)) (L (List LambdaEntry))) Bool
  (match L
    ((Nil) false)
    ((Cons (LambdaEntry qs c d) rest)
      (or (and (and (= ps qs) (= b c)) (= ctx d)) (mem-lambda ps b ctx rest)))))

(define (program-sorts (P Program)) (List Sort)
  (match P ((Program _ _ ss _ _ _) ss)))

;; the types of the parameters `ps` that `e` reads are of the sorts `ss`
(define (reads-declared (ss (List Sort)) (ps (List Param)) (e Expr)) Bool
  (match ps
    ((Nil) true)
    ((Cons (Param x t) rest)
      (and (or (not (occurs-free x e)) (declared-type ss t)) (reads-declared ss rest e)))))

(define (no-type-bindings (tys (List TypeBinding))) Bool
  (match tys ((Nil) true) (_ false)))

(define (value-checks (P Program) (gt (List Inst)) (L (List LambdaEntry)) (t Type) (v Value)) Bool
  (match t
    ((TupleType ts) (match v ((TupleV xs) (values-check P gt L ts xs)) (_ false)))
    ((ADTType s tps)
      (match v
        ((ADTV c vtps xs)
          (match P
            ((Program _ cs ss _ _ _)
              (match (field-types cs ss s tps c)
                ((Some fs)
                  (and (and (= vtps (erase-all tps))
                      (and (equality-ok ss gt s tps fs)
                        (or (not (sort-has-equality ss s)) (eq-types ss (eq-sorts cs ss true) true (erase-all fs)))))
                    (values-check P gt L (erase-all fs) xs)))
                ((None) false)))))
        (_ false)))
    ((PropType)
      (match v
        ((PropV e (Env _ vars))
          (exists ((ctx (List Param)))
            (and (and (ctx-vars ctx e) (ctx-bound ctx vars)) (captured-typed P gt L ctx (Nil) vars))))
        (_ false)))
    ((SetType u)
      (match v
        ((SetV st xs)
          (and (and (= (erase st) (erase u))
              (and (prims-distinct xs) (exists ((fuel Int)) (= (distinct-values P fuel xs) (Ok true)))))
            (all-check P gt L u xs)))
        (_ false)))
    ((BagType u)
      (match v
        ((BagV bt xs)
          (and (and (and (= (erase bt) (erase u)) (bag-elem-type P (erase u))) (bag-check P gt L u xs))
            (exists ((fuel Int)) (= (distinct-values P fuel (bag-elems xs)) (Ok true)))))
        (_ false)))
    ((MapType k w)
      (match v
        ((MapV kt wt xs d)
          (and (and (and (= (erase kt) (erase k)) (= (erase wt) (erase w)))
              (and (prims-distinct (map-keys xs))
                (exists ((fuel Int)) (= (distinct-values P fuel (map-keys xs)) (Ok true)))))
            (and (map-check P gt L k w xs) (value-checks P gt L w d))))
        (_ false)))
    ((RefinementType _ u _) (value-checks P gt L u v))
    ((FunctionType ts u)
      (match v
        ((ClosureV ps b (Env tys vars))
          (let ((sub (env-subst tys)))
            (let ((pts (erase-all (subst-types sub (param-types ps)))))
              (and (= pts (erase-all ts))
                (or
                  ;; a pure body, without type bindings, in some context of declared types
                  (and (and (and (pure-expr (program-sorts P) b) (reads-declared (program-sorts P) ps b))
                      (no-type-bindings tys))
                    (exists ((ctx (List Param)))
                      (and (and (and (and (ctx-bound ctx vars) (ctx-covers ctx vars (Lambda ps b)))
                            (declared-params (program-sorts P) ctx))
                          (captured-typed P gt L ctx (Nil) vars))
                        (is-type (erase u)
                          (type-of P gt sub (append-params (zip-params (param-ids ps) pts) ctx) b)))))
                  ;; a lambda of `L`, in the context of its entry, of declared types, resolved in the closure's type
                  ;; bindings, without refinements
                  (exists ((ctx (List Param)))
                    (let ((c (zip-params (param-ids ctx) (erase-all (subst-params sub ctx)))))
                      (and (and (and (and (mem-lambda ps b ctx L) (declared-params (program-sorts P) ctx))
                            (declared-params (program-sorts P) sub))
                          (and (and (ctx-bound c vars) (ctx-covers c vars (Lambda ps b)))
                            (captured-typed P gt L c (Nil) vars)))
                        (is-type (erase u)
                          (type-of P gt sub (append-params (zip-params (param-ids ps) pts) c) b))))))))))
        (_ false)))
    (_ (and (base-value t v) (value-in-range v)))))

(define (values-check (P Program) (gt (List Inst)) (L (List LambdaEntry)) (ts (List Type)) (vs (List Value))) Bool
  (match ts
    ((Nil) (match vs ((Nil) true) (_ false)))
    ((Cons t rest)
      (match vs
        ((Nil) false)
        ((Cons v more) (and (value-checks P gt L t v) (values-check P gt L rest more)))))))

(define (all-check (P Program) (gt (List Inst)) (L (List LambdaEntry)) (t Type) (vs (List Value))) Bool
  (match vs
    ((Nil) true)
    ((Cons v rest) (and (value-checks P gt L t v) (all-check P gt L t rest)))))

(define (bag-check (P Program) (gt (List Inst)) (L (List LambdaEntry)) (t Type) (xs (List BagEntry))) Bool
  (match xs
    ((Nil) true)
    ((Cons (BagEntry v n) rest) (and (and (< 0 n) (value-checks P gt L t v)) (bag-check P gt L t rest)))))

(define (map-check (P Program) (gt (List Inst)) (L (List LambdaEntry)) (k Type) (w Type) (xs (List MapEntry))) Bool
  (match xs
    ((Nil) true)
    ((Cons (MapEntry a b) rest)
      (and (and (value-checks P gt L k a) (value-checks P gt L w b)) (map-check P gt L k w rest)))))

;; each captured value that `ctx` gives a type checks at the erasure of that type: the values
;; that `lookup-var` finds, those of the variables not in `seen`
(define (captured-typed (P Program) (gt (List Inst)) (L (List LambdaEntry)) (ctx (List Param)) (seen (List Id)) (bs (List Binding))) Bool
  (match bs
    ((Nil) true)
    ((Cons (Binding x v) rest)
      (if (mem-id x seen)
        (captured-typed P gt L ctx seen rest)
        (and
          (match (ctx-type ctx x)
            ((Some t) (value-checks P gt L (erase t) v))
            ((None) true))
          (captured-typed P gt L ctx (Cons x seen) rest))))))

;; a value equivalent to `v` checks at the erasure of `t`, under instances whose bodies type check,
;; with the closures of the lambdas `L` whatever their bodies
(define (admissible (P Program) (L (List LambdaEntry)) (t Type) (v Value)) Bool
  (exists ((w Value) (gt (List Inst)))
    (and (equiv-value v w) (and (instances-ok P gt gt) (value-checks P gt L (erase t) w)))))
```

### Propositions

A proposition is evaluated to a value that holds it, with the environment, as
a lambda is to a closure: evaluation doesn't look inside it, and nothing
evaluates differently depending on whether it holds. A quantifier is a
proposition. Whether a proposition holds is given by its term: a quantifier
holds when its body holds for all the values of its parameters' types. The
operands of the connectives, conditions and equalities on propositions are
expressions that evaluate to Booleans or to propositions, for some fuel: an
operand holds when it evaluates to `true`, or to a proposition that holds. An
assumption of a proposition evaluates its body where the proposition holds, is
stuck where it fails, and has no value where it does neither, as Inox reads it,
when evaluation is guarded; unguarded, it evaluates its body without deciding
the proposition. It decides the proposition with questions of its own,
`assumption-holds` and `assumption-fails`, which mean what `holds` and `fails`
do, of the proposition or of one equivalent to it (see `equiv-value`): the
questions that evaluation asks are then never those that a type or a
proposition consults directly, which is what lets the proofs move the latter
to other environments without touching evaluation. Equivalent propositions
are then assumed alike, as evaluation can't tell them apart, even where the
definitions determine whether one of them holds but not the other: two
equivalent functions whose bodies assume an undetermined proposition are
equal by their code, not by their behaviour. The questions of types and
truth evaluate guarded. The
functions of the oracle that aren't questions (`value-eq` and the others that
compare values) evaluate unguarded, so that they ask no question.

A proposition has three truth values, as a Boolean expression has: it holds,
it fails, or it does neither, as an expression evaluates to `true`, to
`false`, or to no value. An operand fails when it evaluates to `false`, or to
a proposition that fails, and it does neither when it has no value, whatever
the fuel. A quantifier is read as a function is in a pi type (see
`pi-has-type` and `pi-terminates`): it holds when each value that its body
has, for values of its parameters' types, holds, and fails when its body fails
for some values of its parameters' types. Under `PartialFunctions`, the
instances that get stuck don't count, so that a quantifier whose body gets
stuck on every value holds, as `x => error` is in every function type, but an
instance that doesn't terminate makes the quantifier do neither, as Inox reads
the calls of quantifiers' bodies as terminating. Under `TotalFunctions`, each
instance must have a value, as each function value must, and a quantifier with
an instance that has none does neither. A proposition reads only the bindings of its free variables, which it
takes from its environment as a lambda captures them, so its truth is the same
in all the environments that agree on them. The negation of a
proposition holds when the proposition fails, not when it merely doesn't
hold: the negation of a conjunction whose operand gets stuck doesn't hold
either. The connectives read their
operands in order, as those of Booleans evaluate them: a conjunction fails
when an operand fails and those before it hold, and does neither when one
does neither and those before it hold.

As guarded evaluation asks whether a proposition holds, the oracle's answers to
the questions of types and truth are an equation rather than a recursion only
through types: a refinement holds when its predicate does, and the predicate may be a
proposition that quantifies over this refinement.

```inox-sem
(case eval (Forall params body) (Ok (PropV e (capture env e))))
(case eval (PropAnd exprs) (Ok (PropV e (capture env e))))
(case eval (PropOr exprs) (Ok (PropV e (capture env e))))
(case eval (PropImplies lhs rhs) (Ok (PropV e (capture env e))))
(case eval (PropNot expr) (Ok (PropV e (capture env e))))
(case eval (PropEquals lhs rhs) (Ok (PropV e (capture env e))))
(case eval (PropIf cond thenn elze) (Ok (PropV e (capture env e))))

(case eval (PropAssume pred body)
  (if guarded
    (if (assumption-holds P (capture env pred) pred)
      (eval P guarded fuel env body)
      (if (assumption-fails P (capture env pred) pred) (Stuck) (OutOfFuel)))
    (eval P guarded fuel env body)))

;; the assumption of a proposition holds as the proposition does, or one
;; equivalent to it: its own question, so that the questions that evaluation
;; asks are apart from those that types and truth consult, and the same for
;; all the propositions of a class, as evaluation can't tell them apart
(define (assumption-holds (P Program) (env Env) (prop Expr)) Bool
  (exists ((vs (List Value)) (env2 Env) (q Expr) (fuel Int) (v Value))
    (and (equiv-chain (PropV prop env) vs (PropV q env2))
      (and (= (eval P true fuel env2 q) (Ok v)) (value-holds P v)))))

;; and fails as it does
(define (assumption-fails (P Program) (env Env) (prop Expr)) Bool
  (exists ((vs (List Value)) (env2 Env) (q Expr) (fuel Int) (v Value))
    (and (equiv-chain (PropV prop env) vs (PropV q env2))
      (and (= (eval P true fuel env2 q) (Ok v)) (value-fails P v)))))

;; `v` and `w` are of a class: a chain of values through `vs`, each
;; equivalent to the next or the next to it
(define (equiv-chain (v Value) (vs (List Value)) (w Value)) Bool
  (match vs
    ((Nil) (or (equiv-value v w) (equiv-value w v)))
    ((Cons u rest) (and (or (equiv-value v u) (equiv-value u v)) (equiv-chain u rest w)))))

;; a Boolean holds when it is `true`, and a proposition when its term does
(define (value-holds (P Program) (v Value)) Bool
  (match v
    ((BoolV b) b)
    ((PropV t env) (prop-holds P env t))
    (_ false)))

;; a Boolean fails when it is `false`, and a proposition when its term does
(define (value-fails (P Program) (v Value)) Bool
  (match v
    ((BoolV b) (not b))
    ((PropV t env) (prop-fails P env t))
    (_ false)))

(define (prop-holds (P Program) (env Env) (t Expr)) Bool
  ;; a proposition reads only what it captures of its environment
  (let ((cenv (capture env t)))
    (match t
      ;; as a function is in a pi type: each value of the body for values of the
      ;; parameters' types holds, under `PartialFunctions` each instance gets stuck
      ;; or has one, and under `TotalFunctions` each instance has one
      ((Forall params body)
        (forall ((vs (List Value)) (fuel Int) (r Value))
          (or (not (params-have-types P (capture env (Forall params (BooleanLiteral true))) vs params))
            (match cenv
              ((Env tys vars)
                (match (bind-all (param-ids params) vs)
                  ((Ok bs)
                    (and
                      (or (not (= (eval P true fuel (Env tys (append-env bs vars)) body) (Ok r)))
                        (value-holds P r))
                      (match P
                        ((Program _ _ _ _ _ (PartialFunctions))
                          (exists ((n Int))
                            (not (= (eval P true n (Env tys (append-env bs vars)) body) (OutOfFuel)))))
                        ((Program _ _ _ _ _ (TotalFunctions))
                          (holds P (Env tys (append-env bs vars)) body)))))
                  (_ false)))))))
      ((PropAnd es) (all-hold P cenv es))
      ((PropOr es) (some-holds P cenv es))
      ((PropImplies l r) (or (fails P cenv l) (and (holds P cenv l) (holds P cenv r))))
      ((PropNot a) (fails P cenv a))
      ((PropEquals l r)
        (or (and (holds P cenv l) (holds P cenv r)) (and (fails P cenv l) (fails P cenv r))))
      ((PropIf c a b)
        (or (and (holds P cenv c) (holds P cenv a)) (and (fails P cenv c) (holds P cenv b))))
      ((ExtEquals l r)
        (exists ((fuel Int) (a Value) (b Value))
          (and (and (= (eval P true fuel cenv l) (Ok a)) (= (eval P true fuel cenv r) (Ok b))) (ext-equal P a b))))
      ((ExtElementOfSet l r)
        (exists ((fuel Int) (a Value) (base Type) (xs (List Value)))
          (and (and (= (eval P true fuel cenv l) (Ok a)) (= (eval P true fuel cenv r) (Ok (SetV base xs))))
            (ext-member P xs a))))
      ((ExtSubsetOf l r)
        (exists ((fuel Int) (b1 Type) (xs (List Value)) (b2 Type) (ys (List Value)))
          (and (and (= (eval P true fuel cenv l) (Ok (SetV b1 xs))) (= (eval P true fuel cenv r) (Ok (SetV b2 ys))))
            (ext-subset P xs ys))))
      (_ false))))

(define (prop-fails (P Program) (env Env) (t Expr)) Bool
  ;; a proposition reads only what it captures of its environment
  (let ((cenv (capture env t)))
    (match t
      ((Forall params body)
        (exists ((vs (List Value)))
          (and (params-have-types P (capture env (Forall params (BooleanLiteral true))) vs params)
            (match cenv
              ((Env tys vars)
                (match (bind-all (param-ids params) vs)
                  ((Ok bs) (fails P (Env tys (append-env bs vars)) body))
                  (_ false)))))))
      ((PropAnd es) (some-fails P cenv es))
      ((PropOr es) (all-fail P cenv es))
      ((PropImplies l r) (and (holds P cenv l) (fails P cenv r)))
      ((PropNot a) (holds P cenv a))
      ((PropEquals l r)
        (or (and (holds P cenv l) (fails P cenv r)) (and (fails P cenv l) (holds P cenv r))))
      ((PropIf c a b)
        (or (and (holds P cenv c) (fails P cenv a)) (and (fails P cenv c) (fails P cenv b))))
      ((ExtEquals l r)
        (exists ((fuel Int) (a Value) (b Value))
          (and (and (= (eval P true fuel cenv l) (Ok a)) (= (eval P true fuel cenv r) (Ok b)))
            (not (ext-equal P a b)))))
      ((ExtElementOfSet l r)
        (exists ((fuel Int) (a Value) (base Type) (xs (List Value)))
          (and (and (= (eval P true fuel cenv l) (Ok a)) (= (eval P true fuel cenv r) (Ok (SetV base xs))))
            (not (ext-member P xs a)))))
      ((ExtSubsetOf l r)
        (exists ((fuel Int) (b1 Type) (xs (List Value)) (b2 Type) (ys (List Value)))
          (and (and (= (eval P true fuel cenv l) (Ok (SetV b1 xs))) (= (eval P true fuel cenv r) (Ok (SetV b2 ys))))
            (not (ext-subset P xs ys)))))
      (_ false))))

;; an expression fails when it has a value that does
(define (fails (P Program) (env Env) (prop Expr)) Bool
  (exists ((fuel Int) (v Value))
    (and (= (eval P true fuel env prop) (Ok v)) (value-fails P v))))

(define (all-hold (P Program) (env Env) (es (List Expr))) Bool
  (match es
    ((Nil) true)
    ((Cons e rest) (and (holds P env e) (all-hold P env rest)))))

;; some operand holds, and those before it fail
(define (some-holds (P Program) (env Env) (es (List Expr))) Bool
  (match es
    ((Nil) false)
    ((Cons e rest) (or (holds P env e) (and (fails P env e) (some-holds P env rest))))))

;; some operand fails, and those before it hold
(define (some-fails (P Program) (env Env) (es (List Expr))) Bool
  (match es
    ((Nil) false)
    ((Cons e rest) (or (fails P env e) (and (holds P env e) (some-fails P env rest))))))

(define (all-fail (P Program) (env Env) (es (List Expr))) Bool
  (match es
    ((Nil) true)
    ((Cons e rest) (and (fails P env e) (all-fail P env rest)))))
```

The equality of values that contain functions is a proposition (`ExtEquals`):
evaluation never compares closures, and gets stuck where `Equals` would.
Under `ExtensionalEquality`, two closures are equal when, on every input of the
first one's parameter types without their refinements, with its type
parameters replaced by what they stand for, either neither has a
value, whatever the fuel, or both have equal values, for some fuel. They
differ on an input on which one of them gets stuck and the other has a value,
as in Inox. Under `NoFunctionEquality`, no two closures are equal. Tuples, and
values of sorts without an equality of their own, are equal when their parts
are, sets when each is `ext-subset` of the other (see below), and other values
when `value-eq` says so. So are the values of a quotient, and also where its
equivalence is a proposition, such as one whose body is a quantifier, on which
`value-eq` gets stuck: they are equal when the call of the equivalence on their
representations, at the type arguments of the first one, holds. The equality of
values of a type that holds such a quotient is then a proposition too.

```inox-sem
(case eval (ExtEquals lhs rhs) (Ok (PropV e (capture env e))))

(define (ext-equal (P Program) (a Value) (b Value)) Bool
  (match a
    ((ClosureV params _ cenv)
      (match b
        ((ClosureV _ _ _)
          (match P
            ((Program _ _ _ _ eq _)
              (match eq
                ((NoFunctionEquality) false)
                ((ExtensionalEquality)
                  (forall ((vs (List Value)))
                    (or (not (have-types P (Env (Nil) (Nil)) vs
                               (erase-all (resolve-all (env-types cenv) (param-types params)))))
                      (or
                        (forall ((fuel Int) (x Value))
                          (and (not (= (apply P true fuel a vs) (Ok x))) (not (= (apply P true fuel b vs) (Ok x)))))
                        (exists ((fuel Int) (x Value) (y Value))
                          (and (and (= (apply P true fuel a vs) (Ok x)) (= (apply P true fuel b vs) (Ok y)))
                            (ext-equal P x y)))))))))))
        (_ false)))
    ((TupleV xs) (match b ((TupleV ys) (all-ext-equal P xs ys)) (_ false)))
    ((SetV _ xs) (match b ((SetV _ ys) (and (ext-subset P xs ys) (ext-subset P ys xs))) (_ false)))
    ((ADTV c tps xs)
      (match (sort-equality P c)
        ((Some f)
          (or (exists ((fuel Int)) (= (value-eq P fuel a b) (Ok true)))
            ;; the call of an equivalence that is a proposition holds
            (match xs
              ((Cons x (Nil))
                (match b
                  ((ADTV _ _ (Cons y (Nil)))
                    (exists ((fuel Int) (t Expr) (cenv Env))
                      (and (= (call P false fuel f tps (Nil) (Cons x (Cons y (Nil)))) (Ok (PropV t cenv)))
                        (prop-holds P cenv t))))
                  (_ false)))
              (_ false))))
        ((None) (match b ((ADTV d _ ys) (and (= c d) (all-ext-equal P xs ys))) (_ false)))))
    (_ (exists ((fuel Int)) (= (value-eq P fuel a b) (Ok true))))))

(define (all-ext-equal (P Program) (xs (List Value)) (ys (List Value))) Bool
  (match xs
    ((Nil) (match ys ((Nil) true) (_ false)))
    ((Cons x rest)
      (match ys
        ((Nil) false)
        ((Cons y more) (and (ext-equal P x y) (all-ext-equal P rest more)))))))
```

Whether a value that contains functions is in a set is a proposition too
(`ExtElementOfSet`): it holds when some element of the set is equal to it as
`ext-equal` says, and fails when none is. Under `NoFunctionEquality`, no
closure is in a set. So is whether a set of such values is a subset of another
(`ExtSubsetOf`): it holds when every element of the first is `ext-member` of
the second, and fails when one isn't.

```inox-sem
(case eval (ExtElementOfSet elem set) (Ok (PropV e (capture env e))))

(define (ext-member (P Program) (xs (List Value)) (v Value)) Bool
  (match xs
    ((Nil) false)
    ((Cons x rest) (or (ext-equal P v x) (ext-member P rest v)))))

(case eval (ExtSubsetOf lhs rhs) (Ok (PropV e (capture env e))))

(define (ext-subset (P Program) (xs (List Value)) (ys (List Value))) Bool
  (match xs
    ((Nil) true)
    ((Cons x rest) (and (ext-member P ys x) (ext-subset P rest ys)))))
```

## Captured environments

A lambda or a proposition evaluates to a value that holds its term and the
part of the environment that the term uses: the bindings of its free
variables, without those that other bindings hide, and the types. The kept
bindings, one for each variable, are in the order of their names. Values of
the same term are then equal where its free variables have the same values,
whatever else is in scope and in whichever order the environment binds them,
and looking up a variable of the term finds what it found in the whole
environment. `occurs-free x e` holds when the variable `x` occurs in `e`
outside the binders of `x`: `Let`, the parameters of `Lambda`, `Forall`,
`PiType` and `SigmaType`, each of which also scopes over the types of the
parameters after it, and the variable of a `RefinementType`.

```inox-sem
(define (mem-id (x Id) (xs (List Id))) Bool
  (match xs
    ((Nil) false)
    ((Cons y rest) (or (= x y) (mem-id x rest)))))

(define (capture (env Env) (e Expr)) Env
  (match env
    ((Env tys vars) (Env tys (sort-bindings (trim-vars e (Nil) vars))))))

;; the bindings in the order of their names, so that what a term captures depends only on the
;; values of its free variables, not on the order in which the environment binds them
(define (sort-bindings (bs (List Binding))) (List Binding)
  (match bs
    ((Nil) (Nil))
    ((Cons b rest) (insert-binding b (sort-bindings rest)))))

(define (insert-binding (b Binding) (bs (List Binding))) (List Binding)
  (match bs
    ((Nil) (Cons b (Nil)))
    ((Cons c rest)
      (match b
        ((Binding x _)
          (match c
            ((Binding y _)
              (if (< x y) (Cons b bs) (Cons c (insert-binding b rest))))))))))

;; the bindings of the free variables of `e`, but those that the bindings before hide
(define (trim-vars (e Expr) (seen (List Id)) (vars (List Binding))) (List Binding)
  (match vars
    ((Nil) (Nil))
    ((Cons (Binding y v) rest)
      (if (and (occurs-free y e) (not (mem-id y seen)))
        (Cons (Binding y v) (trim-vars e (Cons y seen) rest))
        (trim-vars e (Cons y seen) rest)))))

(define (occurs-free (x Id) (e Expr)) Bool
  :cases e)

(define (occurs-free-exprs (x Id) (es (List Expr))) Bool
  (match es
    ((Nil) false)
    ((Cons e rest) (or (occurs-free x e) (occurs-free-exprs x rest)))))

(define (occurs-free-entries (x Id) (es (List ExprPair))) Bool
  (match es
    ((Nil) false)
    ((Cons (ExprPair a b) rest) (or (or (occurs-free x a) (occurs-free x b)) (occurs-free-entries x rest)))))

(define (occurs-free-type (x Id) (t Type)) Bool
  :cases t)

(define (occurs-free-types (x Id) (ts (List Type))) Bool
  (match ts
    ((Nil) false)
    ((Cons t rest) (or (occurs-free-type x t) (occurs-free-types x rest)))))

(define (occurs-free-params (x Id) (ps (List Param))) Bool
  (match ps
    ((Nil) false)
    ((Cons (Param y t) rest) (or (occurs-free-type x t) (and (not (= x y)) (occurs-free-params x rest))))))
```

```inox-sem
(case occurs-free (Assume pred1 body1)
  (or (occurs-free x pred1) (occurs-free x body1)))

(case occurs-free (Variable id1)
  (= x id1))

(case occurs-free (Let id1 value1 body1)
  (or (occurs-free x value1) (and (not (= x id1)) (occurs-free x body1))))

(case occurs-free (Application callee1 args1)
  (or (occurs-free x callee1) (occurs-free-exprs x args1)))

(case occurs-free (Lambda params1 body1)
  (or (occurs-free-params x params1) (and (not (mem-id x (param-ids params1))) (occurs-free x body1))))

(case occurs-free (Forall params1 body1)
  (or (occurs-free-params x params1) (and (not (mem-id x (param-ids params1))) (occurs-free x body1))))

(case occurs-free (UninterpretedCall id1 tps1 args1)
  (or (occurs-free-types x tps1) (occurs-free-exprs x args1)))

(case occurs-free (Error)
  false)

(case occurs-free (FunctionInvocation id1 tps1 args1)
  (or (occurs-free-types x tps1) (occurs-free-exprs x args1)))

(case occurs-free (IfExpr cond1 thenn1 elze1)
  (or (occurs-free x cond1) (or (occurs-free x thenn1) (occurs-free x elze1))))

(case occurs-free (CharLiteral code1)
  false)

(case occurs-free (BVLiteral signed1 width1 bits1)
  false)

(case occurs-free (IntegerLiteral value1)
  false)

(case occurs-free (FractionLiteral num1 den1)
  false)

(case occurs-free (FPLiteral exponent1 significand1 bits1)
  false)

(case occurs-free (BooleanLiteral value1)
  false)

(case occurs-free (StringLiteral chars1)
  false)

(case occurs-free (UnitLiteral)
  false)

(case occurs-free (RoundNearestTiesToEven)
  false)

(case occurs-free (RoundNearestTiesToAway)
  false)

(case occurs-free (RoundTowardPositive)
  false)

(case occurs-free (RoundTowardNegative)
  false)

(case occurs-free (RoundTowardZero)
  false)

(case occurs-free (ADT id1 tps1 args1)
  (or (occurs-free-types x tps1) (occurs-free-exprs x args1)))

(case occurs-free (IsConstructor expr1 id1)
  (occurs-free x expr1))

(case occurs-free (ADTSelector adt1 selector1)
  (occurs-free x adt1))

(case occurs-free (Equals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (And exprs1)
  (occurs-free-exprs x exprs1))

(case occurs-free (Or exprs1)
  (occurs-free-exprs x exprs1))

(case occurs-free (Implies lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (Not expr1)
  (occurs-free x expr1))

(case occurs-free (StringConcat lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (SubString expr1 start1 end1)
  (or (occurs-free x expr1) (or (occurs-free x start1) (occurs-free x end1))))

(case occurs-free (StringLength expr1)
  (occurs-free x expr1))

(case occurs-free (Plus lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (Minus lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (UMinus expr1)
  (occurs-free x expr1))

(case occurs-free (Times lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (Division lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (Remainder lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (Modulo lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (LessThan lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (GreaterThan lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (LessEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (GreaterEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVNot expr1)
  (occurs-free x expr1))

(case occurs-free (BVAnd lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVOr lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVXor lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVShiftLeft lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVAShiftRight lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVLShiftRight lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BVNarrowingCast expr1 width1)
  (occurs-free x expr1))

(case occurs-free (BVWideningCast expr1 width1)
  (occurs-free x expr1))

(case occurs-free (BVUnsignedToSigned expr1)
  (occurs-free x expr1))

(case occurs-free (BVSignedToUnsigned expr1)
  (occurs-free x expr1))

(case occurs-free (BVToInt expr1)
  (occurs-free x expr1))

(case occurs-free (IntToBV width1 signed1 expr1)
  (occurs-free x expr1))

(case occurs-free (FPEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPAdd rm1 lhs1 rhs1)
  (or (occurs-free x rm1) (or (occurs-free x lhs1) (occurs-free x rhs1))))

(case occurs-free (FPSub rm1 lhs1 rhs1)
  (or (occurs-free x rm1) (or (occurs-free x lhs1) (occurs-free x rhs1))))

(case occurs-free (FPUMinus expr1)
  (occurs-free x expr1))

(case occurs-free (FPFMA rm1 e11 e21 e31)
  (or (occurs-free x rm1) (or (occurs-free x e11) (or (occurs-free x e21) (occurs-free x e31)))))

(case occurs-free (FPMul rm1 lhs1 rhs1)
  (or (occurs-free x rm1) (or (occurs-free x lhs1) (occurs-free x rhs1))))

(case occurs-free (FPDiv rm1 lhs1 rhs1)
  (or (occurs-free x rm1) (or (occurs-free x lhs1) (occurs-free x rhs1))))

(case occurs-free (FPAbs expr1)
  (occurs-free x expr1))

(case occurs-free (FPMax lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPMin lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPRound rm1 expr1)
  (or (occurs-free x rm1) (occurs-free x expr1)))

(case occurs-free (Sqrt rm1 expr1)
  (or (occurs-free x rm1) (occurs-free x expr1)))

(case occurs-free (FPCast exponent1 significand1 rm1 expr1)
  (or (occurs-free x rm1) (occurs-free x expr1)))

(case occurs-free (FPFromBinary exponent1 significand1 expr1)
  (occurs-free x expr1))

(case occurs-free (FPToBV width1 signed1 rm1 expr1)
  (or (occurs-free x rm1) (occurs-free x expr1)))

(case occurs-free (FPToReal expr1)
  (occurs-free x expr1))

(case occurs-free (FPLessThan lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPGreaterThan lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPLessEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPGreaterEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FPIsZero expr1)
  (occurs-free x expr1))

(case occurs-free (FPIsInfinite expr1)
  (occurs-free x expr1))

(case occurs-free (FPIsNaN expr1)
  (occurs-free x expr1))

(case occurs-free (FPIsNegative expr1)
  (occurs-free x expr1))

(case occurs-free (FPIsPositive expr1)
  (occurs-free x expr1))

(case occurs-free (FPIsNormal expr1)
  (occurs-free x expr1))

(case occurs-free (FPIsSubnormal expr1)
  (occurs-free x expr1))

(case occurs-free (Tuple exprs1)
  (occurs-free-exprs x exprs1))

(case occurs-free (TupleSelect tuple1 index1)
  (occurs-free x tuple1))

(case occurs-free (FiniteSet elems1 base1)
  (or (occurs-free-exprs x elems1) (occurs-free-type x base1)))

(case occurs-free (SetAdd set1 elem1)
  (or (occurs-free x set1) (occurs-free x elem1)))

(case occurs-free (ElementOfSet elem1 set1)
  (or (occurs-free x elem1) (occurs-free x set1)))

(case occurs-free (SubsetOf lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (SetIntersection lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (SetUnion lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (SetDifference lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FiniteBag elems1 base1)
  (or (occurs-free-entries x elems1) (occurs-free-type x base1)))

(case occurs-free (BagAdd bag1 elem1)
  (or (occurs-free x bag1) (occurs-free x elem1)))

(case occurs-free (MultiplicityInBag elem1 bag1)
  (or (occurs-free x elem1) (occurs-free x bag1)))

(case occurs-free (BagIntersection lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BagUnion lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (BagDifference lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FiniteMap pairs1 default1 keys1 values1)
  (or (occurs-free-entries x pairs1) (or (occurs-free x default1) (or (occurs-free-type x keys1) (occurs-free-type x values1)))))

(case occurs-free (MapApply map1 key1)
  (or (occurs-free x map1) (occurs-free x key1)))

(case occurs-free (MapUpdated map1 key1 value1)
  (or (occurs-free x map1) (or (occurs-free x key1) (occurs-free x value1))))

(case occurs-free (MapMerge mask1 map11 map21)
  (or (occurs-free x mask1) (or (occurs-free x map11) (occurs-free x map21))))

(case occurs-free (PropAnd exprs1)
  (occurs-free-exprs x exprs1))

(case occurs-free (PropOr exprs1)
  (occurs-free-exprs x exprs1))

(case occurs-free (PropImplies lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (PropNot expr1)
  (occurs-free x expr1))

(case occurs-free (PropEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (PropIf cond1 thenn1 elze1)
  (or (occurs-free x cond1) (or (occurs-free x thenn1) (occurs-free x elze1))))

(case occurs-free (PropAssume pred1 body1)
  (or (occurs-free x pred1) (occurs-free x body1)))

(case occurs-free (ExtEquals lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (ExtElementOfSet elem1 set1)
  (or (occurs-free x elem1) (occurs-free x set1)))

(case occurs-free (ExtSubsetOf lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free-type (IntegerType)
  false)

(case occurs-free-type (BooleanType)
  false)

(case occurs-free-type (UnitType)
  false)

(case occurs-free-type (CharType)
  false)

(case occurs-free-type (RealType)
  false)

(case occurs-free-type (StringType)
  false)

(case occurs-free-type (BVType signed1 width1)
  false)

(case occurs-free-type (FPType exponent1 significand1)
  false)

(case occurs-free-type (RoundingModeType)
  false)

(case occurs-free-type (TypeParameter id1)
  false)

(case occurs-free-type (TupleType elems1)
  (occurs-free-types x elems1))

(case occurs-free-type (SetType elem1)
  (occurs-free-type x elem1))

(case occurs-free-type (BagType elem1)
  (occurs-free-type x elem1))

(case occurs-free-type (MapType from1 to1)
  (or (occurs-free-type x from1) (occurs-free-type x to1)))

(case occurs-free-type (FunctionType from1 to1)
  (or (occurs-free-types x from1) (occurs-free-type x to1)))

(case occurs-free-type (ADTType sort1 args1)
  (occurs-free-types x args1))

(case occurs-free-type (RefinementType id1 base1 prop1)
  (or (occurs-free-type x base1) (and (not (= x id1)) (occurs-free x prop1))))

(case occurs-free-type (PropType)
  false)

(case occurs-free-type (PiType params1 to1)
  (or (occurs-free-params x params1) (and (not (mem-id x (param-ids params1))) (occurs-free-type x to1))))

(case occurs-free-type (SigmaType params1 to1)
  (or (occurs-free-params x params1) (and (not (mem-id x (param-ids params1))) (occurs-free-type x to1))))

```

## Equivalent values

Evaluation gives a lambda the closure of its parameters, its body and the
values of its free variables: `x => x` and `y => y` evaluate to two closures,
and so does `x => y` where `y` has two different values that are equivalent.
Nothing in the semantics tells such closures apart, as it never compares closures as texts: evaluation
doesn't compare them, and their propositional equality compares them on their
inputs.

Two expressions match when they are the same up to the names of their bound
variables and the instantiation of their type parameters. Matching them gives
the pairs of their free variables, which no binder of theirs pairs, at the
positions where they occur. Each side's types are read in its own type
environment: two bound type parameters match when the types they are bound to
do, a bound type parameter matches another type when the type it is bound to
does without pairing any variable, and an unbound one matches only itself. The
variables of type arguments have no values, so the pairs of two bound type
parameters don't matter. The type arguments of calls and constructors and the types of
sets, bags and maps are matched in the same way: the environments of calls bind
them, and values hold them resolved and without refinements.

```inox-sem
(datatype IdPair
  (IdPair (fst Id) (snd Id)))

(define (append-pairs (xs (List IdPair)) (ys (List IdPair))) (List IdPair)
  (match xs
    ((Nil) ys)
    ((Cons x rest) (Cons x (append-pairs rest ys)))))

(define (join-pairs (a (Option (List IdPair))) (b (Option (List IdPair)))) (Option (List IdPair))
  (match a
    ((None) (None))
    ((Some xs) (match b ((None) (None)) ((Some ys) (Some (append-pairs xs ys)))))))

(define (pairs-if (c Bool)) (Option (List IdPair))
  (if c (Some (Nil)) (None)))

;; the innermost binders come first; two variables that no binder pairs are free
(define (pair-var (rho (List IdPair)) (x Id) (y Id)) (Option (List IdPair))
  (match rho
    ((Nil) (Some (Cons (IdPair x y) (Nil))))
    ((Cons (IdPair a b) rest)
      (if (= x a) (pairs-if (= y b)) (if (= y b) (None) (pair-var rest x y))))))

;; the first parameters come first, as evaluation finds the first of two
;; parameters of the same name
(define (bind-pairs (ps (List Param)) (qs (List Param)) (rho (List IdPair))) (List IdPair)
  (match ps
    ((Nil) rho)
    ((Cons (Param x _) ps2)
      (match qs
        ((Nil) rho)
        ((Cons (Param y _) qs2) (Cons (IdPair x y) (bind-pairs ps2 qs2 rho)))))))

;; the last parameters come first, as the typing of the values of a Sigma type
;; binds each parameter for the next ones and for the last type
(define (bind-pairs-seq (ps (List Param)) (qs (List Param)) (rho (List IdPair))) (List IdPair)
  (match ps
    ((Nil) rho)
    ((Cons (Param x _) ps2)
      (match qs
        ((Nil) rho)
        ((Cons (Param y _) qs2) (bind-pairs-seq ps2 qs2 (Cons (IdPair x y) rho)))))))

;; the variables of type arguments have no values: their pairs don't matter
(define (forget-pairs (p (Option (List IdPair)))) (Option (List IdPair))
  (match p
    ((None) (None))
    ((Some _) (Some (Nil)))))

(define (bound (tys (List TypeBinding)) (t Type)) Bool
  (match t
    ((TypeParameter x)
      (match (lookup-type tys x)
        ((None) false)
        (_ true)))
    (_ false)))

;; a match that pairs no variable
(define (closed-pairs (p (Option (List IdPair)))) (Option (List IdPair))
  (match p
    ((Some (Nil)) (Some (Nil)))
    (_ (None))))

(define (pair-expr (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (e Expr) (f Expr)) (Option (List IdPair))
  :cases e)

;; two bound type parameters match when the types they are bound to do, each in its own
;; environment; a bound type parameter matches another type when the type it is bound to does
;; without pairing any variable, as the variables of type arguments have no values
(define (pair-type (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (t Type) (u Type)) (Option (List IdPair))
  (if (bound tys1 t)
    (if (bound tys2 u) (pair-bound-left tys1 tys2 t u) (pair-unfold-left tys1 tys2 t u))
    (if (bound tys2 u) (pair-unfold-right tys1 tys2 t u) (pair-shape tys1 tys2 rho t u))))

(define (pair-unfold-left (bs (List TypeBinding)) (tys2 (List TypeBinding)) (t Type) (u Type)) (Option (List IdPair))
  (match bs
    ((Nil) (None))
    ((Cons (TypeBinding x t1 tenv) rest)
      (if (= (TypeParameter x) t) (closed-pairs (pair-type tenv tys2 (Nil) t1 u)) (pair-unfold-left rest tys2 t u)))))

(define (pair-unfold-right (tys1 (List TypeBinding)) (bs (List TypeBinding)) (t Type) (u Type)) (Option (List IdPair))
  (match bs
    ((Nil) (None))
    ((Cons (TypeBinding y u1 uenv) rest)
      (if (= (TypeParameter y) u) (closed-pairs (pair-type tys1 uenv (Nil) t u1)) (pair-unfold-right tys1 rest t u)))))

(define (pair-bound-left (bs (List TypeBinding)) (tys2 (List TypeBinding)) (t Type) (u Type)) (Option (List IdPair))
  (match bs
    ((Nil) (None))
    ((Cons (TypeBinding x t1 tenv) rest)
      (if (= (TypeParameter x) t) (pair-bound-right tenv t1 tys2 u) (pair-bound-left rest tys2 t u)))))

(define (pair-bound-right (tenv (List TypeBinding)) (t Type) (bs (List TypeBinding)) (u Type)) (Option (List IdPair))
  (match bs
    ((Nil) (None))
    ((Cons (TypeBinding y u1 uenv) rest)
      (if (= (TypeParameter y) u) (forget-pairs (pair-type tenv uenv (Nil) t u1)) (pair-bound-right tenv t rest u)))))

(define (pair-shape (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (t Type) (u Type)) (Option (List IdPair))
  :cases t)

;; each parameter is bound for the types of the next ones
(define (pair-params (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (ps (List Param)) (qs (List Param))) (Option (List IdPair))
  (match ps
    ((Nil) (match qs ((Nil) (Some (Nil))) (_ (None))))
    ((Cons (Param x t) ps2)
      (match qs
        ((Cons (Param y u) qs2)
          (join-pairs (pair-type tys1 tys2 rho t u) (pair-params tys1 tys2 (Cons (IdPair x y) rho) ps2 qs2)))
        (_ (None))))))

(define (pair-exprs (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (es (List Expr)) (fs (List Expr))) (Option (List IdPair))
  (match es
    ((Nil) (match fs ((Nil) (Some (Nil))) (_ (None))))
    ((Cons e es2)
      (match fs
        ((Cons f fs2) (join-pairs (pair-expr tys1 tys2 rho e f) (pair-exprs tys1 tys2 rho es2 fs2)))
        (_ (None))))))

(define (pair-entries (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (es (List ExprPair)) (fs (List ExprPair))) (Option (List IdPair))
  (match es
    ((Nil) (match fs ((Nil) (Some (Nil))) (_ (None))))
    ((Cons (ExprPair a b) es2)
      (match fs
        ((Cons (ExprPair c d) fs2)
          (join-pairs (join-pairs (pair-expr tys1 tys2 rho a c) (pair-expr tys1 tys2 rho b d)) (pair-entries tys1 tys2 rho es2 fs2)))
        (_ (None))))))

(define (pair-types (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (ts (List Type)) (us (List Type))) (Option (List IdPair))
  (match ts
    ((Nil) (match us ((Nil) (Some (Nil))) (_ (None))))
    ((Cons t ts2)
      (match us
        ((Cons u us2) (join-pairs (pair-type tys1 tys2 rho t u) (pair-types tys1 tys2 rho ts2 us2)))
        (_ (None))))))

(case pair-expr (Assume pred1 body1)
  (match f ((Assume pred2 body2) (join-pairs (pair-expr tys1 tys2 rho pred1 pred2) (pair-expr tys1 tys2 rho body1 body2))) (_ (None))))

(case pair-expr (Variable id1)
  (match f ((Variable id2) (pair-var rho id1 id2)) (_ (None))))

(case pair-expr (Let id1 value1 body1)
  (match f ((Let id2 value2 body2) (join-pairs (pair-expr tys1 tys2 rho value1 value2) (pair-expr tys1 tys2 (Cons (IdPair id1 id2) rho) body1 body2))) (_ (None))))

(case pair-expr (Application callee1 args1)
  (match f ((Application callee2 args2) (join-pairs (pair-expr tys1 tys2 rho callee1 callee2) (pair-exprs tys1 tys2 rho args1 args2))) (_ (None))))

(case pair-expr (Lambda params1 body1)
  (match f ((Lambda params2 body2) (join-pairs (pair-params tys1 tys2 rho params1 params2) (pair-expr tys1 tys2 (bind-pairs params1 params2 rho) body1 body2))) (_ (None))))

(case pair-expr (Forall params1 body1)
  (match f ((Forall params2 body2) (join-pairs (pair-params tys1 tys2 rho params1 params2) (pair-expr tys1 tys2 (bind-pairs params1 params2 rho) body1 body2))) (_ (None))))

(case pair-expr (ExtEquals lhs1 rhs1)
  (match f ((ExtEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (ExtElementOfSet elem1 set1)
  (match f ((ExtElementOfSet elem2 set2) (join-pairs (pair-expr tys1 tys2 rho elem1 elem2) (pair-expr tys1 tys2 rho set1 set2))) (_ (None))))

(case pair-expr (ExtSubsetOf lhs1 rhs1)
  (match f ((ExtSubsetOf lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))


(case pair-expr (UninterpretedCall id1 tps1 args1)
  (match f ((UninterpretedCall id2 tps2 args2) (join-pairs (pairs-if (= id1 id2)) (join-pairs (pair-types tys1 tys2 rho tps1 tps2) (pair-exprs tys1 tys2 rho args1 args2)))) (_ (None))))

(case pair-expr (Error)
  (match f ((Error) (Some (Nil))) (_ (None))))

(case pair-expr (FunctionInvocation id1 tps1 args1)
  (match f ((FunctionInvocation id2 tps2 args2) (join-pairs (pairs-if (= id1 id2)) (join-pairs (pair-types tys1 tys2 rho tps1 tps2) (pair-exprs tys1 tys2 rho args1 args2)))) (_ (None))))

(case pair-expr (IfExpr cond1 thenn1 elze1)
  (match f ((IfExpr cond2 thenn2 elze2) (join-pairs (pair-expr tys1 tys2 rho cond1 cond2) (join-pairs (pair-expr tys1 tys2 rho thenn1 thenn2) (pair-expr tys1 tys2 rho elze1 elze2)))) (_ (None))))

(case pair-expr (CharLiteral code1)
  (match f ((CharLiteral code2) (pairs-if (= code1 code2))) (_ (None))))

(case pair-expr (BVLiteral signed1 width1 bits1)
  (match f ((BVLiteral signed2 width2 bits2) (join-pairs (pairs-if (= signed1 signed2)) (join-pairs (pairs-if (= width1 width2)) (pairs-if (= bits1 bits2))))) (_ (None))))

(case pair-expr (IntegerLiteral value1)
  (match f ((IntegerLiteral value2) (pairs-if (= value1 value2))) (_ (None))))

(case pair-expr (FractionLiteral num1 den1)
  (match f ((FractionLiteral num2 den2) (join-pairs (pairs-if (= num1 num2)) (pairs-if (= den1 den2)))) (_ (None))))

(case pair-expr (FPLiteral exponent1 significand1 bits1)
  (match f ((FPLiteral exponent2 significand2 bits2) (join-pairs (pairs-if (= exponent1 exponent2)) (join-pairs (pairs-if (= significand1 significand2)) (pairs-if (= bits1 bits2))))) (_ (None))))

(case pair-expr (BooleanLiteral value1)
  (match f ((BooleanLiteral value2) (pairs-if (= value1 value2))) (_ (None))))

(case pair-expr (StringLiteral chars1)
  (match f ((StringLiteral chars2) (pairs-if (= chars1 chars2))) (_ (None))))

(case pair-expr (UnitLiteral)
  (match f ((UnitLiteral) (Some (Nil))) (_ (None))))

(case pair-expr (RoundNearestTiesToEven)
  (match f ((RoundNearestTiesToEven) (Some (Nil))) (_ (None))))

(case pair-expr (RoundNearestTiesToAway)
  (match f ((RoundNearestTiesToAway) (Some (Nil))) (_ (None))))

(case pair-expr (RoundTowardPositive)
  (match f ((RoundTowardPositive) (Some (Nil))) (_ (None))))

(case pair-expr (RoundTowardNegative)
  (match f ((RoundTowardNegative) (Some (Nil))) (_ (None))))

(case pair-expr (RoundTowardZero)
  (match f ((RoundTowardZero) (Some (Nil))) (_ (None))))

(case pair-expr (ADT id1 tps1 args1)
  (match f ((ADT id2 tps2 args2) (join-pairs (pairs-if (= id1 id2)) (join-pairs (pair-types tys1 tys2 rho tps1 tps2) (pair-exprs tys1 tys2 rho args1 args2)))) (_ (None))))

(case pair-expr (IsConstructor expr1 id1)
  (match f ((IsConstructor expr2 id2) (join-pairs (pair-expr tys1 tys2 rho expr1 expr2) (pairs-if (= id1 id2)))) (_ (None))))

(case pair-expr (ADTSelector adt1 selector1)
  (match f ((ADTSelector adt2 selector2) (join-pairs (pair-expr tys1 tys2 rho adt1 adt2) (pairs-if (= selector1 selector2)))) (_ (None))))

(case pair-expr (Equals lhs1 rhs1)
  (match f ((Equals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (And exprs1)
  (match f ((And exprs2) (pair-exprs tys1 tys2 rho exprs1 exprs2)) (_ (None))))

(case pair-expr (Or exprs1)
  (match f ((Or exprs2) (pair-exprs tys1 tys2 rho exprs1 exprs2)) (_ (None))))

(case pair-expr (Implies lhs1 rhs1)
  (match f ((Implies lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (Not expr1)
  (match f ((Not expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (StringConcat lhs1 rhs1)
  (match f ((StringConcat lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (SubString expr1 start1 end1)
  (match f ((SubString expr2 start2 end2) (join-pairs (pair-expr tys1 tys2 rho expr1 expr2) (join-pairs (pair-expr tys1 tys2 rho start1 start2) (pair-expr tys1 tys2 rho end1 end2)))) (_ (None))))

(case pair-expr (StringLength expr1)
  (match f ((StringLength expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (Plus lhs1 rhs1)
  (match f ((Plus lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (Minus lhs1 rhs1)
  (match f ((Minus lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (UMinus expr1)
  (match f ((UMinus expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (Times lhs1 rhs1)
  (match f ((Times lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (Division lhs1 rhs1)
  (match f ((Division lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (Remainder lhs1 rhs1)
  (match f ((Remainder lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (Modulo lhs1 rhs1)
  (match f ((Modulo lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (LessThan lhs1 rhs1)
  (match f ((LessThan lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (GreaterThan lhs1 rhs1)
  (match f ((GreaterThan lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (LessEquals lhs1 rhs1)
  (match f ((LessEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (GreaterEquals lhs1 rhs1)
  (match f ((GreaterEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVNot expr1)
  (match f ((BVNot expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (BVAnd lhs1 rhs1)
  (match f ((BVAnd lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVOr lhs1 rhs1)
  (match f ((BVOr lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVXor lhs1 rhs1)
  (match f ((BVXor lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVShiftLeft lhs1 rhs1)
  (match f ((BVShiftLeft lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVAShiftRight lhs1 rhs1)
  (match f ((BVAShiftRight lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVLShiftRight lhs1 rhs1)
  (match f ((BVLShiftRight lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BVNarrowingCast expr1 width1)
  (match f ((BVNarrowingCast expr2 width2) (join-pairs (pair-expr tys1 tys2 rho expr1 expr2) (pairs-if (= width1 width2)))) (_ (None))))

(case pair-expr (BVWideningCast expr1 width1)
  (match f ((BVWideningCast expr2 width2) (join-pairs (pair-expr tys1 tys2 rho expr1 expr2) (pairs-if (= width1 width2)))) (_ (None))))

(case pair-expr (BVUnsignedToSigned expr1)
  (match f ((BVUnsignedToSigned expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (BVSignedToUnsigned expr1)
  (match f ((BVSignedToUnsigned expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (BVToInt expr1)
  (match f ((BVToInt expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (IntToBV width1 signed1 expr1)
  (match f ((IntToBV width2 signed2 expr2) (join-pairs (pairs-if (= width1 width2)) (join-pairs (pairs-if (= signed1 signed2)) (pair-expr tys1 tys2 rho expr1 expr2)))) (_ (None))))

(case pair-expr (FPEquals lhs1 rhs1)
  (match f ((FPEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPAdd rm1 lhs1 rhs1)
  (match f ((FPAdd rm2 lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2)))) (_ (None))))

(case pair-expr (FPSub rm1 lhs1 rhs1)
  (match f ((FPSub rm2 lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2)))) (_ (None))))

(case pair-expr (FPUMinus expr1)
  (match f ((FPUMinus expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPFMA rm1 e11 e21 e31)
  (match f ((FPFMA rm2 e12 e22 e32) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (join-pairs (pair-expr tys1 tys2 rho e11 e12) (join-pairs (pair-expr tys1 tys2 rho e21 e22) (pair-expr tys1 tys2 rho e31 e32))))) (_ (None))))

(case pair-expr (FPMul rm1 lhs1 rhs1)
  (match f ((FPMul rm2 lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2)))) (_ (None))))

(case pair-expr (FPDiv rm1 lhs1 rhs1)
  (match f ((FPDiv rm2 lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2)))) (_ (None))))

(case pair-expr (FPAbs expr1)
  (match f ((FPAbs expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPMax lhs1 rhs1)
  (match f ((FPMax lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPMin lhs1 rhs1)
  (match f ((FPMin lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPRound rm1 expr1)
  (match f ((FPRound rm2 expr2) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (pair-expr tys1 tys2 rho expr1 expr2))) (_ (None))))

(case pair-expr (Sqrt rm1 expr1)
  (match f ((Sqrt rm2 expr2) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (pair-expr tys1 tys2 rho expr1 expr2))) (_ (None))))

(case pair-expr (FPCast exponent1 significand1 rm1 expr1)
  (match f ((FPCast exponent2 significand2 rm2 expr2) (join-pairs (pairs-if (= exponent1 exponent2)) (join-pairs (pairs-if (= significand1 significand2)) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (pair-expr tys1 tys2 rho expr1 expr2))))) (_ (None))))

(case pair-expr (FPFromBinary exponent1 significand1 expr1)
  (match f ((FPFromBinary exponent2 significand2 expr2) (join-pairs (pairs-if (= exponent1 exponent2)) (join-pairs (pairs-if (= significand1 significand2)) (pair-expr tys1 tys2 rho expr1 expr2)))) (_ (None))))

(case pair-expr (FPToBV width1 signed1 rm1 expr1)
  (match f ((FPToBV width2 signed2 rm2 expr2) (join-pairs (pairs-if (= width1 width2)) (join-pairs (pairs-if (= signed1 signed2)) (join-pairs (pair-expr tys1 tys2 rho rm1 rm2) (pair-expr tys1 tys2 rho expr1 expr2))))) (_ (None))))

(case pair-expr (FPToReal expr1)
  (match f ((FPToReal expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPLessThan lhs1 rhs1)
  (match f ((FPLessThan lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPGreaterThan lhs1 rhs1)
  (match f ((FPGreaterThan lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPLessEquals lhs1 rhs1)
  (match f ((FPLessEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPGreaterEquals lhs1 rhs1)
  (match f ((FPGreaterEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FPIsZero expr1)
  (match f ((FPIsZero expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPIsInfinite expr1)
  (match f ((FPIsInfinite expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPIsNaN expr1)
  (match f ((FPIsNaN expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPIsNegative expr1)
  (match f ((FPIsNegative expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPIsPositive expr1)
  (match f ((FPIsPositive expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPIsNormal expr1)
  (match f ((FPIsNormal expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (FPIsSubnormal expr1)
  (match f ((FPIsSubnormal expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (Tuple exprs1)
  (match f ((Tuple exprs2) (pair-exprs tys1 tys2 rho exprs1 exprs2)) (_ (None))))

(case pair-expr (TupleSelect tuple1 index1)
  (match f ((TupleSelect tuple2 index2) (join-pairs (pair-expr tys1 tys2 rho tuple1 tuple2) (pairs-if (= index1 index2)))) (_ (None))))

(case pair-expr (FiniteSet elems1 base1)
  (match f ((FiniteSet elems2 base2) (join-pairs (pair-exprs tys1 tys2 rho elems1 elems2) (pair-type tys1 tys2 rho base1 base2))) (_ (None))))

(case pair-expr (SetAdd set1 elem1)
  (match f ((SetAdd set2 elem2) (join-pairs (pair-expr tys1 tys2 rho set1 set2) (pair-expr tys1 tys2 rho elem1 elem2))) (_ (None))))

(case pair-expr (ElementOfSet elem1 set1)
  (match f ((ElementOfSet elem2 set2) (join-pairs (pair-expr tys1 tys2 rho elem1 elem2) (pair-expr tys1 tys2 rho set1 set2))) (_ (None))))

(case pair-expr (SubsetOf lhs1 rhs1)
  (match f ((SubsetOf lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (SetIntersection lhs1 rhs1)
  (match f ((SetIntersection lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (SetUnion lhs1 rhs1)
  (match f ((SetUnion lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (SetDifference lhs1 rhs1)
  (match f ((SetDifference lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FiniteBag elems1 base1)
  (match f ((FiniteBag elems2 base2) (join-pairs (pair-entries tys1 tys2 rho elems1 elems2) (pair-type tys1 tys2 rho base1 base2))) (_ (None))))

(case pair-expr (BagAdd bag1 elem1)
  (match f ((BagAdd bag2 elem2) (join-pairs (pair-expr tys1 tys2 rho bag1 bag2) (pair-expr tys1 tys2 rho elem1 elem2))) (_ (None))))

(case pair-expr (MultiplicityInBag elem1 bag1)
  (match f ((MultiplicityInBag elem2 bag2) (join-pairs (pair-expr tys1 tys2 rho elem1 elem2) (pair-expr tys1 tys2 rho bag1 bag2))) (_ (None))))

(case pair-expr (BagIntersection lhs1 rhs1)
  (match f ((BagIntersection lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BagUnion lhs1 rhs1)
  (match f ((BagUnion lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (BagDifference lhs1 rhs1)
  (match f ((BagDifference lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FiniteMap pairs1 default1 keys1 values1)
  (match f ((FiniteMap pairs2 default2 keys2 values2) (join-pairs (pair-entries tys1 tys2 rho pairs1 pairs2) (join-pairs (pair-expr tys1 tys2 rho default1 default2) (join-pairs (pair-type tys1 tys2 rho keys1 keys2) (pair-type tys1 tys2 rho values1 values2))))) (_ (None))))

(case pair-expr (MapApply map1 key1)
  (match f ((MapApply map2 key2) (join-pairs (pair-expr tys1 tys2 rho map1 map2) (pair-expr tys1 tys2 rho key1 key2))) (_ (None))))

(case pair-expr (MapUpdated map1 key1 value1)
  (match f ((MapUpdated map2 key2 value2) (join-pairs (pair-expr tys1 tys2 rho map1 map2) (join-pairs (pair-expr tys1 tys2 rho key1 key2) (pair-expr tys1 tys2 rho value1 value2)))) (_ (None))))

(case pair-expr (MapMerge mask1 map11 map21)
  (match f ((MapMerge mask2 map12 map22) (join-pairs (pair-expr tys1 tys2 rho mask1 mask2) (join-pairs (pair-expr tys1 tys2 rho map11 map12) (pair-expr tys1 tys2 rho map21 map22)))) (_ (None))))

(case pair-expr (PropAnd exprs1)
  (match f ((PropAnd exprs2) (pair-exprs tys1 tys2 rho exprs1 exprs2)) (_ (None))))

(case pair-expr (PropOr exprs1)
  (match f ((PropOr exprs2) (pair-exprs tys1 tys2 rho exprs1 exprs2)) (_ (None))))

(case pair-expr (PropImplies lhs1 rhs1)
  (match f ((PropImplies lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (PropNot expr1)
  (match f ((PropNot expr2) (pair-expr tys1 tys2 rho expr1 expr2)) (_ (None))))

(case pair-expr (PropEquals lhs1 rhs1)
  (match f ((PropEquals lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (PropIf cond1 thenn1 elze1)
  (match f ((PropIf cond2 thenn2 elze2) (join-pairs (pair-expr tys1 tys2 rho cond1 cond2) (join-pairs (pair-expr tys1 tys2 rho thenn1 thenn2) (pair-expr tys1 tys2 rho elze1 elze2)))) (_ (None))))

(case pair-expr (PropAssume pred1 body1)
  (match f ((PropAssume pred2 body2) (join-pairs (pair-expr tys1 tys2 rho pred1 pred2) (pair-expr tys1 tys2 rho body1 body2))) (_ (None))))

(case pair-shape (IntegerType)
  (match u ((IntegerType) (Some (Nil))) (_ (None))))

(case pair-shape (BooleanType)
  (match u ((BooleanType) (Some (Nil))) (_ (None))))

(case pair-shape (UnitType)
  (match u ((UnitType) (Some (Nil))) (_ (None))))

(case pair-shape (CharType)
  (match u ((CharType) (Some (Nil))) (_ (None))))

(case pair-shape (RealType)
  (match u ((RealType) (Some (Nil))) (_ (None))))

(case pair-shape (StringType)
  (match u ((StringType) (Some (Nil))) (_ (None))))

(case pair-shape (BVType signed1 width1)
  (match u ((BVType signed2 width2) (join-pairs (pairs-if (= signed1 signed2)) (pairs-if (= width1 width2)))) (_ (None))))

(case pair-shape (FPType exponent1 significand1)
  (match u ((FPType exponent2 significand2) (join-pairs (pairs-if (= exponent1 exponent2)) (pairs-if (= significand1 significand2)))) (_ (None))))

(case pair-shape (RoundingModeType)
  (match u ((RoundingModeType) (Some (Nil))) (_ (None))))

(case pair-shape (TypeParameter id1)
  (match u
    ((TypeParameter id2)
      (pairs-if (= id1 id2)))
    (_ (None))))

(case pair-shape (TupleType elems1)
  (match u ((TupleType elems2) (pair-types tys1 tys2 rho elems1 elems2)) (_ (None))))

(case pair-shape (SetType elem1)
  (match u ((SetType elem2) (pair-type tys1 tys2 rho elem1 elem2)) (_ (None))))

(case pair-shape (BagType elem1)
  (match u ((BagType elem2) (pair-type tys1 tys2 rho elem1 elem2)) (_ (None))))

(case pair-shape (MapType from1 to1)
  (match u ((MapType from2 to2) (join-pairs (pair-type tys1 tys2 rho from1 from2) (pair-type tys1 tys2 rho to1 to2))) (_ (None))))

(case pair-shape (FunctionType from1 to1)
  (match u ((FunctionType from2 to2) (join-pairs (pair-types tys1 tys2 rho from1 from2) (pair-type tys1 tys2 rho to1 to2))) (_ (None))))

(case pair-shape (ADTType sort1 args1)
  (match u ((ADTType sort2 args2) (join-pairs (pairs-if (= sort1 sort2)) (pair-types tys1 tys2 rho args1 args2))) (_ (None))))

(case pair-shape (RefinementType id1 base1 prop1)
  (match u ((RefinementType id2 base2 prop2) (join-pairs (pair-type tys1 tys2 rho base1 base2) (pair-expr tys1 tys2 (Cons (IdPair id1 id2) rho) prop1 prop2))) (_ (None))))

(case pair-shape (PropType)
  (match u ((PropType) (Some (Nil))) (_ (None))))

(case pair-shape (PiType params1 to1)
  (match u ((PiType params2 to2) (join-pairs (pair-params tys1 tys2 rho params1 params2) (pair-type tys1 tys2 (bind-pairs params1 params2 rho) to1 to2))) (_ (None))))

(case pair-shape (SigmaType params1 to1)
  (match u ((SigmaType params2 to2) (join-pairs (pair-params tys1 tys2 rho params1 params2) (pair-type tys1 tys2 (bind-pairs-seq params1 params2 rho) to1 to2))) (_ (None))))
```

Two values are equivalent when they are the same up to the closures and the
propositions in them, and two closures are, when their lambdas match and the
variables that their bodies pair have equivalent values in their
environments, or are bound in neither: reading an unbound variable is stuck,
whatever its name. Two propositions are
equivalent in the same way, when their terms match. The variables that a body doesn't use don't matter.
Their types are compared up to the instantiation of their type parameters, each in the type
environment of its side, so that a closure and its instances are equivalent. The types of the elements of sets, bags and
maps are compared without their refinements, which neither equality nor the types of values
read.

```inox-sem
(define (equiv-value (v Value) (w Value)) Bool
  :cases v)

(case equiv-value (IntV _) (= v w))
(case equiv-value (BoolV _) (= v w))
(case equiv-value (UnitV) (= v w))
(case equiv-value (CharV _) (= v w))
(case equiv-value (RealV _ _) (= v w))
(case equiv-value (StringV _) (= v w))
(case equiv-value (BVV _ _ _) (= v w))
(case equiv-value (FPV _ _ _) (= v w))
(case equiv-value (RoundingModeV _) (= v w))
(case equiv-value (GenericV _ _) (= v w))

(case equiv-value (TupleV vs) (match w ((TupleV ws) (equiv-values vs ws)) (_ false)))

(case equiv-value (ClosureV ps b env)
  (match env
    ((Env tys vars)
      (match w
        ((ClosureV qs c (Env tys2 vars2))
          (match (join-pairs (pair-params tys tys2 (Nil) ps qs) (pair-expr tys tys2 (bind-pairs ps qs (Nil)) b c))
            ((Some pairs) (equiv-captures pairs vars vars2))
            ((None) false)))
        (_ false)))))

(case equiv-value (PropV t env)
  (match env
    ((Env tys vars)
      (match w
        ((PropV u (Env tys2 vars2))
          (match (pair-expr tys tys2 (Nil) t u)
            ((Some pairs) (equiv-captures pairs vars vars2))
            ((None) false)))
        (_ false)))))

(case equiv-value (SetV t xs) (match w ((SetV u ys) (and (= (erase t) (erase u)) (equiv-values xs ys))) (_ false)))

(case equiv-value (BagV t xs) (match w ((BagV u ys) (and (= (erase t) (erase u)) (equiv-bag xs ys))) (_ false)))

(case equiv-value (MapV k t xs d)
  (match w
    ((MapV k2 t2 ys e) (and (and (= (erase k) (erase k2)) (= (erase t) (erase t2))) (and (equiv-map xs ys) (equiv-value d e))))
    (_ false)))

(case equiv-value (ADTV c tps vs)
  (match w
    ((ADTV c2 tps2 ws) (and (and (= c c2) (= tps tps2)) (equiv-values vs ws)))
    (_ false)))

(define (equiv-values (vs (List Value)) (ws (List Value))) Bool
  (match vs
    ((Nil) (match ws ((Nil) true) (_ false)))
    ((Cons v vs2) (match ws ((Cons w ws2) (and (equiv-value v w) (equiv-values vs2 ws2))) (_ false)))))

(define (equiv-bag (xs (List BagEntry)) (ys (List BagEntry))) Bool
  (match xs
    ((Nil) (match ys ((Nil) true) (_ false)))
    ((Cons (BagEntry v n) xs2)
      (match ys
        ((Cons (BagEntry w m) ys2) (and (and (= n m) (equiv-value v w)) (equiv-bag xs2 ys2)))
        (_ false)))))

(define (equiv-map (xs (List MapEntry)) (ys (List MapEntry))) Bool
  (match xs
    ((Nil) (match ys ((Nil) true) (_ false)))
    ((Cons (MapEntry k v) xs2)
      (match ys
        ((Cons (MapEntry l w) ys2) (and (and (equiv-value k l) (equiv-value v w)) (equiv-map xs2 ys2)))
        (_ false)))))

(define (equiv-captures (pairs (List IdPair)) (vars1 (List Binding)) (vars2 (List Binding))) Bool
  (match pairs
    ((Nil) true)
    ((Cons (IdPair x y) rest) (and (equiv-lookup x vars1 y vars2) (equiv-captures rest vars1 vars2)))))

(define (equiv-lookup (x Id) (vars1 (List Binding)) (y Id) (vars2 (List Binding))) Bool
  (match vars1
    ((Nil) (unbound y vars2))
    ((Cons (Binding z v) rest) (if (= x z) (equiv-found v y vars2) (equiv-lookup x rest y vars2)))))

(define (equiv-found (v Value) (y Id) (vars2 (List Binding))) Bool
  (match vars2
    ((Nil) false)
    ((Cons (Binding z w) rest) (if (= y z) (equiv-value v w) (equiv-found v y rest)))))

(define (unbound (y Id) (vars (List Binding))) Bool
  (match vars
    ((Nil) true)
    ((Cons (Binding z _) rest) (and (not (= y z)) (unbound y rest)))))
```

The functions that an oracle gives (see the end of this file) are assumed to
give the same answers on equivalent values, besides satisfying their
definitions: each condition below holds of all its arguments. They are about
the functions that evaluation calls. An oracle that satisfies the definitions
satisfies them where the definitions have one solution, as these never tell
equivalent values apart; where they have several, as for a refinement that
quantifies over itself, they keep those that don't either. Guarded evaluation
asks whether the assumptions of propositions hold, so one of them is about
these questions; it asks nothing of the types, so none of them is about types. The closures that the users of the
semantics admit as values of function types are also admitted alike when they
are equivalent.

```inox-sem
(define (equiv-result (r (Result Value)) (s (Result Value))) Bool
  (match r
    ((Ok v) (match s ((Ok w) (equiv-value v w)) (_ false)))
    ((Stuck) (match s ((Stuck) true) (_ false)))
    ((OutOfFuel) (match s ((OutOfFuel) true) (_ false)))))

(define (respects-value-eq (P Program) (fuel Int) (a Value) (b Value) (a2 Value) (b2 Value)) Bool
  (or (not (and (equiv-value a a2) (equiv-value b b2)))
    (= (value-eq P fuel a b) (value-eq P fuel a2 b2))))

(define (respects-set-contains (P Program) (fuel Int) (xs (List Value)) (v Value) (ys (List Value)) (w Value)) Bool
  (or (not (and (equiv-values xs ys) (equiv-value v w)))
    (= (set-contains P fuel xs v) (set-contains P fuel ys w))))

(define (respects-subset (P Program) (fuel Int) (xs (List Value)) (ys (List Value)) (xs2 (List Value)) (ys2 (List Value))) Bool
  (or (not (and (equiv-values xs xs2) (equiv-values ys ys2)))
    (= (subset P fuel xs ys) (subset P fuel xs2 ys2))))

(define (respects-bag-get (P Program) (fuel Int) (xs (List BagEntry)) (v Value) (ys (List BagEntry)) (w Value)) Bool
  (or (not (and (equiv-bag xs ys) (equiv-value v w)))
    (= (bag-get P fuel xs v) (bag-get P fuel ys w))))

(define (respects-map-get (P Program) (fuel Int) (xs (List MapEntry)) (k Value) (d Value)
    (ys (List MapEntry)) (l Value) (e Value)) Bool
  (or (not (and (equiv-map xs ys) (and (equiv-value k l) (equiv-value d e))))
    (equiv-result (map-get P fuel xs k d) (map-get P fuel ys l e))))

;; types that match up to the instantiation of their type parameters resolve to
;; the same types, up to their refinements
(define (respects-resolve (tys1 (List TypeBinding)) (t Type) (tys2 (List TypeBinding)) (u Type)) Bool
  (match (pair-type tys1 tys2 (Nil) t u)
    ((None) true)
    ((Some _) (= (erase (resolve tys1 t)) (erase (resolve tys2 u))))))

(define (respects-resolve-all (tys1 (List TypeBinding)) (ts (List Type)) (tys2 (List TypeBinding)) (us (List Type))) Bool
  (match (pair-types tys1 tys2 (Nil) ts us)
    ((None) true)
    ((Some _) (= (erase-all (resolve-all tys1 ts)) (erase-all (resolve-all tys2 us))))))

;; guarded evaluation decides the assumption of a proposition as it decides
;; the proposition that evaluating it gives
(define (respects-assumption (P Program) (env Env) (p Expr) (env2 Env) (q Expr)) Bool
  (or (not (equiv-value (PropV p env) (PropV q env2)))
    (and (= (assumption-holds P env p) (assumption-holds P env2 q))
      (= (assumption-fails P env p) (assumption-fails P env2 q)))))

;; equivalent closures are admitted alike, as nothing tells them apart
(define (respects-admits (P Program) (t Type) (v Value) (w Value)) Bool
  (or (not (equiv-value v w)) (= (admits P t v) (admits P t w))))
```

## Admissible programs

`admitted P t v` says that the closure `v` may be a value of the function type
`t` in `P`: a closure whose body type checks, and that `admits P t v` admits,
at the erasure of `t`: the closures of the programs `Q` such that `P` merged
with `Q` is admissible, for a predicate `Admissible` on programs that their
merging keeps. A closure whose body is a literal or an error needs only type
check, so that every function type has values.
The semantics declares it and leaves it to its users: whether the questions of
a program are well-founded is a matter of termination, which no check
decides, so Inox checks nothing, and the proofs assume of `Admissible` the one
property that its users establish.

The proofs assume of `admits` that equivalent closures are admitted alike
(`respects-admits`), as nothing tells them apart, and that the reads of
assumptions are well-founded in an admissible program. Inox's own proofs admit
every closure that type checks, as Inox's solver quantifies over all of them.

That the reads of assumptions are well-founded in an admissible program means
that deciding whether a proposition that an assumption assumes holds, by evaluating it, the bodies of its quantifiers on the values of their
types, and the closures that it applies, never leads back to the same
assumption, nor down an infinite chain of other ones. A program whose
evaluation diverges may well be admissible: a loop that assumes nothing reads
no assumption. From the property follows that every question about the values
of an admissible program is determined (`Oracle.Det`), the types of functions
included, so that a closure of a type of functions has a value of the result
type on every input of the parameter types where it has a value at all.

A witness of `Admissible` is the measured programs, as Stainless checks them:

- every function has a measure that decreases on each call within the
  functions that call each other, those that the evaluation of an assumed
  proposition makes included, such as that of `f(x - 1)` in the assumption of
  `f`'s postcondition at a recursive call;
- a lambda counts as a member of the functions in which it is written, and an
  application of a value of a function type in an assumed proposition as a
  call of every group whose lambdas it may be given, so that `h(x) = m(h)`,
  with `m(f) = assume(forall x: Int. f(x) > 0) 0`, must decrease;
- the sorts are strictly positive, so that a closure can't be applied to
  itself.

Its proof is by induction on the types and the measures.

Open: a second witness that admits programs that don't terminate, to show that
admissibility is not termination in disguise. Only the reads of assumptions
need be well-founded, not evaluation: candidates are measures only on the
calls that deciding an assumption makes, or programs in which no call cycle
goes through an assumption, with an application of a function value or a
quantifier over a type of functions in an assumed proposition read as a call
of every function.

The solver assumes more of a program with quotients. The semantics gives only
the part that the types of functions require (`congruent`): function values
give equal results on equal arguments. Neither the semantics nor Inox's checks
give the rest:

- the equivalence of each quotient gives a boolean on all representations, or a
  proposition that holds or fails on all of them, and is reflexive, symmetric
  and transitive, and holds of equal representations; it gives booleans where
  its body is not a proposition (a quantifier, or a call of a function whose
  body is one), and the solver then compares its values by `value-eq`, and
  propositions where it is, compared by `ext-equal`;
- a representation that is read of a value is only passed to functions, and to
  the fields of constructors, that have a law: on equivalent representations
  and equal other arguments, they give equal results, or equivalent ones for a
  representation;
- the precondition of such a function, and the invariant of such a
  constructor, hold of every member of a class or of none;
- the same goes for the bodies of the function values that `admits` accepts,
  and for those of the interpretations of uninterpreted functions, and the
  values that these function values capture satisfy the invariants of their
  sorts, which their types don't check.

A function of a value of a quotient gives equal results on equal values,
whatever members its reads give. So a function that returns the representation
that it reads isn't one that the solver takes, though the functions that call it
may give equal results: the solver says that its value on a construction `(c r)`
is `r`, which differs on constructions of the same class. Neither is one that
measures the representation.

Then each read of a representation may give any member of the class of its
value without changing the truth of a constraint. That functions give equal
results on equal arguments is not enough: a function may build two equal
values, store them in a map, and tell them apart by reading them there. Where
the conditions fail, the clauses of the unrolling may have no model while the
program has a solution. A program without quotients satisfies them.

The encoders' own quotients (bags, sets and reals) satisfy them by construction,
as `Inox/Quotient/BagQuotient.lean`, `SetQuotient.lean` and `RealQuotient.lean`
prove of the sorts and the functions that the encoders emit, and front-ends prove them of the others, as Stainless does with
the laws of its quotient classes: a law assumes the precondition of one of the
two calls that it compares, and that of the other must follow.
The theorem about certificates (`certify_sound`) has these conditions as a
hypothesis for inputs with quotients alone (`InputRead.QuotientsAssumed`), and
has none of them for the others. `Inox/Quotient/Reflexive.lean` proves that they are enough for the
truth of the constraints not to depend on the representations that are read.

```inox-sem
;; whether the closure `v` may be a value of the type of functions `t` in `P`:
;; a closure whose body type checks, and that the users of the semantics admit
;; at the erasure of `t`, unless its body is a literal or an error, which reads
;; no assumption, whatever its program
(define (admitted (P Program) (t Type) (v Value)) Bool
  (and (admissible P (lambdas P) t v)
    (match v
      ((ClosureV _ body _) (or (inert-expr body) (admits P (erase t) v)))
      (_ false))))

(define (inert-expr (e Expr)) Bool
  (match e
    ((IntegerLiteral _) true)
    ((BooleanLiteral _) true)
    ((UnitLiteral) true)
    ((Error) true)
    (_ false)))

;; the closures of the programs that, merged with `P`, are admissible, at the
;; erased type `t`
(declare (admits (P Program) (t Type) (v Value)) Bool)

;; the lambdas whose closures may be values of function types in `P` whatever their bodies:
;; those of the program and of what is asked of it, and the lambdas in them
(declare (lambdas (P Program)) (List LambdaEntry))
```

## The language of the blocks

Every backend translates each construct below, so the language stays small,
and the meaning of a generated definition should be plain from its text here.

A block holds S-expressions of four kinds:

- `(datatype Name (Ctor (field Type) ...) ...)` declares an algebraic datatype,
  and `(datatype (Name T ...) ...)` one with type parameters. Constructor and
  type names start with a capital letter.
- `(define (name (x Type) ...) Type body)` declares a function. Functions may
  call each other recursively, in any order.
- `(declare (name (x Type) ...) Type)` declares a function that the semantics
  doesn't define: a parameter, which its users give, and of which the proofs
  assume only what they state.
- `(define (name (x Type) ...) Type :cases x)` declares a function defined by
  one `(case name (Ctor y ...) body)` per constructor of the type of `x`, which
  binds the constructor's fields to `y ...`. Every constructor needs exactly
  one case, and the cases may be spread over several blocks.

A semantics that extends this one, such as that of a language that compiles to
Inox, is written in its own file, which starts with `(import "path.md")`, the
path relative to it, and may then use two more forms:

- `(extend-datatype Name (Ctor (field Type) ...) ...)` adds constructors to a
  datatype of an imported file; a function defined by `:cases` on it then
  needs a case for each of them too. `eval` on expressions, `value-eq` on
  values and `has-type`, `resolve`, `erase`, `subst-type` and `pair-type` on types
  are defined by `:cases`, so that an extension can add expressions, values and types.
- Extending `Result` adds outcomes of evaluation, which `let!` propagates as it
  does `Stuck` and `OutOfFuel`. They can't hold a value of the result's type.

Imports are read once each, before the file that imports them first, and only
by `Spec.load`. An extension only adds cases for the constructors it adds, and
changes none, so the expressions of the imported file keep their meaning.

The built-in types are `Int` (mathematical integers), `Bool`, and `Id`, the
names of variables, functions, constructors, sorts and fields, which can only
be compared for equality.

A body is a term:

- a variable, an integer numeral, `true` or `false`;
- `(Ctor t ...)`, a constructor applied to its fields, and `(f t ...)`, a call;
- `(let ((x t) ...) body)`, binding in sequence;
- `(let! ((x t) ...) body)`, where each `t` has a type `(Result T)`: if every
  `t` is `(Ok v)`, `body` with `x` bound to `v`, and otherwise the first
  `Stuck` or `OutOfFuel`, in sequence;
- `(if c t e)`;
- `(match t (pattern body) ...)`, where a pattern is `_`, a variable, `true`,
  `false`, or `(Ctor pattern ...)`, and the first matching case applies; the
  cases must cover every value;
- a built-in operation: `(+ a b)`, `(- a b)`, `(* a b)`, `(< a b)` and
  `(<= a b)` on integers; `(div a b)` and `(mod a b)`, the euclidean quotient
  and remainder for a nonzero `b`, with `0 <= (mod a b) < |b|`; `(and a b)`,
  `(or a b)` and `(not a)` on Booleans; and `(= a b)`, structural equality,
  on values of any type;
- `(forall ((x Type) ...) body)` and `(exists ((x Type) ...) body)`, where
  `body` is a Boolean term: whether it holds for all, or for some, values of
  the types.

A function whose body quantifies can't be computed. An executable backend
leaves it abstract, for an oracle to give, and the functions that call it
compute relative to that oracle. A proof checker defines it as written, unless
it is defined in terms of itself: the equality of two functions and the type
of a function evaluate their bodies, which compare and type values in turn.
Such a function is then also given by an oracle, of which the proofs assume
that it satisfies the function's definition, and the conditions that are
written as the functions named `respects-...`: that these hold of all their
arguments.

Every function is total: its definition must terminate on all its arguments,
also on those it is never called with, since a proof checker only accepts a
recursion that it sees end. The helpers on non-negative integers therefore
stop on negative ones.
