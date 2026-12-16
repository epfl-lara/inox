# What is proved of it so far

**The intended model** ([`Inox/Model.lean`](../Inox/Model.lean)). A program is a
signature: each `Def` has the constant it defines (`name`, `ty`), its `params`
and its `ret` sort. Over `interp : Def → List SmtValue → SmtValue`, a model
`M0` for the sorts and the other function values, a model `N` for the free
variables, and `cd : Codes`, `star P interp M0 cd N` interprets:

- a constant that `d` defines by `interp d []` if `d` has no parameters, and
  otherwise by the function value `funVal cd d []`, of sort
  `arrow d.params d.ret`, whose code is `cd.code d.name d.ty []`;
- the function value that codes `d` applied to `vs`, applied to `i`, by
  `funVal cd d (vs ++ [i])` while parameters remain, and by
  `interp d (vs ++ [i])` once none do (`applied`);
- everything else as `N` (the values of constants) and `M0` (function values,
  sorts) do.

Where `interp` doesn't give a canonical value of the expected sort (the
evaluation is stuck, out of fuel, or ill-typed), the model falls back to `N` or
`M0` (`typedOr`). So it is a model for any `interp`:

```lean
theorem wf_star (hwf : model_wf M0) {N : SmtModel} (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) : model_wf (star P interp M0 cd N)
```

and `star_def`, `fns_code` and `star_undef` state that it interprets the
constants and the partial applications as above, where `interp` gives a
canonical value of the expected sort.

**`Good` relativized** ([`Inox/Relative.lean`](../Inox/Relative.lean)). For a
predicate `ok` on equations and argument values (for the bridge: the calls that
are `Ok`), `GoodOn ok eqs M` asks that each equation evaluate to a Boolean for
all arguments of its parameter types, and to `true` for those that `ok`
selects. `Good` is the case `ok = fun _ _ => True` (`good_iff_goodOn`). An
unfolding `(=> g s)` of an equation holds in the `GoodOn` models when its guard
only selects calls that `ok` selects:

```lean
def GuardOk (ok : Equation → List SmtValue → Prop) (eqs : List Equation)
    (assums : List Term) (c : Term) : Prop :=
  ∀ M, GoodOn ok eqs M → Satisfies M assums →
    ∀ g s, __eo_to_smt c = SmtTerm.imp g s →
      __smtx_model_eval M g = SmtValue.Boolean true →
      ∀ e ∈ eqs, ∀ us, instB e g s us = true →
        ok e (us.map (__smtx_model_eval M))

theorem no_good_model_of_unfold_on (sound : LogosSound) (hty : LogosTyping)
    (ok : Equation → List SmtValue → Prop)
    {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldBy (GoodOn ok r.equations)
      (GuardedUnfold ok r.equations) (extend r.base r.fresh) r.facts) :
    ∀ M, GoodOn ok r.equations M → ¬ Satisfies M r.base
```

where `GuardedUnfold ok eqs assums t` is
`unfoldB eqs t = true ∧ GuardOk ok eqs assums t`, and `FactsHoldBy` asks each
fact to hold in the `GoodOn` models or to be justified so.
`no_good_model_of_unfold_on_closed` ([`Inox/Closed.lean`](../Inox/Closed.lean))
discharges `sound` and `hty`.

The guard obligation is the blocker meaning of [Where `Stuck` and `OutOfFuel`
show up](bridge.md#where-stuck-and-outoffuel-show-up): a guard that is true in the
intended model selects a call that evaluation reaches, and so one that is `Ok`.
Proving it needs the agreement theorem. The instance and verified facts of
`no_good_model_of_instances` are not relativized yet: their proofs use the
equations at the instance's arguments without a guard, so restating them needs
the same obligation at each use of an equation. The gap is large: on the
regression corpus, `no_good_model_of_unfold_on` covers the 24 unfoldings of the
1,360 facts that `no_good_model_of_instances` covers, and the other 1,336 stay
in `hfacts`.

**Fuel monotonicity** ([`Inox/Mono.lean`](../Inox/Mono.lean)), against the
generated `eval` of [`proofs/semantics`](../../semantics). `Le r r'` is
`r = OutOfFuel ∨ r' = r`. For a program whose function bodies are in `Frag`
(`ProgFrag`), and for `e` in `Frag`:

```lean
theorem eval_mono (hP : ProgFrag P) (hnm : n ≤ m) {e : Expr} (he : Frag e)
    (env : Env) : Le (eval O P n env e) (eval O P m env e)
theorem call_mono' (hP : ProgFrag P) (hnm : n ≤ m) (f tps tenv vs) :
    Le (call O P n f tps tenv vs) (call O P m f tps tenv vs)
```

with `eval_ok_mono` and `call_ok_mono` for `Ok` results. `Frag` covers
`Assume`, `Variable`, `Let`, `Lambda` (a value, so fuel-independent), `Error`,
`FunctionInvocation`, `IfExpr`, the literals of characters, bit-vectors,
integers, fractions, Booleans, strings and unit, `ADT`, `IsConstructor`,
`ADTSelector`, `Equals`, `And`, `Or`, `Implies`, `Not`, `Plus`, `Minus`,
`UMinus`, `Times`, `Division`, `Remainder`, `Modulo`, `LessThan`,
`GreaterThan`, `LessEquals` and `GreaterEquals`. It leaves out `Application`
(it calls the closure's body through `apply`), `Forall` and `UninterpretedCall`
(they go through the oracle and classical choice), the floating-point literals
and rounding modes, and the string, bit-vector and floating-point operations.

[`Inox/MonoAll.lean`](../Inox/MonoAll.lean) proves it of every expression, in
every program, where the oracle is sound (`eval_mono_all`, `call_mono_all`,
`apply_mono_all`): a quantifier's result is that of its instances at the same
fuel (`le_forall`), and the other answers of the oracle don't depend on the
fuel. So a closure applied to values has at most one result, whatever the
fuel (`apply_ok_unique`).

**The agreement theorem** ([`Inox/Bridge.lean`](../Inox/Bridge.lean)). The
translation is for integers, Booleans, reals, bit-vectors, strings, datatypes
without type parameters and sets ([`Inox/Data.lean`](../Inox/Data.lean)). `D : List Data`
gives each datatype its name, its declaration in Logos and its constructors
with their fields. `trT D` sends `IntegerType`, `BooleanType` and `RealType` to
`Int`, `Bool` and `Real`, `BVType s w` to `BitVec w`, whatever the sign `s`,
and `ADTType d []` to the datatype of `d`, `trV D` sends `IntV i` and `BoolV b`
to `Numeral i` and `Boolean b`, `RealV n d` to the real number of the fraction
`n / d`, `BVV s w x` to `Binary w x` and `ADTV c vs` to the constructor of `c`
applied to the translations of `vs`, and `tr D S Γ e` sends an expression to a
Logos term: a variable `x` of type `T` in `Γ` to `UConst (nm x) (trT D T)`, an
invocation of `f` to the application spine of `f`'s constant, `ADT`,
`IsConstructor` and `ADTSelector` to the constructor, the tester and the
selector of Logos, which are indices into the declaration, a `FractionLiteral`
to the division of its integers, as Inox prints it (`(/ (- 1) 2)`), except one
of a negative denominator, which Inox doesn't write, to the rational literal of
Logos of the same value: Logos ends its sums and products of reals with one,
`1/1` for a product (`(* x (/ 1 2))` is `(* x (* (/ 1 2) 1/1))`), which `back`
reads as the fraction of its negated numerator and denominator, so that `tr`
gives it back, and the
operators to their SMT-LIB counterparts. Those of the integers are also those
of the reals, except `/` for `Division`, and the bit-vectors have others
(`bvadd` for `Plus`, `bvudiv` or `bvsdiv` for `Division`, `bvult` or `bvslt`
for `LessThan`): `isBv`, `isSigned` and `isReal` say which an expression is of,
from its variables, its literals and the signatures. `S : List Sig` gives each
function its parameters and return type, which the semantics' `FunDef` doesn't
carry. `HasTy D S Γ e T` is the typing of the fragment: variables, the integer
and Boolean literals, `IfExpr`, `And`, `Or`, `Not`, `Implies`, `Equals`,
`Plus`, `Minus`, `Times`, `Division`, `Remainder`, `Modulo`, `UMinus`,
`LessThan`, `GreaterThan`, `LessEquals`, `GreaterEquals`, `Assume`,
`FunctionInvocation` without type arguments of a function of `S`, the literals
of the reals, with a denominator that is not zero, with `Plus`, `Minus`,
`Times`, `Division`, `UMinus` and the four comparisons on them, the literals of
the bit-vectors with `Plus`, `Minus`, `Times`, `Division`, `Remainder`,
`Modulo`, `UMinus`, `BVNot`, `BVAnd`, `BVOr`, `BVXor`, the three shifts and the
four comparisons on them, signed or not, `BVUnsignedToSigned` and
`BVSignedToUnsigned`, which translate to their operand, `BVNarrowingCast` to a
smaller width and `BVWideningCast` to a larger one, `BVToInt` of a bit-vector,
to `ubv_to_int` or `sbv_to_int` by its sign, and `IntToBV` of an integer to a
positive width, to `int_to_bv`, the literals of strings, of characters below
`196608` as Inox and Logos have them, with `StringConcat`, `StringLength` and
`SubString`, to `str.++`, `str.len` and `str.substr` of the start and the
difference of the end and the start, and `ADT`, `IsConstructor`
and `ADTSelector` of a constructor or a field of `D`. `StringType` is sent to
`Seq Char` and `StringV cs` to the sequence of the characters of `cs`; the
substring of the semantics, empty from a negative start or to an end before
the start, is the extraction of Logos (`str_extract_eq`), and a canonical
string of Logos is that of characters of the semantics (`str_inv`), so that
quantifiers range over strings too. A bit-vector of the
semantics is its unsigned integer with a sign, which says how the division, the
remainder, the modulo and the comparisons read it, and Logos defines the signed
operators of SMT-LIB from the unsigned ones by the cases of the top bits:
[`Inox/Signed.lean`](../Inox/Signed.lean) proves that they agree (`bvsdiv_eq`,
`bvsrem_eq`, `bvsmod_eq`, `bvsgt_eq`, `bvsge_eq`). The two signs have one sort.
[`Inox/Bits.lean`](../Inox/Bits.lean) proves the agreement of the bitwise
operators, which the semantics defines by recursion on the bits and Logos by
those of `BitVec` (`bvand_eq`, `bvor_eq`, `bvxor_eq`), of the shifts, where the
semantics cuts the amount at the width and the arithmetic one of Logos is by
the cases of the top bit (`bvshl_eq`, `bvlshr_eq`, `bvashr_eq`), and of the
casts, which Inox prints as `extract`, `sign_extend` and `zero_extend`
(`extract_eq`, `sign_extend_eq`, `zero_extend_eq`). The integer of a signed
bit-vector is its two's complement, as `sbv_to_int` has it (`uts_eq`), and the
bit-vector of an integer is the integer modulo `2 ^ w`, as `int_to_bv` has it.
`back` reads `ubv_to_int`, `sbv_to_int` and `int_to_bv` back as `BVToInt`, the
`BVToInt` of the signed view, and the unsigned `IntToBV`, and the string
operations back as theirs, `str.substr` where its length is the difference of
an end and its start. The reals of the semantics are the fractions in lowest terms, and
those of Logos the real numbers: the operators agree on the fractions
(`real_eq`, `ratOf_add` and the like), and a real number that is not a fraction
is the translation of no value. `DataOk D` asks that the names of the
datatypes, of the constructors and of the fields be distinct, that the fields
have types of the fragment, and that each declaration be well-formed and the
one that Logos types its datatype with. Under it a value translates to a value
of Logos of its type (`typed_trV`), each canonical value of Logos of a type
without reals (`NoReal`), in datatypes without real fields (`RealFree D`), is
the translation of one (`typed_inv1`), and `value-eq` on two values of a type
says whether they are the same value of Logos (`value_eq_hasV`). `ProgData D P`
says that the program has the constructors and the sorts of `D`, without
invariants. For a model whose function constants agree with `call` at fuel `n`
(`CallsOk`) and whose variable constants agree with the environment (`VarsOk`):

The sets are those of a type of the fragment: `trT D` sends `SetType A` to
`Set` of the sort of `A`, and `HasTy` has `FiniteSet` of no element or of one,
`SetAdd`, `ElementOfSet`, `SubsetOf`, `SetUnion`, `SetIntersection` and
`SetDifference`, which `tr` sends to `set.empty`, `set.singleton`, the union
with a singleton, `set.member`, `set.subset`, `set.union`, `set.inter` and
`set.minus`. Inox prints a set of several elements as insertions into a set of
one or of none, which is how the certificate is read: as `SetAdd`s. A set of
the semantics is the list of its elements in the order of their insertion, with
the type of its elements, and a set of Logos is a map to the Booleans whose
entries are sorted and none of which is the default, so that two sets with the
same elements are the same value. [`Inox/Sets.lean`](../Inox/Sets.lean) builds the
set of Logos of a list by inserting its elements (`setOf`) and proves that it
is canonical, that its members are those of the list and that it depends on
them only (`setOf_lookup`, `setOf_ext`), that the operators of Logos on such
sets are those of the lists (`union_eq`, `inter_eq`, `minus_eq`, `member_eq`,
`subset_eq`), and that every canonical set of Logos is the set of the list of
its keys (`set_inv`). `trV D` sends `SetV A xs` to the set of the translations
of `xs`. Two lists with the same elements in another order are two values of
the semantics with one translation, so the translation is no longer injective:
`value-eq` on them is true, the agreement theorem is up to it, and the function
of the intended model is well defined because the calls to values with the same
translations give values with the same translation (`call_congr`: the value of
a call is that of the term of its body in a model that depends on the
translations of the arguments only, by the agreement theorem and induction on
the fuel).

The tuples are those of types of the fragment. SMT-LIB has no tuples, and Inox
declares a datatype of one constructor for each type of tuples that a query
has. A datatype of `D` is marked when it is one of these (`Data.tuple`), and
`trT D` sends `TupleType Ts` to the first marked datatype of `D` whose
constructor has fields of the sorts of `Ts` (`findTuple`, on the sorts as the
declaration has them, `tupSorts`). `trV D` sends `TupleV vs` to the constructor
of the datatype of the sorts of the translations of `vs`, applied to them: a
value doesn't carry its type, and the sorts of its components are all that the
datatype depends on. `HasTy` has `Tuple`, of a type of tuples that has a
datatype, and `TupleSelect` of an index from one, which `tr` sends to the
constructor applied to the terms of the components and to the selector of the
field of the index. Their datatype is that of the type of the expression, which
`tyE` computes from the variables, the literals and the signatures, as `isBv`
does for the operators. `DataOk D` asks that a marked datatype have one
constructor, so that each canonical value of its sort is the translation of a
tuple (`typed_inv1`), and `value-eq` on two tuples of a type compares their
components, as the equality of Logos does (`trV_tuple_eq`). The reading of the script marks the datatypes that `r.tuples` names (see
`Inox/Source.lean` below).

```lean
theorem ev (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy O P D S n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Ev O P D S n Γ e T
-- Ev: eval O P n env e = Ok v → HasV D v T ∧
--   ∀ M, model_wf M → CallsOk O P D S n M → VarsOk D Γ env M →
--     __smtx_model_eval M (tr D S Γ e) = trV D v
```

The intended model is `Model.star (defs D S) (interpOf G O P D S) M0 cd N`,
with `interpOf` giving the function of `s` on `vs.map (trV D)` the value of
`fcall G O P n s.name [] [] vs` for some fuel `n` where it is `Ok` (unique by
fuel monotonicity, and the same for the values with these translations, by
`call_congr`). `callsOk_star` shows that it satisfies `CallsOk` at every fuel.
`goodOn_star` then shows that it satisfies the defining equations (the equation
of `s` relates the spine of its constant to `tr D S s.params body`, `EqFor`) on
the arguments where the calls give values (`okCall`), and so:

```lean
theorem no_star_model (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G D S P) (hdis : Discrete D S)
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e)
    (hfacts : FactsHoldBy (GoodOn (okCall G O P D S) r.equations)
      (GuardedUnfold (okCall G O P D S) r.equations)
      (extend r.base r.fresh) r.facts)
    (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    ¬ Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd N) r.base
```

`GuardOk (okCall G O P D S)` is discharged for programs whose functions all
terminate on values of their parameter types (`guardOk_total`). For others it
stays a hypothesis, inside `hfacts`.

**The calls that evaluation goes through have values**
([`Inox/Reach.lean`](../Inox/Reach.lean)). A solution doesn't need every call to
give a value, only those that its evaluation goes through, and they do: a call
that is stuck or out of fuel makes the expression around it so. `reaches K c t`
decides on terms that evaluating the expression of `t` goes through the call
`c` in the models where the literals `K` have their values: `c` is `t`, or it
is reached in an operand that is evaluated. The operands of `ite`, `and`, `or`
and `=>` after the first are evaluated only when the first has the value that
selects them, which `red K` has to give.

```lean
theorem called_of_reaches (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy D S P) {n : Int} (hct : CallTy O P D S n) {Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} (h : HasTy D S Γ e T) {env : Env} {v : Value}
    (hE : EnvTy D Γ env) (he : eval O P n env e = .Ok v) {M : SmtModel}
    (hw : model_wf M) (hc : CallsOk O P D S n M) (hV : VarsOk D Γ env M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (hr : reaches K c true (tr D S Γ e) = true) : Called O P D S M c
```

`Called O P D S M c` says that `c` is a function of `S` applied to terms whose
values in `M` are those of values of its parameters' types, on which the call
is `Ok` at some fuel. `called_of_call` is the same of the body of a function
whose call is `Ok`, with the arguments of the call for its parameters.
`reaches` is `reachesW` with the terms as they are, and `reachesW` sees them
through a substitution, so that the body is compared with the terms of the
certificate without counting the calls of the arguments.

**The query has no solution** ([`Inox/NoSolution.lean`](../Inox/NoSolution.lean)).
For a program whose calls all give values (`Total O P D S`: each function of
`S`, on values of the types of its parameters, is `Ok` at some fuel, and no
real is among the parameters and the fields of the datatypes, `Discrete D S`,
so that the arguments of a model are all values of the semantics), the intended
model satisfies the defining equations for all arguments
(`good_star`), so `no_good_model_of_instances` applies to it with all that it
covers, not only the unfoldings. A solution of the query gives the model `N`:
`varsModel D M0 Γ vs` sets the constants of the free variables `Γ` to their
values `vs`, and the intended model over it satisfies each base clause that is
the translation of an expression of the query that the solution makes true
(`satisfies_star`, by `ev` and `varsOk_star`). So:

```lean
def Solution (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (Γ : List (Id × Ty)) (qs : List Expr) (vs : List Value) : Prop :=
  List.Forall₂ (HasV D) vs (Γ.map Prod.snd) ∧
    ∃ bs, bind_all (Γ.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ qs, ∃ n, ftruth G O P n (Env.Env [] bs) q = .Ok true

theorem no_solution (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G D S P) (htot : Total G O P D S)
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e)
    (hΓ : VarsFresh D S Γ) (hbase : BaseFor D S Γ qs r.base)
    (hqs : ∀ q ∈ qs, ∃ q', QTy D S Γ q q')
    (hfacts : FactsHoldExcept (Good r.equations) r.covered
      (extend r.base r.fresh) r.facts) :
    ∀ vs, ¬ Solution G O P D Γ qs vs
```

A solution makes each expression of the query hold (`ftruth`); an expression of
`QTy`, a Boolean, holds where it evaluates to `true` (`feval_of_truth_q`).

`BaseFor D S Γ qs base` says that each base clause is `tr D S Γ q` for a
Boolean expression `q` of the query, and `VarsFresh` that the free variables
have types of the fragment and are named after no function. This is the theorem
of an UNSAT answer for this fragment, up to its hypotheses: `Total`, the two
that relate the certificate to the program and the query (`hE`, `hbase`), and
`hfacts` for the facts that the check doesn't cover. A solution gives the free
variables values of the semantics, so a real variable a fraction: the theorem
says that the query has no rational solution, where the certificate shows that
it has no real one.

**The program and the query of a certificate**
([`Inox/Source.lean`](../Inox/Source.lean)). `no_solution` is about a program and
a query, and asks that the equations and the base clauses of the certificate
are their translations. `no_solution_of_check` takes them from the certificate:
`back` reads a term of Logos as an expression, `dataOf r` is the datatypes that
its terms and their sorts mention, `programOf (dataOf r) r.equations` is the
program of their constructors and of the functions that the defining equations
read as, with the signatures `sigsOf r.equations`, and `queryOf r.tuples
r.query` the expressions that the base clauses read as, over the free variables `varsOf`,
where `r.query` is the base with the assumptions that are inside the source
expressions marked, as for the bodies (see below). Logos names a constructor by
its datatype and its index, so the program has the constructors and their
fields under names made from these (`ctorName`, `fieldName`), not under those
of the script, and a sort `BitVec w` is read as the unsigned type, since
SMT-LIB has one sort for the two: a signed operator is read as the operator of
Inox on its operands turned signed (`BVUnsignedToSigned`), and `bvsdiv`,
`bvsrem` and `bvsmod` with their result turned unsigned. The datatypes that
`r.tuples` names are read as the tuples of the bridge: `dataOfDecl` marks
them, their sort is read as the type of the tuples of its fields (`tyOf`), an
application of their constructor as a `Tuple` and an application of a selector
as a `TupleSelect` (`backG`), and `infer` types the two. The names are a hint
that nothing relies on, since the reading is translated and compared: they are
the argument `tups` of `termSteps`, and `inox-solution` gives it the sorts
that the certificate's table of the solver's symbols has for types of tuples.
The function values are read from hints of the same standing (`FnHints`, the
argument `fns` of `termSteps`, whose types `fnTy` reads): `fns.apps` names the uninterpreted functions
that are dispatchers with the type of the functions that each applies, and
`fns.vars` the free variables that are function values with their types. A
call of a dispatcher is read as the `Application` of its first argument to
the others (`backG`), its signature has that argument at the type of the
functions and is marked (`freeSigH`), a variable of `fns.vars` has its type
in place of the one of its sort (`varsOf`), and `infer` types an application
by the dispatcher of the signatures for the types of its callee (`findApp`).
The equations have the hints too: a parameter that they name has its type
(`sigOf`), and a body reads the calls of the dispatchers as applications
(`bodyOf`).
The types of the fields of the datatypes, of the elements of sets and of the
keys and values of maps stay first-order (`K.isFo`), and so do the two sides
of an equality. The theorems ask of a dispatcher what the typing of the
program asks (`FreeOk`, with `AppSig`).
Nothing is proved of `back`. Instead `sourceCheck r` translates what it gives and compares the
result with the terms, types the bodies and the query (`infer`, with
`infer_sound`), and checks the names, the types and the datatypes
(`dataCheck`), which gives `DataOk`, `ProgData`, `EqFor`, `BaseFor`, `SigOk`,
`ProgTy` and `VarsFresh`:

```lean
theorem no_solution_of_check (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping)
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hsrc : sourceCheck r = true) (hplain : plainCheck r = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G (programWith (dataOf r) r.equations extra) (dataOf r)
      (sigsR r) (freeSigs r))
    (htot : Total G O (programWith (dataOf r) r.equations extra) (dataOf r)
      (sigsR r))
    (hfacts : FactsHoldExcept (Good r.equations) r.covered
      (extend r.base r.fresh) r.facts) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf (sigsR r) r.query) (queryOf r.query) vs
```

The programs of these theorems, and that of the input (`InputRead.program`), have
partial function types (`PartialFunctions` in `semantics.md`), whatever the
certificate's `(function-types ...)` says: the theorems of total function types,
the mode of `--assume-checked`, are still to be proved.

The program read is the one that the certificate states, as Logos reads it: its
names are those that Logos gives the constants, an n-ary operation is nested
with its unit (`(+ a b)` reads as `a + (b + 0)`), and a body is the one that
Inox unfolds, after its simplifications. That it is the program that Inox
answered about is what the certificate's sources state, and is not proved. A
call of a function without parameters is read as a variable, so the check
refuses a certificate that has one.

When the check of the certificate covers every fact (`r.facts.all r.covered`),
`no_solution_of_covered` has no hypothesis on the facts: what is left is
`Total` and the oracle.

On the certificates that Inox prints for two inputs of the fragment, a
recursive function over the integers and a recursive predicate with a query
that has free variables, the checker accepts and `sourceCheck` holds, and the
check covers every fact of both, so `no_solution_of_covered` applies. They are
not kept here. On the regression certificates, which are mostly about ADTs and
first-class functions, it only holds of a few that define no function.

**The query has no solution, whatever the calls**
([`Inox/Reached.lean`](../Inox/Reached.lean)). The models of a solution satisfy
the defining equation of a function only where its call gives a value
(`goodOn_calls`), so the certificate has to use the equations on such calls
only. It does, and `reachedCheck` decides it:

- an instance of a defining equation is guarded by the activation literal of
  its call, `(=> d (= (f u1 … un) body))`, as it is or once the definitions
  of the local symbols of its instance are in place (`guardedEq`);
- the literal holds only if one of its blockers does (`Step.Only`);
- under each blocker, with the literals that its definition and those of the
  constants it mentions make known, with the only blocker of each activation
  literal that they make true (`closeK`, `Paths.ones`), and the tester of the one
  constructor of a term that they don't make false where they make those of
  all the others false (`testerUnits`), evaluation goes through the call
  (`Paths.guards`): a base clause reaches it, or the body of a call that is
  already guarded, by a literal that is known, reaches it (`reachedBy`). A
  term reaches the calls of its operands that are evaluated: those of a branch
  of an `ite` whose condition is known, and those that both branches make;
- the other facts hold without the equations (`TermSteps.covered` with none),
  or are instances of a universal quantifier that the query assumes
  (`Paths.instQuery`, by the theorem of Logos on its rule `instantiate`, in
  [`Inox/Instantiate.lean`](../Inox/Instantiate.lean)), maybe implied by the
  typing of their terms, `(=> τ φ)`, as an instance of a template of Inox
  states it (`instanceOfW`), as they are or with the definitions of the local
  symbols of their instances in place (`substitutedE`, where the definitions as
  terms of Eo translate to the substituted clause), or follow from the clauses
  of the steps and the facts accepted otherwise (`entailedBy` of
  [`Inox/Entailed.lean`](../Inox/Entailed.lean)): no model of the clauses makes
  the fact false. The subterms of the clauses are numbered once, each with its
  connective and the numbers of its operands
  ([`Inox/Refute.lean`](../Inox/Refute.lean)), and the values that the
  clauses give are propagated over the numbers, each node read by the rule of
  its connective when it or an operand gets a value (`propagate`). A fact is
  given the value `false`, and it follows if a node then gets both values,
  maybe under each value of some atoms (`STree`, `closes`), or if the values
  make it true by the check of the facts that need no clause (`verifyD`). An
  atom is any other Boolean term: one that is decided on its own has its
  value (`decided`), the testers of two constructors of a term are not both
  true and a comparison has the other value than its negation (`linkVal`),
  and an atom with an `ite` is the atom of the branch that the condition
  selects (`NKind.case`). The table and the splits are computed by functions
  that nothing is proved about: the table is checked (`nodeOk`) and the
  splits are replayed. What the entailment computes from the clauses alone
  is computed once for the facts of a certificate (`EntailCache`,
  `entailCache_entailedBy`). A guarded definition of a
  Boolean is true where its guard is false (`Step.Only`), which the facts may
  use too (`guardedTrue`), which is the constant itself where its value is
  `true`, and so is the target of an `Enables` rule false where its blockers
  are, `(=> c (or b ...))`. The rules of a function that calls itself through
  a quantifier or a matcher can make a target enable one of its own blockers:
  `(=> bs m)` where `bs` is defined from a literal that `m` enables. No order
  of the steps then has each blocker before its target, so the target is
  introduced with its other blockers and the clause of that blocker is a
  fact (`ruleSteps`), which follows from the clauses above where each target
  on the way back holds only if one of its blockers does. And so may the
  disjunction of the testers of the
  constructors of a term of a datatype that a tester is applied to
  (`exhaustClauses`), and so may the clauses of the instances that are
  clauses of the steps or facts accepted otherwise, with the definitions of
  their local symbols in place (`substClauses`), and the refinements of the
  results of the calls that the definitions name, under the guards of the
  guarded definitions under which evaluation goes through them
  (`refClauses`, with the refinements `Ra` below): the typing of a variable
  of function values, `(=> start tp)`, follows from the definitions of the
  results of the typings of its applications and from these. Variables of
  the same type of function values are applied by the same function of the
  query, and the typing of each is stated of the applications of the others
  too, each under the equality of the two variables: the refinement of a
  variable is a clause at the applications of another under the blocker of
  the application, which gives that equality (`chainB`).
  The typing of a variable of function values `(=> start tp)` is checked as
  Inox defines it, without entailment (`typedFn`): a step defines `tp` under
  `start`, as a conjunction along the definitions of its constants
  (`typedChain`) of the typings of the results of the applications, each
  under the literal of its application. The typing of a result is a constant
  that a step defines under the blocker `tb` of the application
  (`typedApp`): it is true where `tb` is false (`Step.Only`), and where `tb`
  is true it is, with the definitions that `tb` guards and those without a
  guard in place, syntactically the refinement of that application of
  `refClauses` under `tb`.
  An implication `(=> g φ)` also follows where `(=> g φ')` does, `φ'` being
  `φ` with the definitions of the guarded steps that `g` guards in place
  (`guardedSubst`). A fact also follows where it does with the definitions
  without a guard of the symbols that are not Booleans in place
  (`plainSubst`, `plainSubst_sound`): a fact states the value of the
  application of a lambda as the local symbol of its body, where the clause
  of the closure states it as the body.
  The counterexample `(=> g (= c u))` of a quantifier
  that the query negates defines its symbol `c`, a fresh-symbol step, and the
  source expressions have `u` in its place (`cxDefs`), so that the constants of
  its variables are variables of the query. The certificate states the counterexample
  of each such instance (`(counterexample k …)`): the constant of a quantifier
  of one variable is that `k`, and the instance is at no constant for a
  quantifier of several (`statedCounterexample`). A clause of a counterexample
  instance is such a step only where it defines a constant that no rule and
  no earlier clause of the instance defines: the equation of a path that is
  stated with its literal on the right, `(= (and b c) p)`, or of a path that
  is its blocker, `(= start b)`, and the second case of a definition by
  cases, are facts, as they are in the other instances (`ruleSteps`). `u` has the definitions of the
  other local symbols of the counterexamples under the same guard in place
  (`closeAll`), such as that of the variable of the refinement of a parameter,
  in `(=> (> lt 0) (> x 0))` where `lt` is `x`, so that the root of the query,
  `(=> start (not c))`, follows from its source expression by `guardedSubst`.
  A source expression that this leaves with a local symbol of another guard,
  such as the typing of a counterexample of a sort, has the definitions of the
  symbols that name values in place too (`closeDefs`);
  the instance `(=> g u)` that it
  states of a quantifier that the query assumes may be used too (`cxInst`);
- no fresh symbol is a function of the program or a variable of the query
  (`apart`).

Then a guard that holds implies that its call gives a value, by induction along
the guarded calls (`inv_calls`), and so each fact holds in the models where the
calls and the variables agree (`Agrees`), which the intended model of a
solution is one of:

```lean
theorem no_solution_of_reached {G : Graph} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : LogosTyping) {certificate : Logos.Sexp}
    {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r) (hcheck : r.check = true)
    (hsrc : sourceCheck r = true) (hreached : reachedCheck r = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G (programWith (dataOf r) r.equations extra) (dataOf r)
      (sigsR r) (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf (sigsR r) r.query) (queryOf r.query) vs
```

The functions that the query and the equations call and that no equation
defines (`freeSigs`) are parameters: the query has no solution whatever they
are, bodies of their types among the functions `extra` of the program, or any
graph `G` of their types (`FreeOk`, `GraphTy`). A graph answers the calls of
the functions that it gives in `feval G`
([`Inox/FEval.lean`](../Inox/FEval.lean)), a copy of `eval` with that one change,
of which `Solution` is; it gives the same value of Logos to arguments with the
same values of Logos, and `feval` without a graph is `eval` (`feval_none`, in
[`Inox/FMono.lean`](../Inox/FMono.lean), with the fuel monotonicity of `feval`).
`no_solution_of_reached_closed` is the theorem when there is none, in the
program of the equations. The query may assume universal quantifiers of one
parameter or more, of distinct names, over integers, Booleans, bit vectors,
strings, reals, datatypes and tuples, and sets and maps of these, nested
(`QBindTy`): the fields of the datatypes that a parameter reaches and the
components of its tuples may be of all these types (`fieldTyN`, `qTopN`), but
not functions. A quantifier that must hold at every value of Logos has no reals
in its sorts (`smtNoReal`), as a real of Logos needn't be a fraction
([`Inox/Quant.lean`](../Inox/Quant.lean)). The query's translation leaves these
quantifiers out: each value of Logos of such a datatype is that of a
value of Inox (`value_of_sort_k`), so the quantifier of Logos is true where
that of Inox is (`ev_forall`, and `ev_foralls` for several parameters, whose
values are pushed in turn).

The program of a certificate may also refine the fields of its constructors,
as the input's do (`programWithR`, with a refinement `(c, f, y, p)` for the
field `f` of `c`, of type `{y | p}` of the field's type): its constructions are
those of `programWith`, which `programWithR` is without refinements
(`programWithR_nil`), and its quantifiers range over the values whose fields
satisfy their refinements. `ProgData` allows such fields, and the agreement of
a quantifier over a datatype asks for the program without them (`ProgPlain`),
in which every value of Logos of the sort is that of a value of the type.
`no_solution_of_reachedR` is the theorem in the program with refinements `Rf`,
which `reachedCheckR r Rf` decides; `no_solution_of_reached` is the one for
`Rf = []`. Where `Rf` isn't empty, the check doesn't take a quantifier that the
query assumes to hold in Logos (`isQuant`, `QHolds`): it takes its instances
at ground terms of values of the program only (`groundInstW`), constructors
applied to literals and to such terms, whose values satisfy the refinements of
their fields as a small evaluator of comparisons decides (`groundV`, `refOk`,
`peval`), whose values are of the type of the variable
(`groundV_has_type`), where the quantifier of Inox holds (`forall_at`).
`no_solution_of_reachedX` adds refinements `Rr` of the results of the free
functions (`ResultRef`: a predicate of the parameters and of the result,
where a parameter is the value of a function of no parameters), which it
assumes of the calls that give values (`RrOk`), and which `reachedCheckX r Rf
Rr` decides with them: a fact `(=> g ψ)` whose `ψ` is the predicate of a call
that evaluation goes through under `g` holds (`Paths.refined`).
`no_solution_of_reachedT` is that theorem for values of the variables of the
query of their types in the program with the refinements, and `reachedCheckT`
also takes the instances of a quantifier that the query assumes at a variable
of the query of its type, and the refinements of the fields of the variables of
datatypes of the query, and of the fields of datatypes of their fields
(`fieldClauses`, `fieldClauses_sound`): of a selector `(sel_j t)` of a term of
the base clauses or the facts, where `t` is such a variable under such
selectors (`pathOf`), whose field is an integer of a refinement `{y | p}` of
the comparisons of `peval` (`pIntKind`), the clause
`(=> (and gs (is_i t)) p[y := (sel_j t)])`, where `gs` are the testers of the
constructors along the path to `t`: the value of `t` is then of its type
(`pathOf_sound`), so is the field that the selector reads (`sel_sound`), and
the refinement holds of it, which `peval` evaluates as Logos does `p`
(`fieldRefClause_sound`). A field of a datatype refined by the call `g(y)` of
a total function of a parameter of the field's datatype and of a Boolean result
(`totalFns`), such as the function that the invariant of the field's sort is
lowered to, gives the clause `(=> (and gs (is_i t)) (g (sel_j t)))`: the
refinement holds of the field in the semantics, the call gives the same value
without the functions of the graph as with them, since the calls of total
functions go through none (`total_call`), and the model agrees with the calls
(`invRef_key`). The disjunctions of the testers of these clauses
(`exhaustClauses`) come with them. `no_solution_of_reachedA` also assumes refinements
`Ra` of the results of the calls of a function where an argument is the result
of a call of another one whose first argument is a variable of the query
(`AppRef`, `RaOk`), which `reachedCheckU` decides with them (`Paths.refinedA`).
Such a refinement may be one of the calls of whose arguments a predicate
holds: the fact is then the disjunction of the negation of that predicate of
the arguments and of the refinement (`domForm`).
It also assumes that the equations `Ls` of the applications of lambdas, read
from their dispatch functions, are those of their bodies at the lambdas, which
are variables of the query, where the dispatch function is a function of the
certificate up to the names of its parameters, which are distinct and named
after no function (`LamBody`), and `reachedCheckU` then takes the instances of
these equations at the applications that evaluation goes through under their
guards (`Paths.lamEq`). The checker reads these equations apart
from those of the functions (`lambdaSources`, `lambdaEquations`), and the
representative of a lambda is a constant that it defines (`defineGuardedR`).
`no_solution_of_reachedL` is the theorem for the lambdas that are function
values: its check also takes the instances of the equations `Lc` of the
applications of lambdas (`Paths.lamClos`), each the equation of a dispatcher
at a variable of the query and the parameters of the lambda, whose body is
typed with these parameters and the variables of the query (`lamClosB`, which
`lamsOf` filters the equations of the certificate with). The body reads the
variables of the query that it mentions as variables, which is what a lambda
captures, where the body of a function reads a constant as a call of a
function of no parameters (`Equation.locals`, `globalsOf`). It says that the
query has no solution where each of these variables has the same value of
Logos as the closure of the body of its equation in the environment of the
solution, a value of its type (`LamVal`). An application that evaluation goes
through is one of a value that the script doesn't tell apart from the closure,
so the closure has a result at the arguments, the same value of Logos
(`AppSig`), which is the value of its body (`lamClos0_sound`).
`no_solution_of_reachedLTr` trusts the facts that the check doesn't cover.
`no_solution_of_reachedTr` is that theorem where the facts that the check
doesn't cover are trusted: it assumes that they hold, given the facts before
them, in every model that agrees with the evaluation of a solution and in
which the fresh symbols are only what they define (`TrustedFacts`), which
holds where the check covers every fact (`trustedFacts_of_all`).

Nothing is assumed of the calls of the program, and `r.keeps` is not needed.
The checks hold of the two certificates above, and of the certificate of a
function that doesn't terminate on negative integers, with a query that only
calls it on 0 and 1, which `Total` leaves out. Like `sourceCheck`,
`reachedCheck` is defined over the semantics, so `inox-check` doesn't run it.

**Running the checks.** `inox-solution`, an executable of the verification
package ([`SolutionMain.lean`](../SolutionMain.lean)), runs the hypotheses of
`no_solution_of_reached` that are computed (`accept`, `r.check`, `sourceCheck`
and `reachedCheck`) on each certificate of its files. It prints `no solution`
for a certificate that they hold of: given the soundness of Logos, the query
that it reads has no solution in the program that it reads. For another it
prints which check fails: the part of `sourceCheck` that puts it outside the
fragment, or how many facts `reachedCheck` doesn't cover, by the kinds of their
rules, and with `--remaining` their clauses. It exits with 1 unless they hold
of every certificate. Where the certificate's table of the solver's symbols
has sorts for types of tuples, it reads the terms twice, with these datatypes
as tuples and without, and reports the reading with tuples where it shows more
and nothing less (`pickRead`); `--tuples` reports it whatever it shows. The
second reading also has the dispatchers and the function variables of the
table (`fnHints`): the rows of kind `application`, and the variables whose
row has a function type or that the script gives a dispatcher as its first
argument. A function type may be over the datatypes of the script, which the
rows of kind `sort` name the types of (`dataSorts`). Each dispatcher of the
hints has a signature, whether or not the query applies a function value of
its type (`appHints`): the facts may apply one that the query only passes to
another function. `no_input_solution` is of the reading without them. Where the
equations of lambdas of that reading are those of closures (`lamsOf`), the
reports are of `no_solution_of_reachedL` and say how many lambdas it takes as
the closures of their bodies.

With `--input`, the verdict on the input is `Inox.Certify.certify`
([`Inox/Certify/Check.lean`](../Inox/Certify/Check.lean)), which makes every
choice of the readings of the script and of the input, of the link and of the
theorem that the reports above make, and holds only where a theorem that trusts
nothing applies: `Inox.Certify.certify_sound`
([`Inox/Certify/Sound.lean`](../Inox/Certify/Sound.lean)) says that the input
that `readInput` reads then has no solution, given the soundness of Logos and an
oracle of the semantics only, and `Inox.Certify.certify_sound_intended` says it for the oracle of the semantics,
`Oracle.intended`, given the soundness and typing preservation of Logos only (and
`Inox.Closed.certify_sound_closed` in [`Inox/Closed.lean`](../Inox/Closed.lean)
discharges those Logos hypotheses against the trusted CPC kernel). The
earlier `assumesNoPropOf` gate has been retired: `certify` now covers inputs
that assume a proposition (`PropAssume`), since the proof-tree truth and
joined-reading semantics guard `PropAssume` directly; `Inox.Certify.certify_sound_sem`,
`Inox.Certify.certify_sound_intended_sem`, and `Inox.Closed.certify_sound_closed_sem`
bridge directly to `DecidedSolution`. What `inox-solution` says of the theorems
that trust something is a diagnostic.

In [`Inox/Certify/Rules.lean`](../Inox/Certify/Rules.lean), `linkedWhy` and
`linkedWhy_sound` wire the intended-model rules theorems directly into `certify`:
alongside `rulesICheck` (`no_input_solution_rulesI`, without refinements),
`rulesITCheck` (`no_input_solution_rulesIT`, using `coveredITExt`, which
combines `Inox.Rules.coveredIT` with `Inox.Rules.extraRulesB` for `Dispatched`,
`SameLambda`, and `Witness`, `Inox.Reached.BodyInstN.bodyInstNI` and
`Inox.Rules.CycleBlock.enablesEqB` gated by the computable `noFunSigsCheck`
bridge to `FunTyping.any`, `Inox.Rules.Complete.openJunctionB` for
`OpenJunctions` completeness assumptions, and computable
`Inox.Rules.EqualityCheck.equalityI` over `eqIdsOf` backed by
`Inox.Rules.EqLawsCheck.eqLawsCheck`) lifts the `(L.refinements R).isEmpty`
restriction and handles field, result, and application refinements as well as
typed query variables (`AdtOk` via `adtOk_of_forall₂`), while
`rulesITSetCheck` (`no_input_solution_rulesIT_sets`, using `coveredITExtSet` and
`no_agreeing_model_of_rulesITN`) additionally uses arbitrary-depth nested
refined integer sets (`setNestQs` / `SetOkN` via
`Inox.Certify.NestedSets.input_link_model_base_nest` and
`setOkN_of_input_same`). Separately inside `Inox/Certify/Rules.lean`, section
`LambdaRules` (`coveredITExtLam`, `rulesITLamCheck`, `holds_bodyLamCap_gated`) checks `Inox.Rules.LamExtract`
capture/equality sites, `Inox.Rules.BodyLam`, and
`Inox.Rules.FRespectsGraph.fRespects_noGraph`, cleanly gating `lamUnfoldB`
(which needs `AppInj` / `SQ`-preservation) and `LamSites` / `SiteVarsOk` so
the base `certify_sound` theorem remains unconditional. For arbitrary-depth
nested sets of refined integers directly via `setNAt`, `linkedWhy` and
`linkedWhy_sound` also wire `no_input_solution_setsN_linked` and
`no_input_solution_setsNNoCx_linked` (from
[`Inox/Certify/NestedSets.lean`](../Inox/Certify/NestedSets.lean)).
With `--rules`, `inox-solution` also prints how the rules of `Inox/Rules` cover
the facts of each certificate (the lines `enables`, `intended`, `sources`,
`axioms`, `reachedI`, `rulesI`, `rulesL`, `rulesIT` and `rulesLam`); the
`rulesIT` line reports coverage under `coveredITExt` with empty refinements and
typed query variables, and the `rulesLam` line reports coverage under
`coveredILam` at the sites of the lambdas of the query (`sitesOfLams0`, the
coverage of `no_agreeing_model_of_rulesLam`), where it leaves a different number
of facts than `rulesL`. These diagnostics take about as long as the verdicts,
which don't depend on them.

```sh
cd proofs/lean/verification && lake build inox-solution
.lake/build/bin/inox-solution answers.txt
```

**On the whole regression suite.** [`answers.sh`](../answers.sh)` OUT [JOBS]`
writes what Inox prints for each `smtlib3` and `tip` regression file, with a
`get-proof` after each `check-sat`, to `OUT`, with the `inox` script that
`sbt script` makes. [`measure.sh`](../measure.sh)` ANSWERS` then runs
`inox-solution --input` on them, a few files at a time, and counts the
certificates of each suite by the theorem that applies: from the certificate
without trust, a constraint that simplifies to false, a theorem on lambdas,
trusting facts, trusting the lowering, or none. `-B` lists the verdicts that
differ from an earlier run, and the other options restrict or time the run
(`measure.sh` without arguments lists them). The workflow `lean-suite.yml` does
this every night and reports the counts in its summary, without failing on
them.

The link of the input with the query (`Link`), which `no_input_solution` takes
as an argument, is that of the certificate's lowering witness where it has one
(`Link.choose`, `readLowering`): the symbols of the script that the symbols of
the input stand for, as Inox names them, resolved to the names that Logos gives
them, including those of the definitions of the encoders, which an `encoders`
block of the witness also lists by encoder (the checker reads the names of the
encoder of bags from the definition of its `get` among those that this block
gives for it, `encoderSymbols` and `namesOfGet`). The witnesses of the parameters of the quantifiers of the input are
read from the certificate too (`readWitnesses`): the source of a template gives
the quantifier that the literal of its instances means, and the `Instance` rule
of a counterexample binds the parameters of the instance's template to the
variables of the query, so that the parameters of the quantifier are matched
with them in order. The quantifier of the body of the equality function of a
sort, which the generator encodes in place of an equality, is not one of the
input: the source gives the application of the equality symbol the meaning of
the call of the function, which `Lowering.Tables.lowerSource` lowers to its
body, as the Scala checker does, and which nothing reads yet. Only the fields of function values of types with type
parameters, and the parameters of the quantifiers of a certificate whose sources
don't give them, are still found
by matching terms (`Link.found`), where a call of a function of the input is
matched as its body when the query has its body in its place (`pairsI`), and the link is checked whatever it is
(`linkCheck`), so that a wrong witness makes the theorem not apply rather than
apply wrongly. `--compare` says where the link that matching alone finds
(`Link.of`) gives another answer, and `--links` prints both. For a
certificate that the theorem doesn't apply to, `--input` prints the parts of
`linkCheck` that fail, and the first constraint whose lowering is refused, by
the shapes of the two terms.

The first build compiles the modules that the executable imports, those of
Mathlib too, which takes a quarter of an hour. Of the 72 certificates of the
corpus, the checks hold of 56. Most of the others have first-class functions,
which the fragment doesn't have: free variables of function types, lambdas,
and the functions that Inox lifts out of them, which have no equation. 2 have
a proof with a constant array, which Logos doesn't read.

**Assumptions.** A body with assumptions is read with them: Logos doesn't read
`(assume c b)` in a term, so the equation that the clauses instantiate is
without them (`dropAssumes`), and `equations` also reads each source with every
`(assume c b)` marked as `(ite (xor c false) b b)`, which has the value of `b`
and which no expression of the fragment translates to (`markAssumes`,
`Equation.source`). `back` reads the mark as `Assume`, so the program of the
certificate has the assumptions, and the translation of its bodies, which
leaves them out, is still the equation. Where an assumption can fail, such a
program is not `Total`, so `no_solution_of_check` and `no_solution_of_covered`
say nothing of it, and `no_solution_of_reached` is its theorem. A call whose
assumption fails is stuck, so where a call gives a value the assumptions that
its evaluation goes through hold (`assumesW`, `holds_of_assumesW`,
`assumed_of_call` in [`Inox/Reach.lean`](../Inox/Reach.lean)). `reachedCovered`
then accepts a clause `(=> g ψ)` where `ψ` is, with the arguments of the call
for the parameters, the term of an assumption that the body of a guarded call
goes through, under the literals that `g` makes known, which make the guard of
the call true (`Paths.assumed`): the precondition of a call is one. A division
by zero is stuck in the same way, and SMT-LIB leaves its value open, so Inox
states that a divisor that is not a literal is not zero, in a clause
`(=> g (not (= d 0)))` under the blocker of the branch of the division
(`(not (= d (/ 0 1)))` on the reals).
`Division` is translated to `div`, and `Remainder` and `Modulo`, which are the
same on integers, to `mod`, which `back` reads as `Modulo`. Where the divisor
is not zero the terms have the values of the expressions (`ev`), `assumesW`
also finds `(not (= d 0))` for a divisor `d` that evaluation goes through, and
`reachedCovered` accepts the clause as it does that of an assumption. The
checks hold of the certificates of a recursive function with a precondition,
with a query that calls it within the precondition, and with one that calls it
outside, which has no solution for that reason, and of those of functions that
divide, one of them by zero on an argument of the query. An `Error` of a source
is read as the assumption that it is lowered to, `(assume false v)`, which is
stuck as it is: the program of the certificate has an `Assume` in its place,
and the clause `(=> g false)` of its branch is that of this assumption. The
checks hold of the certificates of a recursive function with an error, with a
query that stays away from it and with one that only reaches it. The query is
read in the same way: its source expressions are read once without the
assumptions inside them, for the base clauses, and once with them marked, for
`r.query`, which `sourceCheck` checks the base clauses to be the translations
of. `reachedCovered` accepts the clause of an assumption, of a divisor or of an
error that the evaluation of an expression of the query goes through
(`Paths.assumedQuery`), since a solution gives the query a value. The
conditions of the assumptions around an expression of the query and its
conjuncts hold where it is true (`condsE`, `cond_eval`), so those without
assumptions or binders that mention no fresh symbol are base clauses too
(`condTerms`, `BaseFor`), and the calls in them are reached. The checks
hold of the certificates of queries that divide by zero, that reach an error,
and that assume what doesn't hold. An assumption whose condition still has a
marker, such as the typing of a free variable of a type that is not a sort of
the session, is left out of the query. A mark doubles the body after it, so a
body with many nested assumptions is read slowly.

**The hypotheses that remain.**

- `Total`, for `no_solution` and `no_solution_of_covered`, not for
  `no_solution_of_reached`. It leaves out the functions that don't terminate
  on some arguments and those that are stuck on some, as a function with a
  precondition is where its `Assume` fails. Without it, `no_star_model` has
  `GuardOk` for the unfoldings, that a guard true in the intended model selects
  a call that is `Ok` at some fuel, and the clauses of instances and the facts
  verified directly are not relativized, so they stay in its `hfacts`.
- `LogosSound`, `LogosTyping` (discharged in `InoxClosed`), and `O.Sound`, that
  the oracle of `Forall` and `UninterpretedCall` agrees with the semantics
  (unused on the fragment but required by `call`).
- For `no_solution` and `no_star_model`, the shape of the program
  (`ProgTy G D S P`, `SigOk D S`) and that the equations and the
  base clauses of the certificate are the translations of its bodies and of the
  query (`EqFor`, `BaseFor`). `sourceCheck` decides them for the program and
  the query read from the certificate, so `no_solution_of_check` has
  `sourceCheck r = true` in their place.
- That the program and the query read from the certificate are those that Inox
  answered about.
- For `no_star_model`, `model_wf M0`, a well-formed model for the sorts and the
  other function values, `cd : Codes`, `model_wf N` and
  `N.usortDom = M0.usortDom`. `no_solution` takes none of them: a well-formed
  model exists by the theorem of Logos (`Smtm.model_wf_nonvacuous`), and an
  injection of codes by `Codes.nonempty`.
- `hfacts`: for `no_solution`, the facts that `r.covered` doesn't cover
  (contracts, assertions and the others, see above), and none when it covers
  them all (`no_solution_of_covered`); for `no_star_model`, the facts other
  than guarded unfoldings. `no_solution_of_reached` has none: `reachedCheck`
  asks that every fact be covered.

The translation stops at integers, Booleans, reals, bit-vectors, strings,
datatypes without type parameters and sets. Not translated: unit, `Let`, `Error`,
`Division`, `Remainder`, `Modulo`, type arguments, closures, `Forall` and
`UninterpretedCall`.

A certificate whose program has type parameters or `let`s is in the fragment
all the same, because the program that the theorem is about is the one read
from the terms of the certificate, where neither is left. Inox's session is
monomorphic: each instance of a sort or of a function at given type arguments
has a symbol of its own, `size!0` for `size` of lists of Booleans and `size!1`
for that of lists of integers, and the lowering of a template's source
(`Inox/Lowering.lean`) instantiates the definition at the type arguments of its
call. So the program of the theorem has one datatype for each instance of a
sort and one function for each instance of a function, none of them with type
parameters. A `let` of a source is a `let` of SMT-LIB, which Logos reads as its
body with the bound term in place of the variable, and that is the expression
that `back` reads. The checks were run on certificates made for this, of
functions over lists and pairs at one and at several instances, at nested ones,
and of functions with `let`s, around a recursive call too: the theorem holds of
all of them.

**What would make the generated Lean easier to prove things about.** The
generated `match`es on `Result` (one auxiliary matcher per site) defeat generic
lemmas about binding, so each proof splits them by hand (the `ok_split` macro);
a `Result.bind` with `@[simp]` lemmas would let `simp` do it. `value-eq`
decides with `open Classical`, so equalities of values go through `decide` on a
classical instance. The root module `Inox` is shared between `proofs/semantics`
(`Inox.Semantics`) and this package, so a file outside either package can't
import both. `call` takes a type environment that doesn't matter for functions
without type parameters, but only a lemma (`call_tenv`) shows it.

## Predicates

A function whose body reads as a proposition (a quantifier, or a connective of
propositions, `BackHints.propE`) is a predicate (`Sig.prop`). Its equation is
checked by `peqCheck`: its body is a proposition of the fragment that calls no
predicate (`PTy D S false`, decided by `pinfer`), and its result is a Boolean.
The query may call predicates: each of its expressions is of `QTy` or a
proposition of the fragment (`PTy D S true`), and each base clause is the
translation of one (`plainBaseB`, `propBaseB`). The reading puts the connectives
of propositions (`PropAnd`, `PropOr`, `PropNot`, `PropImplies`, `PropEquals`,
`PropIf`) around quantifiers and calls of the predicates that the equations
define (`BackHints.props`).

The intended model interprets a predicate as true on the arguments where its
call holds (`interpP`, `Inox/Props.lean`). Its calls agree with it
(`pcallsOk_star`): the body of a predicate is a proposition of the fragment,
whose term is true or false in the model of its parameters as the body holds or
fails (`pev`), so that two calls on arguments of the same terms hold or fail
alike. This needs the quantifiers of the bodies to range over the values of the
models, so the program has no refinements where the certificate has predicates
(`propsOk`, which `reachedCheckU` checks). The steps of the check cover nothing
from the equations of the predicates (`funEqs`), nor from the base clauses and
the expressions of the query that are propositions (`plainBase`, `plainQuery`):
their facts are trusted. The theorems of the input (`Inox/Joined`) still take a
certificate without predicates (`plainCheck`).
