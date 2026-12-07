# The bridge to the semantics (partly proved)

The theorem of an UNSAT answer is about Inox's semantics: no values of the free
variables make the query evaluate to `(Ok true)`. The semantics is
[`semantics.md`](../../semantics.md), and its Lean form,
[`proofs/semantics/Inox/Semantics.lean`](../../semantics/Inox/Semantics.lean), is
generated from it, as its Scala form is (`inox.semantics.Codegen`): the
inductive types `Value`, `Expr`, `Ty`, `Program` and `Env` of its `inox-sem`
blocks, and total definitions `eval O P fuel env e` and
`call O P fuel f tps tenv vs`, by well-founded recursion on `fuel.toNat`. They
are relative to an oracle `O` for the functions that quantify over values, and
`O.Sound` states that it gives them as the semantics defines them. The checker
and Logos, on the other side, work on SMT-LIB terms and on `SmtValue`s. This
section says what connects them. The proved part is the first-order fragment of
integers, Booleans, reals, bit-vectors, datatypes without type parameters and
sets, against the generated evaluator (see [What is proved of it so
far](bridge-proved.md#what-is-proved-of-it-so-far)).

### The fragment

The first-order core: `Variable`, `Let`, the literals of integers, Booleans and
unit, `IfExpr`, `And`, `Or`, `Implies`, `Not`, `Equals` on values that are not
closures, `FunctionInvocation` without type arguments, `ADT` without type
arguments, `IsConstructor`, `ADTSelector`, `Assume` and `Error`, in a program
whose functions have no type parameters and whose sorts may have invariants.
Lambdas, applications, quantifiers, sets, bags, maps, strings, reals,
bit-vectors and floating point come after it. Each needs the same three pieces:
a translation, a case of the agreement theorem, and the clauses of its
templates.

### The translation

A translation `tr Γ` from the semantics to Logos, for this fragment:

- types: `IntegerType` to `Int`, `BooleanType` to `Bool`, `UnitType` and
  `ADTType s []` to the datatype of the script's encoding, by name;
- values: `IntV i` to `Numeral i`, `BoolV b` to `Boolean b`, `UnitV` and
  `ADTV c vs` to the constructor `DtCons` of `c` applied to the translations of
  `vs`;
- expressions: a variable to the constant of its symbol (`UConst x T`, with `T`
  from `Γ`), `IfExpr` to `ite`, `And` and `Or` to nested `and` and `or`,
  `Implies`, `Not` and `Equals` to `=>`, `not` and `=`, an invocation of `f` to
  the application spine of `f`'s symbol, `ADT` to the constructor's, and
  `IsConstructor` and `ADTSelector` to the tester and the selector. `Let`
  becomes a fresh symbol bound in `Γ` with its definition, as the templates
  name it. `Assume` and `Error` have no term: they show up as clauses (see
  below).

`Γ` is needed because the semantics' expressions don't carry the types of their
variables: `FunDef` has `params (List Id)` and no types. The types come from
the certificate (below). The names come from the same place: the certificate's
symbols map back to Inox identifiers (`Proofs.scala`), and the translation is
that map read backwards.

### The intended model

Given a program `P` and a solution `σ` of the query, the intended model
`M(P, σ)` is the `SmtModel` that:

- gives each free variable of the query `tr σ(x)`;
- interprets the symbol of each function `f`, on the translations of values
  `vs` of its parameter types, by `tr v` when `call O P n f [] [] vs = Ok v`
  for some fuel `n` (unique by the fuel lemma), and by an arbitrary value of
  the return type otherwise;
- interprets a function symbol of arity `k > 1` applied to fewer arguments as a
  `Fun` value whose code names the function and the arguments so far, so that
  `__smtx_model_eval_apply` reaches the call when the last one comes;
- interprets sorts, constructors, selectors and testers as Logos does.

[`Inox/Model.lean`](../Inox/Model.lean) builds this model over an arbitrary
interpretation `interp` of the functions, and proves it well formed whatever
`interp` is. The bridge instantiates `interp` with `call`. It takes one fact as
a parameter: an injection of names, types and argument lists into the nonzero
codes of `Fun` values (`Codes`). One exists (`Codes.nonempty`,
[`Inox/Codes.lean`](../Inox/Codes.lean)): `ModelId` is `ℝ`, the sorts are
countable, and a value is written injectively as a list of reals and naturals
(`ser_inj`), so there are no more partial applications than reals.

### The agreement theorem

For `e` in the fragment, well-typed in `Γ`, and `env` matching `Γ`: if
`eval O P n env e = Ok v`, then Logos evaluates `tr Γ e` in `M(P, σ)`, with the
constants of `Γ` set to `tr env`, to `tr v`.

It is proved by induction on `n` and then on `e`. The cases follow `eval`'s
equations: the connectives because `Ok` means the operands needed were `Ok`,
which is what Logos's total `and`/`or` need on the values; invocations because
`call` is `Ok` with the same fuel, so the model's interpretation is that value.

Only `Ok` results say anything. `Stuck` and `OutOfFuel` give no value, and the
translated term may then have any value in the model. This is where the rest of
the certificate comes in.

### Where `Stuck` and `OutOfFuel` show up

- **The defining equations.** `Good` asks that each function's equation
  `(= (f x1 … xn) body)` hold for all arguments. In `M(P, σ)` it holds where
  `call O P n f [] [] vs` is `Ok` for some `n`. Elsewhere the interpretation is
  arbitrary, and so the equation may fail. For a program whose functions
  terminate and never get stuck on values of their parameter types, `M(P, σ)`
  is `Good`, and the current theorems apply to it as they are, with the facts
  that remain as their hypothesis. In general, `Good` has to be relativized to
  the calls that are `Ok`. The rules of the templates only use the equation of
  a call under the blocker that guards it. A blocker holds iff evaluation
  reaches its path (`RuleKernel`), and a call reached on the way to `Ok true`
  is itself `Ok`.
- **Contracts** (`Assume`, `Error`, invariants, partial operations). These are
  `Stuck` in the semantics. In the certificate they are clauses that say the
  condition holds on the path that reaches it. In a solution, every reached
  `Assume` holds and every reached constructor satisfies its invariant, since
  otherwise evaluation would be `Stuck`, not `Ok true`. So the contract clauses
  hold in `M(P, σ)` under the blockers' intended meaning. To prove that, the
  agreement theorem's induction has to carry the blockers: each blocker is true
  in the model iff `eval` reaches the guarded subexpression with `Ok` results
  so far.
- **Decreases** (`diverges`, ranks). `OutOfFuel` for every fuel is divergence.
  The decreases clauses give each call a rank from the termination measure, and
  `diverges` stands for calls that may not terminate. Their intended meaning
  is: the rank of a call bounds the fuel its evaluation needs, and `diverges`
  is false exactly when every reached call has a rank. With it, a reached call
  of a solution is `Ok` at fuel equal to its rank. The checker needs this so
  that the relativized `Good` covers every call that the rules use.

### What the certificate has to carry

Today the sources are SMT terms, `(function (f x1 … xn) body)` and
`(expression t)`. To tie them to the semantics, the certificate needs:

- the program `P` as a value of the semantics' `Program`, printed as the
  `inox-sem` datatypes' s-expressions;
- the query as an `Expr`, with its free variables and their types;
- a typing environment for the translation: the parameter and return types of
  each function, and the field types of each constructor;
- the map between the script's symbols and the program's identifiers (the
  `Sym`s already hold it).

The checker would then check that each `(function …)` source is `tr` of the
function's body in `P`, and that each `(expression …)` is `tr` of the query.
One gap remains: the body in a source is the one the solver unfolds, after its
simplifications. Either the certificate gives the unsimplified body, or the
simplifications have to be shown to preserve `eval`. The first is simpler.

### What the proofs need from the generated Lean

The generated file already gives the form the proofs need. `eval`, `eval_list`,
`call` and `apply` are ordinary definitions, not `partial` ones, so their
equation lemmas (`eval.eq_def`) unfold them; since the recursion is
well-founded, `rfl` and `decide` don't. There is one inductive per `datatype`
and one constructor per constructor, with the names of `semantics.md`, `Id` is
`String`, and `Result` is its own inductive. The functions that quantify over
values or compare closures (`forall_result`, `closures_equal`, `value_eq`, the
typing of values) are fields of the oracle, so a theorem about `eval` assumes
`O.Sound` where it reaches them.

What is still missing:

- **Fuel monotonicity.** "More fuel never changes a result other than
  `OutOfFuel`" is the lemma the intended model needs, since it makes a call's
  value independent of the fuel that finds it. It is proved for the fragment
  (`Inox/Mono.lean`), by induction over `eval`'s cases against the generated
  definitions, and is still missing for the rest of `eval`.
