# The bridge to the semantics

The theorem of an UNSAT answer is about Inox's semantics: no values of the free variables make the
query evaluate to `(Ok true)`. The semantics is [`semantics.md`](../../semantics.md), and its Lean
form, [`proofs/semantics/Inox/Semantics.lean`](../../semantics/Inox/Semantics.lean), is generated
from it, as its Scala form is (`inox.semantics.Codegen`): the inductive types `Value`, `Expr`, `Ty`,
`Program` and `Env` of its `inox-sem` blocks, and total definitions `eval O P guarded fuel env e`
and `call O P guarded fuel f tps tenv vs`, by well-founded recursion on `fuel.toNat`. They are
relative to an oracle `O` for the functions that quantify over values, type them or compare function
values, and `O.Sound` states that it gives them as the semantics defines them. The checker and
Logos, on the other side, work on SMT-LIB terms and on `SmtValue`s. This page describes what
connects them in the first-order fragment; [the theorems of the bridge](bridge-proved.md) lists the
theorems, and [the input and the encoders](input.md) says how the whole input is related to the
query.

### The fragment

The first-order fragment has integers, Booleans, reals, bit-vectors, strings, datatypes without type
parameters, tuples, sets and maps (`HasTy`, [`Inox/Data.lean`](../Inox/Data.lean)). The link of an
input with the query relates the rest of the language, function values included, by the lowering
([lowering.md](lowering.md)).

### The translation

A translation `tr D S Γ` goes from expressions to terms of Logos:

- types: `IntegerType` to `Int`, `BooleanType` to `Bool`, `UnitType` and
  `ADTType s []` to the datatype of the script's encoding, by name;
- values: `IntV i` to `Numeral i`, `BoolV b` to `Boolean b`, `UnitV` and
  `ADTV c vs` to the constructor `DtCons` of `c` applied to the translations of
  `vs`;
- expressions: a variable to the constant of its symbol (`UConst x T`, with `T`
  from `Γ`), `IfExpr` to `ite`, `And` and `Or` to nested `and` and `or`,
  `Implies`, `Not` and `Equals` to `=>`, `not` and `=`, an invocation of `f` to
  the application spine of `f`'s symbol, `ADT` to the constructor's, and
  `IsConstructor` and `ADTSelector` to the tester and the selector.
  `Assume` and `Error` show up as clauses (see below).

`Γ` is needed because the semantics' expressions don't carry the types of their variables, and
`S` because a `FunDef` has no types of its parameters. The types and the names come from the
certificate: its symbols map back to Inox identifiers, and the translation is that map read
backwards.

### The intended model

Given a program `P` and a solution `σ` of the query, the intended model
`M(P, σ)` is the `SmtModel` that:

- gives each free variable of the query `tr σ(x)`;
- interprets the symbol of each function `f`, on the translations of values
  `vs` of its parameter types, by `tr v` when the call of `f` on `vs` is `Ok v`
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
`e` evaluates to `Ok v` in `env` at some fuel, then Logos evaluates `tr Γ e` in `M(P, σ)`, with the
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
  `call O P n f [] [] vs` is `Ok` for some fuel. Elsewhere the interpretation is
  arbitrary, and so the equation may fail. So the equations are only used on the calls that are
  `Ok`. The rules of the templates only use the equation of a call under the blocker that guards
  it. A blocker holds only where evaluation reaches its path (`RuleKernel`), and a call reached on
  the way to `Ok true` is itself `Ok`.
- **Contracts** (`Assume`, `Error`, invariants, partial operations). These are
  `Stuck` in the semantics. In the certificate they are clauses that say the
  condition holds on the path that reaches it. In a solution, every reached
  `Assume` holds and every reached constructor satisfies its invariant, since
  otherwise evaluation would be `Stuck`, not `Ok true`. So the contract clauses
  hold in `M(P, σ)` under the blockers' intended meaning. To prove that, the
  agreement theorem's induction has to carry the blockers: each blocker is true
  in the model iff `eval` reaches the guarded subexpression with `Ok` results
  so far.
- **Decreases** (`diverges`, ranks). `OutOfFuel` for every fuel is divergence. The decreases
  clauses give each call a rank from the termination measure, and `diverges` stands for calls that
  may not terminate.

### What the certificate carries

The certificate has the input of Inox (`readInput`), the sources of its templates as SMT terms,
`(function (f x1 … xn) body)` and `(expression t)`, a lowering witness that says which symbols of
the script stand for which symbols of the input, and the map between the script's symbols and
their identifiers. The checker reads the program and the query back from the sources
(`sourceCheck`) and links them with the input (`linkCheck`).

### The equations of the generated Lean

`eval`, `eval_list`, `call` and `apply` are ordinary definitions, not `partial` ones, so their
equation lemmas (`eval.eq_def`) unfold them; since the recursion is well-founded, `rfl` and
`decide` don't. There is one inductive per `datatype` and one constructor per constructor, with the
names of `semantics.md`, `Id` is `String`, and `Result` is its own inductive. The functions that
quantify over values, type them or compare them are fields of the oracle, so a theorem about `eval`
assumes `O.Sound` where it reaches them. More fuel never changes a result other than `OutOfFuel`
(`eval_mono_all`, [`Inox/MonoAll.lean`](../Inox/MonoAll.lean)).
