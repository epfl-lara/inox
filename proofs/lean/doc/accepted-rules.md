# Which clauses of Inox the checker is proved to accept

The rules theorems say that what the checker accepts holds. This page is about the converse: for
each kind of `Rule` of `unrolling.RuleKernel`, whether a theorem says that the checker accepts the
clause that Inox builds, for terms of any types. [`coverage.md`](coverage.md) says instead which
kinds the checker has a case for.

All kinds without a template are read back: `ruleClauses_kernel`
([`Coverage/Read.lean`](../Inox/Rules/Coverage/Read.lean)) gives the clauses of a printed rule from its
arguments, but for `Outside` with bags, which the checker refuses. The theorems below are in
[`Inox/Rules/Coverage/`](../Inox/Rules/Coverage). They say that `clausesIT` or `coveredITX` accepts one
fact, under the premises in the last column. That Inox meets these premises where it applies the rule
is not proved for any kind.

| Kind | Theorem | What it assumes, or what is missing |
|---|---|---|
| `Define`, `Hypothesis`, `Root` | `freshB_define`, `freshB_defineGuarded`, `freshB_hypothesis`, `freshB_root`, `clausesIT_defineGuarded`, `clausesIT_hypothesis`, `clausesIT_define_imp`, `_imp_symm`, `_under`, `clausesIT_root_imp` ([`Steps.lean`](../Inox/Rules/Coverage/Steps.lean)) | That `ruleSteps` on the full proof emits these steps in a fresh order (`stepsFreshB`) where Inox introduces each literal once, before its uses |
| `Enables` | `freshB_enables`, `clausesIT_enables_step`, `clausesIT_derived`, `clausesIT_derived_of_mem`, `clausesIT_enables_cyclic`, `clausesIT_enables_of_blocker` ([`Steps.lean`](../Inox/Rules/Coverage/Steps.lean)) | That `ruleSteps` emits the first clause of each target as a fresh `Step.enables`, that `Derived` blockers have a plain `Define` step in `r.fresh`, and that later (`cyclic`) clauses follow a `StepChain` |
| `Outside` | `outside_sets_read`, `outsideB_int`, `_real`, `_string`, `freshB_outside`, `clausesIT_outside`, `clausesIT_outside_all` ([`Outside.lean`](../Inox/Rules/Coverage/Outside.lean)) | For sets of infinite sorts (`Int`, `Real`, `Seq Char`) that don't mention the element, given a fresh `Step.outside` in `r.fresh`. Bags are refused (`outside_bags_refused`) |
| `Congruence` | `congB_apps_of`, `congB_apps_same`, `mem_lits_of_inConj`, `verify_congEq`, `verify_imp_congEq`, `verify_imp_congEq_apps_of`, `verify_imp_congEq_apps_same` ([`Congruence.lean`](../Inox/Rules/Coverage/Congruence.lean)) | That the premises (as literals of a non-`or` antecedent) make the equality of the function/arguments known under `withUnits (lits (red K p) true ++ lits p true ++ K)`. For two quantifiers, the literals of the instances also need their definitions |
| `Decreases` | `decreases_read_none`, `decreases_read_unless`, `unconstrainedOk_iff`, `mem_unconstrained_*`, `unconstrained_sound_root`, `freshB_unconstrained_root`, `clausesIT_decreases_unless_root`, `_root_nary`, `_unconstrained`, `_unconstrained_nary`, `_uderives`, `clausesIT_decreases_left_uderives`, `clausesIT_decreases_plain_derives`, `_plain_uderives`, `_of_mem` ([`Decreases.lean`](../Inox/Rules/Coverage/Decreases.lean)) | With `unless`: that Inox emits the symbol via `unconstrained` into `r.fresh` (or derives `u` or `d` by unit propagation). Without `unless`: that `d` is derived from `b`; the order of a function that a lambda captures is not proved |
| `Holds` | `holdsClause_true`, `holdsClause_imp`, `verify_true`, `verify_imp_true`, `hornFact_holds_true`, `clausesIT_holds_true`, `clausesIT_holds_subsumed_*` ([`Holds.lean`](../Inox/Rules/Coverage/Holds.lean)) | For the literal `true`, the clause is `true`. Otherwise, that an earlier quantifier literal `p` holds under `b` (via `Derives`, `StepChain`, or `UDerives`) and subsumes `q` via an implication or equality in `clausesOfIT` or `X` |
| `Typed` | `clausesIT_typed` | A chain of steps from the blocker to the typing (`StepChain`), which the unrolling of each type has to give |
| `Unreachable` | `clausesIT_unreachable`, `_path`, `_split` | That the failure is one of an expression of the query, on a path whose conditions the blocker gives (`FailPath`). Nothing on the blocker of a call whose ground arguments fail |
| `Witness` | `clausesIT_witness` | The clause of `witClausesV` for the two functions (`GapClause`), which counterexamples of quantifiers don't have |
| `Dispatched` | `clausesIT_dispatched_step` | That the blocker of the application itself enables `rest`, and not one that it implies |
| `DispatchFailure` | `clausesIT_dispatchFailure`, `_same` | That `codeFailClauses` has the equation of the two failures (`GapClause`) |
| `SameLambda`, `LambdaEquality` | `clausesIT_of_premises`, `clausesIT_of_conclusion` | That `lamEqClauses` has the clause of the pair, and that its premises are derived. Nothing on the intensional equality of different bodies |
| `Unfold`, `Instance` of an expression | `coveredITX_role` | That the clause has one of the roles of `Role` once the meanings are in place, and that the literals decide what the role reads (`GapUnknown`, `GapSubstStable`). Not covered: refined results of uninterpreted calls, typings of fields that a `Define` unrolls |
| `Unfold` of the templates of captures, quotients and values of ground calls | none | Which clauses these templates have by role, and which of them need rules of their own |
| `Instance` of an axiom | `axiomB_of_skolem`, `_query`, `_body_defineGuarded`, `_body_define`, `_true`, `_congEq`, `coveredITX_axiom`, `queryIT_of_instQuery`, `_orFailQuery`, `_assumedQuery`, `_substitutedE`, `_foldedE`, `_plain`, `_ground`, `_var`, `coveredITX_query_*` ([`Axiom.lean`](../Inox/Rules/Coverage/Axiom.lean)) | That the axiom satisfies the `axiomB` premises (membership in `skolemsJ`, `instanceOf`, binder-free 3-step substitution, and `verify`) or the `queryIT` premises (`qNoReal`/`instanceOfW`, `groundInstW`, `varInstW`, `assumesW`, `qSafeB`). Not proved for every instance on arbitrary terms (e.g. quantifiers over reals or failing call-result instantiations) |
| `Instance` of a counterexample | `skolemB_forall1`, `freshB_skolem`, `mem_clausesOfIT_skolem`, `clausesIT_skolem`, `cxsOk_of_empty`, `_cxCheck`, `_cxVacCheck`, `cxCheck_of_all`, `cxsOk_of_free_all`, `vacSkolemB_of_not_inst`, `_of_ant`, `cxVacCheck_of_all`, `cxsOk_of_vac_all` ([`Counterexample.lean`](../Inox/Rules/Coverage/Counterexample.lean)) | That `withSkolems` places every `Step.skolem` in a fresh order for Inox's output, and that every counterexample satisfies `cxCheck` (free variable in `cxVars` + base entailment) or `cxVacCheck` (base entailment of `¬ψ` or `¬A ∨ ¬ψ`) |

End-to-end composition for `coverAll` and `coverAllLast` is proved in
[`Coverage/CoverAll.lean`](../Inox/Rules/Coverage/CoverAll.lean): `coverFrom_iff`,
`coverAll_iff`, `coverAll_of_all`, `coverAllLast_of_all`, `coverAllLast_of_parts`,
`coverAllLast_of_coverAll`, `coverAllLast_mono`, `coveredITX_of_disjunct`,
`coverAll_coveredITX`, and `coverAllLast_coveredITX` show that `coverAll` and `coverAllLast`
return `true` whenever every fact in `r.facts` is accepted by `nearOf`, `coveredITX` (or `cov`,
`mid`, `last`), `entailedQuick`, or `follows`. That Inox's emitted facts satisfy those per-fact
premises remains unproved.
