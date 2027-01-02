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

For the kinds without a template whose clause is a fact, `Enables` but for the first rule of each target,
`Holds`, `Typed`, `Congruence`, `Unreachable` and `Dispatched`, the premises of the last column are cases of
one premise, `Chained` ([`Chains.lean`](../Inox/Rules/Coverage/Chains.lean)): unit propagation over clauses of
`clausesOfIT`, such as those of the steps of the rules before the fact, makes a term both true and false where
the premise of the fact is true and its conclusion false. `clausesIT_of_chained` and
`clausesIT_of_chained_steps` accept every chained fact, of any kind and on terms of any type, and
`chained_of_stepChain`, `chained_typed_of_stepChain`, `chained_holds_true`, `chained_holds_subsumed_*`,
`chained_cong_true`, `chained_cong_bool_both`, `chained_unreachable_*` and `chained_dispatched_*` show that
the premises of the theorems of each kind are chains. `RuleChecker` checks `Chained` over the steps before each
fact while Inox runs; most facts of these kinds have no such chain (below).

| Kind | Theorem | What it assumes, or what is missing |
|---|---|---|
| `Define`, `Hypothesis`, `Root` | `freshB_define`, `freshB_defineGuarded`, `freshB_hypothesis`, `freshB_root`, `freshB_mono`, `stepsFreshB_{singleton,append_left,append_right,snoc,freshB_mem,isFact_false,clauses_bool,wf}`, `stepsFreshB_cons_{define,defineGuarded,hypothesis,root}`, `clausesIT_defineGuarded`, `clausesIT_hypothesis`, `clausesIT_define_imp`, `_imp_symm`, `_under`, `clausesIT_root_imp` ([`Steps.lean`](../Inox/Rules/Coverage/Steps.lean)) | Nothing of the checker: `ruleSteps_read` and `Read.fresh` ([`Introduced.lean`](../Inox/Rules/Coverage/Introduced.lean)) give each rule its step, and these are fresh in the order of `orderSteps`. Of Inox: that no two of these rules introduce the same symbol, which `RuleChecker` checks, that their clauses are Booleans, and that the symbols have an order (`InOrder`, below) |
| `Enables` | `freshB_enables`, `stepsFreshB_cons_enables`, `clausesIT_enables_step`, `_all`, `_of_root`, `_of_define`, `_of_define_symm`, `clausesIT_derived`, `clausesIT_derived_of_mem`, `_of_stepChain`, `clausesIT_define_of_stepChain`, `clausesIT_enables_cyclic`, `clausesIT_enables_of_blocker` ([`Steps.lean`](../Inox/Rules/Coverage/Steps.lean)) | The first clause of each target that doesn't follow from a definition is its step, unless another rule introduces the target, and the others are facts (`ruleSteps_read`, `Read.fresh`). What is missing is that the later (`cyclic`) clauses follow a `StepChain`; and of Inox, `InOrder` |
| `Outside` | `outside_sets_read`, `outside_empty_sets_refused`, `outside_mentions_refused` ([`Read.lean`](../Inox/Rules/Coverage/Read.lean)); `outsideB_int`, `_real`, `_string`, `outsideB_iff`, `freshB_outside`, `freshB_outside_spec`, `stepsFreshB_cons_outside`, `clausesIT_outside`, `clausesIT_outside_all`, `clausesIT_outside_of_{derives,uderives,root,stepChain,inConj}` ([`Outside.lean`](../Inox/Rules/Coverage/Outside.lean)) | For sets of infinite sorts (`Int`, `Real`, `Seq Char`) that don't mention the element, given a `Step.outside` in `r.fresh`, which `ruleSteps_read` and `Read.fresh` give. Bags are refused (`outside_bags_refused`; `Checker.lean`/`Terms.lean`/`Extend.lean` have no `bags` field) |
| `Congruence` | `congB_apps_of`, `congB_apps_same`, `mem_lits_of_inConj`, `verify_congEq`, `verify_imp_congEq`, `verify_imp_congEq_apps_of`, `verify_imp_congEq_apps_same`, `eqKnown_append_left`, `eqNeighbors_of_mem_{left,right}`, `eqNeighbors_append_left`, `eqReachAux_{refl,of_step,mono}`, `eqReach_{refl,append_left,of_chain1,of_eqKnown,of_chain2,of_chain2_right,trans_defs}`, `congB_{of_eqReach,mono,append_left,of_chain2,of_chain2_right,trans_defs,under_of_inConj_mem{,_symm}}`, `eqKnown_of_mem_consistent`, `_symm`, `congB_of_eqKnown_symm`, `mem_under_of_inConj`, `eqKnown_under_of_inConj`, `_symm`, `congB_under_of_inConj`, `_symm`, `verify_imp_congEq_of_inConj`, `_symm`, `verify_imp_congEq_of_inConj_mem`, `_symm`, `verify_imp_congEq_apps_same_of_inConj`, `_mem`, `verify_imp_congEq_apps_of_inConj`, `_mem`, `verify_imp_congEq_or`, `verify_imp_congEq_quant_eq`, `_symm`, `verify_imp_congEq_chain2`, `_right`, `verify_imp_congEq_trans_defs`, `verify_imp_congEq_quant_defs` ([`Congruence.lean`](../Inox/Rules/Coverage/Congruence.lean)); `Inox.{eqNeighbors_sound,eqReachAux_sound,eqReach_sound,congB_sound}` ([`Instances.lean`](../Inox/Instances.lean)); `clausesIT_cong_same_def`, `clausesIT_cong_quant_of_X`, `clausesIT_cong_quant_of_clause_eq`, `clausesIT_cong_bool_both_true`, `clausesIT_cong_bool_both_false`, `clausesIT_cong_trans_{of_derives,define,defineGuarded}`, `clausesIT_cong_bool_trans_{true,false}`, `clausesIT_cong_bool_of_defs_{true,false}` ([`CongruenceDefs.lean`](../Inox/Rules/Coverage/CongruenceDefs.lean)) | `Inox.congB` / `Inox.verify` (and `congEq`, `setSplit`, `verifyD`/`verifyDO`/`verifyDT`, `verifyS`) now perform live transitive equality closure (`eqReach`, with no consistency premise needed) for all sorts except `.None` and `.RegLan` (whose equality in Logos is not value equality). Assumes the premises (as literals of a non-`or` antecedent) make the equality chain known under `withUnits (lits (red K p) true ++ lits p true ++ K)` |
| `Decreases` | `decreases_read_none`, `decreases_read_unless`, `unconstrainedOk_iff`, `mem_unconstrained_*`, `unconstrained_sound_root`, `freshB_unconstrained_root`, `clausesIT_decreases_unless_root`, `_root_nary`, `_unconstrained`, `_unconstrained_nary`, `_uderives`, `_of_define_root`, `clausesIT_decreases_left_uderives`, `clausesIT_decreases_plain_{derives,derivesG,stepChain,transG,uderives,of_root,of_define_imp,of_define_imp_symm,of_defineGuarded,entailedBy,of_mem}` ([`Decreases.lean`](../Inox/Rules/Coverage/Decreases.lean)) | With `unless`: that Inox emits the symbol via `unconstrained` into `r.fresh` (or derives `u` or `d` by unit propagation or `Step.define`). Without `unless`: that `d` follows from `b` via `Derives`/`DerivesG`/`StepChain`/`UDerives`/`Step.root`/`Step.define`/`Step.defineGuarded`/`entailedBy`. The well-founded order `(< (order f) (order c))` of a function captured by a lambda holds under intensional equality (by size), not under extensional equality (where `() => f()` agrees with `f` on every input) |
| `Holds` | `holdsClause_true`, `holdsClause_imp`, `verify_true`, `verify_imp_true`, `hornFact_holds_true`, `clausesIT_holds_true`, `clausesIT_holds_subsumed_*` ([`Holds.lean`](../Inox/Rules/Coverage/Holds.lean)) | For the literal `true`, the clause is `true`. Otherwise, that an earlier quantifier literal `p` holds under `b` (via `Derives`, `StepChain`, or `UDerives`) and subsumes `q` via an implication or equality in `clausesOfIT` or `X` |
| `Typed` | `clausesIT_typed`, `Yields.projL`, `Yields.projR`, `Derives.projL`, `Derives.projR`, `Derives.trans`, `Yields.trans`, `StepChain.uderives`, `_enables_self`, `_define_self`, `_defineR_self`, `_guarded_self`, `_guardedR_self`, `_fact_self`, `_of_inConj`, `_inConj_pre`, `clausesIT_typed_of_derives`, `_trans`, `_of_root`, `_of_enables`, `_of_define`, `_of_defineR`, `_of_inConj`, `unitFact_of_false`, `unitFact_of_not_true`, `mem_propagate_of_eq_true_false`, `uDerives_foldr_and_clash`, `mkAndAll`, `eo_to_smt_mkAndAll`, `clausesIT_typed_of_eq_andAll`, `_define_true`, `_define_andAll`, `_defineGuarded_andAll`, `_define_and2`, `_defineGuarded_and2`, `_refined`, `_adt_ctor`, `_collection_step` ([`Typed.lean`](../Inox/Rules/Coverage/Typed.lean)) | A chain of steps from the blocker to the typing (`StepChain` / `Derives` / conjunctive unit propagation), which the unrolling of each type has to give |
| `Unreachable` | `refuteUnder_{of_refute,of_refuted,false,or,complete}`, `splitFact_of_{blocker,or,def}` ([`Refute.lean`](../Inox/Rules/Coverage/Refute.lean)); `clausesIT_unreachable`, `_path`, `_split`, `_of_uderives`, `_guarded_path`, `_guardedR_path`, `_def_false`, `_of_clause_not`, `_of_clause_not_X`, `_of_blocker_clash`, `_of_blocker_false`, `_of_blocker_not`, `_of_blocker_not_X`, `_of_blocker_failPath`, `_ground_call`, `_split_direct`, `refuted_orAll`, `refuted_of_or_failPaths`, `clausesIT_unreachable_split_{or,orAll,orAll_direct,orAll_failPath,def2}`, `splitFact_of_def2`, `blockerRefuted_orAll`, `clausesIT_unreachable_split_{blocker,blocker_false,blocker_or,blocker_orAll,def_blocker_or,def_blocker_orAll,def_blocker_failPath}` ([`Unreachable.lean`](../Inox/Rules/Coverage/Unreachable.lean)) | That the failure is one of an expression of the query, on a path whose conditions the blocker gives (`FailPath`), a single-chain guarded/ground-call failure, a disjunctive `Refuted`/`splitFact` failure (including case-splitting on disjunctive blockers via `refuteUnder`/`BlockerRefuted`), or a two-step definition chain |
| `Witness` | `clausesIT_witness`, `mem_witClausesV_witClauseF`, `mem_witClausesV_witClauseF_of_witFsOf`, `mem_witClausesV_appOkClause`, `gapClause_of_witFsC`, `gapClause_of_witClause`, `clausesIT_witness_of_{derives,witFsC,witFsC_derives,witFsC_stepChain,witFsOf,witClause,witClauseT_plain,witClauseT_guarded}`, `clausesIT_witness_appOk_unreachable`, `_guarded` ([`Witness.lean`](../Inox/Rules/Coverage/Witness.lean)) | Eliminates `GapClause` for `witFsC` / `witFsOf` / `appOkClause` via `Inox.Bridge.witClausesV`, and for `witClause`/`witClauseT` when supplied by `X`; non-`witFsC` quantifier counterexamples filtered out of `witClausesV` require `X` to supply the witness clause |
| `Dispatched` | `clausesIT_dispatched_step`, `_of_uderives`, `_of_clause_chain`, `_chain`, `_of_imp`, `_of_enables_trans`, `_of_define`, `_of_define_symm`, `_andL`, `_andR`, `_of_fact` ([`Dispatched.lean`](../Inox/Rules/Coverage/Dispatched.lean)) | That the blocker of the application (or an implied blocker via `UDerives` / clause chain / `enables` / `define`) enables `rest` |
| `DispatchFailure` | `DerivesG`, `YieldsG`, `saturate_completeG`, `hornFact_{of_derivesG,completeG}` ([`Horn.lean`](../Inox/Rules/Coverage/Horn.lean)); `clausesIT_dispatchFailure`, `_same`, `Yields.of_orAll_false`, `YieldsG.of_orAll`, `UDerives.of_orAll`, `mem_condClause`, `mem_codeFailClauses_lam`, `mem_codeFailClauses_called`, `guardRefuted_{false,of_derives_not,not_of_derives,of_stepChain_not,not_of_stepChain}`, `clausesIT_of_chainG`, `clausesIT_dispatchFailure_of_{orAll,subst_orAll_false,subst_orAll_false_imp,subst_orAll,subst_orAll_imp,guardedSubst,guardedSubst_selAll}`, `_of_codeFail_{orAll,direct,subst,subst_orAll_false,subst_orAll,called,called_stepChain}` ([`DispatchFailure.lean`](../Inox/Rules/Coverage/DispatchFailure.lean)) | Eliminates `GapClause` via `Inox.Certify.codeFailClauses` for direct/substituted/called cases, `or (.Boolean false) y` and arbitrary non-`false` guards refuted by `isFalseP` (`DerivesG`/`YieldsG`/`clausesIT_of_chainG`), and `guardedSubst` (`entailedBy`) |
| `SameLambda`, `LambdaEquality` | `clausesIT_of_premises`, `clausesIT_of_conclusion`, `clausesIT_of_impAll`, `clausesIT_of_lamEqClause`, `clausesIT_of_lamEqClauses`, `_no_guards`, `_rev`, `clausesIT_lamEq_refl`, `clausesIT_sameLambda_of_lamEqClauses`, `clausesIT_lambdaEquality_of_lamEqClauses` ([`LamEq.lean`](../Inox/Rules/Coverage/LamEq.lean)) | Built directly on `Inox.Rules.mem_lamEqClauses`, given derived premises. Nothing on the intensional equality of different bodies |
| `Unfold`, `Instance` of an expression | `coveredITX_role`, `clausesBaseIT_of_typedFn`, `coveredITX_typedFn`, `_of_step`, `clausesIT_adt_guarded_eq_and`, `coveredITX_adt_guarded_{eq_and,of_typedFn}`, `coveredITX_refinement_{of_clause,of_hornSubst,and}` ([`Instance.lean`](../Inox/Rules/Coverage/Instance.lean)) | That the clause has one of the roles of `Role` once the meanings are in place, and that the literals decide what the role reads (`GapUnknown`, `GapSubstStable`). `Instance.lean` covers `typedFn`, `type-adttype guarded`, and uninterpreted-call refinement clauses under `clausesIT`/`hornSubst` |
| `Unfold`, `Instance`: the clauses of the generator | `GenClause`, `GenClause.role`, `coveredITX_genClause`, `coveredITX_genEquation`, `coveredITX_genEquationUnder`, `coveredITX_genTrue`, `role_{then,else,last,reduces,failure,holds,holds_true,path,let,short,and_short,or_short}`, `Guarded`, `AndTo`, `OrTo`, `known_under_of_makes`, `known_short_of_consistent` ([`Generated.lean`](../Inox/Rules/Coverage/Generated.lean)) | That the clause, with the meanings in place, is one of the clauses that the generator makes of `if-expr`, `and`, `or`, the failures, the typings and the local definitions (`GenClause`), or an equation of a body whose call gives a value under the guard (`eqInstS`), with what the role reads of the literals of each operand of the guard: that they give the terms it reads their values (`Inox.known`, which `Consistent` and `Makes` give), `GapUnknown` and the Boolean typing. On the 509 regression certificates, 12,700 of the 17,512 clauses of instances meet it and 36 more pass the check of the sources; the other 4,776 are refused by that check too: the template of the query, bodies at calls that no start gives a value, instances of quantifiers, typings whose meaning is a step, clauses under blockers whose meaning is no step |
| `Unfold` of the templates of captures, quotients and values of ground calls | `capture_holds_*`, `capture_decreases_*` (incl. `_setSplit`, `_congEq`, `_derivesG`, `_transG`, `_of_defineGuarded`, `_entailedBy_{clausesIT,coveredITX}`), `capture_order_eq_{cong,congB,trans_defs}_coveredITX`, `quotientRead_{eq,free_typing,invariant}_*`, `quotientPair_eq_{self,red,cong,cong_apps_same,trans_defs,setSplit,clash}_coveredITX`, `quotientPair_eq_{clausesIT_*,stepChain_clausesIT}`, `quotientPair_holds_coveredITX`, `quotientPoint_{then,else}_coveredITX`, `quotientHalf_*`, `quotientTie_*`, `quotient_quant_{queryIT,axiomB}_coveredITX`, `BoolEqChain` (incl. `.derivesG_fwd`), `RedEqChain` (incl. `.trans`, `.symm`), `reachesBody_of_eq`, `valueTemplate_{eqInst,eqInst_reaches_eq,eq_*,body_role,failure,failurePath,bool_eval_chain,bool_eval_chainG}_*` (incl. `valueTemplate_eq_{chain2,chain2_right,trans_defs,cong_apps_same,red_trans}_coveredITX`, `valueTemplate_eq_derivesG_clausesIT`) ([`Templates.lean`](../Inox/Rules/Coverage/Templates.lean)) | Under `Role` / `verifyS` (`eqInstS`) / `clausesIT` premises (`GapUnknown`, `GapSubstStable`, Boolean typing, `Lits`), including live transitive `Inox.congB` (no consistency premise), `DerivesG`, `setSplit`/`clash`, `StepChain`, free typing conjunctions, mixed per-leaf `valueTemplate_eq_cases`, `reachesBody`, `quotientPoint`/`Half`/`Tie`/`quant`, and `BoolEqChain`/`RedEqChain` (with `.trans`/`.symm`) multi-step chains for all non-`RegLan` sorts. Remaining gaps: `CaptureTemplate`'s `(< (order f) (order c))` without `unless` holds only under intensional equality (not extensional equality); arbitrary multi-step `evaluator.eval` beyond `eqInstB`/`reachesBody`/`red`/`RedEqChain`/transitive `congB`/`setSplit`/`clash`/`entailedBy` |
| `Instance` of an axiom | `substIter_{boolean,imp,eq,not,and,or,ite}`, `qNoReal_*`, `exsNoReal_of_non_exists`, `axiomB_of_skolem`, `_red`, `_setSplit`, `_clash`, `_or`, `_query`, `_query_{true,congEq,red,setSplit,clash}`, `_body_defineGuarded`, `_body_defineGuarded_true`, `_body_define`, `_body_define_true`, `_true`, `_congEq`, `coveredITX_axiom`, `groundInstW_of_{groundInst,imp}`, `varInstW_of_{varInst,imp}`, `orFailInstW_of_{orFailInst,imp}`, `orFailInst_of_varInst`, `queryIT_of_instQuery`, `_orFailQuery`, `_orFailInst`, `_orFailInst_imp`, `_assumedQuery`, `_substitutedE`, `_foldedE`, `_substitutedE_orFail`, `_foldedE_orFail`, `_substitutedE_ground`, `_foldedE_ground`, `_plain`, `_plain_imp`, `_ground`, `_ground_imp`, `_var`, `_var_imp`, `instQuery_typed_mono`, `queryIT_typed_mono`, `coveredITX_query_*` ([`Axiom.lean`](../Inox/Rules/Coverage/Axiom.lean)) | That the axiom satisfies the `axiomB` premises (membership in `skolemsJ`, `instanceOf`, binder-free 3-step substitution, and `verify`) or the `queryIT` premises (`qNoReal`/`instanceOfW`, `groundInstW`, `varInstW`, `orFailInstW`, `assumesW`, `qSafeB`). `groundInstW`, `varInstW`, and `orFailQuery` do not require `qNoReal`, so quantifiers over reals and failing call-result instantiations are accepted via those branches when their premises hold; proving Inox satisfies those premises for arbitrary terms remains unproved |
| `Instance` of a counterexample | `skolemB_forall1`, `_iff`, `freshB_skolem`, `_spec`, `stepsFreshB_cons_skolem`, `mem_clausesOfIT_skolem`, `clausesIT_skolem`, `_of_derives`, `_of_stepChain`, `cxsOk_iff`, `_of_empty`, `_okSkolems`, `vacSkolemB_of_not_inst`, `_of_ant` ([`Counterexample.lean`](../Inox/Rules/Coverage/Counterexample.lean)) | `withSkolems` places every `Step.skolem` in a fresh order wherever the steps with those of the counterexamples have one (`withSkolems_fresh`, `withSkolems_mem` in [`Introduced.lean`](../Inox/Rules/Coverage/Introduced.lean)). Of Inox: that they have one, that the base clauses mention no constant of a counterexample, and that no two steps introduce the same. That a counterexample is one needs no premise: the checker runs the rules on steps that keep only those shown to be ones, and reads the others as any constants (`cxsOk_choicesOf`, [`Accepted.lean`](../Inox/Rules/Coverage/Accepted.lean)), so `cxsOk` holds of every certificate. On the regression certificates, the checker reads 35 counterexamples as ones of the query: 23 are shown to be ones, 3 more are steps, and the certificates of the other 9 are accepted without |

## Where Inox has no chain

`RuleChecker` checks `Chained` for each fact of these kinds when Inox applies its rule
(`checkChained`), over the clauses of the steps of the rules before it: those of `Define`,
`Hypothesis`, `Root`, `Outside`, `SameLambda`, the `Typed` rules of open typings and the first
`Enables` rule of each target (unit propagation as `Chain` has it, `UnitChains.scala`). It also tries
all the clauses that the rules built before, templates included, to tell a chain that the steps miss
from none. When the solver refutes, it checks the facts without a chain again, over all the steps of
the reading below (`checkChainedAtRefutation`), and `InOrder` of these steps.

### The reading of the steps

The checker (`RuleAcc.steps` in `Terms.lean`, `extendedSteps` in `RuleChecker.scala`) reads three
kinds of these rules as steps that introduce a symbol, as `Enables` does its target, and not as facts.
This changes how the checker reads the rules, not what Inox emits:

- A `Typed` rule `(=> g (= tp true))` whose `tp`, the result of a deferred typing that Inox leaves
  open, no rule defines and no step has: it defines `tp` under `g` (`RuleAcc.typed`, a
  `defineGuarded`).
- The blocker `b` of a `Dispatched` rule `(=> (not rest) (not b))` is a blocker of the last `rest` of
  the open disjunction (`lastRest`, which follows the `Define` rules that link the `rest`s), where no
  rule defines it (`RuleAcc.dispatched`). The step of that `rest` then has the clause `(=> b end)`,
  which is no clause of the certificate: `Read.clauses` allows it (`Dispatch` in `Introduced.lean`,
  with its typing), and the fact is chained by it and the definitions of the `rest`s between.
- A later blocker of an `Enables` target that doesn't depend on the target joins the step of the
  target (`RuleAcc.joined`). It depends on it if it mentions the target, or a symbol whose step or
  blockers mention it, and so on, over the steps and all the blockers of all the targets
  (`RuleAcc.deps`). With all the blockers, a cycle through a blocker that joins would be a path from
  it to its target, so the steps that join keep the order of the others. The blockers that depend on
  their target are facts (`RuleAcc.cyclic`), as the paths of a recursion are.

`ruleSteps_read` (`Introduced.lean`) is proved for this reading: any sequence of rules, of all the
kinds, gives steps of fresh constants, each introduced once, whose clauses are those of the rules or
of a `Dispatch`.

### What remains without a chain

On the unit and integration suites (`-Dinox.chains.report=<file>`), with this reading. "When applied"
is over the steps of the rules before the fact; "at refutation" over all the steps, for the facts
that a refutation needs and that had no chain when applied. Samples of each are in
`census-reading2-{unit,it}.txt` of the project files.

| Kind | Unit: no chain when applied | Unit: chained / none at refutation | Integration: no chain when applied | Integration: chained / none at refutation |
|---|---|---|---|---|
| `Typed` | 0 (all are steps) | – | 0 (all are steps) | – |
| `Dispatched` | 1207 | 534 / 0 | 20997 | 12090 / 0 |
| `Enables`, a later blocker of a target | 9035 | 8940 / 18 (with `OnlyChained`: 8946 / 0) | 13543 | 6716 / 358 (with `OnlyChained`: 6133 / 243) |
| `Congruence` | 483 | 0 / 453 | 4201 | 0 / 790 |
| `Unreachable` | 1136 | 0 / 479 | 8410 | 129 / 4245 |
| `Holds` | 0 | – | 2 | 0 / 2 |

Before (with the first reading, all suites together): `Typed` 1746 without a chain, `Dispatched`
22204, later `Enables` 23417. `InOrder` holds of the steps of the new reading at every refutation
(13551 checks on the integration suite, 1722 on the unit suite, no cycle), without those of the instances (below); with blockers that joined
by the steps alone, before their own blockers were known, 56 of them had a cycle. Both suites pass.

The later `Enables` that remain depend on their target (recursion). Their premise is
`OnlyChained r sts b c` ([`EnablesChained.lean`](../Inox/Rules/Coverage/EnablesChained.lean)), for
any target and blocker: `Chained` over the clauses of the steps and what the steps mean
(`onlyClauses`: a target that means its blockers holds only where one of the blockers of its step
does). `clausesIT_enables_of_onlyChained` accepts the fact under it, and `onlyChained_of_chained`
makes the premise of the other later blockers a case of it. A chain goes back through a recursion
by the meaning of a target with one blocker (`chain_blocker_of_only`): the matcher that an instance
of an axiom meets again has as blocker the matcher that guards the instance. It also needs the
premise of a true implication whose conclusion is false (`Chain.impT_F`, as `ugive` has it), and
the first operand of a true disjunction with `false` (`Chain.orT_false`), which the meanings have
last. `RuleChecker` adds the meanings of the targets of the new reading at refutation, but for the
starts of instances, which the checker may read as meaning that their calls give values.

With it, on the unit suite, no later `Enables` is left without a chain (8946 chained). On the
integration suite 243 are, of 6376 (the counts of a run depend on how far the solver unrolls):

- 183 of targets that start no call, mostly matchers (`m`) and the blockers of the instances of
  axioms (`s`). The smallest input is the test "quantifiers over calls that read a quotient" of
  `QuotientSuite`, with `-Dinox.chains.fail=Enables`: `(=> bs!2 m!3)`, where `bs!2` is the start of
  a call in the instance of the axiom whose blocker `s!4` has the three blockers `m!3`, `m!17` and
  `m!7`. The blocker `bs!2` is a new path to `m!3`, through `m!17` or `m!7` as well, so the fact
  doesn't follow from what the steps mean with the blockers they have: it holds where `m!3` has it
  as one more blocker, in the least fixed point of the block of `m!3` (`extend_sat_block`), which is
  how the arrangement of the steps reads it (`arrangement` adds the blockers of the facts to the
  steps of the targets that don't mean their calls). The premise there is that the block is
  monotone (`blockMonoB`). [`Coverage/BlocksMeant.lean`](../Inox/Rules/Coverage/BlocksMeant.lean)
  states what the check asks of each block (`BlocksMeant`: a step alone is fresh and means what
  the check asks, and a block of several steps is fresh together, `blockMonoB` included, and its
  `Enables` steps mean what the check asks with the block done), and proves that the check then
  accepts the steps (`intendedCheck_of_blocks`, which `intendedCheck_of_ordered` is the case of
  blocks of one step of). A block whose constants occur only positively in the blockers and right-hand sides of its steps,
  as parts of conjunctions and disjunctions, and not in its guards, is monotone, so the check accepts the steps in any order
  where each block of several is of this shape, and so it does once their loops are cut
  ([`PositiveBlocks.lean`](../Inox/Rules/Coverage/PositiveBlocks.lean), `intendedCheck_arranged_of_positive`). That the template
  generator only gives such blocks is not proved. `RuleChecker` checks `blockMonoB` on the blocks of the steps at each
  refutation, with the later blockers (`MONO` lines of the report, and `-Dinox.chains.fail=Mono`
  fails on a block without a start that isn't monotone). On the unit suite all 11 blocks have a start of a call,
  and all are monotone. On the integration suite, 7 of 41 blocks have no start; they are blocks of
  matchers and of the blockers of instances (`m`, `s`, `bs`, `b`), and all are monotone. Of the 34
  with a start, 3 aren't: twice for `b_free := ¬ b_next`, the loop above, and once for a block of
  two counterexamples of a quantifier, with a local definition whose value mentions them. Those are
  the loops that `LoopsCut` asks to go through a start.
- 60 of starts of calls. With the meanings of the starts of calls too, as where the checker reads
  a start as meaning its blockers, 189 of the 243 are left (an experiment, which `RuleChecker` can't
  do in general: which starts mean their calls is up to `semTargets`).

The 183 need no chain: the checker gives a target that doesn't mean that its calls give values each later blocker in its step
(`arrangement`), or finds that the blocker only holds where the target does. So it accepts these `Enables` rules whatever their blockers depend on
(`clausesIT_laterEnables`, [`Coverage/LaterEnables.lean`](../Inox/Rules/Coverage/LaterEnables.lean)), where the steps as it arranges them have an
intended model, for which levels suffice (below). `OnlyChained` is left for the 60 of starts of calls that mean that their calls give values.

### What premises the others need

`Unreachable`, `Holds` and `Congruence` rest on more than the steps, so no reading of the rules makes
them chained. A premise for each would have to say:

- `Unreachable`, `(=> p (not fails))`: the failure `fails` of a template that is no body of a function
  or lambda is false where `p` holds. On the integration suite Inox states 7356 of them for the
  query (and the typings of free variables), 936 for the typing constraints of `TypeTemplates`
  (`ConstraintTemplate`), 112 for counterexamples whose body has no failure literal, and 6 for calls
  whose ground arguments fail to evaluate. The premise is `FailChained sts N b fails`
  ([`UnreachableChained.lean`](../Inox/Rules/Coverage/UnreachableChained.lean)): `Chained` over the
  clauses of the steps and no-failure clauses `N` of `X`, such as `noFailClauses` of the query and
  `callNoFailClauses` and `codeNoFailClauses`, which `intendedX` has.
  `clausesIT_unreachable_of_failChained` accepts the fact under it, and the premises of
  `clausesIT_unreachable_path`, `_of_uderives`, `_of_clause_not_X` and `_of_blocker_not_X` are cases
  of it (`failChained_*`). `RuleChecker` can't check it independently: the no-failure clause that it
  could build for a template is the disjunction of the pairs that the template states as its
  `Unreachable` facts. What links them to the query is that the failure of the template, with the
  definitions of the steps, is `failO` of the expression that it encodes (`GapFailLink`), which only
  the Lean checker sees.

  Open cases: `FailChained` doesn't have the facts that only putting definitions in place in `fails`
  shows (`clausesIT_unreachable`, through `GapFailLink`), nor those refuted by cases (the `_split`
  theorems). On the certificates of the corpus (those that `CheckerSuite` writes, 73 of
  79 measured by an `inox-solution` that names the first check of `clausesBaseIT` that accepts
  each fact, the 6 others ran out of time), the Lean checker accepts 51 of the 53 `Unreachable` facts
  by unit propagation (`unitFact`) and 2 by `entailedBy`: none needs either.
- `Holds`, `(=> p q)`: `q` is the literal of a counterexample instance whose quantification an
  earlier one subsumes, and the quantification holds where `p` does. The premise is
  `HoldsCx C sts p i` ([`CongruenceCx.lean`](../Inox/Rules/Coverage/CongruenceCx.lean)): `i` is the
  literal of an instance of a counterexample among the steps (`CxSide`), unit propagation over `C`
  shows a quantifier `q'`, a part of a clause of `C`, where `p` holds, such as one that the query asserts there, and the
  equalities of the closures `σ`, and the quantifier of `i` is `q'` with `σ` in place.
  `holdsCx_holds` proves the fact in the models of `C` and of the steps. Inox states 2 `Holds` facts
  on the integration suite and none on the regression files whose certificates the corpus has.
- `Congruence`, `(=> p (= i1 i2))`: the facts without a chain equate the literals of two instances
  of counterexamples of quantifiers with the same body, `(=> g (= i (=> tp ψ)))` where `ψ` is the
  instance of `q` at its counterexample, or such a literal with `true`. Their counterexamples are
  different constants, so congruence over the definitions of the instances doesn't equate them;
  over the quantifiers, it does, since the counterexample `Step.skolem c q ψ` makes `ψ` true only
  where `q` is. The premise is `CongCx C sts p i1 i2`
  ([`CongruenceCx.lean`](../Inox/Rules/Coverage/CongruenceCx.lean)), over any two such clauses whose
  counterexamples are among the steps: unit propagation over `C` shows their guards and the
  equalities of the closures `σ` where `p` holds, and the quantifier and the typing of the second
  are those of the first with `σ` in place. `congCx_holds` proves the fact in the models of `C` and
  of the clauses of the steps (through binders, by `eval_substQ`). `cx_lit_true` is the case of
  `true`, from the premise of `Holds` for `q`. The checker decides both premises: `cxFactCheck`
  tries `congCxB` and `holdsCxB` ([`CongruenceCxCheck.lean`](../Inox/Rules/Coverage/CongruenceCxCheck.lean)),
  which find the closures by walking the two quantifiers together, and accept exactly the facts
  whose premise holds (`congCxB_iff`, `holdsCxB_iff`), at any types. On the same certificates, it accepts 19 of the
  21 `Congruence` facts by unit propagation, and the 2 others by the checks that `factsLeft` tries
  after `coveredITX` (`entailedQuick`, `follows` and the others).

Every kind but `Typed` has facts without a chain, so the check fails no test by default:
`-Dinox.chains.fail=<kinds>` (or `all`) makes it fail on the facts of those kinds that have none,
when Inox applies them, or at refutation for `Dispatched` and the later `Enables`.

`InOrder` is that the symbols of the steps have an order in which each comes after those that the other
arguments of its step mention, in whatever order Inox applies the rules: `orderSteps_fresh` proves that
the checker then finds one. The rules may define a symbol after others mention it, as for the `rest` of an
open conjunction.

Inox may break it, in one way that we know: the new operands of an open disjunction may depend on it, and
the first blocker of an `Enables` target on that target. A function `f` that has to differ from all lambdas
is compared with each new one (`b_next`). A call of `f` is dispatched to the lambda that it equals, whose
body makes further lambdas, which `f` may equal too:

```
b_free := (not b_next)                 f equals none of the lambdas
b_next := (or (and bs (= l f)) ...)    a lambda l made under bs, and those after it
bs     := (and d ...)                  l is made in the body of a lambda, applied under d
(=> (and ... w) d)                     that body is reached by a call of f under w
w      := (and b_free ...)             which tells f apart from another lambda
```

The cycle is not monotone, as `b_free` is the negation of `b_next`. But `d` starts a call, so that it means
that this call gives a value, whatever its blockers are. `LoopsCut` ([`Coverage/Loops.lean`](../Inox/Rules/Coverage/Loops.lean))
is `InOrder` without what the blockers of such targets mention, and suffices for steps of any kind:
where the steps depend on each other, `arranged` leaves out of the blockers of these targets what they say of the
constants of the loops (`cutLoops`), and has their clauses as facts. `acyclic_cutLoops` and `cutLoops_fresh`
prove that the steps then have an order, and that the checker finds it; `intendedCheck_cut`, that the check of the intended model
accepts them where it accepts what the `Enables` steps mean (`EnablesMeant`). `Read.loops_fresh` says so of the steps of the rules.
`intendedCheck_arranged_of_leveled` ([`Coverage/Levels.lean`](../Inox/Rules/Coverage/Levels.lean)) asks for less than an order, with or without the cut: that the symbols have levels
(`Leveled`), where a step mentions no symbol of a higher level than its own, and those of its own level only positively, as a Boolean (`PosStep`).
Such symbols have a least fixed point. `Leveled.of_acyclic` and `Leveled.of_loopsCut` say that `InOrder` and `LoopsCut` are cases of it. The other premises are on the shape of the steps (`StepsGiven`): each symbol is new and
introduced once, each target has blockers, and the constants of these and of the definitions are those of base clauses or of steps (`ConstsGiven`).
The checker chooses the targets that mean their calls after the cut. One whose blockers don't reach its calls any more means that one of its blockers holds,
and what the blockers said before the cut is left as facts.

**Levels from the template generator.** `inst_leveled` and `inst_leveled_unique`
([`Coverage/GeneratorBridge.lean`](../Inox/Rules/Coverage/GeneratorBridge.lean)) are about the steps of the
`Instance` rules (`RuleAcc.inst`, the steps of `ruleSteps`): the definitions `(=> g (= c rhs))` of the constants of
`RuleEnv.own`. Where the printed clauses are those of the model of the generator, these steps are `Acyclic`, so
`Leveled`. The steps that `intendedCheck` runs over are more: `termStepsOfW` adds the definitions of the local
symbols of the instances (`addDefinitions`), the plain equations `(= c meaning)` of `Checked.defined` for the
symbols of one definition that no base clause names, which aren't in `RuleEnv.own`. **The next gap**: levels for
those, that the meaning the generator stores for a symbol (`G.meaning`) mentions only symbols whose meanings it
stored before, as `Ranked` says of the guarded steps, and that together with the steps of the rules (`Enables`,
`Define` of the paths, `Typed`, `Dispatched`) they keep levels.

**The calls of the templates are reached.** `bodySites_reach`
([`Coverage/GeneratorReach.lean`](../Inox/Rules/Coverage/GeneratorReach.lean)) shows, of the model of the generator,
that each site `(b, fi)` that `bodySites` lists for a body is a call `s` of the source at the arguments that the
generator made, which evaluation reaches (`Reach L true e (plainOf s)`) under the source conditions `L` whose
generated forms define the blockers on the way from the start to `b` (`PathLits`). `reachesW_of_reach` and
`enablesSemBQ_of_reach` take such a derivation to the check of the `Enables` step, where `red` gives the
conditions of `L` their values under the literals of `b`. What the program gives the generator is `Hyp`
(calls are applications of constants, fresh symbols aren't calls, definedness conditions mention only the
calls of their operation). `reachesW_of_site`
([`Coverage/GeneratorMeanings.lean`](../Inox/Rules/Coverage/GeneratorMeanings.lean)) takes a site to `reachesW`
under literals that make its blocker hold, where the definition of each blocker on the path makes its path and
its condition hold (what `closeK` does with `(= b (and g c))`, `holds_path`), and the literals of each
generated condition give the source ones their values (`Linked`). That is so where the generator keeps the
condition as it is (`Keep`, `rec_keep`: operators and calls, negations, and the simple `ite`, conjunctions,
disjunctions and implications that `andC`, `orC` and `impliesC` rebuild as they are): `linked_pos`,
`linked_neg`, `linked_andG`, `linked_orG`. `site_red` puts these together under the literals that the check makes of the blocker (`Paths.under`,
`Paths.withNorm`): where the certificate prints the model's clauses through the view of the instance
(`PrintedAs`, `View`, [`Coverage/GeneratorPrinted.lean`](../Inox/Rules/Coverage/GeneratorPrinted.lean), which
gives the definitions of the blockers, `defs_of_printed`), `red` gives the conditions of the path their values,
and where the generator keeps the arguments of the call (`Keep`), the call that it emits is the plain source
call (`site_call_keep`), as `enablesSemBQ_of_reach` asks. It doesn't ask the literals to be coherent: where they
clash (`clashK`), the blocker can't hold and the check accepts the call for that, so `site_red` takes
`clashK K = false`, which also keeps `false` from holding (`noFalse_of_clashK`). `red_of_dec_clash`
([`Coverage/GeneratorClash.lean`](../Inox/Rules/Coverage/GeneratorClash.lean)) gives the values from that: since
`clashK` also flags a literal of a connective whose operands reduce to the values that give it the opposite
one (`connVal`, sound by `eval_connVal`), a term can't get the other value than the one that the literals
derive for it. The path may have more blockers than `closeK` takes rounds: a round follows the
definitions of all the literals that the one before made, so each definition on the path is at the end of a
walk through distinct definitions (`Walk.nodup`, `dec_of_closeK`), which the rounds cover. The blockers of the
rows are constants through the view, as the generator makes them fresh (`Blk`, `bodyRows_blk`,
`rowConst_of_blk`). The links of the conditions are asked only for those that the site is under (`WithinU`,
`Within.used`), and `site_red_kept` gives them where these are kept (`KeptConds`) and so are the groups of
operands of the conjunctions and disjunctions that the generator splits among them (`linkedIn_of_kept`); where
they aren't, the generator names them with fresh symbols (gap 7). `enablesSemBQ_of_sites`
([`Coverage/GeneratorAccept.lean`](../Inox/Rules/Coverage/GeneratorAccept.lean)) puts it into
`enablesSemBQ_of_reach`, with the activation of the call `j` known true as the path goes back to its start
(`start_mem_closeK`), and lists in one place the premises left: the view (`Homo`, fresh blockers and the start
constants, agreeing with the parameters of `j` on the conditions), the printed rows (`hrow`), the fresh
blockers, `KeptCondsNeg` and `KeptCalls`, and the site. `enablesSemBQ_of_body`
takes the rows, the fresh blockers and the site from the run of the generator on the body of the equation and
the printed template (`PrintedAs`, `defs_of_printed`, `bodyRows_blk`, `bodySites_site`), which leaves the printed
instance, `KeptCondsNeg` and `KeptCalls`. Inox prints an instance as its template with
one substitution (the parameters by the arguments, the symbols of the template by those of the instance), as in
`smtlib3/refined-calls/in-recursive-function-3`, where the path `(= b!8 (and start!1 (>= x!0 0)))` of the
template of `fun4!0` is printed `(= b!0 (and d!0 (>= 2 0)))` for the call `(fun4!0 2 2)` activated by `d!0`,
and the same for the recursive call with the arguments `(- 2 1)`: one view per instance. `enablesSemBP_of_printed`
([`Coverage/GeneratorEnables.lean`](../Inox/Rules/Coverage/GeneratorEnables.lean)) lifts it to every `Enables`
step of a target that means its calls, as the intended model check asks (`LoopCut.enablesMeant_iff`), from one
premise on the certificate, `PrintedThroughViews`: each instance is printed from its template through its view
(`PrintedInstance.Ok`), and each blocker and candidate of such a step clash or are those of a site of an instance
printed before the step, activated by a call that the steps before activate; with `KeptConds` and `KeptCalls` of
the bodies. The other premise is that the view is the substitution of the parameters on the subterms of the
body: reaching a site consults only conditions of the body (`Reach.sub`). An earlier form asked it of every
literal list under which the site is reached, which no view can meet, since `Reach` holds for any list that
contains the literals it consults.

The checker doesn't read the rows as printed, though: it reads the definition of a local symbol of an instance as
its meaning with the local symbols inside replaced by their own meanings (`Meanings.meanings`), so the row
`(= b!12 (and b!13 (not (= x!0 0))))` under `(= b!13 (and start!1 (>= x!0 0)))` is the step
`(define b!12 (and (and start!1 (>= x!0 0)) (not (= x!0 0))))` (`smtlib3/partial-operations/error-is-infeasible`).
[`Coverage/GeneratorExpand.lean`](../Inox/Rules/Coverage/GeneratorExpand.lean) states the chain for that
form: the rows are seen through two views, `w`, which names the blocker of the row, and `v`, which expands the
blockers that the row mentions (`v b = v (and g c)`, `PrintedExp`) and keeps the start. One round of `closeK` on
the blocker of a site then gives the expanded path, whose literals hold of every row above it
(`holds_of_pathLits`), so no walk along the definitions is needed (`start_mem_under`, `dec_of_under_exp`,
`site_red_exp`, `enablesSemBQ_of_sites_exp`, `enablesSemBQ_of_body_exp`); `PrintedThroughViews` and
`enablesSemBP_of_printed` use this form.
A call whose arguments the generator rewrites (a conjunction, an `ite`, a let among them) is emitted with the
symbols that the generator made for them, which only `Paths.normCall` and the definitions of these symbols
could take back to the source call: another place where the check may not find the call.
The body must be tame (`Tame`), which leaves out these gaps, where
the checker looks less far than the generator:

1. a call in the condition of an assumption, which only `condReached` finds;
2. a call in the value of a let, which the generator evaluates at the let and the equation only where the
   variable is used;
3. a path under a disjunction (the then branch of an `ite` whose condition is a disjunction, an operand of a
   disjunction after a conjunction), which only the case split of `reachedInCases` finds. The else branch of an
   `ite` whose condition is a conjunction or an `ite` is not one where the condition is of `negBack` (`negate`
   makes its negation a disjunction or an `ite` that `unneg` reads back: comparisons, Booleans and other atoms,
   conjunctions of such operands that Logos reads as built and `orC` keeps, `ite` of such branches): the check
   also reads the literals under the negations of the disjunctions and `ite` that they make known (`negLits`,
   `withNeg`, sound by `eval_unneg`), where `dec_of_holds_notC_withNeg` gives the condition the value false and
   `enablesSemBQ_of_reached_neg` accepts the call. `linked_neg_to`, `site_red_neg` and `site_red_kept_neg` run the
   site under these literals, so `enablesSemBQ_of_sites` asks only `KeptCondsNeg` (`negClear` or `negBack` for
   the conditions that a site is under where they are false), which `KeptConds` gives (`KeptConds.neg`);
4. a conjunction or a disjunction of one operand that isn't simple, which `recAnd` and `recOr` keep whole;
5. a condition that the generator replaces by a fresh Boolean symbol (a conjunction, a disjunction, an `ite`
   or an implication that mentions calls): the literals of the blocker are about the symbol, whose meaning
   `Paths.norm` doesn't put back (`bindsOf` leaves out Boolean constants), and no definition in `closeK` gives
   it, so `red` can't give the source condition a value;
8. quotients and constructions with an invariant (`Hyp.noQuotEq`, `noQuotArg`, `noClass`, `noInv`): their
   clauses call the equivalence of the quotient or the invariant of the sort, which the source doesn't call, and
   read representatives stored in the state of the generator (`quotRep`), so their sites are not the source's.
   The branches of a conditional, which the generator runs with builds and reads of their own (`G.own`), keep
   what the clauses do (`spec_own`), as `Inv` is about the clauses alone.
9. a call in the body of a quantifier (`Tame.bodies`): evaluation doesn't reach it, and its clauses are those
   of the quantifier's own template, at its instances. The calls of a term (`CallIn`) include those in the bodies
   of its quantifiers, so a body whose only calls are there goes the way of a body without calls (`spec_free`,
   `spec_recForall`), and the clauses of hidden tags (`hiddenTag`, the meanings of instance and failure literals),
   which are not printed, have no sites (`bodySites`, `spec_guardedHidden`).

The model keeps, as clauses of hidden tags, guarded definitions of the literals that no printed clause defines:
the literal of the instances of a quantifier (`recForall`) and the failure literal of an assumption that Inox
leaves free on its path. They give those literals a step before any printed clause. The printed clauses alone
don't always: a quantifier that is an operand of an equality, at no polarity, makes its literal `inst` the
operand, so the root clause `(=> start (= inst y))` is the first clause of the instance that defines `inst`, and
the checker reads it as the step of `inst`, whose meaning (the quantifier) is stored before `y` is computed.
That step is unranked, so dropping the hidden clauses needs a generator that binds such an operand to a fresh
symbol, or a premise that rules the case out.

Where the calls of a function in both branches of a conditional are merged (`mergeCalls`), each argument of
the merged call is a conditional on the blocker of the then branch, so the conditions of the paths of its
clauses mention a blocker that the instance makes: the paths theorem (`ok_gen`) is about the blockers that
`isC` says, none of them fresh, rather than all blockers.

Which applications are calls depends only on the chain of applications of their function (`spine`: the
function's symbol and how many arguments it is given, `Hyp.callHead`), so calls are told apart by their symbol.
The generator keeps that chain where it walks an application that isn't special (`Hyp.chain`, `spine_rec`), so
it keeps which of them are calls (`call_withArgsOf_out`). In a let, the variable is replaced by the value, if
that is a constant, or by a fresh symbol, and its applications become applications of that constant; they are
not calls as long as the constant is not the function of a call (`Headless`). Inox's typing gives that: a
function symbol only appears applied. The model asks it of the values of the lets of a body without calls
(`LetsOk`, a premise of `spec_free`, which also shows that what the generator makes of a `Bare` term is
`Bare`); a tame body has no lets (`Tame.letsOk`).

The check also looks where the generator names values by fresh symbols under a guard, in two disjuncts that it
tries after the others, so that the certificates it already accepts don't pay for them. `reachedG` puts in place
the guarded definitions `(=> g (= c rhs))` of the steps before (`Paths.gdefs`, `doneGuarded`) whose guards the
literals reduce to true (`gBinds`, Booleans included, sound by `gBinds_sound` from `Ctx.gdefs`), in the call, the
calls before and the literals, then reaches the call (`called_of_reachedG`): the values of lets and of the
conditions that the generator names where their paths hold. It runs where such a definition applies and the call or
the literals mention its symbol (`reachedGG`). `reachedMerged` reaches a call that Inox merged from the branches of a
conditional (`mergeCalls`): under the literals, and in each case of a disjunction that they make true
(`mergeCases`), it puts the definitions in place with the conditionals that the literals decide taken to their
branch (`pickTop`, `pickNorm`). That covers an argument named by a constant whose definition is a conditional,
including a Boolean one (`pickConst`), an argument that isn't simple and that the generator names by a fresh
constant with a guarded definition under each branch (`pickG`, whose guards `condVal` decides), and a case that
the literals exclude (`clashK`, in `mergeLeaf`). It runs for calls whose arguments mention such a constant
(`mergeRel`); a merged call without one has the arguments of both branches, and the case split of
`reachedInCases` reaches it (`called_of_reachedMerged`, `called_of_mergeCases`).

The model of the generator walks a body to the depth `genFuel` (three times its number of subterms, `termSize`, and
one), which is enough for each of its cases, so the size of the body is no premise.

Before it cuts, `firstArranged` reads the guarded definition `(=> g (= c rhs))` of a constant `c` in a loop that isn't a
proposition as `(= c rhs)`, with the guarded clause as a fact (`cyclicReps`): `c` has the value of `rhs` whether or not `g`
holds, and the guarded clause holds of that value (`Step.define_guarded_of_define`, `Step.define_extends_guarded`). Inox
makes such loops where `mergeCalls` defines a call that it merges from the branches of a conditional under the disjunction
of the paths to it, some of which are only reached where conditions that read the call fail, and where a lambda is equal to
its representative. A proposition keeps its guard, being true where its guard is false (`Step.Only`).

The exact hypotheses of `intendedCheck_cut`, for the steps `q.1` before the cut (those of `firstArranged r` in
`arranged`) and the cut steps `withSteps r (cutArranged r q)`, are:

- `hi : ∀ st ∈ q.1, Introduces st`: each step introduces its constant;
- `hb : ∀ st ∈ q.1, ∀ s, symName st = some s → (addClauseNames {} (modelBase (withSteps r (cutArranged r q)))).contains s = false`: no step defines a
  constant of the base clauses, nor the function symbol of a call that a target starts (`modelBase`, `symEqs`);
- `hd : q.1.Pairwise fun a b => symName a ≠ symName b`: no two steps define the same constant;
- `hl : LoopsCut (startsCall r) q.1`: every loop goes through the blocker of a target that starts a call;
- `hm : EnablesMeant (withSteps r (cutArranged r q))`: in the order of the cut steps, each `Enables` step has
  blockers, a target of `semTargets` has its calls after what they mention (`callsBefore`) and reached from its
  blockers (`enablesSemBP`), and the blockers of the other targets are about what comes before (`blockersBefore`).
  `LoopCut.enablesMeant_iff` states it so, and `MeantBlocks.enablesMeant_of_before` derives all of it but the reach
  from the order: where each constant of the blockers of a target that doesn't mean its calls, and of the calls of one
  that does, is mentioned by the base clauses or is the constant of an earlier step whose clauses mention it
  (`ConstsBefore`, `SelfClause`), what is left is that each target has blockers and that the blockers of those that
  mean their calls reach them (`enablesSemBP`). `enablesMeant_of_apart` gets `ConstsBefore` of the blockers from the
  order itself, for steps that are apart in turn (as `intendedCheck_cut` has them): each constant of a blocker that is
  mentioned by no base clause is the constant of some step (`constsBefore_of_apart`), which can be neither the step
  itself (`Introduces`) nor one after it (`Apart`).
  [`Coverage/SemMeant.lean`](../Inox/Rules/Coverage/SemMeant.lean) gets the rest for steps in order:
  the calls of a target that means them come after what they mention and its blockers reach them, given all these
  targets (`semTargetsP_meant`, for blocks of any steps), as the check keeps only such targets. So
  `enablesMeant_of_ordered` derives `EnablesMeant` from the order, the blockers being there and `ConstsBefore`'s
  premise, and `enablesMeant_of_read` gets the second from what the rule reader proves of its steps:
  `Introduced.Read.blockers` (each `Enables` step has blockers, as `RuleAcc.enables` only adds a target with one). What it still takes as
  premises is that the steps are apart in turn, that each introduces its constant, and that each constant of a blocker
  is mentioned by the base clauses of the model (`modelBase`) or is the constant of a step whose clauses mention it.
  `enablesMeant_of_read'` narrows the last to the constants of the base and of the steps that are no `outside`
  steps, as the clauses of each other step that the reader gives mention its constant (`Read.selfClause`).
  `blockerConstsB` checks that last premise of `r`, and `enablesMeant_of_check` takes it in its place;
  `inox-solution --blockers` prints, for each reading of the steps of a certificate, the constants of the blockers
  that it finds before none of them (`blockerMisses`).
  Where the steps have no order, `intendedCheck_of_fresh` asks of each block only that it is fresh after those before it, and of a target
  on its own that doesn't mean its calls that its blockers are about what comes before.

The first four are syntactic, and `RuleChecker` checks `hl`. `intendedCheck_cut_of_positive` needs no `hm`, as it follows from the shape of the steps (`StepsGiven`).

The cut may leave out any conjunct. In the regression certificates it is the `b_free` above, which `LambdaTemplates.registerFunction` defines under the
blocker of the call. In the loops that `RuleChecker` counts, which are wider, it is also the whole blocker of a start (`d <- b`, `d <- bs` with `bs := s`).

`RuleChecker` checks `LoopsCut` at every refutation, for the steps of the rules, of the symbols that the instances make,
and of the counterexamples, with the first blocker of each target. It holds at all of them, on the unit suite (1448) and the
integration suite (13553). With the later blockers that join a step too, as the checker reads them, 3 and 30 of them have no
`InOrder`:

- an `Enables` rule whose blocker depends on its own target: through the calls of recursive functions, which
  `LoopsCut` allows, and through the matchers of quantifiers in 9 refutations, where a later blocker joins the step of its target although it depends
  on it through a local symbol. These are conjunctions, so that they have a least fixed point (`extend_sat_block`);
- new operands of an open disjunction that depend on it, as above: in 2, both of the test
  `extensional-function-that-differs-from-the-lambdas-of-its-body`. No open conjunction does.

The steps of counterexamples are checked with the definitions in place, as the checker reads their instances. A typing in one means
that its value has its type: with what the unrolling defines it as, the typing of an application of a counterexample that is a
function would depend on the counterexample. The parts of a collection that a typing picks, such as the rest of a map, have no definition.

The proofs of `InOrder` extend to the definitions of the local symbols of the instances, which `addDefinitions_fresh`
adds to the steps, and of the steps of counterexamples, which `withSkolems` puts among them
(`withSkolems_fresh`, `withSkolems_mem`). A strict definition of `strictDefs` mentions what the guarded one
does, so that it needs no more. `Read.steps_fresh` puts these together for the steps of a certificate.

End-to-end composition for `coverAll` and `coverAllLast` is proved in
[`Coverage/CoverAll.lean`](../Inox/Rules/Coverage/CoverAll.lean): `follows_mono_cx`,
`coverFrom_iff`, `_mono_cx`, `_mono_cov`, `coverAll_iff`, `_mono_cx`, `_mono_cov`, `_append`,
`coverAll_of_{all,entailedQuick,near_or_cov,clausesIT,near_or_clausesIT}`,
`coverAllLast_of_{all,parts,coverAll,clausesIT,near_or_clausesIT}`, `coverAllLast_mono`, `_mono_cx`,
`coveredITX_of_disjunct`, `coverAll_coveredITX`, and `coverAllLast_coveredITX` show that `coverAll`
and `coverAllLast` return `true` whenever every fact in `r.facts` is accepted by `nearOf`,
`coveredITX` (or `cov`, `mid`, `last`), `entailedQuick`, or `follows`. That Inox's emitted facts
satisfy those per-fact premises remains unproved.
