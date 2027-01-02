# Census of `blockerConstsB` (`inox-solution --blockers`)

Before `constEqs` (blocker-consts-check, on thirteenth-batch), over the 234 files of the regression
certificates with a 120 s limit: 502 certificates have steps, 474 pass in every reading, and 28 miss
constants of blockers in every reading, in 18 files. 7 files ran out of time. Every missed constant is
mentioned by the instances of templates (`r.instances`), the clauses of steps, the facts and the
assumptions of the proof, and by no base clause and no step.

With `constEqs` in `modelBase` (the same change on thirteenth-batch, as fourteenth-batch doesn't
build `inox-solution`), on these 25 files with a 600 s limit. Columns: certificates with steps,
`no solution` (certify holds), `not shown`, exit.
Every reading of every certificate with steps passes, and the verdicts are those from before;
`sort-preserves-content-2` and `Formulas-1`, which ran out of time before, now finish and hold.

    smtlib3_bags_split-preserves-content.smt3.txt | 0 | 0 | 0 | EXIT 124
    smtlib3_expressions_maps.smt3.txt | 3 | 3 | 0 | EXIT 0
    smtlib3_function-semantics_extensional-lambdas-on-functions-and-abstract-values.smt3.txt | 12 | 12 | 0 | EXIT 0
    smtlib3_function-semantics_extensional-lambdas-with-captures-in-sets.smt3.txt | 10 | 10 | 0 | EXIT 0
    smtlib3_inductive-unrolling_sort-preserves-content-2.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_map-merge_element-in-mask.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_refined-calls_dependent-not-lucky.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_refined-calls_in-recursive-function-3.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_type-unrolling_path-call-to-refined-call-in-a-nested-quantifier-domain.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_type-unrolling_path-call-to-refined-call-in-a-quantifier-domain.smt3.txt | 2 | 2 | 0 | EXIT 0
    smtlib3_type-unrolling_path-call-to-refined-call-outside-of-quantifiers.smt3.txt | 2 | 2 | 0 | EXIT 0
    smtlib3_type-unrolling_path-call-to-total-refined-call-in-a-quantifier-domain.smt3.txt | 2 | 2 | 0 | EXIT 0
    smtlib3_type-unrolling_path-refined-call-in-a-nested-quantifier-domain.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_type-unrolling_path-refined-call-in-a-quantifier-domain.smt3.txt | 2 | 2 | 0 | EXIT 0
    smtlib3_type-unrolling_path-refined-call-outside-of-quantifiers.smt3.txt | 2 | 2 | 0 | EXIT 0
    smtlib3_type-unrolling_pi-as-a-type-argument.smt3.txt | 1 | 1 | 0 | EXIT 0
    smtlib3_type-unrolling_pi-codomain-with-function-typed-domains.smt3.txt | 8 | 8 | 0 | EXIT 0
    tip_UNSAT_Closures2.scala-2.tip.txt | 1 | 1 | 0 | EXIT 0
    tip_UNSAT_Closures2.scala-3.tip.txt | 1 | 1 | 0 | EXIT 0
    tip_UNSAT_Formulas.scala-1.tip.txt | 1 | 1 | 0 | EXIT 0
    tip_UNSAT_Instantiation.scala-0.tip.txt | 1 | 0 | 1 | EXIT 1
    tip_UNSAT_MergeSort2.scala-0.tip.txt | 0 | 0 | 0 | EXIT 124
    tip_UNSAT_MergeSort2.scala-1.tip.txt | 0 | 0 | 0 | EXIT 124
    tip_UNSAT_Tutorial.scala-0.tip.txt | 0 | 0 | 0 | EXIT 124
    tip_UNSAT_Tutorial.scala-1.tip.txt | 0 | 0 | 0 | EXIT 124
