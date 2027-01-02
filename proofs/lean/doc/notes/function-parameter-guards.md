# Uninterpreted functions whose result refinement applies a function parameter (sample dep4)

Sample (refused/dep4.in.smt3 on branch function-bag-samples), under `assume-checked`:

    (declare-fun u ((n (! Int :var z :restrict (< 0 z))) (f (-> Int Int))) (! Int :var y :restrict (< (@ f n) y)))
    (declare-const F (-> Int Int)) (assert (<= (u 3 F) (@ F 3)))
    + a bag c and a function g : Bag Int -> Int

## Why `unintCallOk` refuses it

The encoded input is total (`Re.total`) and has no assumptions (`C.sig.asms = false`, `Input.lean` `asms`), so
`unintCallOk` (BagInput/UnintInterps.lean) needs one of:

- `argTyOk` of the result of `T'`: the result is a refinement, which `argTyOk0` refuses;
- `T'` a `FunctionType` with `argTyOk` parameters: `T'` is a `PiType`;
- `resultsRefCheck`: needs `argTyOk` of every encoded parameter type, and `f : Int -> Int` isn't one;
- `guardCheck`: `guardNoFn` refuses the parameter `f`, a function.

## Why neither route extends locally

`ResultsRefined` (Joined/Read.lean) asks for refined results at all arguments of `ArgOf`, whose closures are `TCV`
of the parameter types without refinements. `TCV` asks of a closure `CloAsk (Ask.admitted O P)`: admitted at the type
of functions, or at `opaqueTy`, where it is admissible and opaque (`opaqueAsk`, Joined/TypedClosures.lean). At the
types of `exactFns C` the oracle of the encoded program (`varOracle`, `encOracle`) admits at the type of functions only
the encodings of the input's functions (`encAdmits`, `EncodesFn`, FnAdmit.lean), but at `opaqueTy` it admits every
closure (`tagAdmits`), and every closure of these types is opaque (`varOracle_opaque`, VarKeepsOf.lean). So `ArgOf`
in the encoded program holds of every admissible closure `f'` of these types, not only of encodings.

- `resultsRefCheck` gets these results from the input (`result_back`, RefTypes.lean): it needs each encoded
  argument to come from an argument of the input (`ArgAlike.back`), which needs `have_types` of the encoded
  arguments, which `argTyOk` gives from `OfTy`. For dep4 every other part of `resultsRefCheck` holds (probe
  below). Allowing a parameter of a type of `exactFns C` doesn't work: an opaque `f'` that is no encoding (one
  that reads the trees of encoded bags, say) has no counterpart in the input, and the refinement `f' n < y` of
  `enc(c)`'s result isn't known there. `have_types` of `f'` doesn't hold either: `varOracle_typed` gives
  `function_has_type` but not termination, which `has_type` at a type of functions also asks.
- The guard route (`guardWrap`, `setGuard`) makes the encoded body check `f' n < y`, so the encoded results are
  refined at all arguments. But `Rel` of closures is syntactic (`Rel.closure`, `Encodes` of the bodies), so the
  input's interpretation is first replaced by a guarded one (`guardInterps`), and the queries have to keep their
  truth (`hq_guarded_steps`). That rests on `GuardHolds` (BagInput/GuardedSteps.lean): where the original body
  has a value, the guard eventually evaluates to `true` in the guarded program `G`. Without function parameters
  the guard calls no interpretation, so it evaluates alike in every program (`guard_evIs`), which is all
  `guardHolds_collsNA` uses `guardNoFn` for, besides moving closure-free values between the program of the
  stand-ins and the input (`tcvl_guarded_admitted`, `tcvl_collsNA_move`, both through `noCloV`).

  With `f` a closure, the guard applies `f`, whose body may call `u` again, now guarded in `G`. Its agreement
  with the input program `P` is then part of what `interpsAgreeAt_guard` proves, by induction on the fuel `n`
  of the call in `P`. The guard's truth in `P` comes from `ResultsRefined`, at some fuel `N` that nothing bounds
  by `n`, so the induction hypothesis (agreement below `n`) doesn't reach it. Example of the shape that the
  argument has to rule out: `h k = u(k, λj. h j)`; in `G`, `u(m, λj. h j)` evaluates its body, then the guard
  calls `h m`, which calls the guarded `u(m, λj. h j)` again. Whether this loops where `P` has a value depends on
  what the body `c` does with `f` (for `c` to be refined at every `f`, it must in effect evaluate `f n`), which is
  a semantic fact that the fuel induction can't see.

## What would accept it

- A termination argument for guards that apply closures (a logical relation on closures, or a rank of the
  closures that can reach a guarded interpretation, when no defined function reaches one), to replace the fuel
  bound in `GuardHolds`; plus moving closures between the program of the stand-ins and the input in place of
  `noCloV`. Large, and new framework.
- Or a different encoded interpretation than a guarded body, which still has to be an expression of the
  encoded program refined at closures that encode nothing.

## Probe (Diag.lean of bag-invariants-diagnosis, with the parts of `unintCallOk`), on captured-lambdas + 7d6b6adb5

dep4: `exactFns [(-> Int Int), (-> T Int), (-> Int Int), (-> T Int), (-> Int (-> Int Int) Int), (-> Int Int)]`,
`total true asms false`; for `u`: `interpTy true resArg false resRef false guard false guardCore true noFn false
paramsArg false`, and within `resultsRefCheck` `argFn true scope true resTy true`. So `unintCallOk` fails only on
the parameters: `argTyOk` for `resultsRefCheck`, `guardNoFn` for `guardCheck`.

dep5 (partial functions): `varsOf` passes on that base; the encoding thread found that the link's check of the query
expressions (item 3 of `linkCheck`) fails because `u` isn't in `InputRead.refined`, which `guardCheck` decides.

## dep5, under partial functions

`guardCheck` asks two things that dep5 breaks: `guardNoFn` (the parameter `f`) and, as the input is partial,
`guardParamsOk` (the parameter `n` is refined).

- Evaluating the refinement in an environment of related closures (`Rel` of the encoding, admitted closures applied
  to related arguments) is what relates the guard `p` of the input to `p'` of the encoded input. `encodes_truth`
  and `holds_fwd` (BagInput/InvFwd.lean) already do this for any kinds in `Γ`, functions included. That isn't where
  the proof stops. It stops in the input alone: the guarded interpretations (`guardInterps`) have to agree with
  the original ones (`GuardHolds`, `interpsAgreeAt_guard`), and the guard that applies `f` meets the fuel obstacle
  above. Partial functions don't remove it. The example `h k = u(k, λj. h j)` is the same at `k > 0`, where the
  refinement of `n` holds and the typing of the interpretation asks for refined results.
- A refined parameter alone (`guardParamsOk`) might be handled. Where a call of `u` checks the refinements of its
  arguments, the guard is only reached where they hold and the typing of the interpretation gives a refined
  result. But dep5 also needs the function parameter, so this alone doesn't accept it.
