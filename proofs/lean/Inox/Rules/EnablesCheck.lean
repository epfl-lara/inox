/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Check

/-!
# The check of the rule `Enables`, for calls

For each `Enables` step, given the steps before it: it has blockers, the constants of the calls
that its target guards are those of the clauses before it (`callsBefore`), and under each blocker
evaluation goes through each of these calls, with the definitions of the steps before it and the
calls that their targets guard (`enablesSemB`). `Inox/Rules/Enables.lean` proves what it gives.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

set_option linter.internalConstructors false in
/-- Adds the constants that a term mentions, with their sorts, to `acc`. -/
def addConsts (acc : List (native_String × SmtType)) : SmtTerm → List (native_String × SmtType)
  | .None => acc
  | .Boolean _ => acc
  | .Numeral _ => acc
  | .Rational _ => acc
  | .String _ => acc
  | .Binary _ _ => acc
  | .Apply x1 x2 => addConsts (addConsts acc x1) x2
  | .Var _ _ => acc
  | .DtCons _ _ _ => acc
  | .DtSel _ _ _ _ => acc
  | .DtTester _ _ _ => acc
  | .UConst s' T' => (s', T') :: acc
  | .ite x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .not x1 => addConsts acc x1
  | .or x1 x2 => addConsts (addConsts acc x1) x2
  | .and x1 x2 => addConsts (addConsts acc x1) x2
  | .imp x1 x2 => addConsts (addConsts acc x1) x2
  | .xor x1 x2 => addConsts (addConsts acc x1) x2
  | .eq x1 x2 => addConsts (addConsts acc x1) x2
  | ._at_purify x1 => addConsts acc x1
  | .plus x1 x2 => addConsts (addConsts acc x1) x2
  | .neg x1 x2 => addConsts (addConsts acc x1) x2
  | .mult x1 x2 => addConsts (addConsts acc x1) x2
  | .lt x1 x2 => addConsts (addConsts acc x1) x2
  | .leq x1 x2 => addConsts (addConsts acc x1) x2
  | .gt x1 x2 => addConsts (addConsts acc x1) x2
  | .geq x1 x2 => addConsts (addConsts acc x1) x2
  | .to_real x1 => addConsts acc x1
  | .to_int x1 => addConsts acc x1
  | .is_int x1 => addConsts acc x1
  | .abs x1 => addConsts acc x1
  | .uneg x1 => addConsts acc x1
  | .div x1 x2 => addConsts (addConsts acc x1) x2
  | .mod x1 x2 => addConsts (addConsts acc x1) x2
  | .divisible x1 x2 => addConsts (addConsts acc x1) x2
  | .int_pow2 x1 => addConsts acc x1
  | .int_log2 x1 => addConsts acc x1
  | .div_total x1 x2 => addConsts (addConsts acc x1) x2
  | .mod_total x1 x2 => addConsts (addConsts acc x1) x2
  | .select x1 x2 => addConsts (addConsts acc x1) x2
  | .store x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .map_diff x1 x2 => addConsts (addConsts acc x1) x2
  | .concat x1 x2 => addConsts (addConsts acc x1) x2
  | .extract x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .repeat x1 x2 => addConsts (addConsts acc x1) x2
  | .bvnot x1 => addConsts acc x1
  | .bvand x1 x2 => addConsts (addConsts acc x1) x2
  | .bvor x1 x2 => addConsts (addConsts acc x1) x2
  | .bvnand x1 x2 => addConsts (addConsts acc x1) x2
  | .bvnor x1 x2 => addConsts (addConsts acc x1) x2
  | .bvxor x1 x2 => addConsts (addConsts acc x1) x2
  | .bvxnor x1 x2 => addConsts (addConsts acc x1) x2
  | .bvcomp x1 x2 => addConsts (addConsts acc x1) x2
  | .bvneg x1 => addConsts acc x1
  | .bvadd x1 x2 => addConsts (addConsts acc x1) x2
  | .bvmul x1 x2 => addConsts (addConsts acc x1) x2
  | .bvudiv x1 x2 => addConsts (addConsts acc x1) x2
  | .bvurem x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsub x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsdiv x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsrem x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsmod x1 x2 => addConsts (addConsts acc x1) x2
  | .bvult x1 x2 => addConsts (addConsts acc x1) x2
  | .bvule x1 x2 => addConsts (addConsts acc x1) x2
  | .bvugt x1 x2 => addConsts (addConsts acc x1) x2
  | .bvuge x1 x2 => addConsts (addConsts acc x1) x2
  | .bvslt x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsle x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsgt x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsge x1 x2 => addConsts (addConsts acc x1) x2
  | .bvshl x1 x2 => addConsts (addConsts acc x1) x2
  | .bvlshr x1 x2 => addConsts (addConsts acc x1) x2
  | .bvashr x1 x2 => addConsts (addConsts acc x1) x2
  | .zero_extend x1 x2 => addConsts (addConsts acc x1) x2
  | .sign_extend x1 x2 => addConsts (addConsts acc x1) x2
  | .rotate_left x1 x2 => addConsts (addConsts acc x1) x2
  | .rotate_right x1 x2 => addConsts (addConsts acc x1) x2
  | .bvuaddo x1 x2 => addConsts (addConsts acc x1) x2
  | .bvnego x1 => addConsts acc x1
  | .bvsaddo x1 x2 => addConsts (addConsts acc x1) x2
  | .bvumulo x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsmulo x1 x2 => addConsts (addConsts acc x1) x2
  | .bvusubo x1 x2 => addConsts (addConsts acc x1) x2
  | .bvssubo x1 x2 => addConsts (addConsts acc x1) x2
  | .bvsdivo x1 x2 => addConsts (addConsts acc x1) x2
  | .seq_empty _ => acc
  | .str_len x1 => addConsts acc x1
  | .str_concat x1 x2 => addConsts (addConsts acc x1) x2
  | .str_substr x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_contains x1 x2 => addConsts (addConsts acc x1) x2
  | .str_replace x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_indexof x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_at x1 x2 => addConsts (addConsts acc x1) x2
  | .str_prefixof x1 x2 => addConsts (addConsts acc x1) x2
  | .str_suffixof x1 x2 => addConsts (addConsts acc x1) x2
  | .str_rev x1 => addConsts acc x1
  | .str_update x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_to_lower x1 => addConsts acc x1
  | .str_to_upper x1 => addConsts acc x1
  | .str_to_code x1 => addConsts acc x1
  | .str_from_code x1 => addConsts acc x1
  | .str_is_digit x1 => addConsts acc x1
  | .str_to_int x1 => addConsts acc x1
  | .str_from_int x1 => addConsts acc x1
  | .str_lt x1 x2 => addConsts (addConsts acc x1) x2
  | .str_leq x1 x2 => addConsts (addConsts acc x1) x2
  | .str_replace_all x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_replace_re x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_replace_re_all x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_indexof_re x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .re_allchar => acc
  | .re_none => acc
  | .re_all => acc
  | .str_to_re x1 => addConsts acc x1
  | .re_mult x1 => addConsts acc x1
  | .re_plus x1 => addConsts acc x1
  | .re_exp x1 x2 => addConsts (addConsts acc x1) x2
  | .re_opt x1 => addConsts acc x1
  | .re_comp x1 => addConsts acc x1
  | .re_range x1 x2 => addConsts (addConsts acc x1) x2
  | .re_concat x1 x2 => addConsts (addConsts acc x1) x2
  | .re_inter x1 x2 => addConsts (addConsts acc x1) x2
  | .re_union x1 x2 => addConsts (addConsts acc x1) x2
  | .re_diff x1 x2 => addConsts (addConsts acc x1) x2
  | .re_loop x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .str_in_re x1 x2 => addConsts (addConsts acc x1) x2
  | .seq_unit x1 => addConsts acc x1
  | .seq_nth x1 x2 => addConsts (addConsts acc x1) x2
  | .str_indexof_re_split x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .seq_diff x1 x2 => addConsts (addConsts acc x1) x2
  | ._at_strings_occur_index x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | ._at_strings_occur_index_re x1 x2 x3 => addConsts (addConsts (addConsts acc x1) x2) x3
  | .choice _ _ x3 => addConsts acc x3
  | .set_empty _ => acc
  | .set_singleton x1 => addConsts acc x1
  | .set_union x1 x2 => addConsts (addConsts acc x1) x2
  | .set_inter x1 x2 => addConsts (addConsts acc x1) x2
  | .set_minus x1 x2 => addConsts (addConsts acc x1) x2
  | .set_member x1 x2 => addConsts (addConsts acc x1) x2
  | .set_subset x1 x2 => addConsts (addConsts acc x1) x2
  | .qdiv x1 x2 => addConsts (addConsts acc x1) x2
  | .qdiv_total x1 x2 => addConsts (addConsts acc x1) x2
  | .forall _ _ x3 => addConsts acc x3
  | .exists _ _ x3 => addConsts acc x3
  | .bind _ _ x3 x4 => addConsts (addConsts acc x3) x4
  | .int_to_bv x1 x2 => addConsts (addConsts acc x1) x2
  | .ubv_to_int x1 => addConsts acc x1
  | .sbv_to_int x1 => addConsts acc x1

/-- Whether the constants of the calls that `c` guards are among those of `assums`. -/
def callsBefore (cands : List (SmtTerm × SmtTerm)) (c : Term) (assums : List Term) : Bool :=
  cands.all fun q => !decide (q.1 = __eo_to_smt c) ||
    (addConsts [] q.2).all fun p => assums.any fun a => mentions p.1 p.2 (__eo_to_smt a)

/-- Whether the target `c` is one of `cyc`, those that mean that the calls they guard give values
rather than that their blockers hold (`cycTargets`). -/
def isCyc (cyc : List SmtTerm) (c : Term) : Bool := cyc.contains (__eo_to_smt c)

/-- The definitions of the `define` steps of `done`. -/
def doneDefs (done : List Step) : List (SmtTerm × SmtTerm) :=
  done.filterMap fun st => match st with
    | .define c rhs => some (__eo_to_smt c, __eo_to_smt rhs)
    | _ => none

/-- The targets of the `Enables` steps of `done` that are not of `cyc`, with their blockers. -/
def doneEnab (cyc : List SmtTerm) (done : List Step) : List (SmtTerm × List SmtTerm) :=
  done.filterMap fun st => match st with
    | .enables c bs => if isCyc cyc c then none else some (__eo_to_smt c, bs.map __eo_to_smt)
    | _ => none

/-- `pathsSem`, from the paths `p0` of the certificate, which the check reads once. -/
def pathsSemP (p0 : Paths) (cyc : List SmtTerm) (done : List Step) : Paths :=
  { p0 with defs := doneDefs done, enab := doneEnab cyc done, K0 := [] }

/-- What the check reads of the steps `done` before a target: their definitions and the targets
that mean their blockers, and not the literals of the base, which may be steps of their own. -/
def pathsSem (r : TermSteps) (cyc : List SmtTerm) (done : List Step) : Paths :=
  pathsSemP (pathsOf r) cyc done

/-- The targets of the `Enables` steps of `done` that are of `cyc`. -/
def doneTargets (cyc : List SmtTerm) (done : List Step) : List SmtTerm :=
  done.filterMap fun st => match st with
    | .enables c _ => if isCyc cyc c then some (__eo_to_smt c) else none
    | _ => none

/-- The pairs of `cands` whose activation literal is a target of `done` of `cyc`. -/
def candsOf (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) (done : List Step) :
    List (SmtTerm × SmtTerm) :=
  let ts := doneTargets cyc done
  cands.filter fun q => ts.contains q.1

/-- `enablesSemBP`, from the paths `p` and the calls `J` of the steps before the target, which
the check of the facts reads once. -/
def enablesSemBQ (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Term) (bs : List Term) :
    Bool :=
  cands.all fun q => !decide (q.1 = __eo_to_smt c) ||
    bs.all fun b => reachedBy p.eqs p.base p.alls J (p.under (__eo_to_smt b)) q.2

/-- `enablesSemB`, from the paths `p0` of the certificate, which the check reads once. -/
def enablesSemBP (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (c : Term) (bs : List Term) : Bool :=
  enablesSemBQ (pathsSemP p0 cyc done) (candsOf cands cyc done) cands c bs

/-- Under each blocker of `bs`, evaluation goes through each call that `c` guards, with the
definitions and the targets of `done`, and the calls that the targets of `cyc` among them guard. -/
def enablesSemB (r : TermSteps) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (c : Term) (bs : List Term) : Bool :=
  enablesSemBP (pathsOf r) cands cyc done c bs

/-- Whether the constants of `ts` are among those of `assums`. -/
def termsBefore (ts assums : List Term) : Bool :=
  ts.all fun t => (addConsts [] (__eo_to_smt t)).all fun p =>
    assums.any fun a => mentions p.1 p.2 (__eo_to_smt a)

/-- The targets of the `Enables` steps of `sts`. -/
def targetsOf (sts : List Step) : List Term :=
  sts.filterMap fun st => match st with
    | .enables c _ => some c
    | _ => none

/-- The check of each `Enables` step of `sts`, given the steps `done` and the clauses `assums`
before it: it has blockers; a target of `cyc` has its calls' constants among those of `assums`
and `enablesSemB`, and any other has its blockers' constants among them. -/
def enablesSemAllP (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List Step → List Term → List Step → Bool
  | _, _, [] => true
  | done, assums, st :: sts =>
    (match st with
      | .enables c bs => !bs.isEmpty && (if isCyc cyc c then
          callsBefore cands c assums && enablesSemBP p0 cands cyc done c bs
        else termsBefore bs assums)
      | _ => true) &&
    enablesSemAllP p0 cands cyc (done ++ [st]) (assums ++ st.clauses) sts

/-- `enablesSemAllP` from the paths of `r`, which it reads once. -/
def enablesSemAll (r : TermSteps) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List Step → List Term → List Step → Bool :=
  enablesSemAllP (pathsOf r) cands cyc

/-- The check of the `Enables` steps of `r`, with the calls that the activation literals guard
(`callCands`): the targets are distinct, and `enablesSemAll`. -/
def enablesCheck (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup && enablesSemAll r (callCands r) (cycTargets r) [] r.base r.fresh

/-- `cyclicFactP`, from the paths `p` and the calls `J` of all the steps, which the check of the
facts reads once. -/
def cyclicFactQ (r : TermSteps) (p : Paths) (J cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) b) c =>
    decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) && isCyc cyc c && r.fresh.any (fun st => match st with
      | .enables c' _ => decide (c' = c)
      | _ => false) && enablesSemBQ p J cands c [b]
  | _ => false

/-- `cyclicFactB`, from the paths `p0`, the calls `cands` and the targets `cyc` of `r`, which the
check reads once for all the facts. -/
def cyclicFactP (r : TermSteps) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (t : Term) : Bool :=
  cyclicFactQ r (pathsSemP p0 cyc r.fresh) (candsOf cands cyc r.fresh) cands cyc t

/-- A Boolean fact `(=> b c)` of a target of `cycTargets` under whose blocker evaluation goes through each
call that the target guards, with all the steps. -/
def cyclicFactB (r : TermSteps) (t : Term) : Bool :=
  cyclicFactP r (pathsOf r) (callCands r) (cycTargets r) t

/-- The facts that `covered` covers, and the cyclic `Enables` facts when `enablesCheck` accepts
`r` (`cyclicFactB`). -/
def coveredMix (r : TermSteps) (covered : Term → Bool) (t : Term) : Bool :=
  covered t || (enablesCheck r && cyclicFactB r t)

end Inox.Rules
