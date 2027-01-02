/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Norm
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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

/-- The guarded definitions of the `defineGuarded` steps of `done`, as `(g, c, rhs)`. -/
def doneGuarded (done : List Step) : List (SmtTerm × SmtTerm × SmtTerm) :=
  done.filterMap fun st => match st with
    | .defineGuarded c g rhs => some (__eo_to_smt g, __eo_to_smt c, __eo_to_smt rhs)
    | _ => none

theorem doneGuarded_append (xs ys : List Step) : doneGuarded (xs ++ ys) = doneGuarded xs ++ doneGuarded ys :=
  List.filterMap_append

theorem doneDefs_append (xs ys : List Step) : doneDefs (xs ++ ys) = doneDefs xs ++ doneDefs ys :=
  List.filterMap_append

/-- The targets of the `Enables` steps of `done` that are not of `cyc`, with their blockers. -/
def doneEnab (cyc : List SmtTerm) (done : List Step) : List (SmtTerm × List SmtTerm) :=
  done.filterMap fun st => match st with
    | .enables c bs => if isCyc cyc c then none else some (__eo_to_smt c, bs.map __eo_to_smt)
    | _ => none

/-- `pathsSem`, from the paths `p0` of the certificate, which the check reads once. -/
def pathsSemP (p0 : Paths) (cyc : List SmtTerm) (done : List Step) : Paths :=
  { p0 with defs := doneDefs done, enab := doneEnab cyc done, K0 := [], gdefs := doneGuarded done }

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

/-- What the check of the conditions of assumptions reads of the certificate: its datatypes and
signatures, the free variables of the query, and the expressions of the query that evaluate, of
Boolean type. -/
structure CondSrc where
  D : List Data
  S : List Sig
  Γ : List (Semantics.Id × Semantics.Ty)
  qs : List Semantics.Expr

/-- `CondSrc` of the certificate `r`. -/
def condSrcOf (r : TermSteps) : CondSrc :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  ⟨D, S, Γ, (queryEv r).filter fun q => dataCheck D && boolTyB D S Γ q⟩

/-- Evaluating the call `c'` goes through an assumption whose condition calls `c`, under the
literals `K`: the body read from the equation of the function of `c'` has it, with the arguments of
`c'` for its parameters. The translation of the body leaves its assumptions out, so that
`reachesBody` doesn't see these calls. -/
def bodyCondCalls (s : CondSrc) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (c c' : SmtTerm) : Bool :=
  eqs.any fun e => decide (smtHead (lhsOf e) = smtHead c') &&
    (assumesCall s.D s.S (sigOf e).params (substSmt (bindParams e.params (smtArgs c'))) K c
      (bodyOf e) && paramsB e.params (smtArgs c'))

/-- Evaluation goes through the call `c` in the condition of an assumption, under the literals `K`:
one of the query, or one of the body of a call of `J` whose guard `K` makes true. -/
def condReached (s : CondSrc) (eqs : List Equation) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  s.qs.any (assumesCall s.D s.S s.Γ (fun t => t) K c) ||
    J.any fun j => decide (known K j.1 = some true) && bodyCondCalls s eqs K c j.2

/-- The first disjunction that `K` makes true, neither side of which it makes true, also by the values that it
gives their parts (`red`): the paths have the same disjunction in more than one form. -/
def openOr (K : List (SmtTerm × Bool)) : Option (SmtTerm × SmtTerm) :=
  K.findSome? fun
    | (.or x y, true) =>
      if red K x = .Boolean true ∨ red K y = .Boolean true then none else some (x, y)
    | _ => none

/-- The first term `x` that is a side of a disjunction which `K` makes true, and that reduces to true under `K`
without being one of its literals: what `x` tells about the paths isn't in `K`. -/
def openTrue (K : List (SmtTerm × Bool)) : Option SmtTerm :=
  K.findSome? fun
    | (.or x y, true) =>
      if known K x = some true ∨ known K y = some true then none
      else [x, y].find? fun z => decide (red K z = .Boolean true)
    | _ => none

/-- The first term that the condition `t` combines. Its value reduces `t`, where the negation of a conjunction
does not. -/
def firstAtom : SmtTerm → SmtTerm
  | .and x _ | .or x _ | .not x => firstAtom x
  | t => t

/-- The first condition in the arguments of the call `t` that decides which terms they are. -/
def openIte : SmtTerm → Option SmtTerm
  | .ite c _ _ => if __smtx_typeof (firstAtom c) = .Bool then some (firstAtom c) else none
  | .Apply f x => (openIte f).or (openIte x)
  | _ => none

/-- Two terms one of which is true where the literals `K` hold: a condition that the arguments of the call `c`
depend on and its negation, or else a term that `K` makes true (`openTrue`, there is no second case then), or
else the sides of a disjunction (`openOr`). The disjunctions that the literals make true can be about anything
in the query, the conditions are about the call. -/
def openCase (K : List (SmtTerm × Bool)) (c : SmtTerm) : Option (SmtTerm × SmtTerm) :=
  match openIte c with
  | some g => some (g, .not g)
  | none => match openTrue K with
    | some x => some (x, .Boolean false)
    | none => openOr K

/-- The literals `K` and `K'`, and those that the disjunctions among them make known where the others make one
of the sides false (`unitLits`), so that no case is spent on these. -/
def caseLits (K K' : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  let K := K ++ K'
  K ++ (unitLits K).filter fun k => !K.contains k

/-- The value of the connective `t` (a negation, a conjunction, a disjunction or an implication) where its
operands reduce to Booleans under `K`. -/
def connVal (K : List (SmtTerm × Bool)) : SmtTerm → Option Bool
  | .not x => match red K x with
    | .Boolean u => some !u
    | _ => none
  | .and x y => match red K x, red K y with
    | .Boolean u, .Boolean v => some (u && v)
    | _, _ => none
  | .or x y => match red K x, red K y with
    | .Boolean u, .Boolean v => some (u || v)
    | _, _ => none
  | .imp x y => match red K x, red K y with
    | .Boolean u, .Boolean v => some (!u || v)
    | _, _ => none
  | _ => none

/-- No model has the literals `K`: one of them is `false`, or the negation of another one, or a disjunction
of terms that the others make false, or a connective whose operands the others give the values that make it
the opposite of its literal (`connVal`). -/
def clashK (K : List (SmtTerm × Bool)) : Bool :=
  ((K.any fun k => decide (k.1 = .Boolean !k.2) || decide (known K k.1 = some !k.2)) ||
    K.any fun
      | (.or x y, true) => decide (red K x = .Boolean false) && decide (red K y = .Boolean false)
      | _ => false) ||
    K.any fun k => decide (connVal K k.1 = some !k.2)

/-- The call `c` with its arguments reduced under the literals `K` once `nm` puts definitions in place. -/
def redCall (nm : SmtTerm → SmtTerm) (K : List (SmtTerm × Bool)) (c : SmtTerm) : SmtTerm :=
  spine (smtHead c) ((smtArgs c).map fun t => red K (nm t))

/-- The literals `K`, and those of testers and equalities of them with their arguments reduced under `K`:
in the form that the conditions of the body of a call have at arguments that are reduced (`redCall`). -/
def redLits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K ++ K.filterMap fun
    | (.Apply (.DtTester s d i) x, b) => some (.Apply (.DtTester s d i) (red K x), b)
    | (.eq x y, b) => some (.eq (red K x) (red K y), b)
    | _ => none

/-- Under the literals `K`, evaluation goes through the call `c` with its arguments reduced under them. -/
def reachedRed (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  let c := redCall nm K c
  let J := J.map fun j => (j.1, redCall nm K j.2)
  let K := redLits K
  (J.any fun j => decide (j.2 = c) && decide (known K j.1 = some true)) ||
    (reachedBy p.eqs p.base p.alls J K c || condReached s p.eqs J K c)

/-- In each case of the conditions that the arguments of the call `c` depend on, and of the disjunctions that
`K` makes true, `n` of them deep (`openCase`), evaluation goes through `c`, with the arguments that it has
there: such as a call that several branches of the program share, whose arguments the query defines by which
of the branches is taken. -/
def reachedInCases (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))
    (c : SmtTerm) : Nat → List (SmtTerm × Bool) → Bool
  | 0, K => clashK K || reachedRed s p nm J K c
  | n + 1, K => (clashK K || reachedRed s p nm J K c) || match openCase K (redCall nm K c) with
    | none => false
    | some (x, y) => [x, y].all fun t =>
      let K' := p.under t
      reachedInCases s p nm J c n (caseLits K (K' ++ K'.map fun k => (nm k.1, k.2)))

/-- The negation of the Boolean `t`, in the form of the condition that Inox negates (`negate` of
`Inox/Rules/Coverage/Generator.lean`): a disjunction of negations is the negation of the conjunction of what
they negate, a conjunction the other way round, the branches of an `ite` are negated, and a comparison is the
opposite one. -/
def unneg : SmtTerm → SmtTerm
  | .not e => e
  | .or x y => .and (unneg x) (unneg y)
  | .and x y => .or (unneg x) (unneg y)
  | .ite c a b => .ite c (unneg a) (unneg b)
  | .lt a b => .geq a b
  | .leq a b => .gt a b
  | .gt a b => .leq a b
  | .geq a b => .lt a b
  | .Boolean b => .Boolean !b
  | t => .not t

/-- The literals of the conditions whose negations are disjunctions or `ite`s of `K`: the definition of the
blocker of the path where a condition doesn't hold states its negation, `(or (not x) (not y))` for `(and x y)`,
which gives neither operand of the disjunction a value, and the branches of an `ite` for an `ite`. -/
def negLits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K.filterMap fun
    | (.or x y, v) => some (unneg (.or x y), !v)
    | (.ite c a b, v) => some (unneg (.ite c a b), !v)
    | _ => none

/-- The literals `K`, and the conditions whose negations they give values (`negLits`). -/
def withNeg (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) := K ++ negLits K

/-- Under the literals `K` and the conditions whose negations they give values (`withNeg`), evaluation goes
through the call `c`, or through `c'`, which is `c` with the definitions that `nm` puts in place: a call of `J`
that is `c` has a guard that they make true, or `reachedBy` or `condReached` find it. -/
def reachedNeg (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c c' : SmtTerm) : Bool :=
  let K := withNeg K
  let J' := J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))
  clashK K || ((J.any fun j => decide (j.2 = c) && decide (known K j.1 = some true)) ||
    ((reachedBy p.eqs p.base p.alls J' K c || reachedBy p.eqs p.base p.alls J' K c') ||
      (condReached s p.eqs J' K c || condReached s p.eqs J' K c')))

/-- The constants of the definitions `ds`, with their definitions, as `bindsOf`, Booleans included. -/
def bindsOfG (ds : List (SmtTerm × SmtTerm)) : List (native_String × SmtType × SmtTerm) :=
  ds.filterMap fun d => match d.1 with
    | .UConst s T => if decide (Unreserved s) && plainHead d.2 && valueSortB d.2 then some (s, T, d.2) else none
    | _ => none

/-- The guarded definitions `gd` whose guards the literals `K` make true, as substitutions. -/
def gBinds (gd : List (SmtTerm × SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) :
    List (native_String × SmtType × SmtTerm) :=
  bindsOfG (gd.filterMap fun d => if red K d.1 = .Boolean true then some (d.2.1, d.2.2) else none)

/-- The term `t` with the definitions that `nm` puts in place, and then those of `σ`. -/
def gNorm (σ : List (native_String × SmtType × SmtTerm)) (nm : SmtTerm → SmtTerm) (t : SmtTerm) : SmtTerm :=
  normT σ 8 (nm t)

/-- `t` mentions a constant that `σ` binds. -/
def gRel (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm) : Bool :=
  σ.any fun e => mentions e.1 e.2.1 t

/-- The call `c` is reached with the guarded definitions whose guards the literals `K` make true in place, in
the literals, the calls of `J` and `c`: the symbols that name the values of lets and of conditions where their
paths hold. -/
def reachedG (s : CondSrc) (p : Paths) (σ : List (native_String × SmtType × SmtTerm)) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  let f := gNorm σ nm
  let K := K ++ K.map fun l => (f l.1, l.2)
  let J' := J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))
  let c' := spine (smtHead c) ((smtArgs c).map f)
  (J.any fun j => decide (j.2 = c') && decide (known K j.1 = some true)) ||
    (reachedBy p.eqs p.base p.alls J' K c' || condReached s p.eqs J' K c')

/-- `reachedG`, tried where there are guarded definitions, those whose guards hold `σ` bind some, and the call
or the literals (`kr`) mention one of them. -/
def reachedGG (s : CondSrc) (p : Paths) (gd : List (SmtTerm × SmtTerm × SmtTerm)) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (σ : List (native_String × SmtType × SmtTerm))
    (kr : Bool) (c : SmtTerm) : Bool :=
  !gd.isEmpty && !σ.isEmpty && ((smtArgs c).any (gRel σ) || kr) && reachedG s p σ nm J K c

/-! ### Calls merged from the branches of a conditional

Inox merges the calls of a function in both branches of a conditional into one call (`mergeCalls`): its
blocker is the disjunction of the blockers of the calls (`(= bm (or b1 b2))`), and its arguments are
conditionals on the blocker of the then branch (`(ite b1 ta ea)`), named by constants, whose instances have the
paths in place of the blockers. `reachedMerged` follows that: in each case of the disjunctions that the
literals make true (`openOr`), it puts the definitions in place with the conditionals that the literals decide
taken to their branch (`pickTop`). -/

/-- What `reachedMerged` reads of the definitions: those of the constants that aren't Boolean, as substitutions
(`Paths.binds`), the definitions of each constant, and the guarded definitions. -/
structure MergeDefs where
  σ : List (native_String × SmtType × SmtTerm)
  dl : SmtTerm → List SmtTerm
  /-- the number of the definitions, which bounds the depth of their chains -/
  size : Nat
  /-- the guarded definitions (`Paths.gdefs`): a merged argument that isn't simple is named by a constant with a
  definition under each branch -/
  gd : List (SmtTerm × SmtTerm × SmtTerm)

/-- `MergeDefs` of the definitions of `p`. -/
def _root_.Inox.Bridge.Paths.mergeDefs (p : Paths) : MergeDefs :=
  ⟨p.binds, fun t => (p.defs.filter fun d => decide (d.1 = t)).map (·.2), p.defs.length, p.gdefs⟩

/-- The value that the literals `K` give the constant `b` that has a definition: its literal, or the reduction
of its first definition. -/
def blkVal (md : MergeDefs) (K : List (SmtTerm × Bool)) (b : SmtTerm) : Option Bool :=
  match md.dl b with
  | [] => none
  | d :: _ => match known K b with
    | some v => some v
    | none => if valueSortB d then (match red K d with
      | .Boolean v => some v
      | _ => none) else none

/-- The value that the literals `K` give the condition `c`: `blkVal` for a constant, else its reduction. -/
def condVal (md : MergeDefs) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Option Bool :=
  match c with
  | .UConst _ _ => blkVal md K c
  | _ => match red K c with
    | .Boolean v => some v
    | _ => none

/-- The conditional `t` whose condition `K` decides, taken to its branch. -/
def pickTop (md : MergeDefs) (K : List (SmtTerm × Bool)) : SmtTerm → SmtTerm
  | .ite c x y => match condVal md K c with
    | some true => pickTop md K x
    | some false => pickTop md K y
    | none => .ite c x y
  | t => t

/-- The guarded definitions of `md` whose guards `K` decides true (`condVal`), as substitutions, Booleans
included. -/
def pickG (md : MergeDefs) (K : List (SmtTerm × Bool)) : List (native_String × SmtType × SmtTerm) :=
  bindsOfG (md.gd.filterMap fun d => if condVal md K d.1 = some true then some (d.2.1, d.2.2) else none)

/-- The substitutions of `md` and the guarded definitions whose guards `K` decides true, with the conditionals on
constants that `K` decides taken to their branch. -/
def pickBinds (md : MergeDefs) (K : List (SmtTerm × Bool)) : List (native_String × SmtType × SmtTerm) :=
  (md.σ ++ pickG md K).filterMap fun e =>
    let r := pickTop md K e.2.2; if plainHead r then some (e.1, e.2.1, r) else none

/-- The constant `t` that has a definition, replaced by it with the conditionals that `K` decides taken to their
branch: a merged argument that is Boolean, which `Paths.binds` leaves out. -/
def pickConst (md : MergeDefs) (K : List (SmtTerm × Bool)) (t : SmtTerm) : SmtTerm :=
  match t with
  | .UConst _ _ => match md.dl t with
    | d :: _ => if valueSortB d then pickTop md K d else t
    | [] => t
  | _ => t

/-- `t` with the definitions of `md` in place, the conditionals that `K` decides taken to their branch. -/
def pickNorm (md : MergeDefs) (K : List (SmtTerm × Bool)) (t : SmtTerm) : SmtTerm :=
  flatT (normT (pickBinds md K) (md.size + 8) (pickConst md K t))

/-- Under `K`, the call `c` is reached with the definitions in place, the conditionals that `K` decides taken to
their branch (`pickNorm`). -/
def mergeLeaf (s : CondSrc) (p : Paths) (md : MergeDefs) (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool))
    (c : SmtTerm) : Bool :=
  clashK K ||
  let f := pickNorm md K
  let K := K ++ K.map fun l => (f l.1, l.2)
  let J' := J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))
  let c' := spine (smtHead c) ((smtArgs c).map f)
  (J.any fun j => decide (j.2 = c') && decide (known K j.1 = some true)) ||
    (reachedBy p.eqs p.base p.alls J' K c' || condReached s p.eqs J' K c')

/-- In each case of the disjunction `t` that holds, its operands one by one, `leaf` accepts under the literals `K`
and those of the case (`under`, and their `nm`), given also the literals that the case adds: `t` is the definition
of a merged blocker, with the paths of the merged calls in place of their blockers. -/
def mergeCasesL (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    (leaf : List (SmtTerm × Bool) → List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) : SmtTerm → Bool
  | .or x y => mergeCasesL under nm leaf K x && mergeCasesL under nm leaf K y
  | .Boolean false => true
  | t => let K' := under t
    leaf (K ++ K' ++ K'.map fun k => (nm k.1, k.2)) ((K' ++ K'.map fun k => (nm k.1, k.2)).filter fun l => !K.contains l)

theorem mergeCasesL_congr (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    {leaf leaf' : List (SmtTerm × Bool) → List (SmtTerm × Bool) → Bool} (h : ∀ K N, leaf K N = leaf' K N)
    (K : List (SmtTerm × Bool)) (t : SmtTerm) : mergeCasesL under nm leaf K t = mergeCasesL under nm leaf' K t := by
  have : leaf = leaf' := funext fun K => funext fun N => h K N
  rw [this]

/-- The call `c` that Inox merged is reached under the literals `K`: with the conditionals that they decide taken
to their branch (`mergeLeaf`), or, up to `n` merges deep, in each case of a disjunction of the literals `new` that
`K` adds, the same under the literals of the case (`mergeCasesL`): a merged call whose branches are themselves
merged calls is split again on the disjunctions of their blockers. -/
def reachedMergedN (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))
    (c : SmtTerm) : Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool) → Bool
  | 0, K, _ => mergeLeaf s p md J K c
  | n + 1, K, new => mergeLeaf s p md J K c || new.any fun
    | (.or x y, true) => mergeCasesL p.under nm (reachedMergedN s p md nm J c n) K (.or x y)
    | _ => false

/-- `reachedMergedN`, as deep as there are definitions, on all the literals. -/
def reachedMerged (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  reachedMergedN s p md nm J c (md.size + 1) K K

/-- The operands of the disjunction `t`, nested disjunctions flattened and `false` left out: the cases that
`mergeCasesL` looks at. -/
def orLeaves : SmtTerm → List SmtTerm
  | .or x y => orLeaves x ++ orLeaves y
  | .Boolean false => []
  | t => [t]

/-- `mergeCasesL` accepts exactly where the leaf accepts in each case of the disjunction, under the literals and
those of the case (`under`, and their `nm`). -/
theorem mergeCasesL_eq_all (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    (leaf : List (SmtTerm × Bool) → List (SmtTerm × Bool) → Bool) (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    mergeCasesL under nm leaf K t = (orLeaves t).all fun u =>
      leaf (K ++ under u ++ (under u).map fun k => (nm k.1, k.2))
        ((under u ++ (under u).map fun k => (nm k.1, k.2)).filter fun l => !K.contains l) := by
  fun_induction mergeCasesL under nm leaf K t with
  | case1 x y ihx ihy => rw [orLeaves, List.all_append, ihx, ihy]
  | case2 => rfl
  | case3 t hor hf K' =>
    rw [orLeaves.eq_3 t hor hf]
    simp [K']

/-- The check of merged calls, where it doesn't split, is the leaf. -/
theorem reachedMergedN_of_leaf (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)} (c : SmtTerm) (n : Nat) (new : List (SmtTerm × Bool))
    (h : mergeLeaf s p md J K c = true) : reachedMergedN s p md nm J c n K new = true := by
  cases n <;> simp [reachedMergedN, h]

/-- **The check of merged calls accepts** the call `c` where the literals `new` make a disjunction true and the
check, a merge less deep, accepts in each of its cases, under the literals of the case, given those that it adds. -/
theorem reachedMergedN_of_cases (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) {K new : List (SmtTerm × Bool)} (c : SmtTerm) (n : Nat) {x y : SmtTerm}
    (hK : (.or x y, true) ∈ new)
    (h : ∀ u ∈ orLeaves (.or x y),
      reachedMergedN s p md nm J c n (K ++ p.under u ++ (p.under u).map fun k => (nm k.1, k.2))
        ((p.under u ++ (p.under u).map fun k => (nm k.1, k.2)).filter fun l => !K.contains l) = true) :
    reachedMergedN s p md nm J c (n + 1) K new = true := by
  unfold reachedMergedN
  rw [Bool.or_eq_true]
  refine .inr (List.any_eq_true.mpr ⟨_, hK, ?_⟩)
  show mergeCasesL p.under nm (reachedMergedN s p md nm J c n) K (.or x y) = true
  rw [mergeCasesL_eq_all, List.all_eq_true]
  exact h

/-- **The check of merged calls accepts** the call `c` where the literals `K` make a disjunction true and the leaf
accepts in each of its cases. -/
theorem reachedMerged_of_leaves (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    (J : List (SmtTerm × SmtTerm)) {K : List (SmtTerm × Bool)} (c : SmtTerm) {x y : SmtTerm}
    (hK : (.or x y, true) ∈ K)
    (h : ∀ u ∈ orLeaves (.or x y),
      mergeLeaf s p md J (K ++ p.under u ++ (p.under u).map fun k => (nm k.1, k.2)) c = true) :
    reachedMerged s p md nm J K c = true :=
  reachedMergedN_of_cases s p md nm J c md.size hK fun u hu =>
    reachedMergedN_of_leaf s p md nm J c _ _ (h u hu)

/-- `t` is a conditional. -/
def isIteB : SmtTerm → Bool
  | .ite _ _ _ => true
  | _ => false

/-- `t` may be a merged argument, or mention one: it mentions a constant that `md` binds to a conditional, or
that a guarded definition defines, or it is a constant whose first definition is a conditional (a Boolean one). -/
def mergeRel (md : MergeDefs) (t : SmtTerm) : Bool :=
  md.σ.any (fun e => isIteB e.2.2 && mentions e.1 e.2.1 t) ||
    (match t with
      | .UConst _ _ => (match md.dl t with
        | d :: _ => isIteB d
        | [] => false)
      | _ => false) ||
    md.gd.any fun d => match d.2.1 with
      | .UConst s T => mentions s T t
      | _ => false

/-- `l` is a disjunction that holds: the literal of the definition of a merged blocker. -/
def orLit (l : SmtTerm × Bool) : Bool :=
  match l with
  | (.or _ _, true) => true
  | _ => false

/-- The check of merged calls is tried for `c` under `K`: an argument of `c` may be a merged one (`mergeRel`), or
`K` has a disjunction to split (`orLit`), which a merged call with no merged argument needs. -/
def mergeGate (md : MergeDefs) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  (smtArgs c).any (mergeRel md) || K.any orLit

/-- The gate of the check of merged calls lets it run where the literals make a disjunction true. -/
theorem mergeGate_of_or (md : MergeDefs) {K : List (SmtTerm × Bool)} (c : SmtTerm) {x y : SmtTerm}
    (hK : (.or x y, true) ∈ K) : mergeGate md K c = true := by
  unfold mergeGate
  rw [Bool.or_eq_true]
  exact .inr (List.any_eq_true.mpr ⟨_, hK, rfl⟩)

/-- `enablesSemBP`, from the paths `p` and the calls `J` of the steps before the target, which
the check of the facts reads once. -/
def enablesSemBQ (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Term) (bs : List Term) :
    Bool :=
  let cs := (cands.filter fun q => decide (q.1 = __eo_to_smt c)).map (·.2)
  let J' := J ++ J.map fun j => (j.1, p.normCall j.2)
  cs.isEmpty || bs.all fun b =>
    let K := p.withNorm (p.under (__eo_to_smt b))
    let σ := Thunk.mk fun _ => gBinds p.gdefs K
    let kr := Thunk.mk fun _ => K.any fun l => gRel σ.get l.1
    cs.all fun c =>
      (J.any fun j => decide (j.2 = c) && decide (known K j.1 = some true)) ||
        ((reachedBy p.eqs p.base p.alls J' K c ||
            reachedBy p.eqs p.base p.alls J' K (p.normCall c)) ||
          (condReached s p.eqs J' K c || condReached s p.eqs J' K (p.normCall c))) ||
        (!(negLits K).isEmpty && reachedNeg s p p.norm J K c (p.normCall c)) ||
        reachedGG s p p.gdefs p.norm J K σ.get kr.get c ||
        reachedInCases s p p.norm J c 12 K ||
        (mergeGate p.mergeDefs K c && reachedMerged s p p.mergeDefs p.norm J K c)

/-- `enablesSemBQ`, where `nm` puts the definitions of `p` in place, and `J'` are the calls `J`, also
with them in place. -/
def enablesSemWith (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm)
    (J J' cands : List (SmtTerm × SmtTerm)) (c : Term) (bs : List Term) : Bool :=
  let cs := (cands.filter fun q => decide (q.1 = __eo_to_smt c)).map fun q =>
    (q.2, spine (smtHead q.2) ((smtArgs q.2).map nm))
  cs.isEmpty || bs.all fun b =>
    let K := p.under (__eo_to_smt b)
    let K := K ++ (K.map fun k => (nm k.1, k.2)).filter fun k => !K.contains k
    let σ := Thunk.mk fun _ => gBinds p.gdefs K
    let kr := Thunk.mk fun _ => K.any fun l => gRel σ.get l.1
    cs.all fun c =>
      (J.any fun j => decide (j.2 = c.1) && decide (known K j.1 = some true)) ||
        ((reachedBy p.eqs p.base p.alls J' K c.1 ||
            reachedBy p.eqs p.base p.alls J' K c.2) ||
          (condReached s p.eqs J' K c.1 || condReached s p.eqs J' K c.2)) ||
        (!(negLits K).isEmpty && reachedNeg s p nm J K c.1 c.2) ||
        reachedGG s p p.gdefs nm J K σ.get kr.get c.1 ||
        reachedInCases s p nm J c.1 12 K ||
        (mergeGate p.mergeDefs K c.1 && reachedMerged s p p.mergeDefs nm J K c.1)

theorem enablesSemWith_eq (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Term)
    (bs : List Term) :
    enablesSemWith s p p.norm J (J ++ J.map fun j => (j.1, p.normCall j.2)) cands c bs =
      enablesSemBQ s p J cands c bs := by
  simp only [enablesSemWith, enablesSemBQ, List.isEmpty_map, List.all_map]
  rfl

/-! ### Reading only the calls whose guards hold -/

/-- The calls of `J` whose guards the literals `K` make true. -/
def heldCalls (K : List (SmtTerm × Bool)) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  J.filter fun j => decide (known K j.1 = some true)

theorem any_heldCalls (K : List (SmtTerm × Bool)) (J : List (SmtTerm × SmtTerm)) (f : SmtTerm × SmtTerm → Bool) :
    (heldCalls K J).any f = J.any fun j => decide (known K j.1 = some true) && f j := List.any_filter

theorem any_heldCalls_known (K : List (SmtTerm × Bool)) (J : List (SmtTerm × SmtTerm))
    (f : SmtTerm × SmtTerm → Bool) : ((heldCalls K J).any fun j => decide (known K j.1 = some true) && f j) =
      J.any fun j => decide (known K j.1 = some true) && f j := by
  simp only [any_heldCalls, ← Bool.and_assoc, Bool.and_self]

theorem heldCalls_map (K : List (SmtTerm × Bool)) (J : List (SmtTerm × SmtTerm)) (g : SmtTerm → SmtTerm) :
    heldCalls K (J.map fun j => (j.1, g j.2)) = (heldCalls K J).map fun j => (j.1, g j.2) := List.filter_map

theorem any_same {α : Type _} {l l' : List α} (h : ∀ x, x ∈ l ↔ x ∈ l') (f : α → Bool) : l.any f = l'.any f := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact exists_congr fun x => and_congr_left fun _ => h x

/-- Which calls evaluation goes through depends on the calls of `J` whose guards hold only, in any order. -/
theorem reachedBy_held (eqs : List Equation) (base : List Term)
    (alls : List (native_String × SmtType × SmtTerm)) {J J' : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} (h : ∀ j, j ∈ J' ↔ j ∈ heldCalls K J) (c : SmtTerm) :
    reachedBy eqs base alls J' K c = reachedBy eqs base alls J K c := by
  have h : reachedBy0 eqs base alls J' K = reachedBy0 eqs base alls J K := by
    funext c
    simp only [reachedBy0, any_same h, any_heldCalls_known]
  simp only [reachedBy, h]

theorem condReached_held (s : CondSrc) (eqs : List Equation) {J J' : List (SmtTerm × SmtTerm)}
    {K : List (SmtTerm × Bool)} (h : ∀ j, j ∈ J' ↔ j ∈ heldCalls K J) (c : SmtTerm) :
    condReached s eqs J' K c = condReached s eqs J K c := by
  simp only [condReached, any_same h, any_heldCalls_known]

mutual
/-- `e` has an assumption at a place that `goesW` looks at, whatever is evaluated of it, or a `let`, whose value
`assumesCall` looks at. -/
def asmIn : Semantics.Expr → Bool
  | .Assume _ _ => true
  | .PropAssume _ b => asmIn b
  | .IfExpr c a b => asmIn c || asmIn a || asmIn b
  | .And es | .Or es => asmsIn es
  | .Not a | .UMinus a | .BVNot a | .BVUnsignedToSigned a | .BVSignedToUnsigned a
  | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a | .IntToBV _ _ a
  | .StringLength a | .IsConstructor a _ | .TupleSelect a _ | .ADTSelector a _ => asmIn a
  | .Implies a b | .Equals a b | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b
  | .LessEquals a b | .GreaterEquals a b | .BVAnd a b | .BVOr a b | .BVXor a b
  | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b | .SetAdd a b
  | .ElementOfSet a b | .SubsetOf a b | .SetUnion a b | .SetIntersection a b
  | .SetDifference a b | .MapApply a b | .StringConcat a b
  | .Division a b | .Remainder a b | .Modulo a b => asmIn a || asmIn b
  | .MapUpdated a b c | .SubString a b c => asmIn a || asmIn b || asmIn c
  | .FiniteSet es _ => asmsIn es
  | .FunctionInvocation _ _ args | .ADT _ _ args | .Tuple args => asmsIn args
  | .Application f args => asmIn f || asmsIn args
  | .Let _ _ _ => true
  | _ => false
/-- `asmIn` of one of the expressions. -/
def asmsIn : List Semantics.Expr → Bool
  | [] => false
  | e :: es => asmIn e || asmsIn es
end

section
variable {D : List Data} {S : List Sig} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)} {m : Semantics.Expr → Bool}

private theorem goes_asmIn (hm : ∀ e, asmIn e = false → m e = false) (Γ : List (Semantics.Id × Semantics.Ty)) :
    ∀ n : Nat, (∀ e, sizeOf e < n → asmIn e = false → goesW D S Γ w K m e = false) ∧
      ∀ es, sizeOf es < n → asmsIn es = false → goesAnd D S Γ w K m es = false ∧
        goesOr D S Γ w K m es = false ∧ goesAny D S Γ w K m es = false
  | 0 => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | n + 1 => by
    obtain ⟨ih, ihs⟩ := goes_asmIn hm Γ n
    refine ⟨fun e hn h => ?_, fun es hn h => ?_⟩
    · have hme := hm e h
      cases e <;> simp only [goesW] <;>
        simp only [asmIn, Bool.or_eq_false_iff, reduceCtorEq] at h <;>
        simp at hn <;>
        simp (disch := first | omega | simp only [h]) only [hme, ih, ihs, Bool.or_self, Bool.and_false]
    · cases es with
      | nil => simp [goesAnd, goesOr, goesAny]
      | cons e es =>
        simp only [asmsIn, Bool.or_eq_false_iff] at h
        simp only [List.cons.sizeOf_spec] at hn
        have h1 := ih e (by omega) h.1
        have h2 := ihs es (by omega) h.2
        simp [goesAnd, goesOr, goesAny, h1, h2]

/-- Evaluation goes through no assumption of an expression that has none. -/
theorem goesW_asmIn (hm : ∀ e, asmIn e = false → m e = false) (Γ : List (Semantics.Id × Semantics.Ty))
    (e : Semantics.Expr) (h : asmIn e = false) : goesW D S Γ w K m e = false :=
  (goes_asmIn hm Γ (sizeOf e + 1)).1 e (by omega) h

end

theorem assumesCallN_asmIn {D : List Data} {S : List Sig} {K : List (SmtTerm × Bool)} (c : SmtTerm) :
    ∀ (k : Nat) (Γ : List (Semantics.Id × Semantics.Ty)) (w τ : SmtTerm → SmtTerm) (e : Semantics.Expr),
      asmIn e = false → assumesCallN D S K c k Γ w τ e = false
  | 0, Γ, _, _, e, h => goesW_asmIn (fun e he => by cases e <;> first | rfl | simp [asmIn] at he) Γ e h
  | k + 1, Γ, _, _, e, h => goesW_asmIn (fun e he => by
      cases e <;> first | rfl | simp [asmIn] at he) Γ e h

theorem assumesCall_asmIn {D : List Data} {S : List Sig} {w : SmtTerm → SmtTerm} {K : List (SmtTerm × Bool)}
    (Γ : List (Semantics.Id × Semantics.Ty)) (c : SmtTerm) (e : Semantics.Expr)
    (h : asmIn e = false) : assumesCall D S Γ w K c e = false :=
  assumesCallN_asmIn c 1000 Γ w (fun t => t) e h

/-- What `bodyCondCalls` reads of an equation: the function that it defines, its parameters, those of its
signature and its body. -/
structure CondEq where
  head : SmtTerm
  params : List (native_String × SmtType)
  sig : List (Semantics.Id × Semantics.Ty)
  body : Semantics.Expr

/-- What `condReached` reads of the certificate: the expressions of the query and the equations whose bodies
have assumptions. -/
structure CondTab where
  src : CondSrc
  qs : List Semantics.Expr
  eqs : List CondEq

/-- `CondTab` of the equations `eqs`. -/
def CondTab.of (s : CondSrc) (eqs : List Equation) : CondTab :=
  ⟨s, s.qs.filter asmIn, (eqs.map fun e => ⟨smtHead (lhsOf e), e.params, (sigOf e).params, bodyOf e⟩).filter
    fun e => asmIn e.body⟩

/-- `condReached`, from a table that is read once. -/
def condReachedT (t : CondTab) (J : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  t.qs.any (assumesCall t.src.D t.src.S t.src.Γ (fun t => t) K c) ||
    !t.eqs.isEmpty && J.any fun j => decide (known K j.1 = some true) &&
      let h := smtHead j.2
      t.eqs.any fun e => decide (e.head = h) &&
        (assumesCall t.src.D t.src.S e.sig (substSmt (bindParams e.params (smtArgs j.2))) K c e.body &&
          paramsB e.params (smtArgs j.2))

theorem any_filter_of {α : Type _} {p f : α → Bool} (h : ∀ x, p x = false → f x = false) (l : List α) :
    (l.filter p).any f = l.any f := by
  rw [List.any_filter]
  refine congrArg l.any (funext fun x => ?_)
  cases hp : p x <;> simp [h x, hp]

theorem condReachedT_eq (s : CondSrc) (eqs : List Equation) :
    condReachedT (.of s eqs) = condReached s eqs := by
  funext J K c
  have he : ∀ j : SmtTerm × SmtTerm, ((CondTab.of s eqs).eqs.any fun e => decide (e.head = smtHead j.2) &&
      (assumesCall s.D s.S e.sig (substSmt (bindParams e.params (smtArgs j.2))) K c e.body &&
        paramsB e.params (smtArgs j.2))) = bodyCondCalls s eqs K c j.2 := fun j => by
    unfold CondTab.of
    rw [any_filter_of fun e h => by simp [assumesCall_asmIn _ _ _ h], List.any_map]
    rfl
  unfold condReachedT condReached
  refine congr (congrArg _ ?_) ?_
  · exact any_filter_of (fun q h => assumesCall_asmIn _ _ _ h) _
  · cases hE : (CondTab.of s eqs).eqs.isEmpty
    · simp only [Bool.not_false, Bool.true_and]
      exact congrArg J.any (funext fun j => congrArg _ (he j))
    · rw [List.isEmpty_iff] at hE
      simp only [Bool.not_true, Bool.false_and]
      symm
      rw [List.any_eq_false]
      intro j _
      rw [← he j, hE]
      simp

/-- `reachedRed`, where `held` gives the calls whose guards given literals make true: only these are
reduced. The calls in the conditions of assumptions are those of `cr` (`condReached`). -/
def reachedRedHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  let c := redCall nm K c
  let K' := redLits K
  let J := (held K').map fun j => (j.1, redCall nm K j.2)
  J.any (fun j => decide (j.2 = c)) || (reachedBy p.eqs p.base p.alls J K' c || cr J K' c)

theorem reachedRedHeld_eq (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    reachedRedHeld (condReached s p.eqs) p nm held K c = reachedRed s p nm J K c := by
  have h' : ∀ j, j ∈ (held (redLits K)).map (fun j => (j.1, redCall nm K j.2)) ↔
      j ∈ heldCalls (redLits K) (J.map fun j => (j.1, redCall nm K j.2)) := fun j => by
    rw [heldCalls_map, List.mem_map, List.mem_map]
    exact exists_congr fun x => and_congr_left fun _ => h _ x
  simp only [reachedRedHeld, reachedRed, reachedBy_held _ _ _ h', condReached_held _ _ h', any_same h', any_heldCalls,
    Bool.and_comm]

/-- `reachedInCases`, where `held` gives the calls whose guards given literals make true, and `under` the
literals that hold where one does (`Paths.under`). -/
def reachedInHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (c : SmtTerm) : Nat → List (SmtTerm × Bool) → Bool
  | 0, K => clashK K || reachedRedHeld cr p nm held K c
  | n + 1, K => (clashK K || reachedRedHeld cr p nm held K c) || match openCase K (redCall nm K c) with
    | none => false
    | some (x, y) => [x, y].all fun t =>
      let K' := under t
      reachedInHeld cr p under nm held c n (caseLits K (K' ++ K'.map fun k => (nm k.1, k.2)))

theorem reachedInHeld_eq (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (c : SmtTerm) : ∀ (n : Nat) (K : List (SmtTerm × Bool)),
      reachedInHeld (condReached s p.eqs) p p.under nm held c n K = reachedInCases s p nm J c n K
  | 0, K => by simp only [reachedInHeld, reachedInCases, reachedRedHeld_eq s p nm h]
  | n + 1, K => by
    simp only [reachedInHeld, reachedInCases, reachedRedHeld_eq s p nm h, reachedInHeld_eq s p nm h c n]

/-- `reachedNeg`, where `held` gives the calls whose guards given literals make true: only these are read. -/
def reachedNegHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (nm : SmtTerm → SmtTerm) (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c c' : SmtTerm) : Bool :=
  let K := withNeg K
  let on := held K
  let on' := on ++ on.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))
  clashK K || (on.any (fun j => decide (j.2 = c)) ||
    ((reachedBy p.eqs p.base p.alls on' K c || reachedBy p.eqs p.base p.alls on' K c') ||
      (cr on' K c || cr on' K c')))

theorem reachedNegHeld_eq (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (K : List (SmtTerm × Bool)) (c c' : SmtTerm) :
    reachedNegHeld (condReached s p.eqs) p nm held K c c' = reachedNeg s p nm J K c c' := by
  have h' : ∀ K j, j ∈ held K ++ (held K).map (fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))) ↔
      j ∈ heldCalls K (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))) := fun K j => by
    rw [heldCalls, List.filter_append, ← heldCalls, ← heldCalls,
      heldCalls_map K J fun t => spine (smtHead t) ((smtArgs t).map nm), List.mem_append, List.mem_append, h K j,
      List.mem_map, List.mem_map]
    exact or_congr_right (exists_congr fun x => and_congr_left fun _ => h K x)
  simp only [reachedNegHeld, reachedNeg, reachedBy_held _ _ _ (h' _), condReached_held _ _ (h' _), any_same (h _),
    any_heldCalls, Bool.and_comm]

/-- `reachedG`, where `held` gives the calls whose guards given literals make true: only these are read. -/
def reachedGHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (σ : List (native_String × SmtType × SmtTerm)) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  let f := gNorm σ nm
  let K := K ++ K.map fun l => (f l.1, l.2)
  let on := held K
  let on' := on ++ on.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))
  let c' := spine (smtHead c) ((smtArgs c).map f)
  on.any (fun j => decide (j.2 = c')) || (reachedBy p.eqs p.base p.alls on' K c' || cr on' K c')

theorem reachedGHeld_eq (s : CondSrc) (p : Paths) (gd : List (native_String × SmtType × SmtTerm)) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    reachedGHeld (condReached s p.eqs) p gd nm held K c = reachedG s p gd nm J K c := by
  have h' : ∀ (f : SmtTerm → SmtTerm) K j, j ∈ held K ++ (held K).map (fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))) ↔
      j ∈ heldCalls K (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))) := fun f K j => by
    rw [heldCalls, List.filter_append, ← heldCalls, ← heldCalls,
      heldCalls_map K J fun t => spine (smtHead t) ((smtArgs t).map f), List.mem_append, List.mem_append, h K j,
      List.mem_map, List.mem_map]
    exact or_congr_right (exists_congr fun x => and_congr_left fun _ => h K x)
  simp only [reachedGHeld, reachedG, reachedBy_held _ _ _ (h' _ _), condReached_held _ _ (h' _ _), any_same (h _),
    any_heldCalls, Bool.and_comm]

/-- `reachedGG`, where `held` gives the calls whose guards given literals make true. -/
def reachedGGHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (gd : List (SmtTerm × SmtTerm × SmtTerm)) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool))
    (σ : List (native_String × SmtType × SmtTerm)) (kr : Bool) (c : SmtTerm) : Bool :=
  !gd.isEmpty && !σ.isEmpty && ((smtArgs c).any (gRel σ) || kr) && reachedGHeld cr p σ nm held K c

theorem reachedGGHeld_eq (s : CondSrc) (p : Paths) (gd : List (SmtTerm × SmtTerm × SmtTerm)) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (K : List (SmtTerm × Bool))
    (σ : List (native_String × SmtType × SmtTerm)) (kr : Bool) (c : SmtTerm) :
    reachedGGHeld (condReached s p.eqs) p gd nm held K σ kr c = reachedGG s p gd nm J K σ kr c := by
  simp only [reachedGGHeld, reachedGG, reachedGHeld_eq s p σ nm h]

/-- `mergeLeaf`, where `held` gives the calls whose guards given literals make true: only these are read. -/
def mergeLeafHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (md : MergeDefs) (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  clashK K ||
  let f := pickNorm md K
  let K := K ++ K.map fun l => (f l.1, l.2)
  let on := held K
  let on' := on ++ on.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))
  let c' := spine (smtHead c) ((smtArgs c).map f)
  on.any (fun j => decide (j.2 = c')) || (reachedBy p.eqs p.base p.alls on' K c' || cr on' K c')

theorem mergeLeafHeld_eq (s : CondSrc) (p : Paths) (md : MergeDefs)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    mergeLeafHeld (condReached s p.eqs) p md held K c = mergeLeaf s p md J K c := by
  have h' : ∀ (f : SmtTerm → SmtTerm) K j, j ∈ held K ++ (held K).map (fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))) ↔
      j ∈ heldCalls K (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map f))) := fun f K j => by
    rw [heldCalls, List.filter_append, ← heldCalls, ← heldCalls,
      heldCalls_map K J fun t => spine (smtHead t) ((smtArgs t).map f), List.mem_append, List.mem_append, h K j,
      List.mem_map, List.mem_map]
    exact or_congr_right (exists_congr fun x => and_congr_left fun _ => h K x)
  simp only [mergeLeafHeld, mergeLeaf, reachedBy_held _ _ _ (h' _ _), condReached_held _ _ (h' _ _), any_same (h _),
    any_heldCalls, Bool.and_comm]

/-- `reachedMergedN`, where `held` gives the calls whose guards given literals make true, and `under` the literals
that hold where one does (`Paths.under`). -/
def reachedMergedHeldN (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (md : MergeDefs) (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (c : SmtTerm) :
    Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool) → Bool
  | 0, K, _ => mergeLeafHeld cr p md held K c
  | n + 1, K, new => mergeLeafHeld cr p md held K c || new.any fun
    | (.or x y, true) => mergeCasesL under nm (reachedMergedHeldN cr p md under nm held c n) K (.or x y)
    | _ => false

/-- `reachedMerged`, where `held` gives the calls whose guards given literals make true. -/
def reachedMergedHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (md : MergeDefs) (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  reachedMergedHeldN cr p md under nm held c (md.size + 1) K K

theorem reachedMergedHeldN_eq (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (c : SmtTerm) : ∀ (n : Nat) (K new : List (SmtTerm × Bool)),
      reachedMergedHeldN (condReached s p.eqs) p md p.under nm held c n K new =
        reachedMergedN s p md nm J c n K new
  | 0, K, _ => by rw [reachedMergedHeldN, reachedMergedN, mergeLeafHeld_eq s p md h]
  | n + 1, K, new => by
    have he : reachedMergedHeldN (condReached s p.eqs) p md p.under nm held c n = reachedMergedN s p md nm J c n :=
      funext fun K => funext fun N => reachedMergedHeldN_eq s p md nm h c n K N
    rw [reachedMergedHeldN, reachedMergedN, mergeLeafHeld_eq s p md h, he]

theorem reachedMergedHeld_eq (s : CondSrc) (p : Paths) (md : MergeDefs) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (K : List (SmtTerm × Bool)) (c : SmtTerm) :
    reachedMergedHeld (condReached s p.eqs) p md p.under nm held K c = reachedMerged s p md nm J K c :=
  reachedMergedHeldN_eq s p md nm h c _ K K

/-- `enablesSemWith`, where `cs` are the calls that the target starts, `held` gives the calls of the steps
before whose guards given literals make true, and `under` the literals that hold where one does: only the calls whose
guards hold are looked at. -/
def enablesSemHeld (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
    (p : Paths) (gd : List (SmtTerm × SmtTerm × SmtTerm)) (md : MergeDefs) (under : SmtTerm → List (SmtTerm × Bool))
    (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (cs : List SmtTerm) (bs : List Term) : Bool :=
  let cs := cs.map fun c => (c, spine (smtHead c) ((smtArgs c).map nm))
  cs.isEmpty || bs.all fun b =>
    let K := under (__eo_to_smt b)
    let K := K ++ (K.map fun k => (nm k.1, k.2)).filter fun k => !K.contains k
    let on := held K
    let on' := on ++ on.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))
    let σ := Thunk.mk fun _ => gBinds gd K
    let kr := Thunk.mk fun _ => K.any fun l => gRel σ.get l.1
    cs.all fun c =>
      on.any (fun j => decide (j.2 = c.1)) ||
        ((reachedBy p.eqs p.base p.alls on' K c.1 || reachedBy p.eqs p.base p.alls on' K c.2) ||
          (cr on' K c.1 || cr on' K c.2)) ||
        (!(negLits K).isEmpty && reachedNegHeld cr p nm held K c.1 c.2) ||
        reachedGGHeld cr p gd nm held K σ.get kr.get c.1 ||
        reachedInHeld cr p under nm held c.1 12 K ||
        (mergeGate md K c.1 && reachedMergedHeld cr p md under nm held K c.1)

theorem enablesSemHeld_eq (s : CondSrc) (p : Paths) (nm : SmtTerm → SmtTerm)
    {held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)} {J : List (SmtTerm × SmtTerm)}
    (h : ∀ K j, j ∈ held K ↔ j ∈ heldCalls K J) (cands : List (SmtTerm × SmtTerm)) (c : Term) (bs : List Term) :
    enablesSemHeld (condReached s p.eqs) p p.gdefs p.mergeDefs p.under nm held ((cands.filter fun q => decide (q.1 = __eo_to_smt c)).map (·.2)) bs =
      enablesSemWith s p nm J (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))) cands c bs := by
  have h' : ∀ K j, j ∈ held K ++ (held K).map (fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))) ↔
      j ∈ heldCalls K (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm))) := fun K j => by
    rw [heldCalls, List.filter_append, ← heldCalls, ← heldCalls,
      heldCalls_map K J fun t => spine (smtHead t) ((smtArgs t).map nm), List.mem_append, List.mem_append, h K j,
      List.mem_map, List.mem_map]
    exact or_congr_right (exists_congr fun x => and_congr_left fun _ => h K x)
  simp only [enablesSemHeld, enablesSemWith, List.map_map, Function.comp_def, reachedBy_held _ _ _ (h' _),
    condReached_held _ _ (h' _), reachedInHeld_eq s p nm h, reachedNegHeld_eq s p nm h, reachedGGHeld_eq s p _ nm h,
    reachedMergedHeld_eq s p _ nm h,
    any_same (h _), any_heldCalls,
    Bool.and_comm]

/-- `enablesSemHeld` reads only the equations, the base clauses and the quantifiers of the paths. -/
theorem enablesSemHeld_paths (cr : List (SmtTerm × SmtTerm) → List (SmtTerm × Bool) → SmtTerm → Bool)
     {p p' : Paths} (h1 : p.eqs = p'.eqs) (h2 : p.base = p'.base)
    (h3 : p.alls = p'.alls) (gd : List (SmtTerm × SmtTerm × SmtTerm)) (md : MergeDefs)
    (under : SmtTerm → List (SmtTerm × Bool)) (nm : SmtTerm → SmtTerm)
    (held : List (SmtTerm × Bool) → List (SmtTerm × SmtTerm)) (cs : List SmtTerm) (bs : List Term) :
    enablesSemHeld cr p gd md under nm held cs bs = enablesSemHeld cr p' gd md under nm held cs bs := by
  have h : ∀ c n K, reachedInHeld cr p under nm held c n K = reachedInHeld cr p' under nm held c n K := by
    intro c n
    induction n with
    | zero => simp only [reachedInHeld, reachedRedHeld, h1, h2, h3, implies_true]
    | succ n ih => simp only [reachedInHeld, reachedRedHeld, h1, h2, h3, ih, implies_true]
  have hn : ∀ K c c', reachedNegHeld cr p nm held K c c' = reachedNegHeld cr p' nm held K c c' := by
    intro K c c'
    simp only [reachedNegHeld, h1, h2, h3]
  have hg : ∀ K σ kr c, reachedGGHeld cr p gd nm held K σ kr c = reachedGGHeld cr p' gd nm held K σ kr c := by
    intro K σ kr c
    simp only [reachedGGHeld, reachedGHeld, h1, h2, h3]
  have hmn : ∀ c n K new, reachedMergedHeldN cr p md under nm held c n K new =
      reachedMergedHeldN cr p' md under nm held c n K new := by
    intro c n
    induction n with
    | zero => intro K new; simp only [reachedMergedHeldN, mergeLeafHeld, h1, h2, h3]
    | succ n ih =>
      intro K new
      have he : reachedMergedHeldN cr p md under nm held c n = reachedMergedHeldN cr p' md under nm held c n :=
        funext fun K => funext fun N => ih K N
      rw [reachedMergedHeldN, reachedMergedHeldN, he]
      simp only [mergeLeafHeld, h1, h2, h3]
  have hm : ∀ K c, reachedMergedHeld cr p md under nm held K c = reachedMergedHeld cr p' md under nm held K c := by
    intro K c
    simp only [reachedMergedHeld, hmn]
  simp only [enablesSemHeld, h, hn, hg, hm, h1, h2, h3]

/-- `enablesSemBQ`, reading the definitions once. -/
def enablesSemBQOnce (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm)) (c : Term)
    (bs : List Term) : Bool :=
  let σ := p.binds
  let c' := __eo_to_smt c
  enablesSemHeld (condReached s p.eqs) p p.gdefs p.mergeDefs p.under (fun t => flatT (normT σ 8 t)) (heldCalls · J)
    ((cands.filter fun q => decide (q.1 = c')).map (·.2)) bs

@[csimp] theorem enablesSemBQ_eq_once : @enablesSemBQ = @enablesSemBQOnce := by
  funext s p J cands c bs
  exact ((enablesSemHeld_eq s p _ (fun _ _ => Iff.rfl) cands c bs).trans (enablesSemWith_eq s p J cands c bs)).symm

/-- `enablesSemB`, from the paths `p0` of the certificate, which the check reads once, and what the check of the conditions of assumptions reads of it. -/
def enablesSemBP (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (c : Term) (bs : List Term) : Bool :=
  enablesSemBQ s (pathsSemP p0 cyc done) (candsOf cands cyc done) cands c bs

/-- Under each blocker of `bs`, evaluation goes through each call that `c` guards, with the
definitions and the targets of `done`, and the calls that the targets of `cyc` among them guard, or
the blocker makes one of these targets known that guards the call. The calls are compared with the
definitions of constants in place too (`Paths.normCall`), and in each case of the disjunctions that the
blocker makes true (`reachedInCases`). This may be `c` itself, as for the failure
of the postcondition of the call: it is defined to hold only where `c` does. -/
def enablesSemB (r : TermSteps) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm)
    (done : List Step) (c : Term) (bs : List Term) : Bool :=
  enablesSemBP (condSrcOf r) (pathsOf r) cands cyc done c bs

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
def enablesSemAllP (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List Step → List Term → List Step → Bool
  | _, _, [] => true
  | done, assums, st :: sts =>
    (match st with
      | .enables c bs => !bs.isEmpty && (if isCyc cyc c then
          callsBefore cands c assums && enablesSemBP s p0 cands cyc done c bs
        else termsBefore bs assums)
      | _ => true) &&
    enablesSemAllP s p0 cands cyc (done ++ [st]) (assums ++ st.clauses) sts

/-- `enablesSemAllP` from the paths of `r`, which it reads once. -/
def enablesSemAll (r : TermSteps) (cands : List (SmtTerm × SmtTerm)) (cyc : List SmtTerm) :
    List Step → List Term → List Step → Bool :=
  enablesSemAllP (condSrcOf r) (pathsOf r) cands cyc

/-- The check of the `Enables` steps of `r`, with the calls that the activation literals guard
(`callCands`): the targets are distinct, and `enablesSemAll`. -/
def enablesCheck (r : TermSteps) : Bool :=
  decide (targetsOf r.fresh).Nodup && enablesSemAll r (callCands r) (cycTargets r) [] r.base r.fresh

/-- `cyclicFactP`, from the paths `p` and the calls `J` of all the steps, which the check of the
facts reads once. -/
def cyclicFactQ (r : TermSteps) (s : CondSrc) (p : Paths) (J cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (t : Term) : Bool :=
  match t with
  | .Apply (.Apply (.UOp .imp) b) c =>
    decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) && isCyc cyc c && r.fresh.any (fun st => match st with
      | .enables c' _ => decide (c' = c)
      | _ => false) && enablesSemBQ s p J cands c [b]
  | _ => false

/-- `cyclicFactB`, from the paths `p0`, the calls `cands` and the targets `cyc` of `r`, which the
check reads once for all the facts. -/
def cyclicFactP (r : TermSteps) (s : CondSrc) (p0 : Paths) (cands : List (SmtTerm × SmtTerm))
    (cyc : List SmtTerm) (t : Term) : Bool :=
  cyclicFactQ r s (pathsSemP p0 cyc r.fresh) (candsOf cands cyc r.fresh) cands cyc t

end Inox.Rules
