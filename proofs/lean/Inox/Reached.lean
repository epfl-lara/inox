/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reach
import Inox.Quant
import Inox.Source
import Inox.Instantiate
import Inox.Entailed
import Inox.Failures
import Inox.FailTerm
import Inox.BodyInst
import Inox.SameUpTo

/-!
# An accepted certificate: the query has no solution, whatever the calls of the program

`no_solution_of_covered` of `Inox/Source.lean` assumes `Total`: every call of the program gives a
value. The models of a solution only satisfy the defining equation of a function on the arguments
where its call gives a value (`goodOn_calls`), so a certificate has to use the equations on such
calls only. It does: an instance of an equation is guarded by the activation literal of its call,
which holds only if a blocker of a path to the call does (`Step.Only` of `Inox/Extend.lean`), and
a blocker holds only where evaluation takes its path. This module checks it, and proves the
theorem without `Total`, `no_solution_of_reached`.

The check, `reachedCheck`:

- `guardedCalls` collects the pairs of an activation literal and a call that it guards
  (`Paths.guards`): the literal has blockers, and for each of them, evaluation goes through the
  call (`reachedBy`) under the literals that the blocker makes known, with the definitions of the
  constants they mention (`closeK`) and what the base makes known. Evaluation goes through a call
  when a base clause reaches it (`reaches` of `Inox/Reach.lean`), or when the body of a call
  already guarded, whose guard is known, reaches it with the arguments of that call for its
  parameters (`reachesBody`); where the check takes lambdas as the closures of their bodies,
  `guardedCallsL` adds the calls that the body of a lambda reaches at an application of its
  dispatcher that evaluation goes through (`reachesLam`);
- `reachedCovered` accepts a fact that holds without the defining equations (`TermSteps.covered`
  with no equation), or that is an instance of a defining equation guarded by the literal that
  guards its call (`guardedEq`), or that states an assumption that the body of a guarded call
  goes through, such as its precondition, or that a divisor of it is not zero, under literals
  that make the guard of the call true (`Paths.assumed`, with the bodies read with their
  assumptions, `bodyOf`), or the same of an expression of the query (`Paths.assumedQuery`, with
  the query read with its assumptions, `TermSteps.query`), as it is or once the definitions of
  the local symbols of its instance are in place, or that is an instance of a universal
  quantifier that the query assumes (`Paths.instQuery`), or that follows from the clauses of the
  steps and the facts that it accepts otherwise (`entailedBy` of `Inox/Entailed.lean`);
- `apart`: no fresh symbol is a function of the program or a variable of the query, so that
  reinterpreting one keeps the models where the calls and the variables agree.

The models are those of `Agrees`: the calls of the program and the variables of the query have
their values. The intended model of a solution is one, the steps keep them, and each fact that
the check accepts holds in those that satisfy the clauses of the steps (`holds_reachedCovered`):
by induction along `guardedCalls`, a guard that holds implies that its call gives a value
(`inv_calls`), by `called_of_reaches` and `called_of_call`, and the assumptions that the call
goes through hold (`assumed_of_call`).

`inox-check` doesn't run this check: like `sourceCheck`, it is defined over the semantics, in the
verification package.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-! ## The check -/

/-- The function of an application. -/
def smtHead : SmtTerm → SmtTerm
  | .Apply f _ => smtHead f
  | t => t

/-- The literals that those of `K` make known, given the definitions `defs` of constants: those
of the definition of each constant that is true, and so on, `n` times. -/
def closeK (defs : List (SmtTerm × SmtTerm)) : Nat → List (SmtTerm × Bool) →
    List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    K ++ closeK defs n (K.flatMap fun p =>
      if p.2 then (defs.filter fun d => decide (d.1 = p.1)).flatMap fun d => lits d.2 true
      else [])

/-- The number of constructors of a datatype. -/
def ctorCount : SmtDatatype → Nat
  | .null => 0
  | .sum _ d => ctorCount d + 1

/-- The literals that make the tester of the one constructor of `x` that the literals `K` don't
make false true, where they make the testers of all the others false. -/
def testerUnits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  (K.filterMap fun p => match p with
    | (.Apply (.DtTester s dd _) x, false) =>
      if __smtx_typeof x = .Datatype s dd then
        match (List.range (ctorCount (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd))).filter
            fun j => !K.contains (.Apply (.DtTester s dd j) x, false) with
        | [j] => some (.Apply (.DtTester s dd j) x, true)
        | _ => none
      else none
    | _ => none)

/-- Evaluating the call `c'` goes through the call `c`, under the literals `K`: the body of the
equation of the function of `c'`, with the arguments of `c'` for its parameters, reaches `c`. -/
def reachesBody (eqs : List Equation) (K : List (SmtTerm × Bool)) (c c' : SmtTerm) : Bool :=
  eqs.any fun e => match __eo_to_smt e.term with
    | .eq lhs rhs =>
      decide (smtHead lhs = smtHead c') && paramsB e.params (smtArgs c') &&
        reachesW (substSmt (bindParams e.params (smtArgs c'))) K c true rhs
    | _ => false

/-- Evaluation goes through the call `c`, under the literals `K`: a base clause reaches it, or a
call of `J` whose guard `K` makes true does. -/
def reachedBy (eqs : List Equation) (base : List Term) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  base.any (fun t => reaches K c true (__eo_to_smt t)) ||
    J.any fun p => decide (known K p.1 = some true) && reachesBody eqs K c p.2

/-- What the check reads from the steps: the base clauses, the definitions of constants, the
activation literals with their blockers, and the literals that the base makes known. -/
structure Paths where
  eqs : List Equation
  base : List Term
  defs : List (SmtTerm × SmtTerm)
  enab : List (SmtTerm × List SmtTerm)
  K0 : List (SmtTerm × Bool)

/-- The activation literals that have one blocker, with it: they hold only where it does. -/
def Paths.ones (p : Paths) : List (SmtTerm × SmtTerm) :=
  p.enab.filterMap fun q => match q.2 with
    | [b] => some (q.1, b)
    | _ => none

/-- The literals that the Boolean `g` makes known, when it is true: those of `g`, of the
definitions of the constants that they make true and of the only blockers of the activation
literals that they make true (`closeK`, `Paths.ones`), those of the base, and the testers that
they leave as the only possible ones (`testerUnits`). -/
def Paths.under (p : Paths) (g : SmtTerm) : List (SmtTerm × Bool) :=
  let K := closeK (p.defs ++ p.ones) (p.defs.length + p.ones.length) (lits g true) ++ p.K0
  K ++ testerUnits K

/-- The activation literal `d` guards the call `c`: it has blockers, and under each, with the
literals that its definition makes known, evaluation goes through `c`. -/
def Paths.guards (p : Paths) (J : List (SmtTerm × SmtTerm)) (d c : SmtTerm) : Bool :=
  p.enab.any fun q => decide (q.1 = d) && !q.2.isEmpty && q.2.all fun b =>
    reachedBy p.eqs p.base J (p.under b) c

/-- The pairs of `cands` of an activation literal and a call that it guards, each given those
before it. -/
def Paths.calls (p : Paths) (cands : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  cands.foldl (fun J q => if p.guards J q.1 q.2 then q :: J else J) []

/-- The left side of an equation. -/
def lhsOf (e : Equation) : SmtTerm :=
  match __eo_to_smt e.term with
  | .eq lhs _ => lhs
  | t => t

/-- `(=> g (= lhs rhs))` is an instance of a defining equation of `eqs` guarded by a Boolean that
guards its call in `J`. -/
def guardedEq0 (eqs : List Equation) (J : List (SmtTerm × SmtTerm)) (g lhs rhs : SmtTerm) : Bool :=
  decide (__smtx_typeof g = .Bool) && J.contains (g, lhs) &&
    eqs.any fun e => eqInstB e (.eq lhs rhs) (smtArgs lhs) &&
      decide (smtHead (lhsOf e) = smtHead lhs)

/-- `φ` is `(=> g (= lhs rhs))`, an instance of a defining equation of `eqs` guarded by a Boolean
that guards its call in `J`, or `(=> g (=> h (= lhs rhs)))`, the same instance that also only
holds unless the call fails, as Inox states it where bodies may fail. -/
def guardedEq (eqs : List Equation) (J : List (SmtTerm × SmtTerm)) : SmtTerm → Bool
  | .imp g (.eq lhs rhs) => guardedEq0 eqs J g lhs rhs
  | .imp g (.imp h (.eq lhs rhs)) =>
    decide (__smtx_typeof h = .Bool) && guardedEq0 eqs J g lhs rhs
  | _ => false

/-- `e` is an expression whose evaluation gives a value wherever its variables have values: it
has no call, no assumption and no division. -/
def totalB : Expr → Bool
  | .Variable _ | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Plus a b | .Minus a b | .Times a b => totalB a && totalB b
  | .UMinus a => totalB a
  | _ => false

/-- `T` is the type of the integers or of the Booleans. -/
def intBool : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- The first parameter of the equation `e` is the constant of a variable of the query `Γ`. -/
def lamVarB (D : List Data) (Γ : List (Id × Ty)) (e : Equation) : Bool :=
  match e.params with
  | (l, T) :: _ => Γ.any fun q => match Γ.lookup q.1 with
    | some B => decide (nm q.1 = l ∧ trT D B = T)
    | none => false
  | [] => false

/-- `φ` is `(=> g (= c rhs))`, an instance of an equation of `Ls` of the applications of a lambda,
which its dispatch function states, whose body gets a value wherever its variables have values
and whose first parameter is the constant of the lambda, a variable of the query `Γ`, at the call
`c` of the dispatch function to that constant, which evaluation goes through under the literals
that `g` makes known. -/
def Paths.lamEq0 (p : Paths) (D : List Data) (Γ : List (Id × Ty)) (J : List (SmtTerm × SmtTerm))
    (Ls : List Equation) : SmtTerm → Bool
  | .imp g (.eq lhs rhs) =>
    decide (__smtx_typeof g = .Bool) && reachedBy p.eqs p.base J (p.under g) lhs &&
      Ls.any fun e => eqInstB e (.eq lhs rhs) (smtArgs lhs) &&
        decide (smtHead (lhsOf e) = smtHead lhs) && lamVarB D Γ e &&
        totalB (bodyOf e) && intBool (sigOf e).ret &&
        match e.params, smtArgs lhs with
        | (l, T) :: _, u :: _ => decide (u = .UConst l T)
        | _, _ => false
  | _ => false

/-- `Paths.lamEq0`, or the same instance that also only holds unless the application fails:
`(=> g (=> h (= c rhs)))`, as Inox states it where bodies may fail. -/
def Paths.lamEq (p : Paths) (D : List Data) (Γ : List (Id × Ty)) (J : List (SmtTerm × SmtTerm))
    (Ls : List Equation) (φ : SmtTerm) : Bool :=
  p.lamEq0 D Γ J Ls φ || match φ with
    | .imp g (.imp h ψ) => decide (__smtx_typeof h = .Bool) && p.lamEq0 D Γ J Ls (.imp g ψ)
    | _ => false

/-- `φ` is `(=> g (= c rhs))`, an instance of an equation of `Lc` of the applications of a lambda
at the call `c` of the dispatcher to the constant of the lambda, the first parameter of the
equation, which evaluation goes through under the literals that `g` makes known. -/
def Paths.lamClos0 (p : Paths) (J : List (SmtTerm × SmtTerm)) (Lc : List Equation) :
    SmtTerm → Bool
  | .imp g (.eq lhs rhs) =>
    decide (__smtx_typeof g = .Bool) && reachedBy p.eqs p.base J (p.under g) lhs &&
      Lc.any fun e => eqInstB e (.eq lhs rhs) (smtArgs lhs) &&
        decide (smtHead (lhsOf e) = smtHead lhs) &&
        match e.params, smtArgs lhs with
        | (l, T) :: _, u :: _ => decide (u = .UConst l T)
        | _, _ => false
  | _ => false

/-- `Paths.lamClos0`, or the same instance that also only holds unless the application fails:
`(=> g (=> h (= c rhs)))`. -/
def Paths.lamClos (p : Paths) (J : List (SmtTerm × SmtTerm)) (Lc : List Equation)
    (φ : SmtTerm) : Bool :=
  p.lamClos0 J Lc φ || match φ with
    | .imp g (.imp h ψ) => decide (__smtx_typeof h = .Bool) && p.lamClos0 J Lc (.imp g ψ)
    | _ => false

/-- A definition makes `c` the application `(F l us)` of a function `F` of `S` that says where
the applications of function values fail, at the arguments of a call `(A l us)` of the dispatcher
`A` of `S` of these function values that evaluation goes through under the literals `K`. -/
def Paths.failsAt (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  p.defs.any fun d => decide (d.1 = c) && decide (spine (smtHead d.2) (smtArgs d.2) = d.2) &&
    S.any fun sF => sF.fail && decide (smtHead d.2 = .UConst (nm sF.name) (sF.toDef D).ty) &&
      S.any fun s => s.app && tysBeq (sF.params.map Prod.snd) (s.params.map Prod.snd) &&
        reachedBy p.eqs p.base J K (spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs d.2))

/-- `φ` is `(=> g (not c))` or `(not c)`, where `c` is whether an application of a function value
that evaluation goes through, under the literals that `g` makes known, fails (`Paths.failsAt`):
the application has a value, so it doesn't fail. -/
def Paths.unreach (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) :
    SmtTerm → Bool
  | .imp g (.not c) => decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof c = .Bool) &&
      p.failsAt D S J (p.under g) c
  | .not c => p.failsAt D S J (p.under (.Boolean true)) c
  | _ => false

/-- The guard and the call of a guarded equality. -/
def candOf : SmtTerm → Option (SmtTerm × SmtTerm)
  | .imp g (.eq lhs _) => some (g, lhs)
  | .imp g (.imp _ (.eq lhs _)) => some (g, lhs)
  | _ => none

/-- The clauses of the instances, with the definitions of their local symbols that are clauses of
the fresh-symbol steps in place of the symbols, paired with the clauses. -/
def substituted (r : TermSteps) : List (Term × SmtTerm) :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  r.instances.flatMap fun (defs, cs) =>
    let σ := (defs.filter ctx.contains).filterMap defBinding
    (cs.filter fun c => substB σ (__eo_to_smt c)).map fun c => (c, subst2 σ (__eo_to_smt c))

/-- `t` with the right sides of the definitions `ρ` in place of their constants. -/
def replaceConsts (ρ : List (Term × Term)) : Term → Term
  | t@(.UConst _ _) => (ρ.lookup t).getD t
  | .Apply f a => .Apply (replaceConsts ρ f) (replaceConsts ρ a)
  | t => t

/-- `substituted`, with each clause also with the definitions in place as a term of Eo, which is
the substituted clause where its translation is. -/
def substitutedE (r : TermSteps) : List (Term × SmtTerm × Term) :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  r.instances.flatMap fun (defs, cs) =>
    let ds := defs.filter ctx.contains
    let σ := ds.filterMap defBinding
    let ρ := ds.filterMap fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) rhs => some (v, rhs)
      | _ => none
    (cs.filter fun c => substB σ (__eo_to_smt c)).map fun c =>
      (c, subst2 σ (__eo_to_smt c), replaceConsts ρ c)

theorem substitutedE_sub {r : TermSteps} {q : Term × SmtTerm × Term} (hq : q ∈ substitutedE r) :
    (q.1, q.2.1) ∈ substituted r := by
  simp only [substitutedE, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨dc, hdc, c, hc, rfl⟩ := hq
  simp only [substituted, List.mem_flatMap, List.mem_map]
  exact ⟨dc, hdc, c, hc, rfl⟩

/-- The definitions that the clauses of every instance may mention, among the clauses of the
fresh-symbol steps, as bindings. -/
def sharedBindings (r : TermSteps) : List (native_String × SmtType × SmtTerm) :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  (r.shared.filter ctx.contains).filterMap defBinding

/-- What `Paths` reads from the steps of `r`: a definition is read with the shared definitions in
place, as the clauses of the instances are. -/
def pathsOf (r : TermSteps) : Paths where
  eqs := r.equations
  base := r.base
  defs := r.fresh.filterMap fun st => match st with
    | .define c rhs =>
      some (__eo_to_smt c, if noBinder (__eo_to_smt rhs) then
        substSmt (sharedBindings r) (__eo_to_smt rhs) else __eo_to_smt rhs)
    | _ => none
  enab := r.fresh.filterMap fun st => match st with
    | .enables c bs => some (__eo_to_smt c, bs.map __eo_to_smt)
    | _ => none
  K0 := r.baseLits

/-- The calls that the activation literals of `r` guard, among those of its facts and of the
clauses of its instances. -/
def guardedCalls (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  (pathsOf r).calls
    (r.facts.filterMap (fun t => candOf (__eo_to_smt t)) ++
      (substituted r).filterMap fun q => candOf q.2)

/-- The applications in the term `t`. -/
def appTerms : SmtTerm → List SmtTerm
  | .Apply f a => .Apply f a :: (appTerms f ++ appTerms a)
  | .and x y | .or x y | .eq x y | .imp x y | .plus x y | .neg x y | .mult x y | .lt x y
  | .leq x y | .gt x y | .geq x y => appTerms x ++ appTerms y
  | .not x | .uneg x => appTerms x
  | .ite c a b => appTerms c ++ appTerms a ++ appTerms b
  | _ => []

/-- Evaluating the application `t` of the dispatcher to the lambda of the equation `e` goes
through the call `c`, under the literals `K`: the function value of `t` is the constant of the
lambda, the first parameter of `e`, or `K` makes them equal, and the body of the lambda, with the
arguments of `t` for its parameters, reaches `c`. -/
def reachesLam (D : List Data) (K : List (SmtTerm × Bool)) (c : SmtTerm) (e : Equation)
    (t : SmtTerm) : Bool :=
  match (sigOf e).params, smtArgs t, __eo_to_smt e.term with
  | (l, C) :: _, u :: us, .eq _ rhs =>
    decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
      paramsB e.params (.UConst (nm l) (trT D C) :: us) &&
      (decide (u = .UConst (nm l) (trT D C)) ||
        decide (known K (.eq (.UConst (nm l) (trT D C)) u) = some true) ||
        decide (known K (.eq u (.UConst (nm l) (trT D C))) = some true)) &&
      reachesW (substSmt (bindParams e.params (.UConst (nm l) (trT D C) :: us))) K c true rhs
  | _, _, _ => false

/-- `Paths.guards`, where evaluation also goes through the calls of the bodies of the lambdas of
`Lc` at the applications `ts` of their dispatchers that it goes through. -/
def Paths.guardsL (p : Paths) (D : List Data) (Lc : List Equation) (ts : List SmtTerm)
    (J : List (SmtTerm × SmtTerm)) (d c : SmtTerm) : Bool :=
  p.enab.any fun q => decide (q.1 = d) && !q.2.isEmpty && q.2.all fun b =>
    reachedBy p.eqs p.base J (p.under b) c ||
      Lc.any fun e => ts.any fun t =>
        reachesLam D (p.under b) c e t && reachedBy p.eqs p.base J (p.under b) t

/-- The pairs of `J0` and those of `cands` of an activation literal and a call that it guards
(`Paths.guardsL`), each given those before it. -/
def Paths.callsL (p : Paths) (D : List Data) (Lc : List Equation) (ts : List SmtTerm)
    (J0 cands : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  cands.foldl (fun J q => if !J.contains q && p.guardsL D Lc ts J q.1 q.2 then q :: J else J) J0

/-- The applications of the dispatchers of the lambdas of `Lc` in the definitions, the facts and
the base clauses of `r`. -/
def lamApps (r : TermSteps) (D : List Data) (Lc : List Equation) : List SmtTerm :=
  (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms ++
      (r.base.map __eo_to_smt).flatMap appTerms).filter
    fun t => Lc.any fun e =>
      decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups

/-- `guardedCalls`, with the calls that the bodies of the lambdas of `Lc` make, where the check
takes them as the closures of their bodies. -/
def guardedCallsL (r : TermSteps) (D : List Data) (Lc : List Equation) :
    List (SmtTerm × SmtTerm) :=
  if Lc.isEmpty then guardedCalls r
  else (pathsOf r).callsL D Lc (lamApps r D Lc) (guardedCalls r)
    (r.facts.filterMap (fun t => candOf (__eo_to_smt t)) ++
      (substituted r).filterMap fun q => candOf q.2)

/-- Evaluating the call `c'` goes through an assumption whose term is `ψ`, or a division whose
divisor `d` makes `ψ` be `(not (= d 0))`, under the literals `K`: the body read from the equation
of the function of `c'` has it, with the arguments of `c'` for its parameters. -/
def assumesBody (D : List Data) (S : List Sig) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (ψ c' : SmtTerm) : Bool :=
  eqs.any fun e => decide (smtHead (lhsOf e) = smtHead c') && paramsB e.params (smtArgs c') &&
    assumesW D S (sigOf e).params (substSmt (bindParams e.params (smtArgs c'))) K ψ (bodyOf e) &&
    noBinder ψ

/-- `φ` is `(=> g ψ)`, where `ψ` is an assumption that the evaluation of a call of `J` goes
through, under the literals that `g` makes known, which make the guard of the call true: a
precondition of the call, another assumption of its body, or that a divisor of it is not zero. -/
def Paths.assumed (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) :
    SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      J.any fun q =>
        decide (known (p.under g) q.1 = some true) &&
          assumesBody D S p.eqs (p.under g) ψ q.2
  | _ => false

/-- The assumptions at the top of a body. -/
def topAssumes : Expr → List Expr
  | .Assume p b => p :: topAssumes b
  | _ => []

/-- `ψ` is the instance at a constant `k` of a universal quantifier that the evaluation of the call
`c'` goes through, under the literals `K`, as an assumption at the top of the body read from the
equation of the function of `c'`, with the arguments of `c'`, which have no variables, for its
parameters: the term of the quantifier is `(not (exists s T (not b)))`, and `ψ` is `b` with `k`
for the variable `s` (`substVar`). -/
def bodyInstB (D : List Data) (S : List Sig) (eqs : List Equation) (K : List (SmtTerm × Bool))
    (ψ c' : SmtTerm) : Bool :=
  (smtArgs c').all noVarB && eqs.any fun e =>
    decide (smtHead (lhsOf e) = smtHead c') && paramsB e.params (smtArgs c') &&
      (topAssumes (bodyOf e)).any fun a =>
        let σ := bindParams e.params (smtArgs c')
        let φ := substSmt σ (tr D S (sigOf e).params a)
        assumesW D S (sigOf e).params (substSmt σ) K φ (bodyOf e) &&
          match φ with
          | .not (.exists s T (.not b)) => (consts ψ).any fun kc =>
            paramsB ((s, T) :: e.params) (.UConst kc.1 kc.2 :: smtArgs c') &&
              decide (ψ = substVar s T (.UConst kc.1 kc.2) b)
          | _ => false

/-- `φ` is `(=> g ψ)`, or `(=> g (=> h ψ))`, where `ψ` is an instance of a universal quantifier
that a body assumes (`bodyInstB`), where the evaluation of a call of `J` goes through it, under
the literals that `g` makes known, which make the guard of the call true. -/
def Paths.bodyInst (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) :
    SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      J.any fun q =>
        decide (known (p.under g) q.1 = some true) &&
          (bodyInstB D S p.eqs (p.under g) ψ q.2 || match ψ with
            | .imp h ψ' => decide (__smtx_typeof h = .Bool) &&
                bodyInstB D S p.eqs (p.under g) ψ' q.2
            | _ => false)
  | _ => false

/-! ## Refined results of free functions -/

/-- A refinement of the results of the function `g`: of its calls to values of its parameters
`xs` that give the value `y`, the predicate `p` holds, where the value of the parameter `x` of
`guard`, if any, is that of the function of no parameters `h` of `guard`. -/
structure ResultRef where
  g : Id
  xs : List Id
  y : Id
  guard : Option (Id × Id)
  p : Expr

/-- The value of the predicate `e` where the variables have the values `ρ`: of comparisons of
integers, negations and literals, as `peval`. -/
def pevalE (ρ : List (Id × Value)) : Expr → Option Value
  | .IntegerLiteral i => some (.IntV i)
  | .BooleanLiteral b => some (.BoolV b)
  | .Variable x => ρ.lookup x
  | .LessThan a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (decide (m < k)))
    | _, _ => none
  | .GreaterThan a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (decide (k < m)))
    | _, _ => none
  | .LessEquals a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (!decide (k < m)))
    | _, _ => none
  | .GreaterEquals a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (!decide (m < k)))
    | _, _ => none
  | .Not a => match pevalE ρ a with
    | some (.BoolV b) => some (.BoolV !b)
    | _ => none
  | _ => none

/-- The term of the predicate `e` where the variables are the terms `σ`. -/
def trP (σ : List (Id × SmtTerm)) : Expr → SmtTerm
  | .IntegerLiteral i => .Numeral i
  | .BooleanLiteral b => .Boolean b
  | .Variable x => (σ.lookup x).getD (.Boolean false)
  | .LessThan a b => .lt (trP σ a) (trP σ b)
  | .GreaterThan a b => .gt (trP σ a) (trP σ b)
  | .LessEquals a b => .leq (trP σ a) (trP σ b)
  | .GreaterEquals a b => .geq (trP σ a) (trP σ b)
  | .Not a => .not (trP σ a)
  | _ => .Boolean false

/-- The refinements `Rr` hold of the calls of the functions of `S` to values of the types of
their parameters that give values: those of their functions of no parameters that their guards
name give values too. -/
def RrOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Rr : List ResultRef) : Prop :=
  ∀ e ∈ Rr, ∀ s ∈ S, s.name = e.g → ∀ n vs v,
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n e.g [] [] vs = .Ok v → vs.length = e.xs.length →
    match e.guard with
    | some (x, h) => (∃ m w, fcall G O P m h [] [] [] = .Ok w) ∧
        ∀ m w, fcall G O P m h [] [] [] = .Ok w → ∀ w', (e.xs.zip vs).lookup x = some w' →
          trV D w' = trV D w → pevalE (e.xs.zip vs ++ [(e.y, v)]) e.p = some (.BoolV true)
    | none => pevalE (e.xs.zip vs ++ [(e.y, v)]) e.p = some (.BoolV true)

/-- The guard of `e` holds of the arguments `us`: the argument of its parameter is the call of
its function of no parameters. -/
def guardB (D : List Data) (S : List Sig) (e : ResultRef) (us : List SmtTerm) : Bool :=
  match e.guard with
  | none => true
  | some (x, h) => match (e.xs.zip us).lookup x, findSig S h with
    | some u, some s => decide (s.params = [] ∧ u = .UConst (nm h) (s.toDef D).ty)
    | _, _ => false

/-- `φ` is `(=> g ψ)`, where `ψ` is the refinement of `Rr` of the result of a call `c`, which a
definition `(= d c)` names, that the evaluation goes through under the literals that `g` makes
known, of `c` or of `d`. -/
def Paths.refined (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm))
    (Rr : List ResultRef) : SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      Rr.any fun e => p.defs.any fun d =>
        let us := smtArgs d.2
        (match smtHead d.2 with
          | .UConst f _ => decide (f = nm e.g)
          | _ => false) &&
        decide (us.length = e.xs.length) && guardB D S e us &&
        (decide (ψ = trP (e.xs.zip us ++ [(e.y, d.2)]) e.p) ||
          decide (__smtx_typeof d.1 ≠ .None ∧ __smtx_typeof d.1 ≠ .RegLan ∧
            ψ = trP (e.xs.zip us ++ [(e.y, d.1)]) e.p)) &&
        reachedBy p.eqs p.base J (p.under g) d.2
  | _ => false

/-- A refinement of the results of the function `g` at an applied code: of its calls to values of
its parameters `xs` that give the value `y`, the predicate `p` holds, where the value of the
parameter `x` is that of the variable `z` of the query, or that of a call of the first function of
`hs` whose first argument is that of a call of the next one, and so on down to the value of `z`:
the application of a function value of a variable to arguments may give a function value, whose
application gives one again, as many times as `hs` has functions. -/
structure AppRef where
  g : Id
  xs : List Id
  y : Id
  x : Id
  hs : List Id
  z : Id
  p : Expr
  /-- The predicate of the values of the parameters under which `p` holds, where there is one. -/
  d : Option Expr := none
  /-- The variables of the query whose values the predicates mention too, under the names they
  have there. -/
  os : List (Id × Id) := []

/-- The values `ρo` are those of the variables of the query that `os` names. -/
def OuterV (env : Env) (os : List (Id × Id)) (ρo : List (Id × Value)) : Prop :=
  List.Forall₂ (fun o q => q.1 = o.1 ∧ lookup_var (env_vars env) o.2 = .Ok q.2) os ρo

/-- The constants of the variables of the query that `os` names. -/
def outerTerms (D : List Data) (Γ : List (Id × Ty)) (os : List (Id × Id)) :
    List (Id × SmtTerm) :=
  os.map fun o => (o.1, match Γ.lookup o.2 with
    | some T => SmtTerm.UConst (nm o.2) (trT D T)
    | none => .Boolean false)

/-- The value `w` is that of the variable `z` of the query, or that of a call of the first
function of the chain whose first argument is such a value of the rest of the chain, as the
terms have them (`trV`). -/
def ChainV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (env : Env)
    (z : Id) : List Id → Value → Prop
  | [], w => ∃ w0, lookup_var (env_vars env) z = .Ok w0 ∧ trV D w = trV D w0
  | h :: hs, w => ∃ sh ∈ S, sh.name = h ∧ ∃ m w0' ws w1,
      List.Forall₂ (HasV D) (w0' :: ws) (sh.params.map Prod.snd) ∧
      fcall G O P m h [] [] (w0' :: ws) = .Ok w1 ∧ trV D w = trV D w1 ∧
      ChainV G O P D S env z hs w0'

theorem chainV_congr {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {env : Env} {z : Id} : ∀ {hs : List Id} {a b : Value},
      ChainV G O P D S env z hs a → trV D a = trV D b → ChainV G O P D S env z hs b
  | [], _, _, ⟨w0, h0, h1⟩, hab => ⟨w0, h0, hab.symm.trans h1⟩
  | _ :: _, _, _, ⟨sh, hsh, hn, m, w0', ws, w1, hvs, hw, h1, hc⟩, hab =>
    ⟨sh, hsh, hn, m, w0', ws, w1, hvs, hw, hab.symm.trans h1, hc⟩

/-- The refinements `Ra` hold of the calls of the functions of `S` in the environment `env` of
the variables of the query: the variable `z` of each has a value, and of the calls of `g` where
the argument of `x` is a value of its chain from that variable (`ChainV`), `p` holds. -/
def RaOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (env : Env)
    (Ra : List AppRef) : Prop :=
  ∀ e ∈ Ra, (∃ w0, lookup_var (env_vars env) e.z = .Ok w0) ∧ ∃ ρo, OuterV env e.os ρo ∧
    ∀ s ∈ S, s.name = e.g → ∀ n vs v,
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
    fcall G O P n e.g [] [] vs = .Ok v → vs.length = e.xs.length →
    ∀ w', (e.xs.zip vs).lookup e.x = some w' → ChainV G O P D S env e.z e.hs w' →
      (∀ q, e.d = some q → ∃ b, pevalE (e.xs.zip vs ++ ρo) q = some (.BoolV b)) ∧
      ((∀ q, e.d = some q → pevalE (e.xs.zip vs ++ ρo) q = some (.BoolV true)) →
        pevalE (e.xs.zip vs ++ (e.y, v) :: ρo) e.p = some (.BoolV true))

theorem raOk_nil (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (env : Env) : RaOk G O P D S env [] := fun _ he => by cases he

/-- `ψ` is the refinement `t2` of the result of a call, or `t1` of the constant `c` that names
it, or the equality with one of them of a constant that the literals `K` make true, as the
definition of a typing that is true. -/
def refForm (K : List (SmtTerm × Bool)) (c t2 t1 : SmtTerm) (ψ : SmtTerm) : Bool :=
  let base := fun φ => decide (φ = t2) ||
    decide (__smtx_typeof c ≠ .None ∧ __smtx_typeof c ≠ .RegLan ∧ φ = t1)
  base ψ || match ψ with
    | .eq b φ => decide (known K b = some true) && base φ
    | _ => false

/-- `ψ` is what `refForm` accepts, under the predicate `δ` of the arguments of the call where the
refinement has one: `(or (not δ) φ)`, the form of an implication of which `entailedBy` makes
`φ` known where `δ` is. -/
def domForm (K : List (SmtTerm × Bool)) (c t2 t1 : SmtTerm) (δ : Option SmtTerm)
    (ψ : SmtTerm) : Bool :=
  match δ with
  | none => refForm K c t2 t1 ψ
  | some δ => match ψ with
    | .or (.not δ') φ => decide (δ' = δ) && decide (__smtx_typeof φ = .Bool) && refForm K c t2 t1 φ
    | _ => false

/-- The term `u` is the constant of the variable `z` of the query `Γ`, or a term that the
literals `K` make equal to it, or a call of the first function of the chain that `reach` accepts,
whose first argument is such a term of the rest of the chain. -/
def chainB (reach : SmtTerm → Bool) (K : List (SmtTerm × Bool)) (D : List Data)
    (Γ : List (Id × Ty)) (z : Id) : List Id → SmtTerm → Bool
  | [], u => match Γ.lookup z with
    | some A => decide (u = .UConst (nm z) (trT D A)) ||
      decide (known K (.eq (.UConst (nm z) (trT D A)) u) = some true)
    | none => false
  | h :: hs, u =>
    (match smtHead u with
      | .UConst f _ => decide (f = nm h)
      | _ => false) && reach u &&
    match smtArgs u with
    | zc :: _ => chainB reach K D Γ z hs zc
    | [] => false

/-- `φ` is `(=> g ψ)`, where `ψ` is the refinement of `Ra` of the result of a call `c`, which a
definition `(= d c)` names, that the evaluation goes through under the literals that `g` makes
known, whose argument of the parameter of the refinement is the constant of its variable of the
query `Γ`, or a chain of calls of its functions down to it, which the evaluation goes through too
(`chainB`, `refForm`). -/
def Paths.refinedA (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (J : List (SmtTerm × SmtTerm)) (Ra : List AppRef) : SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      Ra.any fun e => p.defs.any fun d =>
        let us := smtArgs d.2
        (match smtHead d.2 with
          | .UConst f _ => decide (f = nm e.g)
          | _ => false) &&
        decide (us.length = e.xs.length) &&
        (match (e.xs.zip us).lookup e.x with
          | some u => chainB (reachedBy p.eqs p.base J (p.under g)) (p.under g) D Γ e.z e.hs u
          | none => false) &&
        e.os.all (fun o => (Γ.lookup o.2).isSome) &&
        domForm (p.under g) d.1 (trP (e.xs.zip us ++ (e.y, d.2) :: outerTerms D Γ e.os) e.p)
          (trP (e.xs.zip us ++ (e.y, d.1) :: outerTerms D Γ e.os) e.p)
          (e.d.map (trP (e.xs.zip us ++ outerTerms D Γ e.os))) ψ &&
        reachedBy p.eqs p.base J (p.under g) d.2
  | _ => false

/-- `φ` is `(=> g ψ)`, where `ψ` is an assumption that the evaluation of an expression of the
query `qs` goes through, or that a divisor of it is not zero, under the literals that `g` makes
known. Unless the program has no refinements (`plain`), `ψ` is not a quantifier, whose term
agrees with it only there. -/
def Paths.assumedQuery (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (plain : Bool) : SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      (plain || !isQuant ψ) && qs.any fun q =>
        assumesW D S Γ (fun t => t) (p.under g) ψ q
  | _ => false

/-- The premise and the conclusion of an implication. -/
def impOf : Term → Option (Term × Term)
  | .Apply (.Apply (.UOp .imp) τ) φ => some (τ, φ)
  | _ => none

theorem impOf_eq {ψ τ φ : Term} (h : impOf ψ = some (τ, φ)) :
    ψ = .Apply (.Apply (.UOp .imp) τ) φ := by
  unfold impOf at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · cases h

/-- `ψ` is an instance of the quantifier `Q`, maybe implied by a Boolean `τ`, `(=> τ φ)`: the
typing of the terms of the instance that an instance of a template of Inox has. -/
def instanceOfW (Q ψ : Term) : Bool :=
  Inox.Instantiate.instanceOf Q ψ || match impOf ψ with
    | some (τ, φ) =>
      decide (__smtx_typeof (__eo_to_smt τ) = .Bool) && Inox.Instantiate.instanceOf Q φ
    | none => false

theorem instanceOfW_sound (hty : LogosTyping) {M : SmtModel} (hM : model_wf M) {Q ψ : Term}
    (h : instanceOfW Q ψ = true) (hQ : __smtx_model_eval M (__eo_to_smt Q) = .Boolean true) :
    __smtx_model_eval M (__eo_to_smt ψ) = .Boolean true := by
  unfold instanceOfW at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Inox.Instantiate.instanceOf_sound hM h hQ
  · cases hi : impOf ψ with
    | none => rw [hi] at h; cases h
    | some p =>
      obtain ⟨τ, φ⟩ := p
      rw [hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [impOf_eq hi]
      show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt τ))
        (__smtx_model_eval M (__eo_to_smt φ)) = _
      rw [Inox.Instantiate.instanceOf_sound hM h.2 hQ]
      exact eval_imp_true hty hM h.1

/-! ## Refinements of literals -/

/-- The value of the predicate `e` of a refinement where its variable `y` has the value `w`: of
comparisons of integers, negations and literals. -/
def peval (y : Id) (w : Value) : Expr → Option Value
  | .IntegerLiteral i => some (.IntV i)
  | .BooleanLiteral b => some (.BoolV b)
  | .Variable x => if x = y then some w else none
  | .LessThan a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (decide (m < k)))
    | _, _ => none
  | .GreaterThan a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (decide (k < m)))
    | _, _ => none
  | .LessEquals a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (!decide (k < m)))
    | _, _ => none
  | .GreaterEquals a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (!decide (m < k)))
    | _, _ => none
  | .Not a => match peval y w a with
    | some (.BoolV b) => some (.BoolV !b)
    | _ => none
  | _ => none

/-! ## Instances at ground terms -/

/-- The type of `D` of the sort `U`, of the types of quantifiers. -/
def tyOfD (D : List Data) : SmtType → Option Ty
  | .Int => some .IntegerType
  | .Bool => some .BooleanType
  | .Datatype s _ => (D.find? fun d => decide (nm d.name = s)).map fun d => .ADTType d.name []
  | _ => none

theorem tyOfD_simple {D : List Data} {T : SmtType} {A : Ty} (h : tyOfD D T = some A) :
    simpleTy A = true := by
  unfold tyOfD at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · cases h

/-- The values of a type of a quantifier are those of the type whatever the values of the
variables. -/
theorem has_type_vars {O : Oracle} (hO : O.Sound) {P : Program} {tys : List TypeBinding}
    (vs vs' : List Binding) (v : Value) {A : Ty} (hA : simpleTy A = true) :
    O.has_type P (Env.Env tys vs) v A = O.has_type P (Env.Env tys vs') v A := by
  cases A <;> simp only [simpleTy] at hA <;> try cases hA
  all_goals (rw [hO.has_type, hO.has_type]; try rfl)

/-- The value `v` of the field `f` of the constructor `c` satisfies its refinement of `R`, if it
has one, as `peval` decides. -/
def refOk (R : List Refinement) (c f : Id) (v : Value) : Bool :=
  match R.find? fun r => r.1 == c && r.2.1 == f with
  | some (_, _, y, p) => match peval y v p with
    | some (.BoolV true) => true
    | _ => false
  | none => true

mutual
/-- The value of type `T` of the ground term `t`, of the program with the refinements `R`: a
literal, or a constructor applied to such terms, whose values satisfy the refinements of their
fields (`refOk`), within `n` levels. -/
def groundV (D : List Data) (R : List Refinement) : Nat → SmtTerm → Ty → Option Value
  | 0, _, _ => none
  | n + 1, t, T =>
    match T with
    | .IntegerType => match t with
      | .Numeral k => some (.IntV k)
      | _ => none
    | .BooleanType => match t with
      | .Boolean b => some (.BoolV b)
      | _ => none
    | .ADTType a [] =>
      match ctorHead t, findData D a with
      | some (s, dd, i), some d =>
        if nm a = s ∧ d.decl = dd then
          match d.ctors[i]? with
          | some (c, fs) => (groundVs D R n c (smtArgs t) fs).map (.ADTV c [])
          | none => none
        else none
      | _, _ => none
    | _ => none

/-- The values of the fields `fs` of the constructor `c` of the ground terms `ts`. -/
def groundVs (D : List Data) (R : List Refinement) (n : Nat) (c : Id) :
    List SmtTerm → List (Id × Ty) → Option (List Value)
  | [], [] => some []
  | t :: ts, f :: fs =>
    match groundV D R n t f.2, groundVs D R n c ts fs with
    | some v, some vs => if refOk R c f.1 v then some (v :: vs) else none
    | _, _ => none
  | _, _ => none
end
set_option linter.internalConstructors false in
/-- `ψ` is an instance of `Q`, a quantifier of one variable, at a ground term of a value of the
type of the variable in the program with the refinements `R` (`groundV`). -/
def groundInst (D : List Data) (R : List Refinement) (Q ψ : Term) : Bool :=
  match Q with
  | .Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String _) T)) .__eo_List_nil)) _ =>
    Inox.Instantiate.instanceOf Q ψ &&
      match Inox.Instantiate.instTerm Q ψ, tyOfD D (__eo_to_smt_type T) with
      | some u, some A => (groundV D R 64 (__eo_to_smt u) A).isSome
      | _, _ => false
  | _ => false

/-- `groundInst`, maybe implied by a Boolean `τ`, `(=> τ φ)`. -/
def groundInstW (D : List Data) (R : List Refinement) (Q ψ : Term) : Bool :=
  groundInst D R Q ψ || match impOf ψ with
    | some (τ, φ) => decide (__smtx_typeof (__eo_to_smt τ) = .Bool) && groundInst D R Q φ
    | none => false

/-- The types of quantifiers `A` and `B` are the same. -/
def simpleEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | .ADTType a [], .ADTType b [] => a == b
  | _, _ => false

theorem simpleEq_eq {A B : Ty} (h : simpleEq A B = true) : A = B := by
  unfold simpleEq at h
  split at h <;> simp_all

/-- `A` and `B` are the same type of the fragment. -/
def tyEqB (D : List Data) (A B : Ty) : Bool :=
  match kind D A, kind D B with
  | some a, some b => decide (a = b)
  | _, _ => false

theorem tyEqB_eq {D : List Data} {A B : Ty} (h : tyEqB D A B = true) : A = B := by
  unfold tyEqB at h
  split at h
  · next a b ha hb =>
    simp only [decide_eq_true_eq] at h
    rw [kind_spec ha, kind_spec hb, h]
  · cases h

/-- `tyEqB` of the types of two lists. -/
def tysEqB (D : List Data) : List Ty → List Ty → Bool
  | [], [] => true
  | A :: As, B :: Bs => tyEqB D A B && tysEqB D As Bs
  | _, _ => false

theorem tysEqB_eq {D : List Data} : ∀ {As Bs : List Ty}, tysEqB D As Bs = true → As = Bs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | A :: As, B :: Bs, h => by
    simp only [tysEqB, Bool.and_eq_true] at h
    rw [tyEqB_eq h.1, tysEqB_eq h.2]

/-! ## Failures of the applications of lambdas -/

/-- The types `As` are those `Bs`, as `simpleEq` decides. -/
def simpleEqs : List Ty → List Ty → Bool
  | [], [] => true
  | A :: As, B :: Bs => simpleEq A B && simpleEqs As Bs
  | _, _ => false

/-- The variable of the query `Γ` whose constant is `t`, with its type. -/
def gvar (D : List Data) (Γ : List (Id × Ty)) (t : SmtTerm) : Option (Id × Ty) :=
  Γ.findSome? fun q => match Γ.lookup q.1 with
    | some A => if t = .UConst (nm q.1) (trT D A) then some (q.1, A) else none
    | none => none

/-- `(not φ)` where `φ` is the application `(F l us)` of a function of failures `F` of `Fl` to a
variable `l` of the query, a lambda whose equation in `Ls` has a body that evaluation can't fail
on, and to integers: the application of the lambda doesn't fail. -/
def noFailB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (Ls : List Equation)
    (Fl : List SmtTerm) (φ : SmtTerm) : Bool :=
  Fl.contains (smtHead φ) && decide (spine (smtHead φ) (smtArgs φ) = φ) &&
    match smtArgs φ with
    | l :: us =>
      us.all (fun u => decide (__smtx_typeof u = .Int)) &&
        S.any fun s => decide (smtHead φ = .UConst (nm s.name) (s.toDef D).ty) &&
          simpleEqs (s.params.map Prod.snd) ((l :: us).map fun _ => .IntegerType) &&
          match gvar D Γ l with
          | some (x, .IntegerType) => Ls.any fun e => totalB (bodyOf e) && intBool (sigOf e).ret &&
              simpleEqs ((sigOf e).params.map Prod.snd) (s.params.map Prod.snd) &&
              decide (e.params.head? = some (nm x, .Int))
          | _ => false
    | [] => false

/-- The clauses `(not φ)` of the definitions `(= c φ)` of the steps where `noFailB` holds. -/
def noFailClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ls : List Equation) (Fl : List SmtTerm) : List SmtTerm :=
  r.fresh.filterMap fun st => match st with
    | .define _ rhs => if noFailB D S Γ Ls Fl (__eo_to_smt rhs) then some (.not (__eo_to_smt rhs))
      else none
    | _ => none

/-- A witness that two lambdas differ: the function of failures `s` of their applications, the
variables of the query of the two lambdas, of the arguments where they differ, and of whether
their values there differ. -/
abbrev Wit := Sig × (Id × Ty) × (Id × Ty) × List (Id × Ty) × (Id × Ty)

/-- The constant of a variable of the query. -/
def gconst (D : List Data) (q : Id × Ty) : SmtTerm := .UConst (nm q.1) (trT D q.2)

/-- The clause of a witness: where the two lambdas differ, their applications at the arguments
fail differently, or they don't fail and their values differ. -/
def witClause (D : List Data) (w : Wit) : SmtTerm :=
  let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
  let A := spine F (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))
  let B := spine F (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))
  .imp (.not (.eq (gconst D w.2.1) (gconst D w.2.2.1)))
    (.or (.not (.eq A B))
      (.or (.and (.not A) (.and (.not B) (.and (gconst D w.2.2.2.2) (.Boolean true))))
        (.Boolean false)))

/-- The witness of the applications `A` and `B` of a function of `S` to two variables of the query
and to the same variables of the query, with the variable `d` of the query of whether they
differ. -/
def witOfDefs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (A B d : SmtTerm) :
    Option Wit :=
  match smtArgs A, smtArgs B with
  | a :: as, b :: bs => do
    let s ← S.find? fun s => decide (smtHead A = .UConst (nm s.name) (s.toDef D).ty)
    let av ← gvar D Γ a
    let bv ← gvar D Γ b
    let ws ← as.mapM (gvar D Γ)
    let dv ← gvar D Γ d
    if as = bs ∧ smtHead A = smtHead B ∧ (tysEqB D (s.params.map Prod.snd)
        (av.2 :: ws.map Prod.snd) && tyEqB D bv.2 av.2 && simpleEq dv.2 .BooleanType) = true then
      some (s, av, bv, ws, dv)
    else none
  | _, _ => none

/-- The witness of a fact `(=> g (or (not (= fa fb)) (or (and (not fa) (and (not fb) (and d
true))) false)))`, where the steps define `fa` and `fb` as applications of a function of `S` to
two variables of the query and to the same variables of the query. -/
def witOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    SmtTerm → Option Wit
  | .imp _ (.or (.not (.eq fa fb))
      (.or (.and (.not fa') (.and (.not fb') (.and d (.Boolean true)))) (.Boolean false))) =>
    if fa' = fa ∧ fb' = fb then
      (defOf r fa).bind fun A => (defOf r fb).bind fun B => witOfDefs D S Γ A B d
    else none
  | _ => none

/-- The witnesses of the facts. -/
def witsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Wit :=
  (r.facts.map __eo_to_smt).filterMap (witOf r D S Γ)

/-- The clause of a witness in terms of the constants `fa` and `fb` of the applications, where
they are those applications. -/
def witClauseC (D : List Data) (w : Wit) (fa fb : SmtTerm) : SmtTerm :=
  let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
  let A := spine F (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))
  let B := spine F (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))
  .imp (.and (.eq fa A) (.and (.eq fb B) (.not (.eq (gconst D w.2.1) (gconst D w.2.2.1)))))
    (.or (.not (.eq fa fb))
      (.or (.and (.not fa) (.and (.not fb) (.and (gconst D w.2.2.2.2) (.Boolean true))))
        (.Boolean false)))

/-- The witnesses of the facts, with the constants of their applications. -/
def witConstsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List (Wit × SmtTerm × SmtTerm) :=
  (r.facts.map __eo_to_smt).filterMap fun φ => match φ with
    | .imp _ (.or (.not (.eq fa fb)) _) =>
      if __smtx_typeof fa = .Bool ∧ __smtx_typeof fb = .Bool then
        (witOf r D S Γ φ).map fun w => (w, fa, fb)
      else none
    | _ => none

/-- The conjuncts of a conjunction. -/
def conjs : SmtTerm → List SmtTerm
  | .and a b => a :: conjs b
  | t => [t]

/-- `T` is a type of function values. -/
def fnTyB : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- A witness that two function values differ where no application fails: the variables of the
query of the two function values, and of whether their values differ at the witness. -/
abbrev Wit0 := (Id × Ty) × (Id × Ty) × (Id × Ty)

/-- The witness of a fact `(=> g d)`, where the steps define `g` as a conjunction that has
`(not (= a b))` for two variables `a` and `b` of the query of the same type of function values,
and `d` is a Boolean variable of the query. -/
def wit0Of (r : TermSteps) (D : List Data) (Γ : List (Id × Ty)) : SmtTerm → Option Wit0
  | .imp g d => (gvar D Γ d).bind fun dv => (defOf r g).bind fun G =>
    if simpleEq dv.2 .BooleanType then
      (conjs G).findSome? fun c => match c with
        | .not (.eq a b) => (gvar D Γ a).bind fun av => (gvar D Γ b).bind fun bv =>
          if tyEqB D bv.2 av.2 && fnTyB av.2 then some (av, bv, dv) else none
        | _ => none
    else none
  | _ => none

/-- The witnesses of the facts where no application fails. -/
def wits0Of (r : TermSteps) (D : List Data) (Γ : List (Id × Ty)) : List Wit0 :=
  (r.facts.map __eo_to_smt).filterMap (wit0Of r D Γ)

/-- The clause of such a witness: where the two function values differ, the variable of whether
their values differ is true. -/
def wit0Clause (D : List Data) (w : Wit0) : SmtTerm :=
  .imp (.not (.eq (gconst D w.1) (gconst D w.2.1))) (gconst D w.2.2)

/-- The clauses of the witnesses, where `wit` asks for them: these hold where the values of the
variables of the witnesses are witnesses (`WitsV`). -/
def witClausesV (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (wit : Bool) : List SmtTerm :=
  if wit then ((witsOf r D S Γ).filter fun w => w.1.fail).map (witClause D) ++
    ((witConstsOf r D S Γ).filter fun q => q.1.1.fail).map
      (fun (w, fa, fb) => witClauseC D w fa fb) ++ (wits0Of r D Γ).map (wit0Clause D)
  else []

/-- `o` is the type `T` of integers or of Booleans. -/
def tyIs : Option Ty → Ty → Bool
  | some .IntegerType, .IntegerType | some .BooleanType, .BooleanType => true
  | _, _ => false

theorem tyIs_eq {o : Option Ty} {T : Ty} (h : tyIs o T = true) : o = some T := by
  unfold tyIs at h
  split at h <;> simp_all

/-- `u` is a term of the sort of `T`, the type of integers or of Booleans. -/
def argOk (T : Ty) (u : SmtTerm) : Bool :=
  match T with
  | .IntegerType => decide (__smtx_typeof u = .Int)
  | .BooleanType => decide (__smtx_typeof u = .Bool)
  | _ => false

/-- `argOk`, or `u` is the constant of a variable of the query `Γ` of the type `T`: a function
value that the query names is an argument too. -/
def argOkV (D : List Data) (Γ : List (Id × Ty)) (T : Ty) (u : SmtTerm) : Bool :=
  argOk T u || Γ.any fun q => decide (u = .UConst (nm q.1) (trT D T)) &&
    match Γ.lookup q.1 with
    | some T' => tyEqB D T' T
    | none => false

/-- The clause of the application `t` of a function of `eqs` whose body is an assumption `c` of
a body `a`, pure expressions of its parameters, to terms of the types of its parameters: where
`c` holds at the terms, the application is `a` at the terms. -/
def callClause (D : List Data) (eqs : List Equation) (t : SmtTerm) : Option SmtTerm :=
  match eqs.find? fun e =>
      decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) with
  | some e =>
    match bodyOf e with
    | .Assume c a =>
      let ps := (sigOf e).params
      let ts := smtArgs t
      let σ := (ps.map Prod.fst).zip ts
      if ps.length = ts.length ∧ (ps.zip ts).all (fun q => argOk q.1.2 q.2) ∧
          tyIs (pTy ps c) .BooleanType ∧ (pTy ps a).isSome then
        some (.imp (trF σ c)
          (.eq (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) ts) (trF σ a)))
      else none
    | _ => none
  | none => none

/-- The clauses of the applications in the facts of functions of an assumption. -/
def callClauses (r : TermSteps) (D : List Data) : List SmtTerm :=
  ((r.facts.map __eo_to_smt).flatMap appTerms).eraseDups.filterMap (callClause D r.equations)

/-- The clause of whether the application of the function of failures of the witness `w` to the
lambda `lv` and the arguments of the witness fails, where the equation `e` of the lambda has a
body that calls a function of `eqs` whose body is an assumption `c` of a body, pure expressions,
with pure arguments: it fails where `c` is false at the arguments. -/
def failClause (D : List Data) (eqs : List Equation) (w : Wit) (lv : Id × Ty) (e : Equation) :
    Option SmtTerm :=
  let us := gconst D lv :: w.2.2.2.1.map (gconst D)
  let ps := (sigOf e).params
  let σ := (ps.map Prod.fst).zip us
  match bodyOf e with
  | .FunctionInvocation f tps args =>
    match eqs.find? fun ef => (sigOf ef).name == f with
    | some ef =>
      match bodyOf ef with
      | .Assume c a =>
        let qs := (sigOf ef).params
        if tps.isEmpty ∧ simpleEq lv.2 .IntegerType ∧ e.params.head? = some (nm lv.1, .Int) ∧
            simpleEqs (ps.map Prod.snd) (w.1.params.map Prod.snd) ∧
            simpleEqs (w.1.params.map Prod.snd) (lv.2 :: w.2.2.2.1.map Prod.snd) ∧
            qs.length = args.length ∧ (qs.zip args).all (fun q => tyIs (pTy ps q.2) q.1.2) ∧
            tyIs (pTy qs c) .BooleanType ∧ (pTy qs a).isSome then
          some (.eq (spine (.UConst (nm w.1.name) (w.1.toDef D).ty) us)
            (.not (trF ((qs.map Prod.fst).zip (args.map (trF σ))) c)))
        else none
      | _ => none
    | none => none
  | _ => none

/-- The equation `e` of the applications of the lambda `lv` of the witness `w` at the arguments of
the witness, which holds unless the function of failures of the witness says that the application
fails. -/
def lamFailClause (D : List Data) (w : Wit) (lv : Id × Ty) (e : Equation) : Option SmtTerm :=
  let us := gconst D lv :: w.2.2.2.1.map (gconst D)
  if (simpleEq lv.2 .IntegerType && decide (e.params.head? = some (nm lv.1, .Int)) &&
      simpleEqs ((sigOf e).params.map Prod.snd) (w.1.params.map Prod.snd) &&
      simpleEqs (w.1.params.map Prod.snd) (lv.2 :: w.2.2.2.1.map Prod.snd) &&
      paramsB e.params us && noBinder (__eo_to_smt e.term)) = true then
    some (.imp (.not (spine (.UConst (nm w.1.name) (w.1.toDef D).ty) us))
      (substSmt (bindParams e.params us) (__eo_to_smt e.term)))
  else none

/-- The clauses of the failures of the applications of the witnesses to their lambdas, and their
equations where they don't fail. -/
def failClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ls : List Equation) : List SmtTerm :=
  (witsOf r D S Γ).flatMap fun w => [w.2.1, w.2.2.1].flatMap fun lv =>
    Ls.filterMap (failClause D r.equations w lv) ++ Ls.filterMap (lamFailClause D w lv)

/-- The functions of failures: those of the witnesses. -/
def failFnsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List SmtTerm :=
  (witsOf r D S Γ).map fun w => .UConst (nm w.1.name) (w.1.toDef D).ty

/-- The clause of the application of a function of failures to the lambda of the equation `e` of
`LamClos`, a variable of the query, and the arguments of the application `t` of that function to
a function value, of the sorts of integers and Booleans: it is the failure term (`failT`) of the
body of the lambda at the arguments, which is true exactly where the body has no value. -/
def closFailClause (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (e : Equation) (t : SmtTerm) : Option SmtTerm :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    if (S.any (fun sF => sF.fail && decide (smtHead t = .UConst (nm sF.name) (sF.toDef D).ty) &&
          tysBeq (sF.params.map Prod.snd) ((sigOf e).params.map Prod.snd)) &&
        paramsB e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail) &&
        decide (xs.length = (smtArgs t).tail.length) &&
        (xs.zip (smtArgs t).tail).all (fun q => argOkV D Γ q.1.2 q.2)) = true then
      match failT D S call (xs ++ Γ) (bodyOf e) with
      | some ft =>
        if noBinder ft = true then
          some (.eq (spine (smtHead t) (.UConst (nm c) (trT D C) :: (smtArgs t).tail))
            (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail)) ft))
        else none
      | none => none
    else none
  | [] => none

/-- The equation `φ` of an application whose first argument is `c`, with what it says of `t`, the
same application at a first argument `u`, where `c` and `u` are the same integer. -/
def guardedAtEq (t : SmtTerm) : SmtTerm → List SmtTerm
  | .eq l r =>
    match smtArgs l, smtArgs t with
    | c :: cs, u :: us =>
      if (decide (spine (smtHead t) (u :: us) = t) && decide (l = spine (smtHead t) (c :: us)) &&
          plainHead (smtHead t) && decide (__smtx_typeof c = .Int) &&
          decide (__smtx_typeof u = .Int)) = true then
        [.eq l r, .imp (.eq c u) (.eq t r), .imp (.eq u c) (.eq t r)]
      else [.eq l r]
    | _, _ => [.eq l r]
  | φ => [φ]

/-- `guardedAtEq`, also of an equation that holds unless `F` does, `(or F (= l r))`: what it says
of `t` holds unless `F` does. -/
def guardedAt (t : SmtTerm) : SmtTerm → List SmtTerm
  | .or F (.eq l r) => (guardedAtEq t (.eq l r)).map (.or F ·)
  | φ => guardedAtEq t φ

/-- The clauses of the applications of the functions of failures to the lambdas of `Lc`, among
the definitions of the steps and the applications in the facts, and what they say of the
applications to a function value that is one of these lambdas (`guardedAt`). -/
def closFailClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms).filter
      fun t => S.any fun sF =>
        sF.fail && decide (smtHead t = .UConst (nm sF.name) (sF.toDef D).ty)).eraseDups.flatMap
    fun t => (Lc.filterMap (closFailClause D S
      (failK D S (r.equations.map fun e => (sigOf e, bodyOf e)) (r.equations.length + 1)) Γ · t)).flatMap
        (guardedAt t)

/-- The failure term `t` is false as it is written: a disjunction of `false`. -/
def trivF : SmtTerm → Bool
  | .Boolean false => true
  | .or a b => trivF a && trivF b
  | _ => false

/-- The clause of the value of the application `t` of the dispatcher to the lambda of the
equation `e`: the application is the body of the lambda at the arguments, or the body fails
there, which is left out where its failure term is false as it is written. -/
def closValClause (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (e : Equation) (t : SmtTerm) : Option SmtTerm :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    if (decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
        paramsB e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail) &&
        decide (xs.length = (smtArgs t).tail.length) &&
        (xs.zip (smtArgs t).tail).all (fun q => argOkV D Γ q.1.2 q.2)) = true then
      match failT D S call (xs ++ Γ) (bodyOf e) with
      | some ft =>
        if (noBinder ft && noBinder (tr D S (xs ++ Γ) (bodyOf e))) = true then
          let σ := bindParams e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail)
          let eq := SmtTerm.eq (spine (smtHead t) (.UConst (nm c) (trT D C) :: (smtArgs t).tail))
            (substSmt σ (tr D S (xs ++ Γ) (bodyOf e)))
          some (if trivF ft then eq else .or (substSmt σ ft) eq)
        else none
      | none => none
    else none
  | [] => none

/-- The clauses of the values of the applications of the dispatchers to the lambdas of `Lc`, among
the definitions of the steps and the applications in the facts, and what they say of the
applications to a function value that is one of these lambdas (`guardedAt`). -/
def closValClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups.flatMap
    fun t => (Lc.filterMap (closValClause D S
      (failK D S (r.equations.map fun e => (sigOf e, bodyOf e)) (r.equations.length + 1)) Γ · t)).flatMap
        (guardedAt t)

/-- The term and the type of an atom of the body of a lambda with the parameters `ps`: a literal of
the integers or the Booleans, or a variable of the query `Γ` of one of these types that is no
parameter. -/
def lamAtom (D : List Data) (Γ : List (Id × Ty)) (ps : List Id) : Expr → Option (SmtTerm × Ty)
  | .IntegerLiteral i => some (.Numeral i, .IntegerType)
  | .BooleanLiteral b => some (.Boolean b, .BooleanType)
  | .Variable x =>
    if x ∈ ps then none
    else match Γ.lookup x with
      | some .IntegerType => some (.UConst (nm x) (trT D .IntegerType), .IntegerType)
      | some .BooleanType => some (.UConst (nm x) (trT D .BooleanType), .BooleanType)
      | _ => none
  | _ => none

/-- A literal of the integers or the Booleans. -/
def litE : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | _ => false

/-- What a pair of atoms where the bodies of two lambdas with the parameters `ps1` and `ps2` part
asks: the equality of their terms, where they are of the same type, or nothing where their terms
are the same. Two different literals are refused: the clause would hold for want of a premise. -/
def lamPairAtoms (D : List Data) (Γ : List (Id × Ty)) (ps1 ps2 : List Id) (p : Expr × Expr) :
    Option (List SmtTerm) :=
  match lamAtom D Γ ps1 p.1, lamAtom D Γ ps2 p.2 with
  | some (ta, A), some (tb, B) =>
    if simpleEq A B = true then
      if ta = tb then some []
      else if (litE p.1 && litE p.2) = true then none
      else some [.eq ta tb]
    else none
  | _, _ => none

/-- What a pair of leaves where the bodies of two lambdas with the parameters `ps1` and `ps2`
part asks: nothing for parameters at the same position, that of `lamPairAtoms` for atoms, and the
pair is refused otherwise. -/
def lamPair (D : List Data) (Γ : List (Id × Ty)) (ps1 ps2 : List Id) (p : Expr × Expr) :
    Option (List SmtTerm) :=
  match p with
  | (.Variable x, .Variable y) =>
    if (x, y) ∈ ps1.zip ps2 then some [] else lamPairAtoms D Γ ps1 ps2 p
  | _ => lamPairAtoms D Γ ps1 ps2 p

/-- The clause of the equality of the lambdas of the equations `e1` and `e2` of one dispatcher:
their bodies are the same up to their parameters, at the same positions, and to atoms (`lamAtom`,
`lamPair`), so the two closures have the same results at every argument and fuel where these atoms
have the same values, and are then the same function value where the coding gives such closures
one integer (`AppExt`). The clause says that the lambdas are equal where the atoms where the
bodies part are. -/
def lamEqClause (D : List Data) (Γ : List (Id × Ty)) (e1 e2 : Equation) : Option SmtTerm :=
  match (sigOf e1).params, (sigOf e2).params with
  | (c1, C1) :: xs1, (c2, C2) :: xs2 =>
    if (decide ((sigOf e1).name = (sigOf e2).name) && tyEqB D C1 C2 &&
        tysEqB D (xs1.map Prod.snd) (xs2.map Prod.snd)) = true then
      match Inox.SameUpTo.pairsE 1000 (bodyOf e1) (bodyOf e2) with
      | some L =>
        if (L.all fun p => (lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p).isSome) = true then
          let eqs := (L.flatMap fun p =>
            (lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p).getD []).eraseDups
          let concl := SmtTerm.eq (.UConst (nm c1) (trT D C1)) (.UConst (nm c2) (trT D C2))
          some (if eqs.isEmpty then concl else .imp (andT eqs) concl)
        else none
      | none => none
    else none
  | _, _ => none

/-- The conclusion of a clause: that of an implication, or the clause. -/
def conclOf : SmtTerm → SmtTerm
  | .imp _ q => q
  | t => t

/-- The clauses of the equalities of the lambdas of `Lc` (`lamEqClause`) that conclude what one of
the facts `fs` concludes, where the check reads function values as the coding by their values does
(`wit`): the theorems then ask that coding of them (`AppExts`) only where a fact needs one. -/
def lamEqClauses (D : List Data) (Γ : List (Id × Ty)) (Lc : List Equation) (wit : Bool)
    (fs : List SmtTerm) : List SmtTerm :=
  if wit then
    (Lc.flatMap fun e1 => Lc.filterMap fun e2 => lamEqClause D Γ e1 e2).filter fun c =>
      fs.any fun f => conclOf f == conclOf c
  else []

/-- The clause that the body of the lambda of the equation `e` has a value at the arguments of the
application `t` of the dispatcher, where `g` is true: the literals `K` that `g` makes known make
the function value of `t` the lambda, and evaluation goes through `t` under them (`reached`), so
the application has a value, and so has the body of the lambda there, whose failure term is then
false. The clause has the failure term reduced, so that it makes its literals known, and nothing
is said where the failure term is false as it is written. -/
def closHoldClause (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (reached : SmtTerm → Bool) (K : List (SmtTerm × Bool)) (g : SmtTerm)
    (e : Equation) (t : SmtTerm) : Option SmtTerm :=
  match (sigOf e).params, smtArgs t with
  | (c, C) :: xs, u :: us =>
    if (decide (__smtx_typeof g = .Bool) &&
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
        paramsB e.params (.UConst (nm c) (trT D C) :: us) &&
        (decide (u = .UConst (nm c) (trT D C)) ||
          decide (known K (.eq (.UConst (nm c) (trT D C)) u) = some true) ||
          decide (known K (.eq u (.UConst (nm c) (trT D C))) = some true))) = true then
      match failT D S call (xs ++ Γ) (bodyOf e) with
      | some ft =>
        if (noBinder ft && !trivF ft &&
            decide (__smtx_typeof
              (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) = .Bool) &&
            reached t) = true then
          some (.imp g (.not
            (red [] (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft))))
        else none
      | none => none
    else none
  | _, _ => none

/-- The guards of the facts: the premises of those that are implications. -/
def factGuards (r : TermSteps) : List SmtTerm :=
  ((r.facts.map __eo_to_smt).filterMap fun φ => match φ with
    | .imp g _ => some g
    | _ => none).eraseDups

/-- The clauses that the bodies of the lambdas of `Lc` have values at the applications of the
dispatchers that evaluation goes through (`closHoldClause`), under no guard, or under the guards of
the facts for those that evaluation doesn't go through otherwise. -/
def closHoldClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else
    let ts := (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms ++
        (r.base.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups
    let under (g : SmtTerm) : List SmtTerm :=
      let K := (pathsOf r).under g
      ts.flatMap fun t => Lc.filterMap
        (closHoldClause D S
          (failK D S (r.equations.map fun e => (sigOf e, bodyOf e)) (r.equations.length + 1)) Γ
          (reachedBy (pathsOf r).eqs (pathsOf r).base (guardedCalls r) K) K g · t)
    let U := under (.Boolean true)
    U ++ (factGuards r).flatMap fun g => (under g).filter fun c => match c with
      | .imp _ q => !U.contains (.imp (.Boolean true) q)
      | _ => true

/-- `callClauses`, where the check takes the lambdas of `Lc` as the closures of their bodies:
their bodies may call the functions of an assumption. -/
def closCallClauses (r : TermSteps) (D : List Data) (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then [] else callClauses r D

/-- Whether the closure of the body `b` with the parameters `ps` captures the variable `y`: it
occurs free in the body (`occursFree`) and is no parameter (`Captures`). -/
def capturesB (ps : List (Id × Ty)) (b : Expr) (y : Id) : Bool :=
  !(ps.any fun p => decide (p.1 = y)) && occursFree y b

/-- Whether `T` is a function type. -/
def isFnTyB : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- The clause that the function value of the variable `y` of the query, which the body of the
lambda of the equation `e` captures, comes before the lambda in the orders `o` and `o'` of their
types: `(< (o y) (o' l))`, where `l` is the variable of the lambda. -/
def ordClause (D : List Data) (Γ : List (Id × Ty)) (e : Equation) (o o' : Sig) (y : Id) :
    Option SmtTerm :=
  match (sigOf e).params, o.params, o'.params, Γ.lookup y with
  | (l, L) :: xs, [(_, T)], [(_, T')], some Y =>
    if o.ord && o'.ord && tyBeq T Y && tyBeq T' L && isFnTyB Y && isFnTyB L &&
        capturesB xs (bodyOf e) y then
      some (.lt (.Apply (.UConst (nm o.name) (o.toDef D).ty) (.UConst (nm y) (trT D Y)))
        (.Apply (.UConst (nm o'.name) (o'.toDef D).ty) (.UConst (nm l) (trT D L))))
    else none
  | _, _, _, _ => none

/-- The clauses that the facts `(=> g (< (o y) (o' l)))` that order the captures of the lambdas
of `Lc` follow from (`ordClause`): the function values of the variables of the query that a lambda
captures come before it. -/
def ordClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else (r.facts.map __eo_to_smt).flatMap fun φ => match φ with
    | .imp _ (.lt (.Apply (.UConst so _) (.UConst sy _)) (.Apply (.UConst so' _) (.UConst sl _))) =>
      (S.filter fun o => o.ord && decide (nm o.name = so)).flatMap fun o =>
        (S.filter fun o' => o'.ord && decide (nm o'.name = so')).flatMap fun o' =>
          (Γ.filter fun p => decide (nm p.1 = sy)).flatMap fun p =>
            (Lc.filter fun e => match (sigOf e).params with
              | (l, _) :: _ => decide (nm l = sl)
              | [] => false).filterMap fun e => ordClause D Γ e o o' p.1
    | _ => []

/-- The clauses about the applications of lambdas: they don't fail where their bodies can't, and
the witnesses. -/
def lamClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ls : List Equation) : List SmtTerm :=
  if Ls.isEmpty then []
  else noFailClauses r D S Γ Ls (failFnsOf r D S Γ) ++ (witsOf r D S Γ).map (witClause D) ++
    (witConstsOf r D S Γ).map (fun (w, fa, fb) => witClauseC D w fa fb) ++
    failClauses r D S Γ Ls ++ callClauses r D

set_option linter.internalConstructors false in
/-- `ψ` is an instance of `Q`, a quantifier of one variable, at a variable of the query `Γ` of the
type of the variable of `Q`. -/
def varInst (D : List Data) (Γ : List (Id × Ty)) (Q ψ : Term) : Bool :=
  match Q with
  | .Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String _) T)) .__eo_List_nil)) _ =>
    Inox.Instantiate.instanceOf Q ψ &&
      match Inox.Instantiate.instTerm Q ψ, tyOfD D (__eo_to_smt_type T) with
      | some u, some A => Γ.any fun p => match Γ.lookup p.1 with
        | some B => simpleEq B A && decide (__eo_to_smt u = .UConst (nm p.1) (trT D A))
        | none => false
      | _, _ => false
  | _ => false

/-- `varInst`, maybe implied by a Boolean `τ`, `(=> τ φ)`. -/
def varInstW (D : List Data) (Γ : List (Id × Ty)) (Q ψ : Term) : Bool :=
  varInst D Γ Q ψ || match impOf ψ with
    | some (τ, φ) => decide (__smtx_typeof (__eo_to_smt τ) = .Bool) && varInst D Γ Q φ
    | none => false

/-- `t` is `(=> g ψ)`, where `ψ` is an instance of a universal quantifier `Q` of `Qs` that is an
assumption that the evaluation of an expression of the query `qs` goes through, under the literals
that `g` makes known, maybe implied by the typing of its terms (`instanceOfW`). Where the program
has the refinements `R`, the instance is at a ground term of a value of the program
(`groundInstW`), or, where the variables of the query are of their types in the program
(`typed`), at a variable of the query (`varInstW`). -/
def Paths.instQuery (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (Qs : List Term) (R : List Refinement) (typed : Bool) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) ψ =>
    decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
      Qs.any fun Q => (R.isEmpty && instanceOfW Q ψ || groundInstW D R Q ψ ||
          typed && varInstW D Γ Q ψ) &&
        qs.any fun q => assumesW D S Γ (fun t => t)
          (p.under (__eo_to_smt g)) (__eo_to_smt Q) q
  | _ => false

/-- The fact `t` holds where the calls that evaluation goes through have values: it holds without
the defining equations, or it is, as it is or as the clause of an instance of a template, an
instance of a defining equation whose guard guards its call, or an assumption of a call whose
guard holds, or one of the query, in the program with the refinements `R`. -/
def reachedCovered0T (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := []) : Term → Bool :=
  let p := pathsOf r
  let D := dataOf r
  let J := guardedCallsL r D Lc
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qs := queryOf r.tuples (appIds r) r.query
  let ok := fun φ => guardedEq r.equations J φ || p.assumed D S J φ ||
    p.assumedQuery D S Γ qs R.isEmpty φ || p.refined D S J Rr φ || p.refinedA D S Γ J Ra φ ||
    p.lamEq D Γ J Ls φ || R.isEmpty && p.bodyInst D S J φ || p.lamClos J Lc φ ||
    p.unreach D S J φ
  let sub := (substituted r).filter fun q => ok q.2
  let inst := Std.HashSet.ofList (sub.map Prod.fst)
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  let instE := Std.HashSet.ofList (((substitutedE r).filter fun q =>
    decide (__eo_to_smt q.2.2 = q.2.1) && p.instQuery D S Γ qs Qs R typed q.2.2).map (·.1))
  fun t => ({ r with equations := [] } : TermSteps).covered t || ok (__eo_to_smt t) ||
    inst.contains t || p.instQuery D S Γ qs Qs R typed t || instE.contains t

/-- `reachedCovered0T` where the variables of the query may not be of their types. -/
def reachedCovered0X (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) :
    Term → Bool :=
  reachedCovered0T r R Rr false []

/-- `reachedCovered0X` without refinements of results. -/
def reachedCovered0R (r : TermSteps) (R : List Refinement) : Term → Bool :=
  reachedCovered0X r R []

/-- `reachedCovered0R` in the program without refinements. -/
def reachedCovered0 (r : TermSteps) : Term → Bool := reachedCovered0R r []

/-- The disjunction of the terms `bs`. -/
def orAll : List SmtTerm → SmtTerm
  | [] => .Boolean false
  | b :: bs => .or b (orAll bs)

/-- The disjunction of Booleans is a Boolean, and true where one of them is. -/
theorem eval_orAll {M : SmtModel} : ∀ bs : List SmtTerm,
    (∀ b ∈ bs, ∃ v, __smtx_model_eval M b = SmtValue.Boolean v) →
    ∃ v, __smtx_model_eval M (orAll bs) = SmtValue.Boolean v ∧
      ((∃ b ∈ bs, __smtx_model_eval M b = SmtValue.Boolean true) → v = true)
  | [], _ => ⟨false, by simp [orAll, __smtx_model_eval], by rintro ⟨b, hb, _⟩; cases hb⟩
  | b :: bs, h => by
    obtain ⟨vb, hvb⟩ := h b List.mem_cons_self
    obtain ⟨v, hv, hv'⟩ := eval_orAll bs fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨vb || v, ?_, ?_⟩
    · simp only [orAll, __smtx_model_eval, hvb, hv]
      cases vb <;> cases v <;> rfl
    · rintro ⟨x, hx, hxv⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hvb] at hxv
        cases hxv
        rfl
      · rw [hv' ⟨x, hx, hxv⟩]
        cases vb <;> rfl

/-- What the models of the steps have that their clauses don't say (`Step.Only`), as clauses. The
disjunctions `(or g c)` of the guarded definitions `(=> g (= c rhs))` of Booleans: the constant is
true where the guard is false, and so `c` itself when `rhs` is `true`. The implications
`(=> c (or b ...))` of the targets `c` of the `Enables` rules: a target holds only if one of the
blockers that it is introduced with does. -/
def guardedTrue (r : TermSteps) : List SmtTerm :=
  r.fresh.filterMap fun st => match st with
    | .enables c bs =>
      if bs ≠ [] ∧ __smtx_typeof (__eo_to_smt c) = .Bool ∧
          ∀ b ∈ bs, __smtx_typeof (__eo_to_smt b) = .Bool then
        some (.imp (__eo_to_smt c) (orAll (bs.map __eo_to_smt)))
      else none
    | .defineGuarded c g rhs =>
      if __smtx_typeof (__eo_to_smt c) = .Bool ∧ __smtx_typeof (__eo_to_smt g) = .Bool then
        some (if rhs = .Boolean true then __eo_to_smt c else .or (__eo_to_smt g) (__eo_to_smt c))
      else none
    | _ => none

/-! ## The constructors of a datatype -/

/-- The terms that testers are applied to in `t`, with the sorts of the testers. -/
def testedIn : SmtTerm → List (native_String × SmtDatatypeDecl × SmtTerm)
  | .Apply (.DtTester s dd _) x => (s, dd, x) :: testedIn x
  | .Apply f a => testedIn f ++ testedIn a
  | .and x y | .or x y | .imp x y | .eq x y => testedIn x ++ testedIn y
  | .not x => testedIn x
  | .ite c a b => testedIn c ++ testedIn a ++ testedIn b
  | _ => []

/-- The disjunction of the testers of the constructors `is` of `s` of `x`. -/
def exhaustOr (s : native_String) (dd : SmtDatatypeDecl) (x : SmtTerm) : List Nat → SmtTerm
  | [] => .Boolean false
  | i :: is => .or (.Apply (.DtTester s dd i) x) (exhaustOr s dd x is)

/-- That a term of a datatype of `D` that a tester of `ts` is applied to is one of its
constructors: the disjunction of the testers of all of them. -/
def exhaustClauses (D : List Data) (ts : List SmtTerm) : List SmtTerm :=
  ((ts.flatMap testedIn).eraseDups.filterMap fun (s, dd, x) =>
    match D.find? fun d => decide (nm d.name = s ∧ d.decl = dd) with
    | some d =>
      if __smtx_typeof x = .Datatype s dd then some (exhaustOr s dd x (List.range d.ctors.length))
      else none
    | none => none)

/-! ## The refinements of the fields of the variables of the query -/

/-- The selector terms of `t`. -/
def selTerms : SmtTerm → List SmtTerm
  | .Apply (.DtSel s d i j) x => .Apply (.DtSel s d i j) x :: selTerms x
  | .Apply f a => selTerms f ++ selTerms a
  | .and x y | .or x y | .imp x y | .eq x y | .plus x y | .neg x y | .lt x y | .leq x y
  | .gt x y | .geq x y => selTerms x ++ selTerms y
  | .not x => selTerms x
  | .ite c a b => selTerms c ++ selTerms a ++ selTerms b
  | _ => []

/-- The datatype of `D` of the sort `s` of `dd`. -/
def dataOfSort (D : List Data) (s : native_String) (dd : SmtDatatypeDecl) : Option Data :=
  D.find? fun d => decide (nm d.name = s ∧ d.decl = dd)

/-- The type is a datatype of no parameters. -/
def isData : Ty → Bool
  | .ADTType _ [] => true
  | _ => false

/-- The testers that hold along `t`, a variable of `Γ` of a datatype under selectors of fields
of datatypes, within `n` selectors. -/
def pathOf (D : List Data) (Γ : List (Id × Ty)) : Nat → SmtTerm → Option (List SmtTerm)
  | 0, _ => none
  | _ + 1, .UConst s T =>
    if Γ.any (fun (x, _) => decide (nm x = s) && match Γ.lookup x with
      | some (.ADTType a []) => decide (T = trT D (.ADTType a []))
      | _ => false) then some [] else none
  | n + 1, .Apply (.DtSel s dd i j) t => match pathOf D Γ n t, dataOfSort D s dd with
    | some gs, some d => match d.ctors[i]? with
      | some (_, fs) => match fs[j]? with
        | some (_, A) => if isData A then some (gs ++ [.Apply (.DtTester s dd i) t]) else none
        | none => none
      | none => none
    | _, _ => none
  | _ + 1, _ => none

/-- The kind of the predicate `e` of a refinement of an integer `y`: `some true` for integers,
`some false` for booleans, of the comparisons, negations and literals of `peval`. -/
def pIntKind (y : Id) : Expr → Option Bool
  | .IntegerLiteral _ => some true
  | .BooleanLiteral _ => some false
  | .Variable x => if x = y then some true else none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if pIntKind y a = some true ∧ pIntKind y b = some true then some false else none
  | .Not a => if pIntKind y a = some false then some false else none
  | _ => none

/-- The conjunction of `gs`. -/
def andAll : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | g :: gs => .and g (andAll gs)

/-- The refinement of the field `j` of the constructor `i` of `t` as a clause: under the testers of
the path to `t` and of the constructor, the predicate of the refinement holds of the selector. -/
def fieldRefClause (D : List Data) (Γ : List (Id × Ty)) (R : List Refinement) :
    SmtTerm → Option SmtTerm
  | .Apply (.DtSel s dd i j) t => match pathOf D Γ 32 t, dataOfSort D s dd with
    | some gs, some d => match d.ctors[i]? with
      | some (c, fs) => match fs[j]? with
        | some (f, .IntegerType) => match R.find? (fun r => r.1 == c && r.2.1 == f) with
          | some (_, _, y, p) =>
            let φ := SmtTerm.imp (andAll (gs ++ [.Apply (.DtTester s dd i) t]))
              (trP [(y, .Apply (.DtSel s dd i j) t)] p)
            if pIntKind y p = some false ∧ __smtx_typeof φ = .Bool then some φ else none
          | none => none
        | _ => none
      | none => none
    | _, _ => none
  | _ => none

/-- The refinements of the fields that the selectors of `ts` select, of the terms of `pathOf`. -/
def fieldRefClauses (D : List Data) (Γ : List (Id × Ty)) (R : List Refinement)
    (ts : List SmtTerm) : List SmtTerm :=
  (ts.flatMap selTerms).eraseDups.filterMap (fieldRefClause D Γ R)

/-- The refinements of the fields of the terms of the base clauses and the facts that are
selectors of the variables of the query (`fieldRefClauses`), where they are of their types, with
the constructors of the testers that they add (`exhaustClauses`). -/
def fieldClauses (r : TermSteps) (R : List Refinement) (typed : Bool) : List SmtTerm :=
  if typed && !R.isEmpty then
    let F := fieldRefClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      R ((r.base ++ r.facts).map __eo_to_smt)
    F ++ exhaustClauses (dataOf r) F
  else []

/-- The clauses of the instances that are clauses of the steps, or that `covered` accepts, with
the definitions of their local symbols in place: the definition of the result of a typing then
states it of the term that is typed. -/
def substClauses (r : TermSteps) (covered : Term → Bool) : List SmtTerm :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  ((substituted r).filter fun q => ctx.contains q.1 || covered q.1).map (·.2)

/-- The refinements `Ra` of the results of the calls that the definitions of the steps name, each
under a guard of a guarded definition of the steps under which evaluation goes through the call
(`Paths.refinedA`): what the typing of a variable of function values says of its applications. -/
def refClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ra : List AppRef) : List SmtTerm :=
  if Ra.isEmpty then [] else
  let p := pathsOf r
  let J := guardedCalls r
  let gs := (r.fresh.filterMap fun st => match st with
    | .defineGuarded _ g _ => some (__eo_to_smt g)
    | _ => none).eraseDups
  (Ra.flatMap fun e => p.defs.flatMap fun d =>
    if (match smtHead d.2 with
        | .UConst f _ => decide (f = nm e.g)
        | _ => false) then
      gs.map fun g =>
        let φ := trP (e.xs.zip (smtArgs d.2) ++ (e.y, d.2) :: outerTerms D Γ e.os) e.p
        SmtTerm.imp g (match e.d with
          | some q =>
            SmtTerm.or (.not (trP (e.xs.zip (smtArgs d.2) ++ outerTerms D Γ e.os) q)) φ
          | none => φ)
    else []).filter (p.refinedA D S Γ J Ra)

/-- The definitions of the guarded steps of `fresh` whose guard is `g`, `(=> g (= c u))`, as
bindings. -/
def guardedBindings (fresh : List Step) (g : Term) :
    List (native_String × SmtType × SmtTerm) :=
  fresh.filterMap fun st => match st with
    | .defineGuarded c g' u => if g' == g then defBinding (Extend.mkEq c u) else none
    | _ => none

/-- `t` with the definitions `σ` put in place `n` times: in what they put too. -/
def substN (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => substN σ n (substSmt σ t)

/-- `t` has no binder, nor has it once the definitions `σ` are put in place up to `n` times. -/
def substNB (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → Bool
  | 0, t => noBinder t
  | n + 1, t => noBinder t && substNB σ n (substSmt σ t)

/-- The definitions of the steps of `fresh` without a guard, `(= c u)`, as bindings. -/
def plainBindings (fresh : List Step) : List (native_String × SmtType × SmtTerm) :=
  fresh.filterMap fun st => match st with
    | .define c u => defBinding (Extend.mkEq c u)
    | _ => none

/-- The Boolean constant `res` is the typing of the result of an application of a variable of
function values: a step defines it under a guard `tb`, and with the definitions that `tb` guards
and those without a guard in place, it is a refinement `(=> δ φ)` of `refs` of that application
under `tb`, which is stated `(=> tb (or (not δ) φ))`, or `(=> tb φ)` where it has no domain. -/
def typedApp (fresh : List Step) (refs : List SmtTerm) (res : SmtTerm) : Bool :=
  fresh.any fun st => match st with
    | .defineGuarded c tb _ =>
      decide (__eo_to_smt c = res) && decide (__smtx_typeof res = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt tb) = .Bool) &&
      (let σ := guardedBindings fresh tb ++ plainBindings fresh
       substNB σ (σ.length + 1) res &&
       refs.any fun ψ => match ψ with
         | .imp g (.or (.not δ) φ) =>
           decide (g = __eo_to_smt tb) && substNB σ (σ.length + 1) (.imp δ φ) &&
             decide (substN σ (σ.length + 1) res = substN σ (σ.length + 1) (.imp δ φ))
         | .imp g φ =>
           decide (g = __eo_to_smt tb) && substNB σ (σ.length + 1) φ &&
             decide (substN σ (σ.length + 1) res = substN σ (σ.length + 1) φ)
         | _ => false)
    | _ => false

/-- The term is the typing of a variable of function values as Inox defines it: the conjunction,
along the definitions `defs` of its constants, of the typings of the results of the applications
of the variable (`typedApp`), each under the literal of its application, down to a constant that
the literals `K` of the base make true. -/
def typedChain (fresh : List Step) (defs : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool))
    (refs : List SmtTerm) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, t => match t with
    | .and x y => typedChain fresh defs K refs n x && typedChain fresh defs K refs n y
    | .imp a c => decide (__smtx_typeof a = .Bool) &&
      (typedApp fresh refs c || typedChain fresh defs K refs n c)
    | .Boolean true => true
    | c => decide (known K c = some true) || typedApp fresh refs c ||
      defs.any fun d => decide (d.1 = c) && typedChain fresh defs K refs n d.2

/-- The fact `t` is the typing `(=> s tp)` of a variable of function values, whose definition
under `s` is what `typedChain` accepts. -/
def typedFn (fresh : List Step) (defs : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool))
    (refs : List SmtTerm) : Term → Bool
  | .Apply (.Apply (.UOp .imp) s) tp =>
    decide (__smtx_typeof (__eo_to_smt s) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt tp) = .Bool) &&
    fresh.any fun st => match st with
      | .defineGuarded c g rhs => c == tp && g == s &&
        typedChain fresh defs K refs (defs.length + 2) (__eo_to_smt rhs)
      | _ => false
  | _ => false

/-- `t` is `(=> g φ)`, and `(=> g φ')` follows from the clauses `C` under the literals `K`, where
`φ'` is `φ` with the definitions of the steps that `g` guards in place (`guardedBindings`), as
often as there are such definitions: as the root of the template of a query `(not inst)`, where
`inst` is the instance of a quantifier at its counterexample, and the query states that instance
with the local symbols of the instance, all defined under the same guard, in place. -/
def guardedSubst (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    Term → Bool
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let σ := guardedBindings fresh g
    !σ.isEmpty && decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt φ) = .Bool) &&
      substNB σ (σ.length + 1) (__eo_to_smt φ) &&
      entailedBy [] C K (.imp (__eo_to_smt g) (substN σ (σ.length + 1) (__eo_to_smt φ)))
  | _ => false

/-- The definitions of the steps of `fresh` without a guard of the symbols that are not Booleans:
the local symbols that name the values of the bodies of the instances. -/
def valueBindings (fresh : List Step) : List (native_String × SmtType × SmtTerm) :=
  (plainBindings fresh).filter fun e => decide (e.2.1 ≠ SmtType.Bool)

/-- `t` follows from the clauses `C` under the literals `K` once the definitions of
`valueBindings` are in place, in what they put too: a fact may state the value of an
application as the local symbol of the body of its instance, where a clause states it as the
body. -/
def plainSubst (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool)) (t : Term) :
    Bool :=
  let σ := valueBindings fresh
  !σ.isEmpty && decide (substN σ 4 (__eo_to_smt t) ≠ __eo_to_smt t) &&
    substNB σ 4 (__eo_to_smt t) && entailedBy [] C K (substN σ 4 (__eo_to_smt t))

/-- The clauses of the steps with the definitions of `valueBindings` in place, where that changes
them: a clause may define a Boolean from a local symbol of a value, which the reduction decides
once the value is in its place. -/
def valueClauses (r : TermSteps) : List SmtTerm :=
  let σ := valueBindings r.fresh
  if σ.isEmpty then []
  else (extend r.base r.fresh).filterMap fun c =>
    if (decide (substN σ 4 (__eo_to_smt c) ≠ __eo_to_smt c) && substNB σ 4 (__eo_to_smt c)) = true
    then some (substN σ 4 (__eo_to_smt c)) else none

/-- The fact `t` holds where the calls that evaluation goes through have values: as
`reachedCovered0` decides, or since it follows from the clauses of the steps, what the steps
make true (`guardedTrue`), that a term of a datatype is one of its constructors (`exhaustClauses`),
the refinements of the fields of the variables of the query of their types (`fieldClauses`)
and the facts and the instances of the counterexamples (`cxInst`) that `reachedCovered0R`
accepts, or, for an implication, from them with the definitions that its premise guards in place
(`guardedSubst`). -/
def reachedCoveredT (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) : Term → Bool :=
  let covered := reachedCovered0T r R Rr typed Ra Ls Lc
  let C := (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter covered).map __eo_to_smt ++
    guardedTrue r ++ exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
    lamClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ls ++
    closFailClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc wit
      (r.facts.map __eo_to_smt) ++
    closHoldClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    closCallClauses r (dataOf r) Lc ++
    ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    valueClauses r ++
    witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) wit ++
    (substClauses r covered ++ (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra ++
      fieldClauses r R typed))
  fun t => covered t || (entailedBy [] C r.baseLits (__eo_to_smt t) ||
    (guardedSubst r.fresh C r.baseLits t ||
      (typedFn r.fresh (pathsOf r).defs r.baseLits
        (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra) t ||
        plainSubst r.fresh C r.baseLits t)))

/-- `reachedCoveredT` where the variables of the query may not be of their types. -/
def reachedCoveredX (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) :
    Term → Bool :=
  reachedCoveredT r R Rr false []

/-- `reachedCoveredX` without refinements of results. -/
def reachedCoveredR (r : TermSteps) (R : List Refinement) : Term → Bool :=
  reachedCoveredX r R []

/-- `reachedCoveredR` in the program without refinements. -/
def reachedCovered (r : TermSteps) : Term → Bool := reachedCoveredR r []

/-- No fresh symbol is a function of `S` or a variable of `Γ`. -/
def apart (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) : Bool :=
  r.fresh.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, T) =>
      (S.all fun g => !decide (nm g.name = s ∧ (g.toDef D).ty = T)) &&
        Γ.all fun p => !decide (nm p.1 = s ∧ trT D p.2 = T)
    | none => true

/-- The check: the fresh symbols are apart from the program and the query, and every fact is
covered where the calls that evaluation goes through have values, in the program with the
refinements `R`, where the results of the free functions have the refinements `Rr`. -/
def reachedCheckU (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) : Bool :=
  apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    r.facts.all (reachedCoveredT r R Rr typed Ra Ls Lc wit)

/-! ### The check, computed once

`reachedCoveredT r …` is a function of the fact, and what it reads from the certificate alone (the
paths, the guarded calls, the clauses of the instances that hold, the clauses that the entailment
starts from) is compiled as part of that function: it is computed again for each fact. `Cover0` and
`CoverT` hold these, computed once, and `reachedCheckU` is compiled as `reachedCheckUOnce`, which
is the same check (`reachedCheckU_eq_once`). -/

/-- What `reachedCovered0T` reads from the certificate alone. -/
structure Cover0 where
  /-- the certificate without its defining equations -/
  r0 : TermSteps
  /-- the clauses of its instances that hold (`TermSteps.instanceFacts`) -/
  inst0 : Std.HashSet Term
  /-- the recognizers of a fact as it is -/
  ok : SmtTerm → Bool
  /-- the clauses of the instances that they accept -/
  inst : Std.HashSet Term
  /-- the instances of the quantifiers of the query -/
  instQ : Term → Bool
  /-- the clauses of the instances that are such instances -/
  instE : Std.HashSet Term

/-- `reachedCovered0T`, given what it reads from the certificate. -/
def Cover0.covers (c : Cover0) (t : Term) : Bool :=
  (unfoldB c.r0.equations t || c.inst0.contains t || c.r0.verified t) || c.ok (__eo_to_smt t) ||
    c.inst.contains t || c.instQ t || c.instE.contains t

/-- What `reachedCovered0T r R Rr typed Ra Ls` reads from the certificate. -/
def cover0T (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := []) : Cover0 :=
  let p := pathsOf r
  let D := dataOf r
  let J := guardedCallsL r D Lc
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qs := queryOf r.tuples (appIds r) r.query
  let ok := fun φ => guardedEq r.equations J φ || p.assumed D S J φ ||
    p.assumedQuery D S Γ qs R.isEmpty φ || p.refined D S J Rr φ || p.refinedA D S Γ J Ra φ ||
    p.lamEq D Γ J Ls φ || R.isEmpty && p.bodyInst D S J φ || p.lamClos J Lc φ ||
    p.unreach D S J φ
  let sub := (substituted r).filter fun q => ok q.2
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  { r0 := { r with equations := [] }
    inst0 := Std.HashSet.ofList ({ r with equations := [] } : TermSteps).instanceFacts
    ok
    inst := Std.HashSet.ofList (sub.map Prod.fst)
    instQ := p.instQuery D S Γ qs Qs R typed
    instE := Std.HashSet.ofList (((substitutedE r).filter fun q =>
      decide (__eo_to_smt q.2.2 = q.2.1) && p.instQuery D S Γ qs Qs R typed q.2.2).map (·.1)) }

theorem reachedCovered0T_eq_cover (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls Lc : List Equation) :
    reachedCovered0T r R Rr typed Ra Ls Lc = (cover0T r R Rr typed Ra Ls Lc).covers := rfl

/-- `guardedSubst`, given what the entailment computes from the clauses alone. -/
def guardedSubstC (fresh : List Step) (e : EntailCache) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let σ := guardedBindings fresh g
    !σ.isEmpty && decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt φ) = .Bool) &&
      substNB σ (σ.length + 1) (__eo_to_smt φ) &&
      e.entailedBy (.imp (__eo_to_smt g) (substN σ (σ.length + 1) (__eo_to_smt φ)))
  | _ => false

theorem guardedSubstC_eq (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm) (t : Term) :
    guardedSubstC fresh (entailCache [] C K hint) t = guardedSubst fresh C K t := by
  unfold guardedSubstC guardedSubst
  split
  · simp only [entailCache_entailedBy]
  · rfl

/-- `plainSubst`, given what the entailment computes from the clauses alone. -/
def plainSubstC (fresh : List Step) (e : EntailCache) (t : Term) : Bool :=
  let σ := valueBindings fresh
  !σ.isEmpty && decide (substN σ 4 (__eo_to_smt t) ≠ __eo_to_smt t) &&
    substNB σ 4 (__eo_to_smt t) && e.entailedBy (substN σ 4 (__eo_to_smt t))

theorem plainSubstC_eq (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (hint : List SmtTerm) (t : Term) :
    plainSubstC fresh (entailCache [] C K hint) t = plainSubst fresh C K t := by
  simp only [plainSubstC, plainSubst, entailCache_entailedBy]

/-- What `reachedCoveredT` reads from the certificate alone. -/
structure CoverT where
  c0 : Cover0
  /-- what the entailment computes from the clauses that it starts from and the literals that
  the base clauses make known -/
  e : EntailCache
  /-- the literals that the base clauses make known -/
  K : List (SmtTerm × Bool)
  /-- the definitions of the constants -/
  defs : List (SmtTerm × SmtTerm)
  /-- the refinements of the applications of the variables of function values -/
  refs : List SmtTerm

/-- `reachedCoveredT`, given what it reads from the certificate. -/
def CoverT.covers (c : CoverT) (t : Term) : Bool :=
  c.c0.covers t || (c.e.entailedBy (__eo_to_smt t) ||
    (guardedSubstC c.c0.r0.fresh c.e t || (typedFn c.c0.r0.fresh c.defs c.K c.refs t ||
      plainSubstC c.c0.r0.fresh c.e t)))

/-- What `reachedCoveredT r R Rr typed Ra Ls` reads from the certificate. -/
def coverT (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) : CoverT :=
  let c0 := cover0T r R Rr typed Ra Ls Lc
  { c0
    e := entailCache []
      ((extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter c0.covers).map __eo_to_smt ++
      guardedTrue r ++ exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
      lamClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ls ++
      closFailClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc wit
      (r.facts.map __eo_to_smt) ++
      closHoldClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      closCallClauses r (dataOf r) Lc ++
      ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      valueClauses r ++
      witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) wit ++
      (substClauses r c0.covers ++
        (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra ++
          fieldClauses r R typed))) r.baseLits
      (r.facts.flatMap fun t => boolConsts (__eo_to_smt t)).eraseDups
    K := r.baseLits
    defs := (pathsOf r).defs
    refs := refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra }

theorem reachedCoveredT_eq_cover (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls Lc : List Equation) (wit : Bool) :
    reachedCoveredT r R Rr typed Ra Ls Lc wit = (coverT r R Rr typed Ra Ls Lc wit).covers := by
  funext t
  simp only [CoverT.covers, coverT, entailCache_entailedBy, guardedSubstC_eq, plainSubstC_eq]
  rfl

/-- `reachedCheckU`, reading the certificate once. -/
def reachedCheckUOnce (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) : Bool :=
  apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    (let c := coverT r R Rr typed Ra Ls Lc wit
     r.facts.all fun t => c.covers t)

omit [FunTyping] [FunCodes] in
@[csimp] theorem reachedCheckU_eq_once : @reachedCheckU = @reachedCheckUOnce := by
  funext r R Rr typed Ra Ls Lc wit
  simp only [reachedCheckU, reachedCheckUOnce, reachedCoveredT_eq_cover]

/-- `reachedCheckU` where the variables of the query may not be of their types. -/
def reachedCheckX (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) : Bool :=
  reachedCheckU r R Rr false []

/-- `reachedCheckU` where the variables of the query are of their types in the program, which
takes the instances of the quantifiers that the query assumes at its variables. -/
def reachedCheckT (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) : Bool :=
  reachedCheckU r R Rr true []

/-- `reachedCheckX` without refinements of results. -/
def reachedCheckR (r : TermSteps) (R : List Refinement) : Bool := reachedCheckX r R []

/-- `reachedCheckR` in the program without refinements. -/
def reachedCheck (r : TermSteps) : Bool := reachedCheckR r []

/-- `reachedCheck`, given what it reads from the certificate: a program that also reports on the
facts computes it once. -/
def reachedCheckWith (r : TermSteps) (c : CoverT) : Bool :=
  apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r && r.facts.all fun t => c.covers t

theorem reachedCheck_eq_with (r : TermSteps) :
    reachedCheck r = reachedCheckWith r (coverT r [] [] false []) := by
  simp only [reachedCheck, reachedCheckR, reachedCheckX, reachedCheckU_eq_once]
  rfl

/-! ## Applications and substitutions -/

theorem smtHead_spine : ∀ (us : List SmtTerm) (f : SmtTerm), smtHead (spine f us) = smtHead f
  | [], _ => rfl
  | a :: as, f => by rw [spine, smtHead_spine as]; rfl

theorem smtArgs_spine : ∀ (us : List SmtTerm) (f : SmtTerm),
    smtArgs (spine f us) = smtArgs f ++ us
  | [], f => by simp [spine]
  | a :: as, f => by rw [spine, smtArgs_spine as]; simp [smtArgs]

theorem substSmt_spine (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ (us : List SmtTerm) (f : SmtTerm),
      substSmt σ (spine f us) = spine (substSmt σ f) (us.map (substSmt σ))
  | [], _ => rfl
  | a :: as, f => by
    simp only [spine, List.map_cons]
    rw [substSmt_spine σ as]
    rfl

theorem mem_bindParams : ∀ {ps : List (native_String × SmtType)} {us : List SmtTerm}
    {e : native_String × SmtType × SmtTerm}, e ∈ bindParams ps us → (e.1, e.2.1) ∈ ps
  | [], _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, h => by simp [bindParams] at h
  | _ :: _, _ :: _, e, h => by
    simp only [bindParams, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindParams h)

/-! ## The literals of definitions -/

theorem kSound_closeK {M : SmtModel} {defs : List (SmtTerm × SmtTerm)}
    (hd : ∀ d ∈ defs, __smtx_model_eval M d.1 = SmtValue.Boolean true →
      __smtx_model_eval M d.2 = SmtValue.Boolean true) :
    ∀ (n : Nat) {K : List (SmtTerm × Bool)}, KSound M K → KSound M (closeK defs n K)
  | 0, _, hK => hK
  | n + 1, K, hK => by
    refine kSound_append hK (kSound_closeK hd n fun q hq => ?_)
    simp only [List.mem_flatMap] at hq
    obtain ⟨p, hp, hq⟩ := hq
    split at hq
    · next hp2 =>
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hq
      obtain ⟨d, ⟨hdm, hd1⟩, hq⟩ := hq
      have h1 := hK p hp
      rw [hp2, ← hd1] at h1
      exact lits_sound _ true (hd d hdm h1) q hq
    · simp at hq

theorem ctorFields_lt : ∀ (d : SmtDatatype) (i : Nat), ctorFields d i ≠ none → i < ctorCount d
  | .null, _, h => absurd rfl h
  | .sum _ _, 0, _ => by simp [ctorCount]
  | .sum _ d, i + 1, h => by
    have := ctorFields_lt d i h
    simp only [ctorCount]; omega

/-- The constructor of a value of a datatype is one of its constructors. -/
theorem head_of_typeof {s : native_String} {dd : SmtDatatypeDecl} {v : SmtValue}
    (hv : __smtx_typeof_value v = .Datatype s dd) :
    ∃ i, __smtx_apply_head_value v = .DtCons s dd i ∧
      i < ctorCount (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) := by
  obtain ⟨s', dd', i, as, Vs, hw, hc, _⟩ := spine_of_typeof (s0 := s) (dd0 := dd) v [] hv
  simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
  cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd') dd') i with
  | none =>
    rw [hcf] at hc
    exact absurd hc.symm (chainT_ne (by simp) Vs)
  | some Fs =>
    rw [hcf] at hc
    obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
    refine ⟨i, by rw [hw, head_applyVs]; rfl, ?_⟩
    exact ctorFields_lt _ i (by rw [hcf]; simp)

theorem kSound_testerUnits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (testerUnits K) := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  · next s dd i0 x =>
    split at hq
    · next hx =>
      split at hq
      · next j hj =>
        cases hq
        have hv := (hty.1 M x hwf (by rw [hx]; simp)).1
        rw [hx] at hv
        obtain ⟨i, hi, hlt⟩ := head_of_typeof hv
        have ht : ∀ k, __smtx_model_eval M (.Apply (.DtTester s dd k) x) =
            .Boolean (decide (i = k)) := by
          intro k
          simp only [__smtx_model_eval, __smtx_model_eval_dt_tester, hi, native_veq,
            SmtValue.DtCons.injEq, true_and]
        have hmem : i ∈ [j] := by
          rw [← hj, List.mem_filter]
          refine ⟨List.mem_range.mpr hlt, ?_⟩
          simp only [Bool.not_eq_true']
          cases hc : decide ((SmtTerm.Apply (.DtTester s dd i) x, false) ∈ K)
          · simpa using hc
          · have := hK _ (of_decide_eq_true hc)
            rw [ht] at this
            simp at this
        simp only [List.mem_singleton] at hmem
        subst hmem
        simp [ht]
      · cases hq
    · cases hq
  · cases hq

theorem kSound_under (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (K ++ testerUnits K) :=
  kSound_append hK (kSound_testerUnits hty hwf hK)

/-! ## The models of a solution -/

/-! ## Ground terms -/

theorem spine_snoc (a : SmtTerm) : ∀ (as : List SmtTerm) (f : SmtTerm),
    spine f (as ++ [a]) = .Apply (spine f as) a
  | [], _ => rfl
  | b :: bs, f => by simp only [List.cons_append, spine]; exact spine_snoc a bs _

theorem spine_ctorHead (t : SmtTerm) {s : SmtEval.native_String} {dd : SmtDatatypeDecl}
    {i : SmtEval.native_Nat} (h : ctorHead t = some (s, dd, i)) :
    t = spine (.DtCons s dd i) (smtArgs t) := by
  cases t
  case DtCons =>
    simp only [ctorHead, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  case Apply f a =>
    simp only [ctorHead] at h
    rw [smtArgs, spine_snoc, ← spine_ctorHead f h]
  all_goals simp [ctorHead] at h
termination_by structural t

theorem tyOfD_trT {D : List Data} {T : Ty} (hs : simpleTy T = true) (hT : FragTy D T) :
    tyOfD D (trT D T) = some T := by
  cases T <;> simp only [simpleTy, List.isEmpty_iff] at hs <;> try cases hs
  · rfl
  · rfl
  · rename_i a
    simp only [FragTy] at hT
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hT
    obtain ⟨hdm, rfl⟩ := findData_spec hd
    simp only [trT, hd, tyOfD]
    cases hf : D.find? (fun d' => decide (nm d'.name = nm d.name)) with
    | none =>
      exact absurd (List.find?_eq_none.mp hf d hdm) (by simp)
    | some d' =>
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      simp [nm_inj this]

theorem peval_sound {O : Oracle} {P : Program} {fuel : Int} {env : Env} {y : Id} {w : Value}
    (hy : lookup_var (env_vars env) y = .Ok w) (e : Expr) {v : Value}
    (h : peval y w e = some v) : eval O P fuel env e = .Ok v := by
  cases e
  case IntegerLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [eval]
  case BooleanLiteral => simp only [peval, Option.some.injEq] at h; subst h; rw [eval]
  case Variable x =>
    simp only [peval] at h
    split at h
    · next hx => subst hx; cases h; rw [eval]; exact hy
    · cases h
  case LessThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hy a ha, peval_sound hy b hb]
      simp [arith_lt]
    · cases h
  case GreaterThan a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hy a ha, peval_sound hy b hb]
      simp [arith_lt]
    · cases h
  case LessEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hy a ha, peval_sound hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case GreaterEquals a b =>
    simp only [peval] at h
    split at h
    · next m k ha hb =>
      cases h
      rw [eval, peval_sound hy a ha, peval_sound hy b hb]
      simp [arith_le, arith_lt]
    · cases h
  case Not a =>
    simp only [peval] at h
    split at h
    · next b ha =>
      cases h
      rw [eval, Semantics.eval_bool, peval_sound hy a ha]
    · cases h
  all_goals simp [peval] at h
termination_by structural e

theorem has_type_refOk {O : Oracle} (hO : O.Sound) {P : Program} {R : List Refinement}
    {c f : Id} {v : Value} (h : refOk R c f v = true) (env : Env) (T : Ty)
    (hv : O.has_type P env v T = true) : O.has_type P env v (refineTy R c f T) = true := by
  unfold refOk at h
  unfold refineTy
  split
  · next y q hf =>
    rw [hf] at h
    simp only at h
    split at h
    · next hpe =>
      rw [hO.has_type]
      simp only [hv, Bool.true_and, hO.holds, decide_eq_true_eq]
      refine ⟨0, ?_⟩
      cases env
      exact peval_sound (by simp [env_bind, env_vars, lookup_var]) q hpe
    · cases h
  · exact hv

section Ground
variable {O : Oracle} {D : List Data} {R : List Refinement}

theorem groundVs_spec (hD : DataOk D) (M : SmtModel) {n : Nat}
    (ih : ∀ t T v, groundV D R n t T = some v →
      __smtx_model_eval M t = trV D v ∧ HasV D v T) :
    ∀ {c : Id} {ts : List SmtTerm} {fs : List (Id × Ty)} {vs : List Value},
      groundVs D R n c ts fs = some vs →
        ts.map (__smtx_model_eval M) = vs.map (trV D) ∧
          List.Forall₂ (HasV D) vs (fs.map Prod.snd)
  | _, [], [], vs, h => by
    unfold groundVs at h; cases h; exact ⟨rfl, .nil⟩
  | _, [], _ :: _, _, h => by unfold groundVs at h; cases h
  | _, _ :: _, [], _, h => by unfold groundVs at h; cases h
  | c, t :: ts, f :: fs, vs, h => by
    unfold groundVs at h
    split at h
    · next v vs' hv hvs =>
      split at h
      · cases h
        obtain ⟨h1, h2⟩ := ih _ _ _ hv
        obtain ⟨h3, h4⟩ := groundVs_spec hD M ih hvs
        exact ⟨by simp [h1, h3], .cons h2 h4⟩
      · cases h
    · cases h

/-- A ground term has the value of `groundV`, of its type. -/
theorem groundV_spec (hD : DataOk D) (M : SmtModel) : ∀ (n : Nat) (t : SmtTerm) (T : Ty)
    (v : Value), groundV D R n t T = some v → __smtx_model_eval M t = trV D v ∧ HasV D v T
  | 0, _, _, _, h => by simp [groundV] at h
  | n + 1, t, T, v, h => by
    unfold groundV at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, trivial⟩
      · cases h
    · split at h
      · cases h; exact ⟨rfl, trivial⟩
      · cases h
    · next a =>
      split at h
      · next s dd i d hh hd =>
        split at h
        · next hsd =>
          obtain ⟨hs, rfl⟩ := hsd
          split at h
          · next c fs hci =>
            obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hdm, rfl⟩ := findData_spec hd
            have hfc := findCtor_of hD hdm hci
            obtain ⟨h1, h2⟩ := groundVs_spec hD M (groundV_spec hD M n) hvs
            refine ⟨?_, hasV_adt hfc h2⟩
            subst hs
            rw [spine_ctorHead t hh, eval_spine M _ _ rfl]
            simp only [trV, hfc, trVs_eq]
            rw [h1]
            apply applyAll_ctor M _ _ (by simp [__smtx_model_eval, ctorLike])
            intro w hw
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            clear h1 hvs h hw
            generalize fs.map Prod.snd = Ts at h2
            induction h2 with
            | nil => cases hu
            | cons hx _ ihh =>
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact trV_ne hD hx
              · exact ihh hu'
          · cases h
        · cases h
      · cases h
    · cases h

theorem groundVs_types (hO : O.Sound) (hD : DataOk D) {P : Program} {n : Nat}
    (ih : ∀ t T v env, groundV D R n t T = some v → O.has_type P env v T = true) :
    ∀ {c : Id} {ts : List SmtTerm} {fs : List (Id × Ty)} {vs : List Value} (env : Env),
      groundVs D R n c ts fs = some vs → O.params_have_types P env vs (refineParams R c fs) = true
  | _, [], [], vs, _, h => by
    unfold groundVs at h; cases h; simp [refineParams, hO.params_have_types]
  | _, [], _ :: _, _, _, h => by unfold groundVs at h; cases h
  | _, _ :: _, [], _, _, h => by unfold groundVs at h; cases h
  | c, t :: ts, f :: fs, vs, env, h => by
    unfold groundVs at h
    split at h
    · next v vs' hv hvs =>
      split at h
      · next hu =>
        cases h
        simp only [refineParams, List.map_cons] at *
        rw [hO.params_have_types]
        simp only [Bool.and_eq_true]
        exact ⟨has_type_refOk hO hu env _ (ih _ _ _ env hv), groundVs_types hO hD ih _ hvs⟩
      · cases h
    · cases h

/-- The value of a ground term is of its type in the program with the refinements `R`. -/
theorem groundV_has_type (hO : O.Sound) (hD : DataOk D) (eqs : List Equation)
    (extra : List FunDef) : ∀ (n : Nat) (t : SmtTerm) (T : Ty) (v : Value) (env : Env),
      groundV D R n t T = some v → O.has_type (programWithR D R eqs extra fe) env v T = true
  | 0, _, _, _, _, h => by simp [groundV] at h
  | n + 1, t, T, v, env, h => by
    unfold groundV at h
    split at h
    · split at h
      · cases h; rw [hO.has_type]
      · cases h
    · split at h
      · cases h; rw [hO.has_type]
      · cases h
    · next a =>
      split at h
      · next s dd i d hh hd =>
        split at h
        · split at h
          · next c fs hci =>
            obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hdm, rfl⟩ := findData_spec hd
            have hfc := findCtor_of hD hdm hci
            rw [hO.has_type]
            simp only [programWithR]
            rw [lookup_ctor_ofR R hfc, lookup_sort_of hdm]
            simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all]
            exact groundVs_types hO hD (groundV_has_type hO hD eqs extra n) _ hvs
          · cases h
        · cases h
      · cases h
    · cases h

end Ground

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- What the check is about: a well-formed model where the calls and the variables of the query
agree, the base clauses are expressions of the query that have values, the definitions and the
known literals hold, and an activation literal holds only if one of its blockers does. -/
structure Ctx (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (p : Paths) (M : SmtModel) : Prop where
  wf : model_wf M
  calls : ∀ m, CallsOk G O P D S m M
  vars : VarsOk D Γ env M
  base : ∀ t ∈ p.base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
    ∃ n v, feval G O P n env q = .Ok v
  defs : ∀ d ∈ p.defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true
  enab : ∀ q ∈ p.enab, q.2 ≠ [] → __smtx_model_eval M q.1 = SmtValue.Boolean true →
    ∃ b ∈ q.2, __smtx_model_eval M b = SmtValue.Boolean true
  known : KSound M p.K0
  eqs : ∀ e ∈ p.eqs, ∃ s ∈ S, EqFor G P D S s e

/-- What a true constant makes true: its definition, or its only blocker. -/
theorem Ctx.close {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) : ∀ d ∈ p.defs ++ p.ones,
      __smtx_model_eval M d.1 = SmtValue.Boolean true →
      __smtx_model_eval M d.2 = SmtValue.Boolean true := by
  intro d hd h1
  rcases List.mem_append.mp hd with hd | hd
  · have h2 := hM.defs d hd
    simp only [__smtx_model_eval, h1] at h2
    exact Inox.eq_eq_true h2
  · obtain ⟨q, hq, hd⟩ := List.mem_filterMap.mp hd
    split at hd
    · next b hb =>
      cases hd
      obtain ⟨b', hb', ht⟩ := hM.enab q hq (by rw [hb]; simp) h1
      rw [hb] at hb'
      cases List.mem_singleton.mp hb'
      exact ht
    · cases hd

/-- The guards of `J` imply that their calls give values. -/
def Inv (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (M : SmtModel)
    (J : List (SmtTerm × SmtTerm)) : Prop :=
  ∀ q ∈ J, __smtx_model_eval M q.1 = SmtValue.Boolean true → Called G O P D S M q.2

theorem uconst_inj {a b : native_String} {A B : SmtType}
    (h : SmtTerm.UConst a A = SmtTerm.UConst b B) : a = b := by
  cases h; rfl

/-- A call that the body of a call that gives a value reaches gives a value. -/
theorem called_of_reachesBody (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {eqs : List Equation} (hE : ∀ e ∈ eqs, ∃ s ∈ S, EqFor G P D S s e)
    {M : SmtModel} (hw : model_wf M) (hcalls : ∀ m, CallsOk G O P D S m M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c c' : SmtTerm}
    (hpar : Called G O P D S M c') (h : reachesBody eqs K c c' = true) : Called G O P D S M c := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  obtain ⟨s, hs, body, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  rw [hterm] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead,
    smtArgs, List.nil_append] at h
  obtain ⟨⟨hhead, hparams⟩, hr⟩ := h
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D s.params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S s.params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D s.params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    called_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  refine ⟨s2, hs2, us0.map (substSmt (bindParams e.params us)), vs0, ?_, ?_, hvs0, hcall0⟩
  · rw [substSmt_spine]
    congr 1
    simp only [substSmt, substConst]
    rw [List.find?_eq_none.mpr]
    intro b hb hbe
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have hm := mem_bindParams hb
    rw [hpe] at hm
    simp only [ptys, List.mem_map] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have h1 : nm q.1 = b.1 := congrArg Prod.fst hqe
    exact hS.fresh s hs q hq s2 hs2 (nm_inj (h1.trans hbe.1))
  · rw [List.map_map]
    exact hus0

/-- A call that evaluation goes through, from the query or from a call that gives a value, gives
a value. -/
theorem called_of_reachedBy (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : reachedBy p.eqs p.base J K c = true) : Called G O P D S M c := by
  simp only [reachedBy, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨t, ht, h⟩ | ⟨q, hq, hk, h⟩
  · obtain ⟨e, he, htr, n, v, hv⟩ := hM.base t ht
    rw [htr] at h
    exact called_of_reaches hO hty hS hP (call_ty' hO hty hS hP n) he hE hv hM.wf (hM.calls n)
      hM.vars hK h
  · exact called_of_reachesBody hO hty hS hP hM.eqs hM.wf hM.calls hK
      (hJ q hq (hK _ (known_mem hk))) h

/-- An activation literal that guards a call implies that the call gives a value. -/
theorem inv_guards (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {d c : SmtTerm} (h : p.guards J d c = true) : Inv G O P D S M ((d, c) :: J) := by
  intro q hq hd
  rcases List.mem_cons.mp hq with rfl | hq
  · simp only [Paths.guards, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨x, hx, ⟨hxd, hne⟩, hall⟩ := h
    subst hxd
    obtain ⟨b, hb, hbv⟩ := hM.enab x hx (by intro h0; simp [h0] at hne) hd
    exact called_of_reachedBy hO hty hS hP hE hM hJ
      (kSound_under hty hM.wf
        (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
          (lits_sound b true hbv)) hM.known)) (hall b hb)
  · exact hJ q hq hd

theorem inv_calls (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P D S M (p.calls cands) := by
  have : ∀ (cands : List (SmtTerm × SmtTerm)) (J : List (SmtTerm × SmtTerm)), Inv G O P D S M J →
      Inv G O P D S M (cands.foldl (fun J q => if p.guards J q.1 q.2 then q :: J else J) J) := by
    intro cands
    induction cands with
    | nil => exact fun _ h => h
    | cons q cands ih =>
      intro J hJ
      simp only [List.foldl_cons]
      split
      · next hg => exact ih _ (inv_guards hO hty hS hP hE hM hJ hg)
      · exact ih _ hJ
  exact this cands [] (fun _ h => by cases h)

/-- `guardedEq0` gives an equation that holds. -/
theorem guardedEq0_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {g lhs rhs : SmtTerm}
    (h : guardedEq0 p.eqs J g lhs rhs = true) :
    __smtx_model_eval M (.imp g (.eq lhs rhs)) = SmtValue.Boolean true := by
  unfold guardedEq0 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true] at h
  obtain ⟨⟨hg, hmem⟩, e, he, hinst, hhead⟩ := h
  simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
  obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
  obtain ⟨hσ, htyped⟩ := params_of_paramsB hty hM.wf hparams
  have hgood := goodOn_callsV hO hty hS hP hM.eqs hM.wf hM.calls e he _ htyped
  have hs : __smtx_model_eval M (.eq lhs rhs) = __smtx_model_eval
      (setConsts M (bindValues e.params ((smtArgs lhs).map (__smtx_model_eval M))))
      (__eo_to_smt e.term) := by
    rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
  show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.eq lhs rhs)) = _
  obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
  cases bg
  · obtain ⟨b, hb'⟩ := hgood.1
    rw [hbg, hs, hb']
    cases b <;> rfl
  · rw [hs, hgood.2 ?_]
    · exact eval_imp_true hty hM.wf hg
    · intro s hs hfor
      obtain ⟨s', hs', us, vs, hl, hus, hvs, n, v, hcall⟩ := hJ _ hmem hbg
      obtain ⟨body, hbody, _, _, hterm⟩ := hfor
      replace hl : lhs = _ := hl
      rw [hl] at hhead ⊢
      simp only [lhsOf, hterm, smtHead_spine, smtHead, smtArgs_spine, smtArgs,
        List.nil_append] at hhead ⊢
      have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
      subst hss
      exact ⟨vs, hvs, hus, n, v, hcall.call hP hs hbody⟩

/-- An instance of a defining equation whose guard guards its call holds. -/
theorem guardedEq_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {φ : SmtTerm}
    (h : guardedEq p.eqs J φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold guardedEq at h
  split at h
  · exact guardedEq0_sound hO hty hS hP hM hJ h
  · next g k lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 := guardedEq0_sound hO hty hS hP hM hJ h.2
    show __smtx_model_eval_imp (__smtx_model_eval M g)
      (__smtx_model_eval_imp (__smtx_model_eval M k) (__smtx_model_eval M (.eq lhs rhs))) = _
    change __smtx_model_eval_imp (__smtx_model_eval M g)
      (__smtx_model_eval M (.eq lhs rhs)) = _ at h0
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf (decide_eq_true_eq.mp (by
      simp only [guardedEq0, Bool.and_eq_true] at h; exact h.2.1.1))
    obtain ⟨bk, hbk⟩ := eval_bool hty hM.wf h.1
    obtain ⟨be, hbe⟩ : ∃ b, __smtx_model_eval M (.eq lhs rhs) = .Boolean b := by
      show ∃ b, __smtx_model_eval_eq _ _ = _
      unfold __smtx_model_eval_eq
      split <;> exact ⟨_, rfl⟩
    rw [hbg, hbe] at h0
    rw [hbg, hbk, hbe]
    cases bg <;> cases bk <;> cases be <;> first | rfl | exact h0
  · simp at h

/-- The equation `e` is that of the function read from it, with the body read from it. -/
def EqBody (G : Graph) (P : Program) (D : List Data) (S : List Sig) (e : Equation) : Prop :=
  sigOf e ∈ S ∧ HasBody G P (sigOf e) (bodyOf e) ∧
    HasTy D S (sigOf e).params (bodyOf e) (sigOf e).ret ∧ e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e))

/-- The equation `e` of the applications of a lambda is that of its dispatch function, read from
it with its body, whose first parameter is the lambda, and where the value of the lambda in `env`
is the first argument, the calls give values, and where a call gives a value and the body gives
one, the body gives that value. -/
def LamBody (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (e : Equation) : Prop :=
  (∃ s ∈ S, s.name = (sigOf e).name ∧ s.params.map Prod.snd = (sigOf e).params.map Prod.snd ∧
    s.ret = (sigOf e).ret) ∧ ((sigOf e).params.map Prod.fst).Nodup ∧
    (∀ p ∈ (sigOf e).params, ∀ s' ∈ S, p.1 ≠ s'.name) ∧
    HasTy D S (sigOf e).params (bodyOf e) (sigOf e).ret ∧
    e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e)) ∧
    ∀ x A, Γ.lookup x = some A → (nm x, trT D A) ∈ e.params.head? →
      ∃ c, lookup_var (env_vars env) x = .Ok c ∧
        (∀ vs, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
          vs.head?.map (trV D) = some (trV D c) →
          ∃ n v, fcall G O P n (sigOf e).name [] [] vs = .Ok v) ∧
        ∀ n vs v, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
          vs.head?.map (trV D) = some (trV D c) →
          fcall G O P n (sigOf e).name [] [] vs = .Ok v →
          ∀ bs, bind_all ((sigOf e).params.map Prod.fst) vs = .Ok bs →
            (∃ m v', feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v') →
            ∃ m v', feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v' ∧
              trV D v' = trV D v

set_option maxHeartbeats 1000000 in
/-- An expression that `totalB` accepts, of the integers or the Booleans or a variable, gets a
value wherever its variables have values. -/
theorem total_eval {Γ : List (Id × Ty)} {env : Env}
    (hb : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (n : Int) {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    totalB e = true → (T = .IntegerType ∨ T = .BooleanType ∨ ∃ x, e = .Variable x) →
      ∃ v, feval G O P n env e = .Ok v ∧ HasV D v T := by
  induction h
  case var _ x T hx _ =>
    rename_i hb; intro _ _
    obtain ⟨v, hv, hvT⟩ := hb _ _ hx
    exact ⟨v, by rw [feval]; exact hv, hvT⟩
  case int _ i => rename_i hb; intro _ _; exact ⟨.IntV i, by rw [feval], trivial⟩
  case bool _ b => rename_i hb; intro _ _; exact ⟨.BoolV b, by rw [feval], trivial⟩
  case plus _ a b _ _ iha ihb =>
    rename_i hb; intro hb' _
    simp only [totalB, Bool.and_eq_true] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb'.1 (.inl rfl)
    obtain ⟨vb, hb2, hvb⟩ := ihb hb hb'.2 (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x := by cases va <;> simp_all [HasV]
    obtain ⟨y, rfl⟩ : ∃ y, vb = .IntV y := by cases vb <;> simp_all [HasV]
    exact ⟨.IntV (x + y), by rw [feval, ha, hb2]; rfl, trivial⟩
  case minus _ a b _ _ iha ihb =>
    rename_i hb; intro hb' _
    simp only [totalB, Bool.and_eq_true] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb'.1 (.inl rfl)
    obtain ⟨vb, hb2, hvb⟩ := ihb hb hb'.2 (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x := by cases va <;> simp_all [HasV]
    obtain ⟨y, rfl⟩ : ∃ y, vb = .IntV y := by cases vb <;> simp_all [HasV]
    exact ⟨.IntV (x - y), by rw [feval, ha, hb2]; rfl, trivial⟩
  case times _ a b _ _ iha ihb =>
    rename_i hb; intro hb' _
    simp only [totalB, Bool.and_eq_true] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb'.1 (.inl rfl)
    obtain ⟨vb, hb2, hvb⟩ := ihb hb hb'.2 (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x := by cases va <;> simp_all [HasV]
    obtain ⟨y, rfl⟩ : ∃ y, vb = .IntV y := by cases vb <;> simp_all [HasV]
    exact ⟨.IntV (x * y), by rw [feval, ha, hb2]; rfl, trivial⟩
  case uminus _ a _ iha =>
    rename_i hb; intro hb' _
    simp only [totalB] at hb'
    obtain ⟨va, ha, hva⟩ := iha hb hb' (.inl rfl)
    obtain ⟨x, rfl⟩ : ∃ x, va = .IntV x := by cases va <;> simp_all [HasV]
    exact ⟨.IntV (0 - x), by rw [feval, ha]; rfl, trivial⟩
  all_goals intro hb' hT; simp_all [totalB]

/-- An instance of an equation of the applications of a lambda whose body gets a value wherever
its variables have values, at a call that gives a value, holds. -/
theorem lamEq0_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Ls : List Equation} (hNA : Ls ≠ [] → NoApp S)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {φ : SmtTerm}
    (h : p.lamEq0 D Γ J Ls φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamEq0 at h
  split at h
  · next g lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hreach⟩, e, he, ⟨⟨⟨⟨⟨hinst, hhead⟩, hvar⟩, htot⟩, hret⟩, hfirst⟩⟩ := h
    obtain ⟨⟨s0, hs0, hs0n, hs0p, hs0r⟩, hpnd, hfr, hbty, hpe, hterm, hsem⟩ := hL e he
    simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
    obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
    obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
    have hs' : __smtx_model_eval M (.eq lhs rhs) = __smtx_model_eval
        (setConsts M (bindValues e.params ((smtArgs lhs).map (__smtx_model_eval M))))
        (__eo_to_smt e.term) := by
      rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.eq lhs rhs)) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · rw [hbg, hs', hterm, eval_eq_term]
      obtain ⟨b, hb'⟩ := eval_eq_bool (__smtx_model_eval _ _) (__smtx_model_eval _ _)
      rw [hb']
      cases b <;> rfl
    rw [hbg]
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
    obtain ⟨s', hs'S, us, vs, hl, hus, hvs, n, v, hcall⟩ :=
      called_of_reachedBy hO hty hS hP hE hM hJ hK hreach
    subst hl
    simp only [lhsOf, hterm, smtHead_spine, smtHead] at hhead
    have hss : s0 = s' :=
      sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
    subst hss
    have hvs0 := hvs
    replace hvs : List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
    have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    replace hcall : fcall G O P n (sigOf e).name [] [] vs = .Ok v :=
      hs0n ▸ hcall.call_of (hNA (List.ne_nil_of_mem he) _ hs0)
    rw [hs', hterm, eval_eq_term]
    simp only [smtArgs_spine, smtArgs, List.nil_append] at hfirst hs' ⊢
    rw [hus, hpe]
    -- the lambda is a variable of the query, whose value is the first argument
    unfold lamVarB at hvar
    rw [hpe] at hvar hfirst
    obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs
    have hnd : ((ptys D (sigOf e).params).map Prod.fst).Nodup := by
      have : (ptys D (sigOf e).params).map Prod.fst = ((sigOf e).params.map Prod.fst).map nm := by
        simp [ptys, List.map_map, Function.comp_def]
      rw [this]
      exact hpnd.map (fun _ _ h => nm_inj h)
    have hlen : (vs.map (trV D)).length = (ptys D (sigOf e).params).length := by
      simpa [ptys] using hvs.length_eq
    have hlc := eval_consts M (ptys D (sigOf e).params) (vs.map (trV D)) [] hnd hlen (by simp)
    rw [List.nil_append] at hlc
    rw [eval_spine _ _ _ rfl, hlc, hhd,
      (hcallsT n (hM.calls n)).1 _ hs0 [] vs v hvs0 (hs0n ▸ hcall)]
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := vs)
      (by simpa using hvs.length_eq.symm)
    have hEb : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
      intro x T hx w hw
      obtain ⟨u, hu, huT⟩ := bind_lookup (sigOf e).params vs bs hbs hvs x T hx
      rw [lookup_var_det hw hu]; exact huT
    cases hps : (sigOf e).params with
    | nil =>
      simp [hps, ptys] at hvar
    | cons q qs =>
      rw [hps] at hvar hfirst
      simp only [ptys, List.map_cons, List.any_eq_true] at hvar hfirst
      obtain ⟨x, _, hx⟩ := hvar
      split at hx
      case h_2 => simp at hx
      next B hxl =>
      simp only [decide_eq_true_eq] at hx
      obtain ⟨hxn, hxT⟩ := hx
      cases us with
      | nil => simp at hfirst
      | cons u us =>
        simp only at hfirst ⊢
        obtain ⟨c, hc, -, hsem'⟩ := hsem x.1 B hxl (by
          simp only [hpe, hps, ptys, List.map_cons, List.head?, Option.mem_def,
            Option.some.injEq, Prod.mk.injEq]
          exact ⟨hxn.symm ▸ rfl, hxT.symm⟩)
        cases vs with
        | nil => simp at hus
        | cons w ws =>
          simp only [List.map_cons, List.cons.injEq] at hus
          have hwc : trV D w = trV D c := by
            have hu : u = .UConst (nm x.1) (trT D B) := by
              simp only [decide_eq_true_eq] at hfirst
              rw [hfirst, hxn, hxT]
            rw [← hus.1, hu]
            exact hM.vars x.1 B hxl c hc
          have hval : ∃ m v', feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) =
              .Ok v' := by
            obtain ⟨v0, hv0, _⟩ := total_eval (G := G) (O := O) (P := P)
              (env := .Env (bind_types [] [] []) bs)
              (fun y T hy => bind_lookup _ _ bs hbs hvs y T hy) 0 hbty htot
              (by cases hr : (sigOf e).ret <;> simp_all [intBool])
            exact ⟨0, v0, hv0⟩
          obtain ⟨m, v', hb', hv'⟩ := hsem' n (w :: ws) v (hps ▸ hvs) (by simp [hwc])
            hcall bs (hps ▸ hbs) hval
          obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hEb hb'
          rw [← hps, hvM _ hwf' (hcallsT m (hM.calls m)) (hVgen bs hbs), ← hv',
            eval_eq_self hS.data hvT]
          rfl
  · simp at h


/-- The parameters of the lambda of the variables `xs`. -/
def lamParams (xs : List (Id × Ty)) : List Param := xs.map fun p => .Param p.1 p.2

theorem param_ids_lamParams : ∀ xs : List (Id × Ty), param_ids (lamParams xs) = xs.map Prod.fst
  | [] => rfl
  | (x, T) :: xs => by
    simp only [lamParams, List.map_cons, param_ids]
    exact congrArg _ (param_ids_lamParams xs)

theorem bindValues_triples : ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue),
    bindValues ks ws = triples ks ws
  | [], _ => by simp [bindValues, triples]
  | (_, _) :: _, [] => by simp [bindValues, triples]
  | (s, T) :: ks, w :: ws => by
    have := bindValues_triples ks ws
    simp only [bindValues] at this
    simp [bindValues, triples, this]

/-- The equation `e` of the applications of a lambda is that of the closure of its body: its
first parameter is a variable `c` of the query, of the type of the function values that a
dispatcher `s` of `S` applies, the others are the parameters `xs` of the lambda, its body is typed
with them and the variables of the query, the equation is that of the dispatcher at `c` and `xs`
with the translation of the body, and the value of `c` in `env` is the same value of Logos as the
closure of the body in `env`, which is of the type of `c`. -/
def LamClos (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (env : Env) (e : Equation) :
    Prop :=
  ∃ c C xs s, (sigOf e).params = (c, C) :: xs ∧ Γ.lookup c = some C ∧
    s ∈ S ∧ s.app = true ∧ s.name = (sigOf e).name ∧
    s.params.map Prod.snd = (sigOf e).params.map Prod.snd ∧ s.ret = (sigOf e).ret ∧
    ((sigOf e).params.map Prod.fst).Nodup ∧
    (∀ p ∈ (sigOf e).params, ∀ s' ∈ S, p.1 ≠ s'.name) ∧
    HasTy D S (xs ++ Γ) (bodyOf e) (sigOf e).ret ∧
    e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)) ∧
    (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) ∧
    ∃ cv, lookup_var (env_vars env) c = .Ok cv ∧
      HasV D (.ClosureV (lamParams xs) (bodyOf e) env) C ∧
      trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env)

/-- Function values of the type of the first parameter of the dispatcher `s` that have the same
results at every list of arguments and every fuel are the same value of Logos: the coding gives
one integer to closures that applying them doesn't tell apart. The coding by the closures with the
same values does (`trV_eq_of_fapply_eq` of `Inox/Extensional.lean`); the coding by the classes of
equivalent closures doesn't, as two closures that are written differently are in different
classes. -/
def AppExt (G : Graph) (O : Oracle) (P : Program) (D : List Data) (s : Sig) : Prop :=
  ∀ T f g, s.params.head?.map Prod.snd = some T → HasV D f T → HasV D g T →
    (∀ n vs, fapply G O P n f vs = fapply G O P n g vs) → trV D f = trV D g

/-- `AppExt` of each dispatcher of `S`. -/
def AppExts (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) : Prop :=
  ∀ s ∈ S, s.app = true → AppExt G O P D s

/-- The variables of the parameters of a lambda and of the query agree with the model where the
constants of the parameters are the arguments, in the environment of the application of its
closure, where the first parameter is the variable of the lambda. -/
theorem varsOk_closure {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    {M : SmtModel} (hVars : VarsOk D Γ (.Env tys vars) M) {c : Id} {C : Ty}
    {xs : List (Id × Ty)} (hpnd : c ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup)
    (hΓc : Γ.lookup c = some C) {cv w : Value} (hcv : lookup_var (env_vars (.Env tys vars)) c = .Ok cv)
    (hwc : trV D w = trV D cv) {ws : List Value}
    (hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs) {bs : List Binding}
    (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs) :
    VarsOk D (xs ++ Γ) (.Env tys (append_env bs vars))
      (setConsts M (bindValues (ptys D ((c, C) :: xs)) ((w :: ws).map (trV D)))) := by
  intro y U hy u' hu'
  simp only [env_vars] at hu'
  simp only [__smtx_model_eval]
  rw [lookup_setConsts]
  simp only [ptys, List.map_cons, bindValues, List.zipWith_cons_cons, bindingOf,
    List.find?_cons]
  rcases bound_cases hxs y with ⟨T, u'', h1, _, h3⟩ | ⟨h1, h2⟩
  · rw [lookup_append_some h1] at hy
    cases hy
    rw [lookup_bind_found vars hbs h3] at hu'
    cases hu'
    have hyc : (nm c == nm y) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro hcy
      have := nm_inj hcy
      subst this
      exact hpnd.1 (List.mem_map.mpr
        ⟨(c, U), (List.of_mem_zip (List.mem_of_find?_eq_some h3)).1, rfl⟩)
    simp only [hyc, Bool.false_and]
    have := bindingOf_bounds_found (D := D) (f := trV D) hpnd.2 h3
    rw [← bindValues_triples] at this
    simp only [ptys, bindValues, bindingOf] at this
    rw [this]
  · rw [lookup_append_none h1] at hy
    rw [lookup_bind_not vars hbs h2] at hu'
    by_cases hyc : y = c
    · subst hyc
      rw [hΓc] at hy
      cases hy
      simp only [env_vars] at hcv
      rw [hcv] at hu'
      cases hu'
      simp only [beq_self_eq_true, Bool.and_self]
      exact hwc
    · have hne : (nm c == nm y) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun h => hyc (nm_inj h).symm
      simp only [hne, Bool.false_and]
      have hnone := bindingOf_bounds_none (D := D) (ps := xs) (ws := ws.map (trV D))
        (a := nm y) (trT D U) (fun h => h2 (by
          obtain ⟨q, hq, he⟩ := List.mem_map.mp h
          exact List.mem_map.mpr ⟨q, hq, nm_inj he⟩))
      rw [← bindValues_triples] at hnone
      simp only [ptys, bindValues, bindingOf] at hnone
      rw [hnone]
      have := hVars y U hy u' hu'
      simpa only [__smtx_model_eval] using this

set_option maxHeartbeats 1000000 in
/-- An instance of the equation of a lambda that is the closure of its body, at an application
that evaluation goes through, holds: the application is one of a value that is the same value of
Logos as the closure, so the closure has a result at the arguments, the value of its body, which
is the same value of Logos. -/
theorem lamClos0_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Lc : List Equation}
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ e ∈ Lc, LamClos D S Γ env e) {φ : SmtTerm}
    (h : p.lamClos0 J Lc φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamClos0 at h
  split at h
  · next g lhs rhs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hreach⟩, e, he, ⟨hinst, hhead⟩, hfirst⟩ := h
    obtain ⟨c, C, xs, s0, hps, hΓc, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
      -, cv, hcv, hclo, hcveq⟩ := hL e he
    simp only [eqInstB, Bool.and_eq_true, decide_eq_true_eq] at hinst
    obtain ⟨⟨hparams, hb⟩, hsubst⟩ := hinst
    obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
    have hs' : __smtx_model_eval M (.eq lhs rhs) = __smtx_model_eval
        (setConsts M (bindValues e.params ((smtArgs lhs).map (__smtx_model_eval M))))
        (__eo_to_smt e.term) := by
      rw [← hsubst, eval_subst hσ M _ hb, bindingValues_bindParams]
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.eq lhs rhs)) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · rw [hbg, hs', hterm, eval_eq_term]
      obtain ⟨b, hb'⟩ := eval_eq_bool (__smtx_model_eval _ _) (__smtx_model_eval _ _)
      rw [hb']
      cases b <;> rfl
    rw [hbg]
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
    obtain ⟨s', hs'S, us, vs, hl, hus, hvs, n, v, hcall⟩ :=
      called_of_reachedBy hO hty hS hP hE hM hJ hK hreach
    subst hl
    simp only [lhsOf, hterm, smtHead_spine, smtHead] at hhead
    have hss : s0 = s' :=
      sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
    subst hss
    have hvs0 := hvs
    replace hvs : List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
    have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    -- the call is an application of its first argument
    rcases sres_cases hP hs0 hcall with ⟨hf, -⟩ | ⟨hA, w, ws, rfl, hca⟩
    · rw [happ] at hf; cases hf
    rw [hs', hterm, eval_eq_term]
    simp only [smtArgs_spine, smtArgs, List.nil_append] at hfirst hs' ⊢
    rw [hus, hpe]
    obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs
    have hnd : ((ptys D (sigOf e).params).map Prod.fst).Nodup := by
      have : (ptys D (sigOf e).params).map Prod.fst = ((sigOf e).params.map Prod.fst).map nm := by
        simp [ptys, List.map_map, Function.comp_def]
      rw [this]
      exact hpnd.map (fun _ _ h => nm_inj h)
    have hlen : ((w :: ws).map (trV D)).length = (ptys D (sigOf e).params).length := by
      simpa [ptys] using hvs.length_eq
    have hlc := eval_consts M (ptys D (sigOf e).params) ((w :: ws).map (trV D)) [] hnd hlen
      (by simp)
    rw [List.nil_append] at hlc
    rw [eval_spine _ _ _ rfl, hlc, hhd,
      (hcallsT n (hM.calls n)).2.1 _ hs0 happ w ws v hvs0 hca]
    -- the first argument is the same value of Logos as the closure
    rw [hpe, hps] at hfirst
    cases us with
    | nil => simp at hus
    | cons u us =>
    simp only [ptys, List.map_cons, decide_eq_true_eq] at hfirst
    simp only [List.map_cons, List.cons.injEq] at hus
    have hwc : trV D w = trV D cv := by
      rw [← hus.1, hfirst]
      exact hM.vars c C hΓc cv hcv
    rw [hps] at hvs
    simp only [List.map_cons] at hvs
    cases hvs with
    | cons hwC hws =>
    obtain ⟨m, v0, hv0, hvv⟩ := hA.2.2.2.2.1 n w ws v (.ClosureV (lamParams xs) (bodyOf e) env) ws
      hvs0 (hs0p ▸ hps ▸ List.Forall₂.cons hclo hws)
      (by show trV D w :: ws.map (trV D) = _ :: ws.map (trV D); rw [hwc.trans hcveq]) hca
    cases env with
    | Env tys vars =>
    rw [fapply] at hv0
    split at hv0
    · cases hv0
    rw [param_ids_lamParams] at hv0
    split at hv0
    case h_2 => cases hv0
    case h_3 => cases hv0
    next bs hbs =>
    have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs :=
      List.forall₂_map_right_iff.mp hws
    have hEb := envTy_bounds hE hxs hbs
    rw [hps] at hpnd
    simp only [List.map_cons, List.nodup_cons] at hpnd
    have hV1 : VarsOk D (xs ++ Γ) (.Env tys (append_env bs vars))
        (setConsts M (bindValues (ptys D (sigOf e).params) ((w :: ws).map (trV D)))) := by
      intro y U hy u' hu'
      simp only [env_vars] at hu'
      simp only [__smtx_model_eval]
      rw [lookup_setConsts, hps]
      simp only [ptys, List.map_cons, bindValues, List.zipWith_cons_cons, bindingOf,
        List.find?_cons]
      rcases bound_cases hxs y with ⟨T, u'', h1, _, h3⟩ | ⟨h1, h2⟩
      · rw [lookup_append_some h1] at hy
        cases hy
        rw [lookup_bind_found vars hbs h3] at hu'
        cases hu'
        have hyc : (nm c == nm y) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro hcy
          have := nm_inj hcy
          subst this
          exact hpnd.1 (List.mem_map.mpr
            ⟨(c, U), (List.of_mem_zip (List.mem_of_find?_eq_some h3)).1, rfl⟩)
        simp only [hyc, Bool.false_and]
        have := bindingOf_bounds_found (D := D) (f := trV D) hpnd.2 h3
        rw [← bindValues_triples] at this
        simp only [ptys, bindValues, bindingOf] at this
        rw [this]
      · rw [lookup_append_none h1] at hy
        rw [lookup_bind_not vars hbs h2] at hu'
        by_cases hyc : y = c
        · subst hyc
          rw [hΓc] at hy
          cases hy
          simp only [env_vars] at hcv
          rw [hcv] at hu'
          cases hu'
          simp only [beq_self_eq_true, Bool.and_self]
          exact hwc
        · have hne : (nm c == nm y) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            exact fun h => hyc (nm_inj h).symm
          simp only [hne, Bool.false_and]
          have hnone := bindingOf_bounds_none (D := D) (ps := xs) (ws := ws.map (trV D))
            (a := nm y) (trT D U) (fun h => h2 (by
              obtain ⟨q, hq, he⟩ := List.mem_map.mp h
              exact List.mem_map.mpr ⟨q, hq, nm_inj he⟩))
          rw [← bindValues_triples] at hnone
          simp only [ptys, bindValues, bindingOf] at hnone
          rw [hnone]
          have := hM.vars y U hy u' hu'
          simpa only [__smtx_model_eval] using this
    obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP (m - 1)) hbty _ _ hEb hv0
    rw [hvM _ hwf' (hcallsT (m - 1) (hM.calls (m - 1))) hV1, hvv, eval_eq_self hS.data hvT]
    rfl
  · simp at h

/-- `(=> g ψ)` gives `(=> g (=> h ψ))` for a Boolean `h`, where `ψ` is an equation. -/
theorem eval_imp_guard (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {g h x y : SmtTerm}
    (hg : __smtx_typeof g = .Bool) (hh : __smtx_typeof h = .Bool)
    (h0 : __smtx_model_eval M (.imp g (.eq x y)) = .Boolean true) :
    __smtx_model_eval M (.imp g (.imp h (.eq x y))) = .Boolean true := by
  change __smtx_model_eval_imp (__smtx_model_eval M g)
    (__smtx_model_eval M (.eq x y)) = _ at h0
  show __smtx_model_eval_imp (__smtx_model_eval M g)
    (__smtx_model_eval_imp (__smtx_model_eval M h) (__smtx_model_eval M (.eq x y))) = _
  obtain ⟨bg, hbg⟩ := eval_bool hty hw hg
  obtain ⟨bk, hbk⟩ := eval_bool hty hw hh
  obtain ⟨be, hbe⟩ : ∃ b, __smtx_model_eval M (.eq x y) = .Boolean b := by
    show ∃ b, __smtx_model_eval_eq _ _ = _
    unfold __smtx_model_eval_eq
    split <;> exact ⟨_, rfl⟩
  rw [hbg, hbe] at h0
  rw [hbg, hbk, hbe]
  cases bg <;> cases bk <;> cases be <;> first | rfl | exact h0

/-- An instance of an equation of the applications of a lambda at a call that gives a value
holds, guarded or not by whether the application fails. -/
theorem lamEq_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Ls : List Equation} (hNA : Ls ≠ [] → NoApp S)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {φ : SmtTerm}
    (h : p.lamEq D Γ J Ls φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamEq at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact lamEq0_sound hO hty hS hP hNA hE hM hJ hL h
  · split at h
    · next g k ψ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h0 := lamEq0_sound hO hty hS hP hNA hE hM hJ hL h.2
      unfold Paths.lamEq0 at h
      split at h
      · next g' lhs rhs heq =>
        cases heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact eval_imp_guard hty hM.wf h.2.1.1 h.1 h0
      · simp at h
    · simp at h

/-- `lamClos0_sound`, also for the instances that only hold unless the application fails. -/
theorem lamClos_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Lc : List Equation}
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hL : ∀ e ∈ Lc, LamClos D S Γ env e) {φ : SmtTerm}
    (h : p.lamClos J Lc φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.lamClos at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact lamClos0_sound hO hty hS hP hE hM hJ hL h
  · split at h
    · next g k ψ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h0 := lamClos0_sound hO hty hS hP hE hM hJ hL h.2
      unfold Paths.lamClos0 at h
      split at h
      · next g' lhs rhs heq =>
        cases heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact eval_imp_guard hty hM.wf h.2.1.1 h.1 h0
      · simp at h
    · simp at h

/-- The literal of the failure of an application that evaluation goes through is false: the
application has a value, and the function of the failures of applications is true only where
they have none (`FailSig`). -/
theorem failsAt_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (h : p.failsAt D S J K c = true) : __smtx_model_eval M c = SmtValue.Boolean false := by
  simp only [Paths.failsAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd, ⟨hdc, hsp⟩, sF, hsF, ⟨hfail, hhF⟩, s, hs, ⟨happ, hty'⟩, hreach⟩ := h
  have hps := tysBeq_eq _ _ hty'
  obtain ⟨s', hs'S, us, vs, hl, hus, hvs, n, v, hcall⟩ :=
    called_of_reachedBy hO hty hS hP hE hM hJ hK hreach
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs'S (nm_inj (uconst_inj hhead))
  subst hss
  rcases sres_cases hP hs hcall with ⟨hf, -⟩ | ⟨-, f, xs, rfl, hca⟩
  · rw [happ] at hf; cases hf
  have hcF := (hM.calls 1).2.2 sF hsF hfail f xs (hps ▸ hvs)
  rw [decide_eq_false (fun h : Fails G O P f xs => h n v hca)] at hcF
  have hev : __smtx_model_eval M d.2 = SmtValue.Boolean false := by
    rw [← hsp, hhF, eval_spine _ _ _ rfl, hargs, hus, hcF]
  rw [← hdc]
  exact Inox.eval_eq_bool (hM.defs d hd) hev

/-- A fact that `Paths.unreach` accepts holds. -/
theorem unreach_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {φ : SmtTerm}
    (h : p.unreach D S J φ = true) : __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.unreach at h
  split at h
  · next g c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg, hc⟩, h⟩ := h
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    obtain ⟨bc, hbc⟩ := eval_bool hty hM.wf hc
    cases bg
    · simp only [__smtx_model_eval, hbg, hbc]
      cases bc <;> rfl
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
        (lits_sound g true hbg)) hM.known)
    have hf := failsAt_sound hO hty hS hP hE hM hJ hK h
    simp only [__smtx_model_eval, hbg, hf]
    rfl
  · next c =>
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
        (lits_sound (M := M) (.Boolean true) true rfl)) hM.known)
    have hf := failsAt_sound hO hty hS hP hE hM hJ hK h
    simp only [__smtx_model_eval, hf]
    rfl
  · cases h

/-- The values of the applications of a function of failures to a lambda: where they are, they
say whether the body of the equation of the lambda gets no value: it gets none where they are
true, and one where they are false at arguments of the types of its parameters. -/
def FailOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (Ls : List Equation) (Fl : List SmtTerm) : Prop :=
  ∀ F ∈ Fl, ∀ s ∈ S, F = .UConst (nm s.name) (s.toDef D).ty → ∀ e ∈ Ls, ∀ x,
    Γ.lookup x = some .IntegerType → e.params.head? = some (nm x, .Int) →
    ∃ c, lookup_var (env_vars env) x = .Ok c ∧ ∀ ws,
      List.Forall₂ (HasV D) (c :: ws) (s.params.map Prod.snd) →
      (∃ n b, fcall G O P n s.name [] [] (c :: ws) = .Ok (.BoolV b)) ∧
      ∀ n b, fcall G O P n s.name [] [] (c :: ws) = .Ok (.BoolV b) →
        ∀ bs, bind_all ((sigOf e).params.map Prod.fst) (c :: ws) = .Ok bs →
          (b = true → ∀ m v, feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) ≠ .Ok v) ∧
          (List.Forall₂ (HasV D) (c :: ws) ((sigOf e).params.map Prod.snd) → b = false →
            ∃ m v, feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) = .Ok v)

/-- The witnesses hold: where the values of the two lambdas differ, their applications at the
values of the arguments fail differently, or don't fail and the value of whether they differ is
true. -/
def WitOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env)
    (Ws : List Wit) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cs cd n ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
    List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
    lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
    fcall G O P n w.1.name [] [] (ca :: cs) = .Ok (.BoolV ba) ∧
    fcall G O P n w.1.name [] [] (cb :: cs) = .Ok (.BoolV bb) ∧
    (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true)

/-- An assumption that the body of a call that gives a value goes through holds. -/
theorem assumesBody_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {ψ c' : SmtTerm} (hpar : Called G O P D S M c') (h : assumesBody D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, Bool.and_eq_true, decide_eq_true_eq, smtHead_spine, smtArgs_spine,
    smtHead, smtArgs, List.nil_append] at h
  obtain ⟨⟨⟨hhead, hparams⟩, hr⟩, hnb⟩ := h
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  obtain ⟨_, _, h | ⟨x, T, q, _, _, rfl, _⟩⟩ :=
    assumed_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  · exact h.2
  · simp [tr, exs, ptys, paramPairs, substSmt, noBinder] at hnb

theorem noVarB_andT : ∀ ts : List SmtTerm, (∀ t ∈ ts, noVarB t = true) →
    noVarB (andT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, noVarB, Bool.and_eq_true]
    exact ⟨h t (.head _), noVarB_andT ts fun u hu => h u (.tail _ hu)⟩

theorem noVarB_orT : ∀ ts : List SmtTerm, (∀ t ∈ ts, noVarB t = true) →
    noVarB (orT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [orT, noVarB, Bool.and_eq_true]
    exact ⟨h t (.head _), noVarB_orT ts fun u hu => h u (.tail _ hu)⟩

theorem noVarB_spine : ∀ (us : List SmtTerm) (f : SmtTerm), noVarB f = true →
    (∀ u ∈ us, noVarB u = true) → noVarB (spine f us) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, h =>
    noVarB_spine as (.Apply f a) (by simp [noVarB, hf, h a (.head _)])
      fun u hu => h u (.tail _ hu)

/-- The term of an expression of the fragment has no variable. -/
theorem noVarB_tr {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : noVarB (tr D S Γ e) = true := by
  induction h with
  | var hx hT => simp [tr, hx, noVarB]
  | int i => rfl
  | bool b => rfl
  | @and Γ es _ ih =>
    simp only [tr, trs_eq]
    exact noVarB_andT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @or Γ es _ ih =>
    simp only [tr, trs_eq]
    exact noVarB_orT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @invoke Γ s args hs hl _ ih =>
    simp only [tr, hs, trs_eq]
    refine noVarB_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    simp only [tr, tyE_eq hf, hs, trs_eq]
    refine noVarB_spine _ _ rfl fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ihf
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) hl ih e he
  | assume _ _ _ ihb => simpa [tr] using ihb
  | assumeAll _ _ _ _ ihb => simpa [tr] using ihb
  | @adt Γ c d i fs args hc hl _ ih =>
    simp only [tr, hc, trs_eq]
    refine noVarB_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @tuple Γ es Ts _ hl _ ih =>
    simp only [tr, trs_eq]
    split
    · refine noVarB_spine _ _ rfl fun t ht => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact all_of_zip (Q := fun a => noVarB (tr D S Γ a) = true) hl ih e he
    · rfl
  | isCons hc _ ih => simpa [tr, hc, noVarB] using ih
  | sel hx _ ih => simpa [tr, hx, noVarB] using ih
  | frac _ => simp only [tr, lit, noVarB]; split <;> split <;> simp [noVarB]
  | setEmpty _ => simp [tr, trs, noVarB]
  | setOne _ _ ih => simpa [tr, trs, noVarB] using ih
  | _ => simp only [tr]; (try split) <;> (try split) <;> simp_all [noVarB]

theorem mem_bindParams_snd : ∀ {ps : List (native_String × SmtType)} {us : List SmtTerm}
    {e : native_String × SmtType × SmtTerm}, e ∈ bindParams ps us → e.2.2 ∈ us
  | [], _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, h => by simp [bindParams] at h
  | _ :: ps, u :: us, e, h => by
    simp only [bindParams, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindParams_snd (ps := ps) h)

/-- Where a universal quantifier that a body assumes is true for Inox, its body is true in the
model where the parameters of the function have the values of the call and its variable a value
of its sort. -/
theorem bodyForall_at (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P) {s : Sig} (hs : s ∈ S) {vs : List Value}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd)) {bs : List Binding}
    (hbs : bind_all (s.params.map Prod.fst) vs = .Ok bs) {n : Int} {x : Id} {T : Ty} {q : Expr}
    (hB : QBinder D S x T) (hq : HasTy D S ((x, T) :: s.params) q .BooleanType)
    (hF : feval G O P n (Env.Env (bind_types [] [] []) bs) (.Forall [.Param x T] q) =
      .Ok (.BoolV true))
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) {w : SmtValue}
    (hwT : __smtx_typeof_value w = trT D T) :
    __smtx_model_eval (setConsts M (bindValues ((nm x, trT D T) :: ptys D s.params)
      (w :: vs.map (trV D)))) (tr D S ((x, T) :: s.params) q) = SmtValue.Boolean true := by
  obtain ⟨u, rfl, huT, hu⟩ :=
    value_of_typeof hO hS.data hP.data hpl (Env.Env (bind_types [] [] []) bs) hB hwT
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro y U hy v hv
    obtain ⟨u', hu', hu'T⟩ := bind_lookup s.params vs bs hbs hvs y U hy
    rw [lookup_var_det hv hu']; exact hu'T
  rw [feval] at hF
  split at hF
  · cases hF
  · split at hF
    · cases hF
    split at hF
    · next h3 =>
      simp only [decide_eq_true_eq] at h3
      have hi := h3 [u]
      rw [(pht_one hO P _ x T [u]).2 ⟨u, rfl, hu⟩] at hi
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
      rw [instance_one] at hi
      let s' : Sig := { s with params := (x, T) :: s.params }
      have hfr : ∀ p ∈ s'.params, ∀ s'' ∈ S, p.1 ≠ s''.name := by
        intro p hp s'' hs''
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hB.fresh s'' hs''
        · exact hS.fresh s hs p hp s'' hs''
      have hvs' : List.Forall₂ (HasV D) (u :: vs) (s'.params.map Prod.snd) := .cons huT hvs
      obtain ⟨hw', hc', hV'⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
      have hb' : bind_all (s'.params.map Prod.fst) (u :: vs) = .Ok (.Binding x u :: bs) := by
        simp [s', bind_all, hbs]
      obtain ⟨_, hM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) hq _ _
        (envTy_bound hE huT) hi
      exact hM _ hw' (hc' n (hc n)) (hV' _ hb')
    · cases hF

/-- An instance of a universal quantifier that a body assumes, where evaluation goes through the
assumption in a call that gives a value, holds, in a program without refinements. -/
theorem bodyInstB_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {ψ c' : SmtTerm} (hpar : Called G O P D S M c') (h : bodyInstB D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [bodyInstB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hnv, e, he, ⟨hhead, hparams⟩, a, _, h⟩ := h
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead, smtArgs,
    List.nil_append] at hhead hparams hnv h
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  have hnvσ : ∀ q ∈ bindParams e.params us, noVarB q.2.2 = true :=
    fun q hq => hnv _ (mem_bindParams_snd hq)
  have hWB : BinderFree (substSmt (bindParams e.params us)) :=
    fun t ht => noBinder_substSmt (fun q hq => noBinder_of_noVarB _ (hnvσ q hq)) t ht
  obtain ⟨hr, hm⟩ := h
  split at hm
  · next s T b hφ =>
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨kc, _, hpk, rfl⟩ := hm
    obtain ⟨bs, hbs, hA⟩ :=
      assumed_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
    rcases hA with ⟨hnb, _⟩ | ⟨x, T', q, hB, hq, hφ', hF⟩
    · have := hnb hWB
      rw [hφ] at this
      simp [noBinder] at this
    · rw [hφ, tr_forall] at hφ'
      simp only [substSmt, boundSubst, ptys, List.map, SmtTerm.not.injEq,
        SmtTerm.exists.injEq] at hφ'
      obtain ⟨rfl, rfl, rfl⟩ := hφ'
      obtain ⟨hσk, hk⟩ := params_of_paramsB hty hw hpk
      rw [substVar_subst _ _ _ hnvσ _ (noVarB_tr hq)]
      have hb := List.forall₂_cons.mp hk
      rw [eval_subst (by simpa [bindParams] using hσk) M _ (noBinder_tr hq)]
      have hbv : bindingValues M ((nm x, trT D T', SmtTerm.UConst kc.1 kc.2) ::
          bindParams e.params us) = bindValues ((nm x, trT D T') :: ptys D (sigOf e).params)
            (__smtx_model_eval M (.UConst kc.1 kc.2) :: vs.map (trV D)) := by
        rw [← hpe, ← hus]
        simp only [bindingValues, List.map_cons, bindValues, List.zipWith_cons_cons]
        have := bindingValues_bindParams M e.params us
        simp only [bindingValues, bindValues] at this
        rw [this]
      rw [hbv]
      exact bodyForall_at hO hty hS hP hpl hs hvs hbs hB hq hF hw hcalls hb.1.1
  · simp at hm

/-- A clause that states an instance of a universal quantifier that a body assumes, where the
guard of the call holds, is true, in a program without refinements. -/
theorem bodyInst_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G P D S e) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {φ : SmtTerm} (h : p.bodyInst D S J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.bodyInst at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, q, hq, hk, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      have hpar := hJ q hq (hK _ (known_mem hk))
      have hψv : __smtx_model_eval M ψ = SmtValue.Boolean true := by
        rcases Bool.or_eq_true_iff.mp ha with ha | ha
        · exact bodyInstB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar ha
        · obtain ⟨h', ψ', rfl⟩ : ∃ h' ψ', ψ = .imp h' ψ' := by
            cases ψ <;> simp_all
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          have hψ' := bodyInstB_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar ha.2
          show __smtx_model_eval_imp (__smtx_model_eval M h') (__smtx_model_eval M ψ') = _
          rw [hψ']
          exact eval_imp_true hty hM.wf ha.1
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

/-- A clause that states an assumption of a call whose guard holds is true. -/
theorem assumed_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G P D S e) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {φ : SmtTerm} (h : p.assumed D S J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.assumed at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, q, hq, hk, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      rw [assumesBody_sound hO hty hS hP hE hM.wf hM.calls hK
        (hJ q hq (hK _ (known_mem hk))) ha]
      exact eval_imp_true hty hM.wf hg
  · simp at h

/-- The terms of the predicate have the values of their variables. -/
theorem eval_trP {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hσ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ (e : Expr) {v : Value}, pevalE ρ e = some v → __smtx_model_eval M (trP σ e) = trV D v
  | .IntegerLiteral i, v, h => by
    simp only [pevalE, Option.some.injEq] at h; subst h; simp [trP, __smtx_model_eval, trV]
  | .BooleanLiteral b, v, h => by
    simp only [pevalE, Option.some.injEq] at h; subst h; simp [trP, __smtx_model_eval, trV]
  | .Variable x, v, h => by
    obtain ⟨u, hu, hv⟩ := hσ x v h
    simp [trP, hu, hv]
  | .LessThan a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_lt, native_zlt]
    · cases h
  | .GreaterThan a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt]
    · cases h
  | .LessEquals a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_leq, native_zleq, SmtValue.Boolean.injEq]
      rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm
    · cases h
  | .GreaterEquals a b, v, h => by
    simp only [pevalE] at h
    split at h
    · next m k ha hb =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, eval_trP hσ b hb, trV,
        __smtx_model_eval_geq, __smtx_model_eval_leq, native_zleq, SmtValue.Boolean.injEq]
      rw [← decide_not]; exact decide_eq_decide.mpr Int.not_lt.symm
    · cases h
  | .Not a, v, h => by
    simp only [pevalE] at h
    split at h
    · next b ha =>
      cases h
      simp only [trP, __smtx_model_eval, eval_trP hσ a ha, trV, __smtx_model_eval_not,
        native_not]
    · cases h

/-- The values of the parameters, and those of their arguments. -/
theorem lookup_zip_vals {M : SmtModel} {D : List Data} (x : Id) :
    ∀ (xs : List Id) (us : List SmtTerm) (vs : List Value),
      us.map (__smtx_model_eval M) = vs.map (trV D) →
      ((∀ w, (xs.zip vs).lookup x = some w → ∃ u, (xs.zip us).lookup x = some u ∧
          __smtx_model_eval M u = trV D w) ∧
        ∀ u, (xs.zip us).lookup x = some u → ∃ w, (xs.zip vs).lookup x = some w ∧
          __smtx_model_eval M u = trV D w) ∧
        ((xs.zip vs).lookup x = none ↔ (xs.zip us).lookup x = none)
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => by simp
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | z :: xs, u :: us, w :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := lookup_zip_vals x xs us vs h.2
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hx : (x == z) = true
    · simp only [hx, Option.some.injEq]
      exact ⟨⟨fun w' hw => ⟨u, rfl, hw ▸ h.1⟩, fun u' hu => ⟨w, rfl, hu ▸ h.1⟩⟩,
        by simp⟩
    · simp only [Bool.not_eq_true] at hx
      simp only [hx]
      exact ⟨⟨h1, h2⟩, h3⟩

theorem lookup_snoc_vals {M : SmtModel} {D : List Data} {xs : List Id} {us : List SmtTerm}
    {vs : List Value} (h : us.map (__smtx_model_eval M) = vs.map (trV D)) (y : Id) {t : SmtTerm}
    {v : Value} (ht : __smtx_model_eval M t = trV D v) :
    ∀ x w, (xs.zip vs ++ [(y, v)]).lookup x = some w → ∃ u,
      (xs.zip us ++ [(y, t)]).lookup x = some u ∧ __smtx_model_eval M u = trV D w := by
  intro x w hw
  obtain ⟨⟨h1, _⟩, h3⟩ := lookup_zip_vals x xs us vs h
  rw [List.lookup_append] at hw ⊢
  cases hl : (xs.zip vs).lookup x with
  | some w' =>
    rw [hl] at hw
    cases hw
    obtain ⟨u, hu, hv⟩ := h1 _ hl
    exact ⟨u, by rw [hu]; rfl, hv⟩
  | none =>
    rw [hl] at hw
    rw [h3.mp hl]
    simp only [Option.none_or, List.lookup_cons, List.lookup_nil] at hw ⊢
    by_cases hx : (x == y) = true
    · simp only [hx, Option.some.injEq] at hw ⊢
      exact ⟨t, rfl, hw ▸ ht⟩
    · simp only [Bool.not_eq_true] at hx
      simp [hx] at hw

/-- The values of the parameters and those of more variables, and their terms. -/
theorem lookup_append_vals {M : SmtModel} {D : List Data} {xs : List Id} {us : List SmtTerm}
    {vs : List Value} (h : us.map (__smtx_model_eval M) = vs.map (trV D))
    {ρ : List (Id × Value)} {σ : List (Id × SmtTerm)}
    (hρ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) :
    ∀ x w, (xs.zip vs ++ ρ).lookup x = some w → ∃ u,
      (xs.zip us ++ σ).lookup x = some u ∧ __smtx_model_eval M u = trV D w := by
  intro x w hw
  obtain ⟨⟨h1, _⟩, h3⟩ := lookup_zip_vals x xs us vs h
  rw [List.lookup_append] at hw ⊢
  cases hl : (xs.zip vs).lookup x with
  | some w' =>
    rw [hl] at hw
    cases hw
    obtain ⟨u, hu, hv⟩ := h1 _ hl
    exact ⟨u, by rw [hu]; rfl, hv⟩
  | none =>
    rw [hl] at hw
    rw [h3.mp hl]
    simp only [Option.none_or] at hw ⊢
    exact hρ x w hw

theorem lookup_cons_vals {M : SmtModel} {D : List Data} {ρ : List (Id × Value)}
    {σ : List (Id × SmtTerm)}
    (hρ : ∀ x w, ρ.lookup x = some w → ∃ u, σ.lookup x = some u ∧
      __smtx_model_eval M u = trV D w) (y : Id) {t : SmtTerm} {v : Value}
    (ht : __smtx_model_eval M t = trV D v) :
    ∀ x w, ((y, v) :: ρ).lookup x = some w → ∃ u,
      ((y, t) :: σ).lookup x = some u ∧ __smtx_model_eval M u = trV D w := by
  intro x w hw
  simp only [List.lookup_cons] at hw ⊢
  by_cases hx : (x == y) = true
  · simp only [hx, Option.some.injEq] at hw ⊢
    exact ⟨t, rfl, hw ▸ ht⟩
  · simp only [Bool.not_eq_true] at hx
    simp only [hx] at hw ⊢
    exact hρ x w hw

/-- The values of the variables of the query that the predicates mention, and their constants. -/
theorem lookup_outer_vals {M : SmtModel} {D : List Data} {Γ : List (Id × Ty)} {env : Env}
    (hV : VarsOk D Γ env M) : ∀ {os : List (Id × Id)} {ρo : List (Id × Value)},
    OuterV env os ρo → os.all (fun o => (Γ.lookup o.2).isSome) = true →
    ∀ x w, ρo.lookup x = some w → ∃ u, (outerTerms D Γ os).lookup x = some u ∧
      __smtx_model_eval M u = trV D w
  | [], _, h, _, x, w, hw => by cases h; simp at hw
  | o :: os, _, h, hall, x, w, hw => by
    cases h with
    | @cons _ q _ ρo hq hr =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hall.1
      refine lookup_cons_vals (y := o.1) (v := q.2) (lookup_outer_vals hV hr hall.2) ?_ x w
        (by rw [← hq.1]; exact hw)
      simp only [hT]
      exact hV _ _ hT _ hq.2

/-- What `Paths.refined` accepts holds. -/
theorem refined_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Rr : List ResultRef} (hNA : Rr ≠ [] → NoApp S)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hRr : RrOk G O P D S Rr)
    {φ : SmtTerm} (h : p.refined D S J Rr φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.refined at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, e, he, d, hd, ⟨⟨⟨⟨hhead, hlen⟩, hgd⟩, hpsi⟩, hreach⟩⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      obtain ⟨s, hs, us, vs, hc, hus, hvs, n, v, hv⟩ :=
        called_of_reachedBy hO hty hS hP hEnv hM hJ hK hreach
      rw [hc, smtHead_spine] at hhead
      simp only [smtHead, decide_eq_true_eq] at hhead
      have hname : s.name = e.g := nm_inj hhead
      have hargs : smtArgs d.2 = us := by rw [hc, smtArgs_spine]; simp [smtArgs]
      rw [hargs] at hlen hgd hpsi
      have hvlen : vs.length = e.xs.length := by
        rw [← hlen, ← List.length_map (f := trV D), ← hus, List.length_map]
      have hcv : __smtx_model_eval M d.2 = trV D v := by
        rw [hc, eval_spine M _ _ rfl, hus]
        exact (hM.calls n).sres hs hvs hv
      replace hv := hv.call_of (hNA (List.ne_nil_of_mem he) _ hs)
      rw [hname] at hv
      have hp : pevalE (e.xs.zip vs ++ [(e.y, v)]) e.p = some (.BoolV true) := by
        have hr := hRr e he s hs hname n vs v hvs hv hvlen
        unfold guardB at hgd
        split at hgd
        · next hnone => rw [hnone] at hr; exact hr
        · next x h' hsome =>
          rw [hsome] at hr
          obtain ⟨⟨m, w, hw⟩, hall⟩ := hr
          split at hgd
          · next u sh hu hsh =>
            simp only [decide_eq_true_eq] at hgd
            obtain ⟨hpar, rfl⟩ := hgd
            obtain ⟨hsh', hshn⟩ := findSig_spec hsh
            obtain ⟨⟨_, h2⟩, _⟩ := lookup_zip_vals (M := M) (D := D) x e.xs us vs hus
            obtain ⟨w', hw', hu'⟩ := h2 _ hu
            have hcall := (hM.calls m).1 sh hsh' [] [] w (by rw [hpar]; exact .nil)
              (by rw [hshn]; exact hw)
            simp only [List.map_nil, applyAll, hshn] at hcall
            exact hall m w hw w' hw' (hu'.symm.trans hcall)
          · cases hgd
      have hψt : __smtx_model_eval M ψ = .Boolean true := by
        rcases hpsi with hpsi | ⟨hd1, hd1r, hpsi⟩
        · rw [hpsi]
          exact eval_trP (lookup_snoc_vals hus e.y hcv) e.p hp
        · have hdd := hM.defs d hd
          simp only [__smtx_model_eval] at hdd
          rw [eval_eq_veq (by rw [(hty.1 M d.1 hM.wf hd1).1]; exact hd1r)] at hdd
          simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hdd
          rw [hpsi]
          exact eval_trP (lookup_snoc_vals hus e.y (hdd.trans hcv)) e.p hp
      rw [hbg, hψt]
      rfl
  · simp at h

/-- What `refForm` accepts holds where the refinement holds of the value of the call `d.2` that
`d.1` names. -/
theorem refForm_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {d : SmtTerm × SmtTerm}
    (hd : __smtx_model_eval M (.eq d.1 d.2) = .Boolean true) {D : List Data}
    {xs : List Id} {us : List SmtTerm} {y : Id} {p : Expr} {σ : List (Id × SmtTerm)}
    {ρ : List (Id × Value)} {v : Value} (hcv : __smtx_model_eval M d.2 = trV D v)
    (hσ : ∀ t, (∀ x w, ρ.lookup x = some w → ∃ u, ((xs.zip us) ++ ((y, t) :: σ)).lookup x = some u ∧
      __smtx_model_eval M u = trV D w) → __smtx_model_eval M t = trV D v →
      __smtx_model_eval M (trP ((xs.zip us) ++ ((y, t) :: σ)) p) = .Boolean true)
    (hρ : ∀ t, __smtx_model_eval M t = trV D v → ∀ x w, ρ.lookup x = some w → ∃ u,
      ((xs.zip us) ++ ((y, t) :: σ)).lookup x = some u ∧ __smtx_model_eval M u = trV D w)
    {ψ : SmtTerm} (h : refForm K d.1 (trP (xs.zip us ++ ((y, d.2) :: σ)) p)
      (trP (xs.zip us ++ ((y, d.1) :: σ)) p) ψ = true) :
    __smtx_model_eval M ψ = .Boolean true := by
  have hbase : ∀ φ, (decide (φ = trP (xs.zip us ++ ((y, d.2) :: σ)) p) ||
      decide (__smtx_typeof d.1 ≠ .None ∧ __smtx_typeof d.1 ≠ .RegLan ∧
        φ = trP (xs.zip us ++ ((y, d.1) :: σ)) p)) = true → __smtx_model_eval M φ = .Boolean true := by
    intro φ hφ
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hφ
    rcases hφ with hφ | ⟨hd1, hd1r, hφ⟩
    · rw [hφ]; exact hσ _ (hρ _ hcv) hcv
    · have hdd := hd
      simp only [__smtx_model_eval] at hdd
      rw [eval_eq_veq (by rw [(hty.1 M d.1 hw hd1).1]; exact hd1r)] at hdd
      simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at hdd
      rw [hφ]; exact hσ _ (hρ _ (hdd.trans hcv)) (hdd.trans hcv)
  unfold refForm at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact hbase ψ (by simpa using h)
  · split at h
    · next b φ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hb := hK _ (known_mem h.1)
      have hφ := hbase φ h.2
      simp only [__smtx_model_eval, hb, hφ]
      rfl
    · cases h

/-- A term that `chainB` accepts has a value of its chain. -/
theorem chain_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hNA : NoApp S) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {K : List (SmtTerm × Bool)} (hK : KSound M K) {z : Id} {w0 : Value}
    (hw0 : lookup_var (env_vars env) z = .Ok w0) :
    ∀ (hs : List Id) (u : SmtTerm), chainB (reachedBy p.eqs p.base J K) K D Γ z hs u = true →
      ∃ w, __smtx_model_eval M u = trV D w ∧ ChainV G O P D S env z hs w
  | [], u, h => by
    unfold chainB at h
    cases hA : Γ.lookup z with
    | none => rw [hA] at h; simp at h
    | some A =>
      rw [hA] at h
      have hz := hM.vars z A hA w0 hw0
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hu | hu
      · exact ⟨w0, hu ▸ hz, w0, hw0, rfl⟩
      · have he := hK _ (known_mem hu)
        change __smtx_model_eval_eq (__smtx_model_eval M (.UConst (nm z) (trT D A)))
          (__smtx_model_eval M u) = _ at he
        rw [hz, eval_eq_veq (trV_ne_regLan hS.data (hEnv z A hA w0 hw0))] at he
        simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at he
        exact ⟨w0, he.symm, w0, hw0, rfl⟩
  | h' :: hs, u, h => by
    unfold chainB at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hh, hreach⟩, harg⟩ := h
    obtain ⟨sh, hsh, us', vs', hc', hus', hvs', m, w, hw⟩ :=
      called_of_reachedBy hO hty hS hP hEnv hM hJ hK hreach
    rw [hc', smtHead_spine] at hh
    simp only [smtHead] at hh
    have hname' : sh.name = h' := nm_inj (of_decide_eq_true hh)
    have hargs' : smtArgs u = us' := by rw [hc', smtArgs_spine]; simp [smtArgs]
    rw [hargs'] at harg
    cases hus0 : us' with
    | nil => rw [hus0] at harg; simp at harg
    | cons zc rest =>
      rw [hus0] at harg hc' hus'
      obtain ⟨w0', ws, rfl⟩ : ∃ w0' ws, vs' = w0' :: ws := by
        cases vs' with
        | nil => simp at hus'
        | cons a b => exact ⟨a, b, rfl⟩
      obtain ⟨wi, hwi, hci⟩ := chain_sound hO hty hS hP hNA hEnv hM hJ hK hw0 hs zc harg
      simp only [List.map_cons, List.cons.injEq] at hus'
      have hucv : __smtx_model_eval M u = trV D w := by
        rw [hc', eval_spine M _ _ rfl]
        simp only [List.map_cons, hus'.1, hus'.2]
        exact (hM.calls m).sres hsh hvs' hw
      replace hw := hw.call_of (hNA _ hsh)
      rw [hname'] at hw
      exact ⟨w, hucv, sh, hsh, hname', m, w0', ws, w, hvs', hw, rfl,
        chainV_congr hci (hwi.symm.trans hus'.1)⟩

/-- What `Paths.refinedA` accepts holds. -/
theorem refinedA_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Ra : List AppRef} (hNA : Ra ≠ [] → NoApp S) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) (hRa : RaOk G O P D S env Ra)
    {φ : SmtTerm} (h : p.refinedA D S Γ J Ra φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.refinedA at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, e, he, d, hd, ⟨⟨⟨⟨⟨hhead, hlen⟩, harg⟩, hos⟩, hform⟩, hreach⟩⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      obtain ⟨s, hs, us, vs, hc, hus, hvs, n, v, hv⟩ :=
        called_of_reachedBy hO hty hS hP hEnv hM hJ hK hreach
      rw [hc, smtHead_spine] at hhead
      simp only [smtHead] at hhead
      have hname : s.name = e.g := nm_inj (of_decide_eq_true hhead)
      have hargs : smtArgs d.2 = us := by rw [hc, smtArgs_spine]; simp [smtArgs]
      rw [hargs] at hlen harg hform
      have hvlen : vs.length = e.xs.length := by
        rw [← hlen, ← List.length_map (f := trV D), ← hus, List.length_map]
      have hcv : __smtx_model_eval M d.2 = trV D v := by
        rw [hc, eval_spine M _ _ rfl, hus]
        exact (hM.calls n).sres hs hvs hv
      replace hv := hv.call_of (hNA (List.ne_nil_of_mem he) _ hs)
      rw [hname] at hv
      obtain ⟨⟨w0, hw0⟩, ρo, hρo, hall⟩ := hRa e he
      split at harg
      · next u hu =>
        obtain ⟨w, huw, hch⟩ := chain_sound hO hty hS hP (hNA (List.ne_nil_of_mem he)) hEnv hM hJ hK hw0 e.hs u harg
        obtain ⟨⟨_, h2⟩, _⟩ := lookup_zip_vals (M := M) (D := D) e.x e.xs us vs hus
        obtain ⟨w', hw', hu'⟩ := h2 _ hu
        obtain ⟨htot, hp⟩ := hall s hs hname n vs v hvs hv hvlen w' hw'
          (chainV_congr hch (huw.symm.trans hu'))
        have hρo' := lookup_outer_vals (D := D) hM.vars hρo hos
        have hψt : __smtx_model_eval M ψ = .Boolean true := by
          unfold domForm at hform
          cases hq : e.d with
          | none =>
            rw [hq] at hform
            exact refForm_sound hty hM.wf hK (hM.defs d hd) hcv
              (fun t hl _ => eval_trP hl e.p (hp (fun q h => by rw [hq] at h; cases h)))
              (fun t ht => lookup_append_vals hus (lookup_cons_vals hρo' e.y ht)) hform
          | some q =>
            rw [hq] at hform
            simp only [Option.map_some] at hform
            split at hform
            · next δ' φ =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hform
              obtain ⟨⟨hδ, hφ⟩, hform⟩ := hform
              obtain ⟨b, hb⟩ := htot q hq
              have hδv : __smtx_model_eval M δ' = .Boolean b := by
                rw [hδ, eval_trP (lookup_append_vals hus hρo') q hb]
                simp [trV]
              show __smtx_model_eval_or (__smtx_model_eval_not (__smtx_model_eval M δ'))
                (__smtx_model_eval M φ) = _
              cases b
              · obtain ⟨b', hb'⟩ := eval_bool hty hM.wf hφ
                rw [hδv, hb']
                cases b' <;> rfl
              · have hφt := refForm_sound hty hM.wf hK (hM.defs d hd) hcv
                  (fun t hl _ => eval_trP hl e.p
                    (hp (fun q' h => by rw [hq] at h; cases h; exact hb)))
                  (fun t ht => lookup_append_vals hus (lookup_cons_vals hρo' e.y ht)) hform
                rw [hδv, hφt]
                rfl
            · cases hform
        rw [hbg, hψt]
        rfl
      · cases harg
  · simp at h

set_option linter.internalConstructors false in
/-- The instance at a ground term of a quantifier of one variable whose Inox quantifier is true. -/
theorem groundInst_at (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) {R : List Refinement}
    {eqs : List Equation} {extra : List FunDef} (hpw : P = programWithR D R eqs extra fe) {n : Int}
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
    {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (hp : feval G O P n env (.Forall [.Param x T] b) = .Ok (.BoolV true))
    {s : native_String} {T' F ψ : Term}
    (htr : tr D S Γ (.Forall [.Param x T] b) = __eo_to_smt (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F))
    (hi : Inox.Instantiate.instanceOf (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = true)
    {u : Term} (hu : Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = some u)
    {A : Ty} (hA : tyOfD D (__eo_to_smt_type T') = some A) {v : Value}
    (hv : groundV D R 64 (__eo_to_smt u) A = some v) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  simp only [tr, paramPairs, ptys, exs, List.map, List.cons_append, List.nil_append,
    __eo_to_smt, __eo_to_smt_exists, SmtTerm.not.injEq, SmtTerm.exists.injEq] at htr
  obtain ⟨rfl, hT, hF⟩ := htr
  rw [← hT, tyOfD_trT hB.ty.1 hB.ty.2] at hA
  cases hA
  obtain ⟨u', hu', _, himp⟩ := Inox.Instantiate.instanceOf_eval hw hi
  rw [hu] at hu'
  cases hu'
  obtain ⟨hvM, _⟩ := groundV_spec hS.data M 64 _ _ _ hv
  have hht := groundV_has_type (R := R) (fe := fe) hO hS.data eqs extra 64 _ _ _ env hv
  rw [← hpw] at hht
  have hat := forall_at hO hS hPD hB hb (ev hO hty hS hPD hct hb) hE hp hht hw hc hV
  apply himp
  rw [← hT, hvM, ← hF]
  exact hat

/-- An instance at a ground term of a quantifier of one variable that holds as `QHolds` says. -/
theorem groundInst_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) {Q ψ : Term}
    (h : groundInst D R Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  unfold groundInst at h
  split at h
  · next s T' F =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, hg⟩ := h
    split at hg
    · next u A hu hA =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hg
      rcases hQ with hQ | ⟨p, hp, htr, hpv, _⟩
      · exact Inox.Instantiate.instanceOf_sound hw hi hQ
      cases hp with
      | leaf hb =>
        have := (ev hO hty hS hPD hct hb env _ hE hpv).2 M hw hc hV
        rw [htr] at this
        exact Inox.Instantiate.instanceOf_sound hw hi this
      | forall_ hB hb =>
        exact groundInst_at hO hty hS hpw hct hE hw hc hV hB hb hpv htr hi hu hA hv
      | foralls hne hB hn hb =>
        rename_i ps b
        match ps, hne, hB, hb, hpv, htr with
        | [(x, T)], _, hB, hb, hpv, htr =>
          exact groundInst_at hO hty hS hpw hct hE hw hc hV (hB _ (.head _)) hb hpv htr hi hu
            hA hv
        | _ :: _ :: _, _, _, _, _, htr =>
          simp [tr, paramPairs, ptys, exs, __eo_to_smt, __eo_to_smt_exists] at htr
    · cases hg
  · cases h

theorem groundInstW_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) {Q ψ : Term}
    (h : groundInstW D R Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  unfold groundInstW at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact groundInst_sound hO hty hS hpw hct hE hw hc hV h hQ
  · cases hi : impOf ψ with
    | none => rw [hi] at h; cases h
    | some q =>
      obtain ⟨τ, φ⟩ := q
      rw [hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [impOf_eq hi]
      show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt τ))
        (__smtx_model_eval M (__eo_to_smt φ)) = _
      rw [groundInst_sound hO hty hS hpw hct hE hw hc hV h.2 hQ]
      exact eval_imp_true hty hw h.1

set_option linter.internalConstructors false in
/-- The instance at a variable of the query, of a value of its type in the program, of a
quantifier of one variable whose Inox quantifier is true. -/
theorem varInst_at (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) {R : List Refinement}
    {eqs : List Equation} {extra : List FunDef} (hpw : P = programWithR D R eqs extra fe) {n : Int}
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
    {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (hp : feval G O P n env (.Forall [.Param x T] b) = .Ok (.BoolV true))
    {s : native_String} {T' F ψ : Term}
    (htr : tr D S Γ (.Forall [.Param x T] b) = __eo_to_smt (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F))
    (hi : Inox.Instantiate.instanceOf (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = true)
    {u : Term} (hu : Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = some u)
    {A : Ty} (hA : tyOfD D (__eo_to_smt_type T') = some A) {y : Id}
    (hy : Γ.lookup y = some A) (huy : __eo_to_smt u = .UConst (nm y) (trT D A))
    {w : Value} (hwv : lookup_var (env_vars env) y = .Ok w) (hwt : O.has_type P env w A = true) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  simp only [tr, paramPairs, ptys, exs, List.map, List.cons_append, List.nil_append,
    __eo_to_smt, __eo_to_smt_exists, SmtTerm.not.injEq, SmtTerm.exists.injEq] at htr
  obtain ⟨rfl, hT, hF⟩ := htr
  rw [← hT, tyOfD_trT hB.ty.1 hB.ty.2] at hA
  cases hA
  obtain ⟨u', hu', _, himp⟩ := Inox.Instantiate.instanceOf_eval hw hi
  rw [hu] at hu'
  cases hu'
  have hvM : __smtx_model_eval M (__eo_to_smt u) = trV D w := by
    rw [huy]; exact hV y T hy w hwv
  have hat := forall_at hO hS hPD hB hb (ev hO hty hS hPD hct hb) hE hp hwt hw hc hV
  apply himp
  rw [← hT, hvM, ← hF]
  exact hat

set_option linter.internalConstructors false in
theorem varInst_core (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true)
    {s : native_String} {T' F ψ : Term}
    (hi : Inox.Instantiate.instanceOf (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = true)
    {u : Term} (hu : Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F) ψ = some u)
    {A : Ty} (hA : tyOfD D (__eo_to_smt_type T') = some A) {y : Id}
    (hy : Γ.lookup y = some A) (huy : __eo_to_smt u = .UConst (nm y) (trT D A))
    (hQ : QHolds G O P D S n Γ env M (__eo_to_smt (.Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String s) T')) .__eo_List_nil)) F))) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  have hPD : ProgData D P := hpw ▸ progData_programWithR D R eqs extra fe
  obtain ⟨w, hwv, hwt⟩ := hTy y A (tyOfD_simple hA) hy
  rcases hQ with hQ | ⟨p, hp, htr, hpv, _⟩
  · exact Inox.Instantiate.instanceOf_sound hw hi hQ
  cases hp with
  | leaf hb =>
    have := (ev hO hty hS hPD hct hb env _ hE hpv).2 M hw hc hV
    rw [htr] at this
    exact Inox.Instantiate.instanceOf_sound hw hi this
  | forall_ hB hb =>
    exact varInst_at hO hty hS hpw hct hE hw hc hV hB hb hpv htr hi hu hA hy huy hwv hwt
  | foralls hne hB hn hb =>
    rename_i ps b
    match ps, hne, hB, hb, hpv, htr with
    | [(x, T)], _, hB, hb, hpv, htr =>
      exact varInst_at hO hty hS hpw hct hE hw hc hV (hB _ (.head _)) hb hpv htr hi hu
        hA hy huy hwv hwt
    | _ :: _ :: _, _, _, _, _, htr =>
      simp [tr, paramPairs, ptys, exs, __eo_to_smt, __eo_to_smt_exists] at htr

set_option linter.internalConstructors false in
/-- An instance at a variable of the query of a quantifier of one variable that holds as
`QHolds` says, where the variables of the query are of their types in the program. -/
theorem varInst_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true) {Q ψ : Term}
    (h : varInst D Γ Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  unfold varInst at h
  split at h
  · next s T' F =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi, hg⟩ := h
    split at hg
    · next u A hu hA =>
      obtain ⟨⟨y, Y⟩, _, hyd⟩ := List.any_eq_true.mp hg
      split at hyd
      · next B hyB =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hyd
        obtain ⟨hBA, huy⟩ := hyd
        have hy : Γ.lookup y = some A := by rw [hyB, simpleEq_eq hBA]
        exact varInst_core hO hty hS hpw hct hE hw hc hV hTy hi hu hA hy huy hQ
      · cases hyd
    · cases hg
  · cases h

theorem varInstW_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true) {Q ψ : Term}
    (h : varInstW D Γ Q ψ = true) (hQ : QHolds G O P D S n Γ env M (__eo_to_smt Q)) :
    __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
  unfold varInstW at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact varInst_sound hO hty hS hpw hct hE hw hc hV hTy h hQ
  · cases hi : impOf ψ with
    | none => rw [hi] at h; cases h
    | some q =>
      obtain ⟨τ, φ⟩ := q
      rw [hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [impOf_eq hi]
      show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt τ))
        (__smtx_model_eval M (__eo_to_smt φ)) = _
      rw [varInst_sound hO hty hS hpw hct hE hw hc hV hTy h.2 hQ]
      exact eval_imp_true hty hw h.1

/-- What `QHolds` says, in a program without refinements. -/
theorem qHolds_eval (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {n : Int} (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M) (hc : CallsOk G O P D S n M)
    (hV : VarsOk D Γ env M) {φ : SmtTerm} (h : QHolds G O P D S n Γ env M φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  rcases h with h | ⟨p, hp, rfl, hp', _⟩
  · exact h
  · exact (ev_formula hO hty hS hPD hpl hct hp env _ hE hp').2 M hw hc hV

theorem progPlain_programWithR_nil {D : List Data} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {P : Program} (hpw : P = programWithR D R eqs extra fe) (hR : R = []) :
    ProgPlain D P := by
  subst hpw hR
  simp only [programWithR, ProgPlain, ctorsOfDataR_nil]
  exact fun c d i fs h => lookup_ctor_of h

/-- A clause that states an assumption of the query is true, where the query has values. -/
theorem assumedQuery_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {qs : List Expr}
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {φ : SmtTerm} (h : p.assumedQuery D S Γ qs R.isEmpty φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.assumedQuery at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨⟨hg, hψ⟩, hpq⟩, q, hq, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      obtain ⟨⟨q', hqt⟩, n, v, hn⟩ := hqs q hq
      have hct := call_ty' hO hty hS hP n
      have hQ := q_assumes hO hty hS hP.data hct hqt env v hEnv hn M hM.wf (hM.calls n) hM.vars _ hK
        ψ ha
      have hψv : __smtx_model_eval M ψ = SmtValue.Boolean true := by
        rcases id hQ with hQ' | ⟨_, _, _, _, hiq⟩
        · exact hQ'
        · rw [hiq] at hpq
          simp only [Bool.not_true, Bool.or_false, List.isEmpty_iff] at hpq
          exact qHolds_eval hO hty hS hP.data (progPlain_programWithR_nil hpw hpq) hct hEnv hM.wf
            (hM.calls n) hM.vars hQ
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

/-- A clause that states an instance of a quantifier that is an assumption of the query is true,
where the query has values. -/
theorem instQuery_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {qs : List Expr}
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {typed : Bool}
    (hTy : typed = true → ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true)
    {Qs : List Term} {t : Term} (h : p.instQuery D S Γ qs Qs R typed t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold Paths.instQuery at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, Q, _, hi, q, hq, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt g))
      (__smtx_model_eval M (__eo_to_smt ψ)) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound _ true hbg)) hM.known)
      obtain ⟨⟨q', hqt⟩, n, v, hn⟩ := hqs q hq
      have hct := call_ty' hO hty hS hP n
      have hQ := q_assumes hO hty hS hP.data hct hqt env v hEnv hn M hM.wf (hM.calls n) hM.vars _ hK
        _ ha
      have hψv : __smtx_model_eval M (__eo_to_smt ψ) = SmtValue.Boolean true := by
        rcases Bool.or_eq_true_iff.mp hi with hi | hi
        · rcases Bool.or_eq_true_iff.mp hi with hi | hi
          · simp only [Bool.and_eq_true, List.isEmpty_iff] at hi
            exact instanceOfW_sound hty hM.wf hi.2 (qHolds_eval hO hty hS hP.data
              (progPlain_programWithR_nil hpw hi.1) hct hEnv hM.wf (hM.calls n) hM.vars hQ)
          · exact groundInstW_sound hO hty hS hpw hct hEnv hM.wf (hM.calls n) hM.vars hi hQ
        · simp only [Bool.and_eq_true] at hi
          exact varInstW_sound hO hty hS hpw hct hEnv hM.wf (hM.calls n) hM.vars (hTy hi.1)
            hi.2 hQ
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

end Sound

/-! ## The refinements of the fields of the variables of the query -/

/-- The datatype of a sort is one of `D`, of that sort. -/
theorem dataOfSort_spec {D : List Data} {s : native_String} {dd : SmtDatatypeDecl} {d : Data}
    (h : dataOfSort D s dd = some d) : d ∈ D ∧ nm d.name = s ∧ d.decl = dd := by
  unfold dataOfSort at h
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this⟩

/-- A type of `isData` is a datatype of no parameters. -/
theorem isData_eq {A : Ty} (h : isData A = true) : ∃ s, A = .ADTType s [] := by
  unfold isData at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- The value of a selector of a constructor that a tester accepts. -/
theorem eval_sel_of_tester {D : List Data} (hD : DataOk D) {M : SmtModel} {d : Data} (hd : d ∈ D)
    {i j : Nat} {c' : Id} {vs : List Value} {d' : Data} {i' : Nat} {fs' : List (Id × Ty)}
    (hc' : findCtor D c' = some (d', i', fs'))
    (hvs : List.Forall₂ (HasV D) vs (fs'.map Prod.snd))
    (ht : __smtx_model_eval_dt_tester (nm d.name) d.decl i (trV D (.ADTV c' [] vs)) =
      .Boolean true) :
    d' = d ∧ i' = i ∧ ∀ f T, fs'[j]? = some (f, T) → ∃ v, vs[j]? = some v ∧
      __smtx_model_eval_dt_sel M (nm d.name) d.decl i j (trV D (.ADTV c' [] vs)) = trV D v := by
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  simp only [__smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
    __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at ht
  injection ht with hn hdd hii
  have hdd' : d' = d := data_eq_of_name hD.nodup hd' hd (nm_inj hn)
  subst hdd' hii
  refine ⟨rfl, rfl, fun f T hj => ?_⟩
  have hlen : vs.length = fs'.length := by simpa using hvs.length_eq
  obtain ⟨v, hv⟩ : ∃ v, vs[j]? = some v := by
    have : j < fs'.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨vs[j], List.getElem?_eq_getElem (by omega)⟩
  refine ⟨v, hv, ?_⟩
  simp only [__smtx_model_eval_dt_sel, trV, hc', trVs_eq, head_applyVs, __smtx_apply_head_value,
    native_veq, native_ite, decide_true, ↓reduceIte]
  rw [dt_num_sels d'.decl, ctorFields_data hD hd', hi']
  simp only [Option.map_some, List.length_map, Option.getD_some, ← hlen]
  have := arg_nth_applyVs (.DtCons (nm d'.name) d'.decl i') (vs.map (trV D)) j (trV D v)
    (by simp [hv])
  simpa using this

/-- The fields of a value of a datatype in the program with the refinements `R` are of the types
of their parameters. -/
theorem has_type_fields {O : Oracle} (hO : O.Sound) {D : List Data}
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {E : Env} {c : Id}
    {vs : List Value} {d : Data} {i : Nat} {fs : List (Id × Ty)}
    (hc : findCtor D c = some (d, i, fs))
    (h : O.has_type (programWithR D R eqs extra fe) E (.ADTV c [] vs) (.ADTType d.name []) = true) :
    ∃ E', O.params_have_types (programWithR D R eqs extra fe) E' vs (refineParams R c fs) = true := by
  have hdm := (findCtor_spec hc).1
  rw [hO.has_type] at h
  simp only [programWithR] at h
  rw [lookup_ctor_ofR R hc, lookup_sort_of hdm] at h
  simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all] at h
  exact ⟨_, h⟩

/-- A value of fields of the types of their parameters has the field `j` of the type of the
parameter `j`, in some environment. -/
theorem params_field {O : Oracle} (hO : O.Sound) {P : Program} {R : List Refinement}
    {c : Id} : ∀ {E : Env} {vs : List Value} {fs : List (Id × Ty)} {j : Nat} {v : Value} {f : Id}
    {A : Ty}, O.params_have_types P E vs (refineParams R c fs) = true → vs[j]? = some v →
    fs[j]? = some (f, A) → ∃ E', O.has_type P E' v (refineTy R c f A) = true
  | _, [], _, _, _, _, _, _, hv, _ => by cases hv
  | _, _ :: _, [], _, _, _, _, _, _, hf => by cases hf
  | E, w :: vs, g :: fs, 0, v, f, A, h, hv, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hf
    subst hv hf
    simp only [refineParams, List.map_cons] at h
    rw [hO.params_have_types] at h
    exact ⟨E, (Bool.and_eq_true _ _ ▸ h).1⟩
  | E, w :: vs, g :: fs, j + 1, v, f, A, h, hv, hf => by
    simp only [List.getElem?_cons_succ] at hv hf
    simp only [refineParams, List.map_cons] at h
    rw [hO.params_have_types] at h
    exact params_field hO (Bool.and_eq_true _ _ ▸ h).2 hv hf

/-- A value of the type of a field with its refinement is of the type of the field. -/
theorem has_type_unrefine {O : Oracle} (hO : O.Sound) {P : Program} {E : Env}
    {R : List Refinement} {c f : Id} {A : Ty} {v : Value}
    (h : O.has_type P E v (refineTy R c f A) = true) : O.has_type P E v A = true := by
  unfold refineTy at h
  split at h
  · rw [hO.has_type] at h
    exact (Bool.and_eq_true _ _ ▸ h).1
  · exact h

/-- The value of a selector of a term of a datatype that the tester of its constructor accepts
is that of the field of its value, of the type of its parameter. -/
theorem sel_sound {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {M : SmtModel}
    {t : SmtTerm} {v : Value} {a : Id} {E : Env} (hv : __smtx_model_eval M t = trV D v)
    (hvT : HasV D v (.ADTType a []))
    (hvt : O.has_type (programWithR D R eqs extra fe) E v (.ADTType a []) = true)
    {s : native_String} {dd : SmtDatatypeDecl} {d : Data} {i j : Nat} {c f : Id}
    {fs : List (Id × Ty)} {A : Ty} (hds : dataOfSort D s dd = some d)
    (hci : d.ctors[i]? = some (c, fs)) (hfj : fs[j]? = some (f, A))
    (htst : __smtx_model_eval M (.Apply (.DtTester s dd i) t) = .Boolean true) :
    ∃ vj E', __smtx_model_eval M (.Apply (.DtSel s dd i j) t) = trV D vj ∧ HasV D vj A ∧
      O.has_type (programWithR D R eqs extra fe) E' vj (refineTy R c f A) = true := by
  obtain ⟨hd, rfl, rfl⟩ := dataOfSort_spec hds
  obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data hvT
  simp only [__smtx_model_eval, hv] at htst
  obtain ⟨rfl, rfl, hsel⟩ := eval_sel_of_tester (M := M) (j := j) hD hd hc' hvs htst
  have hcf := (findCtor_spec hc').2
  rw [hci] at hcf
  cases hcf
  obtain ⟨vj, hvj, hselv⟩ := hsel f _ hfj
  have hvjT : HasV D vj A := forall₂_getElem? hvs hvj (by simp [hfj])
  subst hname
  obtain ⟨E', hfs⟩ := has_type_fields hO hc' hvt
  obtain ⟨E'', hft⟩ := params_field hO hfs hvj hfj
  refine ⟨vj, E'', ?_, hvjT, hft⟩
  simp only [__smtx_model_eval, hv]
  exact hselv

set_option linter.internalConstructors false in
/-- A term of `pathOf` whose testers hold has the value of a value of a datatype, of its type. -/
theorem pathOf_sound {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel} (hE : EnvTy D Γ env) (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧
        O.has_type (programWithR D R eqs extra fe) env w A = true) :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm), pathOf D Γ n t = some gs →
      (∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      ∃ v a E, __smtx_model_eval M t = trV D v ∧ HasV D v (.ADTType a []) ∧
        O.has_type (programWithR D R eqs extra fe) E v (.ADTType a []) = true
  | 0, _, _, h, _ => by simp [pathOf] at h
  | n + 1, t, gs, h, hg => by
    cases t with
    | UConst s T =>
      simp only [pathOf] at h
      split at h
      · next hany =>
        cases h
        obtain ⟨⟨x, X⟩, _, hx⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        obtain ⟨rfl, hx⟩ := hx
        split at hx
        · next a hxa =>
          simp only [decide_eq_true_eq] at hx
          subst hx
          obtain ⟨w, hw, hwt⟩ := hTy x _ (by simp [simpleTy]) hxa
          exact ⟨w, a, env, hV x _ hxa w hw, hE x _ hxa w hw, hwt⟩
        · cases hx
      · cases h
    | Apply f t =>
      cases f with
      | DtSel s dd i j =>
        simp only [pathOf] at h
        split at h
        · next gs0 d hp hds =>
          split at h
          · next c fs hci =>
            split at h
            · next f A hfj =>
              split at h
              · next hA =>
                cases h
                obtain ⟨b, rfl⟩ := isData_eq hA
                obtain ⟨v, a, E, hv, hvT, hvt⟩ := pathOf_sound hO hD hE hV hTy n t gs0 hp
                  (fun g hg' => hg g (List.mem_append_left _ hg'))
                obtain ⟨vj, E', h1, h2, h3⟩ := sel_sound hO hD hv hvT hvt hds hci hfj
                  (hg _ (List.mem_append_right _ (List.mem_singleton_self _)))
                exact ⟨vj, b, E', h1, h2, has_type_unrefine hO h3⟩
              · cases h
            · cases h
          · cases h
        · cases h
      | _ => simp [pathOf] at h
    | _ => simp [pathOf] at h

/-- `peval` gives a value of its kind to the predicates of `pIntKind` of an integer. -/
theorem peval_of_kind (y : Id) (i : Int) (e : Expr) (k : Bool) (h : pIntKind y e = some k) :
    ∃ v, peval y (.IntV i) e = some v ∧ (k = true → ∃ m, v = .IntV m) ∧
      (k = false → ∃ b, v = .BoolV b) := by
  cases e
  case IntegerLiteral => simp only [pIntKind, Option.some.injEq] at h; subst h; simp [peval]
  case BooleanLiteral => simp only [pIntKind, Option.some.injEq] at h; subst h; simp [peval]
  case Variable x =>
    simp only [pIntKind] at h
    split at h
    · next hx => cases h; simp [peval, hx]
    · cases h
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    simp only [pIntKind] at h
    split at h
    · next hab =>
      cases h
      obtain ⟨va, ha, ha', _⟩ := peval_of_kind y i a true hab.1
      obtain ⟨vb, hb, hb', _⟩ := peval_of_kind y i b true hab.2
      obtain ⟨m, rfl⟩ := ha' rfl
      obtain ⟨n, rfl⟩ := hb' rfl
      simp only [peval, ha, hb]
      exact ⟨_, rfl, by simp, fun _ => ⟨_, rfl⟩⟩
    · cases h
  case Not a =>
    simp only [pIntKind] at h
    split at h
    · next ha0 =>
      cases h
      obtain ⟨va, ha, _, ha'⟩ := peval_of_kind y i a false ha0
      obtain ⟨b, rfl⟩ := ha' rfl
      simp only [peval, ha]
      exact ⟨_, rfl, by simp, fun _ => ⟨_, rfl⟩⟩
    · cases h
  all_goals simp [pIntKind] at h
termination_by structural e

/-- `peval` is `pevalE` of the variable of the refinement alone. -/
theorem peval_eq_pevalE (y : Id) (w : Value) (e : Expr) : peval y w e = pevalE [(y, w)] e := by
  cases e
  case Variable x =>
    by_cases hx : x = y
    · subst hx; simp [peval, pevalE]
    · have hb : (x == y) = false := by simpa using hx
      simp [peval, pevalE, hx, List.lookup, hb]
  case LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    simp only [peval, pevalE, peval_eq_pevalE y w a, peval_eq_pevalE y w b]
  case Not a => simp only [peval, pevalE, peval_eq_pevalE y w a]
  all_goals rfl
termination_by structural e

/-- Where the conjunction of `andAll` is true, so is each conjunct. -/
theorem andAll_true {M : SmtModel} : ∀ {gs : List SmtTerm},
    __smtx_model_eval M (andAll gs) = .Boolean true → ∀ g ∈ gs, __smtx_model_eval M g = .Boolean true
  | [], _, _, hg => by cases hg
  | g :: gs, h, g', hg' => by
    simp only [andAll, __smtx_model_eval] at h
    have hb : __smtx_model_eval M g = .Boolean true ∧ __smtx_model_eval M (andAll gs) = .Boolean true := by
      revert h
      cases __smtx_model_eval M g <;> cases __smtx_model_eval M (andAll gs) <;>
        simp [__smtx_model_eval_and, native_and]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact hb.1
    · exact andAll_true hb.2 g' hg'

set_option linter.internalConstructors false in
/-- A clause of `fieldRefClause` is true where the variables of the query have their values, of
their types in the program with the refinements: if its testers hold, the selector reads the field
of the value of its term, whose refinement holds, as `peval` evaluates it. -/
theorem fieldRefClause_sound {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {D : List Data}
    (hD : DataOk D) {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hwf : model_wf M) (hE : EnvTy D Γ env)
    (hV : VarsOk D Γ env M)
    (hTy : ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧
        O.has_type (programWithR D R eqs extra fe) env w A = true)
    {u φ : SmtTerm} (h : fieldRefClause D Γ R u = some φ) :
    __smtx_model_eval M φ = .Boolean true := by
  cases u with
  | Apply f t =>
    cases f with
    | DtSel s dd i j =>
      simp only [fieldRefClause] at h
      split at h
      · next gs d hp hds =>
        split at h
        · next c fs hci =>
          split at h
          · next f hfj =>
            split at h
            · next c0 f0 y p hR =>
              split at h
              · next hk =>
                cases h
                obtain ⟨hk, hT⟩ := hk
                have key : __smtx_model_eval M (andAll (gs ++ [.Apply (.DtTester s dd i) t])) =
                    .Boolean true → __smtx_model_eval M (trP [(y, .Apply (.DtSel s dd i j) t)] p) =
                      .Boolean true := by
                  intro hA
                  have hg := andAll_true hA
                  obtain ⟨v, a, E, hv, hvT, hvt⟩ := pathOf_sound hO hD hE hV hTy 32 t gs hp
                    (fun g hg' => hg g (List.mem_append_left _ hg'))
                  obtain ⟨vj, E', h1, h2, h3⟩ := sel_sound hO hD hv hvT hvt hds hci hfj
                    (hg _ (List.mem_append_right _ (List.mem_singleton_self _)))
                  obtain ⟨k, rfl⟩ := hasV_int h2
                  obtain ⟨pv, hpv, _, hpb⟩ := peval_of_kind y k p false hk
                  obtain ⟨pb, rfl⟩ := hpb rfl
                  unfold refineTy at h3
                  rw [hR] at h3
                  simp only at h3
                  rw [hO.has_type] at h3
                  simp only [Bool.and_eq_true, hO.holds, decide_eq_true_eq] at h3
                  obtain ⟨fuel, hfuel⟩ := h3.2
                  have hpe : eval O (programWithR D R eqs extra fe) fuel (env_bind E' y (.IntV k)) p = .Ok (.BoolV pb) := by
                    cases E'
                    exact peval_sound (by simp [env_bind, env_vars, lookup_var]) p hpv
                  rw [hpe] at hfuel
                  cases hfuel
                  rw [peval_eq_pevalE] at hpv
                  have := eval_trP (M := M) (D := D) (σ := [(y, .Apply (.DtSel s dd i j) t)])
                    (fun x w hx => by
                      by_cases hxy : x = y
                      · subst hxy
                        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hx ⊢
                        exact ⟨_, rfl, hx ▸ h1⟩
                      · have hb : (x == y) = false := by simpa using hxy
                        simp [List.lookup, hb] at hx) p hpv
                  simpa [trV] using this
                obtain ⟨b, hb⟩ := eval_bool hty hwf hT
                rw [hb]
                cases b
                · exfalso
                  simp only [__smtx_model_eval, __smtx_model_eval_imp] at hb
                  revert hb key
                  generalize __smtx_model_eval M (andAll _) = va
                  generalize __smtx_model_eval M (trP _ p) = vb
                  intro key hb
                  cases va <;> cases vb <;>
                    simp_all [__smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
                · rfl
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    | _ => simp [fieldRefClause] at h
  | _ => simp [fieldRefClause] at h

/-! ## The steps of a certificate -/

section Steps
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The models that the check is about: those where the calls and the variables of the query
agree. -/
def Agrees (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) : Prop :=
  (∀ m, CallsOk G O P D S m M) ∧ VarsOk D Γ env M

theorem applyAll_setConst (s : native_String) (T : SmtType) (M : SmtModel) (v : SmtValue) :
    ∀ fv ws, applyAll (setConst s T M v) fv ws = applyAll M fv ws
  | _, [] => rfl
  | fv, w :: ws => by
    simp only [applyAll]
    rw [model_eval_apply_setConst]
    exact applyAll_setConst s T M v _ ws

theorem eval_uconst_setConst {s a : native_String} {T A : SmtType} (M : SmtModel) (v : SmtValue)
    (h : ¬ (a = s ∧ A = T)) :
    __smtx_model_eval (setConst s T M v) (.UConst a A) = __smtx_model_eval M (.UConst a A) := by
  simp only [__smtx_model_eval, native_model_lookup, setConst]
  split
  · next hk =>
    simp only [model_key, SmtModelKey.mk.injEq, true_and] at hk
    exact absurd hk h
  · rfl

/-- Reinterpreting a fresh symbol keeps the models where the calls and the variables agree, when
the fresh symbols are apart from them. -/
theorem keeps_of_apart {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    (h : apart D S Γ r = true) : ∀ st ∈ r.fresh, KeepsConst (Agrees G O P D S Γ env) st.const := by
  intro st hst s T hc M v ⟨hcalls, hvars⟩
  have h := List.all_eq_true.mp h st hst
  simp only [hc, asConst, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  refine ⟨fun m => (hcalls m).of_same fun s' hs' ws => ?_, fun x T' hx w hw => ?_⟩
  · rw [applyAll_setConst, eval_uconst_setConst M v (h.1 s' hs')]
  · have hmem : (x, T') ∈ Γ := by
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
      simp
    rw [eval_uconst_setConst M v (h.2 (x, T') hmem)]
    exact hvars x T' hx w hw

/-- A model of the clauses of the steps where the calls and the variables agree, and where the
activation literals hold only as their blockers do, is one that the check is about. -/
theorem ctx_of {Γ : List (Id × Ty)} {env : Env} (hty : LogosTyping) {r : TermSteps}
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (honly : ∀ st ∈ r.fresh, st.Only M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    (hbase : ∀ t ∈ r.base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e) : Ctx G O P D S Γ env (pathsOf r) M where
  wf := hsat.1
  calls := hA.1
  vars := hA.2
  base := hbase
  defs := by
    intro d hd
    simp only [pathsOf, List.mem_filterMap] at hd
    obtain ⟨st, hst, hd⟩ := hd
    cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hd
    case define c rhs =>
      subst hd
      have h := hsat.2 (Extend.mkEq c rhs) (hsub (clause_mem_extend hst (by simp [Step.clauses])))
      split
      · next hnb =>
        have hσ : ∀ e ∈ sharedBindings r, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
            M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
          intro e he
          obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp he
          simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
          exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))
        have hself : setConsts M (bindingValues M (sharedBindings r)) = M := by
          apply setConsts_self
          intro e he
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
          exact (hσ e' he').2
        have h1 := eval_subst (fun e he => (hσ e he).1) M _ hnb
        rw [hself] at h1
        simp only [Extend.eo_to_smt_mkEq, __smtx_model_eval] at h ⊢
        rw [h1]; exact h
      · exact h
  enab := by
    intro q hq hne hv
    simp only [pathsOf, List.mem_filterMap] at hq
    obtain ⟨st, hst, hq⟩ := hq
    cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hq
    case enables c bs =>
      subst hq
      obtain ⟨b, hb, hbv⟩ := honly _ hst (by intro h0; simp [h0] at hne) hv
      exact ⟨_, List.mem_map_of_mem hb, hbv⟩
  known := kSound_baseLits hty hsat.1 fun t ht => hsat.2 t (hsub ht)
  eqs := hE

/-- A clause of an instance has the value of the clause with the definitions of the local symbols
in place, in the models of the definitions. -/
theorem eval_of_substituted (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm} (hq : q ∈ substituted r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2 := by
  simp only [substituted, List.mem_flatMap, List.mem_map, List.mem_filter] at hq
  obtain ⟨⟨defs, cs⟩, _, c', ⟨_, hnb⟩, rfl⟩ := hq
  have hσ : ∀ e ∈
      (defs.filter (Std.HashSet.ofList (extend r.base r.fresh)).contains).filterMap defBinding,
      (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he
    obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp he
    simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
    exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))
  exact (eval_subst2 hσ hnb).symm

theorem simpleEqs_eq : ∀ {As Bs : List Ty}, simpleEqs As Bs = true → As = Bs
  | [], [], _ => rfl
  | A :: As, B :: Bs, h => by
    simp only [simpleEqs, Bool.and_eq_true] at h
    rw [simpleEq_eq h.1, simpleEqs_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [simpleEqs] at h

theorem gvar_spec {D : List Data} {Γ : List (Id × Ty)} {t : SmtTerm} {x : Id} {A : Ty}
    (h : gvar D Γ t = some (x, A)) : Γ.lookup x = some A ∧ t = .UConst (nm x) (trT D A) := by
  unfold gvar at h
  obtain ⟨q, _, hq⟩ := List.exists_of_findSome?_eq_some h
  split at hq
  · next B hB =>
    split at hq
    · next ht => cases hq; exact ⟨hB, ht⟩
    · cases hq
  · cases hq

theorem gvars_spec {D : List Data} {Γ : List (Id × Ty)} :
    ∀ {ts : List SmtTerm} {qs : List (Id × Ty)}, ts.mapM (gvar D Γ) = some qs →
      ∀ q ∈ qs, Γ.lookup q.1 = some q.2
  | [], qs, h => by simp at h; subst h; simp
  | t :: ts, qs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨q, hq, qs', hqs', rfl⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (gvar_spec hq).1
    · exact gvars_spec hqs' p hp

/-- What `witOf` checks of a witness. -/
structure WitSpec (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : Wit) : Prop where
  sig : w.1 ∈ S
  a : Γ.lookup w.2.1.1 = some w.2.1.2
  b : Γ.lookup w.2.2.1.1 = some w.2.2.1.2
  ws : ∀ q ∈ w.2.2.2.1, Γ.lookup q.1 = some q.2
  d : Γ.lookup w.2.2.2.2.1 = some w.2.2.2.2.2
  dty : w.2.2.2.2.2 = .BooleanType
  tys : w.1.params.map Prod.snd = w.2.1.2 :: w.2.2.2.1.map Prod.snd
  ab : w.2.2.1.2 = w.2.1.2

theorem witOfDefs_spec {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {A B d : SmtTerm} {w : Wit} (h : witOfDefs D S Γ A B d = some w) : WitSpec D S Γ w := by
  unfold witOfDefs at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, av, ha, bv, hb, ws, hws, dv, hdv, h⟩ := h
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, ⟨htys, hab⟩, hd⟩ := hc
      exact ⟨List.mem_of_find?_eq_some hs, (gvar_spec ha).1, (gvar_spec hb).1, gvars_spec hws,
        (gvar_spec hdv).1, simpleEq_eq hd, tysEqB_eq htys, tyEqB_eq hab⟩
    · cases h
  · cases h

theorem witOf_spec {r : TermSteps} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {φ : SmtTerm} {w : Wit} (h : witOf r D S Γ φ = some w) : WitSpec D S Γ w := by
  unfold witOf at h
  split at h
  · split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      exact witOfDefs_spec h
    · cases h
  · cases h

theorem noFail_sound (hty : LogosTyping) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {Ls : List Equation} (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {Fl : List SmtTerm}
    (hF : FailOk G O P D S Γ env Ls Fl) {φ : SmtTerm} (h : noFailB D S Γ Ls Fl φ = true) :
    __smtx_model_eval M (.not φ) = SmtValue.Boolean true := by
  unfold noFailB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hFl, hsp⟩, h⟩ := h
  split at h
  swap
  · cases h
  next l us hargs =>
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hus, s, hs, ⟨hFs, htys⟩, h⟩ := h
  split at h
  swap
  · cases h
  next x hx =>
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, ⟨⟨⟨htot, hret⟩, hetys⟩, hhead⟩⟩ := h
  obtain ⟨hxl, hl⟩ := gvar_spec hx
  obtain ⟨c, hc, hfo⟩ := hF _ (List.contains_iff_mem.mp hFl) s hs hFs e he x hxl hhead
  have hcT : HasV D c .IntegerType := hE x _ hxl c hc
  have hints : ∀ us : List SmtTerm, (∀ u ∈ us, __smtx_typeof u = .Int) →
      ∃ ws, List.Forall₂ (HasV D) ws (us.map fun _ => Ty.IntegerType) ∧
        us.map (__smtx_model_eval M) = ws.map (trV D) := by
    intro us hus
    induction us with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons u us ih =>
      obtain ⟨ws, hws, hwe⟩ := ih fun u' hu' => hus u' (.tail _ hu')
      have hu := hus u (.head _)
      have hv := (hty.1 M u hw (by rw [hu]; simp)).1
      rw [hu] at hv
      obtain ⟨i, hi⟩ := int_value_canonical hv
      exact ⟨.IntV i :: ws, .cons trivial hws, by simp [hi, hwe, trV]⟩
  obtain ⟨ws, hwsT, hwsE⟩ := hints us hus
  have htyped : List.Forall₂ (HasV D) (c :: ws) (s.params.map Prod.snd) := by
    rw [simpleEqs_eq htys]; exact .cons hcT hwsT
  obtain ⟨⟨n, b, hcall⟩, hnone⟩ := hfo ws htyped
  have hb : b = false := by
    cases b
    · rfl
    exfalso
    obtain ⟨_, _, _, hbty, _, _, _⟩ := hL e he
    have htyped' : List.Forall₂ (HasV D) (c :: ws) ((sigOf e).params.map Prod.snd) := by
      rw [simpleEqs_eq hetys]; exact htyped
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := c :: ws)
      (by simpa using htyped'.length_eq.symm)
    obtain ⟨v, hv, _⟩ := total_eval (G := G) (O := O) (P := P)
      (env := .Env (bind_types [] [] []) bs)
      (fun y T hy => bind_lookup _ _ bs hbs htyped' y T hy) 0 hbty htot
      (by cases hr : (sigOf e).ret <;> simp_all [intBool])
    exact (hnone n true hcall bs hbs).1 rfl 0 v hv
  subst hb
  have hcl := (hA.1 n).1 s hs [] (c :: ws) _ htyped hcall
  rw [← hsp, hargs]
  simp only [__smtx_model_eval]
  rw [eval_spine M _ _ (by rw [hFs]; rfl), hFs, List.map_cons, hl, hA.2 x _ hxl c hc, hwsE]
  simp only [List.map_cons] at hcl
  rw [hcl]
  rfl

/-- The clause of a witness in terms of the constants of its applications holds where that in
terms of the applications does. -/
theorem witClauseC_of {M : SmtModel} {D : List Data} {w : Wit} {fa fb : SmtTerm}
    {ba bb xa xb bd : Bool}
    (hA : __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
      (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))) = .Boolean ba)
    (hB : __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
      (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))) = .Boolean bb)
    (hfa : __smtx_model_eval M fa = .Boolean xa) (hfb : __smtx_model_eval M fb = .Boolean xb)
    (hd : __smtx_model_eval M (gconst D w.2.2.2.2) = .Boolean bd)
    (h : __smtx_model_eval M (witClause D w) = SmtValue.Boolean true) :
    __smtx_model_eval M (witClauseC D w fa fb) = SmtValue.Boolean true := by
  have hbeq : ∀ x y : Bool, __smtx_model_eval_eq (.Boolean x) (.Boolean y) =
      .Boolean (decide (x = y)) := by
    intro x y; simp [__smtx_model_eval_eq, native_veq]
  obtain ⟨e, he⟩ : ∃ e, __smtx_model_eval_eq (__smtx_model_eval M (gconst D w.2.1))
      (__smtx_model_eval M (gconst D w.2.2.1)) = .Boolean e := by
    unfold __smtx_model_eval_eq; split <;> exact ⟨_, rfl⟩
  simp only [witClauseC, witClause, __smtx_model_eval, hA, hB, hfa, hfb, hd, he, hbeq] at h ⊢
  cases xa <;> cases xb <;> cases ba <;> cases bb <;> cases e <;> cases bd <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not,
      __smtx_model_eval_and, native_or, native_not, native_and]

theorem witClause_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : Wit}
    (hs : WitSpec D S Γ w) (h : ∃ ca cb cs cd n ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
      lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
      fcall G O P n w.1.name [] [] (ca :: cs) = .Ok (.BoolV ba) ∧
      fcall G O P n w.1.name [] [] (cb :: cs) = .Ok (.BoolV bb) ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true)) :
    __smtx_model_eval M (witClause D w) = SmtValue.Boolean true ∧
      ∀ fa fb xa xb, __smtx_model_eval M fa = .Boolean xa → __smtx_model_eval M fb = .Boolean xb →
        __smtx_model_eval M (witClauseC D w fa fb) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cs, cd, n, ba, bb, hca, hcb, hcs, hcd, hfa, hfb, himp⟩ := h
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  have hws : ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      (qs.map (gconst D)).map (__smtx_model_eval M) = cs.map (trV D) ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd) := by
    intro qs cs hq h
    induction h with
    | nil => exact ⟨rfl, .nil⟩
    | @cons q c qs cs hc _ ih =>
      obtain ⟨ih1, ih2⟩ := ih fun p hp => hq p (.tail _ hp)
      obtain ⟨h1, h2⟩ := hconst q c (hq q (.head _)) hc
      exact ⟨by simp only [List.map_cons, h1, ← ih1, List.map_map], .cons h2 ih2⟩
  obtain ⟨hcs1, hcs2⟩ := hws hs.ws hcs
  obtain ⟨ha1, ha2⟩ := hconst _ ca hs.a hca
  obtain ⟨hb1, hb2⟩ := hconst _ cb hs.b hcb
  obtain ⟨hd1, hd2⟩ := hconst _ cd hs.d hcd
  rw [hs.dty] at hd2
  obtain ⟨bd, rfl⟩ : ∃ bd, cd = .BoolV bd := by cases cd <;> simp_all [HasV]
  have hcall : ∀ c b, HasV D c w.2.1.2 →
      fcall G O P n w.1.name [] [] (c :: cs) = .Ok (.BoolV b) →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))) = trV D c →
      True := fun _ _ _ _ _ => trivial
  clear hcall
  have happ : ∀ (q : Id × Ty) c b, __smtx_model_eval M (gconst D q) = trV D c → HasV D c w.2.1.2 →
      fcall G O P n w.1.name [] [] (c :: cs) = .Ok (.BoolV b) →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D q :: w.2.2.2.1.map (gconst D))) = .Boolean b := by
    intro q c b hq hc hf
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1]
    have := (hA.1 n).1 w.1 hs.sig [] (c :: cs) _ (by rw [hs.tys]; exact .cons hc hcs2) hf
    simpa [trV] using this
  have hA' := happ w.2.1 ca ba ha1 ha2 hfa
  have hB' := happ w.2.2.1 cb bb hb1 (hs.ab ▸ hb2) hfb
  suffices hW : __smtx_model_eval M (witClause D w) = SmtValue.Boolean true from
    ⟨hW, fun fa fb xa xb hfa hfb => witClauseC_of hA' hB' hfa hfb (by rw [hd1]; rfl) hW⟩
  simp only [witClause, __smtx_model_eval, hA', hB', ha1, hb1, hd1]
  rw [eval_eq_trV hS.data ha2]
  simp only [trV]
  by_cases heq : trV D ca = trV D cb
  all_goals simp only [__smtx_model_eval_eq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, __smtx_model_eval_and, native_veq, native_not, native_or, native_and]
  · simp [heq]
  · rcases himp heq with h | ⟨rfl, rfl, h⟩
    · cases ba <;> cases bb <;> simp_all
    · cases h; simp_all

/-- `witClause_sound` where `w.1` says where the applications fail, which the model
interprets (`FailSig`). -/
theorem witClause_soundF (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : Wit}
    (hs : WitSpec D S Γ w) (hfail : w.1.fail = true) (h : ∃ ca cb cs cd, ∃ n : Int, ∃ ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
      lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
      decide (Fails G O P ca cs) = ba ∧ decide (Fails G O P cb cs) = bb ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true)) :
    __smtx_model_eval M (witClause D w) = SmtValue.Boolean true ∧
      ∀ fa fb xa xb, __smtx_model_eval M fa = .Boolean xa → __smtx_model_eval M fb = .Boolean xb →
        __smtx_model_eval M (witClauseC D w fa fb) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cs, cd, n, ba, bb, hca, hcb, hcs, hcd, hfa, hfb, himp⟩ := h
  have hconst : ∀ q c, Γ.lookup q.1 = some q.2 → lookup_var (env_vars env) q.1 = .Ok c →
      __smtx_model_eval M (gconst D q) = trV D c ∧ HasV D c q.2 :=
    fun q c hq hc => ⟨hA.2 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩
  have hws : ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      (qs.map (gconst D)).map (__smtx_model_eval M) = cs.map (trV D) ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd) := by
    intro qs cs hq h
    induction h with
    | nil => exact ⟨rfl, .nil⟩
    | @cons q c qs cs hc _ ih =>
      obtain ⟨ih1, ih2⟩ := ih fun p hp => hq p (.tail _ hp)
      obtain ⟨h1, h2⟩ := hconst q c (hq q (.head _)) hc
      exact ⟨by simp only [List.map_cons, h1, ← ih1, List.map_map], .cons h2 ih2⟩
  obtain ⟨hcs1, hcs2⟩ := hws hs.ws hcs
  obtain ⟨ha1, ha2⟩ := hconst _ ca hs.a hca
  obtain ⟨hb1, hb2⟩ := hconst _ cb hs.b hcb
  obtain ⟨hd1, hd2⟩ := hconst _ cd hs.d hcd
  rw [hs.dty] at hd2
  obtain ⟨bd, rfl⟩ : ∃ bd, cd = .BoolV bd := by cases cd <;> simp_all [HasV]
  have happ : ∀ (q : Id × Ty) c b, __smtx_model_eval M (gconst D q) = trV D c → HasV D c w.2.1.2 →
      decide (Fails G O P c cs) = b →
      __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
        (gconst D q :: w.2.2.2.1.map (gconst D))) = .Boolean b := by
    intro q c b hq hc hf
    rw [eval_spine _ _ _ rfl, List.map_cons, hq, hcs1, ← hf]
    exact (hA.1 n).2.2 w.1 hs.sig hfail c cs (by rw [hs.tys]; exact .cons hc hcs2)
  have hA' := happ w.2.1 ca ba ha1 ha2 hfa
  have hB' := happ w.2.2.1 cb bb hb1 (hs.ab ▸ hb2) hfb
  suffices hW : __smtx_model_eval M (witClause D w) = SmtValue.Boolean true from
    ⟨hW, fun fa fb xa xb hfa hfb => witClauseC_of hA' hB' hfa hfb (by rw [hd1]; rfl) hW⟩
  simp only [witClause, __smtx_model_eval, hA', hB', ha1, hb1, hd1]
  rw [eval_eq_trV hS.data ha2]
  simp only [trV]
  by_cases heq : trV D ca = trV D cb
  all_goals simp only [__smtx_model_eval_eq, __smtx_model_eval_imp, __smtx_model_eval_or,
      __smtx_model_eval_not, __smtx_model_eval_and, native_veq, native_not, native_or, native_and]
  · simp [heq]
  · rcases himp heq with h | ⟨rfl, rfl, h⟩
    · cases ba <;> cases bb <;> simp_all
    · cases h; simp_all

/-- The values of the variables of the witnesses are witnesses: where the two function values
differ, one has a value at the values of the arguments and the other has none, or both have one
and the value of whether they differ is true. Function values that differ have such arguments
where they are compared by their values (`witness_differ` of `Inox/Extensional.lean`). -/
def WitV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (env : Env)
    (Ws : List Wit) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cs cd, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
    List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
    lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
    (trV D ca ≠ trV D cb →
      ((∀ n a, fapply G O P n ca cs ≠ .Ok a) ∧ ∃ n a, fapply G O P n cb cs = .Ok a) ∨
      ((∃ n a, fapply G O P n ca cs = .Ok a) ∧ ∀ n a, fapply G O P n cb cs ≠ .Ok a) ∨
      ((∃ n a, fapply G O P n ca cs = .Ok a) ∧ (∃ n a, fapply G O P n cb cs = .Ok a) ∧
        cd = .BoolV true))

/-- The values of the variables of the witnesses where no application fails are witnesses: where
the two function values differ, the value of whether their values differ is true. -/
def WitV0 (D : List Data) (env : Env) (Ws : List Wit0) : Prop :=
  ∀ w ∈ Ws, ∃ ca cb cd, lookup_var (env_vars env) w.1.1 = .Ok ca ∧
    lookup_var (env_vars env) w.2.1.1 = .Ok cb ∧ lookup_var (env_vars env) w.2.2.1 = .Ok cd ∧
    (trV D ca ≠ trV D cb → cd = .BoolV true)

/-- The values of the variables of the witnesses of `r` are witnesses (`WitV`, `WitV0`). -/
def WitsV (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (r : TermSteps) : Prop :=
  WitV G O P D env ((witsOf r D S Γ).filter fun w => w.1.fail) ∧ WitV0 D env (wits0Of r D Γ)

theorem wit0Of_spec {r : TermSteps} {D : List Data} {Γ : List (Id × Ty)} {φ : SmtTerm}
    {w : Wit0} (h : wit0Of r D Γ φ = some w) :
    Γ.lookup w.1.1 = some w.1.2 ∧ Γ.lookup w.2.1.1 = some w.2.1.2 ∧
      Γ.lookup w.2.2.1 = some w.2.2.2 ∧ w.2.2.2 = .BooleanType := by
  unfold wit0Of at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨dv, hdv, G, _, h⟩ := h
    split at h
    · next hd =>
      obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
      split at hc
      · simp only [Option.bind_eq_some_iff] at hc
        obtain ⟨av, hav, bv, hbv, hc⟩ := hc
        split at hc
        · cases hc
          exact ⟨(gvar_spec hav).1, (gvar_spec hbv).1, (gvar_spec hdv).1, simpleEq_eq hd⟩
        · cases hc
      · cases hc
    · cases h
  · cases h

/-- The clause of a witness where no application fails holds where its values are a witness. -/
theorem wit0Clause_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {w : Wit0}
    (hs : Γ.lookup w.1.1 = some w.1.2 ∧ Γ.lookup w.2.1.1 = some w.2.1.2 ∧
      Γ.lookup w.2.2.1 = some w.2.2.2 ∧ w.2.2.2 = .BooleanType)
    (h : ∃ ca cb cd, lookup_var (env_vars env) w.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.1.1 = .Ok cb ∧ lookup_var (env_vars env) w.2.2.1 = .Ok cd ∧
      (trV D ca ≠ trV D cb → cd = .BoolV true)) :
    __smtx_model_eval M (wit0Clause D w) = SmtValue.Boolean true := by
  obtain ⟨ca, cb, cd, hca, hcb, hcd, himp⟩ := h
  obtain ⟨ha, hb, hd, hdty⟩ := hs
  have ha1 : __smtx_model_eval M (gconst D w.1) = trV D ca := hA.2 _ _ ha ca hca
  have hb1 : __smtx_model_eval M (gconst D w.2.1) = trV D cb := hA.2 _ _ hb cb hcb
  have hd1 : __smtx_model_eval M (gconst D w.2.2) = trV D cd := hA.2 _ _ hd cd hcd
  have hd2 := hE _ _ hd cd hcd
  rw [hdty] at hd2
  obtain ⟨bd, rfl⟩ : ∃ bd, cd = .BoolV bd := by cases cd <;> simp_all [HasV]
  simp only [wit0Clause, __smtx_model_eval, ha1, hb1, hd1]
  rw [eval_eq_trV hS.data (hE _ _ ha ca hca)]
  simp only [trV]
  by_cases heq : trV D ca = trV D cb
  · simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_not,
      native_or]
  · have := himp heq
    cases this
    simp [heq, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_not,
      native_or]

/-- The clauses of `witClausesV` hold where the values of the variables of the witnesses are
witnesses: the function of failures says where the applications have no value (`FailSig`). -/
theorem witClausesV_sound (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)}
    {env : Env} (hty : LogosTyping) (hE : EnvTy D Γ env) {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {r : TermSteps} {wit : Bool}
    (hW : wit = true → WitsV G O P D S Γ env r) :
    ∀ c ∈ witClausesV r D S Γ wit, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold witClausesV at hc
  split at hc
  swap
  · simp at hc
  next hwit =>
  have key : ∀ w ∈ (witsOf r D S Γ).filter (fun w => w.1.fail),
      ∃ ca cb cs cd, ∃ n : Int, ∃ ba bb, lookup_var (env_vars env) w.2.1.1 = .Ok ca ∧
      lookup_var (env_vars env) w.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs ∧
      lookup_var (env_vars env) w.2.2.2.2.1 = .Ok cd ∧
      decide (Fails G O P ca cs) = ba ∧ decide (Fails G O P cb cs) = bb ∧
      (trV D ca ≠ trV D cb → ba ≠ bb ∨ ba = false ∧ bb = false ∧ cd = .BoolV true) := by
    intro w hwm
    obtain ⟨ca, cb, cs, cd, hca, hcb, hcs, hcd, himp⟩ := (hW hwit).1 w hwm
    obtain ⟨hwm', hfail⟩ := List.mem_filter.mp hwm
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hwm'
    obtain ⟨ba, hba⟩ : ∃ b, decide (Fails G O P ca cs) = b := ⟨_, rfl⟩
    obtain ⟨bb, hbb⟩ : ∃ b, decide (Fails G O P cb cs) = b := ⟨_, rfl⟩
    have hbat : ba = true ↔ ∀ n a, fapply G O P n ca cs ≠ .Ok a := hba ▸ decide_eq_true_iff
    have hbbt : bb = true ↔ ∀ n a, fapply G O P n cb cs ≠ .Ok a := hbb ▸ decide_eq_true_iff
    refine ⟨ca, cb, cs, cd, 1, ba, bb, hca, hcb, hcs, hcd, hba, hbb, fun hne => ?_⟩
    rcases himp hne with ⟨h1, n, a, h2⟩ | ⟨⟨n, a, h1⟩, h2⟩ | ⟨⟨n, a, h1⟩, ⟨m, b, h2⟩, h3⟩
    · refine .inl fun e => ?_
      exact hbbt.1 (e ▸ hbat.2 h1) n a h2
    · refine .inl fun e => ?_
      exact hbat.1 (e ▸ hbbt.2 h2) n a h1
    · refine .inr ⟨?_, ?_, h3⟩
      · cases ba
        · rfl
        · exact absurd h1 (hbat.1 rfl n a)
      · cases bb
        · rfl
        · exact absurd h2 (hbbt.1 rfl m b)
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw'
    exact wit0Clause_sound hS hE hA (wit0Of_spec hφ) ((hW hwit).2 w hw')
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp (List.mem_filter.mp hw').1
    exact (witClause_soundF hS hE hA (witOf_spec hφ) (List.mem_filter.mp hw').2 (key w hw')).1
  · obtain ⟨⟨w, fa, fb⟩, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨hw'', hfail⟩ := List.mem_filter.mp hw'
    obtain ⟨φ, hφm, hφ⟩ := List.mem_filterMap.mp hw''
    split at hφ
    · split at hφ
      · next ht =>
        obtain ⟨w', hw3, hww⟩ := Option.map_eq_some_iff.mp hφ
        cases hww
        have hmem : w ∈ (witsOf r D S Γ).filter (fun w => w.1.fail) :=
          List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hφm, hw3⟩, hfail⟩
        obtain ⟨xa, hxa⟩ := eval_bool hty hw ht.1
        obtain ⟨xb, hxb⟩ := eval_bool hty hw ht.2
        exact (witClause_soundF hS hE hA (witOf_spec hw3) hfail (key w hmem)).2 fa fb xa xb hxa hxb
      · cases hφ
    · cases hφ

theorem simpleV_hasV {D : List Data} {v : Value} {T : Ty} (h : SimpleV v T) : HasV D v T := by
  cases v <;> cases T <;> simp_all [SimpleV, HasV]

theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ (fun a b => f a = g b) as bs →
      as.map f = bs.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.map_cons, h, map_eq_of_forall₂ hs]

theorem eval_eq_isBool (x y : SmtValue) : ∃ b, __smtx_model_eval_eq x y = .Boolean b := by
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

/-- Terms of the sorts of integers and Booleans have values of those types. -/
theorem args_vals (hty : LogosTyping) {D : List Data} {M : SmtModel} (hw : model_wf M) :
    ∀ {ps : List (Id × Ty)} {ts : List SmtTerm}, ps.length = ts.length →
      (ps.zip ts).all (fun q => argOk q.1.2 q.2) = true →
      ∃ vs, List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) ts vs ∧
        List.Forall₂ SimpleV vs (ps.map Prod.snd)
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | (x, T) :: ps, t :: ts, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h1, h2⟩ := args_vals hty hw (by simpa using hl) h.2
    have hT := h.1
    cases T <;> simp only [argOk, decide_eq_true_eq, Bool.false_eq_true] at hT
    case IntegerType =>
      have hv := (hty.1 M t hw (by rw [hT]; simp)).1
      rw [hT] at hv
      obtain ⟨i, hi⟩ := int_value_canonical hv
      exact ⟨.IntV i :: vs, .cons (by simp [hi, trV]) h1, .cons trivial h2⟩
    case BooleanType =>
      obtain ⟨b, hb⟩ := eval_bool hty hw hT
      exact ⟨.BoolV b :: vs, .cons (by simp [hb, trV]) h1, .cons trivial h2⟩

/-- Terms of the sorts of integers and Booleans and the constants of the variables of the query
have values of their types. -/
theorem args_valsV (hty : LogosTyping) {D : List Data} {M : SmtModel} (hw : model_wf M)
    {Γ : List (Id × Ty)} {env : Env} (hV : VarsOk D Γ env M) (hE : EnvTy D Γ env)
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    ∀ {ps : List (Id × Ty)} {ts : List SmtTerm}, ps.length = ts.length →
      (ps.zip ts).all (fun q => argOkV D Γ q.1.2 q.2) = true →
      ∃ vs, List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) ts vs ∧
        List.Forall₂ (fun v p => HasV D v p.2) vs ps
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | (x, T) :: ps, t :: ts, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h1, h2⟩ := args_valsV hty hw hV hE hvals (by simpa using hl) h.2
    have hT := h.1
    simp only [argOkV, Bool.or_eq_true] at hT
    rcases hT with hT | hT
    · obtain ⟨ws, hw1, hw2⟩ := args_vals (D := D) hty hw (ps := [(x, T)]) (ts := [t]) rfl
        (by simpa using hT)
      cases hw1 with
      | cons hu hnil =>
        cases hnil
        cases hw2 with
        | cons hs _ => exact ⟨_ :: vs, .cons hu h1, .cons (simpleV_hasV hs) h2⟩
    · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hT
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hu, hq⟩ := hq
      split at hq
      swap
      · cases hq
      next T' hT' =>
      have := tyEqB_eq hq
      subst this
      obtain ⟨v, hv⟩ := hvals _ _ hT'
      exact ⟨v :: vs, .cons (by rw [hu]; exact hV _ _ hT' v hv) h1, .cons (hE _ _ hT' v hv) h2⟩

/-- The clause of an application of a function of an assumption holds. -/
theorem callClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    (hw : model_wf M) {eqs : List Equation} (hEq : ∀ e ∈ eqs, EqBody G P D S e)
    {t φ : SmtTerm} (h : callClause D eqs t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold callClause at h
  split at h
  swap
  · cases h
  next e he =>
  split at h
  swap
  · cases h
  next c a hbody =>
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  obtain ⟨hlen, hargs, hcT, haT⟩ := hc
  obtain ⟨hsS, hB, -, -, -⟩ := hEq e (List.mem_of_find?_eq_some he)
  rw [hbody] at hB
  obtain ⟨vs, hvs, hvT⟩ := args_vals (D := D) hty hw hlen hargs
  have hρ : ∀ x T, (sigOf e).params.lookup x = some T → simpleT T = true →
      ∃ w, (((sigOf e).params.map Prod.fst).zip vs).lookup x = some w ∧ SimpleV w T :=
    fun x T hx _ => lookup_zip_params hvT x T hx
  obtain ⟨vc, hvc, hvcT⟩ := pv_total hρ c _ (tyIs_eq hcT)
  obtain ⟨bc, rfl⟩ : ∃ b, vc = .BoolV b := by
    cases vc <;> simp only [SimpleV] at hvcT; exact ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ := Option.isSome_iff_exists.mp haT
  obtain ⟨va, hva, hvaT⟩ := pv_total hρ a _ hTa
  have hσ := fun x w (hx : (((sigOf e).params.map Prod.fst).zip vs).lookup x = some w) =>
    lookup_zip_par hvs x w hx
  have hcE := eval_trF hσ c _ hvc
  have haE := eval_trF hσ a _ hva
  simp only [__smtx_model_eval, hcE, trV]
  cases bc
  · obtain ⟨b, hb⟩ := eval_eq_isBool (__smtx_model_eval M (spine (.UConst (nm (sigOf e).name)
      ((sigOf e).toDef D).ty) (smtArgs t))) (__smtx_model_eval M (trF ((List.map Prod.fst
        (sigOf e).params).zip (smtArgs t)) a))
    rw [hb]
    rfl
  · have hcall := fcall_assume (G := G) (O := O) (P := P) hO hB
      (by rw [hlen]; exact hvs.length_eq) (m := 1) (by omega) [] hvc hva
    simp only [ite_true] at hcall
    have hcl := (hA.1 1).1 _ hsS [] vs va (hvT.imp fun _ _ h => simpleV_hasV h) hcall
    rw [eval_spine M _ _ rfl, map_eq_of_forall₂ hvs, hcl, haE,
      eval_eq_trV hS.data (simpleV_hasV (D := D) hvaT)]
    simp [trV]
    rfl

theorem hasV_simpleV {D : List Data} {v : Value} {T : Ty} (h : HasV D v T)
    (hT : simpleT T = true) : SimpleV v T := by
  cases T <;> simp only [simpleT, Bool.false_eq_true] at hT
  · cases v <;> simp_all [HasV, SimpleV]
  · cases v <;> simp_all [HasV, SimpleV]

/-- The variables of the query that have values in `env` have them in the models that agree. -/
theorem qvals {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
    (hV : VarsOk D Γ env M) :
    ∀ {qs : List (Id × Ty)} {cs : List Value}, (∀ q ∈ qs, Γ.lookup q.1 = some q.2) →
      List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) qs cs →
      List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v) (qs.map (gconst D)) cs ∧
        List.Forall₂ (HasV D) cs (qs.map Prod.snd)
  | [], [], _, .nil => ⟨.nil, .nil⟩
  | q :: _, c :: _, hq, .cons hc hcs => by
    obtain ⟨h1, h2⟩ := qvals hE hV (fun p hp => hq p (.tail _ hp)) hcs
    have hq' := hq q (.head _)
    exact ⟨.cons (hV q.1 q.2 hq' c hc) h1, .cons (hE q.1 q.2 hq' c hc) h2⟩

/-- Pure arguments of the types of parameters have values of those types. -/
theorem args_pv {Γ : List (Id × Ty)} {ρ : List (Id × Value)}
    (hρ : ∀ x T, Γ.lookup x = some T → simpleT T = true →
      ∃ w, ρ.lookup x = some w ∧ SimpleV w T) :
    ∀ {qs : List (Id × Ty)} {args : List Expr}, qs.length = args.length →
      (qs.zip args).all (fun q => tyIs (pTy Γ q.2) q.1.2) = true →
      ∃ vas, List.Forall₂ (fun u v => pv ρ u = some v) args vas ∧
        List.Forall₂ SimpleV vas (qs.map Prod.snd)
  | [], [], _, _ => ⟨[], .nil, .nil⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | q :: _, u :: _, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vas, h1, h2⟩ := args_pv hρ (by simpa using hl) h.2
    obtain ⟨v, hv, hvT⟩ := pv_total hρ u _ (tyIs_eq h.1)
    exact ⟨v :: vas, .cons hv h1, .cons hvT h2⟩

/-- The clause of the failures of the application of a witness to a lambda holds. -/
theorem failClause_sound (hO : O.Sound) (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    {eqs : List Equation} (hEq : ∀ e ∈ eqs, EqBody G P D S e) {Ls : List Equation}
    {Fl : List SmtTerm} (hF : FailOk G O P D S Γ env Ls Fl) {w : Wit} (hs : WitSpec D S Γ w)
    (hFl : .UConst (nm w.1.name) (w.1.toDef D).ty ∈ Fl) {cs : List Value}
    (hcs : List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs)
    {lv : Id × Ty} (hlv : Γ.lookup lv.1 = some lv.2) {e : Equation} (he : e ∈ Ls)
    {φ : SmtTerm} (h : failClause D eqs w lv e = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold failClause at h
  split at h
  swap
  · cases h
  next f tps args hbody =>
  split at h
  swap
  · cases h
  next ef hef =>
  split at h
  swap
  · cases h
  next c a hfb =>
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [List.isEmpty_iff] at hc
  obtain ⟨rfl, hlvI, hhead, hpsT, hwT, hqlen, hargsT, hcT, haT⟩ := hc
  have hlvI := simpleEq_eq hlvI
  have hpsT := simpleEqs_eq hpsT
  have hwT := simpleEqs_eq hwT
  obtain ⟨hsf, hBf, -, -, -⟩ := hEq ef (List.mem_of_find?_eq_some hef)
  rw [hfb] at hBf
  have hfname : (sigOf ef).name = f := by simpa using List.find?_some hef
  obtain ⟨c0, hc0, hfo⟩ := hF _ hFl w.1 hs.sig rfl e he lv.1 (by rw [hlv, hlvI]) hhead
  have hc0E := hA.2 lv.1 lv.2 hlv c0 hc0
  have hc0T := hE lv.1 lv.2 hlv c0 hc0
  obtain ⟨hcsE, hcsT⟩ := qvals hE hA.2 hs.ws hcs
  have htyped : List.Forall₂ (HasV D) (c0 :: cs) (w.1.params.map Prod.snd) := by
    rw [hwT]; exact .cons hc0T hcsT
  obtain ⟨⟨n, b, hcall⟩, hiff⟩ := hfo cs htyped
  have hlhs := (hA.1 n).1 w.1 hs.sig [] (c0 :: cs) _ htyped hcall
  -- the values of the parameters of the lambda
  have htypedL : List.Forall₂ (HasV D) (c0 :: cs) ((sigOf e).params.map Prod.snd) := by
    rw [hpsT]; exact htyped
  have hρL : ∀ x T, (sigOf e).params.lookup x = some T → simpleT T = true →
      ∃ v, (((sigOf e).params.map Prod.fst).zip (c0 :: cs)).lookup x = some v ∧ SimpleV v T :=
    fun x T hx hT => by
      obtain ⟨v, hv, hvT⟩ := lookup_zip_params htypedL x T hx
      exact ⟨v, hv, hasV_simpleV hvT hT⟩
  have husE : List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
      (gconst D lv :: w.2.2.2.1.map (gconst D)) (c0 :: cs) := .cons hc0E hcsE
  have hσL := fun x v (hx : (((sigOf e).params.map Prod.fst).zip (c0 :: cs)).lookup x = some v) =>
    lookup_zip_par husE x v hx
  obtain ⟨vas, hvas, hvasT⟩ := args_pv hρL hqlen hargsT
  -- the values of the parameters of the function
  have hρF : ∀ x T, (sigOf ef).params.lookup x = some T → simpleT T = true →
      ∃ v, (((sigOf ef).params.map Prod.fst).zip vas).lookup x = some v ∧ SimpleV v T :=
    fun x T hx _ => lookup_zip_params hvasT x T hx
  obtain ⟨vc, hvc, hvcT⟩ := pv_total hρF c _ (tyIs_eq hcT)
  obtain ⟨bc, rfl⟩ : ∃ b, vc = .BoolV b := by
    cases vc <;> simp only [SimpleV] at hvcT; exact ⟨_, rfl⟩
  obtain ⟨Ta, hTa⟩ := Option.isSome_iff_exists.mp haT
  obtain ⟨va, hva, -⟩ := pv_total hρF a _ hTa
  have hargE : List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
      (args.map (trF ((((sigOf e).params.map Prod.fst).zip
        (gconst D lv :: w.2.2.2.1.map (gconst D)))))) vas := by
    have key : ∀ {as : List Expr} {vs : List Value},
        List.Forall₂ (fun u v => pv (((sigOf e).params.map Prod.fst).zip (c0 :: cs)) u = some v)
          as vs →
        List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
          (as.map (trF ((((sigOf e).params.map Prod.fst).zip
            (gconst D lv :: w.2.2.2.1.map (gconst D)))))) vs := by
      intro as vs h
      induction h with
      | nil => exact .nil
      | cons hv _ ih => exact .cons (eval_trF hσL _ _ hv) ih
    exact key hvas
  have hcE := eval_trF (fun x v hx => lookup_zip_par hargE x v hx) c _ hvc
  -- the body of the lambda gets a value exactly where the assumption holds
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := c0 :: cs)
    (by simpa using htypedL.length_eq.symm)
  have hbody' : ∀ m, feval G O P m (.Env (bind_types [] [] []) bs) (bodyOf e) =
      if m ≤ 0 then .OutOfFuel else if bc then .Ok va else .Stuck := by
    intro m
    rw [hbody, feval,
      feval_list_pv (env := .Env (bind_types [] [] []) bs) hO (bind_zip hbs) hvas]
    simp only
    by_cases hm : m ≤ 0
    · rw [if_pos hm, fcall, dif_pos hm]
    · rw [if_neg hm, ← hfname, fcall_assume hO hBf (by rw [hqlen]; exact hvas.length_eq)
        hm _ hvc hva]
  have hb : b = !bc := by
    have hi := hiff n b hcall bs hbs
    cases bc
    · cases b
      · obtain ⟨m, v, hv⟩ := hi.2 htypedL rfl
        rw [hbody' m] at hv
        split at hv <;> simp at hv
      · rfl
    · cases b
      · rfl
      · exact absurd (hbody' 1) (by simpa using hi.1 rfl 1 va)
  subst hb
  simp only [__smtx_model_eval]
  rw [eval_spine M _ _ rfl, map_eq_of_forall₂ husE, hlhs, hcE]
  cases bc <;> rfl

/-- The equation of the application of a witness to a lambda holds where it doesn't fail. -/
theorem lamFailClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {Ls : List Equation} (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e)
    {Fl : List SmtTerm} (hF : FailOk G O P D S Γ env Ls Fl) {w : Wit} (hs : WitSpec D S Γ w)
    (hFl : .UConst (nm w.1.name) (w.1.toDef D).ty ∈ Fl) {cs : List Value}
    (hcs : List.Forall₂ (fun q c => lookup_var (env_vars env) q.1 = .Ok c) w.2.2.2.1 cs)
    {lv : Id × Ty} (hlv : Γ.lookup lv.1 = some lv.2) {e : Equation} (he : e ∈ Ls)
    {φ : SmtTerm} (h : lamFailClause D w lv e = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold lamFailClause at h
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hlvI, hhead⟩, hpsT⟩, hwT⟩, hparams⟩, hnb⟩ := hc
  have hlvI := simpleEq_eq hlvI
  have hpsT := simpleEqs_eq hpsT
  have hwT := simpleEqs_eq hwT
  obtain ⟨⟨s0, hs0, hs0n, hs0p, hs0r⟩, hpnd, hfr, hbty, hpe, hterm, hsem⟩ := hL e he
  obtain ⟨c0, hc0, hfo⟩ := hF _ hFl w.1 hs.sig rfl e he lv.1 (by rw [hlv, hlvI]) hhead
  obtain ⟨c1, hc1, hdyn, hsem'⟩ := hsem lv.1 lv.2 hlv (by
    rw [hhead, hlvI]; rfl)
  have hc10 : c1 = c0 := lookup_var_det hc1 hc0
  subst hc10
  have hc0E := hA.2 lv.1 lv.2 hlv c1 hc1
  have hc0T := hE lv.1 lv.2 hlv c1 hc1
  obtain ⟨hcsE, hcsT⟩ := qvals hE hA.2 hs.ws hcs
  have htyped : List.Forall₂ (HasV D) (c1 :: cs) (w.1.params.map Prod.snd) := by
    rw [hwT]; exact .cons hc0T hcsT
  have htypedL : List.Forall₂ (HasV D) (c1 :: cs) ((sigOf e).params.map Prod.snd) := by
    rw [hpsT]; exact htyped
  obtain ⟨⟨n, b, hcall⟩, hiff⟩ := hfo cs htyped
  have hlhs := (hA.1 n).1 w.1 hs.sig [] (c1 :: cs) _ htyped hcall
  have husE : List.Forall₂ (fun u v => __smtx_model_eval M u = trV D v)
      (gconst D lv :: w.2.2.2.1.map (gconst D)) (c1 :: cs) := .cons hc0E hcsE
  have hFapp : __smtx_model_eval M (spine (.UConst (nm w.1.name) (w.1.toDef D).ty)
      (gconst D lv :: w.2.2.2.1.map (gconst D))) = .Boolean b := by
    rw [eval_spine M _ _ rfl, map_eq_of_forall₂ husE, hlhs]; rfl
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  have hs' : __smtx_model_eval M (substSmt (bindParams e.params
      (gconst D lv :: w.2.2.2.1.map (gconst D))) (__eo_to_smt e.term)) =
      __smtx_model_eval (setConsts M (bindValues e.params ((c1 :: cs).map (trV D))))
        (__eo_to_smt e.term) := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, map_eq_of_forall₂ husE]
  show __smtx_model_eval_imp (__smtx_model_eval M (.not _)) _ = _
  simp only [__smtx_model_eval, hFapp]
  rw [hs', hterm, eval_eq_term]
  cases b
  swap
  · obtain ⟨b', hb'⟩ := eval_eq_bool (__smtx_model_eval _ _) (__smtx_model_eval _ _)
    rw [hb']
    cases b' <;> rfl
  -- the application doesn't fail: its body gets a value, that of the dispatch function
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := c1 :: cs)
    (by simpa using htypedL.length_eq.symm)
  have hval := (hiff n false hcall bs hbs).2 htypedL rfl
  obtain ⟨n', v, hcallD⟩ := hdyn (c1 :: cs) htypedL rfl
  obtain ⟨m, v', hb', hv'⟩ := hsem' n' (c1 :: cs) v htypedL rfl hcallD bs hbs hval
  have hvs0 : List.Forall₂ (HasV D) (c1 :: cs) (s0.params.map Prod.snd) := hs0p ▸ htypedL
  have hhd : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
      .UConst (nm s0.name) (s0.toDef D).ty := by
    rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw htypedL
  have hnd : ((ptys D (sigOf e).params).map Prod.fst).Nodup := by
    have : (ptys D (sigOf e).params).map Prod.fst = ((sigOf e).params.map Prod.fst).map nm := by
      simp [ptys, List.map_map, Function.comp_def]
    rw [this]
    exact hpnd.map (fun _ _ h => nm_inj h)
  have hlen : ((c1 :: cs).map (trV D)).length = (ptys D (sigOf e).params).length := by
    simpa [ptys] using htypedL.length_eq
  have hlc := eval_consts M (ptys D (sigOf e).params) ((c1 :: cs).map (trV D)) [] hnd hlen
    (by simp)
  rw [List.nil_append] at hlc
  have hEb : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx u hu
    obtain ⟨u', hu', huT⟩ := bind_lookup (sigOf e).params (c1 :: cs) bs hbs htypedL x T hx
    rw [lookup_var_det hu hu']; exact huT
  obtain ⟨hvT, hvM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hbty _ _ hEb hb'
  rw [hpe, eval_spine _ _ _ rfl, hlc, hhd,
    (hcallsT n' (hA.1 n')).1 _ hs0 [] (c1 :: cs) v hvs0 (hs0n ▸ hcallD),
    hvM _ hwf' (hcallsT m (hA.1 m)) (hVgen bs hbs), ← hv', eval_eq_self hS.data hvT]
  rfl

/-- The application of the closure of a lambda with fuel is the evaluation of its body where its
parameters are the arguments. -/
theorem fapply_closure {xs : List (Id × Ty)} {body : Expr} {tys : List TypeBinding}
    {vars bs : List Binding} {ws : List Value} (hbs : bind_all (xs.map Prod.fst) ws = .Ok bs)
    {n : Int} (hn : ¬n ≤ 0) :
    fapply G O P n (.ClosureV (lamParams xs) body (.Env tys vars)) ws =
      feval G O P (n - 1) (.Env tys (append_env bs vars)) body := by
  rw [fapply, dite_eq_right_of_eq_false (eq_false hn), param_ids_lamParams, hbs]

/-- A clause of `closFailClause` holds: the function of failures says whether the application of
the closure of the lambda has no value, which is whether its body has none. -/
theorem closFailClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} (hL : LamClos D S Γ env e) {t φ : SmtTerm}
    (h : closFailClause D S call Γ e t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨c, C, xs, s0, hps, hΓc, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, cv, hcv, hclo, hcveq⟩ := hL
  unfold closFailClause at h
  simp only [hps] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
  obtain ⟨⟨⟨⟨sF, hsF, ⟨hfail, hhF⟩, htys⟩, hparams⟩, hlen⟩, hargs⟩ := hc
  have hFp := tysBeq_eq _ _ htys
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  generalize (smtArgs t).tail = us at *
  obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hw hA.2 hE hvals hlen hargs
  have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
  have hcM : __smtx_model_eval M (.UConst (nm c) (trT D C)) =
      trV D (.ClosureV (lamParams xs) (bodyOf e) env) := (hA.2 c C hΓc cv hcv).trans hcveq
  obtain ⟨b, hb⟩ : ∃ b, decide (Fails G O P (.ClosureV (lamParams xs) (bodyOf e) env) ws) = b :=
    ⟨_, rfl⟩
  have hbt : b = true ↔ ∀ n a, fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) env) ws ≠ .Ok a :=
    hb ▸ decide_eq_true_iff
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) env :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  have hcF := (hA.1 1).2.2 sF hsF hfail (.ClosureV (lamParams xs) (bodyOf e) env) ws
    (by rw [hFp, ← hps]; exact hvs')
  rw [hb] at hcF
  have hlhs : __smtx_model_eval M (spine (smtHead t) (.UConst (nm c) (trT D C) :: us)) =
      SmtValue.Boolean b := by
    rw [hhF, eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hcM, hmap]
    exact hcF
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps] at hwf' hcallsT
  have hrhs : __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) env :: ws).map (trV D)))) ft := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  rw [eval_eq_term, hlhs, hrhs]
  cases env with
  | Env tys vars =>
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  have hEb := envTy_bounds hE hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hA.2 hpnd hΓc hcv hcveq.symm hxs hbs
  have htot : ∀ x T, (xs ++ Γ).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hA.1 m)) hV1 hft
  rw [hb']
  have hiff : (∀ n a, fapply G O P n (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) ws ≠
      .Ok a) ↔ ¬Val G O P (.Env tys (append_env bs vars)) (bodyOf e) := by
    constructor
    · rintro h ⟨k, v, hk⟩
      refine h (max k 0 + 1) v ?_
      rw [fapply_closure hbs (by omega)]
      have := (Inox.FMono.feval_mono_all (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
      exact this
    · intro h n a hna
      by_cases hn : n ≤ 0
      · rw [fapply, dif_pos hn] at hna
        cases hna
      · rw [fapply_closure hbs hn] at hna
        exact h ⟨_, _, hna⟩
  have hbb : b = b' := by
    by_cases hv : Val G O P (.Env tys (append_env bs vars)) (bodyOf e)
    · rw [hbf.mpr hv]
      cases b
      · rfl
      · exact absurd hv (hiff.mp (hbt.mp rfl))
    · rw [hbt.mpr (hiff.mpr hv)]
      cases b'
      · exact absurd (hbf.mp rfl) hv
      · rfl
  subst hbb
  cases b <;> rfl

/-- Two integers that the model says equal are the same. -/
theorem numeral_eq_true {i j : Int}
    (h : __smtx_model_eval_eq (.Numeral i) (.Numeral j) = SmtValue.Boolean true) : i = j := by
  simpa [__smtx_model_eval_eq, native_veq] using h

/-- The clauses of `guardedAtEq` hold where the equation does. -/
theorem guardedAtEq_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t φ : SmtTerm}
    (h : __smtx_model_eval M φ = SmtValue.Boolean true) :
    ∀ ψ ∈ guardedAtEq t φ, __smtx_model_eval M ψ = SmtValue.Boolean true := by
  intro ψ hψ
  unfold guardedAtEq at hψ
  split at hψ
  swap
  · simp only [List.mem_singleton] at hψ
    subst hψ
    exact h
  next l r =>
  split at hψ
  swap
  · simp only [List.mem_singleton] at hψ
    subst hψ
    exact h
  next c cs u us hcs hus =>
  split at hψ
  swap
  · simp only [List.mem_singleton] at hψ
    subst hψ
    exact h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hsp, hl⟩, hpl⟩, hcT⟩, huT⟩ := hc
  obtain ⟨i, hi⟩ := int_value_canonical (by
    have := (hty.1 M c hw (by rw [hcT]; simp)).1
    rw [hcT] at this
    exact this)
  obtain ⟨j, hj⟩ := int_value_canonical (by
    have := (hty.1 M u hw (by rw [huT]; simp)).1
    rw [huT] at this
    exact this)
  have key : i = j → __smtx_model_eval M (.eq t r) = SmtValue.Boolean true := by
    intro hij
    have ht : __smtx_model_eval M t = __smtx_model_eval M l := by
      rw [← hsp, hl, eval_spine _ _ _ hpl, eval_spine _ _ _ hpl]
      simp only [List.map_cons, hi, hj, hij]
    rw [← h, eval_eq_term, eval_eq_term, ht]
  obtain ⟨b2, hb2⟩ := eval_eq_isBool (__smtx_model_eval M t) (__smtx_model_eval M r)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hψ
  rcases hψ with rfl | rfl | rfl
  · exact h
  · show __smtx_model_eval_imp (__smtx_model_eval M (.eq c u)) (__smtx_model_eval M (.eq t r)) = _
    rw [eval_eq_term M c u, hi, hj]
    obtain ⟨b, hb⟩ := eval_eq_isBool (.Numeral i) (.Numeral j)
    rw [hb]
    cases b
    · rw [eval_eq_term, hb2]
      cases b2 <;> rfl
    · rw [key (numeral_eq_true hb)]
      rfl
  · show __smtx_model_eval_imp (__smtx_model_eval M (.eq u c)) (__smtx_model_eval M (.eq t r)) = _
    rw [eval_eq_term M u c, hi, hj]
    obtain ⟨b, hb⟩ := eval_eq_isBool (.Numeral j) (.Numeral i)
    rw [hb]
    cases b
    · rw [eval_eq_term, hb2]
      cases b2 <;> rfl
    · rw [key (numeral_eq_true hb).symm]
      rfl

/-- The clauses of `guardedAtEq` of an equation are Booleans. -/
theorem guardedAtEq_bool {M : SmtModel} {t l r : SmtTerm} :
    ∀ ψ ∈ guardedAtEq t (.eq l r), ∃ b, __smtx_model_eval M ψ = SmtValue.Boolean b := by
  intro ψ hψ
  have heq : ∀ x y : SmtTerm, ∃ b, __smtx_model_eval M (.eq x y) = SmtValue.Boolean b := fun x y => by
    rw [eval_eq_term]
    exact eval_eq_isBool _ _
  have himp : ∀ x y x' y' : SmtTerm,
      ∃ b, __smtx_model_eval M (.imp (.eq x y) (.eq x' y')) = SmtValue.Boolean b := fun x y x' y' => by
    obtain ⟨b1, h1⟩ := heq x y
    obtain ⟨b2, h2⟩ := heq x' y'
    show ∃ b, __smtx_model_eval_imp (__smtx_model_eval M (.eq x y))
      (__smtx_model_eval M (.eq x' y')) = _
    rw [h1, h2]
    cases b1 <;> cases b2 <;> exact ⟨_, rfl⟩
  unfold guardedAtEq at hψ
  repeat' split at hψ
  all_goals
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hψ
    first
      | (rcases hψ with rfl | rfl | rfl <;> first | exact heq _ _ | exact himp _ _ _ _)
      | (subst hψ; exact heq _ _)

/-- The clauses of `guardedAt` hold where the equation does. -/
theorem guardedAt_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {t φ : SmtTerm}
    (h : __smtx_model_eval M φ = SmtValue.Boolean true) :
    ∀ ψ ∈ guardedAt t φ, __smtx_model_eval M ψ = SmtValue.Boolean true := by
  intro ψ hψ
  unfold guardedAt at hψ
  split at hψ
  swap
  · exact guardedAtEq_sound hty hw h ψ hψ
  next F l r =>
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
  have h' : __smtx_model_eval_or (__smtx_model_eval M F) (__smtx_model_eval M (.eq l r)) =
      SmtValue.Boolean true := h
  obtain ⟨bχ, hbχ⟩ := guardedAtEq_bool (M := M) χ hχ
  show __smtx_model_eval_or (__smtx_model_eval M F) (__smtx_model_eval M χ) = _
  cases hF : __smtx_model_eval M F with
  | Boolean bF =>
    rw [hF] at h'
    cases bF
    · have hE : __smtx_model_eval M (.eq l r) = SmtValue.Boolean true := by
        cases hE : __smtx_model_eval M (.eq l r) with
        | Boolean be =>
          rw [hE] at h'
          cases be
          · exact absurd h' (by simp [__smtx_model_eval_or, native_or])
          · rfl
        | _ => rw [hE] at h'; simp [__smtx_model_eval_or] at h'
      rw [guardedAtEq_sound hty hw hE χ hχ]
      rfl
    · rw [hbχ]
      cases bχ <;> rfl
  | _ => rw [hF] at h'; simp [__smtx_model_eval_or] at h'

/-- The clauses of `closFailClauses` hold. -/
theorem closFailClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {r : TermSteps}
    (hEq : ∀ e ∈ r.equations, EqBody G P D S e)
    {Lc : List Equation} (hL : ∀ e ∈ Lc, LamClos D S Γ env e) :
    ∀ c ∈ closFailClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold closFailClauses at hc
  split at hc
  · simp at hc
  obtain ⟨t, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨φ, hφ, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨e, he, hφ⟩ := List.mem_filterMap.mp hφ
  refine guardedAt_sound hty hw ?_ c hc
  refine closFailClause_sound hO hty hS hP hE hA hw (failK_spec hO hty hS hP ?_ _) (hL e he) hφ
  intro p hp
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
  exact ⟨(hEq e' he').1, (hEq e' he').2.1, (hEq e' he').2.2.1⟩

theorem trivF_eval {M : SmtModel} : ∀ {t : SmtTerm}, trivF t = true →
    __smtx_model_eval M t = .Boolean false
  | .Boolean false, _ => by simp [__smtx_model_eval]
  | .or a b, h => by
    simp only [trivF, Bool.and_eq_true] at h
    simp [__smtx_model_eval, trivF_eval h.1, trivF_eval h.2, __smtx_model_eval_or, native_or]
  | .Boolean true, h => by simp [trivF] at h

/-- A clause of `closValClause` holds: where the body of the lambda has a value at the arguments,
it is the value of the application of its closure, which the dispatcher has in the model. -/
theorem closValClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} (hL : LamClos D S Γ env e) {t φ : SmtTerm}
    (h : closValClause D S call Γ e t = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨c, C, xs, s0, hps, hΓc, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, cv, hcv, hclo, hcveq⟩ := hL
  unfold closValClause at h
  simp only [hps] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  simp only [Bool.and_eq_true] at hnb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hhd, hparams⟩, hlen⟩, hargs⟩ := hc
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  generalize (smtArgs t).tail = us at *
  obtain ⟨ws, hws, hxs⟩ := args_valsV (D := D) hty hw hA.2 hE hvals hlen hargs
  have hmap : us.map (__smtx_model_eval M) = ws.map (trV D) := map_eq_of_forall₂ hws
  have hcM : __smtx_model_eval M (.UConst (nm c) (trT D C)) =
      trV D (.ClosureV (lamParams xs) (bodyOf e) env) := (hA.2 c C hΓc cv hcv).trans hcveq
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) env :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo (List.forall₂_map_right_iff.mpr hxs)
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hw hvs'
  rw [hps] at hwf' hcallsT
  have hsub : ∀ u, noBinder u = true →
      __smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) u) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) env :: ws).map (trV D)))) u := by
    intro u hu
    rw [eval_subst hσ M _ hu, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hmap]
  cases env with
  | Env tys vars =>
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hxs.length_eq.symm)
  have hEb := envTy_bounds hE hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hA.2 hpnd hΓc hcv hcveq.symm hxs hbs
  have htot : ∀ x T, (xs ++ Γ).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hA.1 m)) hV1 hft
  have heq : b' = false → __smtx_model_eval M (.eq
      (spine (smtHead t) (.UConst (nm c) (trT D C) :: us))
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
        (tr D S (xs ++ Γ) (bodyOf e)))) = SmtValue.Boolean true := by
    intro hbv
    obtain ⟨k, v, hk⟩ := hbf.mp hbv
    have hap : fapply G O P (max k 0 + 1) (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) ws =
        .Ok v := by
      rw [fapply_closure hbs (by omega)]
      exact (Inox.FMono.feval_mono_all (G := G) (O := O) (P := P) (n := k)
        (m := max k 0 + 1 - 1) (by omega) (bodyOf e) (.Env tys (append_env bs vars))).ok hk
    have hcA := (hA.1 (max k 0 + 1)).2.1 s0 hs0 happ _ ws v (by rw [hs0p]; exact hvs') hap
    simp only [List.map_cons] at hcA
    obtain ⟨hvT, hev⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP k) hbty _ v hEb hk
    have hrhs := hev _ hwf' (hcallsT k (hA.1 k)) hV1
    have hhd' : SmtTerm.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty =
        .UConst (nm s0.name) (s0.toDef D).ty := by
      rw [hs0n, toDef_ty_eq hs0p.symm hs0r.symm]
    rw [eval_eq_term, hsub _ hnb.2, hrhs, hhd, hhd', eval_spine _ _ _ rfl]
    simp only [List.map_cons]
    rw [hcM, hmap, hcA, eval_eq_trV hS.data hvT]
    simp [trV]
  split at h
  · cases h
    exact heq (by
      have := trivF_eval (M := setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars) :: ws).map (trV D)))) ‹_›
      rw [hb'] at this
      cases this; rfl)
  · cases h
    simp only [__smtx_model_eval]
    rw [hsub _ hnb.1, hb']
    cases b'
    · have := heq rfl
      rw [eval_eq_term] at this
      rw [this]
      rfl
    · obtain ⟨x, hx⟩ := eval_eq_isBool
        (__smtx_model_eval M (spine (smtHead t) (.UConst (nm c) (trT D C) :: us)))
        (__smtx_model_eval M (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us))
          (tr D S (xs ++ Γ) (bodyOf e))))
      rw [hx]
      rfl

/-- A value of a function type is a closure. -/
theorem closure_of_hasV {v : Value} {As : List Ty} {B : Ty} (h : HasV D v (.FunctionType As B)) :
    ∃ ps b e, v = .ClosureV ps b e := by
  cases v <;> simp [HasV] at h
  exact ⟨_, _, _, rfl⟩

/-- The clause that a captured function value comes before the lambda (`ordClause`) holds where
the calls and the variables agree, and the lambda is the closure of its body (`LamClos`): the
orders are a rank of the codes that decreases along captures (`OrdOk`). -/
theorem ordClause_sound (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {e : Equation}
    (hL : LamClos D S Γ env e) {o o' : Sig} (ho : o ∈ S) (ho' : o' ∈ S) {y : Id} {c : SmtTerm}
    (h : ordClause D Γ e o o' y = some c) : __smtx_model_eval M c = SmtValue.Boolean true := by
  obtain ⟨l, L, xs, s, hps, hΓl, -, -, -, -, -, -, -, -, -, -, hvars, cv, hcv, hcl, htr⟩ := hL
  unfold ordClause at h
  rw [hps] at h
  rcases hpo : o.params with _ | ⟨⟨pn, T⟩, _ | ⟨_, _⟩⟩ <;> rw [hpo] at h <;> try (cases h; done)
  rcases hpo' : o'.params with _ | ⟨⟨pn', T'⟩, _ | ⟨_, _⟩⟩ <;> rw [hpo'] at h <;> try (cases h; done)
  rcases hΓy : Γ.lookup y with _ | Y <;> rw [hΓy] at h
  · cases h
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i hc
  cases h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hoo, hoo'⟩, hTY⟩, hTL⟩, hY⟩, hLf⟩, hcap⟩ := hc
  have hTY := tyBeq_eq _ _ hTY
  have hTL := tyBeq_eq _ _ hTL
  subst hTY hTL
  -- the values of the captured variable and of the lambda
  obtain ⟨w, hw⟩ := hvars y _ hΓy
  have hwT := hE y _ hΓy w hw
  have hcvT := hE l _ hΓl cv hcv
  obtain ⟨As, B, rfl⟩ : ∃ As B, T = .FunctionType As B := by
    cases T <;> simp [isFnTyB] at hY; exact ⟨_, _, rfl⟩
  obtain ⟨As', B', rfl⟩ : ∃ As B, T' = .FunctionType As B := by
    cases T' <;> simp [isFnTyB] at hLf; exact ⟨_, _, rfl⟩
  obtain ⟨wp, wb, we, rfl⟩ := closure_of_hasV hwT
  obtain ⟨cp, cb, ce, rfl⟩ := closure_of_hasV hcvT
  -- the orders are the rank of the codes
  obtain ⟨rank, hrank⟩ := hP.ords
  obtain ⟨hdec, g, hg, hgv⟩ := hrank o ho hoo
  obtain ⟨-, g', hg', hgv'⟩ := hrank o' ho' hoo'
  have happ : ∀ (q : Sig) (gq : List Value → Result Value), q ∈ S → G q.name = some gq →
      (∀ v, gq [v] = .Ok (.IntV (rank (funCode v)))) → ∀ (v : Value) (pn : Id) (U : Ty),
      q.params = [(pn, U)] → HasV D v U →
      applyAll M (__smtx_model_eval M (.UConst (nm q.name) (q.toDef D).ty)) [trV D v] =
        .Numeral (rank (funCode v)) := by
    intro q gq hq hgq hgqv v pn U hqp hv
    have hcall := hA.1 1 |>.1 q hq [] [v] (.IntV (rank (funCode v)))
      (by rw [hqp]; exact .cons hv .nil)
      (by rw [fcall_graph hgq (by omega)]; exact hgqv v)
    simpa [trV] using hcall
  have hy := hA.2 y _ hΓy _ hw
  have hl := hA.2 l _ hΓl _ hcv
  have h1 := happ o g ho hg hgv _ _ _ hpo hwT
  have h2 := happ o' g' ho' hg' hgv' _ _ _ hpo' hcvT
  simp only [applyAll, __smtx_model_eval] at hy hl h1 h2 ⊢
  rw [hy, hl, h1, h2]
  -- the codes of the lambda and of its closure are the same
  have hcode : funCode (.ClosureV cp cb ce) = funCode (.ClosureV (lamParams xs) (bodyOf e) env) := by
    simpa [trV] using htr
  rw [hcode]
  -- the closure captures the value of `y`, which is a closure
  obtain ⟨tys, vars⟩ := env
  have hcapt : Captures (.ClosureV (lamParams xs) (bodyOf e) (.Env tys vars)) (.ClosureV wp wb we) := by
    simp only [capturesB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq] at hcap
    refine ⟨_, _, _, _, y, rfl, ?_, hcap.2, hw⟩
    rw [param_ids_lamParams]
    intro hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hcap.1 p hp rfl
  have hlt := hdec _ _ wp wb we hcapt (.refl _)
  simp [__smtx_model_eval_lt, native_zlt, hlt]

/-- `ordClause_sound` of each clause of `ordClauses`. -/
theorem ordClauses_sound (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M) {r : TermSteps}
    {Lc : List Equation} (hL : ∀ e ∈ Lc, LamClos D S Γ env e) :
    ∀ c ∈ ordClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold ordClauses at hc
  split at hc
  · simp at hc
  obtain ⟨φ, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · obtain ⟨o, ho, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨o', ho', hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨p, -, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
    exact ordClause_sound hP hE hA (hL e (List.mem_filter.mp he).1) (List.mem_filter.mp ho).1
      (List.mem_filter.mp ho').1 hc
  · cases hc

/-- The clauses of `closValClauses` hold. -/
theorem closValClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {r : TermSteps}
    (hEq : ∀ e ∈ r.equations, EqBody G P D S e)
    {Lc : List Equation} (hL : ∀ e ∈ Lc, LamClos D S Γ env e) :
    ∀ c ∈ closValClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold closValClauses at hc
  split at hc
  · simp at hc
  obtain ⟨t, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨φ, hφ, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨e, he, hφ⟩ := List.mem_filterMap.mp hφ
  refine guardedAt_sound hty hw ?_ c hc
  refine closValClause_sound hO hty hS hP hE hA hw (failK_spec hO hty hS hP ?_ _) (hL e he) hφ
  intro p hp
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
  exact ⟨(hEq e' he').1, (hEq e' he').2.1, (hEq e' he').2.2.1⟩

theorem eval_andT_bool {M : SmtModel} : ∀ ts : List SmtTerm,
    (∀ t ∈ ts, ∃ b, __smtx_model_eval M t = .Boolean b) →
    ∃ b, __smtx_model_eval M (andT ts) = .Boolean b ∧
      (b = true → ∀ t ∈ ts, __smtx_model_eval M t = .Boolean true)
  | [], _ => ⟨true, by simp [andT, __smtx_model_eval], by simp⟩
  | t :: ts, h => by
    obtain ⟨b1, hb1⟩ := h t List.mem_cons_self
    obtain ⟨b2, hb2, hall⟩ := eval_andT_bool ts fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨b1 && b2, ?_, ?_⟩
    · simp only [andT, __smtx_model_eval, hb1, hb2, __smtx_model_eval_and, native_and]
    · intro hb u hu
      simp only [Bool.and_eq_true] at hb
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [hb1, hb.1]
      · exact hall hb.2 u hu

/-- An atom of a body of a lambda has one value whatever the fuel, in the environment of the
application of a closure, of its type, of which its term is the value of Logos. -/
theorem lamAtom_val {G : Graph} {O : Oracle} {P : Program} {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vars : List Binding} (hE : EnvTy D Γ (.Env tys vars))
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars)) x = .Ok v)
    {M : SmtModel} (hV : VarsOk D Γ (.Env tys vars) M) {ps : List Id} {ws : List Value}
    {bs : List Binding} (hbs : bind_all ps ws = .Ok bs) {a : Expr} {t : SmtTerm} {A : Ty}
    (h : lamAtom D Γ ps a = some (t, A)) :
    ∃ v, (∀ n, feval G O P n (.Env tys (append_env bs vars)) a = .Ok v) ∧ HasV D v A ∧
      __smtx_model_eval M t = trV D v ∧ (A = .IntegerType ∨ A = .BooleanType) := by
  cases a <;> simp only [lamAtom, reduceCtorEq] at h
  case IntegerLiteral i =>
    cases h
    exact ⟨.IntV i, fun n => by rw [feval], trivial, by simp [__smtx_model_eval, trV], .inl rfl⟩
  case BooleanLiteral b =>
    cases h
    exact ⟨.BoolV b, fun n => by rw [feval], trivial, by simp [__smtx_model_eval, trV], .inr rfl⟩
  case Variable x =>
    split at h
    · cases h
    next hx =>
    split at h <;> cases h
    all_goals
      rename_i hΓ
      obtain ⟨v, hv⟩ := hvals x _ hΓ
      refine ⟨v, fun n => ?_, hE x _ hΓ v hv, hV x _ hΓ v hv, by simp⟩
      rw [feval]
      simp only [env_vars] at hv ⊢
      rw [Inox.SameUpTo.lookup_append_bind ps ws bs vars hbs x hx, hv]

/-- Values of the integers or the Booleans that are the same value of Logos are the same. -/
theorem eq_of_trV_intBool {v w : Value} {A : Ty} (hA : A = .IntegerType ∨ A = .BooleanType)
    (hv : HasV D v A) (hw : HasV D w A) (h : trV D v = trV D w) : v = w := by
  rcases hA with rfl | rfl
  · obtain ⟨i, rfl⟩ := hasV_int hv; obtain ⟨j, rfl⟩ := hasV_int hw
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h; rw [h]
  · obtain ⟨i, rfl⟩ := hasV_bool hv; obtain ⟨j, rfl⟩ := hasV_bool hw
    simp only [trV, Smtm.SmtValue.Boolean.injEq] at h; rw [h]

/-- The clauses of `lamPairAtoms` are equalities. -/
theorem lamPairAtoms_eq {Γ : List (Id × Ty)} {ps1 ps2 : List Id} {p : Expr × Expr}
    {l : List SmtTerm} (h : lamPairAtoms D Γ ps1 ps2 p = some l) :
    ∀ q ∈ l, ∃ a b, q = .eq a b := by
  unfold lamPairAtoms at h
  split at h
  · split at h
    · split at h
      · cases h; simp
      · split at h
        · cases h
        · cases h; simp
    · cases h
  · cases h

theorem lamPair_eq {Γ : List (Id × Ty)} {ps1 ps2 : List Id} {p : Expr × Expr}
    {l : List SmtTerm} (h : lamPair D Γ ps1 ps2 p = some l) :
    ∀ q ∈ l, ∃ a b, q = .eq a b := by
  unfold lamPair at h
  split at h
  · split at h
    · cases h; simp
    · exact lamPairAtoms_eq h
  · exact lamPairAtoms_eq h

/-- A pair of atoms of `lamPairAtoms` whose equalities hold has the same value in the
environments of the applications of the two closures to the same arguments. -/
theorem lamPairAtoms_agree {G : Graph} {O : Oracle} {P : Program} (hD : DataOk D)
    {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    (hE : EnvTy D Γ (.Env tys vars))
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars)) x = .Ok v)
    {M : SmtModel} (hV : VarsOk D Γ (.Env tys vars) M) {ps1 ps2 : List Id} {ws : List Value}
    {bs1 bs2 : List Binding} (hb1 : bind_all ps1 ws = .Ok bs1) (hb2 : bind_all ps2 ws = .Ok bs2)
    {p : Expr × Expr} {l : List SmtTerm} (h : lamPairAtoms D Γ ps1 ps2 p = some l)
    (hl : ∀ q ∈ l, __smtx_model_eval M q = .Boolean true) (n : Int) :
    feval G O P n (.Env tys (append_env bs1 vars)) p.1 =
      feval G O P n (.Env tys (append_env bs2 vars)) p.2 := by
  unfold lamPairAtoms at h
  split at h
  swap
  · cases h
  next ta A tb B h1 h2 =>
  split at h
  swap
  · cases h
  next hAB =>
  have hAB := simpleEq_eq hAB
  subst hAB
  obtain ⟨va, hfa, hva, hMa, hA⟩ := lamAtom_val (G := G) (O := O) (P := P) hE hvals hV hb1 h1
  obtain ⟨vb, hfb, hvb, hMb, -⟩ := lamAtom_val (G := G) (O := O) (P := P) hE hvals hV hb2 h2
  have hM : __smtx_model_eval M ta = __smtx_model_eval M tb := by
    split at h
    · next he => rw [he]
    · split at h
      · cases h
      · cases h
        have := hl _ List.mem_cons_self
        rw [eval_eq_term, hMa, hMb, eval_eq_trV hD hva] at this
        simp only [trV, Smtm.SmtValue.Boolean.injEq, decide_eq_true_eq] at this
        rw [hMa, hMb, this]
  rw [hMa, hMb] at hM
  rw [hfa n, hfb n, eq_of_trV_intBool hA hva hvb hM]

/-- A pair of leaves of `lamPair` whose equalities hold has the same value in the environments
of the applications of the two closures to the same arguments. -/
theorem lamPair_agree {G : Graph} {O : Oracle} {P : Program} (hD : DataOk D)
    {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    (hE : EnvTy D Γ (.Env tys vars))
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars (.Env tys vars)) x = .Ok v)
    {M : SmtModel} (hV : VarsOk D Γ (.Env tys vars) M) {ps1 ps2 : List Id} {ws : List Value}
    (hn1 : ps1.Nodup) (hn2 : ps2.Nodup)
    {bs1 bs2 : List Binding} (hb1 : bind_all ps1 ws = .Ok bs1) (hb2 : bind_all ps2 ws = .Ok bs2)
    {p : Expr × Expr} {l : List SmtTerm} (h : lamPair D Γ ps1 ps2 p = some l)
    (hl : ∀ q ∈ l, __smtx_model_eval M q = .Boolean true) (n : Int) :
    feval G O P n (.Env tys (append_env bs1 vars)) p.1 =
      feval G O P n (.Env tys (append_env bs2 vars)) p.2 := by
  unfold lamPair at h
  split at h
  · next x y =>
    split at h
    · next hxy =>
      rw [feval, feval]
      simp only [env_vars]
      exact Inox.SameUpTo.lookup_zip_bind ps1 ps2 ws bs1 bs2 vars vars hn1 hn2 hb1 hb2 x y hxy
    · exact lamPairAtoms_agree hD hE hvals hV hb1 hb2 h hl n
  · exact lamPairAtoms_agree hD hE hvals hV hb1 hb2 h hl n

/-- A clause of `lamEqClause` holds where the coding gives one integer to closures that have the
same results (`AppExt`): where the atoms at which the bodies part have the same values, the two
closures have the same results at each argument and fuel (`pairsE_feval`), and the variables of
the lambdas are these closures. -/
theorem lamEqClause_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    {e1 e2 : Equation} (hL1 : LamClos D S Γ env e1) (hL2 : LamClos D S Γ env e2)
    (hX : AppExts G O P D S) {φ : SmtTerm} (h : lamEqClause D Γ e1 e2 = some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨c1, C1, xs1, s1, hps1, hΓc1, hs1, happ1, -, hs1p, -, hpnd1, -, -, -, -,
    hvals, cv1, hcv1, hclo1, hcveq1⟩ := hL1
  obtain ⟨c2, C2, xs2, s2, hps2, hΓc2, -, -, -, -, -, hpnd2, -, -, -, -,
    -, cv2, hcv2, hclo2, hcveq2⟩ := hL2
  unfold lamEqClause at h
  simp only [hps1, hps2] at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨-, hC⟩, hxs⟩ := hc
  have hC := tyEqB_eq hC
  have hxs := tysEqB_eq hxs
  subst hC
  split at h
  swap
  · cases h
  next L hL =>
  split at h
  swap
  · cases h
  next hall =>
  cases h
  rw [hps1] at hpnd1
  rw [hps2] at hpnd2
  simp only [List.map_cons, List.nodup_cons] at hpnd1 hpnd2
  have hlen : (xs1.map Prod.fst).length = (xs2.map Prod.fst).length := by
    simpa using congrArg List.length hxs
  generalize heqs : (L.flatMap fun p =>
    (lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p).getD []).eraseDups = eqs
  have hmem : ∀ p ∈ L, ∃ l, lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p = some l ∧
      ∀ q ∈ l, q ∈ eqs := by
    intro p hp
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall p hp)
    refine ⟨l, hl, fun q hq => ?_⟩
    rw [← heqs, List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨p, hp, by rw [hl]; exact hq⟩
  cases env with
  | Env tys vars =>
  have hkey : (∀ q ∈ eqs, __smtx_model_eval M q = .Boolean true) →
      trV D (.ClosureV (lamParams xs1) (bodyOf e1) (.Env tys vars)) =
        trV D (.ClosureV (lamParams xs2) (bodyOf e2) (.Env tys vars)) := by
    intro hq
    have hhd : s1.params.head?.map Prod.snd = some C1 := by
      cases hp : s1.params with
      | nil => rw [hp, hps1] at hs1p; cases hs1p
      | cons q qs =>
        rw [hp, hps1] at hs1p
        simp only [List.map_cons, List.cons.injEq] at hs1p
        simp [hs1p.1]
    refine hX s1 hs1 happ1 C1 _ _ hhd hclo1 hclo2 fun n vs => ?_
    by_cases hn : n ≤ 0
    · rw [fapply, fapply, dif_pos hn, dif_pos hn]
    rcases Inox.Equivalent.bind_cases (xs1.map Prod.fst) vs with ⟨bs1, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
      rcases Inox.Equivalent.bind_cases (xs2.map Prod.fst) vs with ⟨bs2, hb2, hl2⟩ | ⟨hb2, hl2⟩
    · rw [fapply_closure hb1 hn, fapply_closure hb2 hn]
      refine Inox.SameUpTo.pairsE_feval 1000 _ _ L hL fun p hp => ?_
      obtain ⟨l, hl, hle⟩ := hmem p hp
      exact lamPair_agree hS.data hE hvals hA.2 hpnd1.2 hpnd2.2 hb1 hb2 hl
        (fun q hq' => hq q (hle q hq')) (n - 1)
    · omega
    · omega
    · rw [fapply, fapply, dif_neg hn, dif_neg hn, param_ids_lamParams, param_ids_lamParams,
        hb1, hb2]
  have hM1 : __smtx_model_eval M (.UConst (nm c1) (trT D C1)) =
      trV D (.ClosureV (lamParams xs1) (bodyOf e1) (.Env tys vars)) :=
    (hA.2 c1 C1 hΓc1 cv1 hcv1).trans hcveq1
  have hM2 : __smtx_model_eval M (.UConst (nm c2) (trT D C1)) =
      trV D (.ClosureV (lamParams xs2) (bodyOf e2) (.Env tys vars)) :=
    (hA.2 c2 C1 hΓc2 cv2 hcv2).trans hcveq2
  have hconcl : (∀ q ∈ eqs, __smtx_model_eval M q = .Boolean true) →
      __smtx_model_eval M (.eq (.UConst (nm c1) (trT D C1)) (.UConst (nm c2) (trT D C1))) =
        .Boolean true := by
    intro hq
    rw [eval_eq_term, hM1, hM2, hkey hq]
    exact Inox.Fresh.eval_eq_self _
  split
  · next he =>
    exact hconcl fun q hq => by simp [List.isEmpty_iff.mp he] at hq
  · have hb : ∀ t ∈ eqs, ∃ b, __smtx_model_eval M t = .Boolean b := by
      intro t ht
      rw [← heqs, List.mem_eraseDups] at ht
      obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨l, hl, -⟩ := hmem p hp
      rw [hl] at ht
      obtain ⟨a, b, rfl⟩ := lamPair_eq hl t ht
      rw [eval_eq_term]
      exact eval_eq_isBool _ _
    obtain ⟨b, hb, hball⟩ := eval_andT_bool eqs hb
    obtain ⟨c, hc⟩ := eval_eq_isBool (__smtx_model_eval M (.UConst (nm c1) (trT D C1)))
      (__smtx_model_eval M (.UConst (nm c2) (trT D C1)))
    show __smtx_model_eval_imp _ _ = _
    cases b
    · rw [hb, eval_eq_term, hc]
      rfl
    · rw [hb, hconcl (hball rfl)]
      rfl

/-- The clauses of `lamEqClauses` hold, where the coding gives one integer to closures that have
the same results (`AppExts`). -/
theorem lamEqClauses_sound (hS : SigOk D S) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel} (hA : Agrees G O P D S Γ env M)
    {Lc : List Equation} (hL : ∀ e ∈ Lc, LamClos D S Γ env e) {wit : Bool} {fs : List SmtTerm}
    (hX : lamEqClauses D Γ Lc wit fs ≠ [] → AppExts G O P D S) :
    ∀ c ∈ lamEqClauses D Γ Lc wit fs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  have hX := hX (List.ne_nil_of_mem hc)
  unfold lamEqClauses at hc
  split at hc
  swap
  · cases hc
  next hwit =>
  obtain ⟨e1, he1, hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  obtain ⟨e2, he2, hc⟩ := List.mem_filterMap.mp hc
  exact lamEqClause_sound hS hE hA (hL e1 he1) (hL e2 he2) hX hc

/-- A call that the body of a lambda reaches, at an application of its dispatcher that gives a
value, gives a value: the function value is the same value of Logos as the closure of the lambda,
so the closure has a result at the arguments (`AppSig`), the value of its body. -/
theorem called_of_reachesLam (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {e : Equation} (hL : LamClos D S Γ env e) {c t : SmtTerm}
    (hpar : Called G O P D S M t) (h : reachesLam D K c e t = true) : Called G O P D S M c := by
  obtain ⟨c0, C, xs, s0, hps, hΓc, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, cv, hcv, hclo, hcveq⟩ := hL
  unfold reachesLam at h
  cases hta : smtArgs t with
  | nil => simp [hps, hta] at h
  | cons u us =>
  simp only [hps, hta, hterm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hhd, hparams⟩, hfirst⟩, hr⟩ := h
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
  obtain ⟨s', hs'S, us', vs, hl, hus, hvs, n, v, hcall'⟩ := hpar
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  rw [hta] at hargs
  subst hargs
  rw [hhd] at hhead
  have hss : s0 = s' :=
    sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
  subst hss
  rcases sres_cases hP hs0 hcall' with ⟨hf, -⟩ | ⟨hA, w, ws, rfl, hca⟩
  · rw [happ] at hf; cases hf
  simp only [List.map_cons, List.cons.injEq] at hus
  have hvs0 := hvs
  replace hvs : List.Forall₂ (HasV D) (w :: ws) ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
  rw [hps] at hvs
  simp only [List.map_cons] at hvs
  cases hvs with
  | cons hwC hws =>
  have hcM : __smtx_model_eval M (.UConst (nm c0) (trT D C)) = trV D cv :=
    hM.vars c0 C hΓc cv hcv
  have hcvC : HasV D cv C := hE c0 C hΓc cv hcv
  have hwc : trV D w = trV D cv := by
    rcases hfirst with (hfirst | hfirst) | hfirst
    · rw [← hus.1, hfirst, hcM]
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hcvC] at this
      simp only [trV, SmtValue.Boolean.injEq, decide_eq_true_eq] at this
      exact this.symm
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hwC] at this
      simpa only [trV, SmtValue.Boolean.injEq, decide_eq_true_eq] using this
  obtain ⟨m, v0, hv0, -⟩ := hA.2.2.2.2.1 n w ws v (.ClosureV (lamParams xs) (bodyOf e) env) ws
    hvs0 (hs0p ▸ hps ▸ List.Forall₂.cons hclo hws)
    (by show trV D w :: ws.map (trV D) = _ :: ws.map (trV D); rw [hwc.trans hcveq]) hca
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs :=
    List.forall₂_map_right_iff.mp hws
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) env :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo hws
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs'
  rw [hps] at hwf' hcallsT
  have hT : Through D S (xs ++ Γ)
      (substSmt (bindParams e.params (.UConst (nm c0) (trT D C) :: us))) M
      (setConsts M (bindValues (ptys D ((c0, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) env :: ws).map (trV D)))) := by
    intro e' T' h'
    rw [eval_subst hσ M _ (noBinder_tr h'), bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hcveq, hus.2]
  cases env with
  | Env tys vars =>
  rw [fapply] at hv0
  split at hv0
  · cases hv0
  rw [param_ids_lamParams] at hv0
  split at hv0
  case h_2 => cases hv0
  case h_3 => cases hv0
  next bs hbs =>
  have hEb := envTy_bounds hE hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hM.vars hpnd hΓc hcv hcveq.symm hxs hbs
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0', hcall0⟩ :=
    called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP _) hbty _ _ hEb hv0 _ hwf'
      (hcallsT _ (hM.calls _)) hV1 M _ hM.wf hT K hK c hr
  refine ⟨s2, hs2, us0.map (substSmt (bindParams e.params (.UConst (nm c0) (trT D C) :: us))),
    vs0, ?_, ?_, hvs0', hcall0⟩
  · rw [substSmt_spine]
    congr 1
    simp only [substSmt, substConst]
    rw [List.find?_eq_none.mpr]
    intro b hb hbe
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have hm := mem_bindParams hb
    rw [hpe, hps] at hm
    simp only [ptys, List.mem_map] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have h1 : nm q.1 = b.1 := congrArg Prod.fst hqe
    exact hfr q (hps ▸ hq) s2 hs2 (nm_inj (h1.trans hbe.1))
  · rw [List.map_map]
    exact hus0

/-- An activation literal that guards a call, also through the bodies of the lambdas, implies
that the call gives a value. -/
theorem inv_guardsL (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {Lc : List Equation} (hL : ∀ e ∈ Lc, LamClos D S Γ env e)
    {ts : List SmtTerm} {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {d c : SmtTerm} (h : p.guardsL D Lc ts J d c = true) : Inv G O P D S M ((d, c) :: J) := by
  intro q hq hd
  rcases List.mem_cons.mp hq with rfl | hq
  · simp only [Paths.guardsL, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨x, hx, ⟨hxd, hne⟩, hall⟩ := h
    subst hxd
    obtain ⟨b, hb, hbv⟩ := hM.enab x hx (by intro h0; simp [h0] at hne) hd
    have hK := kSound_under hty hM.wf
      (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
        (lits_sound b true hbv)) hM.known)
    rcases hall b hb with h | ⟨e, he, t, _, hl, ht⟩
    · exact called_of_reachedBy hO hty hS hP hE hM hJ hK h
    · exact called_of_reachesLam hO hty hS hP hE hM hK (hL e he)
        (called_of_reachedBy hO hty hS hP hE hM hJ hK ht) hl
  · exact hJ q hq hd

/-- The guards of `guardedCallsL` imply that their calls give values. -/
theorem inv_callsL (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {r : TermSteps} {M : SmtModel}
    (hM : Ctx G O P D S Γ env (pathsOf r) M) {Lc : List Equation}
    (hL : ∀ e ∈ Lc, LamClos D S Γ env e) : Inv G O P D S M (guardedCallsL r D Lc) := by
  have h0 : Inv G O P D S M (guardedCalls r) := inv_calls hO hty hS hP hE hM _
  unfold guardedCallsL
  split
  · exact h0
  have : ∀ (ts : List SmtTerm) (cands J : List (SmtTerm × SmtTerm)), Inv G O P D S M J →
      Inv G O P D S M ((pathsOf r).callsL D Lc ts J cands) := by
    intro ts cands
    induction cands with
    | nil => exact fun _ h => h
    | cons q cands ih =>
      intro J hJ
      simp only [Paths.callsL, List.foldl_cons]
      split
      · next hg =>
        simp only [Bool.and_eq_true] at hg
        exact ih _ (inv_guardsL hO hty hS hP hE hM hL hJ hg.2)
      · exact ih _ hJ
  exact this _ _ _ h0

/-- A clause of `closHoldClause` holds: where its guard is true, the application that evaluation
goes through has a value, the function value is the same value of Logos as the closure of the
lambda, so the closure has a result at the arguments (`AppSig`), the value of its body, whose
failure term is false there. -/
theorem closHoldClause_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {p : Paths}
    {M : SmtModel} (hM : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call)
    {e : Equation} (hL : LamClos D S Γ env e) {g t φ : SmtTerm}
    (h : closHoldClause D S call Γ (reachedBy p.eqs p.base J (p.under g)) (p.under g) g e t =
      some φ) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  obtain ⟨c, C, xs, s0, hps, hΓc, hs0, happ, hs0n, hs0p, hs0r, hpnd, hfr, hbty, hpe, hterm,
    hvals, cv, hcv, hclo, hcveq⟩ := hL
  unfold closHoldClause at h
  cases hta : smtArgs t with
  | nil => simp [hps, hta] at h
  | cons u us =>
  simp only [hps, hta] at h
  split at h
  swap
  · cases h
  next hc =>
  split at h
  swap
  · cases h
  next ft hft =>
  split at h
  swap
  · cases h
  next hnb =>
  cases h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc hnb
  obtain ⟨⟨⟨hg, hhd⟩, hparams⟩, hfirst⟩ := hc
  obtain ⟨⟨⟨hnbf, -⟩, hftT⟩, hreach⟩ := hnb
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hM.wf hparams
  obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
  obtain ⟨bf, hbf⟩ := eval_bool hty hM.wf hftT
  have hred := eval_red hty hM.wf (K := []) (fun _ hp => by cases hp)
    (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft)
  show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (.not _)) = _
  cases bg
  · simp only [__smtx_model_eval, hbg, hred, hbf]
    cases bf <;> rfl
  have hK := kSound_under hty hM.wf
    (kSound_append (kSound_closeK hM.close (p.defs.length + p.ones.length)
      (lits_sound g true hbg)) hM.known)
  obtain ⟨s', hs'S, us', vs, hl, hus, hvs, n, v, hcall'⟩ :=
    called_of_reachedBy hO hty hS hP hE hM hJ hK hreach
  have hhead := congrArg smtHead hl
  have hargs := congrArg smtArgs hl
  simp only [smtHead_spine, smtArgs_spine, smtHead, smtArgs, List.nil_append] at hhead hargs
  rw [hta] at hargs
  subst hargs
  rw [hhd] at hhead
  have hss : s0 = s' :=
    sig_eq_of_name hS.nodup hs0 hs'S (hs0n.trans (nm_inj (uconst_inj hhead)))
  subst hss
  rcases sres_cases hP hs0 hcall' with ⟨hf, -⟩ | ⟨hA, w, ws, rfl, hca⟩
  · rw [happ] at hf; cases hf
  simp only [List.map_cons, List.cons.injEq] at hus
  have hvs0 := hvs
  replace hvs : List.Forall₂ (HasV D) (w :: ws) ((sigOf e).params.map Prod.snd) := hs0p ▸ hvs
  rw [hps] at hvs
  simp only [List.map_cons] at hvs
  cases hvs with
  | cons hwC hws =>
  have hcM : __smtx_model_eval M (.UConst (nm c) (trT D C)) = trV D cv := hM.vars c C hΓc cv hcv
  have hcvC : HasV D cv C := hE c C hΓc cv hcv
  have hwc : trV D w = trV D cv := by
    rcases hfirst with (hfirst | hfirst) | hfirst
    · rw [← hus.1, hfirst, hcM]
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hcvC] at this
      simp only [trV, SmtValue.Boolean.injEq, decide_eq_true_eq] at this
      exact this.symm
    · have := hK _ (known_mem hfirst)
      rw [eval_eq_term, hcM, hus.1, eval_eq_trV hS.data hwC] at this
      simpa only [trV, SmtValue.Boolean.injEq, decide_eq_true_eq] using this
  obtain ⟨m, v0, hv0, -⟩ := hA.2.2.2.2.1 n w ws v (.ClosureV (lamParams xs) (bodyOf e) env) ws
    hvs0 (hs0p ▸ hps ▸ List.Forall₂.cons hclo hws)
    (by show trV D w :: ws.map (trV D) = _ :: ws.map (trV D); rw [hwc.trans hcveq]) hca
  have hxs : List.Forall₂ (fun u p => HasV D u p.2) ws xs :=
    List.forall₂_map_right_iff.mp hws
  have hvs' : List.Forall₂ (HasV D) (.ClosureV (lamParams xs) (bodyOf e) env :: ws)
      ((sigOf e).params.map Prod.snd) := by
    rw [hps]
    exact .cons hclo hws
  obtain ⟨hwf', hcallsT, -⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hM.wf hvs'
  rw [hps] at hwf' hcallsT
  have hsub : __smtx_model_eval M
      (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ((c, C) :: xs))
        ((Value.ClosureV (lamParams xs) (bodyOf e) env :: ws).map (trV D)))) ft := by
    rw [eval_subst hσ M _ hnbf, bindingValues_bindParams, hpe, hps]
    simp only [List.map_cons]
    rw [hcM, hcveq, hus.2]
  cases env with
  | Env tys vars =>
  rw [fapply] at hv0
  split at hv0
  · cases hv0
  rw [param_ids_lamParams] at hv0
  split at hv0
  case h_2 => cases hv0
  case h_3 => cases hv0
  next bs hbs =>
  have hEb := envTy_bounds hE hxs hbs
  rw [hps] at hpnd
  simp only [List.map_cons, List.nodup_cons] at hpnd
  have hV1 := varsOk_closure hM.vars hpnd hΓc hcv hcveq.symm hxs hbs
  have htot : ∀ x T, (xs ++ Γ).lookup x = some T →
      ∃ v, lookup_var (env_vars (.Env tys (append_env bs vars))) x = .Ok v := by
    intro x T hx
    simp only [env_vars]
    rcases bound_cases hxs x with ⟨T', u', h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u', lookup_bind_found vars hbs h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hbs h2]
      exact hvals x T hx
  obtain ⟨b', hb', hbf'⟩ := failT_spec hO hty hS hP hcall hbty hEb htot hwf'
    (fun m => hcallsT m (hM.calls m)) hV1 hft
  have hb'f : b' = false := hbf'.mpr ⟨_, _, hv0⟩
  subst hb'f
  simp only [__smtx_model_eval, hbg, hred]
  rw [hsub, hb']
  rfl

/-- The clauses of `closHoldClauses` hold. -/
theorem closHoldClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {r : TermSteps}
    {M : SmtModel} (hM : Ctx G O P D S Γ env (pathsOf r) M)
    (hJ : Inv G O P D S M (guardedCalls r))
    (hEq : ∀ e ∈ r.equations, EqBody G P D S e)
    {Lc : List Equation} (hL : ∀ e ∈ Lc, LamClos D S Γ env e) :
    ∀ c ∈ closHoldClauses r D S Γ Lc, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold closHoldClauses at hc
  split at hc
  · simp at hc
  have key : ∀ g, ∀ c ∈ (((((pathsOf r).defs.map Prod.snd ++
      (r.facts.map __eo_to_smt).flatMap appTerms ++
      (r.base.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups).flatMap
      fun t => Lc.filterMap
        (closHoldClause D S
          (failK D S (r.equations.map fun e => (sigOf e, bodyOf e)) (r.equations.length + 1)) Γ
          (reachedBy (pathsOf r).eqs (pathsOf r).base (guardedCalls r) ((pathsOf r).under g))
          ((pathsOf r).under g) g · t)),
      __smtx_model_eval M c = SmtValue.Boolean true := by
    intro g c hc
    obtain ⟨t, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨e, he, hφ⟩ := List.mem_filterMap.mp hc
    refine closHoldClause_sound hO hty hS hP hE hM hJ (failK_spec hO hty hS hP ?_ _) (hL e he) hφ
    intro p hp
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hp
    exact ⟨(hEq e' he').1, (hEq e' he').2.1, (hEq e' he').2.2.1⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact key _ c hc
  · obtain ⟨g, _, hc⟩ := List.mem_flatMap.mp hc
    exact key g c (List.mem_filter.mp hc).1

/-- The clauses about the applications of lambdas hold. -/
theorem lamClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hE : EnvTy D Γ env) {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hw : model_wf M) {Ls : List Equation}
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e) {r : TermSteps}
    (hEq : ∀ e ∈ r.equations, EqBody G P D S e)
    (hF : Ls ≠ [] → FailOk G O P D S Γ env Ls (failFnsOf r D S Γ))
    (hW : Ls ≠ [] → WitOk G O P D env (witsOf r D S Γ)) :
    ∀ c ∈ lamClauses r D S Γ Ls, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold lamClauses at hc
  split at hc
  · simp at hc
  next hne =>
  have hne' : Ls ≠ [] := fun h => hne (by simp [h])
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hc
    exact callClause_sound hO hty hS hA hw hEq ht
  rcases List.mem_append.mp hc with hc | hc
  swap
  · obtain ⟨w, hw', hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨lv, hlv, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw'
    have hs := witOf_spec hφ
    obtain ⟨ca, cb, cs, -, -, -, -, hca, hcb, hcs, -⟩ := hW hne' w hw'
    have hFl : SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty ∈ failFnsOf r D S Γ :=
      List.mem_map.mpr ⟨w, hw', rfl⟩
    have hlv' : Γ.lookup lv.1 = some lv.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlv
      rcases hlv with rfl | rfl
      · exact hs.a
      · exact hs.b
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
      exact failClause_sound hO hS hE hA hEq (hF hne') hs hFl hcs hlv' he hc
    · obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp hc
      exact lamFailClause_sound hO hty hS hP hE hA hw hL (hF hne') hs hFl hcs hlv' he hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨st, _, hc⟩ := List.mem_filterMap.mp hc
      cases st <;> simp only [reduceCtorEq] at hc
      rename_i rhs
      split at hc
      · next hnf =>
        cases hc
        exact noFail_sound hty hE hA hw hL (hF hne') hnf
      · cases hc
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hc
      obtain ⟨φ, _, hφ⟩ := List.mem_filterMap.mp hw'
      exact (witClause_sound hS hE hA (witOf_spec hφ) (hW hne' w hw')).1
  · obtain ⟨⟨w, fa, fb⟩, hw', rfl⟩ := List.mem_map.mp hc
    obtain ⟨φ, hφm, hφ⟩ := List.mem_filterMap.mp hw'
    split at hφ
    · split at hφ
      · next ht =>
        obtain ⟨w', hw'', hww⟩ := Option.map_eq_some_iff.mp hφ
        cases hww
        have hmem : w ∈ witsOf r D S Γ := List.mem_filterMap.mpr ⟨_, hφm, hw''⟩
        obtain ⟨xa, hxa⟩ := eval_bool hty hw ht.1
        obtain ⟨xb, hxb⟩ := eval_bool hty hw ht.2
        exact (witClause_sound hS hE hA (witOf_spec hw'') (hW hne' w hmem)).2 fa fb xa xb hxa hxb
      · cases hφ
    · cases hφ

/-- A fact that `reachedCovered0` accepts holds in the models that the check is about. -/
theorem holds_reachedCovered0 (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) 
    {Rr : List ResultRef} {Ra : List AppRef} {Ls : List Equation} 
    (hNA : (Rr ≠ [] ∨ Ra ≠ [] ∨ Ls ≠ []) → NoApp S) {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {r : TermSteps}
    (hbase : ∀ t ∈ r.base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hDr : D = dataOf r) (hSr : S = sigsR r) (hE : ∀ e ∈ r.equations, EqBody G P D S e)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hqs : ∀ q ∈ queryOf r.tuples (appIds r) r.query, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {t : Term}
    (hRr : RrOk G O P D S Rr) {typed : Bool}
    (hTy : typed = true → ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true)
    (hRa : RaOk G O P D S env Ra)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e)
    {Lc : List Equation} (hLc : ∀ e ∈ Lc, LamClos D S Γ env e)
    (h : reachedCovered0T r R Rr typed Ra Ls Lc t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => Agrees G O P D S Γ env M ∧ ∀ st ∈ r.fresh, st.Only M) assums t := by
  subst hDr
  intro M ⟨hA, honly⟩ hsat
  have hM := ctx_of hty hA honly hsub hsat hbase
    (fun e he => ⟨sigOf e, (hE e he).1, bodyOf e, (hE e he).2⟩)
  have hJ := inv_callsL hO hty hS hP hEnv hM hLc
  have hok : ∀ φ, (guardedEq r.equations (guardedCallsL r (dataOf r) Lc) φ ||
      (pathsOf r).assumed (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ ||
      (pathsOf r).assumedQuery (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) R.isEmpty φ ||
      (pathsOf r).refined (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) Rr φ ||
      (pathsOf r).refinedA (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardedCallsL r (dataOf r) Lc) Ra φ ||
      (pathsOf r).lamEq (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (guardedCallsL r (dataOf r) Lc) Ls φ ||
      R.isEmpty && (pathsOf r).bodyInst (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ ||
      (pathsOf r).lamClos (guardedCallsL r (dataOf r) Lc) Lc φ ||
      (pathsOf r).unreach (dataOf r) (sigsR r) (guardedCallsL r (dataOf r) Lc) φ)
        = true → __smtx_model_eval M φ = SmtValue.Boolean true := by
    intro φ hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hSr
      exact unreach_sound hO hty hS hP hEnv hM hJ hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hΓr hSr
      exact lamClos_sound hO hty hS hP hEnv hM hJ hLc hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hφ
      exact bodyInst_sound hO hty hS hP (progPlain_programWithR_nil hpw hφ.1) hM hE hJ
        (hSr ▸ hφ.2)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hΓr
      exact lamEq_sound hO hty hS hP (fun h => hNA (.inr (.inr h))) hEnv hM hJ hL hφ
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · subst hΓr
      exact refinedA_sound hO hty hS hP (fun h => hNA (.inr (.inl h))) hEnv hM hJ hRa (hSr ▸ hφ)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    swap
    · exact refined_sound hO hty hS hP (fun h => hNA (.inl h)) hEnv hM hJ hRr (hSr ▸ hφ)
    rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
    · rcases Bool.or_eq_true_iff.mp hφ with hφ | hφ
      · exact guardedEq_sound hO hty hS hP hM hJ hφ
      · exact assumed_sound hO hty hS hP hM hE hJ (hSr ▸ hφ)
    · subst hSr hΓr
      exact assumedQuery_sound hO hty hS hP hpw hEnv hM hqs hφ
  simp only [reachedCovered0T, Bool.or_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at h
  rcases h with (((h | h) | h) | h) | h
  · exact holds_covered hty (r := { r with equations := [] }) h hsub M
      (fun e he => by cases he) hsat
  · exact hok _ (by simpa using h)
  · simp only [List.mem_map, List.mem_filter] at h
    obtain ⟨q, ⟨hmem, hg⟩, rfl⟩ := h
    rw [eval_of_substituted hty hsub hsat hmem]
    exact hok _ (by simpa using hg)
  · subst hSr hΓr
    exact instQuery_sound hO hty hS hP hpw hEnv hM hqs hTy h
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨q, ⟨hmem, he, hi⟩, rfl⟩ := h
    have hs := eval_of_substituted hty hsub hsat (substitutedE_sub hmem)
    simp only at hs
    rw [hs, ← he]
    subst hSr hΓr
    exact instQuery_sound hO hty hS hP hpw hEnv hM hqs hTy hi

/-- The disjunction of the testers of the constructors `is` of a term whose value is the
constructor of index `i` is whether `i` is one of them. -/
theorem eval_exhaustOr {M : SmtModel} {s : native_String} {dd : SmtDatatypeDecl} {x : SmtTerm}
    {i : Nat} (hx : __smtx_apply_head_value (__smtx_model_eval M x) = .DtCons s dd i) :
    ∀ is : List Nat, __smtx_model_eval M (exhaustOr s dd x is) = .Boolean (decide (i ∈ is))
  | [] => by simp [exhaustOr, __smtx_model_eval]
  | j :: is => by
    have hr := eval_exhaustOr hx is
    simp only [exhaustOr, __smtx_model_eval] at hr ⊢
    rw [hr]
    simp only [__smtx_model_eval_dt_tester, hx, native_veq, __smtx_model_eval_or, native_or,
      SmtValue.DtCons.injEq, true_and, List.mem_cons, SmtValue.Boolean.injEq]
    by_cases h : i = j <;> simp [h]

/-- The exhaustion clauses hold. -/
theorem eval_exhaustClauses (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {D : List Data}
    (hD : DataOk D) (ts : List SmtTerm) :
    ∀ c ∈ exhaustClauses D ts, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨⟨s, dd, x⟩, _, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  · next d hfd =>
    split at hc
    · next hx =>
      cases hc
      have hp := List.find?_some hfd
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hd := List.mem_of_find?_eq_some hfd
      have hv := (hty.1 M x hwf (by rw [hx]; simp)).1
      rw [hx] at hv
      obtain ⟨s', dd', i, as, Vs, hw, hc, _⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) (__smtx_model_eval M x) [] hv
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd') dd') i with
      | none =>
        rw [hcf] at hc
        exact absurd hc.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
        rw [ctorFields_data hD hd] at hcf
        have hi : i < d.ctors.length := by
          cases hci : d.ctors[i]? with
          | none => rw [hci] at hcf; cases hcf
          | some _ => exact (List.getElem?_eq_some_iff.mp hci).1
        have hx' : __smtx_apply_head_value (__smtx_model_eval M x) =
            .DtCons (nm d.name) d.decl i := by
          rw [hw, head_applyVs]; rfl
        rw [eval_exhaustOr hx']
        simpa using hi
    · cases hc
  · cases hc

/-- Putting definitions that hold in place, `n` times, keeps the value of a term. -/
theorem eval_substN {M : SmtModel} {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2) :
    ∀ (n : Nat) (t : SmtTerm), substNB σ n t = true →
      __smtx_model_eval M (substN σ n t) = __smtx_model_eval M t
  | 0, _, _ => rfl
  | n + 1, t, h => by
    simp only [substNB, Bool.and_eq_true] at h
    have hself : setConsts M (bindingValues M σ) = M := by
      apply setConsts_self
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact (hσ e' he').2
    have h1 := eval_subst (fun e he => (hσ e he).1) M _ h.1
    rw [hself] at h1
    simp only [substN]
    rw [eval_substN hσ n _ h.2, h1]

/-- What `guardedSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem guardedSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : Term}
    (h : guardedSubst r.fresh C K t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold guardedSubst at h
  split at h
  · next g φ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, hg⟩, hφ⟩, hnb⟩, hent⟩ := h
    have he := entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
    obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hg
    obtain ⟨bφ, hbφ⟩ := eval_bool hty hsat.1 hφ
    show __smtx_model_eval M (__eo_to_smt (mkImp g φ)) = _
    rw [eo_to_smt_mkImp]
    cases bg
    · simp only [__smtx_model_eval, hbg, hbφ]
      cases bφ <;> rfl
    · have hσ : ∀ e ∈ guardedBindings r.fresh g, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
          M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
        intro e he'
        obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c g' u
        split at hb
        · next hgg =>
          have hgg : g' = g := beq_iff_eq.mp hgg
          subst hgg
          have hcl := hsat.2 _ (hsub (clause_mem_extend
            (t := Extend.mkImp g' (Extend.mkEq c u)) hst (List.mem_singleton.mpr rfl)))
          rw [eo_to_smt_mkImp] at hcl
          simp only [__smtx_model_eval, hbg] at hcl
          rcases imp_true hcl with h' | h'
          · cases h'
          · exact defBinding_sound hty hsat.1 hb (by rw [eo_to_smt_mkEq]; exact h')
        · cases hb
      have hs := eval_substN hσ _ _ hnb
      simp only [__smtx_model_eval, hbg, hs, hbφ] at he ⊢
      exact he
  · cases h

/-- What `plainSubst` accepts holds where the clauses of the steps and `C` do. -/
theorem plainSubst_sound (hty : LogosTyping) {r : TermSteps} {M : SmtModel}
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {t : Term}
    (h : plainSubst r.fresh C K t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [plainSubst, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, _⟩, hnb⟩, hent⟩ := h
  have he := entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK hent
  have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
      M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
    intro e he'
    obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
    cases st <;> simp only [reduceCtorEq] at hb
    rename_i c u
    exact defBinding_sound hty hsat.1 hb
      (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c u) hst (List.mem_singleton.mpr rfl))))
  rw [← eval_substN hσ _ _ hnb]
  exact he

/-- The typing of the result of an application that `typedApp` accepts holds where the clauses
of the steps and the refinements `refs` do, and the constants of the steps hold only as their
steps say. -/
theorem typedApp_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, st.Only M) {refs : List SmtTerm}
    (hR : ∀ c ∈ refs, __smtx_model_eval M c = SmtValue.Boolean true) {res : SmtTerm}
    (h : typedApp fresh refs res = true) :
    __smtx_model_eval M res = SmtValue.Boolean true := by
  obtain ⟨st, hst, h⟩ := List.any_eq_true.mp h
  cases st <;> simp only [reduceCtorEq] at h
  rename_i c tb u
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hres⟩, htb⟩, hnb, hψ⟩ := h
  obtain ⟨bg, hbg⟩ := eval_bool hty hwf htb
  cases bg
  · rw [← hc]
    exact hO _ hst (by rw [hc]; exact hres) hbg
  · have hσ : ∀ e ∈ guardedBindings fresh tb ++ plainBindings fresh,
        (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
        M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
      intro e he'
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨st, hst', hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c' g' u'
        split at hb
        · next hgg =>
          have hgg : g' = tb := beq_iff_eq.mp hgg
          subst hgg
          have hcl' := hcl _ hst' (Extend.mkImp g' (Extend.mkEq c' u'))
            (List.mem_singleton.mpr rfl)
          rw [eo_to_smt_mkImp] at hcl'
          simp only [__smtx_model_eval, hbg] at hcl'
          rcases imp_true hcl' with h' | h'
          · cases h'
          · exact defBinding_sound hty hwf hb (by rw [eo_to_smt_mkEq]; exact h')
        · cases hb
      · obtain ⟨st, hst', hb⟩ := List.mem_filterMap.mp he'
        cases st <;> simp only [reduceCtorEq] at hb
        rename_i c' u'
        exact defBinding_sound hty hwf hb
          (hcl _ hst' (Extend.mkEq c' u') (List.mem_singleton.mpr rfl))
    rw [← eval_substN hσ _ _ hnb]
    obtain ⟨ψ, hψm, hψ⟩ := List.any_eq_true.mp hψ
    have hψt := hR ψ hψm
    split at hψ
    · next g δ φ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hψ
      obtain ⟨⟨hg, hnb'⟩, he⟩ := hψ
      rw [he, eval_substN hσ _ _ hnb']
      subst hg
      simp only [__smtx_model_eval, hbg] at hψt
      rcases imp_true hψt with h' | h'
      · cases h'
      · simpa only [__smtx_model_eval, __smtx_model_eval_imp] using h'
    · next g φ _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hψ
      obtain ⟨⟨hg, hnb'⟩, he⟩ := hψ
      rw [he, eval_substN hσ _ _ hnb']
      subst hg
      simp only [__smtx_model_eval, hbg] at hψt
      rcases imp_true hψt with h' | h'
      · cases h'
      · exact h'
    · cases hψ

/-- What `typedChain` accepts holds where the clauses of the steps, the definitions `defs`, the
literals `K` and the refinements `refs` do. -/
theorem typedChain_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, st.Only M) {defs : List (SmtTerm × SmtTerm)}
    (hD : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {refs : List SmtTerm}
    (hR : ∀ c ∈ refs, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ (n : Nat) (t : SmtTerm), typedChain fresh defs K refs n t = true →
      __smtx_model_eval M t = SmtValue.Boolean true
  | 0, _, h => by simp [typedChain] at h
  | n + 1, t, h => by
    have ih := typedChain_sound hty hwf hcl hO hD hK hR n
    unfold typedChain at h
    split at h
    · next x y =>
      simp only [Bool.and_eq_true] at h
      simp only [__smtx_model_eval, ih x h.1, ih y h.2]
      rfl
    · next a c =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨ba, hba⟩ := eval_bool hty hwf h.1
      have hc : __smtx_model_eval M c = SmtValue.Boolean true := by
        rcases h.2 with h' | h'
        · exact typedApp_sound hty hwf hcl hO hR h'
        · exact ih c h'
      simp only [__smtx_model_eval, hba, hc]
      cases ba <;> rfl
    · simp [__smtx_model_eval]
    · next c _ _ _ =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
      rcases h with (h | h) | ⟨d, hd, hdc, h⟩
      · exact hK _ (known_mem h)
      · exact typedApp_sound hty hwf hcl hO hR h
      · subst hdc
        exact Inox.eval_eq_bool (hD d hd) (ih _ h)

/-- The typing of a variable of function values that `typedFn` accepts holds. -/
theorem typedFn_sound (hty : LogosTyping) {fresh : List Step} {M : SmtModel}
    (hwf : model_wf M)
    (hcl : ∀ st ∈ fresh, ∀ t ∈ st.clauses,
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true)
    (hO : ∀ st ∈ fresh, st.Only M) {defs : List (SmtTerm × SmtTerm)}
    (hD : ∀ d ∈ defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {refs : List SmtTerm}
    (hR : ∀ c ∈ refs, __smtx_model_eval M c = SmtValue.Boolean true) {t : Term}
    (h : typedFn fresh defs K refs t = true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  unfold typedFn at h
  split at h
  · next s tp =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hs, htp⟩, st, hst, h⟩ := h
    cases st <;> simp only [reduceCtorEq] at h
    rename_i c g rhs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hc, hg⟩, hch⟩ := h
    subst hc hg
    obtain ⟨bs, hbs⟩ := eval_bool hty hwf hs
    obtain ⟨bt, hbt⟩ := eval_bool hty hwf htp
    show __smtx_model_eval M (__eo_to_smt (mkImp g c)) = _
    rw [eo_to_smt_mkImp]
    cases bs
    · simp only [__smtx_model_eval, hbs, hbt]
      cases bt <;> rfl
    · have hcl' := hcl _ hst (Extend.mkImp g (Extend.mkEq c rhs)) (List.mem_singleton.mpr rfl)
      rw [eo_to_smt_mkImp, eo_to_smt_mkEq] at hcl'
      simp only [__smtx_model_eval, hbs] at hcl'
      rcases imp_true hcl' with h' | h'
      · cases h'
      · have hr := typedChain_sound hty hwf hcl hO hD hK hR _ _ hch
        have hc := Inox.eval_eq_bool (x := __eo_to_smt c) (y := __eo_to_smt rhs)
          (by simpa only [__smtx_model_eval] using h') hr
        simp only [__smtx_model_eval, hbs, hc]
        rfl
  · cases h

/-- The clauses of `fieldClauses` hold in the models where the variables of the query have their
values, of their types in the program with the refinements. -/
theorem fieldClauses_sound {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {r : TermSteps}
    (hD : DataOk (dataOf r)) {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {P : Program} (hpw : P = programWithR (dataOf r) R eqs extra fe) {typed : Bool} {env : Env}
    {M : SmtModel} (hwf : model_wf M)
    (hE : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hTy : typed = true → ∀ x A, simpleTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A → ∃ w,
        lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true)
    {c : SmtTerm} (hc : c ∈ fieldClauses r R typed) : __smtx_model_eval M c = .Boolean true := by
  subst hpw
  unfold fieldClauses at hc
  split at hc
  · next ht =>
    simp only [Bool.and_eq_true] at ht
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp hc
      exact fieldRefClause_sound hO hty hD hwf hE hV (hTy ht.1) hu
    · exact eval_exhaustClauses hty hwf hD _ c hc
  · cases hc

/-- A fact that `reachedCovered` accepts holds in the models that the check is about. -/
theorem holds_reachedCovered (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) 
    {Rr : List ResultRef} {Ra : List AppRef} {Ls : List Equation} 
    (hNA : (Rr ≠ [] ∨ Ra ≠ [] ∨ Ls ≠ []) → NoApp S) {R : List Refinement} {eqs : List Equation} {extra : List FunDef}
    (hpw : P = programWithR D R eqs extra fe) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {r : TermSteps}
    (hbase : ∀ t ∈ r.base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hDr : D = dataOf r) (hSr : S = sigsR r) (hE : ∀ e ∈ r.equations, EqBody G P D S e)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hqs : ∀ q ∈ queryOf r.tuples (appIds r) r.query, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {t : Term}
    (hRr : RrOk G O P D S Rr) {typed : Bool}
    (hTy : typed = true → ∀ x A, simpleTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.has_type P env w A = true)
    (hRa : RaOk G O P D S env Ra)
    (hL : ∀ e ∈ Ls, LamBody G O P D S Γ env e)
    (hF : Ls ≠ [] → FailOk G O P D S Γ env Ls (failFnsOf r D S Γ))
    (hW : Ls ≠ [] → WitOk G O P D env (witsOf r D S Γ))
    {Lc : List Equation} (hLc : ∀ e ∈ Lc, LamClos D S Γ env e) {wit : Bool}
    (hWv : wit = true → WitsV G O P D S Γ env r)
    (hXv : lamEqClauses D Γ Lc wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O P D S)
    (h : reachedCoveredT r R Rr typed Ra Ls Lc wit t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (fun M => Agrees G O P D S Γ env M ∧ ∀ st ∈ r.fresh, st.Only M) assums t := by
  intro M hG hsat
  simp only [reachedCoveredT, Bool.or_eq_true] at h
  rcases h with h | h
  · exact holds_reachedCovered0 hO hty hS hP hNA hpw hEnv hbase hDr hSr hE hΓr hqs hRr hTy hRa hL hLc h
      hsub M hG hsat
  · have hC : ∀ c ∈ (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter
        (reachedCovered0T r R Rr typed Ra Ls Lc)).map __eo_to_smt ++ guardedTrue r ++
        exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
        lamClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ls ++
        closFailClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc wit
      (r.facts.map __eo_to_smt) ++
        closHoldClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        closCallClauses r (dataOf r) Lc ++
        ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
        valueClauses r ++
        witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) wit ++
        (substClauses r (reachedCovered0T r R Rr typed Ra Ls Lc) ++
          (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra ++
            fieldClauses r R typed)),
        __smtx_model_eval M c = SmtValue.Boolean true := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · rcases List.mem_append.mp hc with hc | hc
        · simp only [substClauses, List.mem_map, List.mem_filter, Bool.or_eq_true,
            Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
          obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hc
          rw [← eval_of_substituted hty hsub hsat hq]
          rcases hq' with hq' | hq'
          · exact hsat.2 _ (hsub hq')
          · exact holds_reachedCovered0 hO hty hS hP hNA hpw hEnv hbase hDr hSr hE hΓr hqs hRr hTy
              hRa hL hLc hq' hsub M hG hsat
        rcases List.mem_append.mp hc with hc | hc
        swap
        · subst hDr hΓr
          exact fieldClauses_sound hO hty hS.data hpw hsat.1 hEnv hG.1.2 hTy hc
        · unfold refClauses at hc
          split at hc
          · cases hc
          · subst hDr hSr hΓr
            have hM := ctx_of hty hG.1 hG.2 hsub hsat hbase
              (fun e he => ⟨sigOf e, (hE e he).1, bodyOf e, (hE e he).2⟩)
            have hJ := inv_calls hO hty hS hP hEnv hM
              (r.facts.filterMap (fun t => candOf (__eo_to_smt t)) ++
                (substituted r).filterMap fun q => candOf q.2)
            exact refinedA_sound hO hty hS hP (fun h => hNA (.inr (.inl h))) hEnv hM hJ hRa (List.mem_filter.mp hc).2
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact witClausesV_sound hS hP hty hEnv hG.1 hsat.1 hWv c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · simp only [valueClauses] at hc
        split at hc
        · cases hc
        · obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
          split at hc
          swap
          · cases hc
          next hnb =>
          cases hc
          simp only [Bool.and_eq_true] at hnb
          have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
              M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
            intro e he'
            obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
            cases st <;> simp only [reduceCtorEq] at hb
            rename_i c' u'
            exact defBinding_sound hty hsat.1 hb
              (hsat.2 _ (hsub (clause_mem_extend (t := Extend.mkEq c' u') hst
                (List.mem_singleton.mpr rfl))))
          rw [eval_substN hσ _ _ hnb.2]
          exact hsat.2 u (hsub hu)
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact ordClauses_sound hP hEnv hG.1 hLc c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        unfold closCallClauses at hc
        split at hc
        · cases hc
        · obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hc
          exact callClause_sound hO hty hS hG.1 hsat.1 hE ht
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        have hM := ctx_of hty hG.1 hG.2 hsub hsat hbase
          (fun e he => ⟨sigOf e, (hE e he).1, bodyOf e, (hE e he).2⟩)
        have hJ := inv_calls hO hty hS hP hEnv hM
          (r.facts.filterMap (fun t => candOf (__eo_to_smt t)) ++
            (substituted r).filterMap fun q => candOf q.2)
        exact closHoldClauses_sound hO hty hS hP hEnv hM hJ hE hLc c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact lamEqClauses_sound hS hEnv hG.1 hLc hXv c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact closValClauses_sound hO hty hS hP hEnv hG.1 hsat.1 hE hLc c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact closFailClauses_sound hO hty hS hP hEnv hG.1 hsat.1 hE hLc c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · subst hDr hSr hΓr
        exact lamClauses_sound hO hty hS hP hEnv hG.1 hsat.1 hL hE hF hW c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · exact eval_exhaustClauses hty hsat.1 (hDr ▸ hS.data) _ c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hu with hu | hu
        · exact hsat.2 u (hsub hu)
        · exact holds_reachedCovered0 hO hty hS hP hNA hpw hEnv hbase hDr hSr hE hΓr hqs hRr hTy
            hRa hL hLc (List.of_mem_filter hu) hsub M hG hsat
      · obtain ⟨st, hst, hc⟩ := List.mem_filterMap.mp hc
        cases st <;> simp only [reduceCtorEq] at hc
        case enables a bs =>
          split at hc
          · next hT =>
            cases hc
            obtain ⟨va, hva⟩ := eval_bool hty hsat.1 hT.2.1
            obtain ⟨v, hv, hv'⟩ := eval_orAll (M := M) (bs.map __eo_to_smt) (by
              intro b hb
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
              exact eval_bool hty hsat.1 (hT.2.2 t ht))
            cases va
            · simp only [__smtx_model_eval, hva, hv]
              cases v <;> rfl
            · obtain ⟨b, hb, hbv⟩ := hG.2 _ hst hT.1 hva
              have hvt := hv' ⟨_, List.mem_map_of_mem hb, hbv⟩
              subst hvt
              simp only [__smtx_model_eval, hva, hv]
              rfl
          · cases hc
        rename_i a g rhs
        split at hc
        · next hT =>
          cases hc
          have ho := hG.2 _ hst hT.1
          obtain ⟨bg, hbg⟩ := eval_bool hty hsat.1 hT.2
          obtain ⟨ba, hba⟩ := eval_bool hty hsat.1 hT.1
          split
          · next hr =>
            subst hr
            cases bg
            · exact ho hbg
            · have hcl := hsat.2 _ (hsub (clause_mem_extend hst (List.mem_singleton.mpr rfl)))
              simp only [eo_to_smt_mkImp, eo_to_smt_mkEq, __smtx_model_eval, hbg] at hcl
              rcases imp_true hcl with h' | h'
              · cases h'
              · exact Inox.eval_eq_bool (M := M) (x := __eo_to_smt a)
                  (y := __eo_to_smt (.Boolean true)) (by simpa only [__smtx_model_eval] using h')
                  (by simp [__eo_to_smt, __smtx_model_eval])
          cases bg
          · rw [ho hbg] at hba
            cases hba
            simp only [__smtx_model_eval, hbg, ho hbg]
            rfl
          · simp only [__smtx_model_eval, hbg, hba]
            cases ba <;> rfl
        · cases hc
    have hK := kSound_baseLits hty hsat.1 fun t ht => hsat.2 t (hsub ht)
    rcases h with h | h | h | h
    · exact entailedBy_sound hty (eqs := []) (fun e he => by cases he) hsat.1 hC hK h
    · exact guardedSubst_sound hty hsub hsat hC hK h
    · subst hDr hSr hΓr
      have hM := ctx_of hty hG.1 hG.2 hsub hsat hbase
        (fun e he => ⟨sigOf e, (hE e he).1, bodyOf e, (hE e he).2⟩)
      exact typedFn_sound hty hsat.1
        (fun st hst t ht => hsat.2 _ (hsub (clause_mem_extend hst ht))) hG.2 hM.defs hK
        (fun c hc => hC c (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hc)))) h
    · exact plainSubst_sound hty hsub hsat hC hK h

end Steps

/-! ## The theorem -/

/-- What the check of `Inox/Source.lean` gives for a function of the equations, with its body, in
a program that has the functions `extra` after them
and the refinements `R`. -/
theorem eqBody_of_checkR (R : List Refinement) {D : List Data} (hD : DataOk D) (hF : FoData D)
    {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation} (he : e ∈ eqs)
    (h : eqCheck D (sigsOf eqs ++ U) e = true) {G : Graph} (hG : G (sigOf e).name = none) :
    EqBody G (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) e := by
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  refine ⟨⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩, ?_,
    hp, ht⟩
  rw [kind_spec hk]
  exact infer_sound hD hF _ _ _ k (hi.trans hk)

/-- The value that a binding of the values `vs` gives a variable, of what `Q` says of `vs`. -/
theorem bind_lookup_with {Q : Value → Ty → Prop} :
    ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs → List.Forall₂ Q vs (ps.map Prod.snd) →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ Q v T
  | [], _, _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, v :: vs, bs, h, .cons hv hvs, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at hx
      subst hx
      exact ⟨v, by rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)], hv⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw, hwT⟩ := bind_lookup_with ps vs bs' hbs' hvs x T hx'
      exact ⟨w, by rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw, hwT⟩

/-- The facts that the check doesn't cover, `covered` being what it covers, hold, given the
facts before them, in every model that agrees with the evaluation of a solution of the query (its
calls and its variables) at the values `bs` of the variables, and in which the fresh symbols of
the steps are only what they define: a trusted assumption, which holds where the check covers
every fact (`trustedFacts_of_all`). -/
def TrustedFacts (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (r : TermSteps) (covered : Term → Bool) : Prop :=
  ∀ bs, FactsHoldExcept (fun M => Agrees G O P D S Γ (Env.Env [] bs) M ∧
    ∀ st ∈ r.fresh, st.Only M) covered (extend r.base r.fresh) r.facts

theorem trustedFacts_of_all {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {Γ : List (Id × Ty)} {r : TermSteps} {covered : Term → Bool}
    (h : r.facts.all covered = true) : TrustedFacts G O P D S Γ r covered :=
  fun _ => factsHoldExcept_of_all h

/-- `no_solution_of_reachedTrAt`, also with the equations `Lc` of the applications of lambdas
that are the closures of their bodies at the values of the solution (`LamClos`), whose instances
at the applications that evaluation goes through the check then takes (`Paths.lamClos`). -/
theorem no_solution_of_reachedTrAtL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ra ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T = true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamClos (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (fun M => Agrees G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
          ∀ st ∈ r.fresh, st.Only M) (reachedCoveredT r Rf Rr typed Ra Ls Lc wit)
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, hΓ'⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU
  have hE : ∀ e ∈ r.equations, EqBody G (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (sigsR r) e :=
    fun e he => eqBody_of_checkR Rf (U := freeSigs r) hD hF hS' he (List.all_eq_true.mp hE' e he)
      (hG e he)
  have hΓ := varsFresh_of_check hF hΓ'
  have hB := baseFor_of_check hD hF hB'
  intro vs htv hRa hLs hFs hWs hLcs hWvs htrustF ⟨hvs, bs, hbs, hsol⟩
  have hTy : typed = true → ∀ x A, simpleTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A → ∃ w,
      lookup_var (env_vars (Env.Env [] bs)) x = .Ok w ∧
        O.has_type (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] bs) w A = true := by
    intro ht x A hA hx
    obtain ⟨w, hw, hwt⟩ := bind_lookup_with _ vs bs hbs (htv ht) x A hx
    exact ⟨w, hw, (has_type_vars hO bs [] w hA).trans hwt⟩
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  have hbase : ∀ t ∈ r.base, ∃ q, HasTy (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q
      .BooleanType ∧ __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (programWithR (dataOf r) Rf r.equations extra fe) n
        (Env.Env [] bs) q = .Ok v := by
    intro t ht
    obtain ⟨q, hq, h⟩ := hB t ht
    obtain ⟨n, hn⟩ := hsol q hq
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), n, _, eval_of_q hqq _ _ hn⟩
    · exact ⟨p, hpt, htr, n, _, cond_eval q hn p hp⟩
  refine no_good_model_of_accept_only sound hty
    (Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)) hAccept hr hcheck htrust
    (keeps_of_apart hapart)
    (factsHold_of_except_sub
      (fun _ h _ hsub => holds_reachedCovered hO hty hS hP hNA rfl hEnv hbase rfl rfl hE rfl
        (fun q hq => ⟨query_ty_of_check hD hF hB' q hq, (hsol q hq).imp fun _ hn => ⟨_, hn⟩⟩) hRr hTy
        (hRa bs hbs) (hLs bs hbs) (hFs bs hbs) (hWs bs hbs) (hLcs bs hbs) (hWvs bs hbs) hX h hsub)
      (fun _ h => h)
      (htrustF bs hbs)) _
    ⟨fun m => callsOk_star hO hty hS hP cd hM0 (wf_varsModel hS.data hM0 hvs) rfl m,
      varsOk_star hΓ M0 cd hbs []⟩
    (satisfies_star hO hty hS hP hΓ hM0 cd hvs hbs [] ?_)
  intro t ht
  obtain ⟨q, hq, h⟩ := hB t ht
  obtain ⟨n, hn⟩ := hsol q hq
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), n, eval_of_q hqq _ _ hn⟩
  · exact ⟨p, hpt, htr, n, cond_eval q hn p hp⟩

/-- `no_solution_of_reachedA`, where the facts that the check doesn't cover are trusted at the
values of a solution. The query of an accepted certificate has no solution in the program of the
certificate, when
the checks of `Inox/Source.lean` and of this file hold, whatever the functions that it calls and
that no equation defines are (`freeSigs`): bodies of their types in the program, or a graph `G`
of their types (`FreeOk`), which answers no call of a function of the equations (`hG`). Nothing
is assumed of the calls of the program: those that the evaluation of a solution goes through give
values, and the checker has checked that the certificate only uses the defining equations of such
calls. The program has the refinements `Rf` of the fields of its constructors, over which its
quantifiers range. -/
theorem no_solution_of_reachedTrAt {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ra ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T = true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        FactsHoldExcept (fun M => Agrees G O (programWithR (dataOf r) Rf r.equations extra fe)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M ∧
          ∀ st ∈ r.fresh, st.Only M) (reachedCoveredT r Rf Rr typed Ra Ls)
          (extend r.base r.fresh) r.facts) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv hRa hLs hFs hWs htrustF =>
    no_solution_of_reachedTrAtL (Lc := []) sound hO hty hAccept hr hcheck htrust hsrc hapart hG hU
      hRr hNA (wit := false) (fun h => (h (by simp [lamEqClauses])).elim) vs htv hRa hLs hFs hWs (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) htrustF

/-- The base clauses are true in the models that agree with a solution of the query. -/
theorem base_true_of_solution {G : Graph} {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true))
    {M : SmtModel} (hwf : model_wf M)
    (hA : Agrees G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, hB'⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' hG hU
  have hB := baseFor_of_check hD hF hB'
  intro t ht
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  obtain ⟨q, hq, h⟩ := hB t ht
  obtain ⟨n, hn⟩ := hsol q hq
  have ⟨p, hpt, htr, hp⟩ : ∃ p, HasTy (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p
      .BooleanType ∧ __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p ∧
      feval G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) p =
        .Ok (.BoolV true) := by
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), eval_of_q hqq _ _ hn⟩
    · exact ⟨p, hpt, htr, cond_eval q hn p hp⟩
  obtain ⟨_, hM⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP n) hpt _ _ hEnv hp
  rw [htr, hM _ hwf (hA.1 n) hA.2]
  rfl

/-- `no_solution_of_reachedA`, where the facts that the check doesn't cover are trusted
(`TrustedFacts`). -/
theorem no_solution_of_reachedTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ra ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (reachedCoveredT r Rf Rr typed Ra Ls)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T = true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := fun vs htv hRa hLs hFs hWs =>
  no_solution_of_reachedTrAt sound hO hty hAccept hr hcheck htrust hsrc hapart hG hU hRr hNA vs htv
    hRa hLs hFs hWs fun bs _ => htrustF bs

/-- The query of an accepted certificate has no solution in the program of the certificate, when
the checks of `Inox/Source.lean` and of this file hold, whatever the functions that it calls and
that no equation defines are (`freeSigs`): bodies of their types in the program, or a graph `G`
of their types (`FreeOk`), which answers no call of a function of the equations (`hG`). Nothing
is assumed of the calls of the program: those that the evaluation of a solution goes through give
values, and the checker has checked that the certificate only uses the defining equations of such
calls. The program has the refinements `Rf` of the fields of its constructors, over which its
quantifiers range. -/
theorem no_solution_of_reachedA {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {Ls : List Equation}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf Rr typed Ra Ls = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : (Rr ≠ [] ∨ Ra ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T = true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        RaOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (Env.Env [] bs) Ra) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Ls, LamBody G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
          (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        FailOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) Ls
          (failFnsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → Ls ≠ [] →
        WitOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (Env.Env [] bs)
          (witsOf r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_solution_of_reachedTr sound hO hty hAccept hr hcheck htrust hsrc hreached.1 hG hU
    hRr hNA (trustedFacts_of_all hreached.2)
/-- What `LamClos` asks of the equation `e` that the certificate decides: all of it but the value
of the variable of the lambda. -/
def lamClosB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    (match Γ.lookup c with
      | some C' => tyEqB D C' C
      | none => false) &&
    (S.any fun s => s.app && decide (s.name = (sigOf e).name) &&
      tysEqB D (s.params.map Prod.snd) ((sigOf e).params.map Prod.snd) &&
      tyEqB D s.ret (sigOf e).ret) &&
    decide ((sigOf e).params.map Prod.fst).Nodup &&
    ((sigOf e).params.all fun p => S.all fun s' => p.1 != s'.name) &&
    (kind D (sigOf e).ret).isSome &&
    decide (infer D S (xs ++ Γ) (bodyOf e) = kind D (sigOf e).ret) &&
    decide (e.params = ptys D (sigOf e).params) &&
    decide (__eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)))
  | [] => false

/-- The variables that are bound to values have values. -/
theorem bind_lookup_val : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var (env_vars (Env.Env [] bs)) x = .Ok v
  | [], _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, [], bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    cases h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      exact ⟨v, by simp only [env_vars]; rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)]⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw⟩ := bind_lookup_val ps vs bs' hbs' x T hx'
      exact ⟨w, by
        simp only [env_vars] at hw ⊢
        rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw⟩

/-- The variable of the lambda of the equation `e`, its first parameter, has in `env` the same
value of Logos as the closure in `env` of the body of `e` with its other parameters, which is of
the type of the variable. -/
def LamVal (D : List Data) (env : Env) (e : Equation) : Prop :=
  match (sigOf e).params with
  | (c, C) :: xs => ∃ cv, lookup_var (env_vars env) c = .Ok cv ∧
      HasV D (.ClosureV (lamParams xs) (bodyOf e) env) C ∧
      trV D cv = trV D (.ClosureV (lamParams xs) (bodyOf e) env)
  | [] => True

theorem lamClos_of_check (hD : DataOk D) (hF : FoData D) {Γ : List (Id × Ty)} {env : Env}
    {e : Equation} (h : lamClosB D S Γ e = true) (hv : LamVal D env e)
    (hvals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) :
    LamClos D S Γ env e := by
  unfold lamClosB at h
  unfold LamVal at hv
  split at h
  · next c C xs hps =>
    rw [hps] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hΓ, s, hs, ⟨⟨happ, hn⟩, hp⟩, hr⟩, hnd⟩, hfr⟩, hk⟩, hi⟩, hpe⟩, hterm⟩ := h
    replace hp := tysEqB_eq hp
    replace hr := tyEqB_eq hr
    replace hΓ : Γ.lookup c = some C := by
      split at hΓ
      · next C' hC' => rw [hC', tyEqB_eq hΓ]
      · cases hΓ
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    rw [hk] at hi
    have hty := infer_sound hD hF S (xs ++ Γ) _ k hi
    rw [← kind_spec hk] at hty
    exact ⟨c, C, xs, s, hps, hΓ, hs, happ, hn, hp, hr, hps ▸ hnd, fun p hp' s' hs' =>
      hfr p (hps ▸ hp') s' hs', hty, hpe, hterm, hvals, hv⟩
  · cases h

/-- The equations of the applications of the lambdas of `r` that are those of closures of their
bodies, up to the values of their variables (`lamClosB`), where the bodies read the variables of
the query that they capture as variables. -/
def lamsOf (r : TermSteps) : List Equation :=
  (r.lambdas.map fun e => { e with locals :=
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst }).filter (lamClosB (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))

theorem lamsOf_all (r : TermSteps) : (lamsOf r).all (lamClosB (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) = true :=
  List.all_eq_true.mpr fun _ he => (List.mem_filter.mp he).2

/-- The query of an accepted certificate has no solution where its variables of the lambdas of
the equations `Lc` are the closures of their bodies, up to what the script tells apart
(`LamVal`, `lamClosB`): the check also takes the instances of these equations at the applications that
evaluation goes through. The facts that the check doesn't cover are trusted (`TrustedFacts`). -/
theorem no_solution_of_reachedLTr {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : Lc.all (lamClosB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r))
    (htrustF : TrustedFacts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r (reachedCoveredT r Rf [] false [] [] Lc wit)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamVal (dataOf r) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs hLv hWv => no_solution_of_reachedTrAtL sound hO hty hAccept hr hcheck htrust hsrc hapart hG hU
    (Rr := []) (Ra := []) (Ls := []) (fun _ h _ => by cases h)
    (fun h => h.elim (fun h => absurd rfl h) fun h => h.elim (fun h => absurd rfl h)
      (fun h => absurd rfl h)) hX
    vs (fun h => by cases h) (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun bs hbs e he => by
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      exact lamClos_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        (List.all_eq_true.mp hLc e he) (hLv bs hbs e he) (bind_lookup_val _ vs bs hbs))
    hWv fun bs _ => htrustF bs

/-- `no_solution_of_reachedLTr` where the check covers every fact. -/
theorem no_solution_of_reachedL {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Lc : List Equation} {wit : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf [] false [] [] Lc wit = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hLc : Lc.all (lamClosB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) = true)
    (hX : lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc
      wit (r.facts.map __eo_to_smt) ≠ [] → AppExts G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)) :
    ∀ vs, (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
        ∀ e ∈ Lc, LamVal (dataOf r) (Env.Env [] bs) e) →
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → wit = true →
        WitsV G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_solution_of_reachedLTr sound hO hty hAccept hr hcheck htrust hsrc hreached.1 hG hU hLc hX
    (trustedFacts_of_all hreached.2)

/-- `no_solution_of_reachedA` without refinements of results at applied codes. -/
theorem no_solution_of_reachedU {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckU r Rf Rr typed [] = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, (typed = true → List.Forall₂ (fun v T => O.has_type
        (programWithR (dataOf r) Rf r.equations extra fe) (Env.Env [] []) v T = true) vs
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs htv => no_solution_of_reachedA sound hO hty hAccept hr hcheck htrust hsrc hreached hG hU hRr
    (fun h => h.elim hNA fun h => h.elim (fun h => absurd rfl h) (fun h => absurd rfl h))
    vs htv (fun _ _ => raOk_nil _ _ _ _ _ _) (fun _ _ _ h => by cases h)
    (fun _ _ h => absurd rfl h) fun _ _ h => absurd rfl h

/-- `no_solution_of_reachedU` where the variables of the query may not be of their types in the
program. -/
theorem no_solution_of_reachedX {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckX r Rf Rr = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs => no_solution_of_reachedU (typed := false) sound hO hty hAccept hr hcheck htrust hsrc hreached
    hG hU hRr hNA vs (fun h => by cases h)

/-- `no_solution_of_reachedU` where the variables of the query are of their types in the program:
the check takes the instances of the quantifiers that the query assumes at its variables. -/
theorem no_solution_of_reachedT {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckT r Rf Rr = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hRr : RrOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      Rr)
    (hNA : Rr ≠ [] → NoApp (sigsR r)) :
    ∀ vs, List.Forall₂ (fun v T => O.has_type (programWithR (dataOf r) Rf r.equations extra fe)
        (Env.Env [] []) v T = true) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) →
      ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
        (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  fun vs h => no_solution_of_reachedU (typed := true) sound hO hty hAccept hr hcheck htrust hsrc
    hreached hG hU hRr hNA vs (fun _ => h)

/-- `no_solution_of_reachedX` where the results of the free functions have no refinements. -/
theorem no_solution_of_reachedR {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    {Rf : List Refinement}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheckR r Rf = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWithR (dataOf r) Rf r.equations extra fe)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs :=
  no_solution_of_reachedX (Rr := []) sound hO hty hAccept hr hcheck htrust hsrc hreached hG hU
    (fun _ he => by cases he) (fun h => absurd rfl h)

/-- `no_solution_of_reachedR` in the program without refinements. -/
theorem no_solution_of_reached {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (programWith (dataOf r) r.equations extra) (dataOf r) (sigsR r) (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  simpa only [programWithR_nil] using no_solution_of_reachedR (Rf := []) (fe := .NoFunctionEquality) sound hO hty hAccept hr
    hcheck htrust hsrc hreached hG (by simpa only [programWithR_nil] using hU)

/-- `no_solution_of_reached` for a certificate whose query and equations call only functions that
the equations define: the query has no solution in the program of the equations. -/
theorem no_solution_of_reached_closed {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    (hreached : reachedCheck r = true) (hfree : freeSigs r = [])
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none) :
    ∀ vs, ¬ Solution G O (programOf (dataOf r) r.equations) (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsOf r.equations) r.query) (queryOf r.tuples (appIds r) r.query) vs := by
  have h := no_solution_of_reached (G := G) (O := O) sound hO hty hAccept hr hcheck htrust hsrc hreached
    (extra := []) hG (by rw [hfree]; exact ⟨fun s hs => by simp at hs, fun s hs => by simp at hs, ordOk_of_none fun s hs => by simp at hs⟩)
  simpa [hfree, programWith_nil, sigsR] using h

end Inox.Bridge
