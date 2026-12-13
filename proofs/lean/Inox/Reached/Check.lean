/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reach
import Inox.Quant
import Inox.Source
import Inox.FnEq
import Inox.Instantiate
import Inox.Entailed
import Inox.Failures
import Inox.FailTerm
import Inox.BodyInst
import Inox.SameUpTo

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

/-- `closeK` on definitions that come with the hashes of their constants, stopping at the round
that makes no literal known. -/
def closeKH (defsH : List (UInt64 × SmtTerm × SmtTerm)) : Nat → List (SmtTerm × Bool) →
    List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    if K.isEmpty then []
    else K ++ closeKH defsH n (K.flatMap fun p =>
      if p.2 then
        let h := smtHash p.1
        (defsH.filter fun d => d.1 == h && decide (d.2.1 = p.1)).flatMap fun d => lits d.2.2 true
      else [])

/-- `closeK`, comparing a literal with the constant of a definition only where their hashes
agree, and stopping at the round that makes no literal known. -/
def closeKFast (defs : List (SmtTerm × SmtTerm)) (n : Nat) (K : List (SmtTerm × Bool)) :
    List (SmtTerm × Bool) :=
  closeKH (defs.map fun d => (smtHash d.1, d)) n K

omit [FunTyping] [FunCodes] in
theorem closeK_nil (defs : List (SmtTerm × SmtTerm)) : ∀ n, closeK defs n [] = []
  | 0 => rfl
  | n + 1 => by simp [closeK, closeK_nil defs n]

omit [FunTyping] [FunCodes] in
theorem filter_hashed (x : SmtTerm) : ∀ defs : List (SmtTerm × SmtTerm),
    (((defs.map fun d => (smtHash d.1, d)).filter fun d =>
      d.1 == smtHash x && decide (d.2.1 = x)).flatMap fun d => lits d.2.2 true) =
    (defs.filter fun d => decide (d.1 = x)).flatMap fun d => lits d.2 true
  | [] => rfl
  | d :: defs => by
    by_cases h : d.1 = x
    · simp [h, filter_hashed x defs]
    · simp [h, filter_hashed x defs]

omit [FunTyping] [FunCodes] in
theorem closeKH_eq (defs : List (SmtTerm × SmtTerm)) : ∀ (n : Nat) (K : List (SmtTerm × Bool)),
    closeKH (defs.map fun d => (smtHash d.1, d)) n K = closeK defs n K
  | 0, _ => rfl
  | n + 1, [] => by rw [closeK_nil]; simp [closeKH]
  | n + 1, p :: K => by
    simp only [closeK, closeKH, List.isEmpty_cons, Bool.false_eq_true, ite_false, filter_hashed,
      closeKH_eq defs n]

omit [FunTyping] [FunCodes] in
@[csimp] theorem closeK_eq_fast : @closeK = @closeKFast := by
  funext defs n K
  exact (closeKH_eq defs n K).symm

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

/-- The universal quantifiers that the evaluation of an expression of the query assumes on its
way: those of its assumptions, and those of the first operands of its conjunctions, disjunctions
and negations, which it evaluates first. -/
def assumedAlls : Expr → List Expr
  | .PropAssume p b => (match p with
      | .Forall _ _ => [p]
      | _ => []) ++ assumedAlls b
  | .Assume _ b => assumedAlls b
  | .And (e :: _) => assumedAlls e
  | .Or (e :: _) => assumedAlls e
  | .Not a => assumedAlls a
  | _ => []

/-- The type is that of the integers or of the Booleans. -/
def paramIntOrBool : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

theorem paramIntOrBool_spec {T : Ty} (h : paramIntOrBool T = true) :
    T = .IntegerType ∨ T = .BooleanType := by
  cases T <;> simp_all [paramIntOrBool]

/-- The bodies of the universal quantifiers of one integer or Boolean parameter that the
expressions `qs` of the query assume, with the constant of the parameter. -/
def allBodies (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qs : List Expr) :
    List (native_String × SmtType × SmtTerm) :=
  qs.flatMap fun q => (assumedAlls q).filterMap fun f => match f with
    | .Forall [.Param x T] b =>
      if paramIntOrBool T then some (nm x, trT D T, tr D S ((x, T) :: Γ) b)
      else none
    | _ => none

/-- Evaluation goes through the call `c` at the argument `u` of a universal quantifier that the
query assumes, with body `a.2.2` and parameter `(a.1, a.2.1)`: the body, with `u` for the
parameter, reaches `c`. -/
def reachesAll (K : List (SmtTerm × Bool)) (c : SmtTerm) (a : native_String × SmtType × SmtTerm)
    (u : SmtTerm) : Bool :=
  paramsB [(a.1, a.2.1)] [u] && reachesW (substSmt (bindParams [(a.1, a.2.1)] [u])) K c true a.2.2

/-- Evaluation goes through the call `c`, under the literals `K`: a base clause reaches it, a
universal quantifier that the query assumes does at an argument of `c`, or a call of `J` whose
guard `K` makes true does. -/
def reachedBy (eqs : List Equation) (base : List Term)
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  base.any (fun t => reaches K c true (__eo_to_smt t)) ||
    alls.any (fun a => (smtArgs c).any fun u => reachesAll K c a u) ||
    J.any fun p => decide (known K p.1 = some true) && reachesBody eqs K c p.2

/-- What the check reads from the steps: the base clauses, the definitions of constants, the
activation literals with their blockers, and the literals that the base makes known. -/
structure Paths where
  eqs : List Equation
  base : List Term
  defs : List (SmtTerm × SmtTerm)
  enab : List (SmtTerm × List SmtTerm)
  K0 : List (SmtTerm × Bool)
  /-- the bodies of the universal quantifiers that the query assumes (`allBodies`) -/
  alls : List (native_String × SmtType × SmtTerm) := []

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
    reachedBy p.eqs p.base p.alls J (p.under b) c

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
    decide (__smtx_typeof g = .Bool) && reachedBy p.eqs p.base p.alls J (p.under g) lhs &&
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
    decide (__smtx_typeof g = .Bool) && reachedBy p.eqs p.base p.alls J (p.under g) lhs &&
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
        reachedBy p.eqs p.base p.alls J K (spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs d.2))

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
  eqs := funEqs r
  base := baseEv r
  defs := r.fresh.filterMap fun st => match st with
    | .define c rhs =>
      some (__eo_to_smt c, if noBinder (__eo_to_smt rhs) then
        substSmt (sharedBindings r) (__eo_to_smt rhs) else __eo_to_smt rhs)
    | _ => none
  enab := r.fresh.filterMap fun st => match st with
    | .enables c bs => some (__eo_to_smt c, bs.map __eo_to_smt)
    | _ => none
  K0 := r.baseLits
  alls := allBodies (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryEv r)

/-- `pathsOf`, reading the shared definitions once and not at each definition. -/
def pathsOfOnce (r : TermSteps) : Paths :=
  let sb := sharedBindings r
  { eqs := funEqs r
    base := baseEv r
    defs := r.fresh.filterMap fun st => match st with
      | .define c rhs =>
        some (__eo_to_smt c, if noBinder (__eo_to_smt rhs) then
          substSmt sb (__eo_to_smt rhs) else __eo_to_smt rhs)
      | _ => none
    enab := r.fresh.filterMap fun st => match st with
      | .enables c bs => some (__eo_to_smt c, bs.map __eo_to_smt)
      | _ => none
    K0 := r.baseLits
    alls := allBodies (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (queryEv r) }

omit [FunTyping] [FunCodes] in
@[csimp] theorem pathsOf_eq_once : @pathsOf = @pathsOfOnce := rfl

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
    reachedBy p.eqs p.base p.alls J (p.under b) c ||
      Lc.any fun e => ts.any fun t =>
        reachesLam D (p.under b) c e t && reachedBy p.eqs p.base p.alls J (p.under b) t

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
    | some u, some s => decide (s.params = [] ∧ s.prop = false ∧ u = .UConst (nm h) (s.toDef D).ty)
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
        reachedBy p.eqs p.base p.alls J (p.under g) d.2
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
      SRes G O P m sh (w0' :: ws) w1 ∧ trV D w = trV D w1 ∧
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
    SRes G O P n s vs v → vs.length = e.xs.length →
    ∀ w', (e.xs.zip vs).lookup e.x = some w' → ChainV G O P D S env e.z e.hs w' →
      (∀ q, e.d = some q → ∃ b, pevalE (e.xs.zip vs ++ ρo) q = some (.BoolV b)) ∧
      ((∀ q, e.d = some q → pevalE (e.xs.zip vs ++ ρo) q = some (.BoolV true)) →
        pevalE (e.xs.zip vs ++ (e.y, v) :: ρo) e.p = some (.BoolV true))

theorem raOk_nil (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (env : Env) : RaOk G O P D S env [] := fun _ he => by cases he

theorem raOk_filter {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {env : Env} {Ra : List AppRef} {f : AppRef → Bool} (h : RaOk G O P D S env Ra) :
    RaOk G O P D S env (Ra.filter f) := fun e he => h e (List.mem_filter.mp he).1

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
          | some u => chainB (reachedBy p.eqs p.base p.alls J (p.under g)) (p.under g) D Γ e.z e.hs u
          | none => false) &&
        e.os.all (fun o => (Γ.lookup o.2).isSome) &&
        domForm (p.under g) d.1 (trP (e.xs.zip us ++ (e.y, d.2) :: outerTerms D Γ e.os) e.p)
          (trP (e.xs.zip us ++ (e.y, d.1) :: outerTerms D Γ e.os) e.p)
          (e.d.map (trP (e.xs.zip us ++ outerTerms D Γ e.os))) ψ &&
        reachedBy p.eqs p.base p.alls J (p.under g) d.2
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

/-- `Paths.assumedQuery`, reading the literals that `g` makes known once. -/
def Paths.assumedQueryOnce (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (plain : Bool) : SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      (plain || !isQuant ψ) &&
        (let K := p.under g
         qs.any fun q => assumesW D S Γ (fun t => t) K ψ q)
  | _ => false

omit [FunTyping] [FunCodes] in
@[csimp] theorem Paths.assumedQuery_eq_once : @Paths.assumedQuery = @Paths.assumedQueryOnce := by
  funext p D S Γ qs plain φ
  cases φ <;> rfl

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
  | .Datatype s _ => (D.find? fun d => decide (nm d.name = s)).bind fun d =>
      if d.tuple then none else some (.ADTType d.name [])
  | _ => none

/-- The types whose values the oracle types without the environment: integers, Booleans and
datatypes. -/
def flatTy : Ty → Bool
  | .IntegerType => true
  | .BooleanType => true
  | .ADTType _ targs => targs.isEmpty
  | _ => false

theorem tyOfD_simple {D : List Data} {T : SmtType} {A : Ty} (h : tyOfD D T = some A) :
    flatTy A = true := by
  unfold tyOfD at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · cases h; rfl
  · cases h

/-- The values of a type of a quantifier are those of the type whatever the values of the
variables. -/
theorem has_type_vars {O : Oracle} (hO : O.Sound) {P : Program} {tys : List TypeBinding}
    (vs vs' : List Binding) (v : Value) {A : Ty} (hA : flatTy A = true)
    (hw : ∀ vs, O.WF (.has_type P (Env.Env tys vs) v A)) :
    O.has_type P (Env.Env tys vs) v A = O.has_type P (Env.Env tys vs') v A := by
  rw [hO.has_type _ _ _ _ (hw vs), hO.has_type _ _ _ _ (hw vs')]
  cases A <;> simp only [flatTy] at hA <;> try cases hA
  all_goals try rfl

/-- The values of a type of a quantifier are determined to be of the type whatever the values of
the variables. -/
theorem has_type_vars_det {O : Oracle} {P : Program} {tys : List TypeBinding}
    (vs vs' : List Binding) (v : Value) {A : Ty} (hA : flatTy A = true) {β : Bool}
    (h : O.Det (.has_type P (Env.Env tys vs') v A) β) :
    O.Det (.has_type P (Env.Env tys vs) v A) β :=
  h.of_rhs fun qa => by
    cases A <;> simp only [flatTy] at hA <;> (try cases hA) <;> rfl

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

end Inox.Bridge
