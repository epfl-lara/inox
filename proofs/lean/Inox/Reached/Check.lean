/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reach
public import Inox.InvTypes
public import Inox.Input
public import Inox.ExprEq
public import Inox.Quant
public import Inox.Source
public import Inox.FnEq
public import Inox.Instantiate
public import Inox.Entailed
public import Inox.Failures
public import Inox.FailTerm
public import Inox.BodyInst
public import Inox.SameUpTo
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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

/-- `reachesBody`, which converts only the bodies of the equations of the function of `c'`. -/
def reachesBodyOnce (eqs : List Equation) (K : List (SmtTerm × Bool)) (c c' : SmtTerm) : Bool :=
  let f := smtHead c'
  let us := smtArgs c'
  eqs.any fun e => match e.term with
    | .Apply (.Apply (.UOp .eq) lhs) rhs =>
      decide (smtHead (__eo_to_smt lhs) = f) && paramsB e.params us &&
        reachesW (substSmt (bindParams e.params us)) K c true (__eo_to_smt rhs)
    | t => match __eo_to_smt t with
      | .eq lhs rhs =>
        decide (smtHead lhs = f) && paramsB e.params us &&
          reachesW (substSmt (bindParams e.params us)) K c true rhs
      | _ => false

omit [FunTyping] [FunCodes] in
@[csimp] theorem reachesBody_eq_once : @reachesBody = @reachesBodyOnce := by
  funext eqs K c c'
  unfold reachesBody reachesBodyOnce
  refine congrArg (List.any eqs) (funext fun e => ?_)
  obtain ⟨t⟩ := e
  dsimp only
  split
  · next h =>
    split
    · obtain ⟨rfl, rfl⟩ := SmtTerm.eq.inj h
      rfl
    · rw [h]
  · next h =>
    split
    · exact (h _ _ rfl).elim
    · split
      · next h' => exact (h _ _ h').elim
      · rfl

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

/-- The expressions that hold where `e` does: `e`, and those of its conjuncts and of the bodies of its
assumptions. -/
def trueParts : Expr → List Expr
  | .And es => .And es :: es.attach.flatMap fun ⟨e, _⟩ => trueParts e
  | .Assume p b => .Assume p b :: trueParts b
  | .PropAssume p b => .PropAssume p b :: trueParts b
  | e => [e]

/-- The body `b` of a quantifier over `x : T` is guarded by the call at `x` of a symbol of `gs`, a
typing symbol whose parameter is of the type `T`: `(=> (g x) b')`. -/
def guardedBy (S : List Sig) (gs : List Id) (x : Id) (T : Ty) : Expr → Bool
  | .Implies (.FunctionInvocation g [] [.Variable y]) _ =>
    y == x && gs.contains g &&
      S.any fun s => s.name == g && match s.params with
        | [(_, A)] => Inox.Input.tyEq A T
        | _ => false
  | _ => false

/-- The bodies of the universal quantifiers of one parameter that the expressions `qs` of the
query, which hold, and their parts that hold too (`trueParts`) assume, with the constant of the parameter, where the typing of the parameter's type reads
no constructor (`dataFree`): the refinements of the program's fields then don't restrict the
values the quantifier ranges over. Or where the body is guarded by the call of a typing symbol of
`gs` at the parameter (`guardedBy`), which holds only of the values of the type. -/
def allBodies (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qs : List Expr)
    (gs : List Id := []) : List (native_String × SmtType × SmtTerm) :=
  ((qs.flatMap trueParts).flatMap fun q => (assumedAlls q).filterMap fun f => match f with
    | .Forall [.Param x T] b =>
      if (dataFree T || guardedBy S gs x T b) && safeB D S ((x, T) :: Γ) b then
        some (nm x, trT D T, tr D S ((x, T) :: Γ) b)
      else none
    | _ => none).eraseDups

/-- Evaluation goes through the call `c` at the argument `u` of a universal quantifier that the
query assumes, with body `a.2.2` and parameter `(a.1, a.2.1)`: the body, with `u` for the
parameter, reaches `c`. -/
def reachesAll (K : List (SmtTerm × Bool)) (c : SmtTerm) (a : native_String × SmtType × SmtTerm)
    (u : SmtTerm) : Bool :=
  smtNoReal a.2.1 && paramsB [(a.1, a.2.1)] [u] &&
    reachesW (substSmt (bindParams [(a.1, a.2.1)] [u])) K c true a.2.2

/-- Evaluation goes through the call `c`, under the literals `K`: a base clause reaches it, a
universal quantifier that the query assumes does at an argument of `c`, or a call of `J` whose
guard `K` makes true does. -/
def reachedBy0 (eqs : List Equation) (base : List Term)
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  base.any (fun t => reaches K c true (__eo_to_smt t)) ||
    alls.any (fun a => (smtArgs c).any fun u => reachesAll K c a u) ||
    J.any fun p => decide (known K p.1 = some true) && reachesBody eqs K c p.2

/-- The calls that the equalities of `K` make the call `c` the same as: `c` with the other side
of an equality of `K` that holds in place of its first argument, such as the application of a
function value that a literal equates with the code of a lambda. -/
def eqAlts (K : List (SmtTerm × Bool)) (c : SmtTerm) : List SmtTerm :=
  match smtArgs c with
  | a :: us => K.filterMap fun p => match p with
    | (.eq x y, true) =>
      if x = a then some (spine (smtHead c) (y :: us))
      else if y = a then some (spine (smtHead c) (x :: us)) else none
    | _ => none
  | [] => []

/-- Evaluation goes through the call `c`, under the literals `K` (`reachedBy0`), or through a call
that `K` makes the same as `c` (`eqAlts`). -/
def reachedBy (eqs : List Equation) (base : List Term)
    (alls : List (native_String × SmtType × SmtTerm)) (J : List (SmtTerm × SmtTerm))
    (K : List (SmtTerm × Bool)) (c : SmtTerm) : Bool :=
  reachedBy0 eqs base alls J K c || (eqAlts K c).any (reachedBy0 eqs base alls J K)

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
  /-- the guarded definitions `(=> g (= c rhs))` of constants, as `(g, c, rhs)` -/
  gdefs : List (SmtTerm × SmtTerm × SmtTerm) := []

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

/-- The pairs `J`, and those of `cands` of an activation literal and a call that it guards, each
given those before it. -/
def Paths.calls (p : Paths) (cands : List (SmtTerm × SmtTerm))
    (J : List (SmtTerm × SmtTerm) := []) : List (SmtTerm × SmtTerm) :=
  cands.foldl (fun J q => if p.guards J q.1 q.2 then q :: J else J) J

/-- The left side of an equation. -/
def lhsOf (e : Equation) : SmtTerm :=
  match __eo_to_smt e.term with
  | .eq lhs _ => lhs
  | t => t

/-- `lhsOf`, which doesn't read the right side. -/
def lhsOfFast (e : Equation) : SmtTerm :=
  match e.term with
  | .Apply (.Apply (.UOp .eq) l) _ => __eo_to_smt l
  | t => match __eo_to_smt t with
    | .eq lhs _ => lhs
    | t => t

omit [FunTyping] [FunCodes] in
@[csimp] theorem lhsOf_eq_fast : @lhsOf = @lhsOfFast := by
  funext e
  unfold lhsOfFast
  split
  · next h =>
    unfold lhsOf
    rw [h]
    rfl
  · rfl

/-- `(=> g (= lhs rhs))` is an instance of a defining equation of `eqs` guarded by a Boolean that
guards its call in `J`. -/
def guardedEq0 (eqs : List Equation) (J : List (SmtTerm × SmtTerm)) (g lhs rhs : SmtTerm) : Bool :=
  decide (__smtx_typeof g = .Bool) && J.contains (g, lhs) &&
    eqs.any fun e => eqInstB e (.eq lhs rhs) (smtArgs lhs) &&
      decide (smtHead (lhsOf e) = smtHead lhs)

/-- `guardedEq0`, which compares the calls before their guards, and pointers before terms, and types the
guard last: guards are large, and most are the same objects. -/
def guardedEq0Fast (eqs : List Equation) (J : List (SmtTerm × SmtTerm)) (g lhs rhs : SmtTerm) : Bool :=
  J.any (fun q => smtBEq.beq q.2 lhs && smtBEq.beq q.1 g) &&
    eqs.any (fun e => decide (smtHead (lhsOf e) = smtHead lhs) &&
      eqInstB e (.eq lhs rhs) (smtArgs lhs)) &&
    decide (__smtx_typeof g = .Bool)

omit [FunTyping] [FunCodes] in
@[csimp] theorem guardedEq0_eq_fast : @guardedEq0 = @guardedEq0Fast := by
  funext eqs J g lhs rhs
  rw [Bool.eq_iff_iff]
  simp only [guardedEq0, guardedEq0Fast, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    smtBEq_iff, List.contains_iff_mem, Prod.exists]
  constructor
  · rintro ⟨⟨ht, hm⟩, e, he, h1, h2⟩
    exact ⟨⟨⟨g, lhs, hm, rfl, rfl⟩, e, he, h2, h1⟩, ht⟩
  · rintro ⟨⟨⟨_, _, hm, rfl, rfl⟩, e, he, h2, h1⟩, ht⟩
    exact ⟨⟨ht, hm⟩, e, he, h1, h2⟩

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
    let σ := ((defs ++ r.typingCalls).filter ctx.contains).filterMap defBinding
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
    let ds := (defs ++ r.typingCalls).filter ctx.contains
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

/-- The instances of the quantifiers `Q` of the query over a domain of a typing symbol `t`,
`(forall (w) (=> (t w) B))`, whose clauses Logos states with the typing `(t u)` replaced by its
definition, `(=> g (=> τ B[u]))` with the definitions of their local symbols in place
(`substitutedE`): each as `(=> g (=> (t u) B[u]))`, an instance of `Q` as Logos would state it
without the definition. The clauses of the check read them where they are instances that the
query assumes (`Paths.instQuery`), and an extra clause may state that `τ` implies `(t u)`. -/
def typInsts (r : TermSteps) : List Term :=
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  (substitutedE r).flatMap fun q => match q.2.2 with
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .imp) _) φ) =>
      Qs.filterMap fun Q => match Q with
        | .Apply (.Apply (.UOp .forall) xs)
            (.Apply (.Apply (.UOp .imp) (.Apply t (.Var _ _))) B) =>
          (Inox.Instantiate.instTerm (.Apply (.Apply (.UOp .forall) xs) B) φ).map fun u =>
            .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .imp) (.Apply t u)) φ)
        | _ => none
    | _ => []

/-- The definitions that the clauses of every instance may mention, among the clauses of the
fresh-symbol steps, as bindings. -/
def sharedBindings (r : TermSteps) : List (native_String × SmtType × SmtTerm) :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  (r.shared.filter ctx.contains).filterMap defBinding

section
omit [FunTyping] [FunCodes]

/-- A table of terms. -/
abbrev TermTab := @Std.HashSet SmtTerm smtBEq _

/-- The table with the terms of the list too. -/
def TermTab.addAll (m : TermTab) (l : List SmtTerm) : TermTab := l.foldl (fun m t => m.insert t) m

theorem TermTab.contains_addAll (t : SmtTerm) : ∀ (l : List SmtTerm) (m : TermTab),
    (m.addAll l).contains t = (m.contains t || l.contains t)
  | [], m => by simp [TermTab.addAll]
  | u :: l, m => by
    show (TermTab.addAll (m.insert u) l).contains t = _
    rw [TermTab.contains_addAll t l, @Std.HashSet.contains_insert _ smtBEq _ _
      (@instEquivBEqOfLawfulBEq _ smtBEq smtBEq_lawful)
      (@instLawfulHashableOfLawfulBEq _ smtBEq _ smtBEq_lawful), List.contains_cons]
    have : (@BEq.beq _ smtBEq u t) = (@BEq.beq _ instBEqOfDecidableEq t u) :=
      Bool.eq_iff_iff.mpr ((smtBEq_iff u t).trans (eq_comm.trans (decide_eq_true_iff (p := t = u)).symm))
    rw [this]
    ac_rfl

theorem TermTab.contains_ofList (l : List SmtTerm) (t : SmtTerm) : (TermTab.addAll ∅ l).contains t = l.contains t := by
  simp [TermTab.contains_addAll]

end

/-- The targets of the `Enables` steps of `r` that a fact `(=> b c)` also has: those of the
`Enables` rules after the first of their target (`ruleSteps`). Such a target holds where the calls
that it guards give values (`Inox/Rules/Mixed.lean`), not only where its first blocker does, so
`Paths` doesn't read it as its blocker's. -/
def cycTargets (r : TermSteps) : List SmtTerm :=
  let ends := r.facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) c => some (__eo_to_smt c)
    | _ => none
  r.fresh.filterMap fun st => match st with
    | .enables c _ => if ends.contains (__eo_to_smt c) then some (__eo_to_smt c) else none
    | _ => none

/-- `cycTargets`, with a table of the ends of the facts. -/
def cycTargetsOnce (r : TermSteps) : List SmtTerm :=
  let ends := TermTab.addAll ∅ (r.facts.filterMap fun t => match t with
    | .Apply (.Apply (.UOp .imp) _) c => some (__eo_to_smt c)
    | _ => none)
  r.fresh.filterMap fun st => match st with
    | .enables c _ => let c' := __eo_to_smt c
      if ends.contains c' then some c' else none
    | _ => none

omit [FunTyping] [FunCodes] in
@[csimp] theorem cycTargets_eq_once : @cycTargets = @cycTargetsOnce := by
  funext r
  simp only [cycTargets, cycTargetsOnce, TermTab.contains_ofList]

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
    | .enables c bs =>
      if (cycTargets r).contains (__eo_to_smt c) then none else some (__eo_to_smt c, bs.map __eo_to_smt)
    | _ => none
  K0 := r.baseLits
  alls := allBodies (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryEv r) r.guards

/-- `pathsOf`, reading the shared definitions once and not at each definition, and the
datatypes, the signatures, the variables and the expressions of the query once and not at each
expression of the query. -/
def pathsOfOnce (r : TermSteps) : Paths :=
  let sb := sharedBindings r
  let cyc := TermTab.addAll ∅ (cycTargets r)
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let al := appIdsW S r
  let qx := queryOf r.tuples al r.query
  let pq := plainQueryW D S Γ qx
  { eqs := funEqs r
    base := baseEvW r al D S Γ qx pq
    defs := r.fresh.filterMap fun st => match st with
      | .define c rhs =>
        some (__eo_to_smt c, if noBinder (__eo_to_smt rhs) then
          substSmt sb (__eo_to_smt rhs) else __eo_to_smt rhs)
      | _ => none
    enab := r.fresh.filterMap fun st => match st with
      | .enables c bs =>
        if cyc.contains (__eo_to_smt c) then none else some (__eo_to_smt c, bs.map __eo_to_smt)
      | _ => none
    K0 := r.baseLits
    alls := allBodies D S Γ (evOf D S Γ qx pq) r.guards }

omit [FunTyping] [FunCodes] in
@[csimp] theorem pathsOf_eq_once : @pathsOf = @pathsOfOnce := by
  funext r
  simp only [pathsOf, pathsOfOnce, TermTab.contains_ofList, baseEv_eq_W, queryEv, plainQuery, plainQueryW]
  rfl

/-- `pathsOf`, without the definitions, the targets and the literals of the steps. -/
def pathsEv (r : TermSteps) : Paths := { pathsOf r with defs := [], enab := [], K0 := [] }

/-- `pathsEv`, reading what `pathsOfOnce` reads but the steps. -/
def pathsEvOnce (r : TermSteps) : Paths :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let al := appIdsW S r
  let qx := queryOf r.tuples al r.query
  let pq := plainQueryW D S Γ qx
  { eqs := funEqs r, base := baseEvW r al D S Γ qx pq, defs := [], enab := [], K0 := []
    alls := allBodies D S Γ (evOf D S Γ qx pq) r.guards }

omit [FunTyping] [FunCodes] in
@[csimp] theorem pathsEv_eq_once : @pathsEv = @pathsEvOnce := by
  funext r
  rw [pathsEv, pathsOf_eq_once]
  rfl

/-! ## The functions whose calls give values

A typing function of a datatype with refined type arguments (`Inox.typingFnName`) is a chain of
tests of the constructors of its parameter, whose branches compare the fields with constants and
call typing functions on the fields: its calls give values at every value of the datatype. -/

/-- The selector `x` is that of a field of the constructor `k`. -/
def selOfCtor (D : List Data) (k x : Id) : Bool :=
  match findCtor D k, findSel D x with
  | some (d, i, _), some (d', i', _, _) => d.name == d'.name && i == i'
  | _, _ => false

/-- `e` is the variable `x`. -/
def isVarOf (x : Id) : Expr → Bool
  | .Variable y => y == x
  | _ => false

/-- `e` is an integer literal. -/
def isIntLit : Expr → Bool
  | .IntegerLiteral _ => true
  | _ => false

/-- `e` is the selection of a field of `x` of the constructor that `c` says `x` is. -/
def selOfVar (D : List Data) (x : Id) (c : Option Id) : Expr → Bool
  | .ADTSelector a s => isVarOf x a && match c with
    | some k => selOfCtor D k s
    | none => false
  | _ => false

/-- `e` is a test of the constructor `k` of `a`. -/
def ctorTest : Expr → Option (Expr × Id)
  | .IsConstructor a k => some (a, k)
  | _ => none

/-- The only element of `es`. -/
def oneArg : List Expr → Option Expr
  | [a] => some a
  | _ => none

/-- The constructor that the first conjunct of `es` tests the variable `x` of, if it is a test. -/
def andCtx (x : Id) : List Expr → Option Id
  | .IsConstructor (.Variable y) k :: _ => if y == x then some k else none
  | _ => none

/-- The constructor that the first disjunct of `es` tests the variable `x` not to be of. -/
def orCtx (x : Id) : List Expr → Option Id
  | .Not (.IsConstructor (.Variable y) k) :: _ => if y == x then some k else none
  | _ => none

/-- The body `e` of a function of the one parameter `x` gives a value wherever `x` has one, of
the constructor `c` if `c` names one, given that the calls of the functions `fs` at the fields of
`x` give values: it is made of literals, `x`, tests of the constructor of `x`, comparisons with
integer literals, Boolean operators and conditions, selections of fields of `x` and calls of `fs`
at them, both where a condition says that `x` is of the constructor of the field. -/
def totR (D : List Data) (fs : List Id) (x : Id) (c : Option Id) : Expr → Bool
  | .BooleanLiteral _ | .IntegerLiteral _ => true
  | .Variable y => y == x
  | .IsConstructor a _ => isVarOf x a
  | .ADTSelector a s => selOfVar D x c (.ADTSelector a s)
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    isIntLit b && totR D fs x c a
  | .Not a => totR D fs x c a
  | .And es => es.attach.all (fun ⟨e, _⟩ => totR D fs x c e) || match andCtx x es with
    | some k => es.attach.all fun ⟨e, _⟩ => totR D fs x (some k) e
    | none => false
  | .Or es => es.attach.all (fun ⟨e, _⟩ => totR D fs x c e) || match orCtx x es with
    | some k => es.attach.all fun ⟨e, _⟩ => totR D fs x (some k) e
    | none => false
  | .IfExpr g t f => match ctorTest g with
    | some (a, k) => isVarOf x a && totR D fs x (some k) t && totR D fs x c f
    | none => totR D fs x c g && totR D fs x c t && totR D fs x c f
  | .FunctionInvocation f tps args => tps.isEmpty && fs.contains f && match oneArg args with
    | some a => selOfVar D x c a
    | none => false
  | _ => false

/-- The equation `e` defines a function of one parameter whose body `totR` accepts, given the
functions `fs`. -/
def totEq (D : List Data) (fs : List Id) (e : Equation) : Bool :=
  match (sigOf e).params with
  | [(x, _)] => !(sigOf e).prop && (totR D fs x none (bodyOf e) && e.unfolds)
  | _ => false

/-- The functions of the equations `eqs` whose calls give values (`totR`): those of a fixpoint
that their bodies accept, which the check confirms. -/
def totalFns (D : List Data) (eqs : List Equation) : List Id :=
  let fs := (List.range 8).foldl (fun fs _ => ((eqs.filter (totEq D fs)).map fun e => (sigOf e).name))
    (eqs.map fun e => (sigOf e).name)
  if fs.all fun f => eqs.any fun e => (sigOf e).name == f && totEq D fs e then fs else []

/-- `(g, c)` is a call `c` of a function of `fs`, at an argument of the type of its parameter. -/
def totalCall (D : List Data) (S : List Sig) (fs : List Id) (q : SmtTerm × SmtTerm) : Bool :=
  decide (__smtx_typeof q.1 = .Bool) && match q.2 with
  | .Apply h u => S.any fun s => fs.contains s.name &&
      decide (h = .UConst (nm s.name) (s.toDef D).ty) && match s.params with
      | [(_, A)] => invTyB D A && decide (__smtx_typeof u = trT D A) &&
          decide (__smtx_typeof u ≠ .None)
      | _ => false
  | _ => false

/-- The calls of `cands` of functions whose calls give values (`totalFns`), under any guard. -/
def totalCalls (r : TermSteps) (cands : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  cands.filter (totalCall (dataOf r) (sigsR r) (totalFns (dataOf r) (funEqs r)))

/-- The type is that of the sets of integers. -/
def isIntSet : Option Ty → Bool
  | some (.SetType .IntegerType) => true
  | _ => false

/-- The type is that of the integers. -/
def isIntTy : Option Ty → Bool
  | some .IntegerType => true
  | _ => false

/-- The expression is an integer: integer literals and variables, and their sums, differences
and products. -/
def intE (Γ : List (Id × Ty)) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable y => isIntTy (Γ.lookup y)
  | .Plus a b | .Minus a b | .Times a b => intE Γ a && intE Γ b
  | _ => false

/-- The body `e` gives a value wherever the variables of `Γ` have values of their types: it is
made of literals, variables, integer arithmetic and comparisons, Boolean operators and conditions,
and tests that an integer is in a variable of a type of sets of integers. -/
def flatB (Γ : List (Id × Ty)) : Expr → Bool
  | .BooleanLiteral _ | .IntegerLiteral _ => true
  | .Variable y => (Γ.lookup y).isSome
  | .Plus a b | .Minus a b | .Times a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => intE Γ a && intE Γ b && flatB Γ a && flatB Γ b
  | .Not a => flatB Γ a
  | .And es => es.attach.all fun ⟨e, _⟩ => flatB Γ e
  | .Or es => es.attach.all fun ⟨e, _⟩ => flatB Γ e
  | .IfExpr g t f => flatB Γ g && flatB Γ t && flatB Γ f
  | .ElementOfSet a (.Variable y) => flatB Γ a && isIntSet (Γ.lookup y)
  | _ => false

/-- The functions of the equations `eqs` whose bodies `flatB` accepts: their calls give values wherever
their arguments have values. -/
def flatFns (eqs : List Equation) : List Id :=
  (eqs.filter fun e => flatB (sigOf e).params (bodyOf e) && e.unfolds).map fun e => (sigOf e).name

/-- `(g, c)` is a call `c` of a function of `fs` of `flatFns`, at arguments of the types of its
parameters. -/
def flatCall (D : List Data) (S : List Sig) (fs : List Id) (q : SmtTerm × SmtTerm) : Bool :=
  S.any fun s => fs.contains s.name &&
    decide (q.2 = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs q.2)) &&
    (smtArgs q.2).length == s.params.length &&
    ((smtArgs q.2).zip s.params).all fun (u, (_, A)) => invTyB D A &&
      decide (__smtx_typeof u = trT D A) && decide (__smtx_typeof u ≠ .None)

/-- The calls of `cands` of functions of `flatFns`, under any guard. -/
def flatCalls (r : TermSteps) (cands : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  cands.filter (flatCall (dataOf r) (sigsR r) (flatFns (funEqs r)))

/-- The condition `q` of an assumption gets a Boolean value wherever its variables have values:
a Boolean literal, or a comparison of an integer of `totalB` with an integer literal, maybe
negated. -/
def condB : Expr → Bool
  | .BooleanLiteral _ => true
  | .Not a => condB a
  | .Equals a (.IntegerLiteral _) | .LessThan a (.IntegerLiteral _)
  | .GreaterThan a (.IntegerLiteral _) | .LessEquals a (.IntegerLiteral _)
  | .GreaterEquals a (.IntegerLiteral _) => totalB a
  | _ => false

/-- The body of the equation `e`, of one parameter, is an assumption of a condition of `condB`
on a body of `totalB` of the integers or the Booleans; the condition and the body. -/
def condBody (e : Equation) : Option (Id × Ty × Expr) :=
  match (sigOf e).params, bodyOf e with
  | [(x, A)], .Assume q b =>
    if condB q && totalB b && intBool (sigOf e).ret && e.unfolds then
      some (x, A, q) else none
  | _, _ => none

/-- The literals that the activation literal `d` makes known make the condition of the equation
`e` (`condBody`) true at the argument `u`, a term of the type of its parameter. -/
def Paths.condAt (p : Paths) (D : List Data) (S : List Sig) (d u : SmtTerm) (e : Equation) :
    Bool :=
  match condBody e with
  | some (_, A, c) =>
    invTyB D A && decide (__smtx_typeof u = trT D A) && decide (__smtx_typeof u ≠ .None) &&
      paramsB e.params [u] &&
      decide (red (p.under d) (substSmt (bindParams e.params [u])
        (tr D S (sigOf e).params c)) = .Boolean true)
  | none => false

/-- The body of the equation `e`, of one parameter, is the call of the function of `e'`, of a
parameter of the same type, the integers or the Booleans, at it. -/
def callsThrough (e e' : Equation) : Bool :=
  match (sigOf e).params, (sigOf e').params, bodyOf e with
  | [(x, A)], [(_, A')], .FunctionInvocation g [] [.Variable y] =>
    y == x && g == (sigOf e').name && (match A, A' with
      | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
      | _, _ => false) && e.unfolds
  | _, _, _ => false

/-- The activation literal `d` makes the call `c` give a value: `c` is a call of a function of
`eqs` whose body is an assumption that gives a value where its condition holds (`condBody`), or
the call at its parameter of such a function, and the literals that `d` makes known make the
condition true at the argument (`Paths.condAt`). -/
def Paths.condGuards (p : Paths) (D : List Data) (S : List Sig) (eqs : List Equation)
    (q : SmtTerm × SmtTerm) : Bool :=
  decide (__smtx_typeof q.1 = .Bool) && match q.2 with
  | .Apply h u => eqs.any fun e =>
    decide (h = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
      (p.condAt D S q.1 u e || eqs.any fun e' => callsThrough e e' && p.condAt D S q.1 u e')
  | _ => false

/-- The calls of `cands` that their guards make give values (`Paths.condGuards`). -/
def condCalls (r : TermSteps) (p : Paths) (cands : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  cands.filter (p.condGuards (dataOf r) (sigsR r) (funEqs r))

/-- The subterms of `t`. -/
def eoSubterms : Term → List Term
  | t@(.Apply f a) => t :: (eoSubterms f ++ eoSubterms a)
  | t => [t]

/-- The head of the left side of the equation `e`, as a term of Eo. -/
def eqHeadE (e : Equation) : Option Term :=
  match e.term with
  | .Apply (.Apply (.UOp .eq) (.Apply h _)) _ => some h
  | _ => none

/-- The heads that `foldOf` tries, each with its translation: those of the equations of `eqs` of
the functions of `fs`. -/
def foldHeads (eqs : List Equation) (D : List Data) (S : List Sig) (fs : List Id) :
    List (Term × SmtTerm) :=
  eqs.filterMap fun e => match eqHeadE e with
    | some hE =>
      let h := smtHead (lhsOf e)
      if S.any fun s => fs.contains s.name && decide (h = .UConst (nm s.name) (s.toDef D).ty) then
        some (hE, h)
      else none
    | none => none

/-- The definition `d`, `(= v rhs)`, gives `v` the unfolding `rhs` of a call of a function of
`fs`, whose calls give values (`totalCall`), with a head of `hs`: the binding of `v` to the call,
and `v` with the call as terms of Eo. -/
def foldOf (eqs : List Equation) (hs : List (Term × SmtTerm)) (D : List Data) (S : List Sig)
    (fs : List Id) (d : Term) : Option ((native_String × SmtType × SmtTerm) × (Term × Term)) :=
  match d with
  | .Apply (.Apply (.UOp .eq) v) rhsE =>
    match defBinding d with
    | some (s, T, rhsS) =>
      (eoSubterms rhsE).findSome? fun a => hs.findSome? fun (hE, h) =>
        let lhs := SmtTerm.Apply h (__eo_to_smt a)
        if decide (__eo_to_smt (.Apply hE a) = lhs) && decide (__smtx_typeof lhs ≠ .None) &&
            decide (__smtx_typeof lhs ≠ .RegLan) && totalCall D S fs (.Boolean true, lhs) &&
            guardedEq0 eqs [(.Boolean true, lhs)] (.Boolean true) lhs rhsS then
          some ((s, T, lhs), (v, .Apply hE a))
        else none
    | none => none
  | _ => none

/-- The terms of `ts`, each once. -/
def distinctTerms (ts : List Term) : List Term :=
  (ts.foldl (fun (q : Std.HashSet Term × List Term) t =>
    if q.1.contains t then q else (q.1.insert t, t :: q.2)) ({}, [])).2

/-- The definitions of `ds` that `foldOf` folds, each with what it gives. -/
def foldTable (eqs : List Equation) (hs : List (Term × SmtTerm)) (D : List Data) (S : List Sig)
    (fs : List Id) (ds : List Term) :
    List (Term × ((native_String × SmtType × SmtTerm) × (Term × Term))) :=
  ds.filterMap fun d => (foldOf eqs hs D S fs d).map (d, ·)

/-- What the table `tbl` of `foldTable` gives the definition `d`. -/
def foldLook (tbl : List (Term × ((native_String × SmtType × SmtTerm) × (Term × Term))))
    (d : Term) : Option ((native_String × SmtType × SmtTerm) × (Term × Term)) :=
  (tbl.find? fun q => decide (q.1 = d)).map (·.2)

/-- `substitutedE`, with the symbols that the definitions of an instance give the unfolding of a
call of a function whose calls give values (`foldOf`) in place as the call. The instances share
most of their definitions, so `foldOf` runs once on each of them (`foldTable`). -/
def foldedE (r : TermSteps) : List (Term × SmtTerm × Term) :=
  let D := dataOf r
  let fs := totalFns D (funEqs r)
  if fs.isEmpty then [] else
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  let eqs := (pathsOf r).eqs
  let tbl := foldTable eqs (foldHeads eqs D (sigsR r) fs) D (sigsR r) fs
    (distinctTerms (r.instances.flatMap fun (defs, _) => (defs ++ r.typingCalls).filter ctx.contains))
  r.instances.flatMap fun (defs, cs) =>
    let ds := (defs ++ r.typingCalls).filter ctx.contains
    let fo := ds.filterMap (foldLook tbl)
    if fo.isEmpty then [] else
    let σ := fo.map (·.1) ++ ds.filterMap defBinding
    let ρ := fo.map (·.2) ++ ds.filterMap fun d => match d with
      | .Apply (.Apply (.UOp .eq) v) rhs => some (v, rhs)
      | _ => none
    (cs.filter fun c => substB σ (__eo_to_smt c)).map fun c =>
      (c, subst2 σ (__eo_to_smt c), replaceConsts ρ c)

/-- The candidates of `guardedCalls`: the guarded calls of the facts and of the clauses of the
instances. -/
def callCands (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  r.facts.filterMap (fun t => candOf (__eo_to_smt t)) ++
    (substituted r).filterMap fun q => candOf q.2

/-- The function that the body of the equation `e`, of one parameter, calls at it, where the
body is that call. -/
def fwdOf (e : Equation) : Option Id :=
  match (sigOf e).params, bodyOf e with
  | [(x, _)], .FunctionInvocation g [] [.Variable y] =>
    if y == x && e.unfolds then some g else none
  | _, _ => none

/-- The call `c` gives a value where the guard `d` holds: it is one of a function of `eqs` whose
body calls a function `g` at its parameter (`fwdOf`), and the call `c'` of `g` at the same
argument gives a value there: `J` has it under a guard that `d` makes known, evaluation goes
through it under the literals that `d` makes known (`reachedBy`), or it is such a call itself, up
to `n` times over. -/
def Paths.fwdCalled (p : Paths) (D : List Data) (S : List Sig) (eqs : List Equation)
    (J : List (SmtTerm × SmtTerm)) (d : SmtTerm) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, .Apply h u => eqs.any fun e =>
    decide (h = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) && match fwdOf e with
      | some g => match findSig S g with
        | some s => !s.app &&
          ((J.any fun q' => decide (q'.2 = .Apply (.UConst (nm s.name) (s.toDef D).ty) u) &&
              (decide (q'.1 = d) || decide ((q'.1, true) ∈ p.under d))) ||
            reachedBy p.eqs p.base p.alls J (p.under d) (.Apply (.UConst (nm s.name) (s.toDef D).ty) u) ||
            p.fwdCalled D S eqs J d n (.Apply (.UConst (nm s.name) (s.toDef D).ty) u))
        | none => false
      | none => false
  | _ + 1, _ => false

/-- The call `q.2` gives a value where its guard `q.1` holds (`Paths.fwdCalled`). -/
def Paths.fwdGuards (p : Paths) (D : List Data) (S : List Sig) (eqs : List Equation)
    (J : List (SmtTerm × SmtTerm)) (q : SmtTerm × SmtTerm) : Bool :=
  p.fwdCalled D S eqs J q.1 4 q.2

/-- The calls of `cands` that give values as calls of `J` do (`Paths.fwdGuards`), `n` times
over, after `J`. -/
def fwdIter (r : TermSteps) (p : Paths) (cands : List (SmtTerm × SmtTerm)) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, J => J
  | n + 1, J => fwdIter r p cands n
    (J ++ cands.filter (p.fwdGuards (dataOf r) (sigsR r) (funEqs r) J))

/-- The functions of `eqs` whose bodies call a function at their parameter (`fwdOf`), each with that
function, as `Paths.fwdCalled` looks them up. -/
def fwdHeads (D : List Data) (S : List Sig) (eqs : List Equation) : List (SmtTerm × SmtTerm) :=
  eqs.filterMap fun e => match fwdOf e with
    | some g => match findSig S g with
      | some s => if s.app then none else
        some (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty, .UConst (nm s.name) (s.toDef D).ty)
      | none => none
    | none => none

/-- `Paths.fwdCalled`, of the functions `T` (`fwdHeads`). -/
def Paths.fwdCalledT (p : Paths) (T J : List (SmtTerm × SmtTerm)) (d : SmtTerm) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, .Apply h u => T.any fun t => decide (h = t.1) &&
      ((J.any fun q' => decide (q'.2 = .Apply t.2 u) &&
          (decide (q'.1 = d) || decide ((q'.1, true) ∈ p.under d))) ||
        reachedBy p.eqs p.base p.alls J (p.under d) (.Apply t.2 u) ||
        p.fwdCalledT T J d n (.Apply t.2 u))
  | _ + 1, _ => false

omit [FunTyping] [FunCodes] in
theorem Paths.fwdCalledT_eq (p : Paths) (D : List Data) (S : List Sig) (eqs : List Equation)
    (J : List (SmtTerm × SmtTerm)) (d : SmtTerm) : ∀ (n : Nat) (c : SmtTerm),
    p.fwdCalledT (fwdHeads D S eqs) J d n c = p.fwdCalled D S eqs J d n c
  | 0, _ => by simp only [Paths.fwdCalledT, Paths.fwdCalled]
  | n + 1, c => by
    by_cases hc : ∃ h u, c = .Apply h u
    · obtain ⟨h, u, rfl⟩ := hc
      simp only [Paths.fwdCalledT, Paths.fwdCalled, fwdHeads, List.any_filterMap]
      congr 1
      funext e
      cases fwdOf e with
      | none => simp
      | some g =>
        cases hs : findSig S g with
        | none => simp [hs]
        | some s =>
          cases ha : s.app with
          | true => simp [hs, ha]
          | false =>
            have ih := Paths.fwdCalledT_eq p D S eqs J d n
            simp only [fwdHeads] at ih
            simp [hs, ha, ih]
    · rw [Paths.fwdCalledT, Paths.fwdCalled] <;> exact fun h u e => hc ⟨h, u, e⟩

/-- `fwdIter`, of the functions `T` (`fwdHeads`). -/
def fwdIterW (T : List (SmtTerm × SmtTerm)) (p : Paths) (cands : List (SmtTerm × SmtTerm)) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, J => J
  | n + 1, J => fwdIterW T p cands n (J ++ cands.filter fun q => p.fwdCalledT T J q.1 4 q.2)

/-- `fwdIter`, reading the datatypes, the signatures and the equations once. -/
def fwdIterOnce (r : TermSteps) (p : Paths) (cands : List (SmtTerm × SmtTerm)) (n : Nat)
    (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  fwdIterW (fwdHeads (dataOf r) (sigsR r) (funEqs r)) p cands n J

omit [FunTyping] [FunCodes] in
@[csimp] theorem fwdIter_eq_once : @fwdIter = @fwdIterOnce := by
  funext r p cands n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext J
    simp only [fwdIterOnce, fwdIterW, Paths.fwdCalledT_eq]
    exact congrFun ih _

/-- The calls `J`, and those that the activation literals guard on the paths `p`, among those of
the facts of `r` and of the clauses of its instances, those of functions whose calls give values,
those whose assumptions hold under their guards, and those of functions that call these at their
parameters. -/
def guardedCallsOn (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let cands := callCands r
  fwdIter r p cands 3
    (p.calls cands J ++ totalCalls r cands ++ condCalls r p cands ++ flatCalls r cands)

/-- `guardedCallsOn` the paths of the steps of `r`, where every target means its blockers. -/
def guardedCalls (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  guardedCallsOn r (pathsOf r) []

/-- The applications in the term `t` that are not under a binder, those of its assumptions (the
conditions that `backG` reads so) included. -/
def appTerms (t : SmtTerm) : List SmtTerm :=
  (subterms t).filter fun | .Apply _ _ => true | _ => false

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

/-- `assumesBody`, reading the types of the arguments last. -/
def assumesBodyLate (D : List Data) (S : List Sig) (eqs : List Equation)
    (K : List (SmtTerm × Bool)) (ψ c' : SmtTerm) : Bool :=
  eqs.any fun e => decide (smtHead (lhsOf e) = smtHead c') &&
    (assumesW D S (sigOf e).params (substSmt (bindParams e.params (smtArgs c'))) K ψ (bodyOf e) &&
      (noBinder ψ && paramsB e.params (smtArgs c')))

omit [FunTyping] [FunCodes] in
@[csimp] theorem assumesBody_eq_late : @assumesBody = @assumesBodyLate := by
  funext D S eqs K ψ c'
  simp only [assumesBody, assumesBodyLate, Bool.and_assoc]
  congr
  funext e
  rw [Bool.and_left_comm (paramsB _ _), Bool.and_comm (paramsB _ _)]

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
            smtNoReal T && paramsB ((s, T) :: e.params) (.UConst kc.1 kc.2 :: smtArgs c') &&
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

mutual
/-- The value of the predicate `e` where the variables have the values `ρ`: of comparisons of
integers, negations, conjunctions and literals, as `peval`. -/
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
  | .Plus a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.IntV (m + k))
    | _, _ => none
  | .Minus a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.IntV (m - k))
    | _, _ => none
  | .Times a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.IntV (m * k))
    | _, _ => none
  | .Equals a b => match pevalE ρ a, pevalE ρ b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (decide (m = k)))
    | some (.BoolV m), some (.BoolV k) => some (.BoolV (m == k))
    | _, _ => none
  | .Implies a b => match pevalE ρ a, pevalE ρ b with
    | some (.BoolV c), some (.BoolV d) => some (.BoolV (!c || d))
    | _, _ => none
  | .And es => pevalAnd ρ es
  | .Or es => pevalOr ρ es
  | .IfExpr c a b => match pevalE ρ c with
    | some (.BoolV true) => pevalE ρ a
    | some (.BoolV false) => pevalE ρ b
    | _ => none
  | .Assume c a => match pevalE ρ c with
    | some (.BoolV true) => pevalE ρ a
    | _ => none
  | _ => none

/-- The value of the conjunction of `es` where the variables have the values `ρ`: where each
conjunct has a Boolean value. -/
def pevalAnd (ρ : List (Id × Value)) : List Expr → Option Value
  | [] => some (.BoolV true)
  | e :: es => match pevalE ρ e, pevalAnd ρ es with
    | some (.BoolV c), some (.BoolV d) => some (.BoolV (c && d))
    | _, _ => none

/-- The value of the disjunction of `es` where the variables have the values `ρ`: where each
disjunct has a Boolean value. -/
def pevalOr (ρ : List (Id × Value)) : List Expr → Option Value
  | [] => some (.BoolV false)
  | e :: es => match pevalE ρ e, pevalOr ρ es with
    | some (.BoolV c), some (.BoolV d) => some (.BoolV (c || d))
    | _, _ => none
end

mutual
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
  | .Plus a b => .plus (trP σ a) (trP σ b)
  | .Minus a b => .neg (trP σ a) (trP σ b)
  | .Times a b => .mult (trP σ a) (trP σ b)
  | .Equals a b => .eq (trP σ a) (trP σ b)
  | .Implies a b => .imp (trP σ a) (trP σ b)
  | .And es => trPAnd σ es
  | .Or es => trPOr σ es
  | .IfExpr c a b => .ite (trP σ c) (trP σ a) (trP σ b)
  -- the value of an assumption is that of its body, where it holds (`pevalE`)
  | .Assume _ a => trP σ a
  | _ => .Boolean false

/-- The term of the conjunction of `es`, as `andT`. -/
def trPAnd (σ : List (Id × SmtTerm)) : List Expr → SmtTerm
  | [] => .Boolean true
  | e :: es => .and (trP σ e) (trPAnd σ es)

/-- The term of the disjunction of `es`. -/
def trPOr (σ : List (Id × SmtTerm)) : List Expr → SmtTerm
  | [] => .Boolean false
  | e :: es => .or (trP σ e) (trPOr σ es)
end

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

/-- A step of a path of selections from a value: the component `j` of a tuple, or the field `j`
of the constructor `i` of the datatype `s`. -/
inductive SelStep where
  | tup (j : Nat)
  | adt (s : Id) (i j : Nat)

/-- The term down the path `ps` of selections from the term `t` of type `A`, with its type: the
selectors of the components of tuples, and of the fields of constructors of datatypes that have
one only or whose tester the literals `K` make true. -/
def pathT (D : List Data) (K : List (SmtTerm × Bool)) : Ty → List SelStep → SmtTerm →
    Option (SmtTerm × Ty)
  | A, [], t => some (t, A)
  | .TupleType Ts, .tup j :: ps, t =>
    match findTuple D (trTs D Ts) with
    | some d => match Ts[j]? with
      | some B => pathT D K B ps (.Apply (.DtSel (nm d.name) d.decl 0 j) t)
      | none => none
    | none => none
  | .ADTType a [], .adt s i j :: ps, t =>
    if s = a then match findData D a with
      | some d => match d.ctors[i]? with
        | some (_, fs) => match fs[j]? with
          | some (_, B) =>
            if d.ctors.length = 1 ∨ known K (.Apply (.DtTester (nm a) d.decl i) t) = some true then
              pathT D K B ps (.Apply (.DtSel (nm a) d.decl i j) t)
            else none
          | none => none
        | none => none
      | none => none
    else none
  | _, _ :: _, _ => none

/-- A refinement of the results of the function `g` at an applied code: of its calls to values of
its parameters `xs` that give the value `y`, the predicate `p` holds, where the value of the
parameter `x` is that of the variable `z` of the query, or that of a call of the first function of
`hs` whose first argument is that of a call of the next one, and so on down to the value of `z`
(or of the path `zp` of selections from it):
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
  /-- The components of the arguments that are tuples that the predicates mention, as
  variables: `(n, x, j)` names `n` the component `j` of the argument of `x`. -/
  sels : List (Id × Id × Nat) := []
  /-- The path of selections from the value of `z` to the base of the chain. -/
  zp : List SelStep := []

/-- The term of a component of an argument (`AppRef.sels`). -/
def selT1 (σx : List (Id × SmtTerm)) : Id × Id × Nat → Option (Id × SmtTerm)
  | (n, x, j) => (σx.lookup x).bind fun u => match __smtx_typeof u with
    | .Datatype s dd => some (n, .Apply (.DtSel s dd 0 j) u)
    | _ => none

/-- The terms of the components `sels` of the terms `σx` of the arguments: their selectors, of
the datatypes of the tuples of the arguments. -/
def selTermsA (sels : List (Id × Id × Nat)) (σx : List (Id × SmtTerm)) : List (Id × SmtTerm) :=
  sels.filterMap (selT1 σx)

/-- The names of the components `sels` are fresh, and the arguments of their parameters are
terms of some sort. -/
def selsOk (sels : List (Id × Id × Nat)) (σx : List (Id × SmtTerm)) (avoid : List Id) : Bool :=
  decide (sels.map (·.1)).Nodup && sels.all fun (n, x, _) => decide (n ∉ avoid) &&
    match σx.lookup x with
    | some u => decide (__smtx_typeof u ≠ .None)
    | none => false

/-- The constants of the variables of the query that `os` names. -/
def outerTerms (D : List Data) (Γ : List (Id × Ty)) (os : List (Id × Id)) :
    List (Id × SmtTerm) :=
  os.map fun o => (o.1, match Γ.lookup o.2 with
    | some T => SmtTerm.UConst (nm o.2) (trT D T)
    | none => .Boolean false)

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
    (Γ : List (Id × Ty)) (z : Id) (zp : List SelStep) : List Id → SmtTerm → Bool
  | [], u => match Γ.lookup z with
    | some A => match pathT D K A zp (.UConst (nm z) (trT D A)) with
      | some (t, _) => decide (u = t) || decide (known K (.eq t u) = some true)
      | none => false
    | none => false
  | h :: hs, u =>
    (match smtHead u with
      | .UConst f _ => decide (f = nm h)
      | _ => false) && reach u &&
    match smtArgs u with
    | zc :: _ => chainB reach K D Γ z zp hs zc
    | [] => false

/-- `φ` is `(=> g ψ)`, where `ψ` is the refinement of `Ra` of the result of a call `c`, which a
definition `(= d c)` names, that the evaluation goes through under the literals that `g` makes
known, whose argument of the parameter of the refinement is the constant of its variable of the
query `Γ`, or a chain of calls of its functions down to it, which the evaluation goes through too
(`chainB`, `refForm`). -/
def Paths.refinedA (p : Paths) (D : List Data) (_S : List Sig) (Γ : List (Id × Ty))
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
          | some u => chainB (reachedBy p.eqs p.base p.alls J (p.under g)) (p.under g) D Γ e.z e.zp e.hs u
          | none => false) &&
        e.os.all (fun o => (Γ.lookup o.2).isSome) &&
        selsOk e.sels (e.xs.zip us) (e.y :: e.xs ++ e.os.map (·.1)) &&
        domForm (p.under g) d.1
          (trP ((selTermsA e.sels (e.xs.zip us) ++ e.xs.zip us) ++ (e.y, d.2) :: outerTerms D Γ e.os) e.p)
          (trP ((selTermsA e.sels (e.xs.zip us) ++ e.xs.zip us) ++ (e.y, d.1) :: outerTerms D Γ e.os) e.p)
          (e.d.map (trP ((selTermsA e.sels (e.xs.zip us) ++ e.xs.zip us) ++ outerTerms D Γ e.os))) ψ &&
        reachedBy p.eqs p.base p.alls J (p.under g) d.2
  | _ => false

/-- `φ` is `(=> g ψ)`, where `ψ` is an assumption that the evaluation of an expression of the
query `qs` goes through, or that a divisor of it is not zero, under the literals that `g` makes
known, and whose quantifiers of that term can't get stuck (`qSafeB`). Unless the program has no refinements (`plain`), `ψ` is not a quantifier, whose term
agrees with it only there. -/
def Paths.assumedQuery (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (plain : Bool) : SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      (plain && qNoReal ψ || !isQuant ψ) && qs.any fun q =>
        assumesW D S Γ (fun t => t) (p.under g) ψ q && qSafeB D S Γ q ψ
  | _ => false

/-- `Paths.assumedQuery`, reading the literals that `g` makes known once. -/
def Paths.assumedQueryOnce (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (plain : Bool) : SmtTerm → Bool
  | .imp g ψ =>
    decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      (plain && qNoReal ψ || !isQuant ψ) &&
        (let K := p.under g
         qs.any fun q => assumesW D S Γ (fun t => t) K ψ q && qSafeB D S Γ q ψ)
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

mutual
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
  | .Plus a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.IntV (m + k))
    | _, _ => none
  | .Minus a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.IntV (m - k))
    | _, _ => none
  | .Times a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.IntV (m * k))
    | _, _ => none
  | .Equals a b => match peval y w a, peval y w b with
    | some (.IntV m), some (.IntV k) => some (.BoolV (decide (m = k)))
    | some (.BoolV m), some (.BoolV k) => some (.BoolV (m == k))
    | _, _ => none
  | .Implies a b => match peval y w a, peval y w b with
    | some (.BoolV c), some (.BoolV d) => some (.BoolV (!c || d))
    | _, _ => none
  | .And es => pevalAndV y w es
  | .Or es => pevalOrV y w es
  | .IfExpr c a b => match peval y w c with
    | some (.BoolV true) => peval y w a
    | some (.BoolV false) => peval y w b
    | _ => none
  | .Assume c a => match peval y w c with
    | some (.BoolV true) => peval y w a
    | _ => none
  | _ => none

/-- `peval` of a conjunction. -/
def pevalAndV (y : Id) (w : Value) : List Expr → Option Value
  | [] => some (.BoolV true)
  | e :: es => match peval y w e, pevalAndV y w es with
    | some (.BoolV c), some (.BoolV d) => some (.BoolV (c && d))
    | _, _ => none

/-- `peval` of a disjunction. -/
def pevalOrV (y : Id) (w : Value) : List Expr → Option Value
  | [] => some (.BoolV false)
  | e :: es => match peval y w e, pevalOrV y w es with
    | some (.BoolV c), some (.BoolV d) => some (.BoolV (c || d))
    | _, _ => none
end

/-! ## Instances at ground terms -/

/-- The type of `D` of the sort `U`, of the types of quantifiers. -/
def tyOfD (D : List Data) : SmtType → Option Ty
  | .Int => some .IntegerType
  | .Bool => some .BooleanType
  | .Real => some .RealType
  | .Seq .Char => some .StringType
  | .Set A => (tyOfD D A).map .SetType
  | .Map A B => match tyOfD D A, tyOfD D B with
    | some A', some B' => some (.MapType A' B')
    | _, _ => none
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

/-- The values of a type of a quantifier are determined to be of the type whatever the values of
the variables. -/
theorem has_type_vars_det {O : Oracle} {P : Program} {tys : List TypeBinding}
    (vs vs' : List Binding) (v : Value) {A : Ty} (hA : flatTy A = true) {β : Bool}
    (h : O.DetC QEquiv.SQ (.has_type P (Env.Env tys vs') v A) β) :
    O.DetC QEquiv.SQ (.has_type P (Env.Env tys vs) v A) β :=
  h.of_rhs fun qa => by
    cases A <;> simp only [flatTy] at hA <;> (try cases hA) <;> rfl

mutual
/-- The types whose typing reads no variable and no type binding: the primitive types, the
datatypes without type arguments, and sets, maps and tuples of these (`fixedTy_closed`). -/
def fixedTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | .ADTType _ targs => targs.isEmpty
  | .SetType A => fixedTy A
  | .MapType A B => fixedTy A && fixedTy B
  | .TupleType Ts => fixedTys Ts
  | _ => false
/-- `fixedTy` of each type. -/
def fixedTys : List Ty → Bool
  | [] => true
  | T :: Ts => fixedTy T && fixedTys Ts
end

theorem fixedTy_ne_fun {A : Ty} (h : fixedTy A = true) : ∀ As B, A ≠ .FunctionType As B := by
  intro As B hA; subst hA; simp [fixedTy] at h

theorem flatTy_fixedTy {A : Ty} (h : flatTy A = true) : fixedTy A = true := by
  cases A <;> simp_all [flatTy, fixedTy]

mutual
/-- A type of `fixedTy` matches itself under any type bindings and pairing, pairing no variable. -/
theorem fixedTy_closed : ∀ {A : Ty}, fixedTy A = true → ∀ ta tb rho, pair_type ta tb rho A A = some []
  | .IntegerType, _, ta, tb, rho | .BooleanType, _, ta, tb, rho | .RealType, _, ta, tb, rho
  | .StringType, _, ta, tb, rho | .BVType _ _, _, ta, tb, rho => by
    rw [Inox.Equivalent.pair_type_shape (by intro x h; cases h) (by simp [bound])]
    simp [pair_shape]
  | .ADTType n targs, h, ta, tb, rho => by
    simp only [fixedTy, List.isEmpty_iff] at h
    subst h
    rw [Inox.Equivalent.pair_type_shape (by intro x h; cases h) (by simp [bound])]
    simp [pair_shape, pair_types]
  | .SetType A, h, ta, tb, rho => by
    rw [Inox.Equivalent.pair_type_shape (by intro x h; cases h) (by simp [bound])]
    simp only [pair_shape]
    exact fixedTy_closed (A := A) (by simpa [fixedTy] using h) ta tb rho
  | .MapType A B, h, ta, tb, rho => by
    simp only [fixedTy, Bool.and_eq_true] at h
    rw [Inox.Equivalent.pair_type_shape (by intro x h; cases h) (by simp [bound])]
    simp [pair_shape, fixedTy_closed h.1 ta tb rho, fixedTy_closed h.2 ta tb rho]
  | .TupleType Ts, h, ta, tb, rho => by
    rw [Inox.Equivalent.pair_type_shape (by intro x h; cases h) (by simp [bound])]
    simp only [pair_shape]
    exact fixedTys_closed (Ts := Ts) (by simpa [fixedTy] using h) ta tb rho
/-- `fixedTy_closed` of each type. -/
theorem fixedTys_closed : ∀ {Ts : List Ty}, fixedTys Ts = true → ∀ ta tb rho, pair_types ta tb rho Ts Ts = some []
  | [], _, _, _, _ => by simp [pair_types]
  | T :: Ts, h, ta, tb, rho => by
    simp only [fixedTys, Bool.and_eq_true] at h
    simp [pair_types, fixedTy_closed h.1 ta tb rho, fixedTys_closed h.2 ta tb rho]
end

/-- The types of `tyOfD` are of `fixedTy`. -/
theorem tyOfD_fixed {D : List Data} : ∀ {T : SmtType} {A : Ty}, tyOfD D T = some A → fixedTy A = true
  | .Int, _, h | .Bool, _, h | .Real, _, h => by cases h; rfl
  | .Set U, A, h => by
    simp only [tyOfD, Option.map_eq_some_iff] at h
    obtain ⟨A', hA', rfl⟩ := h
    simpa [fixedTy] using tyOfD_fixed hA'
  | .Map U V, A, h => by
    simp only [tyOfD] at h
    split at h
    · next A' B' hA hB =>
      cases h
      simp [fixedTy, tyOfD_fixed hA, tyOfD_fixed hB]
    · cases h
  | .Datatype s _, A, h => by
    simp only [tyOfD] at h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · cases h; rfl
  | .Seq X, _, h => by cases X <;> first | (cases h; rfl) | simp [tyOfD] at h
  | .None, _, h | .BitVec _, _, h | .Char, _, h | .RegLan, _, h | .TypeRef _, _, h
  | .USort _, _, h | .FunType _ _, _, h | .DtcAppType _ _, _, h => by simp [tyOfD] at h

/-- The typing of a value at a type of `fixedTy` is determined alike in any environments: the
questions are equivalent (`QEquiv.QE.has_type`), as the type reads no variable. -/
theorem has_type_det_env {O : Oracle} (hTW : O.Answered) {P : Program} {ta tb : List TypeBinding}
    (v1 v2 : List Binding) (v : Value) {A : Ty} (hA : fixedTy A = true) {β : Bool}
    (h : O.DetC QEquiv.SQ (.has_type P (Env.Env ta v1) v A) β) :
    O.DetC QEquiv.SQ (.has_type P (Env.Env tb v2) v A) β :=
  h.inv hTW.rhs_sq (.inr (.step (QEquiv.QE.has_type (Inox.Equivalent.eqv_refl v)
    ⟨ta, tb, v1, v2, [], rfl, rfl, [], fixedTy_closed hA ta tb [], fun x y qs hq hm => by
      simp only [pair_var, Option.some.injEq] at hq
      subst hq
      exact absurd (hm _ List.mem_cons_self) List.not_mem_nil⟩)))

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

/-- `A` and `B` are the same type (`tyBeq`). The data types `D` are no longer used. -/
@[irreducible] def tyEqB (_ : List Data) (A B : Ty) : Bool := tyBeq A B

theorem tyEqB_eq {D : List Data} {A B : Ty} (h : tyEqB D A B = true) : A = B := by
  unfold tyEqB at h; exact tyBeq_eq A B h

/-- `tyEqB` of the types of two lists. -/
@[irreducible] def tysEqB (_ : List Data) (As Bs : List Ty) : Bool := tysBeq As Bs

theorem tysEqB_eq {D : List Data} {As Bs : List Ty} (h : tysEqB D As Bs = true) : As = Bs := by
  unfold tysEqB at h; exact tysBeq_eq As Bs h

end Inox.Bridge
