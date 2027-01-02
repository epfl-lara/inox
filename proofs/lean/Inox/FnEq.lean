/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
public import Inox.Bridge.Props
public import Inox.Lowered.SubstA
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
# The expressions of the query that compare function values

An equality of two function values is stuck in the semantics, which compares closures by the
proposition `ext_equal`, and so is a call of a function that says where the applications of
function values fail (`Sig.fail`), which evaluation never answers. `hasFnEq` says that an
expression of the query has such an equality or such a call where the reading `QH` of
`Inox/Bridge/Props.lean` takes it (under negations, connectives, conditionals and assumptions). The
solver's own literals that are expressions equal to themselves (`reflQ`) hold of its terms, but where
the expression has no value (a division by zero, or a field of another constructor) it is stuck in
the semantics. Such expressions (`qhOnly`) may not evaluate, and hold in that reading
instead. The facts of the reached calls are about the expressions of the query that evaluate, so
they leave out these expressions (`queryEv`) and the base clauses that are their terms
(`baseEv`). They keep, though, the terms of the conjuncts of these expressions that are neither
connectives, equalities of function values nor such calls (`atomsQ`, `conjEv`): where the expression holds in
the reading `QH`, such a conjunct evaluates to `true` (`atomsQ_qh` of `Inox/PropQuery.lean`), so
the calls that it reaches give values.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- Whether `T` is the type of the Booleans. -/
def boolTyE : Ty → Bool
  | .BooleanType => true
  | _ => false

theorem boolTyE_iff {T : Ty} : boolTyE T = true ↔ T = .BooleanType := by
  cases T <;> simp [boolTyE]

/-- Expressions of the query that are of the type of the Booleans by their form
(`Inox.Joined.boolQ_tyE`). -/
def boolQ : Expr → Bool
  | .BooleanLiteral _ | .And _ | .Or _ | .Not _ | .Implies _ _ | .Equals _ _ | .LessThan _ _
  | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .ElementOfSet _ _
  | .SubsetOf _ _ => true
  | .IfExpr _ a _ => boolQ a
  | .Assume _ b | .PropAssume _ b => boolQ b
  | _ => false

/-- Whether the function `f` says where the applications of function values fail (`Sig.fail`). -/
def failS (S : List Sig) (f : Id) : Bool :=
  match findSig S f with
  | some s => s.fail
  | none => false

/-- Whether the function `f` says where the applications of the codes of function values fail
(`Sig.codeFail`). -/
def codeFailS (S : List Sig) (f : Id) : Bool :=
  match findSig S f with
  | some s => s.codeFail
  | none => false

/-- Whether `e` has an equality of function values, or the failure of an application of a function
value (`failS`) or of a code of one (`codeFailS`), where `QH` reads it: under negations, connectives, assumptions, conditionals (in
their conditions too) and equalities of expressions of the type of the Booleans. -/
def hasFnEq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Equals a b => arrowTyB (tyE D S Γ a) ||
    boolTyE (tyE D S Γ a) && (hasFnEq D S Γ a || hasFnEq D S Γ b)
  | .Not a => hasFnEq D S Γ a
  | .Implies a b => hasFnEq D S Γ a || hasFnEq D S Γ b
  | .Assume _ b | .PropAssume _ b => hasFnEq D S Γ b
  | .IfExpr c a b => hasFnEq D S Γ c || hasFnEq D S Γ a || hasFnEq D S Γ b
  | .And es => es.attach.any fun ⟨e, _⟩ => hasFnEq D S Γ e
  | .Or es => es.attach.any fun ⟨e, _⟩ => hasFnEq D S Γ e
  | .FunctionInvocation f [] _ => failS S f || codeFailS S f
  | _ => false

/-- Expressions equal to themselves and conjunctions of them and of `true`, with at least one of
them: they hold in the reading `QH`, whether or not they have values. -/
def reflQ : Expr → Bool
  | .Equals a b => Inox.exprBeq a b && selfEqOk a
  | .And es => (es.attach.all fun ⟨e, _⟩ => reflQ e || e matches .BooleanLiteral true) &&
      es.attach.any fun ⟨e, _⟩ => reflQ e
  | _ => false

/-- Whether the expression `q` of the query holds in the reading `QH` rather than as it evaluates:
it has an equality of function values or the failure of an application of one (`hasFnEq`), or it is
an expression equal to itself, or a conjunction of them (`reflQ`), as the solver's own literals are,
which hold of its terms whether or not the expression has a value. An expression equal to itself
inside another, such as the one by which the query evaluates the value of a binding that its body
doesn't read, evaluates with the expression. -/
def qhOnly (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (q : Expr) : Bool :=
  hasFnEq D S Γ q || reflQ q

/-- Whether the expression `q` of the query of `r` holds in the reading `QH` (`qhOnly`). -/
def fnEqOf (r : TermSteps) (q : Expr) : Bool :=
  qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q

/-- `e` is neither a connective, an assumption, a conditional, an equality of Booleans, an equality
of function values nor the failure of an application: it holds or doesn't in the reading `QH` only as it evaluates. -/
def leafQ (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .And _ | .Or _ | .Not _ | .Implies _ _ | .Assume _ _ | .PropAssume _ _
  | .IfExpr _ _ _ => false
  | .Equals a _ => !arrowTyB (tyE D S Γ a) && !boolTyE (tyE D S Γ a)
  | .FunctionInvocation f [] _ => !failS S f
  | _ => true

/-- The conjuncts of `e`, through its conjunctions and the bodies of its assumptions, that are
neither connectives, conditionals, equalities of Booleans, equalities of function values nor
failures of applications, or negations of such, and its assumptions: where `e` holds in the reading `QH`, each of them evaluates
to `true`. -/
def atomsQ (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → List Expr
  | .And es => es.attach.flatMap fun ⟨e, _⟩ => atomsQ D S Γ e
  | .Assume p b => p :: atomsQ D S Γ b
  | .PropAssume p b => .PropAssume p (.BooleanLiteral true) :: atomsQ D S Γ b
  | .Not a => if leafQ D S Γ a then [.Not a] else []
  | .Or _ | .Implies _ _ | .IfExpr _ _ _ => []
  | .Equals a b =>
    if arrowTyB (tyE D S Γ a) || Inox.exprBeq a b || boolTyE (tyE D S Γ a) then [] else [.Equals a b]
  | .FunctionInvocation f [] args => if failS S f then [] else [.FunctionInvocation f [] args]
  | e => [e]

/-- The expression `e` is a conjunction, under assumptions: where it holds, it evaluates to `true`. -/
def endsAnd : Expr → Bool
  | .And _ => true
  | .Assume _ b | .PropAssume _ b => endsAnd b
  | _ => false

/-- The calls that an expression assumes where it has a value, when it is a chain of lets that
ends with the assumption of a call, with the values of the lets substituted in (`subst`): such as
the invariant of a value that the expression builds, as the lowering of a construction under its
invariant has it; and those that the values of the lets assume, such as the invariants of the
fields of that value. -/
def letAsms : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .Let x v b => letAsms n v ++ (letAsms n b).filterMap fun g =>
    match Inox.Simplified.subst x v 1000 g with
    | some (.FunctionInvocation f tps as) => some (.FunctionInvocation f tps as)
    | _ => none
  | _ + 1, .PropAssume (.FunctionInvocation f tps as) _ => [.FunctionInvocation f tps as]
  | _ + 1, _ => []

/-- The calls that the arguments of a call assume where it has a value (`letAsms`). -/
def callAsms : Expr → List Expr
  | .FunctionInvocation _ _ args => args.flatMap (letAsms 100)
  | _ => []

/-- The expressions that hold where the proposition `e` holds: the operands of its conjunctions,
under its assumptions, and the negations of the operands of its negations, as the query of a
proposition has them, with the calls that the arguments of its calls assume (`callAsms`). -/
def propAtoms : Expr → List Expr
  | .PropAnd es => es.attach.flatMap fun ⟨e, _⟩ => propAtoms e
  | .PropAssume _ b => propAtoms b
  | .PropNot a => .Not a :: callAsms a
  | e => e :: callAsms e

/-- The expressions among `pq`, the expressions `qx` of a query that are of `QTy`, that evaluate where the
query holds: those without equalities of
function values, the conjuncts (`atomsQ`) of the others, and those of the conjunctions of `qx` that aren't of
`QTy`, such as one of an equality between a Boolean and a quantifier. -/
def evOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qx pq : List Expr) : List Expr :=
  pq.filter (fun q => !qhOnly D S Γ q) ++
    ((pq.filter (qhOnly D S Γ) ++ qx.filter fun q => (inferQ D S Γ q).isNone && endsAnd q).flatMap
      (atomsQ D S Γ)).filter (fun q => (inferQ D S Γ q).isSome) ++
    ((qx.filter fun q => (inferQ D S Γ q).isNone && !endsAnd q).flatMap propAtoms).filter
      fun q => (inferQ D S Γ q).isSome

/-- Whether `e` is a call of a predicate of `S` on arguments of the fragment. -/
def isPredCall (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .FunctionInvocation f [] args =>
    match findSig S f with
    | some s => s.prop && inferArgs D S Γ args (s.params.map Prod.snd)
    | none => false
  | _ => false

/-- The expressions of the query of `r` that evaluate where it holds (`evOf`). -/
def queryEv (r : TermSteps) : List Expr :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  evOf D S Γ (queryOf r.tuples (appIds r) r.query) (plainQuery r)

/-- The calls of predicates that hold where the query of `r` does (`propAtoms`). -/
def queryPreds (r : TermSteps) : List Expr :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  (((queryOf r.tuples (appIds r) r.query).filter fun q => (inferQ D S Γ q).isNone && !endsAnd q).flatMap
    propAtoms).filter (isPredCall D S Γ)

/-- The terms of which `t` is made, `t` included. -/
def subTerms : Term → List Term
  | t@(.Apply f a) => t :: (subTerms f ++ subTerms a)
  | t => [t]

/-- `infer` gives `e` the type of the Booleans. -/
def boolTyB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  match infer D S Γ e with
  | some k => decide (k = .bool)
  | none => false

/-- The terms of the base clauses of `r` that are the translations of conjuncts (`atomsQ`), of
Boolean type, of expressions of the query with equalities of function values: these conjuncts
evaluate where the query holds, though their expressions don't. -/
def conjEv (r : TermSteps) : List Term :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let atoms := ((plainQuery r).filter (fnEqOf r)).flatMap (atomsQ D S Γ)
  if atoms.isEmpty then [] else
  ((plainBase r).flatMap subTerms).filter fun t => atoms.any fun e =>
    boolTyB D S Γ e && decide (__eo_to_smt t = tr D S Γ e)

/-- The base clauses of `r` that are the terms of no expression of the query with an equality of
function values, and the terms of the conjuncts of these expressions that evaluate (`conjEv`). -/
def baseEv (r : TermSteps) : List Term :=
  (plainBase r).filter (fun t => !((queryOf r.tuples (appIds r) r.query).any fun q =>
    fnEqOf r q && decide (__eo_to_smt t =
      tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q))) ++
    conjEv r

/-- `conjEv`, translating the conjuncts once rather than once for each subterm of the base. -/
def conjEvOnce (r : TermSteps) : List Term :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let atoms := ((plainQuery r).filter (fnEqOf r)).flatMap (atomsQ D S Γ)
  if atoms.isEmpty then [] else
  let us := (atoms.filter (boolTyB D S Γ)).map (tr D S Γ)
  ((plainBase r).flatMap subTerms).filter fun t => us.any fun u => decide (__eo_to_smt t = u)

omit [FunTyping] [FunCodes] in
@[csimp] theorem conjEv_eq_once : @conjEv = @conjEvOnce := by
  funext r
  simp only [conjEv, conjEvOnce, List.any_map, List.any_filter, Function.comp_def]

/-- `baseEv`, translating the expressions of the query once rather than once for each base
clause. -/
def baseEvOnce (r : TermSteps) : List Term :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let fq := ((queryOf r.tuples (appIds r) r.query).filter (qhOnly D S Γ)).map (tr D S Γ)
  (plainBase r).filter (fun t => !(fq.any fun u => decide (__eo_to_smt t = u))) ++ conjEv r

omit [FunTyping] [FunCodes] in
@[csimp] theorem baseEv_eq_once : @baseEv = @baseEvOnce := by
  funext r
  simp only [baseEv, baseEvOnce, fnEqOf, List.any_map, List.any_filter, Function.comp_def]

/-- The expressions of `qx` of `QTy`, which are Booleans with assumptions: `plainQuery`, from the
datatypes `D`, the signatures `S`, the variables `Γ` and the expressions `qx` of the query, which
`pathsOfOnce` reads once. -/
def plainQueryW (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qx : List Expr) :
    List Expr :=
  qx.filter fun q => (inferQ D S Γ q).isSome

/-- `appIds`, from the signatures `S` of `r`. -/
def appIdsW (S : List Sig) (r : TermSteps) : BackHints :=
  { apps := r.fns.apps.map fun p => idOf p.1
    vars := (fnVars r.tuples r.fns).map fun p => (idOf p.1, p.2)
    calls := (S.filter fun s => s.params.isEmpty).map fun s => nm s.name
    props := ((sigsOf r.equations).filter (·.prop)).map (·.name) }

/-- `queryEv`, reading the datatypes, the signatures and the variables once rather than once for each
expression of the query. -/
def queryEvOnce (r : TermSteps) : List Expr :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qx := queryOf r.tuples (appIdsW S r) r.query
  evOf D S Γ qx (plainQueryW D S Γ qx)

omit [FunTyping] [FunCodes] in
@[csimp] theorem queryEv_eq_once : @queryEv = @queryEvOnce := rfl

/-- `plainBase`, from the hints `al`, the datatypes `D`, the signatures `S` and the variables `Γ`
of `r`. -/
def plainBaseW (r : TermSteps) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : List Term :=
  r.base.filter (plainBaseB r.tuples al D S Γ r.query)

/-- `conjEvOnce`, from the hints, the datatypes, the signatures and the variables of `r`, and the
expressions `pq` of `plainQuery`. -/
def conjEvW (r : TermSteps) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (pq : List Expr) : List Term :=
  let atoms := (pq.filter (qhOnly D S Γ)).flatMap (atomsQ D S Γ)
  if atoms.isEmpty then [] else
  let us := (atoms.filter (boolTyB D S Γ)).map (tr D S Γ)
  ((plainBaseW r al D S Γ).flatMap subTerms).filter fun t =>
    us.any fun u => decide (__eo_to_smt t = u)

/-- `baseEvOnce`, from the hints, the datatypes, the signatures and the variables of `r`, the
expressions `qx` of its query and those `pq` of `plainQuery`. -/
def baseEvW (r : TermSteps) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (qx pq : List Expr) : List Term :=
  let fq := (qx.filter (qhOnly D S Γ)).map (tr D S Γ)
  (plainBaseW r al D S Γ).filter (fun t => !(fq.any fun u => decide (__eo_to_smt t = u))) ++
    conjEvW r al D S Γ pq

omit [FunTyping] [FunCodes] in
theorem conj_eq_conjOnce (r : TermSteps) : conjEv r = conjEvOnce r := by rw [conjEv_eq_once]

omit [FunTyping] [FunCodes] in
theorem baseEv_eq_W (r : TermSteps) :
    baseEv r = baseEvW r (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query)
      (plainQueryW (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query)) := by
  rw [baseEv_eq_once]
  simp only [baseEvOnce, conj_eq_conjOnce, conjEvOnce, baseEvW, conjEvW, plainBase, plainBaseW, plainQuery,
    plainQueryW]
  rfl

theorem mem_queryEv {r : TermSteps} {q : Expr} (h : q ∈ queryEv r) :
    (q ∈ plainQuery r ∧ fnEqOf r q = false) ∨ (∃ q0,
      (q0 ∈ plainQuery r ∨ q0 ∈ queryOf r.tuples (appIds r) r.query ∧
        (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          q0).isSome = false ∧ endsAnd q0 = true) ∧
      q ∈ atomsQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q0 ∧
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome) ∨ ∃ q0, q0 ∈ queryOf r.tuples (appIds r) r.query ∧
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q0).isSome = false ∧ q ∈ propAtoms q0 ∧
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome := by
  have hnone : ∀ {o : Option Expr}, (o.isNone = true) → o.isSome = false := fun {o} h => by
    cases o <;> simp_all
  simp only [queryEv, evOf, List.mem_append, List.mem_filter, List.mem_flatMap, Bool.not_eq_true',
    Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨⟨q0, ⟨h0, hn, -⟩, h1⟩, h2⟩
  · exact .inl h
  · refine .inr (.inl ?_)
    obtain ⟨⟨q0, h0, h1⟩, h2⟩ := h
    exact ⟨q0, h0.imp And.left (fun h => ⟨h.1, hnone h.2.1, h.2.2⟩), h1, h2⟩
  · exact .inr (.inr ⟨q0, h0, hnone hn, h1, h2⟩)

theorem mem_conjEv {r : TermSteps} {t : Term} (h : t ∈ conjEv r) :
    ∃ q ∈ plainQuery r, ∃ e ∈ atomsQ (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q,
      boolTyB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e
        = true ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e := by
  simp only [conjEv] at h
  split at h
  · cases h
  · obtain ⟨-, h⟩ := List.mem_filter.mp h
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
    obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨q, (List.mem_filter.mp hq).1, e, he, h.1, h.2⟩

/-- A term of `baseEv r` is a base clause that is the term of no expression of the query with an
equality of function values, or a term of a conjunct of one (`conjEv`). -/
theorem mem_baseEv {r : TermSteps} {t : Term} (h : t ∈ baseEv r) : (t ∈ plainBase r ∧
    ∀ q ∈ queryOf r.tuples (appIds r) r.query, fnEqOf r q = true →
      __eo_to_smt t ≠
        tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q) ∨
    t ∈ conjEv r := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
      decide_eq_true_eq, not_and] at h
    exact .inl ⟨h.1, fun q hq hf => h.2 q hq hf⟩
  · exact .inr h

omit [FunTyping] [FunCodes] in
/-- An expression that `reflQ` accepts holds in the reading `QH` rather than as it evaluates. -/
theorem reflQ_fnEq {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {q : Expr}
    (h : reflQ q = true) : qhOnly D S Γ q = true := by
  simp [qhOnly, h]

omit [FunTyping] [FunCodes] in
/-- An expression with an equality of function values holds in the reading `QH` rather than as it
evaluates. -/
theorem qhOnly_of_fnEq {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {q : Expr}
    (h : hasFnEq D S Γ q = true) : qhOnly D S Γ q = true := by
  simp [qhOnly, h]

theorem reflQ_qh_lt {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {n : Int}
    {Γ : List (Id × Ty)} {env : Env} :
    ∀ (k : Nat) (q : Expr), sizeOf q < k → reflQ q = true → QH G O P D S n Γ env q
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h => by
    cases q with
    | Equals a b =>
      simp only [reflQ, Bool.and_eq_true] at h
      obtain rfl := Inox.exprBeq_eq a b h.1
      exact .refl h.2
    | And es =>
      simp only [reflQ, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      simp only [Expr.And.sizeOf_spec] at hk
      refine .and fun e he => ?_
      have : sizeOf e < sizeOf es := List.sizeOf_lt_of_mem he
      rcases h.1 ⟨e, he⟩ (List.mem_attach _ _) with hr | hr
      · exact reflQ_qh_lt k e (by omega) hr
      · cases e with
        | BooleanLiteral b => cases b <;> simp at hr; exact .bool (by simp [fevalA])
        | _ => simp at hr
    | _ => simp [reflQ] at h

/-- An expression that `reflQ` accepts holds in the reading `QH`. -/
theorem reflQ_qh {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {n : Int}
    {Γ : List (Id × Ty)} {env : Env} {q : Expr} (h : reflQ q = true) : QH G O P D S n Γ env q :=
  reflQ_qh_lt _ q (Nat.lt_succ_self _) h

end Inox.Bridge
