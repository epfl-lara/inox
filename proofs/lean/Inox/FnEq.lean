/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Source
import Inox.Bridge.Props

/-!
# The expressions of the query that compare function values

An equality of two function values is stuck in the semantics, which compares closures by the
proposition `ext_equal`. `hasFnEq` says that an expression of the query has such an equality
where the reading `QH` of `Inox/Bridge/Props.lean` takes it (under negations, connectives,
conditionals and assumptions): such an expression doesn't evaluate, and holds in that reading
instead. The facts of the reached calls are about the expressions of the query that evaluate, so
they leave out these expressions (`queryEv`) and the base clauses that are their terms
(`baseEv`). They keep, though, the terms of the conjuncts of these expressions that are neither
connectives nor equalities of function values (`atomsQ`, `conjEv`): where the expression holds in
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

/-- Whether `e` has an equality of function values where `QH` reads it. -/
def hasFnEq (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .Equals a _ => arrowTyB (tyE D S Γ a)
  | .Not a => hasFnEq D S Γ a
  | .Implies a b => hasFnEq D S Γ a || hasFnEq D S Γ b
  | .Assume _ b => hasFnEq D S Γ b
  | .IfExpr _ a b => hasFnEq D S Γ a || hasFnEq D S Γ b
  | .And es => es.attach.any fun ⟨e, _⟩ => hasFnEq D S Γ e
  | .Or es => es.attach.any fun ⟨e, _⟩ => hasFnEq D S Γ e
  | _ => false

/-- Whether the expression `q` of the query of `r` has an equality of function values. -/
def fnEqOf (r : TermSteps) (q : Expr) : Bool :=
  hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q

/-- The expressions of the query of `r` without equalities of function values, which evaluate. -/
def queryEv (r : TermSteps) : List Expr :=
  (plainQuery r).filter fun q => !fnEqOf r q

/-- `e` is neither a connective, an assumption nor an equality of function values: it holds or
doesn't in the reading `QH` only as it evaluates. -/
def leafQ (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Bool
  | .And _ | .Or _ | .Not _ | .Implies _ _ | .Assume _ _ => false
  | .Equals a _ => !arrowTyB (tyE D S Γ a)
  | _ => true

/-- The conjuncts of `e`, through its conjunctions and the bodies of its assumptions, that are
neither connectives nor equalities of function values, or negations of such: where `e` holds in
the reading `QH`, each of them evaluates to `true`. -/
def atomsQ (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → List Expr
  | .And es => es.attach.flatMap fun ⟨e, _⟩ => atomsQ D S Γ e
  | .Assume _ b => atomsQ D S Γ b
  | .Not a => if leafQ D S Γ a then [.Not a] else []
  | .Or _ | .Implies _ _ => []
  | .Equals a b => if arrowTyB (tyE D S Γ a) then [] else [.Equals a b]
  | e => [e]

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
  let fq := ((queryOf r.tuples (appIds r) r.query).filter (hasFnEq D S Γ)).map (tr D S Γ)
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

/-- `plainBase`, from the hints `al`, the datatypes `D`, the signatures `S` and the variables `Γ`
of `r`. -/
def plainBaseW (r : TermSteps) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) : List Term :=
  r.base.filter (plainBaseB r.tuples al D S Γ r.query)

/-- `conjEvOnce`, from the hints, the datatypes, the signatures and the variables of `r`, and the
expressions `pq` of `plainQuery`. -/
def conjEvW (r : TermSteps) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (pq : List Expr) : List Term :=
  let atoms := (pq.filter (hasFnEq D S Γ)).flatMap (atomsQ D S Γ)
  if atoms.isEmpty then [] else
  let us := (atoms.filter (boolTyB D S Γ)).map (tr D S Γ)
  ((plainBaseW r al D S Γ).flatMap subTerms).filter fun t =>
    us.any fun u => decide (__eo_to_smt t = u)

/-- `baseEvOnce`, from the hints, the datatypes, the signatures and the variables of `r`, the
expressions `qx` of its query and those `pq` of `plainQuery`. -/
def baseEvW (r : TermSteps) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (qx pq : List Expr) : List Term :=
  let fq := (qx.filter (hasFnEq D S Γ)).map (tr D S Γ)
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
    plainQueryW, fnEqOf]
  rfl

theorem mem_queryEv {r : TermSteps} {q : Expr} :
    q ∈ queryEv r ↔ q ∈ plainQuery r ∧ fnEqOf r q = false := by
  simp [queryEv]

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

end Inox.Bridge
