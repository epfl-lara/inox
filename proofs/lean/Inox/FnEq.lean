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
(`baseEv`).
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

/-- The base clauses of `r` that are the terms of no expression of the query with an equality of
function values. -/
def baseEv (r : TermSteps) : List Term :=
  (plainBase r).filter fun t => !((queryOf r.tuples (appIds r) r.query).any fun q =>
    fnEqOf r q && decide (__eo_to_smt t =
      tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q))

theorem mem_queryEv {r : TermSteps} {q : Expr} :
    q ∈ queryEv r ↔ q ∈ plainQuery r ∧ fnEqOf r q = false := by
  simp [queryEv]

theorem mem_baseEv {r : TermSteps} {t : Term} (h : t ∈ baseEv r) : t ∈ plainBase r ∧
    ∀ q ∈ queryOf r.tuples (appIds r) r.query, fnEqOf r q = true →
      __eo_to_smt t ≠
        tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q := by
  simp only [baseEv, List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
    decide_eq_true_eq, not_and] at h
  exact ⟨h.1, fun q hq hf => h.2 q hq hf⟩

end Inox.Bridge
