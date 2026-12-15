/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetRefs
import Inox.Joined.Names

/-!
# The sets of refined integers that the source types

Inox types each free variable of the query with a typing of its source,
`((as typing!k T) "free" x)`, which the theorems on the terms read as `true` (`Inox.typingsTrue`):
they are about all the values of the sorts of the variables. Where `T` is a set of refined
integers, `(Set (! Int :var y :restrict p))`, the typing says that the members of the value of
`x` satisfy `p`. `srcSetQs` reads these typings, of the query's variables of sets of integers and
of predicates that `pevalE` evaluates (`Joined.pShape`), from the clauses of the certificate. The
theorem on the terms where the members of these sets satisfy their predicates
(`Inox.SetTypings.no_solution_of_reachedSTr`) is in `Inox/SetTypings/Sound.lean`.
-/

namespace Inox.SetTypings
open Inox.Semantics Inox.Joined Inox.Bridge Logos

/-- `o` is the type of the sets of integers. -/
def isIntSet : Option Ty → Bool
  | some (.SetType .IntegerType) => true
  | _ => false

theorem isIntSet_eq {o : Option Ty} (h : isIntSet o = true) : o = some (.SetType .IntegerType) := by
  unfold isIntSet at h; split at h <;> simp_all

/-- The predicate of the fragment of `pShape` that `p` writes: comparisons of integers,
negations, literals and variables. -/
def readP : Sexp → Option Expr
  | .atom "true" => some (.BooleanLiteral true)
  | .atom "false" => some (.BooleanLiteral false)
  | .atom a => match a.toNat? with
    | some n => some (.IntegerLiteral n)
    | none => some (.Variable a)
  | .expr [.atom "-", .atom a] => a.toNat?.map fun n => .IntegerLiteral (-(n : Int))
  | .expr [.atom "not", a] => (readP a).map .Not
  | .expr [.atom "<", a, b] => return .LessThan (← readP a) (← readP b)
  | .expr [.atom ">", a, b] => return .GreaterThan (← readP a) (← readP b)
  | .expr [.atom "<=", a, b] => return .LessEquals (← readP a) (← readP b)
  | .expr [.atom ">=", a, b] => return .GreaterEquals (← readP a) (← readP b)
  | _ => none

/-- The typings `((as typing!k (Set (! Int :var y :restrict p))) "free" x …)` in `e`, as
`(x, y, p)`. -/
def setTypings : Sexp → List (String × String × Sexp)
  | .expr (.expr [.atom "as", .atom a,
      .expr [.atom "Set", .expr [.atom "!", .atom "Int", .atom ":var", .atom y, .atom ":restrict",
        p]]] :: .atom "\"free\"" :: .atom x :: _) =>
    if a.startsWith "typing!" then [(x, y, p)] else []
  | .expr es => es.attach.flatMap fun ⟨e, _⟩ => setTypings e
  | _ => []

/-- The query's variables `q` of `Γ` of sets of integers that the clauses of the certificate type
as sets of refined integers, with the variable and the predicate of their members, where the
predicate is of `pShape` and of its variable only. -/
def srcSetQs (checked : Checked) (Γ : List (Id × Ty)) : List (Id × Id × Expr) :=
  let terms := checked.lowered.toList.flatMap fun
    | .function call body ms => call :: body :: ms.flatMap fun (l, r) => [l, r]
    | .definition call ns ms => call :: (ns ++ ms).flatMap fun (l, r) => [l, r]
    | .expression t ms => t :: ms.flatMap fun (l, r) => [l, r]
  let found := (terms.flatMap setTypings).eraseDups
  let names := logosNames checked (found.map (·.1)).eraseDups
  found.filterMap fun (x0, y, p) =>
    match names.lookup x0, readP p with
    | some x, some e =>
      if decide (x ≠ y) && pShape e && (pVars e).all (· == y) &&
          isIntSet (Γ.lookup x) then some (x, y, e)
      else none
    | _, _ => none

theorem srcSetQs_spec {checked : Checked} {Γ : List (Id × Ty)} {q y : Id} {e : Expr}
    (h : (q, y, e) ∈ srcSetQs checked Γ) : Γ.lookup q = some (.SetType .IntegerType) := by
  simp only [srcSetQs, List.mem_filterMap] at h
  obtain ⟨⟨x0, y0, p⟩, -, hs⟩ := h
  split at hs
  · split at hs
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      simp only [Bool.and_eq_true] at hc
      exact isIntSet_eq hc.2
    · cases hs
  · cases hs

/-- The members of the sets `qs` of the variables of the query, in the environment `env` of these
variables (as `Inox.RaOk`), satisfy their predicates: the value of each `q` is a set of integers
whose members satisfy `e` at `y` (`Joined.SetBsOk`). -/
def SetOk (env : Env) (qs : List (Id × Id × Expr)) : Prop :=
  SetBsOk (env_vars env) qs

theorem setOk_nil (env : Env) : SetOk env [] := fun _ _ _ h => by cases h

/-- The constants of the sets of `qs`, with the variable and the predicate of their members. -/
def setZsOf (qs : List (Id × Id × Expr)) : List (Smtm.SmtTerm × Id × Expr) :=
  qs.map fun (q, y, e) => (.UConst (nm q) (.Set .Int), y, e)

end Inox.SetTypings
