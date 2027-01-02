/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffCheck
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The choice of the arguments where function values differ

`witDiffs` gives the definitions of the arguments of the witnesses of a query, and of the other values that
the solver names and the input doesn't. Whatever it chooses, its definitions are steps (`witDiffs_ok`).
-/

namespace Inox.Joined

open Logos
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The variables that the certificate gives a sort of the sources (its `source-symbols`), with their
types, as Logos reads their names (`logosNames`). A variable whose type isn't read is left out. -/
def solverVarTys (certificate : Logos.Sexp) (checked : Checked) (R : InputRead) : List (Id × Ty) :=
  let vars := (Inox.Input.sectionOf certificate "source-symbols").filterMap fun
    | .expr [.atom x, .atom "variable", _, _, ty] => (R.sortTy ty).map (x, ·)
    | _ => none
  let names := logosNames checked (vars.map (·.1)).eraseDups
  vars.filterMap fun (x, T) => (names.lookup x).map (·, T)

/-- The constants that steps of `r` define, as the variables of its query that stand for them: such as the value of a let in
the body of a function, which has such a definition where the function is called. -/
def definedIds (r : Inox.TermSteps) : List Id := r.fresh.filterMap fun
  | .define c _ | .defineGuarded c _ _ | .defineGuardedR c _ _ => (asConst (__eo_to_smt c)).map (idOf ·.1)
  | _ => none

/-- The variables that the query of `r` assumes `true` of the typings of, or of those of their parts, or that
it only compares with themselves, or that lambdas capture, those of its clauses `true ∨ l = l` and of the
expressions `es` that its witnesses compare or the solver makes, as the constant at which the solver takes an
instance of a quantifier, if no step defines it, and that the link `L` matches with no variable of the input, no witness of a quantifier and no lambda of it, with their
types, which `tys` gives: values that the solver only names. -/
def freeArgs (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) (es : List Expr) : List (Id × Ty) :=
  let qs := queryOf r.tuples (appIds r) r.query
  let es := es ++ qs.filterMap fun
    | .Or (.BooleanLiteral true :: .Equals e@(.FunctionInvocation _ [] (_ :: _)) _ :: _) => some e
    | _ => none
  let asms := qs.filterMap fun
    | .Assume a (.BooleanLiteral true) => some a
    | .Equals (.Variable w) (.Variable w') => if w == w' then some (.Variable w) else none
    | _ => none
  if asms.isEmpty && es.isEmpty then [] else
  let defined := if es.isEmpty then [] else definedIds r
  -- the parameters of the quantifiers of the input: the link may also have names that only the query has
  let bodies := R.funs.map fun | .FunDef _ _ _ _ _ b => b
  let params := ((R.final ++ R.query ++ bodies).flatMap (qParams 1000)).map (·.1)
  tys.filter fun (w, _) => (asms.any (occurs_free w ·) || es.any (occurs_free w ·) && !defined.contains w) &&
    !L.ω.any (fun p => p.2 == w && p.1 != w && params.contains p.1) && match L.pre w with
    | none => (L.sideOf w).isNone
    -- a constant that the link names as itself is no variable of the input yet
    | some x => x == w && !R.vars.any (·.1 == w)

/-- The definitions of the arguments of the witnesses of `r` whose definitions are steps, at the
link `L`: of each witness whose function values are those of expressions of the input (`sideFrom`),
arguments of other witnesses or applications at these, of a type of function values, after those of the
values that the query only types (`anyDefs`, `freeArgs`), which a witness may be about, with those of the
values that the witnesses compare them with (`allPasses`), and before those of any values of the types of
their parameters (`codeArgWits`), and of the arguments of witnesses that no definition of these gives. The
types of the variables of the query are `tys`. The witnesses may also be about the lambdas of `late`,
constraints that the input is extended by after its witnesses. -/
def witDiffs [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty))
    (late : List Expr := []) : List DiffDef :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let ps : List WitQ := ((witFsC r (dataOf r) (sigsR r) Γ).map fun w =>
      (w.2.1, Expr.Variable w.2.2.1.1, Expr.Variable w.2.2.2.1.1, w.2.2.2.2.map Prod.fst)) ++
    (witTsOf r (dataOf r) (sigsR r) Γ).map fun w => (w.app, w.a, w.b, w.ws.map Prod.fst)
  let Ts := (R.final ++ R.query).flatMap fun q => (lamsIn 1000 q).flatMap fun (qs, _) =>
    (param_types qs).flatMap fun T => T :: argTysOf 100 T
  let Ts := Ts ++ L.tys.map (·.2.2) ++ tys.map (·.2)
  let vs := anyDefs Γ ((Ts.map erase).foldl (init := []) fun acc T =>
    if acc.any (tyEq 100 T) then acc else acc ++ [T]) R L
    ((queryOf r.tuples (appIds r) r.query).flatMap asmsOnly)
  let fs := freeArgs R r L tys (late.filter trueFirst ++
    (ps.flatMap fun w => [w.2.1, w.2.2.1]).filter fun | .Variable _ => false | _ => true)
  let vs := vs ++ anyPass (R.addVarsL vs) (fs.filter fun f => !ps.any (·.2.2.2.contains f.1))
  let ds := if ps.isEmpty then vs else allPasses R r L Γ (sideCands R ++ (late.flatMap (openSubs 1000)).filter (· matches .Lambda _ _ | .Application (.Lambda _ _) _ | .Let _ _ _)) ps (2 * ps.length + 1) vs
  ds ++ anyPass (R.addVarsL ds) (codeArgWits R r L Γ ++ fs)

theorem witDiffs_ok [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty))
    (late : List Expr) :
    diffsCheckP R (witDiffs R r L tys late) = true := by
  unfold witDiffs
  have hv := fun Ts ws => diffsCheckP_append _ _ _ (anyDefs_ok (varsOf r.tuples (fnVars r.tuples r.fns)
    (sigsR r) r.query) Ts
    ((queryOf r.tuples (appIds r) r.query).flatMap asmsOnly) R L) (anyPass_ok ws _)
  refine diffsCheckP_append _ _ _ ?_ (anyPass_ok _ _)
  split
  · exact hv _ _
  · exact allPasses_ok _ _ _ _ _ _ _ _ (hv _ _)

end Inox.Joined
