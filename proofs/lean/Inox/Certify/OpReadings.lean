/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Steps.OpLams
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
# The readings of an input with operations as applications of lambdas

Inox makes an operation of the body of a quantifier the application of a lambda of its own
(`Inox.Steps.OpLams`), without a step of its simplifications that says so: the certificate only has the
lambda, as the template of its applications. `opReadings` are the readings of the input whose
simplifications end with these steps, where the operations of its quantifiers match such lambdas
(`queryOps`). The steps are checked as all others are (`LamBodies.stepXL`).
-/

namespace Inox.Certify

open Inox.Semantics Inox.Simplified Inox.Joined Inox.Lowered
open Inox.Input (sectionOf)

/-- A lambda whose body is an operation: the symbols of the operation, none for an application, its
parameters with their types, and the operands, each a parameter or an expression of its own. -/
structure OpLam where
  op : Option String
  params : List (Id × Ty)
  operands : List Logos.Sexp

/-- The symbol of the lambda's operation and its operands. -/
def opOf : Logos.Sexp → Option (Option String × List Logos.Sexp)
  | .expr (.expr [.atom "as", .atom "@", _] :: es) => some (none, es)
  | .expr [.atom "div", a, b] => some (some "div", [a, b])
  | .expr [.atom "mod", a, b] => some (some "mod", [a, b])
  | .expr [.atom "rem", a, b] => some (some "rem", [a, b])
  | _ => none

/-- The lambdas of the certificate whose bodies are operations on some of their parameters, by the
templates of their applications. -/
def opLamsOf (certificate : Logos.Sexp) (sortTy : Logos.Sexp → Option Ty) : List OpLam :=
  (sectionOf certificate "templates").filterMap fun
    | .expr (.atom _ :: .expr (.atom "params" :: _) :: .expr [.atom "function",
        .expr (.expr [.atom "as", .atom "@", .expr (.atom "->" :: sorts)] :: _ :: xs), body] :: _) => do
      let (op, operands) ← opOf body
      let ids ← xs.mapM fun | .atom x => some x | _ => none
      let tys ← sorts.dropLast.mapM sortTy
      if ids.length == tys.length && ids.all fun x => operands.contains (.atom x) then
        some ⟨op, ids.zip tys, operands⟩ else none
    | _ => none

/-- The operation `t` as the application of the lambda `l`, if it is that operation, some of the
operands that aren't the lambda's own are no variables, and its own ones are the literals of `l`
where these are literals and read none of the variables `bound`, the parameters of the quantifier. -/
def OpLam.apply (l : OpLam) (bound : List Id) (t : Expr) : Option Expr := do
  let ok := match t, l.op with
    | .Application (.Lambda _ _) _, _ => false
    | .Application _ _, none | .Division _ _, some "div" | .Modulo _ _, some "mod"
    | .Remainder _ _, some "rem" => true
    | _, _ => false
  if !ok then failure
  let es ← opArgs t
  if es.length != l.operands.length then failure
  let zs := es.zip l.operands
  let isParam (s : Logos.Sexp) : Bool := l.params.any fun p => s == .atom p.1
  if !(zs.any fun (e, s) => isParam s && !(e matches .Variable _)) then failure
  if !(zs.all fun (e, s) => isParam s || match e, s with
      | .IntegerLiteral i, .atom a => a == toString i
      | .IntegerLiteral _, _ => (match s with | .expr [.atom "-", _] => true | _ => false)
      | _, .atom a => a.toInt?.isNone
      | _, _ => true) then failure
  if zs.any fun (e, s) => !isParam s && bound.any (occurs_free · e) then failure
  -- the names of the parameters are those of no variable of the input
  let name (x : Id) : Id := x ++ "$op"
  let b ← withArgs t (zs.map fun (e, s) =>
    match l.params.find? fun p => s == .atom p.1 with
    | some p => .Variable (name p.1)
    | none => e)
  asApplied (l.params.map fun (x, T) => .Param (name x) T) b t

/-- The quantifiers of the proposition `e` whose bodies are no propositions, with their positions
(`Closures.rewriteT`). -/
def bareForalls : Nat → Expr → List (List Nat × List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    let under (p : Nat) (e : Expr) : List (List Nat × List Param × Expr) :=
      (bareForalls n e).map fun (q, r) => (p :: q, r)
    match e with
    | .PropNot a => under 1 a
    | .PropImplies a b => under 1 a ++ under 2 b
    | .PropAnd es | .PropOr es => es.zipIdx.flatMap fun (a, i) => under (i + 1) a
    | .Forall ps b => if Inox.FMono.propForm b then under 2 b else [([], ps, b)]
    | _ => []

/-- The first step of `e` that makes an operation of the body of a quantifier the application of one
of the lambdas `ls`, with what it makes of `e`. -/
def opStep (R : InputRead) (ls : List OpLam) (e : Expr) : Option (Step × Expr) :=
  (bareForalls 1000 e).findSome? fun (pos, ps, b) => (opsIn 1000 b).findSome? fun (p, t) =>
    ls.findSome? fun l => do
      let t' ← l.apply (param_ids ps) t
      let b' ← exchange t t' p b
      let s : Step := ⟨"operation", pos, .Forall ps b'⟩
      let e' ← Inox.LamBodies.stepXL R.ctors R.sorts R.funs R.extEq R.facts e s
      some (s, e')

/-- The steps of `opStep` from `e` on, `n` at most. -/
def opSteps (R : InputRead) (ls : List OpLam) : Nat → Expr → List Step
  | 0, _ => []
  | n + 1, e => match opStep R ls e with
    | some (s, e') => s :: opSteps R ls n e'
    | none => []

/-- The simplifications of the constraints of `R` that `opSteps` extends, with these steps. -/
def queryOps (R : InputRead) (ls : List OpLam) : List (Expr × List Step) :=
  R.query.filterMap fun q =>
    let ss := match R.simps.find? (fun p => exprEq 1000 p.1 q) with
      | some (_, ss) => ss
      | none => []
    let (ss, e) := match stepsApplyXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts ss q with
      | some e => (ss, e)
      | none => ([], q)
    match opSteps R ls 100 e with
    | [] => none
    | os => some (q, ss ++ os)

/-- The readings `Rs` of the input of the certificate, and those of them with operations as
applications of its lambdas. -/
def opReadings (certificate : Logos.Sexp) (Rs : List InputRead) : List InputRead :=
  Rs ++ Rs.filterMap fun R => match opLamsOf certificate R.sortTy with
    | [] => none
    | ls => match queryOps R ls with
      | [] => none
      | qs => some { R with simps := qs ++ R.simps }

/-- The readings of `opReadings` differ from those that it is given in the simplifications only. -/
theorem opReadings_read {certificate : Logos.Sexp} {Rs : List InputRead} {R : InputRead}
    (h : R ∈ opReadings certificate Rs) : ∃ R1 ∈ Rs, R = { R1 with simps := R.simps } := by
  rcases List.mem_append.mp h with h | h
  · exact ⟨R, h, rfl⟩
  · obtain ⟨R1, h1, h⟩ := List.mem_filterMap.mp h
    refine ⟨R1, h1, ?_⟩
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

end Inox.Certify
