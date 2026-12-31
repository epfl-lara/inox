/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Names
public import Inox.Joined.NamedLams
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

It also takes the lambdas that mention no variable of the quantifiers around them out of the quantifiers, with
the values of the lets that they capture: the solver then has one lambda, that captures what the values mention,
where the evaluation of the constraint has one that captures the variables of the lets. So there are readings
whose simplifications end with the steps that put these values into the lambdas too (`queryLets`).

A lambda that creates another under a condition, as `fun x => if d then g else fun y => y + c` does, captures
the value of the conditional: the solver has a constant for this value.
So there are readings whose simplifications end with the steps that take these conditionals, where they have lambdas,
out of the lambdas around them as lets (`queryHoists`), which the constants of the solver then name. Lambdas that only
differ by lets are one for the solver, and one for a reading with the values of these in the places of the variables
(`queryLamLets`).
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
      let b' ← exchangeIn t t' 100 p b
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

/-- The lets of `e` in quantifiers, `n` deep, whose variables lambdas capture and whose values mention no variable
of the quantifiers, `bound`, each with its position after `p`. -/
def quantLets : Nat → List Nat → List Id → Expr → List (List Nat × Id × Expr)
  | 0, _, _, _ => []
  | n + 1, p, bound, e =>
    let kids (bound : List Id) : List (List Nat × Id × Expr) :=
      (kidsAt e).1.flatMap fun (q, a) => quantLets n (p ++ q) bound a
    match e with
    | .Lambda _ _ => []
    | .Forall ps _ => kids (param_ids ps ++ bound)
    | .Let x v b =>
      (if !bound.isEmpty && !bound.any (occurs_free · v) && lamCaptures x b then [(p, x, v)] else []) ++
        kids (if bound.isEmpty then [] else x :: bound)
    | _ => kids bound

/-- The lets in the lambdas of `e`, `n` deep, each with its position after `p`, where `lam` says whether `e` is in one. -/
def lamLets : Nat → List Nat → Bool → Expr → List (List Nat × Id × Expr)
  | 0, _, _, _ => []
  | n + 1, p, lam, e =>
    if !lam && !Inox.Lowered.hasLam 1000 e then [] else
    let kids (lam : Bool) : List (List Nat × Id × Expr) := (kidsAt e).1.flatMap fun (q, a) => lamLets n (p ++ q) lam a
    match e with
    | .Lambda _ _ => kids true
    | .Let x v _ => (if lam then [(p, x, v)] else []) ++ kids lam
    | _ => kids lam

/-- The steps that put the values of the lets that `lets` gives in the places of their variables, from `e` on, `n` lets at
most, where they hold by `step`, with what they make of `e`. -/
def inlineSteps (lets : Expr → List (List Nat × Id × Expr)) (step : Expr → Step → Option Expr) :
    Nat → Expr → List Step × Expr
  | 0, e => ([], e)
  | n + 1, e =>
    match (lets e).findSome? (fun (p, x, v) => do
      let some (.Let _ _ b) := termAt 1000 p e | none
      let ss : List Step := (usesAt x 1000 (p ++ [2]) b).map fun q => ⟨"expand", q, v⟩
      let e1 ← runSteps step ss e
      let some (.Let _ _ b1) := termAt 1000 p e1 | none
      let e2 ← step e1 ⟨"logic", p, b1⟩
      some (ss ++ [⟨"logic", p, b1⟩], e2)) with
    | some (ss, e') => let (ss', e') := inlineSteps lets step n e'; (ss ++ ss', e')
    | none => ([], e)

/-- The simplifications of the constraints of `R` with the steps that `more` gives of what they make of the constraints,
for the steps that hold, where it gives some. -/
def queryMore (R : InputRead) (more : (Expr → Step → Option Expr) → Expr → List Step) : List (Expr × List Step) :=
  R.query.filterMap fun q =>
    let ss := match R.simps.find? (fun p => exprEq 1000 p.1 q) with
      | some (_, ss) => ss
      | none => []
    let (ss, e) := match stepsApplyXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts ss q with
      | some e => (ss, e)
      | none => ([], q)
    match more (stepXC R.ctors R.sorts R.stepGt R.stepEv R.funs R.extEq R.total R.ctx R.facts) e with
    | [] => none
    | os => some (q, ss ++ os)

/-- The simplifications with the values of the lets of `quantLets` in the places of their variables. -/
def queryLets (R : InputRead) : List (Expr × List Step) :=
  queryMore R fun step e => (inlineSteps (quantLets 1000 [] []) step 100 e).1

/-- How many lambdas `e` has, up to the names of variables. -/
def lamCount (e : Expr) : Nat :=
  ((lamsIn 1000 e).foldl (init := []) fun (acc : List Expr) (ps, b) =>
    if acc.any (alphaSame (.Lambda ps b)) then acc else .Lambda ps b :: acc).length

/-- The simplifications with the values of the lets of lambdas in the places of their variables, where some lambdas are
then the same: the solver has one constant for these. -/
def queryLamLets (R : InputRead) : List (Expr × List Step) :=
  queryMore R fun step e =>
    let (ss, e') := inlineSteps (lamLets 1000 [] false) step 100 e
    if lamCount e' < lamCount e then ss else []

/-- The largest conditionals in the bodies of lambdas of `e`, `n` deep, that mention none of the variables `bound` of these
and that have lambdas, each after the position `base` of the largest term around it that has the variables that
it mentions. `p` is the position of `e`. -/
def hoistTerms : Nat → List Nat → List Nat → List Id → Expr → List (List Nat × Expr)
  | 0, _, _, _, _ => []
  | n + 1, base, p, bound, e =>
    let kids (base : List Nat) (bound : List Id) : List (List Nat × Expr) :=
      (kidsAt e).1.flatMap fun (q, a) => hoistTerms n base (p ++ q) bound a
    match e with
    | .Forall _ _ => []
    | .Lambda ps _ => kids base (param_ids ps ++ bound)
    | .Let x v b => if bound.isEmpty then hoistTerms n base (p ++ [1, 0, 1]) [] v ++ hoistTerms n (p ++ [2]) (p ++ [2]) [] b
      else kids base (x :: bound)
    | e => if !Inox.Lowered.hasLam 1000 e then [] else
      if (e matches .IfExpr _ _ _) && !bound.isEmpty && !bound.any (occurs_free · e) then [(base, e)] else kids base bound

/-- The positions of the term `t` in `e`, `n` deep, each after `p`. -/
def termsAt (t : Expr) : Nat → List Nat → Expr → List (List Nat)
  | 0, _, _ => []
  | n + 1, p, e => if exprEq 1000 t e then [p] else (kidsAt e).1.flatMap fun (q, a) => termsAt t n (p ++ q) a

/-- The steps that take the terms of `hoistTerms` out of the lambdas around them as lets, from `e` on, `n` terms at most,
where they hold by `step`. The lets bind variables that are none of `xs`. -/
def hoistSteps (step : Expr → Step → Option Expr) (xs : List Id) : Nat → Expr → List Step
  | 0, _ => []
  | n + 1, e =>
    match (hoistTerms 1000 [] [] [] e).findSome? (fun (p, t) => do
      let a ← termAt 1000 p e
      let h ← (List.range (n + 1000)).findSome? fun i =>
        let h := "term$" ++ toString i
        if xs.contains h || (fvE a).contains h then none else some h
      let s : Step := ⟨"logic", p, .Let h t a⟩
      let e1 ← step e s
      let ss : List Step := (termsAt t 1000 (p ++ [2]) a).map fun q => ⟨"expand", q, .Variable h⟩
      some (h, s :: ss, ← runSteps step ss e1)) with
    | some (h, ss, e') => ss ++ hoistSteps step (h :: xs) n e'
    | none => []

/-- The simplifications of the constraints of `R` that `hoistSteps` extends, with these steps. -/
def queryHoists (R : InputRead) : List (Expr × List Step) :=
  queryMore R fun step e => hoistSteps step (R.vars.map Prod.fst) 100 e

/-- `e` with the parameters of its lambdas renamed, `n` deep, each by how many lambdas are in each other in the body of its
lambda: two lambdas that only differ by the names of parameters are then the same. -/
def lamNamed : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let (as, f) := kidsAt e
    match f (as.map fun a => lamNamed n a.2) with
    | .Lambda ps b =>
      let xs := (param_ids ps).zipIdx.map fun (x, i) => (x, "x$" ++ toString (height 1000 b) ++ "$" ++ toString i)
      .Lambda (ps.map fun | .Param x T => .Param ((xs.lookup x).getD x) T) (renVars 1000 (fun z => (xs.lookup z).getD z) b)
    | e => e
where
  /-- How many lambdas are in each other in `e`. -/
  height : Nat → Expr → Nat
    | 0, _ => 0
    | n + 1, e => ((kidsAt e).1.foldl (fun m a => max m (height n a.2)) 0) + if e matches .Lambda _ _ then 1 else 0

/-- The simplifications with the lambdas renamed (`lamNamed`), where some lambdas are then the same: the solver has one
constant for these. -/
def queryNames (R : InputRead) : List (Expr × List Step) :=
  let count (es : List Expr) : Nat := ((es.flatMap (lamsIn 1000)).foldl (init := []) fun (acc : List Expr) (ps, b) =>
    if acc.any (exprBeq (.Lambda ps b)) then acc else .Lambda ps b :: acc).length
  let es := R.query.map R.steppedOf
  if count (es.map (lamNamed 1000)) < count es then
    queryMore R fun _ e =>
      let e' := lamNamed 1000 e
      if exprBeq e e' then [] else [⟨"names", [], e'⟩]
  else []

/-- The readings `Rs`, and those of them that `f` gives other simplifications. -/
def withSimps (f : InputRead → List (Expr × List Step)) (Rs : List InputRead) : List InputRead :=
  Rs ++ Rs.filterMap fun R => match f R with
    | [] => none
    | qs => some { R with simps := qs ++ R.simps }

/-- The readings of `withSimps` differ from those that it is given in the simplifications only. -/
theorem withSimps_read {f : InputRead → List (Expr × List Step)} {Rs : List InputRead} {R : InputRead}
    (h : R ∈ withSimps f Rs) : ∃ R1 ∈ Rs, R = { R1 with simps := R.simps } := by
  rcases List.mem_append.mp h with h | h
  · exact ⟨R, h, rfl⟩
  · obtain ⟨R1, h1, h⟩ := List.mem_filterMap.mp h
    refine ⟨R1, h1, ?_⟩
    split at h
    · cases h
    · cases h; rfl

/-- The readings `Rs` of the input of the certificate, those of them with the values of lets in the lambdas, and
those with the terms that lambdas capture out of them, each also with one name for the parameters of lambdas that only
differ by these. -/
def letReadings (Rs : List InputRead) : List InputRead :=
  withSimps queryNames (withSimps queryHoists (withSimps queryLamLets (withSimps queryLets Rs)))

/-- The readings of `letReadings` differ from those that it is given in the simplifications only. -/
theorem letReadings_read {Rs : List InputRead} {R : InputRead} (h : R ∈ letReadings Rs) :
    ∃ R1 ∈ Rs, R = { R1 with simps := R.simps } := by
  obtain ⟨R2, h, h2⟩ := withSimps_read h
  obtain ⟨R3, h, h3⟩ := withSimps_read h
  obtain ⟨R4, h, h4⟩ := withSimps_read h
  obtain ⟨R1, h1, h5⟩ := withSimps_read h
  exact ⟨R1, h1, by rw [h2, h3, h4, h5]⟩

/-- The readings `Rs` of the input of the certificate, those of them with operations as
applications of its lambdas, and those with the values of lets in the lambdas of quantifiers. -/
def opReadings (certificate : Logos.Sexp) (Rs : List InputRead) : List InputRead :=
  letReadings <| Rs ++ Rs.filterMap fun R => match opLamsOf certificate R.sortTy with
    | [] => none
    | ls => match queryOps R ls with
      | [] => none
      | qs => some { R with simps := qs ++ R.simps }

/-- The readings of `opReadings` differ from those that it is given in the simplifications only. -/
theorem opReadings_read {certificate : Logos.Sexp} {Rs : List InputRead} {R : InputRead}
    (h : R ∈ opReadings certificate Rs) : ∃ R1 ∈ Rs, R = { R1 with simps := R.simps } := by
  obtain ⟨R2, h, h2⟩ := letReadings_read h
  suffices ∃ R1 ∈ Rs, R2 = { R1 with simps := R2.simps } by
    obtain ⟨R1, h1, h3⟩ := this
    exact ⟨R1, h1, by rw [h2, h3]⟩
  rcases List.mem_append.mp h with h | h
  · exact ⟨R2, h, rfl⟩
  · obtain ⟨R1, h1, h⟩ := List.mem_filterMap.mp h
    refine ⟨R1, h1, ?_⟩
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

end Inox.Certify
