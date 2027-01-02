/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.WitDiffs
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
# Inputs extended by the lambdas that the solver makes

Where the program compares functions by their values, the solver takes lambdas of its own, such as one
that tells two functions that take functions apart, and compares their applications. The query names such a
lambda in a clause `true ∨ l = l` (`madeClauses`), and the input is extended by a constraint with the lambda,
`true ∨ λ = λ` (`InputRead.addMade`), that the link reads the name of the lambda from. A solution of the
input is one of the extended input (`inputSolution_addMade`), whatever the constraint has beside `true`: the
lambda may mention variables of the solver that extend the input too (`solverVars`), such as the argument where
two function values differ.
-/

namespace Inox.Joined

open Logos (Sexp)
open Inox.Semantics Inox.Bridge Inox.FMono

/-- The input with the constraints of `es` that are of `trueFirst` beside those of `R`. -/
def InputRead.addMade (R : InputRead) (es : List Expr) : InputRead :=
  { R with query := R.query ++ es.filter trueFirst }

theorem trueFirst_holds {O : Oracle} {P : Program} {env : Env} {e : Expr} (h : trueFirst e = true) :
    ftruth noGraph O P 1 env e = .Ok true := by
  have hl : fevalA (asmC noGraph O P) noGraph O P 1 env (.BooleanLiteral true) = .Ok (.BoolV true) := by
    rw [fevalA]
  have hb : feval_boolA (asmC noGraph O P) noGraph O P 1 env (.BooleanLiteral true) = .Ok true := by
    rw [feval_boolA, hl]
  unfold trueFirst at h
  split at h
  · rw [ftruthA_leaf _ _ _ _ _ _ (by simp [propForm]), fevalA, feval_orA]
    simp [hb, leafT]
  · rw [ftruthA, ftruth_anyA, ftruthA_leaf _ _ _ _ _ _ (by simp [propForm])]
    simp [hl, leafT]
  · cases h

/-- A solution of an input is one of the input extended by constraints of `trueFirst`. -/
theorem inputSolution_addMade {O : Oracle} {R : InputRead} {vs : List Value} (es : List Expr)
    (h : InputSolution O R vs) : InputSolution O (R.addMade es) vs := by
  obtain ⟨hty, bs, hbs, hq⟩ := h
  refine ⟨hty, bs, hbs, fun q hq' => ?_⟩
  rcases List.mem_append.mp hq' with hq' | hq'
  · exact hq q hq'
  · exact ⟨1, trueFirst_holds (List.mem_filter.mp hq').2⟩

/-- The expression `s` with the expressions of `θ` in the place of their atoms, `n` deep in
those. -/
def inlineAtoms (θ : List (String × Sexp)) : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, .atom a => match θ.lookup a with
    | some e => inlineAtoms θ n e
    | none => .atom a
  | n + 1, .expr es => .expr (es.map (inlineAtoms θ n))

/-- The expression `s` of a template as the input has it: without the typings that the solver assumes of the
uninterpreted functions that the body calls (`typingSymbol`), and with the uninterpreted functions without
parameters in the place of the variables that interpret them, `names`. -/
partial def asInput (names : List (String × String)) : Sexp → Sexp
  | .atom a => .atom ((names.lookup a).getD a)
  | .expr [.atom "assume", c, e] =>
    if (typingSymbol c).isSome then asInput names e else .expr [.atom "assume", asInput names c, asInput names e]
  | .expr es => .expr (es.map (asInput names))

/-- The variables that interpret the uninterpreted functions of the input that have no parameters, with these. -/
def constInterpretations (certificate : Sexp) : List (String × String) :=
  let consts := (Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "definitions" :: ds) => ds.filterMap fun
      | .expr [.atom "declare-fun", .atom f, .expr [], _] => some f
      | _ => none
    | _ => []
  if consts.isEmpty then [] else
  (Inox.Input.sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "interpretations" :: ps) => ps.filterMap fun
      | .expr [.atom f, .atom v] => if consts.contains f then some (v, f) else none
      | _ => none
    | _ => []

/-- The symbols for which the sources of the query and the input have different names, those of sorts, constructors,
selectors and functions, each with its name in the input: the two give what it stands for the same way. -/
def sourceNames (certificate : Sexp) : List (String × String) :=
  let rows (ss : List Sexp) : List (String × List Sexp) := ss.filterMap fun
    | .expr (.atom _ :: .atom "variable" :: _) => none
    | .expr (.atom x :: what) => some (x, what)
    | _ => none
  let own := (Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "symbols" :: ss) => rows ss
    | _ => []
  (rows (Inox.Input.sectionOf certificate "source-symbols")).filterMap fun (x, what) =>
    match own.find? fun p => p.2 == what with
    | some (y, _) => if x == y then none else some (x, y)
    | none => none

/-- The expression `s` with the expressions of `θ` in the place of their atoms, which may have these atoms too. -/
partial def atArgs (θ : List (String × Sexp)) : Sexp → Sexp
  | .atom a => (θ.lookup a).getD (.atom a)
  | .expr es => .expr (es.map (atArgs θ))

/-- The lambdas of the templates of the certificate, each with the symbol that names it: the source of the
template of a lambda gives its application to its parameters, with the sorts of these, and its body. -/
def templateLams (certificate : Sexp) : List (String × Sexp) :=
  let names := constInterpretations certificate
  (Inox.Input.sectionOf certificate "templates").filterMap fun
    | .expr (.atom _ :: .expr (.atom "params" :: _) ::
        .expr (.atom "function" ::
          .expr (.expr [.atom "as", .atom "@", .expr (.atom "->" :: ss)] :: .atom l :: xs) :: b :: _) :: _) =>
      if ss.length == xs.length + 1 then
        some (l, .expr [.atom "lambda", .expr ((xs.zip ss).map fun (x, s) => .expr [x, s]), asInput names b])
      else none
    | _ => none

/-- The lambdas of the source expression `s` where the expression `t` of a template has symbols, each with the
symbol, if the two are the same otherwise, up to the names `ρ` of the variables of `t` in `s`. -/
partial def pairedLams (ρ : List (String × String)) (t s : Sexp) : Option (List (String × Sexp)) :=
  let all (ρ : List (String × String)) (ts ss : List Sexp) : Option (List (String × Sexp)) :=
    if ts.length != ss.length then none else
      ((ts.zip ss).mapM fun (t, s) => pairedLams ρ t s).map List.flatten
  match t, s with
  | .atom a, .expr (.atom "lambda" :: _) =>
    -- a variable of the input is none of its lambdas
    if "lambda!".isPrefixOf a && !Inox.Input.sexpMentions a s then some [(a, s)] else none
  | .atom a, .atom b => if (ρ.lookup a).getD a == b then some [] else none
  | .expr [.atom q, .expr bs, b], .expr [.atom q', .expr bs', b'] =>
    if q != q' then none
    else if ["let", "lambda", "forall", "exists"].contains q then
      let name : Sexp → Option String := fun | .expr [.atom x, _] => some x | _ => none
      let rest : Sexp → List Sexp := fun | .expr (_ :: es) => es | e => [e]
      do
        let ls ← all ρ (bs.flatMap rest) (bs'.flatMap rest)
        let ls' ← pairedLams ((bs.filterMap name).zip (bs'.filterMap name) ++ ρ) b b'
        some (ls ++ ls')
    else do some ((← all ρ bs bs') ++ (← pairedLams ρ b b'))
  | .expr ts, .expr ss => all ρ ts ss
  | _, _ => none

/-- The lambdas in the expression `s`, those around others first. -/
partial def sexpLams : Sexp → List Sexp
  | s@(.expr (.atom "lambda" :: es)) => s :: es.flatMap sexpLams
  | .expr es => es.flatMap sexpLams
  | .atom _ => []

/-- The expression `s` with the values `θ` in the places of its atoms, and those of its lets in the places of their
variables. -/
partial def withoutLets (θ : List (String × Sexp)) : Sexp → Sexp
  | .expr [.atom "let", .expr ds, b] =>
    withoutLets (ds.filterMap (fun | .expr [.atom x, d] => some (x, withoutLets θ d) | _ => none) ++ θ) b
  | .expr es => .expr (es.map (withoutLets θ))
  | .atom a => (θ.lookup a).getD (.atom a)

/-- The lambdas of the source expression `s` where the expression `t` of the solver has symbols of lambdas, each with the
symbol, if the two are the same otherwise, up to the names of the functions of the solver. -/
partial def solverLams (t s : Sexp) : Option (List (String × Sexp)) :=
  let base (a : String) : String := (a.splitOn "!").headD a
  let all (ts ss : List Sexp) : Option (List (String × Sexp)) :=
    if ts.length != ss.length then none else ((ts.zip ss).mapM fun (t, s) => solverLams t s).map List.flatten
  match t, s with
  | .atom a, .expr (.atom "lambda" :: _) => if "lambda!".isPrefixOf a then some [(a, s)] else none
  | .atom a, .atom b => if a == b || (a.contains '!' && base a == base b) then some [] else none
  | .expr (.atom d :: ts), .expr (.expr [.atom "as", .atom "@", _] :: ss) =>
    if "dynLambda!".isPrefixOf d then all ts ss else none
  | .expr ts, .expr ss => all ts ss
  | _, _ => none

/-- The expressions in `s`, those around others first. -/
partial def sexpParts : Sexp → List Sexp
  | s@(.expr es) => s :: es.flatMap sexpParts
  | s => [s]

/-- The lambdas that the terms which other lambdas capture have, each with the symbol that names it: where the certificate
says that two lambdas are equal as they capture equal values, it has the terms of these, and the bodies of two of the
lambdas `sources` have the terms too. The symbols of the lambdas are in the order of the input. -/
def capturedLams (certificate : Sexp) (sources : List Sexp) : List (String × Sexp) :=
  let bodies := (sources.filterMap fun | .expr [_, _, b] => some (sexpParts b) | _ => none).zipIdx
  let isLam : Sexp → Bool := fun | .atom a => "lambda!".isPrefixOf a | _ => false
  let index : Sexp → Nat := fun | .atom a => ((a.splitOn "!")[1]?.bind (·.toNat?)).getD 0 | _ => 0
  let named (t : Sexp) : Bool := !isLam t && (sexpParts t).any isLam
  let within (t : Sexp) (ps : List Sexp) : Option (List (String × Sexp)) :=
    if named t then ps.findSome? (solverLams t) else some []
  -- where the term as a whole is none of the body, a part of it that has the lambda may be one
  let within (t : Sexp) (ps : List Sexp) : Option (List (String × Sexp)) := (within t ps).orElse fun _ =>
    match ((sexpParts t).filter named).filterMap fun t => ps.findSome? (solverLams t) with
    | [] => none
    | ls => some ls.flatten
  (Inox.Input.sectionOf certificate "rules").flatMap fun
    | .expr (.atom "LambdaEquality" :: .expr (.atom "args" :: args) :: _) => Option.getD (dflt := []) do
      let (u, v) ← args.findSome? fun | .expr [.atom "lambdas", u, v] => some (u, v) | _ => none
      let c ← args.findSome? fun | .expr [.atom "closures", c] => some c | _ => none
      let cs : List Sexp := match c with | .expr (.atom "and" :: cs) => cs | c => [c]
      let eqs : List (Sexp × Sexp) := cs.filterMap fun
        | .expr [.atom "=", a, b] => some (a, b)
        | _ => none
      if !eqs.any fun (a, b) => named a || named b then failure
      let pairs := bodies.flatMap fun p => bodies.map fun q => (p, q)
      let first := pairs.filter fun ((_, i), (_, j)) => if index u < index v then i < j else j < i
      (first ++ pairs).findSome? fun ((ps, _), (qs, _)) => do
        let ls ← eqs.mapM fun (a, _) => within a ps
        let ls' ← eqs.mapM fun (_, b) => within b qs
        some (ls ++ ls').flatten
    | _ => []

/-- The lambdas of the constraints as Inox simplifies them, which the solver has names for. -/
def simplifiedLams (certificate : Sexp) : List Sexp :=
  (Inox.Input.sectionOf certificate "simplifications").flatMap fun
    | .expr (.atom "expression" :: es) => es.flatMap fun
      | .expr (.atom "names" :: ps) => ps.flatMap sexpLams
      | _ => []
    | _ => []

/-- The lambdas in the bodies of the lambdas of the constraints that the certificate has no templates of,
each with the symbol that names it: nothing applies such a lambda, which another passes on, and it is
where the body of a template, or a term that a lambda captures (`capturedLams`), has the symbol. A lambda that captures a parameter of a lambda around it is
none of these: each value of the parameter gives another function value. The bodies of the templates are those of the lambdas
of the input, or of these as Inox simplifies them (`simplifiedLams`). -/
def innerTemplateLams (certificate : Sexp) : List (String × Sexp) :=
  let lams := templateLams certificate
  let sources := (((Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: es) => es.flatMap sexpLams
    | _ => []) ++ simplifiedLams certificate).eraseDups
  let vars (ps : List Sexp) : List (String × Sexp) := ps.filterMap fun
    | .expr [.atom x, S] => some (x, S)
    | _ => none
  let captures (sources : List Sexp) (s : Sexp) : Bool := sources.any fun l => match l with
    | .expr [_, .expr ps, b] => (vars ps).any (fun p => Inox.Input.sexpMentions p.1 s) && (sexpLams b).contains s
    | _ => false
  let inner := lams.flatMap fun
    | (_, .expr [_, .expr ps, b]) => sources.flatMap fun
      | .expr [_, .expr ps', b'] =>
        if (vars ps).map (·.2) != (vars ps').map (·.2) then [] else
          (pairedLams (((vars ps).map (·.1)).zip ((vars ps').map (·.1))) b b').getD []
      | _ => []
    | _ => []
  let lets := (((Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: c :: _) => sexpLams (withoutLets [] c)
    | _ => []) ++ simplifiedLams certificate).eraseDups
  let ofCaptured := (capturedLams certificate lets).filter fun (_, s) => !captures lets s
  let inner := inner.filter (fun (_, s) => !captures sources s) ++ ofCaptured
  inner.foldl (fun acc p => if (lams ++ acc).any (·.1 == p.1) then acc else acc ++ [p]) []

/-- The symbols of lambdas that the bodies of the templates of other lambdas apply, and that the certificate has no template
of: those that the solver makes of operations of the lambdas of the input (`unstatedOps`), where it unfolds none of
their applications. -/
def unstatedCodes (certificate : Sexp) : List String :=
  let lams := templateLams certificate
  ((lams.flatMap fun (_, s) => sexpParts s).filterMap fun
    | .expr (.expr [.atom "as", .atom "@", _] :: .atom l :: _) =>
      if "lambda!".isPrefixOf l && !lams.any (·.1 == l) then some l else none
    | _ => none).eraseDups

/-- The points where the templates of the certificate compare the applications of two functions `f` and `g`,
in equalities `f xs = g xs`, by the symbols of the functions. -/
partial def comparedAt : Sexp → List (String × String × List Sexp)
  | .expr [.atom "=", .expr (.expr [.atom "as", .atom "@", s] :: .atom f :: xs),
      .expr (.expr [.atom "as", .atom "@", s'] :: .atom g :: ys)] =>
    if s == s' && xs == ys && !xs.isEmpty then [(f, g, xs)] else []
  | .expr es => es.flatMap comparedAt
  | _ => []

/-- The expression `s` where an equality of a variable of `xs` with a function value `l` is that of their
applications at the arguments that `pts` gives for `l`. Where it gives none, the variable is equal to a lambda of
`lams`. The variables of `xs` are those of functions, by their sorts. The body of a lambda can't compare
functions by their values, and the solver makes such a lambda to tell its arguments apart where their
applications at these arguments differ. -/
partial def comparePoints (lams : List (String × Sexp)) (pts : String → List (List Sexp))
    (xs : List (String × Sexp)) (s : Sexp) : Sexp :=
  let at? (x l : String) : Option Sexp := do
    let S ← xs.lookup x
    if (xs.lookup l).isSome then none else
    let app (f : String) (as : List Sexp) : Sexp := .expr (.expr [.atom "as", .atom "@", S] :: .atom f :: as)
    let es := match lams.lookup l with
      | some (.expr [_, .expr ps, b]) =>
        let names := ps.filterMap fun | .expr [.atom y, _] => some y | _ => none
        ((pts l).filter (·.length == names.length)).map fun as =>
          Sexp.expr [.atom "=", app x as, atArgs (names.zip as) b]
      | _ => (pts l).map fun as => .expr [.atom "=", app x as, app l as]
    match es with
    | [] => if (lams.lookup l).isSome then some (.atom "true") else none
    | [e] => some e
    | es => some (.expr (.atom "and" :: es))
  match s with
  | .expr [.atom "=", .atom a, .atom b] => ((at? a b).orElse fun _ => at? b a).getD s
  | .expr es => .expr (es.map (comparePoints lams pts xs))
  | s => s

/-- The lambda `e`, with the lambdas of `lams` and `inner` inlined, where, if it compares its parameters with the
function values `ls`, it does so with each `l` at the points `pts ls l`. -/
def madeLam (lams inner : List (String × Sexp)) (pts : List String → String → List (List Sexp)) (e : Sexp) : Sexp :=
  match e with
  | .expr [.atom "lambda", .expr ps, b] =>
    let fs := ps.filterMap fun
      | .expr [.atom x, .expr (.atom "->" :: ss)] => some (x, .expr (.atom "->" :: ss))
      | _ => none
    let ls := (comparedWith (fs.map fun (x, _) => .atom x) 1000 b).filterMap fun
      | .atom l => some l
      | _ => none
    .expr [.atom "lambda", .expr ps, inlineAtoms (lams ++ inner) 1000 (comparePoints (lams ++ inner) (pts ls) fs b)]
  | e => inlineAtoms (lams ++ inner) 1000 e

/-- The constraints `true ∨ λ = λ` of the lambdas `λ` that the query of `r` names in its clauses
`true ∨ l = l`, as the reader of the input reads them, where `l` may also be a function without parameters
that lifts the lambda, or a call of one that captures constants of the input. The certificate has the lambdas in its templates (`templateLams`), which may mention
one another, or in the bodies of lambdas of the input
(`innerTemplateLams`), and names each by its symbol or by the constant that a step defines the symbol as
(`constDefs`). Where they compare their parameters with function values, they do so at the points at which the
certificate compares these (`comparePoints`, `pointsBefore`). The variables of the solver in these have their
names of the query. -/
def madeLams (certificate : Sexp) (checked : Checked) (r : TermSteps) : List Expr :=
  -- the variables of the steps for the calls of functions that lift lambdas which capture constants
  let called (e : Expr) : Option Id := r.fresh.findSome? fun
    | .define c t | .defineGuarded c _ t | .defineGuardedR c _ t =>
      match queryOf r.tuples (appIds r) [c, t] with
      | [.Variable l, e'@(.FunctionInvocation _ [] (_ :: _))] => if exprBeq e e' then some l else none
      | _ => none
    | _ => none
  -- the name of each clause, if it has one, and whether that is of a lambda that captures nothing
  let clauses : List (Option (Id × Bool)) :=
    ((queryOf r.tuples (appIds r) r.query).filter trueFirst).map fun
    | .Or (.BooleanLiteral true :: .Equals (.Variable l) (.Variable l') :: _) =>
      if l == l' then some (l, true) else none
    -- a function without parameters that lifts a lambda
    | .Or (.BooleanLiteral true :: .Equals (.FunctionInvocation l [] []) (.FunctionInvocation l' [] []) :: _) =>
      if l == l' then some (l, true) else none
    | .Or (.BooleanLiteral true :: .Equals e@(.FunctionInvocation _ [] (_ :: _)) _ :: _) => (called e).map (·, false)
    | _ => none
  if clauses.all (·.isNone) then [] else
  let lams := templateLams certificate
  let inner := innerTemplateLams certificate
  let names := logosNames checked ((lams ++ inner).map (·.1))
  let defs := (constDefs r.fresh).filterMap fun (l, c) =>
    match queryOf r.tuples (appIds r) [l, c] with
    | [.Variable l, .Variable c] | [.Variable l, .FunctionInvocation c [] []] => some (l, c)
    | _ => none
  let rows := (Inox.Input.sectionOf certificate "source-symbols").filterMap fun
    | row@(.expr (.atom x :: .atom "variable" :: _)) => some (x, row)
    | _ => none
  -- the variables of the solver, which the input lacks
  let own := (Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "symbols" :: ss) => ss.filterMap fun | .expr (.atom x :: _) => some x | _ => none
    | _ => []
  let rows := rows.filter fun (x, _) => !own.contains x
  -- the constraints of the input name sorts and constructors otherwise than the templates may do
  let renamed := atArgs ((sourceNames certificate).map fun (x, y) => (x, .atom y))
  let order := scriptOrder checked
  let vars := own ++ rows.map (·.1)
  -- the points, without those of parameters of the templates
  let pts := ((Inox.Input.sectionOf certificate "templates").flatMap comparedAt).eraseDups.filterMap fun
    (f, g, xs) => if (vars.filter fun w => xs.any (Inox.Input.sexpMentions w)).all fun w => (order.lookup w).isSome then
      some (f, g, xs, pointOrder order xs) else none
  let made (v : Id) (closed : Bool) : List Expr := match (lams ++ inner).find? fun (l, _) => match names.lookup l with
      | some l => l == v || defs.contains (l, v)
      | none => false
    with
  | none => []
  | some (l, e) =>
    let n := (order.lookup l).getD 0
    let e := madeLam lams inner (pointsBefore pts n) e
    let c : Sexp := .expr [.atom "or", .atom "true", .expr [.atom "=", e, e]]
    let rows := rows.filter fun (x, _) => Inox.Input.sexpMentions x e
    -- one that captures values of the solver is a lambda of the input at these (`comparedLams`), unless its body is only an
    -- operation, which the solver has a lambda for where it is in the body of another lambda
    let params : List String := match e with
      | .expr [_, .expr ps, _] => ps.filterMap fun | .expr [.atom x, _] => some x | _ => none
      | _ => []
    let isOp : Bool := match e with
      | .expr [_, _, .expr (_ :: es)] => es.all (· matches .atom _)
      | _ => false
    if !closed && !isOp && rows.any (!params.contains ·.1) then [] else
    let compares := (Inox.Input.sectionOf certificate "simplifications").all fun
      | .expr [.atom "function-equality", .atom "none"] => false
      | _ => true
    let certificate := match certificate with
      | .expr ss => Sexp.expr (ss.map fun
        | .expr (.atom "input" :: items) => .expr (.atom "input" :: items.filterMap (fun
            | .expr (.atom "constraint" :: _) => none
            | .expr (.atom "symbols" :: ss) => some (.expr (.atom "symbols" :: ss ++ rows.map fun p => renamed p.2))
            | item => some item) ++ [.expr [.atom "constraint", renamed c, .expr [.atom "encoded", c]]])
        -- the constraint compares the lambda also where the program compares no functions
        | .expr (.atom "simplifications" :: items) => .expr (.atom "simplifications" :: items.filter fun
            | .expr [.atom "function-equality", .atom "none"] => false
            | _ => true)
        | s => s)
      | s => s
    let σ := if rows.isEmpty then [] else logosNames checked (rows.map (·.1))
    match readInput certificate with
    | .ok R => R.query.map fun q =>
      let q := renVars 1000 (fun x => (σ.lookup x).getD x) q
      if closed && compares then q else match q with
        | .Or [_, .ExtEquals l _] | .Or [_, .PropEquals l _] | .PropOr [_, .ExtEquals l _] | .PropOr [_, .PropEquals l _] =>
          .Or [.BooleanLiteral true, .Equals l l]
        | q => q
    | .error _ => []
  let es := clauses.map fun c => (c.map fun (v, closed) => made v closed).getD []
  -- the link reads the constraints and the clauses one by one, so that a clause of no lambda has a constraint too
  if es.all (·.isEmpty) then [] else
    (es.map fun es => if es.isEmpty then [.Or [.BooleanLiteral true, .BooleanLiteral true]] else es).flatten

/-- The variables of the solver, with their types `tys`, that the constraints `es` mention. -/
def solverVars (tys : List (Id × Ty)) (es : List Expr) : List (Id × Ty) :=
  tys.filter fun (w, _) => es.any (occurs_free w ·)

/-- The constraints `es` of `madeLams`, and those of them that the input is extended by after the variables of the solver:
all, in their order, if one mentions such a variable. -/
def splitMade (tys : List (Id × Ty)) (es : List Expr) : List Expr × List Expr :=
  if (solverVars tys es).isEmpty then (es, []) else ([], es)

/-- The constraints `es` of the clauses `true ∨ l = l` of the query, where the lambda of a call `l` of a function that lifts
a lambda which `L`, the link of the input without these constraints, has in the body of another one is that lambda: in
lets that give the variables which it captures the values of the arguments of the call. The function then stands for
one lambda, in this body and in the constraint. A constant `l` that `L` has for a lambda of the input which captures only
variables of the input stands for this one too: the solver's template of it names the values of its body, as another lambda, by constants of its own. -/
def atCaptures (r : Inox.TermSteps) (L : Link) (es : List Expr) : List Expr :=
  let clauses := (queryOf r.tuples (appIds r) r.query).filter trueFirst
  es.zipIdx.map fun (e, i) => match e, clauses[i]? with
    | .Or [.BooleanLiteral true, .Equals (.Lambda _ _) _],
      some (.Or (.BooleanLiteral true :: .Equals (.FunctionInvocation c _ as) _ :: _)) =>
      Option.getD (dflt := e) do
        let (ps, b, _) ← L.lf.lookup c
        let xs ← L.la.lookup c
        if (L.ld.lookup c).any (!·.isEmpty) || as.length != xs.length then failure
        let ds ← (xs.zip as).mapM fun ((x, _), a) => match a with
          | .Variable y => some (x, (L.pre y).getD y)
          | _ => none
        let ds := ds.filter fun (x, y) => x != y
        if ds.any (fun d => ds.any (·.1 == d.2)) then failure
        let l := ds.foldr (fun (x, y) l => .Let x (.Variable y) l) (.Lambda ps b)
        some (.Or [.BooleanLiteral true, .Equals l l])
    | e, some (.Or (.BooleanLiteral true :: .Equals (.Variable c) _ :: _)) =>
      match L.lc.lookup c with
      | some (ps, b, _) =>
        let l := .Lambda ps b
        if (L.ld.lookup c).any (!·.isEmpty) || !((L.la.lookup c).getD []).all (fun (x, y) => L.pre y == some x) then e else
          match e with
          | .Or [t, .Equals (.Lambda _ _) _] => .Or [t, .Equals l l]
          | .Or [t, .ExtEquals (.Lambda _ _) _] => .Or [t, .ExtEquals l l]
          | .Or [t, .PropEquals (.Lambda _ _) _] => .Or [t, .PropEquals l l]
          | .PropOr [t, .ExtEquals (.Lambda _ _) _] => .PropOr [t, .ExtEquals l l]
          | .PropOr [t, .PropEquals (.Lambda _ _) _] => .PropOr [t, .PropEquals l l]
          | e => e
      | none => e
    | _, _ => e

/-- The constraints `late`, some of those of `splitMade`, whose lambdas are those of the bodies of the lambdas of the input `R` where the link
without these constraints has them there (`atCaptures`). `own` names constants of the query for variables of the input. -/
def lateMade [ByResults] (certificate : Sexp) (checked : Checked) (r : Inox.TermSteps) (R : InputRead) (own : List (Id × Id))
    (us : List (Id × Ty)) (late : List Expr) : List Expr :=
  if late.isEmpty then [] else
    atCaptures r (Link.choose certificate checked (R.addVars (us.map (·.1)) (us.map (·.2))) r (own ++ us.map fun (w, _) => (w, w))) late

end Inox.Joined
