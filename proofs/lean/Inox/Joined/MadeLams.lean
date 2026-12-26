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

/-- The lambdas of the templates of the certificate, each with the symbol that names it: the source of the
template of a lambda gives its application to its parameters, with the sorts of these, and its body. -/
def templateLams (certificate : Sexp) : List (String × Sexp) :=
  (Inox.Input.sectionOf certificate "templates").filterMap fun
    | .expr (.atom _ :: .expr (.atom "params" :: _) ::
        .expr (.atom "function" ::
          .expr (.expr [.atom "as", .atom "@", .expr (.atom "->" :: ss)] :: .atom l :: xs) :: b :: _) :: _) =>
      if ss.length == xs.length + 1 then
        some (l, .expr [.atom "lambda", .expr ((xs.zip ss).map fun (x, s) => .expr [x, s]), b])
      else none
    | _ => none

/-- The lambdas of the source expression `s` where the expression `t` of a template has symbols, each with the
symbol, if the two are the same otherwise, up to the names `ρ` of the variables of `t` in `s`. -/
partial def pairedLams (ρ : List (String × String)) (t s : Sexp) : Option (List (String × Sexp)) :=
  let all (ρ : List (String × String)) (ts ss : List Sexp) : Option (List (String × Sexp)) :=
    if ts.length != ss.length then none else
      ((ts.zip ss).mapM fun (t, s) => pairedLams ρ t s).map List.flatten
  match t, s with
  | .atom a, .expr (.atom "lambda" :: _) => some [(a, s)]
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

/-- The lambdas in the bodies of the lambdas of the constraints that the certificate has no templates of,
each with the symbol that names it: nothing applies such a lambda, which another passes on, and it is
where the body of a template has the symbol. A lambda that captures a parameter of a lambda around it is
none of these: each value of the parameter gives another function value. -/
def innerTemplateLams (certificate : Sexp) : List (String × Sexp) :=
  let lams := templateLams certificate
  if lams.isEmpty then [] else
  let sources := ((Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: es) => es.flatMap sexpLams
    | _ => []).eraseDups
  let vars (ps : List Sexp) : List (String × Sexp) := ps.filterMap fun
    | .expr [.atom x, S] => some (x, S)
    | _ => none
  let captures (s : Sexp) : Bool := sources.any fun l => match l with
    | .expr [_, .expr ps, b] => (vars ps).any (fun p => Inox.Input.sexpMentions p.1 s) && (sexpLams b).contains s
    | _ => false
  let inner := lams.flatMap fun
    | (_, .expr [_, .expr ps, b]) => sources.flatMap fun
      | .expr [_, .expr ps', b'] =>
        if (vars ps).map (·.2) != (vars ps').map (·.2) then [] else
          (pairedLams (((vars ps).map (·.1)).zip ((vars ps').map (·.1))) b b').getD []
      | _ => []
    | _ => []
  inner.foldl (fun acc p => if (lams ++ acc).any (·.1 == p.1) || captures p.2 then acc else acc ++ [p]) []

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
          Sexp.expr [.atom "=", app x as, inlineAtoms (names.zip as) 1000 b]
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
that lifts the lambda. The certificate has the lambdas in its templates (`templateLams`), which may mention
one another, or in the bodies of lambdas of the input
(`innerTemplateLams`), and names each by its symbol or by the constant that a step defines the symbol as
(`constDefs`). Where they compare their parameters with function values, they do so at the points at which the
certificate compares these (`comparePoints`, `pointsBefore`). The variables of the solver in these have their
names of the query. -/
def madeLams (certificate : Sexp) (checked : Checked) (r : TermSteps) : List Expr :=
  let named := (queryOf r.tuples (appIds r) r.query).filterMap fun
    | .Or (.BooleanLiteral true :: .Equals (.Variable l) (.Variable l') :: _) =>
      if l == l' then some l else none
    -- a function without parameters that lifts a lambda
    | .Or (.BooleanLiteral true :: .Equals (.FunctionInvocation l [] []) (.FunctionInvocation l' [] []) :: _) =>
      if l == l' then some l else none
    | _ => none
  if named.isEmpty then [] else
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
  let order := scriptOrder checked
  let vars := own ++ rows.map (·.1)
  -- the points, without those of parameters of the templates
  let pts := ((Inox.Input.sectionOf certificate "templates").flatMap comparedAt).eraseDups.filterMap fun
    (f, g, xs) => if (vars.filter fun w => xs.any (Inox.Input.sexpMentions w)).all fun w => (order.lookup w).isSome then
      some (f, g, xs, pointOrder order xs) else none
  named.flatMap fun v => match (lams ++ inner).find? fun (l, _) => match names.lookup l with
      | some l => l == v || defs.contains (l, v)
      | none => false
    with
  | none => []
  | some (l, e) =>
    let n := (order.lookup l).getD 0
    let e := madeLam lams inner (pointsBefore pts n) e
    let c : Sexp := .expr [.atom "or", .atom "true", .expr [.atom "=", e, e]]
    let rows := rows.filter fun (x, _) => Inox.Input.sexpMentions x e
    let certificate := match certificate with
      | .expr ss => Sexp.expr (ss.map fun
        | .expr (.atom "input" :: items) => .expr (.atom "input" :: items.filterMap (fun
            | .expr (.atom "constraint" :: _) => none
            | .expr (.atom "symbols" :: ss) => some (.expr (.atom "symbols" :: ss ++ rows.map (·.2)))
            | item => some item) ++ [.expr [.atom "constraint", c, .expr [.atom "encoded", c]]])
        | s => s)
      | s => s
    let σ := if rows.isEmpty then [] else logosNames checked (rows.map (·.1))
    match readInput certificate with
    | .ok R => R.query.map (renVars 1000 fun x => (σ.lookup x).getD x)
    | .error _ => []

/-- The variables of the solver, with their types `tys`, that the constraints `es` mention. -/
def solverVars (tys : List (Id × Ty)) (es : List Expr) : List (Id × Ty) :=
  tys.filter fun (w, _) => es.any (occurs_free w ·)

end Inox.Joined
