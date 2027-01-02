/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
public import Inox.Lowering
public import Inox.Encoders
public import Inox.Meanings
public import Inox.Opaque
import all Logos.Sexp

@[expose] public section

/-!
The checker of the certificates that Inox prints for its unsat answers, as the Scala checker
`inox.certificates.Checker` of `proofs` (see `proofs/certificates/README.md`): each assert of the
certificate's script is a clause that a rule of `unrolling.RuleKernel` builds, or an assumption,
and the proof assumes asserts of the script only, as they are. `Inox.Accept` then has Logos check
the proof.

It lowers the source of every template to the syntax of the session (`Inox.Lowering`), and
refuses a certificate with a source that doesn't lower, as the Scala checker does. It doesn't
check that the clauses of a template are those of its source, which the Scala checker does; it
keeps the defining equations of the functions, for `Inox/Unfold.lean`.
-/

namespace Inox

open Logos (Sexp)

abbrev Check := Except String

def fail {α : Type} (msg : String) : Check α := .error msg

/-- The arguments of a rule, by name. -/
structure Arguments where
  kind : String
  byName : List (String × List Sexp)

namespace Arguments

def make (kind : String) (args : List Sexp) : Check Arguments := do
  let byName ← args.mapM fun arg => match arg with
    | .expr (.atom name :: terms) => pure (name, terms)
    | other => fail s!"{text other} is not an argument of a {kind} rule"
  if (byName.map (·.1)).eraseDups.length != byName.length then fail s!"a {kind} rule has an argument twice"
  pure ⟨kind, byName⟩

def has (args : Arguments) (name : String) : Bool := args.byName.any (·.1 == name)

def opt (args : Arguments) (name : String) : Check (Option Sexp) :=
  match args.byName.lookup name with
  | none => pure none
  | some [term] => pure (some term)
  | some terms => fail s!"the argument {name} of a {args.kind} rule has {terms.length} terms"

def one (args : Arguments) (name : String) : Check Sexp := do
  match ← args.opt name with
  | some term => pure term
  | none => fail s!"a {args.kind} rule has no argument {name}"

def several (args : Arguments) (name : String) (size : Option Nat := none) : Check (List Sexp) :=
  match args.byName.lookup name with
  | none => fail s!"a {args.kind} rule has no argument {name}"
  | some terms =>
    if size.all (· == terms.length) then pure terms
    else fail s!"the argument {name} of a {args.kind} rule has {terms.length} terms"

/-- Checks that the rule only has the arguments `names`. -/
def only (args : Arguments) (names : List String) : Check Unit :=
  match args.byName.find? fun arg => !names.contains arg.1 with
  | some arg => fail s!"a {args.kind} rule has no argument {arg.1}"
  | none => pure ()

end Arguments

def guarded (guard : Option Sexp) (e : Sexp) : Sexp :=
  match guard with
  | some g => mkImplies g e
  | none => e

/-- `e` is `x` or has it among its subterms. -/
partial def mentionsSexp (x : Sexp) (e : Sexp) : Bool :=
  e == x || match e with
    | .expr es => es.any (mentionsSexp x)
    | _ => false

/-- The clause of the quantifier of the literal `quantification` where `blocker` holds. A quantifier that
is asserted has the literal `true`, which the solver simplifies the clause to. -/
def holdsClause (blocker : Sexp) : Sexp → Sexp
  | .atom "true" => tt
  | quantification => mkImplies blocker quantification

/-- The clauses of the rule of kind `kind` on `args`, for the rules that don't instantiate a
template (see `unrolling.RuleKernel` in Inox). -/
def ruleClauses (kind : String) (args : Arguments) : Check (List Sexp) := do
  match kind with
  | "Define" =>
    args.only ["guard", "literal", "value"]
    pure [guarded (← args.opt "guard") (mkEq (← args.one "literal") (← args.one "value"))]
  | "Enables" =>
    args.only ["blocker", "target"]
    pure [mkImplies (← args.one "blocker") (← args.one "target")]
  | "Hypothesis" =>
    args.only ["literal", "condition", "fact"]
    pure [mkImplies (mkAnd [← args.one "literal", ← args.one "condition"]) (← args.one "fact")]
  | "Root" =>
    args.only ["start"]
    pure [← args.one "start"]
  | "Typed" =>
    args.only ["blocker", "typing"]
    pure [mkImplies (← args.one "blocker") (mkEq (← args.one "typing") tt)]
  | "Holds" =>
    args.only ["blocker", "quantification"]
    pure [holdsClause (← args.one "blocker") (← args.one "quantification")]
  | "Unreachable" =>
    args.only ["literal", "under"]
    pure [guarded (← args.opt "under") (mkNot (← args.one "literal"))]
  | "Decreases" =>
    args.only ["blocker", "decrease", "unless"]
    let decrease ← args.one "decrease"
    let fact := match ← args.opt "unless" with
      | some diverges => mkOr [decrease, diverges]
      | none => decrease
    pure [mkImplies (← args.one "blocker") fact]
  | "Congruence" =>
    args.only ["premises", "result"]
    pure [mkImplies (mkAnd (← args.several "premises")) (← args.one "result")]
  | "Witness" =>
    args.only ["start", "differ", "failures"]
    let differ ← args.one "differ"
    let distinguished ←
      if args.has "failures" then do
        match ← args.several "failures" (some 2) with
        | [err1, err2] => pure (mkOr [mkNot (mkEq err1 err2), mkAnd [mkNot err1, mkNot err2, differ]])
        | _ => fail "a Witness rule has two failures"
      else pure differ
    pure [mkImplies (← args.one "start") distinguished]
  | "Outside" =>
    args.only ["start", "element", "sets"]
    let element ← args.one "element"
    let sets ← args.several "sets" none
    if sets.any (mentionsSexp element) then fail "a set of an Outside rule mentions its element"
    let start ← args.one "start"
    pure (sets.map fun set => mkImplies start (mkNot (app "set.member" [element, set])))
  | "Dispatched" =>
    args.only ["blocker", "rest"]
    pure [mkImplies (mkNot (← args.one "rest")) (mkNot (← args.one "blocker"))]
  | "DispatchFailure" =>
    args.only ["enabler", "application", "body"]
    pure [mkImplies (← args.one "enabler") (mkEq (← args.one "application") (← args.one "body"))]
  | "SameLambda" =>
    args.only ["start", "lambda", "representative"]
    pure [mkImplies (← args.one "start") (mkEq (← args.one "lambda") (← args.one "representative"))]
  | "LambdaEquality" =>
    args.only ["blocker", "lambdas", "closures", "intensional"]
    match ← args.several "lambdas" (some 2) with
    | [lambda1, lambda2] =>
      let equals := mkEq lambda1 lambda2
      let blocker ← args.one "blocker"
      match ← args.opt "closures", args.has "intensional" with
      | some eqs, true => pure [mkImplies blocker (mkEq eqs equals)]
      | none, true => pure [mkImplies blocker (mkNot equals)]
      | some eqs, false => pure [mkImplies (mkAnd [blocker, eqs]) equals]
      | none, false => pure []
    | _ => fail "a LambdaEquality rule has two lambdas"
  | other => fail s!"{other} is not a kind of rule"

/-- The tag of a clause of a template: the case of the template generator that made it and its
role in that case (`ClauseTag` in Inox), or `none` for a clause that the generator didn't tag. -/
abbrev ClauseTag := Option (String × String)

/-- What a certificate has, once checked. -/
structure Checked where
  asserts : Nat
  rules : Nat
  instances : Nat
  assumptions : Nat
  templates : Nat
  /-- the source of each template, lowered to the syntax of the session -/
  lowered : Array Lowering.Source
  /-- cvc5's proof, in the CPC of Logos -/
  cpc : List Sexp
  /-- the script of the clauses -/
  script : List Sexp
  /-- each rule's kind and clauses, in the order of the rules, as cvc5 prints testers -/
  applied : List (String × List Sexp)
  /-- the asserts that are assumptions of the query, as cvc5 prints testers -/
  query : List Sexp
  /-- the asserts that are assumptions of completeness, as cvc5 prints testers -/
  complete : List Sexp
  /-- the commands of the script of the templates -/
  templateScript : List Sexp := []
  /-- the defining equation `(= call body)` of each template whose source is a function -/
  sources : List Sexp := []
  /-- the defining equation `(= (@ l x1 … xn) body)` of each template whose source is the
  application of a lambda `l` -/
  lambdaSources : List Sexp := []
  /-- the checks of the refined results of the functions of `sources`: the function, the sort of
  its result, and for each refinement of it, innermost first, the variable of the result and the
  predicate (`Lowering.Tables.resultChecks`) -/
  resultChecks : List (String × Sexp × List (String × Sexp)) := []
  /-- for each rule, in the order of `applied`, the definitions `(symbol, meaning)` of the local
  symbols of its instance (`Inox/Meanings.lean`), when it is the instance of a template -/
  defined : List (List (Sexp × Sexp)) := []
  /-- the declarations of the functions of the captures of lambdas that `defined` calls
  (`Inox.liftDefined`), after those of the script -/
  lambdaDecls : List Sexp := []
  /-- for the lambdas of `lambdaSources` that are such calls, the equation of the call at the
  captures with the lambda, and that of the application of the lambda with its body, which reads the
  captures (`Inox.liftDefined`) -/
  liftSources : List Sexp := []
  /-- the lambdas of the constraints of the input (`lambdasOf`), read with the symbols of the
  session -/
  queryLambdas : List Sexp := []
  /-- the source `t` of each instance of a template whose source is an expression `(expression t)`,
  that an `Instance` rule of kind `expression` names, with the instance's values for its symbols -/
  expressions : List Sexp := []
  /-- the positions in `expressions` of the statements `(=> l (assume (forall …) true))` of the
  literals `l` of quantifiers whose truth the source expressions don't determine
  (`undetermined`) -/
  truths : List Nat := []
  /-- the positions in `applied` of the `Instance` rules of kind `counterexample` -/
  counterexamples : List Nat := []
  /-- the counterexamples of the quantifier of each rule of `counterexamples`, in the order of its
  variables (`(counterexample k …)`) -/
  skolems : List (List Sexp) := []
  /-- what the trusted steps of cvc5's proof conclude, which `cpc` assumes in their place -/
  trusted : List Sexp := []
  /-- how many of `trusted` are about the symbols that stand for what Logos doesn't read
  (`Inox/Opaque.lean`): these are facts, which hold where the symbols mean what SMT-LIB says -/
  opaqueTrusted : Nat := 0
  /-- the tag of each clause of each rule, as `applied` (`Rules.tags`) -/
  tags : List (List ClauseTag) := []
  /-- the symbols that the unrolling left open, which no rule defines (`(unconstrained …)`) -/
  unconstrained : List Sexp := []
  /-- for each rule, in the order of `applied`, the values that its instance makes, which are fresh
  where it is (`(made …)`), and none for a rule that is no instance -/
  made : List (List Sexp) := []
  /-- the start of each `Unfold` instance of a template whose source is a call, its blocker, with
  that call at the instance's values (`Inox/Rules/Model.lean`) -/
  starts : List (Sexp × Sexp) := []
  /-- the function that applies the values of each variable of the session of a type of functions
  (`Inox.appliersOf`) -/
  appliers : List (String × String) := []
  /-- the lambdas of the constraints that Inox simplifies, as it simplifies them, as `queryLambdas`, where the
  simplification removes symbols from them (`Inox.sameSymbols`) -/
  steppedLambdas : List Sexp := []
  /-- the other lambdas of these constraints, as Inox simplifies them, where they are none of `queryLambdas` -/
  reducedLambdas : List Sexp := []
  /-- for each rule, in the order of `applied`, the template of its instance and the values that the
  instance gives the template's symbols, in the order of the certificate (`(instance k ((x v) …))`, whose
  clauses are those of the template with these values, `checkRule`), and none for a rule that is no
  instance; as the certificate prints them, which `abstracted` doesn't change -/
  unfolds : List (Option (Nat × List (Sexp × Sexp))) := []
  /-- the parameters and the clauses of each template, as `unfolds` numbers them -/
  templateClauses : List (List Sexp × List Sexp) := []

/-- The names that the lets of `e` bind. -/
def letNames : Sexp → List String
  | .expr es => (match es with
      | .atom "let" :: .expr bs :: _ => bs.filterMap fun | .expr (.atom x :: _) => some x | _ => none
      | _ => []) ++ es.attach.flatMap fun ⟨e, _⟩ => letNames e
  | _ => []

/-- The lambdas `l` and `l'` have the same parameters and mention the same symbols of the script, as a lambda and
what a simplification of the operations or of the lets of its body gives. -/
def sameSymbols (l l' : Sexp) : Bool :=
  let symbols (l : Sexp) : List String :=
    let bound := letNames l
    (atomsS l).filter fun x => x.contains '!' && !bound.contains x
  (match l, l' with
    | .expr (_ :: ps :: _), .expr (_ :: ps' :: _) => ps == ps'
    | _, _ => false) &&
  let xs := symbols l; let ys := symbols l'
  xs.all ys.contains && ys.all xs.contains

/-- The function that applies the values of each variable of a type of functions among the rows `symbols` of the
certificate's tables: that of the session of the variable's type, or that of the sources (`Lowering.applyName`)
where the session has none and a row of the type has its sort. -/
def appliersOf (symbols : List Sexp) : List (String × String) :=
  let sorts : List (String × Sexp) := symbols.filterMap fun
    | .expr [_, _, .atom T, k@(.expr (.atom "->" :: _))] | .expr [_, .atom "variable", _, .atom T, k@(.expr (.atom "->" :: _))] =>
      some (T, Lowering.erase k)
    | _ => none
  let fns : List (String × String) := symbols.filterMap fun
    | .expr [.atom d, .atom "application", .atom T, _] => some (T, d)
    | _ => none
  symbols.filterMap fun
    | .expr (.atom x :: .atom "variable" :: _ :: .atom T :: _) =>
      ((fns.lookup T).or ((sorts.lookup T).map Lowering.applyName)).map (x, ·)
    | _ => none

/-- The name, the premises and the conclusion of a trusted step of a CPC proof
`(step @p :rule trust :premises (...) :args (F))`, which concludes `F`. -/
def trustedStep : Sexp → Option (Sexp × List Sexp × Sexp)
  | .expr (.atom "step" :: name :: items) =>
    let field (k : String) : Option Sexp :=
      ((items.zip (items.drop 1)).find? fun | (.atom k', _) => k' == k | _ => false).map (·.2)
    match field ":rule", field ":premises", field ":args" with
    | some (.atom "trust"), ps, some (.expr [formula]) =>
      some (name, (match ps with | some (.expr ps) => ps | _ => []), formula)
    | _, _, _ => none
  | _ => none

/-- The names of the assumptions and the steps of a CPC proof whose conclusions it writes, with
these. -/
def conclusions (cpc : List Sexp) : List (Sexp × Sexp) := cpc.filterMap fun
  | .expr (.atom "assume" :: name :: formula :: _) => some (name, formula)
  | .expr (.atom "assume-push" :: name :: formula :: _) => some (name, formula)
  | .expr (.atom "step" :: _ :: .atom ":rule" :: _) => none
  | .expr (.atom "step" :: name :: formula :: _) => some (name, formula)
  | _ => none

/-- The trusted step `name` of the premises `ps` and the conclusion `formula`, as what it trusts,
that the premises, of the conclusions `known`, imply the conclusion, and the steps that conclude
`formula` from it: none where a premise has no conclusion that the proof writes. -/
def trustPremises (known : List (Sexp × Sexp)) (name : String) (ps : List Sexp) (formula : Sexp) :
    Option (Sexp × Sexp × List Sexp) :=
  (ps.mapM fun p => (known.lookup p).map (p, ·)).map fun qs =>
    let concls := qs.foldr (fun q acc => (Sexp.expr [.atom "=>", q.2, acc.headD formula]) :: acc) [formula]
    let trusted := concls.headD formula
    let label (k : Nat) : Sexp := .atom (if k == qs.length then name else s!"{name}.trusted.{k}")
    (.atom s!"{name}.trusted.0", trusted, qs.zipIdx.map fun (q, k) =>
      .expr [.atom "step", label (k + 1), (concls.drop (k + 1)).headD formula, .atom ":rule",
        .atom "modus_ponens", .atom ":premises", .expr [q.1, label k]])

/-- The text of the proof of a certificate, for a CPC checker. -/
def Checked.proof (c : Checked) : String := "\n".intercalate (c.cpc.map text) ++ "\n"

def assertsOf (script : List Sexp) : Array Sexp :=
  (script.filterMap fun command => match command with
    | .expr [.atom "assert", t] => some t
    | _ => none).toArray

def index (e : Sexp) (bound : Nat) (what : String) : Check Nat :=
  match e with
  | .atom a =>
    match if !a.isEmpty && a.all Char.isDigit then a.toNat? else none with
    | some n => if n < bound then pure n else fail s!"{a} is not the index of an assert of {what}"
    | none => fail s!"{a} is not the index of an assert of {what}"
  | other => fail s!"{text other} is not the index of an assert of {what}"

def isAtom : Sexp → Bool
  | .atom _ => true
  | _ => false

/-- A template: its parameters, and its clauses. -/
abbrev Template := List Sexp × List Sexp

/-- Whether `e` is the list of the tags of a template's clauses. -/
def isTagsList : Sexp → Bool
  | .expr (.atom "tags" :: _) => true
  | _ => false

/-- The tags of a template's clauses, `(tags <tag> ...)`, one per clause, where it has them. -/
def tagsOf (i : String) (n : Nat) : List Sexp → Check (List ClauseTag)
  | [] => pure (List.replicate n none)
  | .expr (.atom "tags" :: tags) :: _ => do
    if tags.length != n then fail s!"template {i} has {tags.length} tags for {n} clauses"
    tags.mapM fun
      | .atom "_" => pure none
      | .expr [.atom k, .atom r] => pure (some (k, r))
      | other => fail s!"{text other} is not the tag of a clause of template {i}"
  | other :: _ => fail s!"{text other} is not the tags of the clauses of template {i}"

/-- The state of the check of the rules: the asserts that a rule or an assumption names, the
symbols that the rules introduce, each with the kind of the rule that does, and the number of
instances of templates. -/
structure Rules where
  named : Array Bool
  introduced : Std.HashMap String String := {}
  instances : Nat := 0
  applied : Array (String × List Sexp) := #[]
  /-- the definitions of the local symbols of each rule's instance, as `applied` -/
  defined : Array (List (Sexp × Sexp)) := #[]
  /-- the values that each rule's instance makes, as `applied`, and the empty list for a rule that
  is no instance -/
  made : Array (List Sexp) := #[]
  /-- for each rule, as `applied`, the template of its instance and the values that the instance gives the
  template's symbols (`(instance k ((x v) …))`), and none for a rule that is no instance -/
  unfolds : Array (Option (Nat × List (Sexp × Sexp))) := #[]
  /-- the meanings of the local symbols of the templates, by template -/
  meanings : Std.HashMap Nat (List (String × Sexp)) := {}
  /-- the source expressions of the instances of `expression` kind, instantiated -/
  expressions : Array Sexp := #[]
  /-- the positions in `expressions` of the statements of literals of quantifiers
  (`Checked.truths`) -/
  truths : Array Nat := #[]
  /-- the symbols that instances introduce (see `freshSymbol`), each with the instance's template -/
  byInstances : Std.HashMap String Nat := {}
  /-- the values that the instances of expressions `(= p e)` define each symbol as (see
  `Facts`), with the blocker of each instance (none for an `Instance` rule) and the witnesses of
  the value, the terms of the instance that the value is where its blocker holds -/
  definedAs : Std.HashMap String (List (Option Sexp × Sexp × List Sexp)) := {}
  /-- the positions in `applied` of the `Instance` rules of kind `counterexample` -/
  counterexamples : Array Nat := #[]
  /-- the counterexamples that each rule of `counterexamples` states -/
  skolems : Array (List Sexp) := #[]
  /-- the tag of each clause of each rule, as `applied`: those of its template's clauses for an
  instance, and none for the other rules -/
  tags : Array (List ClauseTag) := #[]
  /-- the blocker of each `Unfold` instance of a template whose source is a call, with that call
  at the instance's values -/
  starts : Array (Sexp × Sexp) := #[]

def Rules.introduce (state : Rules) (symbol : Sexp) (kind : String) : Check Rules :=
  match symbol with
  | .atom a =>
    if a == "true" || a == "false" then fail s!"{a}, which a {kind} rule introduces, is not a symbol" else
    match state.introduced.get? a, state.byInstances.get? a with
    | some other, _ => fail s!"{a} is introduced by both a {other} and a {kind} rule"
    | none, some t => fail s!"{a} is introduced by both an instance of template {t} and a {kind} rule"
    | none, none => pure { state with introduced := state.introduced.insert a kind }
  | other => fail s!"{text other}, which a {kind} rule introduces, is not a symbol"

/-- The symbol that an instance of the template `t` introduces, which is `again` when its instances
all introduce it (see `freshSymbol`). -/
def Rules.introduceBy (state : Rules) (symbol : Sexp) (t : Nat) (again : Bool) : Check Rules :=
  match symbol with
  | .atom a =>
    if a == "true" || a == "false" then fail s!"{a}, which an instance of template {t} introduces, is not a symbol" else
    match state.introduced.get? a, state.byInstances.get? a with
    | some other, _ => fail s!"{a} is introduced by both a {other} rule and an instance of template {t}"
    | none, some t' =>
      if again && t' == t then pure state
      else fail s!"{a} is introduced by both an instance of template {t'} and an instance of template {t}"
    | none, none => pure { state with byInstances := state.byInstances.insert a t }
  | other => fail s!"{text other}, which an instance of template {t} introduces, is not a symbol"

/-- The symbol `p` that an expression `(= p e)` defines, under its assumptions, with `e`. -/
def definedBy : Sexp → Option (Sexp × Sexp)
  | .expr [.atom "assume", _, body] => definedBy body
  | .expr [.atom "=", p@(.atom _), e] => some (p, e)
  | _ => none

/-- The symbol of a template that its instances introduce, if any, with whether all of them
introduce the same one: the lambda whose body the template is, `(@ f x1 … xn)`, which must be a
symbol of the template and not a parameter, as its instances define the lambda, and the parameter
`p` of an expression `(= p e)`, such as the result of a probe, which its instance defines as `e`.
The last component says whether `e` is a typing (`isTyping`), such as that of the result of a call,
whose instances may instead give `p` the value `true`: such an instance defines nothing, and states
the typing, which the semantics of the certificates takes as `true` (`Inox.typingsTrue`). -/
def freshSymbol (isTyping : Sexp → Bool) (i : String) (params : List Sexp) :
    Lowering.Source → Check (Option (Sexp × Bool × Bool))
  | .function (.expr (.expr [.atom "as", .atom "@", _] :: f :: _)) _ _ =>
    if params.contains f then fail s!"the lambda {text f} whose body template {i} is is one of its parameters"
    else pure (some (f, true, false))
  | .expression t _ => pure ((definedBy t).filter (params.contains ·.1) |>.map fun (p, e) => (p, false, isTyping e))
  | _ => pure none

/-- The value `e` of the expression `(= p e)` that the instances of a template of the parameters
`params` define `p` as. -/
def definitionValue (params : List Sexp) : Lowering.Source → Option Sexp
  | .expression t _ =>
    let rec value : Sexp → Option Sexp
      | .expr [.atom "assume", _, body] => value body
      | .expr [.atom "=", p@(.atom a), v] =>
        if params.contains p && !Lowering.Tables.mentionsAtom a v then some v else none
      | _ => none
    value t
  | _ => none

/-!
The values that instances define a symbol as. Instances that define a symbol as the same value,
such as the read of the representation of a value of a quotient under several blockers, define
it alike, and so do instances under blockers that can't both hold, such as the reads of a value in
the branches that build it. Instances also define a symbol in turn where each value is that of a
term of the instance (a witness) where its blocker holds, which the facts show: the reads of the
representation of a value of a quotient, as the construction that the body of a call builds it
from, or as the representation of the call, are each the value of the call where they are read.
This is the port of `definedAs` of the Scala checker.
-/

/-- The facts that the witnesses are shown from: the clauses of the `Define` rules and of the
instances that define no symbol, such as the bodies of functions, and those of the `Unreachable` rules,
which hold however the symbols that instances define are defined. The blockers that they define as conjunctions of literals are
the values of these blockers. The representations of the calls of functions are the calls, as
members of the classes that the calls are (see `Ref.CallRepresentation` in Inox), and the class
functions are the identity on the classes of the session. -/
structure Facts where
  blockers : Std.HashMap String Sexp := {}
  /-- What holds where a blocker does: the blockers that its `Enables` rules enable, and that the
  calls under it don't fail, as its `Unreachable` rules say. -/
  enabled : Std.HashMap String (List Sexp) := {}
  /-- The blockers that enable a blocker, which only holds where one of them does. -/
  enablers : Std.HashMap String (List Sexp) := {}
  /-- What holds everywhere: that the calls of the `Unreachable` rules under no blocker don't fail. -/
  always : List Sexp := []
  /-- The literals of conjunctions that don't hold where a blocker does: that a call of the body of a quantifier fails,
  where the blocker states that the instance at a counterexample doesn't hold. -/
  refuted : List (String × List Sexp) := []
  /-- Each equation holds where all its guards do, such as the equation of the result of a call
  that may fail, which holds where its path does and the call doesn't fail. Its sides are followed
  by what they are `normalized`. -/
  equations : List (List Sexp × (Sexp × Sexp) × Sexp × Sexp) := []
  representations : Std.HashMap String String := {}
  classFunctions : Std.HashSet String := {}

namespace Facts

/-- `e` with its classes as their representations and the representations of calls as the
calls. -/
partial def normalized (f : Facts) : Sexp → Sexp
  | .expr [.atom c, x] =>
    if f.classFunctions.contains c then f.normalized x
    else match f.representations.get? c with
      | some g => .expr [.atom g, f.normalized x]
      | none => .expr [.atom c, f.normalized x]
  | .expr (.atom c :: args) =>
    match f.representations.get? c with
    | some g => .expr (.atom g :: args.map f.normalized)
    | none => .expr (.atom c :: args.map f.normalized)
  | .expr items => .expr (items.map f.normalized)
  | a => a

/-- What holds where the literals `bs` do, with `seen`: the literals of the conjunctions that they
are, the blockers that they enable, the only blockers that enable them, and, with `several`, what
holds where each of the blockers that enable them does. -/
partial def implied (f : Facts) (seen : Std.HashSet String) (bs : List Sexp) (several : Bool := true) :
    Std.HashSet String :=
  match bs with
  | [] => seen
  | b :: bs =>
    let t := text b
    if seen.contains t then f.implied seen bs several else
      let literals := match f.blockers.get? t with
        | some (.expr (.atom "and" :: ls)) => ls
        | _ => []
      let next := literals ++ (f.enabled.get? t).getD []
      let seen := seen.insert t
      match (f.enablers.get? t).getD [] with
      | [] => f.implied seen (next ++ bs) several
      | [e] => f.implied seen (next ++ e :: bs) several
      | e :: es =>
        if several then
          let others := es.map fun e => f.implied {} [e] false
          -- the texts of the literals, which is how they are looked up
          let common := (f.implied {} [e] false).toList.filter fun x => others.all (·.contains x)
          f.implied seen (next ++ common.map (.atom ·) ++ bs) several
        else f.implied seen (next ++ bs) several

/-- What holds where the literals `bs` do (`implied`), also that the last literal of a conjunction of `refuted` doesn't,
where the others do. -/
def holding (f : Facts) (bs : List Sexp) : Std.HashSet String := Id.run do
  let mut seen := f.implied {} bs
  for _ in f.refuted do
    let next := f.refuted.filterMap fun (g, ls) => if !seen.contains g then none else
      match ls.filter fun l => !seen.contains (text l) with
      | [l] => if seen.contains (text (.expr [.atom "not", l])) then none else some (.expr [.atom "not", l])
      | _ => none
    if next.isEmpty then break
    seen := f.implied seen next
  return seen

/-- `x` holds where all of `holding` do: it is one of them, or the conjunction of literals that hold
there. -/
partial def holdsIn (f : Facts) (holding : Std.HashSet String) (x : Sexp) (depth : Nat := 0) : Bool :=
  depth < 64 && (holding.contains (text x) ||
    (match x with
      | .atom a => match f.blockers.get? a with
        | some (.expr (.atom "and" :: xs)) => xs.all (f.holdsIn holding · (depth + 1))
        | _ => false
      | _ => false))

/-- The negated literals of the conjunction that `b` is. -/
partial def negated (f : Facts) (b : Sexp) (depth : Nat := 0) : List Sexp :=
  if depth ≥ 64 then [] else match b with
  | .expr [.atom "not", x] => [x]
  | .atom a => match f.blockers.get? a with
    | some (.expr (.atom "and" :: bs)) => bs.flatMap (f.negated · (depth + 1))
    | _ => []
  | _ => []

def disjoint (f : Facts) (b1 b2 : Sexp) : Bool :=
  let shown (b b' : Sexp) := match f.negated b with
    | [] => false
    | ls => let holding := f.holding [b']; ls.any (f.holdsIn holding ·)
  shown b1 b2 || shown b2 b1

/-- The facts show that `witness` is `value` where `blocker` holds, without the facts that
mention `symbol`, which the instance defines. -/
def shows (f : Facts) (witness value : Sexp) (blocker : Option Sexp) (symbol : String) : Bool := Id.run do
  let target := text (f.normalized value)
  let holding := f.holding (blocker.toList ++ f.always)
  let usable := f.equations.filterMap fun (gs, (l, r), sides) =>
    if gs.all (f.holdsIn holding ·) && !Lowering.Tables.mentionsAtom symbol l &&
      !Lowering.Tables.mentionsAtom symbol r then some sides else none
  let start := f.normalized witness
  let mut seen : Std.HashSet String := Std.HashSet.emptyWithCapacity.insert (text start)
  let mut frontier := [start]
  let mut fuel := 256
  while !frontier.isEmpty && !seen.contains target && seen.size < 256 && fuel > 0 do
    fuel := fuel - 1
    let mut next : List Sexp := []
    for t in frontier do
      for (l, r) in usable do
        for n in (if l == t then [r] else []) ++ (if r == t then [l] else []) do
          if !seen.contains (text n) then
            seen := seen.insert (text n)
            next := n :: next
    frontier := next.reverse
  seen.contains target

end Facts

/-- The facts of the rules `ruleLines` (see `Facts`), where `defining` says which templates
define a symbol. -/
def Facts.make (clauses : Array Sexp) (defining : Array Bool) (session : Array Lowering.Entry)
    (ruleLines : List Sexp) : Check Facts := do
  let mut blockers : Std.HashMap String Sexp := {}
  let mut enabled : Std.HashMap String (List Sexp) := {}
  let mut enablers : Std.HashMap String (List Sexp) := {}
  let mut always : List Sexp := []
  let mut equations : Array (List Sexp × Sexp × Sexp) := #[]
  -- the instances that a blocker states don't hold, and those that are disjunctions
  let mut negated : List (Sexp × Sexp) := []
  let mut disjunctions : List (Sexp × Sexp × List Sexp) := []
  let mut conjunctions : List (Sexp × Sexp × List Sexp) := []
  for line in ruleLines do
    match line with
    | .expr (.atom "Enables" :: _ :: is) =>
      for i in is do
        if let .expr [.atom "=>", b, target] := clauses[← index i clauses.size "the script"]! then
          enabled := enabled.insert (text b) (target :: (enabled.get? (text b)).getD [])
          let bs := (enablers.get? (text target)).getD []
          if !bs.contains b then enablers := enablers.insert (text target) (b :: bs)
    | .expr (.atom "Unreachable" :: _ :: is) =>
      for i in is do
        match clauses[← index i clauses.size "the script"]! with
        | .expr [.atom "=>", b, l] => enabled := enabled.insert (text b) (l :: (enabled.get? (text b)).getD [])
        | l => always := l :: always
    | .expr (.atom kind :: .expr (.atom "args" :: _) :: rest) =>
      let (template, indices) := match rest with
        | .expr (.atom "instance" :: t :: _) :: is => (some t, is)
        | is => (none, is)
      let fact ← match template with
        | some t => do pure (!defining[← index t defining.size "the templates"]!)
        | none => pure (kind == "Define")
      if fact then
        for i in indices do
          match clauses[← index i clauses.size "the script"]! with
          | .expr [.atom "=", .atom b, v@(.expr (.atom "and" :: _))] => blockers := blockers.insert b v
          | .expr [.atom "=", .atom b, v@(.atom _)] =>
            if kind == "Define" then blockers := blockers.insert b (.expr [.atom "and", v])
            else equations := equations.push ([], .atom b, v)
          | .expr [.atom "=>", g, .expr [.atom "not", i]] => negated := (g, i) :: negated
          | .expr [.atom "=>", g, .expr [.atom "=", i, .expr [.atom "=>", _, .expr (.atom "or" :: es)]]] =>
            disjunctions := (g, i, es) :: disjunctions
          | .expr [.atom "=>", g, .expr [.atom "=>", u, .expr [.atom "=", l, r]]] =>
            equations := equations.push ([g, u], l, r)
          | .expr [.atom "=>", g, .expr [.atom "=", e, .expr (.atom "and" :: ls)]] => conjunctions := (g, e, ls) :: conjunctions
          | .expr [.atom "=>", g, .expr [.atom "=", l, r]] => equations := equations.push ([g], l, r)
          | .expr [.atom "=", l, r] => equations := equations.push ([], l, r)
          | _ => pure ()
    | _ => pure ()
  let functions := session.toList.filter (·.kind == "function")
  let representations := session.toList.filterMap fun e =>
    if e.kind == "call-representation" then
      (functions.find? fun g => g.descriptions == e.descriptions && g.sort == e.sort).map (e.name, ·.name)
    else none
  let refuted := negated.flatMap fun (g, i) => disjunctions.flatMap fun (g', i', es) =>
    if g == g' && i == i' then (conjunctions.filter fun (g', e, _) => g == g' && es.contains e).map fun c => (text g, c.2.2)
    else []
  let facts : Facts :=
    { blockers, enabled, enablers, always, refuted, representations := Std.HashMap.ofList representations,
      classFunctions := Std.HashSet.ofList (session.toList.filterMap fun e =>
        if e.kind == "quotient-class" then some e.name else none) }
  pure { facts with equations := equations.toList.map fun (gs, l, r) =>
    (gs, (l, r), facts.normalized l, facts.normalized r) }

/-- The defined functions of the sources, of no sort parameters, of which the session has no
instance, such as one that only the body of a quantified equivalence calls, which the solver
never unrolled: the session is given a symbol of each, the name of the source where the session
has no symbol of that name, with its declaration, which the script then has. Such a function is
one of the query that no equation defines: the link gives it the lowering of its body. -/
def missingFunctions (tables : Lowering.Tables) (declarations : List Sexp) :
    Lowering.Tables × List Sexp := Id.run do
  let sortsOf (xs : List Sexp) : Option (List Sexp) := xs.mapM fun
    | .expr [_, s] => some s
    | _ => none
  let signatures : List (String × List Sexp × Sexp) := declarations.flatMap fun d => match d with
    | .expr [.atom k, .atom f, .expr xs, range, _] =>
      if k == "define-fun" || k == "define-fun-rec" then
        ((sortsOf xs).map fun ss => (f, ss, range)).toList
      else []
    | .expr [.atom "define-funs-rec", .expr decs, _] => decs.filterMap fun
      | .expr [.atom f, .expr xs, range] => (sortsOf xs).map fun ss => (f, ss, range)
      | _ => none
    | _ => []
  let mut tables := tables
  let mut decls : List Sexp := []
  for (f, ss, range) in signatures do
    if let some src := tables.source f "function" then
      let id := src.descriptions.head?
      let present := tables.session.any fun e => e.kind == "function" && e.descriptions.head? == id
      if !present && !tables.sessionNames.contains f then
        if let (.ok ss, .ok R) := (ss.mapM tables.lowerSort, tables.lowerSort range) then
          let e : Lowering.Entry := ⟨f, "function", src.descriptions, some (.expr [])⟩
          tables := { tables with
            session := tables.session.push e
            sessionNames := tables.sessionNames.insert f e }
          decls := decls ++ [app "declare-fun" [.atom f, .expr ss, R]]
  pure (tables, decls)

/-- `m` is the typing of a value, `((as typing!0 T) mode x)`, or the inhabitedness of a type,
`(as inhabited!0 T)`: an application of a marker of Inox's typings. -/
def isTypingMarker (tables : Lowering.Tables) (m : Sexp) : Bool :=
  let head : Sexp → Option String
    | .expr [.atom "as", .atom a, _] => some a
    | .expr (.expr [.atom "as", .atom a, _] :: _) => some a
    | .expr (.atom a :: _) => some a
    | .atom a => some a
    | _ => none
  match head m with
  | some a => tables.isMarker a && match tables.source a "uninterpreted" with
    | some e => e.name.startsWith "typing" || e.name.startsWith "inhabited"
    | none => false
  | none => false

/-- Whether the literal `x` of a quantifier is in the statement `e` elsewhere than where the
quantifier is false where `e` holds, `pos` saying whether `e` holds or not: where it is only in
such places, its counterexample says all of it, and `e` states the instance there in its place. -/
partial def undetermined (x : String) (pos : Bool) : Sexp → Bool
  | .atom a => a == x && pos
  | .expr [.atom "not", a] => undetermined x (!pos) a
  | .expr [.atom "=>", a, b] => undetermined x (!pos) a || undetermined x pos b
  | .expr (.atom "and" :: es) | .expr (.atom "or" :: es) => es.any (undetermined x pos)
  | .expr [.atom "assume", c, b] =>
    Lowering.Tables.mentionsAtom x c || undetermined x pos b
  | .expr [.atom "ite", c, a, b] =>
    Lowering.Tables.mentionsAtom x c || undetermined x pos a || undetermined x pos b
  | .expr es => es.any (Lowering.Tables.mentionsAtom x)

/-- What the instances of a source of kind `expression` state: the expression
(`Lowering.Tables.statement`), and that the quantifier of each literal of a quantifier that the
expression doesn't determine (`undetermined`) holds where the literal does. -/
def statements (tables : Lowering.Tables) (source : Lowering.Source) : List Sexp :=
  match tables.statement source with
  | none => []
  | some e => e :: source.meanings.filterMap fun (l, q) => match l, q with
    | .atom x, .expr (.atom "forall" :: _) =>
      if undetermined x true e then
        tables.statement (.expression (app "=>" [l, app "assume" [q, .atom "true"]])
          source.meanings)
      else none
    | _, _ => none

/-- The statements, among those `ss` of the template of a quantifier's instance (`statements`), of the quantifiers in its body that
hold or fail where the body fails, and not only fail (`undetermined`), and whose own bodies have lambdas: the template of the instance at a counterexample
states the instances of these only where the solver makes them, with the lambdas that it makes for them. -/
def belowStatements : List Sexp → List Sexp
  | .expr [.atom "=", _, b] :: ss => ss.filter fun
    | .expr [.atom "=>", .atom x, q] => undetermined x false b && (atomsS q).contains "lambda"
    | _ => false
  | _ => []

/-- The head of the definition `(inox.lambda l ((x a) ..))` of the value of the lambda `l` of a
template, in an instance that gives the values `a` to its parameters `x`: Logos doesn't read the
binder of `l`, so that a call of a function of what `l` captures stands for it
(`Inox.liftDefined`). -/
def lambdaIn : String := "inox.lambda"

/-- The lambdas of `e` that aren't in another one, to the depth `n`, each under the lets that it is
under, without those that mention a variable of a quantifier. -/
def lambdasOf : Nat → Sexp → List Sexp
  | 0, _ => []
  | _ + 1, l@(.expr (.atom "lambda" :: _)) => [l]
  | n + 1, .expr [.atom "let", bs, b] =>
    lambdasOf n bs ++ (lambdasOf n b).map fun l => .expr [.atom "let", bs, l]
  | n + 1, .expr (.atom h :: .expr bs :: es) =>
    let ls := (.expr bs :: es).flatMap (lambdasOf n)
    if h == "forall" || h == "exists" then
      let xs := bs.filterMap fun | .expr (.atom x :: _) => some x | _ => none
      ls.filter fun l => !(atomsS l).any xs.contains
    else ls
  | n + 1, .expr es => es.flatMap (lambdasOf n)
  | _, _ => []

/-- The symbols of the lambdas of `e`, to the depth `n`. -/
def lambdaAtoms : Nat → Sexp → List String
  | 0, _ => []
  | _ + 1, l@(.expr (.atom "lambda" :: _)) => atomsS l
  | n + 1, .expr es => es.flatMap (lambdaAtoms n)
  | _, _ => []

/-- The symbols of the term `v` of a template that stand for lambdas of the source `e` that `v` is
the value of, with these lambdas, to the depth `n`: `e` may be a lambda itself, or have lambdas in
the arguments of its operations and calls, such as in the components of a tuple. The call of an
uninterpreted function is the application of its code in the template, which may assume that its
typings hold. -/
def namedLambdas : Nat → Sexp → Sexp → List (String × Sexp)
  | 0, _, _ => []
  | _ + 1, .atom v, l@(.expr (.atom "lambda" :: _)) => [(v, l)]
  | n + 1, .expr [.atom "assume", _, v], e => namedLambdas n v e
  | n + 1, .expr (h :: vs), .expr (h' :: es) =>
    let all (vs es : List Sexp) : List (String × Sexp) :=
      if vs.length == es.length then (vs.zip es).flatMap fun (v, e) => namedLambdas n v e else []
    if h == h' then all vs es else match h, vs with
      | .expr [.atom "as", .atom "@", _], _ :: vs => all vs es
      | _, _ => []
  | _, _, _ => []

/-- The quantifiers of `e`, to the depth `n`: the variables that each binds, and its body. -/
def forallsOf : Nat → Sexp → List (List String × Sexp)
  | 0, _ => []
  | n + 1, .expr es =>
    (match es with
      | [.atom "forall", .expr bs, b] =>
        [(bs.filterMap fun | .expr (.atom x :: _) => some x | _ => none, b)]
      | _ => []) ++ es.flatMap (forallsOf n)
  | _, _ => []

/-- `e` with the values of the lets in quantifiers, to the depth `n`, in the places of their variables, where lambdas
capture these and the values mention no variable of `bound`, those that the quantifiers bind: the solver takes such
lambdas out of the quantifiers. -/
def inlineQuantLets : Nat → List String → Sexp → Sexp
  | 0, _, e => e
  | _ + 1, _, l@(.expr (.atom "lambda" :: _)) => l
  | n + 1, bound, .expr [.atom "let", .expr [.expr [.atom x, d]], b] =>
    if !bound.isEmpty && !(atomsS d).any bound.contains && (lambdaAtoms 1000 b).contains x then
      inlineQuantLets n bound (substitute (Std.HashMap.ofList [(x, d)]) [] b)
    else .expr [.atom "let", .expr [.expr [.atom x, inlineQuantLets n bound d]],
      inlineQuantLets n (if bound.isEmpty then [] else x :: bound) b]
  | n + 1, bound, .expr [.atom "forall", .expr bs, b] =>
    let xs := bs.filterMap fun | .expr (.atom x :: _) => some x | _ => none
    .expr [.atom "forall", .expr bs, inlineQuantLets n (xs ++ bound) b]
  | n + 1, bound, .expr es => .expr (es.map (inlineQuantLets n bound))
  | _, _, a => a

/-- The source `s` with the lets of the quantifiers of an expression in place (`inlineQuantLets`). -/
def inlineSource : Lowering.Source → Lowering.Source
  | .expression t ms => .expression (inlineQuantLets 1000 [] t) (ms.map fun (l, r) => (l, inlineQuantLets 1000 [] r))
  | s => s

/-- The symbols of the term `v` of a template that stand for lambdas of `e`, with these lambdas, to
the depth `n`, where `v` is `e` but for them, for assumptions, and for symbols that stand for what
`ms` gives. -/
def lambdasFor (ms : List (Sexp × Sexp)) : Nat → Sexp → Sexp → Option (List (String × Sexp))
  | 0, _, _ => none
  | n + 1, .expr [.atom "assume", _, v], e | n + 1, v, .expr [.atom "assume", _, e] =>
    lambdasFor ms n v e
  | _ + 1, .atom v, l@(.expr (.atom "lambda" :: _)) => some [(v, l)]
  | n + 1, .atom v, e => if e == .atom v then some [] else (ms.lookup (.atom v)).bind (lambdasFor ms n · e)
  | n + 1, .expr vs, .expr es =>
    if vs.length != es.length then none
    else ((vs.zip es).mapM fun (v, e) => lambdasFor ms n v e).map List.flatten
  | _, _, _ => none

/-- The symbols of the template of the source `t`, with the meanings `ms` and the parameters
`params`, that stand for the lambdas of the body of one of the quantifiers `qs`, which `t` is
at the last parameters, with the lambdas and these parameters by the variables of the quantifier
(`lambdaIn`). -/
def quantifiedLambdas (qs : List (List String × Sexp)) (params : List Sexp) (t : Sexp)
    (ms : List (Sexp × Sexp)) : List (String × Sexp) :=
  (qs.findSome? fun (xs, b) =>
    let as := params.drop (params.length - xs.length)
    let b := substitute (Std.HashMap.ofList (xs.zip as)) [] b
    if as.length != xs.length then none else
    -- the body of the instance may be under the guard of the typings of the variables, and in a
    -- disjunction with the symbol of its failure, where its evaluation may fail
    let body (t : Sexp) : Option (List (String × Sexp)) := (lambdasFor ms 1000 t b).or (match t with
      | .expr [.atom "or", t, .atom _] => lambdasFor ms 1000 t b
      | _ => none)
    match (body t).or (match t with
      | .expr [.atom "=>", _, t] => body t
      | _ => none) with
    | some (v :: vs) => some ((v :: vs).map fun (v, l) => (v, l, xs.zip as))
    | _ => none).getD [] |>.map fun (v, l, xs) =>
      (v, .expr [.atom lambdaIn, substitute (Std.HashMap.ofList (xs.filterMap fun
        | (x, .atom a) => some (a, .atom x)
        | _ => none)) [] l, .expr (xs.map fun (x, a) => .expr [.atom x, a])])

/-- The meaning of the lambda that an application of a lambda gives, `(inox.nested call body)`: the
body of that lambda, as the source of its template has it, at the arguments of the call, where the
symbol that this is the meaning of is in the place of the lambda. -/
def nestedIn : String := "inox.nested"

/-- `e` with the term that `ps` gives in the place of each of its subterms that `ps` has. -/
def replaceTerms (ps : List (Sexp × Sexp)) : Sexp → Sexp
  | .atom a => (ps.lookup (.atom a)).getD (.atom a)
  | .expr es => (ps.lookup (.expr es)).getD (.expr (es.attach.map fun ⟨e, _⟩ => replaceTerms ps e))

/-- Checks that the asserts that the rule `line` names are its clauses. -/
def checkRule (clauses : Array Sexp) (templates : Array Template)
    (templateTags : Array (List ClauseTag)) (sources : Array (List Sexp))
    (givens : Array (List (String × Sexp) × Option Sexp)) (lambdas : Array (List (String × Sexp)))
    (fresh : Array (Option (Sexp × Bool × Bool))) (defValues : Array (Option Sexp)) (facts : Facts)
    (state : Rules) (line : Sexp) :
    Check Rules := do
  match line with
  | .expr (.atom kind :: .expr (.atom "args" :: args) :: rest) =>
    let arguments ← Arguments.make kind args
    let (instance?, made?, indices) := match rest with
      | .expr [.atom "instance", template, .expr values] :: indices => (some (template, values), none, indices)
      | .expr [.atom "instance", template, .expr values, .expr (.atom "made" :: made)] :: indices =>
        (some (template, values), some made, indices)
      | indices => (none, none, indices)
    if instance?.isSome && made?.isNone then fail s!"an instance of a {kind} rule doesn't list the values that it makes"
    let made := made?.getD []
    let is ← indices.mapM (index · clauses.size "the script")
    if is.isEmpty then fail s!"a {kind} rule names no assert"
    let state := { state with named := is.foldl (fun named i => named.set! i true) state.named }
    let isInstance := kind == "Unfold" || kind == "Instance"
    match instance? with
    | some (template, values) =>
      if !isInstance then fail s!"a {kind} rule has an instance"
      if kind == "Unfold" then arguments.only ["blocker", "failure"]
      else
        arguments.only ["expression", "axiom", "counterexample", "failure"]
        if (["expression", "axiom", "counterexample"].filter arguments.has).length != 1 then
          fail "an Instance rule is of one kind"
        if arguments.has "failure" && arguments.has "expression" then
          fail "the instance of an expression doesn't fail"
      let ti ← index template templates.size "the templates"
      let (params, body) := templates[ti]!
      let pairs ← values.mapM fun value => match value with
        | .expr [symbol, value] => pure (symbol, value)
        | other => fail s!"{text other} is not the value of a symbol"
      if (pairs.map (text ·.1)).eraseDups.length != pairs.length then fail "an instance gives a symbol two values"
      if (pairs.map (text ·.1)).take params.length != params.map text then
        fail "an instance doesn't give the values of its template's parameters first"
      -- the template's other symbols are replaced by symbols of the instance
      match (pairs.drop params.length).find? fun pair => !isAtom pair.1 || !isAtom pair.2 with
      | some (symbol, value) => fail s!"{text symbol} is replaced by {text value}, and they are not both symbols"
      | none => pure ()
      -- the values that the instance makes are values of its template's symbols
      if let some m := made.find? fun m => !pairs.any (·.2 == m) then
        fail s!"{text m} is made by an instance, and it is not the value of one of its template's symbols"
      -- the counterexamples of a quantifier are values of its template's symbols
      let skolems := (arguments.byName.lookup "counterexample").getD []
      if kind == "Instance" && arguments.has "counterexample" && skolems.isEmpty then
        fail "a counterexample instance doesn't give its counterexample"
      if let some k := skolems.find? fun k => !pairs.any (·.2 == k) then
        fail s!"{text k} is a counterexample of an instance, and it is not the value of one of its template's symbols"
      -- a parameter is a symbol, or a term that the template has as it is
      let values : Std.HashMap String Sexp := Std.HashMap.ofList (pairs.filterMap fun pair => match pair.1 with
        | .atom symbol => some (symbol, pair.2)
        | _ => none)
      let terms := pairs.filterMap fun pair => if isAtom pair.1 then none else some (text pair.1, pair.2)
      let instClauses := body.map fun clause => testers (simplified (substitute values terms clause))
      let instantiated : Std.HashSet String := Std.HashSet.ofList (instClauses.map text)
      for i in is do
        if !instantiated.contains (text (testers clauses[i]!)) then
          fail s!"assert {i}, {text clauses[i]!}, is not a clause of the instance that a {kind} rule names"
      -- the instances of a lambda's template all define the same lambda
      let state ← match fresh[ti]?.join with
        | some (symbol, again, typing) =>
          let s := substitute values terms symbol
          if typing && s == .atom "true" then pure state else
            match defValues[ti]?.join, s with
            | some v, .atom sa =>
              let value := substitute values terms v
              let blocker ← if kind == "Unfold" then some <$> arguments.one "blocker" else pure none
              let earlier := (state.definedAs.get? sa).getD []
              -- the terms of the instance that the value is, where its blocker holds
              let witnesses := (pairs.take params.length).map (·.2) |>.filter fun w =>
                w != s && (w == value || facts.shows w value blocker sa)
              -- an instance that defines the symbol as the value that each other instance defined
              -- it as, or under a blocker that can't hold with theirs, introduces nothing new
              let agrees := !earlier.isEmpty && earlier.all fun (b, v', ws) =>
                v' == value || (match b, blocker with
                  | some b, some b' => facts.disjoint b b'
                  | _, _ => false) || ws.any witnesses.contains
              let state ← if agrees then pure state else state.introduceBy s ti again
              pure { state with definedAs := state.definedAs.insert sa (earlier ++ [(blocker, value, witnesses)]) }
            | _, _ => state.introduceBy s ti again
        | none => pure state
      let isCx := kind == "Instance" && arguments.has "counterexample"
      let counterexamples := if isCx then
        state.counterexamples.push state.applied.size else state.counterexamples
      let skolemsAll := if isCx then state.skolems.push skolems else state.skolems
      let applied := state.applied.push (kind, instClauses)
      -- the definitions of the instance's local symbols, which nothing relies on
      let ms := match state.meanings.get? ti with
        | some ms => ms
        | none =>
          let (symbols, call) := givens[ti]?.getD ([], none)
          Meanings.meanings params ((pairs.drop params.length).filterMap fun pair =>
            match pair.1 with
            | .atom a => some a
            | _ => none) body symbols call
      -- the symbols of the instance that the source gives the meaning `true` or a typing, which
      -- are not its local symbols, such as the inhabitedness of a type (`isTypingMarker`)
      let locals := (pairs.drop params.length).filterMap fun pair => match pair.1 with
        | .atom a => some a
        | _ => none
      let globals := ((givens[ti]?.getD ([], none)).1.filter fun (v, m) =>
        (m == .atom "true" || (typingSymbol m).isSome) && !locals.contains v && !(params.map text).contains v &&
          !ms.any (·.1 == v))
      -- the lambdas that the body of the source creates, which the template names
      let inTemplate (l : Sexp) : Sexp := .expr [.atom lambdaIn, testers l,
        .expr ((pairs.take params.length).map fun (x, a) => .expr [x, testers a])]
      let named := ((lambdas[ti]?.getD []).filter fun (v, _) =>
          v != nestedIn && !ms.any (·.1 == v)).map fun (v, l) =>
        (testers (substitute values terms (.atom v)), match l with
          | .expr [.atom h, l, .expr xs] => if h == lambdaIn then
              .expr [.atom lambdaIn, testers l, .expr (xs.map fun
                | .expr [x, a] => .expr [x, testers (substitute values terms a)]
                | x => x)]
            else inTemplate (.expr [.atom h, l, .expr xs])
          | l => inTemplate l)
      -- those that the body of a lambda creates, which the template doesn't name
      let nested := match (givens[ti]?.getD ([], none)).2, (lambdas[ti]?.getD []).lookup nestedIn with
        | some call, some b => (locals.filter fun v => (symbols b).contains v && !ms.any (·.1 == v)).map fun v =>
          (testers (substitute values terms (.atom v)), Sexp.expr [.atom nestedIn,
            testers (substitute values terms call), testers (substitute values terms b)])
        | _, _ => []
      let defs := (ms ++ globals).map (fun (v, m) =>
        (testers (substitute values terms (.atom v)), testers (typingSymbolCalls (substitute values terms m)))) ++ named ++ nested
      -- the source expression of the instance, which the query asserts
      let stated := if kind == "Instance" && arguments.has "expression" then
        (sources[ti]?.getD []).map (testers ∘ substitute values terms) else []
      let expressions := state.expressions ++ stated.toArray
      -- the statements after the expression are those of the literals of its quantifiers
      let truths := state.truths ++
        (((List.range stated.length).drop 1).map (state.expressions.size + ·)).toArray
      -- and those of the quantifiers below one at its counterexample, as in `∃ n. ∀ m. φ`
      let below := if isCx then (belowStatements (sources[ti]?.getD [])).map (testers ∘ substitute values terms) else []
      let truths := truths ++ ((List.range below.length).map (expressions.size + ·)).toArray
      let expressions := expressions ++ below.toArray
      -- the start of the instance, its blocker, and the call that its source is, instantiated
      let starts := match kind, (givens[ti]?.getD ([], none)).2, arguments.byName.lookup "blocker" with
        | "Unfold", some call, some [b] => state.starts.push (testers b, testers (substitute values terms call))
        | _, _, _ => state.starts
      pure { state with instances := state.instances + 1, applied := applied, expressions, truths, starts,
                        counterexamples, skolems := skolemsAll,
                        tags := state.tags.push (templateTags[ti]?.getD []),
                        defined := state.defined.push defs, made := state.made.push made,
                        unfolds := state.unfolds.push (some (ti, pairs)),
                        meanings := state.meanings.insert ti ms }
    | none =>
      if isInstance then fail s!"a {kind} rule has no instance"
      let built := (← ruleClauses kind arguments).map testers
      let expected := built.map text
      -- the definition of a literal that is `true`, such as that of the typing of a function value that
      -- its producer has checked, defines nothing: it states that the typing holds
      let kind := if kind == "Define" && (match arguments.one "literal" with
        | .ok (.atom "true") => true
        | _ => false) then "Typed" else kind
      let state := { state with applied := state.applied.push (kind, built),
                                defined := state.defined.push [], made := state.made.push [],
                                unfolds := state.unfolds.push none,
                                tags := state.tags.push (built.map fun _ => none) }
      for i in is do
        if !expected.contains (text (testers clauses[i]!)) then
          fail s!"assert {i}, {text clauses[i]!}, is not a clause of the {kind} rule that names it"
      match kind with
      | "Define" | "Hypothesis" => state.introduce (← arguments.one "literal") kind
      | "Root" => state.introduce (← arguments.one "start") kind
      | "Outside" => state.introduce (← arguments.one "element") kind
      | _ => pure state
  | other => fail s!"{text other} is not a rule"

/-- The certificate with the terms that Logos doesn't read, constant arrays and floating-point
numbers, made declared symbols in everything that Logos reads (`Inox/Opaque.lean`), the
declarations of these symbols in its proof, and the steps of `arrays-select-const` trusted ones,
whose conclusions it assumes after its other assumptions. -/
def Checked.abstracted (c : Checked) : Checked :=
  if !(c.cpc.any Opaque.needed || c.script.any Opaque.needed || c.templateScript.any Opaque.needed) then c else
  let run : Opaque.M Checked := do
    let cpc ← c.cpc.mapM Opaque.absCommand
    let script ← c.script.mapM Opaque.absCommand
    let templateScript ← c.templateScript.mapM Opaque.absCommand
    -- the clauses of the rules are in the form of cvc5's proofs (`testers`), whose conversions of
    -- floating-point numbers the abstraction reads as SMT-LIB writes them
    let t := fun e => Opaque.absTerm [] (Opaque.smtIndexed e)
    let applied ← c.applied.mapM fun (k, cs) => do pure (k, ← cs.mapM t)
    let query ← c.query.mapM t
    let complete ← c.complete.mapM t
    let sources ← c.sources.mapM t
    let lambdaSources ← c.lambdaSources.mapM t
    let defined ← c.defined.mapM (·.mapM fun (v, m) => do pure (v, ← t m))
    let expressions ← c.expressions.mapM t
    let skolems ← c.skolems.mapM (·.mapM t)
    let trusted ← c.trusted.mapM t
    let unconstrained ← c.unconstrained.mapM t
    let made ← c.made.mapM (·.mapM t)
    let resultChecks ← c.resultChecks.mapM fun (f, sort, cs) => do
      let a ← t (.atom f)
      let d ← Opaque.absCommand (.expr [.atom "declare-fun", .atom "_", .expr [], sort])
      let cs' ← cs.mapM fun (y, p) => do
        let z ← t (.atom y)
        pure ((match z with | .atom z => z | _ => y), ← t p)
      pure ((match a with | .atom g => g | _ => f),
        (match d with | .expr [_, _, _, S] => S | _ => sort), cs')
    pure { c with
      cpc := cpc, script := script, templateScript := templateScript,
      applied := applied, query := query, complete := complete, sources := sources,
      lambdaSources := lambdaSources, defined := defined, expressions := expressions,
      skolems := skolems, trusted := trusted, unconstrained := unconstrained, made := made,
      resultChecks := resultChecks }
  let (a, st) := run.run {}
  -- the steps that became trusted ones conclude what they trust, which the proof assumes after
  -- its other assumptions, before its first step
  let isAssume (s : Sexp) : Bool := match s with
    | .expr (.atom "assume" :: _) => true
    | _ => false
  let newly := a.cpc.filterMap fun s => match trustedStep s with
    | some (name, [], formula) => some (name, formula)
    | _ => none
  let rest := a.cpc.filter fun s => (trustedStep s).isNone
  let last := (rest.zipIdx.filter fun (s, _) => isAssume s).getLast?.map (·.2 + 1) |>.getD 0
  let cpc := rest.take last ++ newly.map (fun (n, f) => Sexp.expr [.atom "assume", n, f]) ++
    rest.drop last
  let trusted := a.trusted ++ newly.map (·.2)
  let defs := Opaque.definesOpaque cpc
  { a with cpc := Opaque.withDeclarations st cpc, trusted := trusted,
           opaqueTrusted := (trusted.filter (Opaque.mentions defs)).length }

/-- How many trusted steps of the proof the theorems take as holding in every model: those that
aren't about the symbols that stand for what Logos doesn't read. -/
def Checked.trustedSteps (c : Checked) : Nat := c.trusted.length - c.opaqueTrusted

/-- The version of the format that the checker checks. -/
def version : String := "9"

/-- Whether `s` is the section of the certificate named `name`. -/
def isSection (name : String) : Sexp → Bool
  | .expr (.atom n :: _) => n == name
  | _ => false

/-- The certificate without its `(unconstrained …)` section, and the symbols that the section
lists, if it has one: the symbols that the unrolling left open. -/
def withoutUnconstrained : Sexp → Sexp × Option (List Sexp)
  | .expr items => match items.find? (isSection "unconstrained") with
    | some (.expr (_ :: symbols)) => (.expr (items.filter (!isSection "unconstrained" ·)), some symbols)
    | _ => (.expr items, none)
  | c => (c, none)

/-- The declaration `(declare-datatypes (S₁ … Sₙ) (D₁ … Dₙ))` as declarations of its groups of
mutually recursive datatypes, each after those of the datatypes that it refers to, and, in a
group, in the order of the declaration. Datatypes that refer to each other must be declared
together, but cvc5 also prints datatypes together where they only refer one to the other, and
Logos resolves a reference to a datatype of the same declaration only where it is the sort of a
field, not where it is inside of another sort, such as the `UPair` of a field of sort
`(Set UPair)`: such a field would have another sort than the values of `UPair`. Declared apart,
`UPair` is a sort of its own before the declaration of the datatype with the field. The
declarations declare the same datatypes, and a datatype that refers to itself, or to a datatype
that refers to it, stays with it in its group. Any other command is left as it is. -/
def splitDatatypes (command : Sexp) : List Sexp :=
  match command with
  | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
    let n := sorts.length
    let names := sorts.map fun s => match s with
      | .expr [.atom a, _] => a
      | _ => ""
    if n != decls.length || n < 2 || names.contains "" then [command] else Id.run do
      let ds := decls.toArray
      let ns := names.toArray
      -- `refers[i][j]`: the declaration of the `i`-th datatype mentions the `j`-th one; a name
      -- of the declaration that is not the sort, such as that of a type parameter, only puts
      -- more datatypes in a group
      let mut reach : Array (Array Bool) := (Array.range n).map fun i =>
        let atoms := atomsS ds[i]!
        (Array.range n).map fun j => i == j || atoms.contains ns[j]!
      -- its transitive closure
      for k in [0:n] do
        for i in [0:n] do
          if reach[i]![k]! then
            for j in [0:n] do
              if reach[k]![j]! then reach := reach.modify i (·.set! j true)
      let group (i : Nat) : List Nat :=
        (List.range n).filter fun j => reach[i]![j]! && reach[j]![i]!
      -- the groups, each once the datatypes that it refers to are declared
      let mut declared : Array Bool := Array.replicate n false
      let mut out : Array Sexp := #[]
      for _ in [0:n] do
        let next := (List.range n).find? fun i =>
          !declared[i]! && (List.range n).all fun j => !reach[i]![j]! || declared[j]! || reach[j]![i]!
        match next with
        | none => break
        | some i =>
          let g := group i
          for j in g do declared := declared.set! j true
          out := out.push (.expr [.atom "declare-datatypes", .expr (g.map (sorts[·]!)),
            .expr (g.map (decls[·]!))])
      -- every datatype is in a group, as `reach` is transitive
      if declared.all id then out.toList else [command]
  | _ => [command]

/-- Checks `certificate`, and says why when it doesn't hold. -/
def check (certificate : Sexp) : Check Checked := do
  let (certificate, unconstrained) := withoutUnconstrained certificate
  match certificate with
  | .expr [.atom "inox-certificate", .atom v,
      .expr (.atom "script" :: script),
      .expr (.atom "templates" :: .expr (.atom "script" :: templateScript) :: templateLines),
      .expr (.atom "rules" :: ruleLines),
      .expr [.atom "assumptions", .expr (.atom "query" :: query), .expr (.atom "complete" :: complete)],
      .expr (.atom "solver-symbols" :: solverSymbols),
      .expr (.atom "source-definitions" :: sourceDefinitions),
      .expr (.atom "source-symbols" :: sourceSymbols),
      -- The simplification steps relate the sources to the original program. The Scala checker
      -- replays them; this checker doesn't yet, so its result holds over the simplified program.
      .expr (.atom "simplifications" :: simplifications),
      .expr (.atom "input" :: input),
      -- the lowering witness of the input, which only the link of the input reads (`Joined.lean`)
      .expr (.atom "lowering" :: lowering),
      .expr (.atom "cpc" :: cpc)] =>
    if v != version then fail s!"the certificate has version {v}, and the checker checks version {version}"
    let some unconstrained := unconstrained | fail "the certificate doesn't list the symbols that the unrolling left open"
    -- the datatypes of the proof in their groups of mutually recursive ones (`splitDatatypes`)
    let cpc := cpc.flatMap splitDatatypes
    -- the constraints of the input are encoded as the certificate states
    let _ ← Encoders.check input sourceDefinitions sourceSymbols simplifications
    let clauses := assertsOf script
    let templateClauses := assertsOf templateScript

    -- the parameters of the templates that the reader of the certificate adds to it (`Certify.withDefs`)
    let added := solverSymbols.flatMap fun
      | .expr (.atom "template-symbols" :: rows) => rows
      | _ => []
    let solverSymbols := (solverSymbols.filter fun
      | .expr (.atom "template-symbols" :: _) => false
      | _ => true) ++ added.map fun
        | .expr row => .expr row.dropLast
        | row => row
    let sourceSymbols := sourceSymbols ++ added
    let tables ← Lowering.Tables.make (script ++ templateScript) solverSymbols sourceDefinitions sourceSymbols
      lowering
    let tables := { tables with
      totalFunctions := simplifications.contains (.expr [.atom "function-types", .atom "total"]) }
    -- the datatype types with refined type arguments of a datatype that has several of them, whose
    -- typings are read as the calls of their typing functions (`typingFnName`): the fields of
    -- the datatype of the session can't have the refinements of all of them
    let tables := Id.run do
      let mut bySort : Std.HashMap String (List String) := {}
      -- those of the templates that mention none of its parameters, which an instance gives
      let closedTypes := templateLines.flatMap fun line => match line with
        | .expr (_ :: .expr (.atom "params" :: params) :: rest) =>
          let ps := params.filterMap fun p => match p with | .atom a => some a | _ => none
          (rest.flatMap refinedDataTypes).filter fun T => !(atomsS T).any ps.contains
        | _ => []
      for T in closedTypes do
        if let .ok S := tables.lowerSort T then
          let k := text S
          let name := typingFnName T
          let names := bySort.getD k []
          if !names.contains name then bySort := bySort.insert k (name :: names)
      let fns : Std.HashSet String :=
        bySort.fold (fun acc _ names => if names.length ≥ 2 then acc.insertMany names else acc) {}
      -- and those of the datatypes with invariants that quantifiers which the templates assume
      -- are over (`statedTypes`)
      let stated (rest : List Sexp) : List Sexp := match rest with
        | .expr (.atom "expression" :: e :: opts) :: _ =>
          let defs := opts.flatMap fun o => match o with
            | .expr (.atom "where" :: ps) => ps.filterMap fun p => match p with
              | .expr [.atom x, d] => some (x, d)
              | _ => none
            | _ => []
          statedTypes defs e
        | _ => rest.flatMap binderTypes
      let decls := tables.datatypes
      let invs := tables.invariants
      let withInvariants := (templateLines.flatMap fun line => match line with
        | .expr (_ :: .expr (.atom "params" :: params) :: rest) =>
          (stated rest).filter fun T =>
            invariantData decls invs 100 T && !(atomsS T).any fun a => params.contains (.atom a)
        | _ => []).eraseDups
      let fns := fns.insertMany (withInvariants.map typingFnName)
      -- and those of the fields of their constructors, which their typings check
      let mut todo := withInvariants ++ closedTypes.filter fun T => fns.contains (typingFnName T)
      let mut fns := fns
      let mut types : List Sexp := []
      for _ in [0:100] do
        match todo with
        | [] => break
        | T :: rest =>
          todo := rest
          if !(types.any (typingFnName · == typingFnName T)) then
            types := T :: types
            if let some (_, nested) := typingBody decls invs T (.atom "x") then
              for U in nested do
                fns := fns.insert (typingFnName U)
                todo := todo ++ [U]
      pure ({ tables with typingFns := fns }, types.reverse)
    let (tables, typingTypes) := tables
    -- the defined functions of which the session has no instance, which the script declares
    let (tables, missingDecls) := missingFunctions tables sourceDefinitions
    -- the defining equations of the typing functions (`typingBody`), and the declarations of
    -- their parameters
    let mut typingParams : Array Sexp := #[]
    let mut sources : Array Sexp := #[]
    for T in typingTypes do
      let name := typingFnName T
      let x := "typingarg." ++ (name.drop 7).toString
      match typingBody tables.datatypes tables.invariants T (.atom x), tables.lowerSort T with
      | some (body, _), .ok S =>
        match tables.lower (Std.HashSet.ofList [x]) body with
        | .ok body =>
          typingParams := typingParams.push (app "declare-fun" [.atom x, .expr [], S])
          sources := sources.push (testers (.expr [.atom "=", app name [.atom x], body]))
        | .error why => fail s!"the typing of {text T} can't be lowered: {why}"
      | _, _ => fail s!"the typing of {text T} has no body"
    -- the lambdas of the constraints, with the names of the symbols of the session
    let inputNames : Std.HashMap String Sexp := Std.HashMap.ofList (lowering.flatMap fun
      | .expr (.atom "names" :: ps) => ps.filterMap fun
        | .expr [.atom x, y] => some (x, y)
        | _ => none
      | _ => [])
    -- a symbol that depends on types has a name of the sources instead, which are lowered with the types: the one of
    -- the same definition
    let definition : Sexp → Option (List Sexp × String) := fun
      | .expr (.atom x :: .atom k :: ds) =>
        if ["function", "constructor", "selector", "sort"].contains k then
          some (.atom k :: ds.takeWhile (fun d => d matches .atom _), x) else none
      | _ => none
    let ofSources := sourceSymbols.filterMap definition
    let inputNames := (input.flatMap fun
      | .expr (.atom "symbols" :: rows) => rows.filterMap definition
      | _ => []).foldl (fun names (d, x) => match ofSources.lookup d with
        | some y => names.insert x (.atom y)
        | none => names) inputNames
    let loweredLambdas (e : Sexp) : List Sexp := (lambdasOf 1000 e).filterMap fun l =>
      match tables.lower {} l with
      | .ok l =>
        let l := tables.strip l
        if tables.hasMarker l then none else some (testers l)
      | .error _ => none
    let queryLambdas := input.flatMap fun
      | .expr [.atom "constraint", _, .expr [.atom "encoded", e]] => loweredLambdas (substitute inputNames [] e)
      | _ => []
    -- and those of the constraints that Inox simplifies, as it simplifies them
    let (reducedLambdas, steppedLambdas) := (simplifications.flatMap fun
      | .expr (.atom "expression" :: _ :: _ :: .expr (.atom "names" :: ps) :: _) => ps.flatMap fun
        | .expr [_, l] => loweredLambdas l
        | _ => []
      | _ => []).partition fun l => queryLambdas.any (sameSymbols l)
    let reducedLambdas := reducedLambdas.filter fun l => !queryLambdas.contains l
    -- the quantifiers of the source expressions, whose instances have templates of their own
    let quantified := templateLines.flatMap fun
      | .expr (_ :: _ :: s :: _) => match (Lowering.Source.ofSexp s).map inlineSource with
        | some (.expression t ms) => (t :: ms.map (·.2)).flatMap (forallsOf 1000)
        | _ => []
      | _ => []
    let mut templates : Array Template := #[]
    let mut templateTags : Array (List ClauseTag) := #[]
    let mut lowered : Array Lowering.Source := #[]
    let mut lambdaSources : Array Sexp := #[]
    let mut resultChecks : Array (String × Sexp × List (String × Sexp)) := #[]
    let mut expressions : Array (List Sexp) := #[]
    let mut given : Array (List (String × Sexp) × Option Sexp) := #[]
    let mut lambdas : Array (List (String × Sexp)) := #[]
    let mut fresh : Array (Option (Sexp × Bool × Bool)) := #[]
    let mut defValues : Array (Option Sexp) := #[]
    for line in templateLines do
      match line with
      | .expr (.atom i :: .expr (.atom "params" :: params) :: rest) =>
        if i != toString templates.size then fail s!"{text line} is not template {templates.size}"
        if (params.map text).eraseDups.length != params.length then fail s!"template {i} has a parameter twice"
        let (source, indices) ← match rest with
          | s :: indices => match Lowering.Source.ofSexp s with
            -- the tags of the clauses, `(tags ...)`, follow their indices
            | some source => pure (inlineSource source, indices.filter (!isTagsList ·))
            | none => fail s!"template {i} has no source"
          | [] => fail s!"template {i} has no source"
        let definition := match source with
          | .definition call (_ :: _) _ => (tables.defined call [] >>= tables.lower {}).toOption
          | _ => none
        -- the checks of the refined result of the function (`Inox.Bridge.wrapRefs`)
        let checks := match source with
          | .function call _ _ | .definition call _ _ =>
            match tables.resultChecks call (fun k => s!"inox.result.{resultChecks.size}.{k}") with
            | .ok (sort, cs@(_ :: _)) =>
              if tables.hasMarker sort || cs.any (tables.hasMarker ·.2) then none
              else some (sort, cs)
            | _ => none
          | _ => none
        -- the application of a lambda, which its dispatch function states
        let applies := match source with
          | .function (.expr (.expr [.atom "as", .atom "@", _] :: _)) _ _ => true
          | _ => false
        -- the lambdas of the body of the function that the template names, which the functions of
        -- their captures define in an instance (`Inox.liftLambdas`)
        let named := match source with
          | .definition _ names _ =>
            let ls := names.flatMap fun (v, e) => namedLambdas 1000 v e
            ls.foldl (init := []) fun acc (v, l) => if acc.any (·.1 == v) then acc else
              match tables.lower {} l with
              | .ok l =>
                let l := tables.strip l
                if tables.hasMarker l then acc else acc ++ [(v, l)]
              -- one that mentions what the clauses don't have, such as an uninterpreted function
              -- that no template applies, stays as the source has it: only its captures matter
              | .error _ => if tables.hasMarker l then acc else acc ++ [(v, l)]
          -- those of the body of a quantifier, at the values of its variables
          | .expression t ms => (quantifiedLambdas quantified params t ms).filterMap fun
            | (v, .expr [h, l, .expr xs]) => match tables.lower (Std.HashSet.ofList (xs.filterMap fun
              | .expr (.atom x :: _) => some x
              | _ => none)) l with
              | .ok l =>
                let l := tables.strip l
                if tables.hasMarker l then none else some (v, .expr [h, l, .expr xs])
              | .error _ => if tables.hasMarker l then none else some (v, .expr [h, l, .expr xs])
            | _ => none
          | _ => []
        match tables.lowerSource source with
        | .ok source =>
          -- the body of a lambda, whose lambdas it doesn't name (`nestedIn`)
          let nested := match source with
            | .function _ body _ => if applies then [(nestedIn, tables.strip body)] else []
            | _ => []
          lambdas := lambdas.push (named ++ nested)
          lowered := lowered.push source
          -- the meanings that the source gives of the template's symbols (`Inox/Meanings.lean`)
          -- but that of the application of an equality symbol, the body of the equality function,
          -- which is for the clause that states it (`Lowering.Tables.inlinedEquality`)
          let inlined (r : Sexp) : Bool := match r with
            | .expr [.atom m, _] => m == Lowering.Tables.inlinedEquality
            | _ => false
          let terms := source.meanings.filter fun (l, r) => !inlined r && match l with
            | .expr _ => true
            | _ => false
          -- the typing of a set is true, of an element of it and of the others
          let sets := source.meanings.filterMap Meanings.setTyping
          let terms := sets.flatMap (·.1) ++ terms
          -- those with markers left, such as the typing of a value, the clauses can't state
          -- and the typing of a value or the inhabitedness of a type is `true`, which a symbol
          -- that only stands for it can be, as a fresh symbol (`Inox.typingsTrue`)
          let symbols := sets.flatMap (·.2) ++ source.meanings.filterMap fun (l, r) => match l with
            | .atom v =>
              let m := Meanings.collapse (Lowering.Tables.unmark terms [] r)
              -- the literal of a quantifier is that of its instances, which the quantifier
              -- doesn't define: its meaning is for the link of the input
              -- (`Inox.Joined.readWitnesses`)
              if r matches .expr (.atom "forall" :: _) then none
              -- the typing of a value is the call of its typing symbol (`typingSymbol`), once
              -- the instance substitutes the parameters that its type mentions
              -- (`typingSymbolCalls`), such as that of the tail of a list in the unrolling of a
              -- typing whose refinement mentions a parameter of the template
              else if (typingSymbol m).isSome then some (v, m)
              else if isTypingMarker tables m then some (v, .atom "true")
              else if tables.hasMarker m then none else some (v, m)
            | _ => none
          given := given.push (symbols, match source with
            | .function call _ _ => some call
            | _ => none)
          -- the defining equation of a function is kept for the check of the rules on terms
          -- (`Inox/Unfold.lean`), without the conjuncts of the conditions of its assumptions that
          -- have markers, nor the assumptions that are then `true` (`strip`: the call equals the
          -- body without them where it has a value), unless it still has markers, which Logos
          -- can't read. A defined function whose source names subterms of its body is kept with
          -- the body of its definition instead, when that lowers without markers: the program
          -- has one body for each function, that of the input, where the names, such as the
          -- literal of a quantifier, are symbols of the template that a function of no
          -- parameters would not mean. Where it doesn't, such as that of a function that calls
          -- uninterpreted ones, the body of the template is kept, with its lambdas in the place of
          -- the symbols that name them. An expression is kept too, which the instances of `expression`
          -- kind state of the query (`Inox/Terms.lean`), as `Lowering.Tables.statement` states it
          match source with
          | .function call body _ =>
            -- the body of the template has symbols in the place of its lambdas
            let own := substitute (Std.HashMap.ofList named) [] (tables.strip body)
            let body := match definition.map tables.strip with
              | some d => if tables.hasMarker d then own else d
              | none => own
            if !tables.hasMarker call && !tables.hasMarker body then
              if applies then
                lambdaSources := lambdaSources.push (testers (.expr [.atom "=", call, body]))
              else
                sources := sources.push (testers (.expr [.atom "=", call, body]))
                let head := match call with
                  | .expr (.atom f :: _) => some f
                  | .atom f => some f
                  | _ => none
                match checks, head with
                | some (sort, cs), some f =>
                  resultChecks := resultChecks.push (f, sort, cs.map fun (y, p) => (y, testers p))
                | _, _ => pure ()
            expressions := expressions.push []
          | _ => expressions := expressions.push (statements tables source)
        | .error why => fail s!"the source of template {i} can't be lowered: {why}"
        fresh := fresh.push (← freshSymbol (isTypingMarker tables) i params source)
        defValues := defValues.push (definitionValue params source)
        let body ← indices.mapM fun i => do
          pure templateClauses[← index i templateClauses.size "the templates"]!
        templates := templates.push (params, body)
        let ts : List ClauseTag ← tagsOf i body.length (rest.filter isTagsList)
        templateTags := templateTags.push ts
      | other => fail s!"{text other} is not template {templates.size}"

    -- the defining equations of the functions of the session that no template defines and whose
    -- bodies have lambdas, from their definitions in the input: the functions that lift these
    -- lambdas are named by the equations (`Inox.liftSources`), while a function without them has
    -- the body that its definition is lowered to. So have those that templates define at some
    -- arguments only, such as the literals that a call was evaluated at, which the facts unfold, and
    -- those that take or give values of quotients, as the link lowers no definition to classes of these.
    -- A function whose result is refined, or whose body can't be lowered, has none
    let params : Std.HashSet String := Std.HashSet.ofList (templates.toList.flatMap fun (ps, _) =>
      ps.filterMap fun
        | .atom x => if Lowering.isLiteral x then none else some x
        | _ => none)
    let heads := (sources.toList ++ lambdaSources.toList).filterMap fun
      | .expr [_, .expr (.atom f :: xs), _] => some (f, (xs.map text).eraseDups.length == xs.length &&
          xs.all fun | .atom x => params.contains x || x.startsWith "typingarg." | _ => false)
      | .expr [_, .atom f, _] => some (f, true)
      | _ => none
    let stated := heads.filterMap fun (f, whole) => if whole then some f else none
    let equalities := sourceDefinitions.filterMap fun
      | .expr [.atom "datatype-equality", .atom s, _] => some s
      | _ => none
    let quotients : List Sexp := tables.session.toList.filterMap fun e => match e.sort with
      | some (.atom s) | some (.expr (.atom s :: _)) =>
        if e.kind == "sort" && equalities.contains s then some (.atom e.name) else none
      | _ => none
    let ofQuotients (f : String) : Bool := !quotients.isEmpty && script.any fun
      | .expr [.atom "declare-fun", .atom g, .expr ss, S] => g == f && (S :: ss).any quotients.contains
      | _ => false
    for e in tables.session.toList do
      if e.kind == "function" && !stated.contains e.name then
        let sorts := match e.sort with
          | some (.expr ss) => ss
          | _ => []
        let found := tables.definitions.toList.filter fun (f, d) =>
          (tables.source f "function").any (·.descriptions == e.descriptions) &&
            d.params.length == sorts.length &&
            (heads.any (·.1 == e.name) || !(lambdasOf 1000 d.body).isEmpty || ofQuotients e.name)
        let params := (script.findSome? fun
          | .expr [.atom "declare-fun", .atom f, .expr ss, _] => if f == e.name then some ss else none
          | _ => none).map fun ss => ss.zipIdx.map fun (s, k) => (s!"inox.param.{e.name}.{k}", s)
        match found, params with
        | [(f, _)], some params =>
          let xs := params.map fun p => Sexp.atom p.1
          let call := Lowering.Tables.applied (if sorts.isEmpty then .atom f
            else .expr [.atom "as", .atom f, .expr sorts]) xs
          let body := do
            let (_, cs) ← tables.resultChecks call toString
            if !cs.isEmpty then Lowering.refuse "the result is refined"
            tables.lower (Std.HashSet.ofList (params.map Prod.fst)) (← tables.defined call [])
          if let .ok body := body then
            let body := tables.strip body
            if !tables.hasMarker body then
              typingParams := typingParams ++ (params.map fun (x, s) =>
                app "declare-fun" [.atom x, .expr [], s]).toArray
              sources := sources.push
                (testers (.expr [.atom "=", Lowering.Tables.applied (.atom e.name) xs, body]))
        | _, _ => pure ()
    -- the representation that the result of a call is built from is the call itself where the classes of the
    -- quotients are read as their members (`quotientRead` reads it as what the body of the function builds)
    for e in tables.session.toList do
      if e.kind == "call-representation" then
        let call := tables.session.toList.find? fun g =>
          g.kind == "function" && g.descriptions == e.descriptions && g.sort == e.sort
        let sorts := script.findSome? fun
          | .expr [.atom "declare-fun", .atom f, .expr ss, _] => if f == e.name then some ss else none
          | _ => none
        if let (some g, some sorts) := (call, sorts) then
          let xs := sorts.zipIdx.map fun (s, k) => (s!"inox.param.{e.name}.{k}", s)
          typingParams := typingParams ++ (xs.map fun (x, s) => app "declare-fun" [.atom x, .expr [], s]).toArray
          let applied (f : String) := Lowering.Tables.applied (.atom f) (xs.map (.atom ·.1))
          sources := sources.push (.expr [.atom "=", applied e.name, applied g.name])

    let defining := (fresh.zip defValues).map fun (f, v) => f.isSome || v.isSome
    let facts ← Facts.make clauses defining tables.session ruleLines
    let mut state : Rules := { named := Array.replicate clauses.size false }
    for line in ruleLines do
      state ← checkRule clauses templates templateTags expressions given lambdas fresh defValues
        facts state line

    let queryIndices ← query.mapM (index · clauses.size "the script")
    let completeIndices ← complete.mapM (index · clauses.size "the script")
    let mut named := state.named
    for i in queryIndices ++ completeIndices do
      if named[i]! then fail s!"assert {i} is both an assumption and the clause of a rule, or an assumption twice"
      named := named.set! i true
    for i in completeIndices do
      match clauses[i]! with
      | .atom _ | .expr [.atom "not", .atom _] => pure ()
      | other => fail s!"the assumption {text other} doesn't state that an open conjunction or disjunction is complete"
    for i in [0:clauses.size] do
      if !named[i]! then fail s!"assert {i}, {text clauses[i]!}, is the clause of no rule and no assumption"

    -- the proof refutes the script, where its definitions name terms: each of its assumptions is
    -- an assert of the script as it is, up to how cvc5 prints testers, and where the solver may
    -- have inlined the bindings of both
    let asserted : Std.HashSet String := Std.HashSet.ofList (clauses.toList.flatMap fun clause =>
      [text (testers clause), text (testers (inlined clause))])
    let mut definitions : Std.HashMap String Sexp := {}
    for step in cpc do
      match step with
      | .expr [.atom "define", .atom name, .expr [], term] =>
        definitions := definitions.insert name (substitute definitions [] term)
      | .expr [.atom "assume", _, formula] =>
        let assumed := substitute definitions [] formula
        if !asserted.contains (text (testers assumed)) && !asserted.contains (text (testers (inlined assumed))) then
          fail s!"the proof assumes {text assumed}, which the script doesn't assert"
      | _ => pure ()
    -- a trusted step concludes what it trusts: Logos reads it as an assumption, which the
    -- theorems then take as a hypothesis that holds in every model (`TermSteps.TrustedHold`)
    -- (Logos reads the assumptions before the first step, and the declarations and definitions
    -- before them). Of one with premises, that they imply its conclusion is trusted
    -- (`trustPremises`)
    let known := if cpc.any (fun s => (trustedStep s).any (!·.2.1.isEmpty)) then conclusions cpc else []
    let mut trusted : Array Sexp := #[]
    let mut assumes : Array Sexp := #[]
    let mut steps : Array Sexp := #[]
    let mut heads : Array Sexp := #[]
    for step in cpc do
      match trustedStep step, step with
      | some (name, [], formula), _ =>
        trusted := trusted.push formula
        assumes := assumes.push (.expr [.atom "assume", name, formula])
      | some (name, ps@(_ :: _), formula), _ =>
        match name with
        | .atom n =>
          match trustPremises known n ps formula with
          | some (label, implied, derived) =>
            trusted := trusted.push implied
            assumes := assumes.push (.expr [.atom "assume", label, implied])
            steps := steps ++ derived.toArray
          | none => fail s!"the trusted step {text step} has a premise whose conclusion the proof doesn't write"
        | _ => fail s!"the trusted step {text step} has no name"
      | none, .expr (.atom "step" :: _) | none, .expr (.atom "assume-push" :: _)
      | none, .expr (.atom "step-pop" :: _) => steps := steps.push step
      | none, .expr (.atom "assume" :: _) => assumes := assumes.push step
      -- a declaration or a definition, which only refers to those before it
      | none, _ => heads := heads.push step
    let proof := if trusted.isEmpty then cpc.toArray else heads ++ assumes ++ steps

    -- the definitions of local symbols: those of symbols that a rule introduces, or that an
    -- `Enables` rule enables, are left out, and so is a second one of a symbol
    let enabled : Std.HashSet String :=
      Std.HashSet.ofList (state.applied.toList.flatMap fun (kind, cs) =>
      if kind == "Enables" then cs.filterMap fun c => match c with
        | .expr [.atom "=>", _, target] => some (text target)
        | _ => none
      else [])
    -- a definition is that of a value that its instance makes
    let made := state.made.toList
    let mut seen : Std.HashSet String := {}
    let mut defined : Array (List (Sexp × Sexp)) := #[]
    for (defs, i) in state.defined.toList.zipIdx do
      let mut kept : Array (Sexp × Sexp) := #[]
      for (v, m) in defs do
        let name := text v
        let isMade := (made.getD i []).any (text · == name)
        if isMade && !seen.contains name && !state.introduced.contains name && !enabled.contains name then
          seen := seen.insert name
          kept := kept.push (v, m)
      defined := defined.push kept.toList

    -- the declarations of the typing functions and symbols that the clauses call
    -- (`typingFnName`, `typingSymbol`), of the sort of the values of their types to the Booleans.
    -- A typing symbol whose sort the script doesn't declare, such as that of a type parameter
    -- that only the templates declare, is `true` instead, as the semantics of the certificates
    -- takes the typings that the query doesn't state (`Inox.typingsTrue`)
    let sorts : Std.HashSet String := Std.HashSet.ofList (script.flatMap fun c => match c with
      | .expr [.atom "declare-datatypes", .expr ss, _] => ss.filterMap fun s => match s with
        | .expr [.atom n, _] => some n
        | _ => none
      | .expr [.atom "declare-sort", .atom n, _] => [n]
      | _ => [])
    let builtin := ["Int", "Bool", "Real", "String", "Array", "Set", "Bag", "Seq", "Tuple",
      "UnitTuple", "BitVec", "FloatingPoint", "RoundingMode", "_", "->"]
    let sortOk (S : Sexp) : Bool := (atomsS S).all fun a =>
      sorts.contains a || builtin.contains a || a.all Char.isDigit
    let terms : List Sexp := sources.toList ++ state.expressions.toList ++
      defined.toList.flatMap (·.flatMap fun (v, m) => [v, m])
    let called : List String := (terms.flatMap atomsS).filter (·.startsWith "typing.") |>.eraseDups
    -- the constants of the values of errors (`errorName`), each of its sort
    let errors : List String := ((terms ++ lambdaSources.toList ++
      resultChecks.toList.flatMap (·.2.2.map (·.2))).flatMap atomsS).filter
        (·.startsWith "inox.error.") |>.eraseDups
    let errorDecls ← errors.mapM fun name => do
      let some txt := Lowering.errorSort name | fail s!"{name} is not the name of the value of an error"
      let .ok S := Sexp.Parser.sexp.run txt | fail s!"{name} is not the name of the value of an error"
      if !sortOk S then fail s!"the sort {text S} of the value of an error is not declared"
      pure (app "declare-fun" [.atom name, .expr [], S])
    let mut typingDecls : Array Sexp := #[]
    let mut undeclared : List String := []
    for name in called do
      let some txt := typingSymbolType name | fail s!"{name} is not the name of a typing function"
      let .ok T := Sexp.Parser.sexp.run txt | fail s!"{name} is not the name of a typing function"
      match tables.lowerSort T with
      | .ok S =>
        if sortOk S then typingDecls := typingDecls.push (app "declare-fun" [.atom name, .expr [S], .atom "Bool"])
        else if tables.typingFns.contains name then fail s!"the sort {text S} of the typing function {name} is not declared"
        else undeclared := name :: undeclared
      | .error why => fail s!"the sort of the typing function {name} can't be lowered: {why}"
    -- the functions that apply the function values of sorts that the session never applies
    -- (`Lowering.applyName`), of the sorts of these values, of their arguments and of their results
    let applies : List String := ((terms ++ lambdaSources.toList ++ queryLambdas ++ steppedLambdas ++ reducedLambdas).flatMap atomsS).filter
      (·.startsWith "inox.apply.") |>.eraseDups
    let applyDecls : List Sexp := applies.filterMap fun name =>
      match Lowering.applySort name with
      | some k@(.expr (.atom "->" :: ks)) => match (k :: ks).mapM tables.lowerSort with
        | .ok Ss => match Ss.reverse with
          | R :: As => if Ss.all sortOk then some (app "declare-fun" [.atom name, .expr As.reverse, R]) else none
          | [] => none
        | .error _ => none
      | _ => none
    if !undeclared.isEmpty then
      defined := defined.map (·.map fun (v, m) => (v, callsTrue undeclared m))
      sources := sources.map (callsTrue undeclared)
      lambdaSources := lambdaSources.map (callsTrue undeclared)
      resultChecks := resultChecks.map fun (f, S, cs) =>
        (f, S, cs.map fun (y, p) => (y, callsTrue undeclared p))
    -- the closed lambdas of the bodies of quantifiers that the templates of their instances name
    -- by symbols of the script, which the statements have in their place, as they have those of
    -- the lambdas outside of quantifiers
    let declared : Std.HashSet String := Std.HashSet.ofList (script.filterMap fun
      | .expr (.atom "declare-fun" :: .atom x :: _) | .expr (.atom "declare-const" :: .atom x :: _) => some x
      | _ => none)
    let closedNamed : List (Sexp × Sexp) := lambdas.toList.flatMap (·.filterMap fun
      | (v, .expr [.atom h, l, .expr xs]) =>
        if h == lambdaIn && declared.contains v && !(xs.any fun
            | .expr (.atom x :: _) => (atomsS l).contains x
            | _ => false) then some (testers l, .atom v) else none
      | _ => none)
    let queryExpressions := state.expressions.toList.map (callsTrue undeclared ∘ replaceTerms closedNamed)
    -- the datatypes that the lowered sources leave as they write them, as the session has no
    -- sort of them (`Lowering.Tables.written`), which Logos reads these sources with
    let absent := tables.absentDecls sourceDefinitions
      (Std.HashSet.ofList (lowered.toList.flatMap (·.atoms)))
    -- the variables of the input that only lambdas of quantifiers capture, or lambdas that a body of a lambda
    -- has, which the solver doesn't use: only the script of the templates declares them
    let absentSorts : Std.HashSet String := Std.HashSet.ofList (absent.flatMap fun c => match c with
      | .expr [.atom "declare-datatypes", .expr ss, _] => ss.filterMap fun s => match s with
        | .expr [.atom n, _] => some n
        | _ => none
      | .expr [.atom "declare-sort", .atom n, _] => [n]
      | _ => [])
    let declSortOk (S : Sexp) : Bool := (atomsS S).all fun a =>
      sorts.contains a || absentSorts.contains a || builtin.contains a || a.all Char.isDigit
    let declOk : Sexp → Bool
      | .expr [.atom "declare-fun", _, .expr ss, R] => ss.all declSortOk && declSortOk R
      | .expr [.atom "declare-const", _, S] => declSortOk S
      | _ => true
    let capturable : Std.HashSet String :=
      let ofInput := Std.HashSet.ofList (inputNames.toList.flatMap fun (_, y) => atomsS y)
      Std.HashSet.ofList (queryExpressions.flatMap (lambdaAtoms 1000) ++
        ((lambdaSources.toList ++ queryLambdas ++ steppedLambdas ++ reducedLambdas ++ defined.toList.flatMap (·.map Prod.snd)).flatMap atomsS).filter ofInput.contains)
    let capturedDecls := templateScript.filter fun d => match d with
      | .expr [.atom "declare-fun", .atom x, .expr [], _] | .expr [.atom "declare-const", .atom x, _] =>
        declOk d && capturable.contains x && !declared.contains x &&
          !typingParams.toList.any fun d => match d with | .expr (_ :: .atom y :: _) => y == x | _ => false
      | _ => false
    let missingDecls := missingDecls.filter declOk
    pure (Checked.abstracted {
      asserts := clauses.size, rules := ruleLines.length, instances := state.instances,
      assumptions := queryIndices.length + completeIndices.length, templates := templates.size,
      lowered, cpc := proof.toList, trusted := trusted.toList,
      script := script ++ typingParams.toList ++ typingDecls.toList ++ applyDecls ++ errorDecls ++ absent ++
        missingDecls ++ capturedDecls,
      applied := state.applied.toList,
      query := queryIndices.map fun i => testers clauses[i]!,
      complete := completeIndices.map fun i => testers clauses[i]!,
      templateScript := templateScript, sources := sources.toList,
      lambdaSources := lambdaSources.toList, queryLambdas,
      appliers := appliersOf (solverSymbols ++ sourceSymbols), steppedLambdas, reducedLambdas, resultChecks := resultChecks.toList,
      defined := defined.toList,
      expressions := queryExpressions, truths := state.truths.toList,
      counterexamples := state.counterexamples.toList,
      skolems := state.skolems.toList,
      tags := state.tags.toList, unconstrained, made, starts := state.starts.toList,
      unfolds := state.unfolds.toList, templateClauses := templates.toList })
  | .expr (.atom "inox-certificate" :: .atom v :: _) =>
    if v != version then fail s!"the certificate has version {v}, and the checker checks version {version}"
    else fail "this is not a certificate"
  | _ => fail "this is not a certificate"

end Inox
