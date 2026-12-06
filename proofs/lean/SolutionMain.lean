/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached
import Inox.Input
import Inox.Joined
import Inox.LamInput
import Inox.Trusted
import Inox.Justified
import Inox.SetRefs

/-!
`inox-solution <file>...` says, for each certificate of each file, whether
`no_solution_of_reached` (`Inox/Reached.lean`) applies to it: the checker accepts it
(`accept`), the rules hold on the terms that Logos reads (`TermSteps.check`), the equations and
the base clauses are the translations of the program and of the query read from them
(`sourceCheck`), and every fact is covered where the calls that evaluation goes through have
values (`reachedCheck`). These are the hypotheses of the theorem that are computed, so for such
a certificate the query that it reads has no solution in the program that it reads, whatever the
bodies of the functions that no equation defines, given the soundness of Logos. Otherwise it says which check fails, and with `--remaining` it prints the
facts that are not covered. It refuses a proof with trusted steps unless run with `--trusted`, and
the theorems then take what they conclude as a hypothesis (`TermSteps.TrustedHold`). It exits with
1 unless the theorem applies to every certificate.

Where only the coverage fails, it says whether `no_solution_of_reachedTr` applies instead, which
trusts the facts that the check doesn't cover (`TrustedFacts`): how many, by the kinds of their
rules and the tags of their clauses, so that each certificate in the fragment goes through one
theorem or the other.

With `--input` it also says, for each certificate, how many constraints of its input the theorem on
the encoders covers (`Inox.Input.covers_encoded`: where they all evaluate to `true`, so do their
encoded terms), and what the first of the others has that isn't read, and whether the theorem on the
input itself applies (`Inox.Joined.no_input_solution`: the input has no solution, or
`Inox.Joined.no_input_solution_of_false`, where a constraint simplifies to one that is never `true`,
or `Inox.LamInput.no_input_solution_lamNe`, where its only constraint is that two lambdas differ, or
`Inox.LamInput.no_input_solution_lamApp`, where it is that its variable is a lambda whose
application has a value that the lambda doesn't give), or why not. The link of the input with the
query is the certificate's lowering witness where it has one (`Inox.Joined.Link.choose`);
`--compare` also says where the link that matching finds (`Inox.Joined.Link.of`) gives another
answer. Where the input is lowered to the query but the check doesn't cover every fact,
`Inox.Joined.no_input_solution_tr` applies, which trusts the facts that it doesn't cover: it says
how many, by the kinds of their rules. Where the input is read and the certificate is in the
fragment but the check doesn't match them, `Inox.Trusted.no_input_solution_lowered` applies, which
also trusts the lowering.

It is an executable of the verification package, since the last two checks are defined over the
semantics of Inox: `lake build inox-solution` in `proofs/lean/verification`.
-/

open Inox Inox.Bridge

/-- The shape of the type `T`: its constructors, without the names of datatypes. -/
partial def tyShape : Inox.Semantics.Ty → String
  | .IntegerType => "Int" | .BooleanType => "Bool" | .UnitType => "Unit" | .CharType => "Char"
  | .RealType => "Real" | .StringType => "String" | .BVType _ _ => "BV" | .FPType _ _ => "FP"
  | .RoundingModeType => "RoundingMode" | .TypeParameter _ => "TypeParameter"
  | .TupleType Ts => s!"Tuple({",".intercalate (Ts.map tyShape)})"
  | .SetType A => s!"Set({tyShape A})" | .BagType A => s!"Bag({tyShape A})"
  | .MapType A B => s!"Map({tyShape A},{tyShape B})"
  | .FunctionType As B => s!"Function({",".intercalate (As.map tyShape)};{tyShape B})"
  | .ADTType _ [] => "ADT" | .ADTType _ As => s!"ADT({",".intercalate (As.map tyShape)})"
  | .RefinementType _ B _ => s!"Refinement({tyShape B})" | .PropType => "Prop"
  | .PiType _ B => s!"Pi({tyShape B})" | .SigmaType _ B => s!"Sigma({tyShape B})"

/-- Why `sourceCheck r` fails: its first part that does. -/
def whySource (r : TermSteps) : String :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  if !dataCheck D then "the datatypes it declares are not of the fragment"
  else if !sigCheck D S then
    let bad := (S.flatMap fun s => s.ret :: s.params.map (·.2)).filter (kind D · |>.isNone)
    let names := S.map Sig.name
    let dups := (names.filter fun n => names.countP (· == n) > 1).eraseDups
    let clash := (S.flatMap fun s => s.params.map (·.1)).filter (names.contains ·)
    let pdup := S.filter fun s => !decide (s.params.map Prod.fst).Nodup
    "the signatures of its functions are not of the fragment [" ++
      ", ".intercalate ((bad.map tyShape).eraseDups) ++ "]" ++
      -- a dispatcher of function values has one defining equation for each closure
      (if dups.isEmpty then "" else s!" defined by several equations: {dups.map fun n =>
        (n, (sigsOf r.equations).countP (·.name == n))}") ++
      (if clash.isEmpty then "" else s!" parameters named as functions: {clash.eraseDups}") ++
      (if pdup.isEmpty then "" else s!" repeated parameters: {pdup.map Sig.name}")
  else if !r.equations.all (eqCheck D S) then
    s!"{(r.equations.filter fun e => !eqCheck D S e).length} of {r.equations.length} defining " ++
      "equations are not the translations of bodies of the fragment"
  else if !varsCheck D S Γ then "the free variables of its query are not of the fragment"
  else "its base clauses are not the translations of expressions of the fragment"

/-- The facts of `r`, with their kinds, whose flags are `false`: `flags` says, for each fact, whether
a check covers it. -/
def unflagged (r : TermSteps) (flags : List Bool) :=
  ((r.facts.zip r.kinds).zip flags).filterMap fun (p, b) => if b then none else some p

/-- For each fact of `r`, whether `Inox.Justified.justCovered r covered` holds of it, where `flags`
says of which facts `covered` holds: `justCovered` reads `covered` at that fact only. -/
def justFlags (r : TermSteps) (flags : List Bool) : List Bool :=
  (r.facts.zip flags).map fun (t, b) => Inox.Justified.justCovered r (fun _ => b) t

/-- For each fact of `r`, whether `Inox.SetRefs.setJustCovered r zs covered` holds of it, where
`flags` says of which facts `covered` holds: `setJustCovered` reads `covered` at that fact only. -/
def setFlags (r : TermSteps) (zs : List (Smtm.SmtTerm × Inox.Semantics.Id × Inox.Semantics.Expr)) (flags : List Bool) : List Bool :=
  (r.facts.zip flags).map fun (t, b) => Inox.SetRefs.setJustCovered r zs (fun _ => b) t

/-- Why `reachedCheck r` fails: a fresh symbol that is not apart, or the facts that are not
covered, by the kinds of their rules, with their clauses if `remaining`. -/
def whyReached (r : TermSteps) (remaining : Bool) (flags : List Bool) : String :=
  let S := sigsR r
  if !apart (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r then
    "a fresh symbol is a function of the program or a variable of the query"
  else
    let left := unflagged r flags
    let kinds := (left.map (·.2.1)).eraseDups
    let counts := kinds.map fun k => s!"{k} {left.countP (·.2.1 == k)}"
    let clauses := if remaining then
        "".intercalate (left.map fun p => s!"\n  {p.2.1}: {text p.2.2}")
      else ""
    s!"{left.length} of {r.facts.length} facts are not covered [{", ".intercalate counts}]" ++
      clauses

/-- What the checks of a certificate share, each computed once: whether the checker accepts it,
with and without the refusal of trusted steps, the terms that Logos reads from it, its input, and,
where the terms are checked and in the fragment, what `reachedCheck` reads from them
(`reachedCheck_eq_with`) and which of their facts it covers. -/
structure Read where
  /-- `accept certificate` -/
  logos : Except String Checked
  /-- `acceptTrusting trusted certificate` -/
  accepted : Except String Checked
  steps : Except String TermSteps
  cover : Option CoverT
  /-- for each fact, whether `cover` covers it: the entailment is tried once per fact -/
  flags : Thunk (List Bool)
  input : Except String Inox.Joined.InputRead
  /-- the input read with the kinds of sets and maps for the parameters and the results of its
  functions, which `no_input_solution` is also tried with -/
  inputSets : Thunk (Except String Inox.Joined.InputRead)
  inputMsets : Thunk (Except String Inox.Joined.InputRead)

/-- The sorts of the script that the certificate's table of the solver's symbols gives a type of
tuples: the names that the terms are read back with as tuples (`termSteps`), a hint that nothing
relies on. -/
def tupleNames : Logos.Sexp → List String
  | .expr items => items.flatMap fun
    | .expr (.atom "solver-symbols" :: symbols) => symbols.filterMap fun
      | .expr [.atom name, .atom "sort", _, .expr (.atom "Tuple" :: _)] => some name
      | .expr [.atom name, .atom "sort", _, .atom "UnitTuple"] => some name
      | _ => none
    | _ => []
  | _ => []

/-- The datatypes of the script that the table of the solver's symbols gives a type for, other
than the tuples (`tupleNames`): each type as the table writes it, with the name of its
datatype in the script. -/
def dataSorts : Logos.Sexp → List (Logos.Sexp × String)
  | .expr items => items.flatMap fun
    | .expr (.atom "solver-symbols" :: symbols) => symbols.filterMap fun
      | .expr [.atom name, .atom "sort", _, ty] => match ty with
        | .atom "Int" | .atom "Bool" | .atom "Char" | .atom "UnitTuple"
        | .expr (.atom "Tuple" :: _) | .expr (.atom "->" :: _)
        | .expr (.atom "!" :: _) => none
        | _ => if name == "Int" || name == "Bool" then none else some (ty, name)
      | _ => none
    | _ => []
  | _ => []

/-- The functions that the sexp `t` compares the values of, `(< (O a) (O' b))`. -/
partial def comparedFns : Logos.Sexp → List String
  | .expr [.atom "<", .expr [.atom o, _], .expr [.atom o', _]] => [o, o']
  | .expr items => items.flatMap comparedFns
  | .atom _ => []

/-- The functions that the meanings of capture markers compare the values of: the orders of the
function values that lambdas capture, `(((as typing S) "capture" x f) (assume (< (O x) (O f)) true))`. -/
partial def captureOrders : Logos.Sexp → List String
  | .expr [.expr (_ :: .atom q :: _), rhs] =>
    if q == "\"capture\"" || q == "capture" then comparedFns rhs else captureOrders rhs
  | .expr items => items.flatMap captureOrders
  | .atom _ => []

/-- The type that the table of the solver's symbols writes as `t`, where it is of integers, of
Booleans, a datatype of `sorts` or of functions over such types. -/
partial def hintTy (sorts : List (Logos.Sexp × String)) : Logos.Sexp → Option FnTy
  | .atom "Int" => some (.base .Int)
  | .atom "Bool" => some (.base .Bool)
  | .expr (.atom "->" :: ts) =>
    match ts.reverse with
    | res :: args =>
      match args.reverse.mapM (hintTy sorts), hintTy sorts res with
      | some as, some b => some (.fn as b)
      | _, _ => none
    | [] => none
  | .expr [.atom "Set", t] => (hintTy sorts t).map .set
  -- a refinement of a type, read as the type
  | .expr (.atom "!" :: t :: _) => hintTy sorts t
  | t => (sorts.lookup t).map fun name => .base (.TypeRef (name.toList.map Char.toNat))

/-- Whether a type of the hints has a type of functions in it. -/
partial def hasFn : FnTy → Bool
  | .base _ => false
  | .fn _ _ => true
  | .set a => hasFn a

/-- The symbols that `t` applies a function of `apps` to, at the positions of function values,
with the types of these positions. -/
partial def appliedFns (apps : List (String × FnTy)) : Logos.Sexp →
    List (String × FnTy)
  | .atom _ => []
  | .expr items =>
    let here := match items with
      | .atom d :: args => match apps.lookup d with
        | some (.fn as b) =>
          (args.zip (FnTy.fn as b :: as)).filterMap fun
            | (.atom c, .fn as' b') => some (c, .fn as' b')
            | _ => none
        | _ => []
      | _ => []
    here ++ items.flatMap (appliedFns apps)

/-- The function values of the script, from the certificate's table of the solver's symbols: the
variables whose type the table gives a sort of functions, and the functions that apply the
function values of a type. A hint that nothing relies on (`termSteps`). -/
def fnHints : Logos.Sexp → FnHints
  | .expr items =>
    let sorts := dataSorts (.expr items)
    let symbols := items.flatMap fun
      | .expr (.atom "solver-symbols" :: symbols) => symbols
      | _ => []
    let tys := symbols.filterMap fun
      | .expr [_, .atom "sort", text, ty] => match hintTy sorts ty with
        | some (.fn as b) => some (text, FnTy.fn as b)
        | _ => none
      | _ => none
    let nat (s : String) := s.toList.map Char.toNat
    let apps := symbols.filterMap fun
      | .expr [.atom name, .atom "application", _, ty] => match hintTy sorts ty with
        | some (.fn as b) => some (name, FnTy.fn as b)
        | _ => none
      | _ => none
    -- the symbols that the script applies as function values, where the table has the type of
    -- a variable as a text only
    let applied := (((items.flatMap (appliedFns apps)).foldl
        (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []).filter fun p =>
      symbols.any fun
        | .expr (.atom name :: .atom "variable" :: _) => name == p.1
        | _ => false).map fun p => (nat p.1, p.2)
    let vars := applied ++ symbols.filterMap fun
        | .expr [.atom name, .atom "variable", _, text] => (tys.lookup text).map (nat name, ·)
        | .expr [.atom name, .atom "variable", _, _, ty] => match hintTy sorts ty with
          | some (.fn as b) => some (nat name, .fn as b)
          | some (.set a) => if hasFn (.set a) then some (nat name, .set a) else none
          | _ => none
        | _ => none
    -- the variables of the source whose type is a set of function values: the table of the
    -- solver's symbols has their types as texts only
    let sourced := (items.flatMap fun
      | .expr (.atom "source-symbols" :: symbols) => symbols
      | _ => []).filterMap fun
        | .expr [.atom name, .atom "variable", _, _, ty] => match hintTy sorts ty with
          | some (.set a) => if hasFn (.set a) then some (nat name, FnTy.set a) else none
          | _ => none
        | _ => none
    let vars := vars ++ sourced.filter fun p => vars.all (·.1 != p.1)
    -- the functions of the failures of applications: the uninterpreted symbols that a rule
    -- defines a literal as the application of to a function value, of the type of that value
    let rules := items.flatMap fun
      | .expr (.atom "rules" :: rules) => rules
      | _ => []
    let fails := (rules.filterMap fun
      | .expr (.atom "Define" :: .expr (.atom "args" :: args) :: _) =>
        args.findSome? fun
          | .expr [.atom "value", .expr (.atom f :: .atom l :: _)] =>
            if symbols.any (fun
                | .expr (.atom name :: .atom "uninterpreted" :: _) => name == f
                | _ => false) then (vars.lookup (nat l)).map (nat f, ·) else none
          | _ => none
      | _ => none).foldl (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []
    -- the functions that order the function values that lambdas capture, at the types of their
    -- parameters in the definitions of the sources
    let decls := (items.flatMap fun
      | .expr (.atom "source-definitions" :: ds) => ds
      | _ => []).filterMap fun
        | .expr [.atom "declare-fun", .atom name, .expr [ty], .atom "Int"] => match hintTy sorts ty with
          | some (.fn as b) => some (name, FnTy.fn as b)
          | _ => none
        | _ => none
    let ords := ((captureOrders (.expr items)).filterMap fun o => (decls.lookup o).map (nat o, ·)).foldl
      (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []
    { vars
      fails
      ords
      apps := symbols.filterMap fun
        | .expr [.atom name, .atom "application", _, ty] => match hintTy sorts ty with
          | some (.fn as b) => some (nat name, .fn as b)
          | _ => none
        | _ => none }
  | _ => {}

/-- The reading of the terms of a certificate that the checker accepts, with the datatypes of
the names `tups` read back as tuples and the function values of `fns`. -/
def readWith (certificate : Logos.Sexp) (logos accepted : Except String Checked)
    (tups : List String) (fns : FnHints := {}) : Read :=
  let steps := match accepted with
    | .error why => .error why
    | .ok checked =>
      -- the names that Logos reads the symbols of the hints with
      let names := Inox.Joined.logosNames checked
        ((fns.vars ++ fns.apps ++ fns.fails ++ fns.ords).map fun p => String.ofList (p.1.map Char.ofNat))
      let named (l : List (SmtEval.native_String × FnTy)) := l.filterMap fun p =>
        (names.lookup (String.ofList (p.1.map Char.ofNat))).map fun y =>
          (y.toList.map Char.toNat, p.2)
      termSteps checked (tups.map fun s => s.toList.map Char.toNat)
        { vars := named fns.vars, apps := named fns.apps, fails := named fns.fails, ords := named fns.ords }
  let cover := match steps with
    | .ok r => if r.check && sourceCheck r then some (coverT r [] [] false [] [] (lamsOf r) true) else none
    | .error _ => none
  let flags := Thunk.mk fun _ => match steps with
    | .ok r => r.facts.map (cover.getD (coverT r [] [] false [] [] (lamsOf r) true)).covers
    | .error _ => []
  { logos, accepted, steps, cover, flags, input := Inox.Joined.readInput certificate,
    inputSets := Thunk.mk fun _ => Inox.Joined.readInput certificate true,
    inputMsets := Thunk.mk fun _ => Inox.Joined.readInput certificate true true }

/-- The readings of a certificate: without tuples, and, where its table names datatypes of
tuples, with these read back as tuples. -/
def read (certificate : Logos.Sexp) (trusted : Bool) : Read × Option Read :=
  let logos := accept certificate
  let accepted := match logos with
    | .ok checked =>
      -- Logos runs again only to say why the proof is refused
      if !trusted && checked.trustedSteps != 0 then acceptTrusting trusted certificate
      else .ok checked
    | .error why => .error why
  let names := tupleNames certificate
  let fns := fnHints certificate
  (readWith certificate logos accepted [],
    if names.isEmpty && fns.vars.isEmpty && fns.apps.isEmpty && fns.ords.isEmpty then none
    else some (readWith certificate logos accepted names fns))

/-- What to say where the check takes the equations of lambdas (`lamsOf`): the theorem is then
`no_solution_of_reachedL`, of the solutions where the variables of these lambdas are the closures
of their bodies, and where the variables of the arguments of the witnesses that two function
values differ are such arguments (`WitsV`), and, where the check compares lambdas by their bodies
(`lamEqClauses`), where closures with the same results are the same function value
(`AppExts`). -/
def lamNote (r : TermSteps) : String :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let wits := ((witsOf r (dataOf r) (sigsR r) Γ).filter fun w => w.1.fail).length +
    (wits0Of r (dataOf r) Γ).length
  (if (lamsOf r).isEmpty then ""
    else s!"; where {(lamsOf r).length} lambdas are the closures of their bodies") ++
  (if wits == 0 then ""
    else s!"; where the arguments of {wits} witnesses are ones where the function values differ") ++
  (if (lamEqClauses (dataOf r) Γ (lamsOf r) true (r.facts.map __eo_to_smt)).isEmpty then ""
    else "; where closures with the same results are the same function value")

/-- Whether the theorem applies to the certificate, and what to say of it, with the terms that
Logos reads where it applies. -/
def applies (d : Read) (remaining : Bool) : Option TermSteps × String :=
  match d.accepted with
  | .error why => (none, s!"the checker doesn't accept it: {(why.splitOn "\n").headD why}")
  | .ok _ =>
    match d.steps with
    | .error why => (none, s!"on terms: {why}")
    | .ok r =>
      if !r.check then (none, s!"on terms: {r.why}")
      else if !sourceCheck r then (none, s!"outside the fragment: {whySource r}")
      else
        -- `reachedCheckWith r cover`, with the facts that `cover` covers computed once
        if !(apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r && d.flags.get.all id) then
          (none, whyReached r remaining d.flags.get)
        else (some r, s!"{r.equations.length} functions, {r.query.length} expressions of the " ++
          s!"query, {r.facts.length} facts{lamNote r}")

/-- The terms that Logos reads from the certificate, where they are checked and in the
fragment. -/
def terms (d : Read) : Option (Checked × TermSteps) :=
  match d.accepted, d.steps with
  | .ok checked, .ok r => if r.check && sourceCheck r then some (checked, r) else none
  | _, _ => none

/-- The facts whose flags are `false`, by the kinds of their rules. -/
def uncovered (r : TermSteps) (flags : List Bool) : Nat × String :=
  let left := unflagged r flags
  let kinds := (left.map (·.2.1)).eraseDups
  (left.length, ", ".intercalate (kinds.map fun k => s!"{k} {left.countP (·.2.1 == k)}"))

/-- The facts whose flags are `false`, by the kinds of their rules and the tags of their
clauses. -/
def uncoveredTagged (r : TermSteps) (flags : List Bool) : Nat × String :=
  let tags := r.tags ++ List.replicate (r.facts.length - r.tags.length) none
  let left := (((r.facts.zip r.kinds).zip tags).zip flags).filterMap fun (p, b) =>
    if b then none else some p
  let keys := left.map fun ((_, (k, _)), tag) => match tag with
    | some (c, role) => s!"{k} ({c} {role})"
    | none => k
  let distinct := keys.eraseDups
  (left.length, ", ".intercalate (distinct.map fun k => s!"{k} {keys.count k}"))

/-- Whether `no_solution_of_reachedTr` applies to `certificate` where `no_solution_of_reached`
doesn't: the checker accepts it, its terms are checked and in the fragment, and its fresh
symbols are apart from the program and the query; it then trusts the facts that the check
doesn't cover (`TrustedFacts`), which it says, with how many. -/
def appliesTr (d : Read) : Option (Nat × String) :=
  match terms d with
  | none => none
  | some (_, r) =>
    let S := sigsR r
    if !apart (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r then none
    else
      let flags := d.flags.get
      let (m, kinds) := uncoveredTagged r flags
      -- those that follow where the counterexamples are ones (`trustedFacts_of_justified`)
      let (m', kinds') := uncoveredTagged r (justFlags r flags)
      let cx := if m' < m then s!"; {m - m'} follow where the counterexamples are ones, " ++
        s!"leaving {m'} [{kinds'}]" else ""
      some (m, s!"trusting {m} of {r.facts.length} facts [{kinds}]{cx}{lamNote r}")

/-- Whether `no_input_solution` applies to `certificate`, of which Logos reads the terms `r`, how
many facts it trusts (`no_input_solution_tr`), and what to say of it. -/
def joinedAt (certificate : Logos.Sexp) (d : Read) (input : Except String Inox.Joined.InputRead)
    (heuristic : Bool := false) : Bool × Nat × String :=
  let cr := terms d
  match input, cr with
  | .ok R, some (checked, r) =>
    let L := if heuristic then Inox.Joined.Link.of R r
      else Inox.Joined.Link.choose certificate checked R r
    let cover := coverT r (L.refinements R) (Inox.Joined.resultRefsOf R r L) true
      (Inox.Joined.appRefsOf R r L)
    let flags := r.facts.map cover.covers
    let apart := apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r
    -- `no_input_solution` is of the reading without the hints for function values
    let linked := Inox.Joined.linkCheck R r L && Inox.Joined.typedCheck R r L && R.funTysOk &&
      r.fns.vars.isEmpty && r.fns.apps.isEmpty
    let (n, kinds) := uncovered r flags
    -- the facts that also follow from the clauses of the sets of refined integers of the input
    -- (`Inox.SetRefs.no_input_solution_sets`, `Inox.SetRefs.inputTrusted_of_setsCx`), and where
    -- the counterexamples are ones if they are
    let cx := Inox.Justified.cxCheck R r L
    let zs := Inox.SetRefs.setZs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L
    if apart && linked && n == 0 then (true, 0, "the input has no solution")
    else if apart && linked && (uncovered r (justFlags r flags)).1 == 0 && cx then
      (true, 0, "the input has no solution, where its counterexamples are ones")
    else
    let (ns, kindsS) := if !(apart && linked) || zs.isEmpty then (n, kinds)
      else uncovered r (setFlags r zs (if cx then justFlags r flags else flags))
    if apart && linked && ns == 0 then
      (true, 0, "the input has no solution, where the members of its sets satisfy their refinements")
    else if R.isFalse then
      (true, 0, "the input has no solution: a constraint simplifies to false")
    else if Inox.LamInput.lamNeCheck R r then
      (true, 0, "the input has no solution: its two lambdas don't differ")
    else if Inox.LamInput.lamAppCheck R then
      (true, 0, "the input has no solution: its lambda doesn't give the value of its application")
    else if apart && linked && ns < n then
      (true, ns, s!"the input has no solution, trusting {ns} of {r.facts.length} facts [{kindsS}]" ++
        s!" ({n - ns} more follow where the members of its sets satisfy their refinements)")
    else if apart && linked then
      (true, n, s!"the input has no solution, trusting {n} of {r.facts.length} facts [{kinds}]")
    else if !apart then
      (false, 0, "a fresh symbol is a function of the program or a variable of the query")
    else
      let (m, kinds') := uncovered r d.flags.get
      let why := if !Inox.Joined.typedCheck R r L then
          "the refinements of the fields of Logos aren't those of the input"
        else "the input isn't lowered to the query without simplifications"
      (true, m + 1, s!"the input has no solution, trusting its lowering ({why}) and {m} of " ++
        s!"{r.facts.length} facts [{kinds'}]{lamNote r}")
  | .ok R, none =>
    if R.isFalse then (true, 0, "the input has no solution: a constraint simplifies to false")
    else (false, 0, "the theorem on the terms doesn't apply")
  | .error _, none => (false, 0, "the theorem on the terms doesn't apply")
  | .error why, some _ => (false, 0, s!"the input isn't read: {why}")

/-- `joinedAt` of the input as it is read, or, where that trusts something, of the input read
with the kinds of sets and maps for the parameters and the results of its functions, where it
has such kinds and that trusts less, or, where that still trusts something, of the input read
with the kinds of sets related member by member, where it has sets and that trusts less. -/
def joined (certificate : Logos.Sexp) (d : Read)
    (heuristic : Bool := false) : Bool × Nat × String :=
  let a := joinedAt certificate d d.input heuristic
  let differs := match d.inputSets.get with
    | .ok R => R.sigs.any fun (_, ks, k) =>
      (k :: ks).any fun | .set _ | .map _ _ => true | _ => false
    | .error _ => false
  if (a.1 && a.2.1 == 0) || !differs then a
  else
    let b := joinedAt certificate d d.inputSets.get heuristic
    let best := if b.1 && (!a.1 || b.2.1 < a.2.1) then b else a
    let msets := match d.inputMsets.get with
      | .ok R => R.sigs.any fun (_, ks, k) => (k :: ks).any fun | .mset _ => true | _ => false
      | .error _ => false
    if (best.1 && best.2.1 == 0) || !msets then best
    else
      let c := joinedAt certificate d d.inputMsets.get heuristic
      if c.1 && (!best.1 || c.2.1 < best.2.1) then c else best


/-! ## The census: what the end-to-end check doesn't cover

For a certificate where `no_input_solution` doesn't apply, which check fails, and where the
constraints aren't lowered to the query, the subterms where the lowering stops: the deepest
pair of a subterm of a constraint and of the query, at the same position, that `lowersCheck`
refuses, by the constructors of their heads. These say which construct of Inox, or which rule of
the lowering, is missing. It is a diagnostic, which nothing relies on. -/

section Census
open Inox.Semantics Inox.Joined Inox.Lowered

/-- The name of the constructor of `e`. -/
def headName : Inox.Semantics.Expr → String
  | .Assume .. => "Assume"
  | .Variable .. => "Variable"
  | .Let .. => "Let"
  | .Application .. => "Application"
  | .Lambda .. => "Lambda"
  | .Forall .. => "Forall"
  | .UninterpretedCall .. => "UninterpretedCall"
  | .Error .. => "Error"
  | .FunctionInvocation .. => "FunctionInvocation"
  | .IfExpr .. => "IfExpr"
  | .CharLiteral .. => "CharLiteral"
  | .BVLiteral .. => "BVLiteral"
  | .IntegerLiteral .. => "IntegerLiteral"
  | .FractionLiteral .. => "FractionLiteral"
  | .FPLiteral .. => "FPLiteral"
  | .BooleanLiteral .. => "BooleanLiteral"
  | .StringLiteral .. => "StringLiteral"
  | .UnitLiteral .. => "UnitLiteral"
  | .RoundNearestTiesToEven .. => "RoundNearestTiesToEven"
  | .RoundNearestTiesToAway .. => "RoundNearestTiesToAway"
  | .RoundTowardPositive .. => "RoundTowardPositive"
  | .RoundTowardNegative .. => "RoundTowardNegative"
  | .RoundTowardZero .. => "RoundTowardZero"
  | .ADT .. => "ADT"
  | .IsConstructor .. => "IsConstructor"
  | .ADTSelector .. => "ADTSelector"
  | .Equals .. => "Equals"
  | .And .. => "And"
  | .Or .. => "Or"
  | .Implies .. => "Implies"
  | .Not .. => "Not"
  | .StringConcat .. => "StringConcat"
  | .SubString .. => "SubString"
  | .StringLength .. => "StringLength"
  | .Plus .. => "Plus"
  | .Minus .. => "Minus"
  | .UMinus .. => "UMinus"
  | .Times .. => "Times"
  | .Division .. => "Division"
  | .Remainder .. => "Remainder"
  | .Modulo .. => "Modulo"
  | .LessThan .. => "LessThan"
  | .GreaterThan .. => "GreaterThan"
  | .LessEquals .. => "LessEquals"
  | .GreaterEquals .. => "GreaterEquals"
  | .BVNot .. => "BVNot"
  | .BVAnd .. => "BVAnd"
  | .BVOr .. => "BVOr"
  | .BVXor .. => "BVXor"
  | .BVShiftLeft .. => "BVShiftLeft"
  | .BVAShiftRight .. => "BVAShiftRight"
  | .BVLShiftRight .. => "BVLShiftRight"
  | .BVNarrowingCast .. => "BVNarrowingCast"
  | .BVWideningCast .. => "BVWideningCast"
  | .BVUnsignedToSigned .. => "BVUnsignedToSigned"
  | .BVSignedToUnsigned .. => "BVSignedToUnsigned"
  | .BVToInt .. => "BVToInt"
  | .IntToBV .. => "IntToBV"
  | .FPEquals .. => "FPEquals"
  | .FPAdd .. => "FPAdd"
  | .FPSub .. => "FPSub"
  | .FPUMinus .. => "FPUMinus"
  | .FPFMA .. => "FPFMA"
  | .FPMul .. => "FPMul"
  | .FPDiv .. => "FPDiv"
  | .FPAbs .. => "FPAbs"
  | .FPMax .. => "FPMax"
  | .FPMin .. => "FPMin"
  | .FPRound .. => "FPRound"
  | .Sqrt .. => "Sqrt"
  | .FPCast .. => "FPCast"
  | .FPFromBinary .. => "FPFromBinary"
  | .FPToBV .. => "FPToBV"
  | .FPToReal .. => "FPToReal"
  | .FPLessThan .. => "FPLessThan"
  | .FPGreaterThan .. => "FPGreaterThan"
  | .FPLessEquals .. => "FPLessEquals"
  | .FPGreaterEquals .. => "FPGreaterEquals"
  | .FPIsZero .. => "FPIsZero"
  | .FPIsInfinite .. => "FPIsInfinite"
  | .FPIsNaN .. => "FPIsNaN"
  | .FPIsNegative .. => "FPIsNegative"
  | .FPIsPositive .. => "FPIsPositive"
  | .FPIsNormal .. => "FPIsNormal"
  | .FPIsSubnormal .. => "FPIsSubnormal"
  | .Tuple .. => "Tuple"
  | .TupleSelect .. => "TupleSelect"
  | .FiniteSet .. => "FiniteSet"
  | .SetAdd .. => "SetAdd"
  | .ElementOfSet .. => "ElementOfSet"
  | .SubsetOf .. => "SubsetOf"
  | .SetIntersection .. => "SetIntersection"
  | .SetUnion .. => "SetUnion"
  | .SetDifference .. => "SetDifference"
  | .FiniteBag .. => "FiniteBag"
  | .BagAdd .. => "BagAdd"
  | .MultiplicityInBag .. => "MultiplicityInBag"
  | .BagIntersection .. => "BagIntersection"
  | .BagUnion .. => "BagUnion"
  | .BagDifference .. => "BagDifference"
  | .FiniteMap .. => "FiniteMap"
  | .MapApply .. => "MapApply"
  | .MapUpdated .. => "MapUpdated"
  | .MapMerge .. => "MapMerge"

/-- The deepest pair of subterms of `e` and `e'`, at the same position, that `lowersCheck`
refuses where the heads of the others match, `n` deep: the subterm where the lowering of `e` to
`e'` stops. It looks through the assumption that a constraint holds, the instance of a
quantifier at a skolem and the inlined body of a call, as `holdsCheck` and `trueCheck` do. -/
def blame (S : LSig) (Γ : Id → Option (Expr × LK)) : Nat → Expr → Expr → Option (Expr × Expr)
  | 0, e, e' => some (e, e')
  | n + 1, e, e' =>
    if lowersCheck S 1000 Γ e e' .any || lowersCheck S 1000 Γ e e' .prim ||
        lowersCheck S 1000 Γ e e' .int then none
    else
      let inner := match e, e' with
        | q, .Assume p (.BooleanLiteral true) => blame S Γ n q p
        | .Forall [_] b, .Implies (.BooleanLiteral true) b' => blame S Γ n b b'
        | .FunctionInvocation f [] es, b' =>
          if (match b' with | .FunctionInvocation .. => false | _ => true) then
            (S.inl f).bind fun (ps, body) => blame S (inlineCtx Γ ps es) n body b'
          else none
        | _, _ => none
      let inner := inner.orElse fun _ => match kids e, kids e' with
        | some (i, es), some (j, es') =>
          if i == j && es.length == es'.length then
            (es.zip es').findSome? fun (a, a') => blame S Γ n a a'
          else none
        | _, _ => match e, e' with
          | .FunctionInvocation _ _ es, .FunctionInvocation _ _ es'
          | .ADT _ _ es, .ADT _ _ es' =>
            if es.length == es'.length then (es.zip es').findSome? fun (a, a') => blame S Γ n a a'
            else none
          | .TupleSelect a _, .TupleSelect a' _ | .ADTSelector a _, .ADTSelector a' _ =>
            blame S Γ n a a'
          | .Forall _ b, .Forall _ b' | .Let _ _ b, b' => blame S Γ n b b'
          | _, _ => none
      some (inner.getD (e, e'))

/-- The names of the heads of `e` and `e'`, and of their operands. -/
def shape (e : Expr) : String :=
  match kids e with
  | some (_, es) => s!"{headName e}({", ".intercalate (es.map headName)})"
  | none => headName e

def ppT : Nat → Inox.Semantics.Ty → String
  | 0, _ => "…"
  | n + 1, t => match t with
    | .IntegerType => "Int" | .BooleanType => "Bool" | .UnitType => "Unit"
    | .TypeParameter a => a
    | .TupleType ts => s!"(Tuple{String.join (ts.map fun a => " " ++ ppT n a)})"
    | .SetType a => s!"(Set {ppT n a})"
    | .MapType a b => s!"(Map {ppT n a} {ppT n b})"
    | .FunctionType ts r => s!"(->{String.join (ts.map fun a => " " ++ ppT n a)} {ppT n r})"
    | .ADTType s ts => s!"({s}{String.join (ts.map fun a => " " ++ ppT n a)})"
    | .RefinementType x b _ => s!"(! {x}: {ppT n b} | …)"
    | .PiType ps r => s!"(Pi {ps.length} {ppT n r})"
    | .SigmaType ps r => s!"(Sigma {ps.length} {ppT n r})"
    | _ => "T"

/-- A short rendering of `e`, `n` deep, for the census. -/
def ppE : Nat → Inox.Semantics.Expr → String
  | 0, _ => "…"
  | n + 1, e => match e with
    | .Variable x => x
    | .IntegerLiteral v => s!"{v}"
    | .BooleanLiteral b => s!"{b}"
    | .FunctionInvocation f _ es => s!"({f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .UninterpretedCall f _ es => s!"(u:{f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .Application f es => s!"(@ {ppE n f}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .ADT c _ es => s!"({c}{String.join (es.map fun a => " " ++ ppE n a)})"
    | .ADTSelector a f => s!"{ppE n a}.{f}"
    | .IsConstructor a c => s!"(is {ppE n a} {c})"
    | .Let x a b => s!"(let {x} {ppE n a} {ppE n b})"
    | .Lambda ps b => s!"(lambda ({" ".intercalate (ps.map fun | .Param x T => s!"{x}:{ppT 4 T}")}) {ppE n b})"
    | .Forall ps b => s!"(forall ({" ".intercalate (ps.map fun | .Param x T => s!"{x}:{ppT 4 T}")}) {ppE n b})"
    | .Assume p b => s!"(assume {ppE n p} {ppE n b})"
    | e => match kids e with
      | some (_, es) => s!"({headName e}{String.join (es.map fun a => " " ++ ppE n a)})"
      | none => headName e

def lkStr : Inox.Lowered.LK → String
  | .int => "int" | .prim => "prim" | .any => "any" | .bool => "bool"
  | .tuple _ => "tuple" | .data s => s!"data {s}" | .code g => s!"code {g}"
  | .wrap c => s!"wrap {c}" | .set _ => "set" | .map _ _ => "map" | .mset _ => "mset"
  | .bv s w => s!"bv {s} {w}" | .char => "char" | .unit => "unit"

def funNote (S : LSig) (Γ : Id → Option (Expr × LK)) (a' : Expr) : Expr → String
  | .FunctionInvocation h tps es =>
    let g : String := match S.funs h, a' with
      | some (g, ks, k), .FunctionInvocation _ _ es' =>
        s!"{g} at [{", ".intercalate (ks.map lkStr)}] : {lkStr k}, finst {finstOk S h tps}, args " ++
          s!"{((es.zip es').zip ks).map fun ((x, x'), k) => lowersCheck S 1000 Γ x x' k}"
      | _, _ => "none"
    s!" (funs {h} ↦ {g}, inl {(S.inl h).isSome})"
  | _ => ""

/-- The checks of `linkCheck`, by name, as `linkCheck` makes them. -/
def linkParts (R : InputRead) (r : TermSteps) (L : Link) : List (String × Bool) :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  [("the datatypes of Logos are those of the input", dataLinkCheck R L (linkProgram R r L) M),
   ("the free functions of the query have bodies of their kinds",
    ((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => (S.apps s.name).isSome ||
      L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.2.1 == s.name || m.2.2 == s.name) ||
        L.cs.any (·.1 == s.name) ||
        (kind D s.ret).isSome && infer D (sigsR r) s.params b == kind D s.ret)),
   ("the variables of the input are primitive, of datatypes, of functions or of tuples",
    R.vars.all (fun p => isPrimTy p.2 || isDataTy p.2 || isFunTy p.2 ||
      (smKind L.τ (L.elemData R) p.2).isSome || isTupTy p.2)),
   ("each expression of the query is what a constraint is lowered to",
    Qt.all (fun q' => litOk L W Γt Qt q' ||
      R.final.any fun q => holdsCheck S M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q')),
   ("the functions of the input are lowered to those of Logos", L.φ.all (fun (f, _) =>
      match S.funs f with
      | some (g, ks, k) => funCheck S R.funs
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) f g ks k
      | none => true)),
   ("the constructors of the input are those of Logos", L.κ.all (fun (c, _) =>
      match S.ctors c with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) c c'
      | none => true)),
   ("the types of datatypes are matched", dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ),
   ("the variables of function values are linked to their dispatchers",
    L.ψ.all (fun (x, g) => appCheck R r L x g)),
   ("the uninterpreted functions are linked to their codes", unintsCheck R r L),
   ("the wrappers of type parameters are those of Logos", wrapLinkCheck L (linkProgram R r L)),
   ("the variables of the query are typed as those of the input", Γt.all (fun (y, T) =>
      match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => primEq T' T || fieldTyOk L.μ T' T ||
            (isFunTy T' && T matches .IntegerType) ||
            (match wrapTy L.τ T', T with
              | some c, .ADTType s [] => wrapOk D c s
              | _, _ => false) ||
            smTyOk D L.τ L.τs (L.elemData R) L.μ T' T || tupTyOk D L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyEq T' T || witTupOk D T' T
        | none => T matches .BooleanType)),
   ("the variables of the input are those of the query", L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γt.any (·.1 == y)
        | none => true
      | _ => true)),
   ("the constructors and fields are linked one to one",
    L.κ.all (fun (c, _) => L.κ.all fun (d, _) => !(S.ctors c == S.ctors d) || c == d) &&
    L.σ.all (fun (f, _) => L.σ.all fun (g, _) => !(S.fields f == S.fields g) || f == g)),
   ("the fields of constructors are of their kinds", L.κ.all (fun (c, _) =>
      match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s fs) => (L.instFields R s fs).all (fieldKindOk S.fieldKinds (L.fieldKind R) s)
      | _ => true)),
   ("the witnesses of quantifiers are fresh variables of the query",
    decide (W.map Prod.fst).Nodup && W.all (fun (y, _) => L.pre y == none && Γt.any (·.1 == y))),
   ("the functions that merge maps are those of the encoder", L.mg.all (mergeCheck R r L)),
   ("the functions of the constant arrays are free functions to maps", L.cs.all (constCheck R r L)),
   ("all of linkCheck", linkCheck R r L)]

/-- Where the input of `certificate` isn't lowered to its query `r`: the first check of
`linkCheck` that fails, and for the expressions of the query that no constraint is lowered to,
where the lowering of the constraint at their position stops. -/
def census (certificate : Logos.Sexp) (checked : Checked) (R : InputRead) (r : TermSteps) : List String :=
  let L := Link.choose certificate checked R r
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let W := L.wkeys R
  let M := if dataLinkCheck R L (linkProgram R r L) L.sortPairs then L.sortPairs else []
  let failed := (linkParts R r L).filter (!·.2) |>.map (·.1)
  let Qc := if Qt.length == R.final.length then Qt else Qt.filter (!litShape ·)
  let stops := (R.final.zip Qc).filterMap fun (q, q') =>
    if litOk L W Γt Qt q' || holdsCheck S M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q' then none
    else (blame S Γ 1000 q q').map fun (a, a') =>
      let ctx := match a with
        | .Variable x => match Γ x with
          | some (y, k) => s!" [Γ {x} = {ppE 4 y} : {lkStr k}]"
          | none => s!" [Γ {x} = none]"
        | .Application (.Variable x) _ => (match Γ x with
          | some (y, k) => s!" [Γ {x} = {ppE 4 y} : {lkStr k}]"
          | none => s!" [Γ {x} = none]") ++ (match a' with
          | .FunctionInvocation g _ _ => s!" [apps {g}: {(S.apps g).isSome}]"
          | _ => "")
        | _ => ""
      s!"stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'}{ctx}\n    in {ppE 12 q}\n    ~> {ppE 12 q'}"
  let unmatched := if Qt.length == R.final.length then [] else
    [s!"{R.final.length} constraints for {Qt.length} expressions of the query"]
  -- the functions of the input whose bodies aren't lowered to those of Logos, with where
  let P := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)
  let funStops := L.φ.filterMap fun (f, _) => match S.funs f with
    | some (g, ks, k) =>
      if funCheck S R.funs P f g ks k then none
      else match lookup_fun R.funs f, lookup_fun P g with
        | .Ok (.FunDef _ tp ps b), .Ok (.FunDef _ _ ps' b') =>
          some (match blame (S.scope f tp) (paramsCtx ps ps' ks) 1000 b b' with
            | some (a, a') => s!"the body of {f} stops at {shape a} lowered to {shape a'}: {ppE 6 a} ~> {ppE 6 a'} {funNote (S.scope f tp) (paramsCtx ps ps' ks) a' a}"
            | none => s!"the body of {f} is lowered, but not at its kind or its parameters")
        | _, _ => some s!"{f} or {g} has no body"
    | none => none
  let others := [("the refinements of the fields of Logos are those of the input",
      Inox.Joined.typedCheck R r L), ("the types of function variables are read", R.funTysOk),
    ("the query has no hints for function variables", r.fns.vars.isEmpty),
    ("the query has no hints for applications", r.fns.apps.isEmpty)].filter (!·.2) |>.map (·.1)
  let dbgApps := L.ψ.filterMap fun (x, g) => if appCheck R r L x g then none else
    some s!"DBG app {x} {g}: xTy {(L.xTy R x).map (ppT 4 ·)} appTy {(L.appTy R g).map (ppT 4 ·)} eqs {(sigsOf r.equations).all (·.name != g)} phi {L.φ.all (·.2 != g)} free {(freeSigs r).any (·.name == g)} params {(freeSigs r).filter (·.name == g) |>.map fun s => s.params.map (ppT 4 ·.2)} ret {(freeSigs r).filter (·.name == g) |>.map fun s => ppT 4 s.ret}"
  let dbgTys := Γt.filterMap fun (y, T) => match L.pre y with
    | some x => some s!"DBG ty {y} pre {x} in {(R.vars.lookup x).map (ppT 4 ·)} q {ppT 4 T} ctx {match Γ x with | some (e, _) => ctxVar e == some y | _ => false}"
    | none => match W.lookup y with
      | some T' => if witTyEq T' T then none else some s!"DBG wit {y} {ppT 4 T'} {ppT 4 T} tup {witTupOk (dataOf r) T' T} X {(Link.exs R).length} hold {R.final.any fun q => (Qt.any fun q' => holdsCheck S M Γ (typings R ++ R.final) L.ω (Link.exs R) 1000 q q')}"
      | none => if T matches .BooleanType || T matches .IntegerType then none else some s!"DBG other {y} {ppT 4 T}"
  let dbgSig := (R.final.zip Qc).filterMap fun (q, q') => match q, q' with
    | .Not (.Forall [.Param x (.SigmaType [.Param a A] U)] body), .Not (.Implies τ b'') =>
      match witVar L.ω x (.SigmaType [.Param a A] U) with
      | some (k, .tuple [ka, kb]) => some s!"DBG sig {k} X {(Link.exs R).any (Inox.Lowered.exprEq 1000 (.Forall [.Param x (.SigmaType [.Param a A] U)] body))} fc {falseCheck S L.ω 1000 Γ (.Forall [.Param x (.SigmaType [.Param a A] U)] body) (.Implies τ b'')} data {(dataOf r).map (·.name)} ft {(findTuple (dataOf r) (trTs (dataOf r) [.IntegerType, .IntegerType])).isSome} guard {sigGuardOk S Γ k ka kb a A U τ} body {falseCheck S L.ω 1000 (wctx Γ L.ω [.Param x (.SigmaType [.Param a A] U)]) body b''} A {ppT 4 A} U {ppT 4 U} τ {ppE 6 τ}"
      | some (k, kk) => some s!"DBG sig {k} kind {lkStr kk}"
      | none => some s!"DBG sig nowit {(L.ω.lookup x)} {(witKindT (baseTy (.SigmaType [.Param a A] U))).map lkStr}"
    | _, _ => none
  failed.map (s!"fails: {·}") ++ others.map (s!"fails: {·}") ++ stops ++ funStops ++ unmatched ++
    dbgApps ++ dbgTys ++ dbgSig

end Census

/-- How many facts `no_solution_of_reachedTr` trusts with the reading `d`, where it applies: what
`appliesTr` counts, without what it says. -/
def trusts (d : Read) : Option Nat :=
  match terms d with
  | none => none
  | some (_, r) =>
    let S := sigsR r
    if !apart (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r then none
    else some (d.flags.get.filter (!·)).length

/-- The reading of a certificate that the reports are of: the one with tuples where it shows
more than the one without and nothing less, and the one without otherwise. `no_solution_of_reached`
applies with it where it does without, `no_solution_of_reachedTr` trusts no more facts, and, with
`input`, `no_input_solution` applies where it didn't, or trusts less. -/
def pickRead (certificate : Logos.Sexp) (remaining input : Bool) : Read × Option Read → Read
  | (d, none) => d
  | (d, some t) =>
    let a := (applies d remaining).1.isSome
    let a' := (applies t remaining).1.isSome
    let noWorse := (a' || !a) && match trusts d, trusts t with
      | none, _ => true
      | some m, some m' => m' ≤ m
      | some _, none => a'
    if !noWorse then d
    else if input then
      let (h, k, _) := joined certificate d
      let (h', k', _) := joined certificate t
      if h' && (!h || k' < k) then t else if a' && !a && (h' || !h) && (!h || k' ≤ k) then t else d
    else if a' && !a then t else d

/-- The reading of a certificate that the reports on its terms are of: the one with the hints
where `no_solution_of_reached` applies with it and not without, or where neither applies and
`no_solution_of_reachedTr` trusts fewer facts with it, and the one without otherwise. -/
def pickTerms (remaining : Bool) : Read × Option Read → Read
  | (d, none) => d
  | (d, some t) =>
    let a := (applies d remaining).1.isSome
    let a' := (applies t remaining).1.isSome
    if a then d
    else if a' then t
    else
      match trusts d, trusts t with
      | some m, some m' => if m' < m then t else d
      | none, some _ => t
      | _, _ => d

def main (args : List String) : IO UInt32 := do
  let remaining := args.contains "--remaining"
  let trusted := args.contains "--trusted"
  let input := args.contains "--input"
  let compare := args.contains "--compare"
  let links := args.contains "--links"
  -- reads the datatypes of tuples as tuples whatever it shows: a diagnostic
  let tuples := args.contains "--tuples"
  let plain := args.contains "--plain"
  let files := args.filter fun a => a != "--remaining" && a != "--input" && a != "--compare" && a != "--links" && a != "--tuples" && a != "--plain" &&
    a != "--trusted"
  if files.isEmpty then
    IO.eprintln "usage: inox-solution [--trusted] [--remaining] [--input [--compare]] <file>..."
    return 2
  let mut total := 0
  let mut proved := 0
  let mut provedTr := 0
  let mut constraints := 0
  let mut encoded := 0
  let mut inputs := 0
  let mut trusting := 0
  let mut foundInputs := 0
  for file in files do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      total := total + 1
      let reads? := match parsed with
        | .error _ => none
        | .ok certificate => some (certificate, read certificate trusted)
      let read? := reads?.map fun (certificate, p) => match p with
        | (d, some t) => if tuples then t else if plain then d else pickRead certificate remaining input p
        | p => pickRead certificate remaining input p
      -- the reports on the terms are of the reading that shows the most of them
      let terms? := reads?.map fun (_, p) => match p with
        | (_, some t) => if tuples then t else pickTerms remaining p
        | p => pickTerms remaining p
      let (r, what) := match parsed, terms? with
        | .error e, _ => (none, s!"the certificate doesn't parse: {e}")
        | .ok _, some d => applies d remaining
        | .ok _, none => (none, "")
      let ok := r.isSome
      if ok then proved := proved + 1
      IO.println s!"{if ok then "no solution" else "not shown "} {file} {n}: {what}"
      if !ok then
        if let some d := terms? then
          if let some (_, why) := appliesTr d then
            provedTr := provedTr + 1
            IO.println s!"  no_solution_of_reachedTr: {why}"
      if input then
        if let (.ok certificate, some d) := (parsed, read?) then
          let c := Inox.Input.covers certificate
          constraints := constraints + c.constraints
          encoded := encoded + c.covered.length
          let first := match c.first with
            | some why => s!"; of the first other, {why}"
            | none => ""
          IO.println s!"  input: {c.covered.length} of {c.constraints} constraints{first}"
          let (holds, k, why) := joined certificate d
          if holds then inputs := inputs + 1
          if holds && k > 0 then trusting := trusting + 1
          let hasWitness := match d.logos with
            | .ok c => (Inox.Joined.readLowering certificate c).isSome
            | .error _ => false
          let witness := if hasWitness then "" else
            " (no lowering witness: the link is found by matching)"
          IO.println s!"  no_input_solution: {why}{witness}"
          if !holds || (links && k > 0) then
            if let (.ok R, some (checked, r)) := (d.inputSets.get, terms d) then
              for line in census certificate checked R r do IO.println s!"  census: {line}"
              if links then
                let L := Inox.Joined.Link.of R r
                let M := Inox.Joined.Link.choose certificate checked R r
                IO.println s!"  found: {L.φ} {L.κ} {L.σ} {L.ρ} {L.ψ} {L.υ} {L.ω}"
                IO.println s!"  witness: {M.φ} {M.κ} {M.σ} {M.ρ} {M.ψ} {M.υ} {M.ω}"
          if compare then
            let (found, _, _) := joined certificate d (heuristic := true)
            if found then foundInputs := foundInputs + 1
            if found != holds then
              IO.println s!"  no_input_solution with the link found by matching: {found}"
      (← IO.getStdout).flush
  IO.println s!"no_solution_of_reached applies to {proved} of {total} certificates"
  IO.println (s!"no_solution_of_reachedTr applies to {provedTr} of the others, trusting the " ++
    "facts that the check doesn't cover")
  if input then
    IO.println s!"covers_encoded covers {encoded} of {constraints} constraints of their inputs"
    IO.println (s!"no_input_solution applies to {inputs} of {total} certificates, " ++
      s!"of which {trusting} trust facts or the lowering")
    if compare then
      IO.println s!"with the links found by matching, it applies to {foundInputs} of {total}"
  return if proved == total && total > 0 then 0 else 1
