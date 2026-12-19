/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Lambdas
import Inox.Reached.ReflCheck

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {fe : FunctionEquality}

/-! ## The constructors of a datatype -/

/-- The terms that testers are applied to in `t`, with the sorts of the testers. -/
def testedIn : SmtTerm → List (native_String × SmtDatatypeDecl × SmtTerm)
  | .Apply (.DtTester s dd _) x => (s, dd, x) :: testedIn x
  | .Apply f a => testedIn f ++ testedIn a
  | .and x y | .or x y | .imp x y | .eq x y => testedIn x ++ testedIn y
  | .not x => testedIn x
  | .ite c a b => testedIn c ++ testedIn a ++ testedIn b
  | _ => []

/-- The disjunction of the testers of the constructors `is` of `s` of `x`. -/
def exhaustOr (s : native_String) (dd : SmtDatatypeDecl) (x : SmtTerm) : List Nat → SmtTerm
  | [] => .Boolean false
  | i :: is => .or (.Apply (.DtTester s dd i) x) (exhaustOr s dd x is)

/-- That a term of a datatype of `D` that a tester of `ts` is applied to is one of its
constructors: the disjunction of the testers of all of them. -/
def exhaustClauses (D : List Data) (ts : List SmtTerm) : List SmtTerm :=
  ((ts.flatMap testedIn).eraseDups.filterMap fun (s, dd, x) =>
    match D.find? fun d => decide (nm d.name = s ∧ d.decl = dd) with
    | some d =>
      if __smtx_typeof x = .Datatype s dd then some (exhaustOr s dd x (List.range d.ctors.length))
      else none
    | none => none)

/-! ## The refinements of the fields of the variables of the query -/

/-- The selector terms of `t`. -/
def selTerms : SmtTerm → List SmtTerm
  | .Apply (.DtSel s d i j) x => .Apply (.DtSel s d i j) x :: selTerms x
  | .Apply f a => selTerms f ++ selTerms a
  | .and x y | .or x y | .imp x y | .eq x y | .plus x y | .neg x y | .lt x y | .leq x y
  | .gt x y | .geq x y => selTerms x ++ selTerms y
  | .not x => selTerms x
  | .ite c a b => selTerms c ++ selTerms a ++ selTerms b
  | _ => []

/-- The datatype of `D` of the sort `s` of `dd`. -/
def dataOfSort (D : List Data) (s : native_String) (dd : SmtDatatypeDecl) : Option Data :=
  D.find? fun d => decide (nm d.name = s ∧ d.decl = dd)

/-- The type is a datatype of no parameters. -/
def isData : Ty → Bool
  | .ADTType _ [] => true
  | _ => false

/-- The testers that hold along `t`, a variable of `Γ` of a datatype under selectors of fields
of datatypes, within `n` selectors. -/
def pathOf (D : List Data) (Γ : List (Id × Ty)) : Nat → SmtTerm → Option (List SmtTerm)
  | 0, _ => none
  | _ + 1, .UConst s T =>
    if Γ.any (fun (x, _) => decide (nm x = s) && match Γ.lookup x with
      | some (.ADTType a []) => decide (T = trT D (.ADTType a []))
      | _ => false) then some [] else none
  | n + 1, .Apply (.DtSel s dd i j) t => match pathOf D Γ n t, dataOfSort D s dd with
    | some gs, some d => match d.ctors[i]? with
      | some (_, fs) => match fs[j]? with
        | some (_, A) => if isData A then some (gs ++ [.Apply (.DtTester s dd i) t]) else none
        | none => none
      | none => none
    | _, _ => none
  | _ + 1, _ => none

/-- The kind of the predicate `e` of a refinement of an integer `y`: `some true` for integers,
`some false` for booleans, of the comparisons, negations and literals of `peval`. -/
def pIntKind (y : Id) : Expr → Option Bool
  | .IntegerLiteral _ => some true
  | .BooleanLiteral _ => some false
  | .Variable x => if x = y then some true else none
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    if pIntKind y a = some true ∧ pIntKind y b = some true then some false else none
  | .Not a => if pIntKind y a = some false then some false else none
  | .Plus a b | .Minus a b | .Times a b =>
    if pIntKind y a = some true ∧ pIntKind y b = some true then some true else none
  | .Equals a b =>
    if pIntKind y a = some true ∧ pIntKind y b = some true then some false else none
  | .Implies a b =>
    if pIntKind y a = some false ∧ pIntKind y b = some false then some false else none
  | _ => none

/-- The conjunction of `gs`. -/
def andAll : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | g :: gs => .and g (andAll gs)

/-- The refinement of the field `j` of the constructor `i` of `t` as a clause: under the testers of
the path to `t` and of the constructor, the predicate of the refinement holds of the selector. -/
def fieldRefClause (D : List Data) (S : List Sig) (T : List Id) (Γ : List (Id × Ty))
    (R : List Refinement) : SmtTerm → Option SmtTerm
  | .Apply (.DtSel s dd i j) t => match pathOf D Γ 32 t, dataOfSort D s dd with
    | some gs, some d => match d.ctors[i]? with
      | some (c, fs) => match fs[j]? with
        | some (f, .IntegerType) => match R.find? (fun r => r.1 == c && r.2.1 == f) with
          | some (_, _, y, p) =>
            let φ := SmtTerm.imp (andAll (gs ++ [.Apply (.DtTester s dd i) t]))
              (trP [(y, .Apply (.DtSel s dd i j) t)] p)
            if pIntKind y p = some false ∧ __smtx_typeof φ = .Bool then some φ else none
          | none => none
        | some (f, .ADTType a []) => match R.find? (fun r => r.1 == c && r.2.1 == f) with
          | some (_, _, y, .FunctionInvocation g [] [.Variable y']) =>
            match S.find? (fun sg => sg.name == g) with
            | some sg => match sg.params.map Prod.snd, sg.ret with
              | [.ADTType a' []], .BooleanType =>
                let φ := SmtTerm.imp (andAll (gs ++ [.Apply (.DtTester s dd i) t]))
                  (.Apply (.UConst (nm sg.name) (sg.toDef D).ty) (.Apply (.DtSel s dd i j) t))
                if y' = y ∧ g ∈ T ∧ a' = a ∧ __smtx_typeof φ = .Bool then some φ else none
              | _, _ => none
            | none => none
          | _ => none
        | _ => none
      | none => none
    | _, _ => none
  | _ => none

/-- The refinements of the fields that the selectors of `ts` select, of the terms of `pathOf`. -/
def fieldRefClauses (D : List Data) (S : List Sig) (T : List Id) (Γ : List (Id × Ty))
    (R : List Refinement) (ts : List SmtTerm) : List SmtTerm :=
  (ts.flatMap selTerms).eraseDups.filterMap (fieldRefClause D S T Γ R)

/-- The refinements of the fields of the terms of the base clauses and the facts that are
selectors of the variables of the query (`fieldRefClauses`), where they are of their types, with
the constructors of the testers that they add (`exhaustClauses`). -/
def fieldClauses (r : TermSteps) (R : List Refinement) (typed : Bool) : List SmtTerm :=
  if typed && !R.isEmpty then
    let F := fieldRefClauses (dataOf r) (sigsR r) (totalFns (dataOf r) (funEqs r)) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      R ((r.base ++ r.facts).map __eo_to_smt)
    F ++ exhaustClauses (dataOf r) F
  else []

/-- The clauses of the instances that are clauses of the steps, or that `covered` accepts, with
the definitions of their local symbols in place: the definition of the result of a typing then
states it of the term that is typed. -/
def substClauses (r : TermSteps) (covered : Term → Bool) : List SmtTerm :=
  let ctx := Std.HashSet.ofList (extend r.base r.fresh)
  ((substituted r).filter fun q => ctx.contains q.1 || covered q.1).map (·.2)

/-- The refinements `Ra` of the results of the calls that the definitions of the steps name, each
under a guard of a guarded definition of the steps under which evaluation goes through the call
(`Paths.refinedA`): what the typing of a variable of function values says of its applications. -/
def refClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ra : List AppRef) : List SmtTerm :=
  if Ra.isEmpty then [] else
  let p := pathsOf r
  let J := guardedCalls r
  let gs := (r.fresh.filterMap fun st => match st with
    | .defineGuarded _ g _ => some (__eo_to_smt g)
    | _ => none).eraseDups
  (Ra.flatMap fun e => p.defs.flatMap fun d =>
    if (match smtHead d.2 with
        | .UConst f _ => decide (f = nm e.g)
        | _ => false) then
      gs.map fun g =>
        let ss := selTermsA e.sels (e.xs.zip (smtArgs d.2))
        let φ := trP ((ss ++ e.xs.zip (smtArgs d.2)) ++ (e.y, d.2) :: outerTerms D Γ e.os) e.p
        SmtTerm.imp g (match e.d with
          | some q =>
            SmtTerm.or (.not (trP ((ss ++ e.xs.zip (smtArgs d.2)) ++ outerTerms D Γ e.os) q)) φ
          | none => φ)
    else []).filter (p.refinedA D S Γ J Ra)

/-- The definitions of the guarded steps of `fresh` whose guard is `g`, `(=> g (= c u))`, as
bindings. -/
def guardedBindings (fresh : List Step) (g : Term) :
    List (native_String × SmtType × SmtTerm) :=
  fresh.filterMap fun st => match st with
    | .defineGuarded c g' u => if g' == g then defBinding (Extend.mkEq c u) else none
    | _ => none

/-- `t` with the definitions `σ` put in place `n` times: in what they put too. -/
def substN (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => substN σ n (substSmt σ t)

/-- `t` has no binder, nor has it once the definitions `σ` are put in place up to `n` times. -/
def substNB (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → Bool
  | 0, t => noBinder t
  | n + 1, t => noBinder t && substNB σ n (substSmt σ t)

/-- The definitions of the steps of `fresh` without a guard, `(= c u)`, as bindings. -/
def plainBindings (fresh : List Step) : List (native_String × SmtType × SmtTerm) :=
  fresh.filterMap fun st => match st with
    | .define c u => defBinding (Extend.mkEq c u)
    | _ => none

/-- The Boolean constant `res` is the typing of the result of an application of a variable of
function values: a step defines it under a guard `tb`, and with the definitions that `tb` guards
and those without a guard in place, it is a refinement `(=> δ φ)` of `refs` of that application
under `tb`, which is stated `(=> tb (or (not δ) φ))`, or `(=> tb φ)` where it has no domain. -/
def typedApp (fresh : List Step) (refs : List SmtTerm) (res : SmtTerm) : Bool :=
  fresh.any fun st => match st with
    | .defineGuarded c tb _ =>
      decide (__eo_to_smt c = res) && decide (__smtx_typeof res = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt tb) = .Bool) &&
      (let σ := guardedBindings fresh tb ++ plainBindings fresh
       substNB σ (σ.length + 1) res &&
       refs.any fun ψ => match ψ with
         | .imp g (.or (.not δ) φ) =>
           decide (g = __eo_to_smt tb) && substNB σ (σ.length + 1) (.imp δ φ) &&
             decide (substN σ (σ.length + 1) res = substN σ (σ.length + 1) (.imp δ φ))
         | .imp g φ =>
           decide (g = __eo_to_smt tb) && substNB σ (σ.length + 1) φ &&
             decide (substN σ (σ.length + 1) res = substN σ (σ.length + 1) φ)
         | _ => false)
    | _ => false

/-- The term is the typing of a variable of function values as Inox defines it: the conjunction,
along the definitions `defs` of its constants, of the typings of the results of the applications
of the variable (`typedApp`), each under the literal of its application, down to a constant that
the literals `K` of the base make true. -/
def typedChain (fresh : List Step) (defs : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool))
    (refs : List SmtTerm) : Nat → SmtTerm → Bool
  | 0, _ => false
  | n + 1, t => match t with
    | .and x y => typedChain fresh defs K refs n x && typedChain fresh defs K refs n y
    | .imp a c => decide (__smtx_typeof a = .Bool) &&
      (typedApp fresh refs c || typedChain fresh defs K refs n c)
    | .Boolean true => true
    | c => decide (known K c = some true) || typedApp fresh refs c ||
      defs.any fun d => decide (d.1 = c) && typedChain fresh defs K refs n d.2

/-- The fact `t` is the typing `(=> s tp)` of a variable of function values, whose definition
under `s` is what `typedChain` accepts. -/
def typedFn (fresh : List Step) (defs : List (SmtTerm × SmtTerm)) (K : List (SmtTerm × Bool))
    (refs : List SmtTerm) : Term → Bool
  | .Apply (.Apply (.UOp .imp) s) tp =>
    decide (__smtx_typeof (__eo_to_smt s) = .Bool) &&
    decide (__smtx_typeof (__eo_to_smt tp) = .Bool) &&
    fresh.any fun st => match st with
      | .defineGuarded c g rhs => c == tp && g == s &&
        typedChain fresh defs K refs (defs.length + 2) (__eo_to_smt rhs)
      | _ => false
  | _ => false

/-- `t` is `(=> g φ)`, and `(=> g φ')` follows from the clauses `C` under the literals `K`, where
`φ'` is `φ` with the definitions of the steps that `g` guards in place (`guardedBindings`), as
often as there are such definitions: as the root of the template of a query `(not inst)`, where
`inst` is the instance of a quantifier at its counterexample, and the query states that instance
with the local symbols of the instance, all defined under the same guard, in place. -/
def guardedSubst (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool)) :
    Term → Bool
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let σ := guardedBindings fresh g
    !σ.isEmpty && decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt φ) = .Bool) &&
      substNB σ (σ.length + 1) (__eo_to_smt φ) &&
      entailedBy [] C K (.imp (__eo_to_smt g) (substN σ (σ.length + 1) (__eo_to_smt φ)))
  | _ => false

/-- The definitions of the steps of `fresh` without a guard of the symbols that are not Booleans:
the local symbols that name the values of the bodies of the instances. -/
def valueBindings (fresh : List Step) : List (native_String × SmtType × SmtTerm) :=
  (plainBindings fresh).filter fun e => decide (e.2.1 ≠ SmtType.Bool)

/-- `t` follows from the clauses `C` under the literals `K` once the definitions of
`valueBindings` are in place, in what they put too: a fact may state the value of an
application as the local symbol of the body of its instance, where a clause states it as the
body. -/
def plainSubst (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool)) (t : Term) :
    Bool :=
  let σ := valueBindings fresh
  !σ.isEmpty && decide (substN σ 4 (__eo_to_smt t) ≠ __eo_to_smt t) &&
    substNB σ 4 (__eo_to_smt t) && entailedBy [] C K (substN σ 4 (__eo_to_smt t))

/-- The clauses of the steps with the definitions of `valueBindings` in place, where that changes
them: a clause may define a Boolean from a local symbol of a value, which the reduction decides
once the value is in its place. -/
def valueClauses (r : TermSteps) : List SmtTerm :=
  let σ := valueBindings r.fresh
  if σ.isEmpty then []
  else (extend r.base r.fresh).filterMap fun c =>
    if (decide (substN σ 4 (__eo_to_smt c) ≠ __eo_to_smt c) && substNB σ 4 (__eo_to_smt c)) = true
    then some (substN σ 4 (__eo_to_smt c)) else none

/-- The fact `t` holds where the calls that evaluation goes through have values: as
`reachedCovered0` decides, or since it follows from the clauses of the steps, what the steps
make true (`guardedTrue`), that a term of a datatype is one of its constructors (`exhaustClauses`),
the refinements of the fields of the variables of the query of their types (`fieldClauses`)
and the facts and the instances of the counterexamples (`cxInst`) that `reachedCovered0R`
accepts, or, for an implication, from them with the definitions that its premise guards in place
(`guardedSubst`). -/
def reachedCoveredT (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) (X : List SmtTerm := []) : Term → Bool :=
  let covered := reachedCovered0T r R Rr typed Ra Ls Lc
  let C := (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter covered).map __eo_to_smt ++
    guardedTrue r ++ exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
    lamClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ls ++
    closFailClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc wit
      (r.facts.map __eo_to_smt) ++
    closHoldClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    closCallClauses r (dataOf r) Lc ++
    ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
    valueClauses r ++
    witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) wit ++
    (substClauses r covered ++ (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra ++
      (fieldClauses r R typed ++ (X ++ reflClauses r Lc))))
  fun t => covered t || (entailedBy [] C r.baseLits (__eo_to_smt t) ||
    (guardedSubst r.fresh C r.baseLits t ||
      (typedFn r.fresh (pathsOf r).defs r.baseLits
        (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra) t ||
        plainSubst r.fresh C r.baseLits t)))

/-- `reachedCoveredT` where the variables of the query may not be of their types. -/
def reachedCoveredX (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) :
    Term → Bool :=
  reachedCoveredT r R Rr false []

/-- `reachedCoveredX` without refinements of results. -/
def reachedCoveredR (r : TermSteps) (R : List Refinement) : Term → Bool :=
  reachedCoveredX r R []

/-- `reachedCoveredR` in the program without refinements. -/
def reachedCovered (r : TermSteps) : Term → Bool := reachedCoveredR r []

/-- No fresh symbol is a function of `S` or a variable of `Γ`. -/
def apart (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) : Bool :=
  r.fresh.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, T) =>
      (S.all fun g => !decide (nm g.name = s ∧ (g.toDef D).ty = T)) &&
        Γ.all fun p => !decide (nm p.1 = s ∧ trT D p.2 = T)
    | none => true

/-- The certificate uses no predicate (`plainCheck`), or the program has no refinements `R`, over
which the quantifiers of the predicates would range. -/
def propsOk (r : TermSteps) (R : List Refinement) : Bool := plainCheck r || R.isEmpty

theorem propsOk_spec {r : TermSteps} {R : List Refinement} (h : propsOk r R = true) :
    plainCheck r = false → R = [] := by
  intro hp
  simpa [propsOk, hp] using h

/-- The check: the fresh symbols are apart from the program and the query, the certificate uses
no predicate where the program has refinements (`propsOk`), and every fact is covered where the
calls that evaluation goes through have values, in the program with the refinements `R`, where
the results of the free functions have the refinements `Rr`. -/
def reachedCheckU (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) : Bool :=
  apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    propsOk r R && r.facts.all (reachedCoveredT r R Rr typed Ra Ls Lc wit)

/-! ### The check, computed once

`reachedCoveredT r …` is a function of the fact, and what it reads from the certificate alone (the
paths, the guarded calls, the clauses of the instances that hold, the clauses that the entailment
starts from) is compiled as part of that function: it is computed again for each fact. `Cover0` and
`CoverT` hold these, computed once, and `reachedCheckU` is compiled as `reachedCheckUOnce`, which
is the same check (`reachedCheckU_eq_once`). -/

/-- What `reachedCovered0T` reads from the certificate alone. -/
structure Cover0 where
  /-- the certificate without its defining equations -/
  r0 : TermSteps
  /-- the clauses of its instances that hold (`TermSteps.instanceFacts`) -/
  inst0 : Std.HashSet Term
  /-- the recognizers of a fact as it is -/
  ok : SmtTerm → Bool
  /-- the clauses of the instances that they accept -/
  inst : Std.HashSet Term
  /-- the instances of the quantifiers of the query -/
  instQ : Term → Bool
  /-- the clauses of the instances that are such instances -/
  instE : Std.HashSet Term

/-- `reachedCovered0T`, given what it reads from the certificate. -/
def Cover0.covers (c : Cover0) (t : Term) : Bool :=
  (unfoldB c.r0.equations t || c.inst0.contains t || c.r0.verified t) || c.ok (__eo_to_smt t) ||
    c.inst.contains t || c.instQ t || c.instE.contains t

/-- What `reachedCovered0T r R Rr typed Ra Ls` reads from the certificate. -/
def cover0T (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := []) : Cover0 :=
  let p := pathsOf r
  let D := dataOf r
  let J := guardedCallsL r D Lc
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qs := queryEv r
  let pq := propQuery r
  let ok := fun φ => guardedEq (funEqs r) J φ || p.assumed D S J φ ||
    p.assumedQuery D S Γ qs R.isEmpty φ || p.refined D S J Rr φ || p.refinedA D S Γ J Ra φ ||
    p.lamEq D Γ J Ls φ || R.isEmpty && p.bodyInst D S J φ || p.lamClos J Lc φ ||
    p.unreach D S J φ || R.isEmpty && predEq D S Γ r.equations pq r.fresh φ ||
    R.isEmpty && p.bodyInst2 D S J φ
  let sub := (substituted r).filter fun q => ok q.2
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  { r0 := { r with equations := [] }
    inst0 := Std.HashSet.ofList ({ r with equations := [] } : TermSteps).instanceFacts
    ok
    inst := Std.HashSet.ofList (sub.map Prod.fst)
    instQ := p.instQuery D S Γ qs Qs R typed
    instE := Std.HashSet.ofList (((substitutedE r ++ foldedE r).filter fun q =>
      decide (__eo_to_smt q.2.2 = q.2.1) && p.instQuery D S Γ qs Qs R typed q.2.2).map (·.1)) }

theorem reachedCovered0T_eq_cover (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls Lc : List Equation) :
    reachedCovered0T r R Rr typed Ra Ls Lc = (cover0T r R Rr typed Ra Ls Lc).covers := rfl

/-- `guardedSubst`, given what the entailment computes from the clauses alone. -/
def guardedSubstC (fresh : List Step) (e : EntailCache) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) φ =>
    let σ := guardedBindings fresh g
    !σ.isEmpty && decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt φ) = .Bool) &&
      substNB σ (σ.length + 1) (__eo_to_smt φ) &&
      e.entailedBy (.imp (__eo_to_smt g) (substN σ (σ.length + 1) (__eo_to_smt φ)))
  | _ => false

omit [FunTyping] [FunCodes] in
theorem guardedSubstC_eq (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (t : Term) :
    guardedSubstC fresh (entailCache [] C K) t = guardedSubst fresh C K t := by
  unfold guardedSubstC guardedSubst
  split
  · simp only [entailCache_entailedBy]
  · rfl

/-- `plainSubst`, given what the entailment computes from the clauses alone. -/
def plainSubstC (fresh : List Step) (e : EntailCache) (t : Term) : Bool :=
  let σ := valueBindings fresh
  !σ.isEmpty && decide (substN σ 4 (__eo_to_smt t) ≠ __eo_to_smt t) &&
    substNB σ 4 (__eo_to_smt t) && e.entailedBy (substN σ 4 (__eo_to_smt t))

omit [FunTyping] [FunCodes] in
theorem plainSubstC_eq (fresh : List Step) (C : List SmtTerm) (K : List (SmtTerm × Bool))
    (t : Term) :
    plainSubstC fresh (entailCache [] C K) t = plainSubst fresh C K t := by
  simp only [plainSubstC, plainSubst, entailCache_entailedBy]

/-- What `reachedCoveredT` reads from the certificate alone. -/
structure CoverT where
  c0 : Cover0
  /-- what the entailment computes from the clauses that it starts from and the literals that
  the base clauses make known -/
  e : EntailCache
  /-- the literals that the base clauses make known -/
  K : List (SmtTerm × Bool)
  /-- the definitions of the constants -/
  defs : List (SmtTerm × SmtTerm)
  /-- the refinements of the applications of the variables of function values -/
  refs : List SmtTerm

/-- `reachedCoveredT`, given what it reads from the certificate. -/
def CoverT.covers (c : CoverT) (t : Term) : Bool :=
  c.c0.covers t || (c.e.entailedBy (__eo_to_smt t) ||
    (guardedSubstC c.c0.r0.fresh c.e t || (typedFn c.c0.r0.fresh c.defs c.K c.refs t ||
      plainSubstC c.c0.r0.fresh c.e t)))

/-- What `reachedCoveredT r R Rr typed Ra Ls` reads from the certificate. -/
def coverT (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) (X : List SmtTerm := []) : CoverT :=
  let c0 := cover0T r R Rr typed Ra Ls Lc
  { c0
    e := entailCache []
      ((extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter c0.covers).map __eo_to_smt ++
      guardedTrue r ++ exhaustClauses (dataOf r) ((r.base ++ r.facts).map __eo_to_smt) ++
      lamClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ls ++
      closFailClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      closValClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      lamEqClauses (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc wit
      (r.facts.map __eo_to_smt) ++
      closHoldClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      closCallClauses r (dataOf r) Lc ++
      ordClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Lc ++
      valueClauses r ++
      witClausesV r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) wit ++
      (substClauses r c0.covers ++
        (refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra ++
          (fieldClauses r R typed ++ (X ++ reflClauses r Lc))))) r.baseLits
    K := r.baseLits
    defs := (pathsOf r).defs
    refs := refClauses r (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Ra }

omit [FunTyping] [FunCodes] in
theorem reachedCoveredT_eq_cover (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls Lc : List Equation) (wit : Bool) (X : List SmtTerm := []) :
    reachedCoveredT r R Rr typed Ra Ls Lc wit X = (coverT r R Rr typed Ra Ls Lc wit X).covers := by
  funext t
  simp only [CoverT.covers, coverT, entailCache_entailedBy, guardedSubstC_eq, plainSubstC_eq]
  rfl

/-- `reachedCheckU`, reading the certificate once. -/
def reachedCheckUOnce (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := [])
    (wit : Bool := false) : Bool :=
  apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    propsOk r R && (let c := coverT r R Rr typed Ra Ls Lc wit
     r.facts.all fun t => c.covers t)

omit [FunTyping] [FunCodes] in
@[csimp] theorem reachedCheckU_eq_once : @reachedCheckU = @reachedCheckUOnce := by
  funext r R Rr typed Ra Ls Lc wit
  simp only [reachedCheckU, reachedCheckUOnce, reachedCoveredT_eq_cover]

/-- `reachedCheckU` where the variables of the query may not be of their types. -/
def reachedCheckX (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) : Bool :=
  reachedCheckU r R Rr false []

/-- `reachedCheckU` where the variables of the query are of their types in the program, which
takes the instances of the quantifiers that the query assumes at its variables. -/
def reachedCheckT (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) : Bool :=
  reachedCheckU r R Rr true []

/-- `reachedCheckX` without refinements of results. -/
def reachedCheckR (r : TermSteps) (R : List Refinement) : Bool := reachedCheckX r R []

/-- `reachedCheckR` in the program without refinements. -/
def reachedCheck (r : TermSteps) : Bool := reachedCheckR r []

/-- `reachedCheck`, given what it reads from the certificate: a program that also reports on the
facts computes it once. -/
def reachedCheckWith (r : TermSteps) (c : CoverT) : Bool :=
  apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r && r.facts.all fun t => c.covers t

theorem reachedCheck_eq_with (r : TermSteps) :
    reachedCheck r = reachedCheckWith r (coverT r [] [] false []) := by
  simp only [reachedCheck, reachedCheckR, reachedCheckX, reachedCheckU_eq_once, reachedCheckUOnce,
    reachedCheckWith, propsOk, List.isEmpty_nil, Bool.or_true, Bool.and_true]

/-! ## Applications and substitutions -/

theorem smtHead_spine : ∀ (us : List SmtTerm) (f : SmtTerm), smtHead (spine f us) = smtHead f
  | [], _ => rfl
  | a :: as, f => by rw [spine, smtHead_spine as]; rfl

theorem smtArgs_spine : ∀ (us : List SmtTerm) (f : SmtTerm),
    smtArgs (spine f us) = smtArgs f ++ us
  | [], f => by simp [spine]
  | a :: as, f => by rw [spine, smtArgs_spine as]; simp [smtArgs]

theorem substSmt_spine (σ : List (native_String × SmtType × SmtTerm)) :
    ∀ (us : List SmtTerm) (f : SmtTerm),
      substSmt σ (spine f us) = spine (substSmt σ f) (us.map (substSmt σ))
  | [], _ => rfl
  | a :: as, f => by
    simp only [spine, List.map_cons]
    rw [substSmt_spine σ as]
    rfl

theorem mem_bindParams : ∀ {ps : List (native_String × SmtType)} {us : List SmtTerm}
    {e : native_String × SmtType × SmtTerm}, e ∈ bindParams ps us → (e.1, e.2.1) ∈ ps
  | [], _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, h => by simp [bindParams] at h
  | _ :: _, _ :: _, e, h => by
    simp only [bindParams, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact .head _
    · exact .tail _ (mem_bindParams h)

/-! ## The literals of definitions -/

theorem kSound_closeK {M : SmtModel} {defs : List (SmtTerm × SmtTerm)}
    (hd : ∀ d ∈ defs, __smtx_model_eval M d.1 = SmtValue.Boolean true →
      __smtx_model_eval M d.2 = SmtValue.Boolean true) :
    ∀ (n : Nat) {K : List (SmtTerm × Bool)}, KSound M K → KSound M (closeK defs n K)
  | 0, _, hK => hK
  | n + 1, K, hK => by
    refine kSound_append hK (kSound_closeK hd n fun q hq => ?_)
    simp only [List.mem_flatMap] at hq
    obtain ⟨p, hp, hq⟩ := hq
    split at hq
    · next hp2 =>
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hq
      obtain ⟨d, ⟨hdm, hd1⟩, hq⟩ := hq
      have h1 := hK p hp
      rw [hp2, ← hd1] at h1
      exact lits_sound _ true (hd d hdm h1) q hq
    · simp at hq

theorem ctorFields_lt : ∀ (d : SmtDatatype) (i : Nat), ctorFields d i ≠ none → i < ctorCount d
  | .null, _, h => absurd rfl h
  | .sum _ _, 0, _ => by simp [ctorCount]
  | .sum _ d, i + 1, h => by
    have := ctorFields_lt d i h
    simp only [ctorCount]; omega

/-- The constructor of a value of a datatype is one of its constructors. -/
theorem head_of_typeof {s : native_String} {dd : SmtDatatypeDecl} {v : SmtValue}
    (hv : __smtx_typeof_value v = .Datatype s dd) :
    ∃ i, __smtx_apply_head_value v = .DtCons s dd i ∧
      i < ctorCount (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) := by
  obtain ⟨s', dd', i, as, Vs, hw, hc, _⟩ := spine_of_typeof (s0 := s) (dd0 := dd) v [] hv
  simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
  cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd') dd') i with
  | none =>
    rw [hcf] at hc
    exact absurd hc.symm (chainT_ne (by simp) Vs)
  | some Fs =>
    rw [hcf] at hc
    obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
    refine ⟨i, by rw [hw, head_applyVs]; rfl, ?_⟩
    exact ctorFields_lt _ i (by rw [hcf]; simp)

theorem kSound_testerUnits (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (testerUnits K) := by
  intro q hq
  obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  · next s dd i0 x =>
    split at hq
    · next hx =>
      split at hq
      · next j hj =>
        cases hq
        have hv := (hty.1 M x hwf (by rw [hx]; simp)).1
        rw [hx] at hv
        obtain ⟨i, hi, hlt⟩ := head_of_typeof hv
        have ht : ∀ k, __smtx_model_eval M (.Apply (.DtTester s dd k) x) =
            .Boolean (decide (i = k)) := by
          intro k
          simp only [__smtx_model_eval, __smtx_model_eval_dt_tester, hi, native_veq,
            SmtValue.DtCons.injEq, true_and]
        have hmem : i ∈ [j] := by
          rw [← hj, List.mem_filter]
          refine ⟨List.mem_range.mpr hlt, ?_⟩
          simp only [Bool.not_eq_true']
          cases hc : decide ((SmtTerm.Apply (.DtTester s dd i) x, false) ∈ K)
          · simpa using hc
          · have := hK _ (of_decide_eq_true hc)
            rw [ht] at this
            simp at this
        simp only [List.mem_singleton] at hmem
        subst hmem
        simp [ht]
      · cases hq
    · cases hq
  · cases hq

theorem kSound_under (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) : KSound M (K ++ testerUnits K) :=
  kSound_append hK (kSound_testerUnits hty hwf hK)

end Inox.Bridge
