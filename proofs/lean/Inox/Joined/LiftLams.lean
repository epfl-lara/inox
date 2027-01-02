/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Names
public import Inox.Joined.LamSteps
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
# The lambdas that the steps of a certificate define as calls

A lambda that the body of a function or of another lambda creates is the call of a function of what
it captures (`Inox.liftLambdas`), at the arguments of an instance of the body: a step defines the
constant of the query that names the lambda as that call (`Inox.liftDefined`). `liftLams` are these
lambdas, with the equations of their applications.

A lambda whose body returns a lambda, or passes one, has the call of the function of the inner one
in its equation: `nestedLams` matches these functions with the lambdas of the bodies of the lambdas
of the input. They are only candidates, which the check of the link checks.
-/

namespace Inox.Joined

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Lowered Inox.Semantics

/-- The variables of the input that the lambda that `c` names captures, with those of the query. -/
def lamCaps (L : Link) (c : Id) : List (Id × Id) := (L.la.lookup c).getD []

/-- A variable that a lambda of the body of a function captures: `src` is the variable of the
input, `id` that of the lowered body, `ty` its type in the query and `tm` its value in the
instance. -/
structure LiftCap where
  src : Id
  id : Id
  ty : Ty
  tm : SmtTerm

/-- A lambda that an instance of the body of a function creates: the call of the function `sig` at
the terms of `caps`, whose applications `eq` states of the variables of `caps`. The steps of the
certificate define the constants of these terms by `defs`. The query creates it where the conditions
`place` hold, of the variables of `caps`; `places` are the conditions of the places that define it. -/
structure LiftLam where
  sig : Sig
  caps : List LiftCap
  eq : Equation
  defs : List (SmtTerm × SmtTerm) := []
  place : List SmtTerm := []
  places : List (List SmtTerm) := []

/-- The captured variables, those of the input with those of the lowered body. -/
def LiftLam.vars (l : LiftLam) : List (Id × Id) := l.caps.map fun p => (p.src, p.id)

/-- The constant of the `i`-th variable that a lambda of the body of a function captures, of the
sort `T`: the declared constants of a certificate have smaller numbers. -/
def capConst (i : Nat) (T : Term) : Term := .UConst (1000000000 + i) T

/-- The definitions of `ds` of the constants of the term `u`, and of those of the definitions, to the
depth `n`, where `tups` names the datatypes of the tuples. -/
def defsIn (tups : List native_String) (ds : List (SmtTerm × SmtTerm)) :
    Nat → SmtTerm → List (SmtTerm × SmtTerm)
  | 0, _ => []
  | n + 1, u => (fvE (Inox.Bridge.backG tups {} [] u)).eraseDups.flatMap fun z =>
    match ds.find? fun d => match d.1 with
      | .UConst k _ => k == nm z
      | _ => false with
    | some d => d :: defsIn tups ds n d.2
    | none => []

/-- The definitions of `r` of the constants of the term `u`, as `defsIn` gives them, where only these are translated. -/
def liftDefs (tups : List native_String) (ds : List (native_String × Term × Term)) (u : SmtTerm) :
    List (SmtTerm × SmtTerm) := go 1000 u
where
  go : Nat → SmtTerm → List (SmtTerm × SmtTerm)
  | 0, _ => []
  | n + 1, u => (fvE (Inox.Bridge.backG tups {} [] u)).eraseDups.flatMap fun z =>
    match ds.lookup (nm z) with
    | some (k, rhs) =>
      let rhs := __eo_to_smt rhs
      (__eo_to_smt k, rhs) :: go n rhs
    | none => []

/-- The constants that the steps of `r` define, with their names and definitions. -/
def namedDefs (r : TermSteps) : List (native_String × Term × Term) :=
  r.fresh.filterMap fun
    | .define k rhs => (asConst (__eo_to_smt k)).map fun c => (c.1, k, rhs)
    | _ => none

/-- The arguments of an application of a constant to any terms. -/
def liftArgs : Term → Option (List Term)
  | .Apply f a => (liftArgs f).map (· ++ [a])
  | .UConst _ _ => some []
  | _ => none

/-- Whether `t` applies the constant `f` to `n` terms. -/
def appliesB (f : native_String) : Nat → Term → Bool
  | n + 1, .Apply g _ => appliesB f n g
  | 0, c@(.UConst _ _) => headOf (__eo_to_smt c) == some f
  | _, _ => false

/-- The calls of `f` with `n` arguments in `t`. -/
def liftCallsIn (f : native_String) (n : Nat) : Term → List Term
  | t@(.Apply g a) => (if appliesB f n t then [t] else []) ++ liftCallsIn f n g ++ liftCallsIn f n a
  | _ => []

/-- The constants of what the lambda `c` captures and the equation of its applications that reads
them, from the function that lifts it (`TermSteps.lifts`). -/
def liftedEq (r : TermSteps) (c : Term) : Option (List Term × Equation) := do
  let d ← r.lifts.find? fun d => match d.term with
    | .Apply (.Apply (.UOp .eq) _) v => v == c
    | _ => false
  let e ← r.lifts.find? fun e => e.args.head? == some c
  some (d.args, e)

/-- The conjuncts of `t`. -/
def conjTerms : Term → List Term
  | .Apply (.Apply (.UOp .and) a) b => conjTerms a ++ conjTerms b
  | .Boolean true => []
  | t => [t]

/-- The conjuncts of `t`, and those of what the steps of `r` define the constants among them as, to the
depth `n`. -/
def defConjuncts (r : TermSteps) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, t => (conjTerms t).flatMap fun c => c :: match r.fresh.findSome? fun
      | .define k rhs => if k == c then some rhs else none
      | _ => none with
    | some d => defConjuncts r n d
    | none => []

/-- The conditions of the places where the certificate has the lambda that the constant `c` names: the
conjuncts of what the facts about its applications assume. -/
def placeConds (r : TermSteps) (c : Term) : List (List Term) :=
  let applies (t : Term) : Bool := match callArgs t with
    | some (a :: _) => a == c
    | _ => false
  (r.facts.filterMap fun
    | .Apply (.Apply (.UOp .imp) b) t =>
      if applies t || (match t with
        | .Apply (.UOp .not) x => applies x
        | .Apply (.Apply (.UOp .eq) x) y => applies x || applies y
        | _ => false) then some (defConjuncts r 10 b).eraseDups else none
    | _ => none).eraseDups

/-- The lambdas of the certificate that a step defines as the call of a function of the signatures
`S`, with the constants `capConst` in the place of what they capture: in the body of the lambda that
the function lifts, and otherwise in the place of the terms of the captures in the equation of the
lambda, which may have them also where the body doesn't read the captures. The bodies read the
variables of the query as variables (`lamEqs`): one may name another lambda. -/
def liftLams (r : TermSteps) (S : List Sig) (L : Link) : List LiftLam :=
  let ds := namedDefs r
  let tups := ((dataOf r).filter (·.tuple)).map fun d => nm d.name
  let vars := (varsOf r.tuples (fnVars r.tuples r.fns) S r.query).map Prod.fst
  -- the equations for any values of what the lambdas capture, at the values that they capture
  let insts := r.lambdas.filterMap fun e => do
    let c ← e.args.head?
    let (xs, b) ← liftedEq r c
    let us ← callArgs (← r.fresh.findSome? fun | .define k rhs => if k == c then some rhs else none | _ => none)
    some { b with term := replaceAll (xs.zip us) b.term }
  (r.lambdas.flatMap fun e => Option.getD (dflt := []) do
    let c ← e.args.head?
    let rhs ← r.fresh.findSome? fun
      | .define k rhs => if k == c then some rhs else none
      | _ => none
    let us ← callArgs rhs
    let f ← headOf (__eo_to_smt rhs)
    let s ← S.find? fun s => nm s.name == f
    let ks := us.zipIdx.map fun (u, i) => capConst i (__eo_typeof u)
    let ids ← ks.mapM fun k => (asConst (__eo_to_smt k)).map (idOf ·.1)
    let lift (e : Equation) (ts : List Term) : LiftLam := {
      sig := s
      caps := ((lamCaps L s.name).zip (ids.zip (s.params.zip us))).map
        fun (p, x, q, u) => ⟨p.1, x, q.2, __eo_to_smt u⟩
      eq := { e with
        term := replaceAll (ts.zip ks) e.term
        source := e.source.map (replaceAll (ts.zip ks))
        locals := ids ++ vars }
      defs := (us.flatMap fun u => liftDefs tups ds (__eo_to_smt u)).dedup
      places := ((placeConds r c).map fun ts =>
        ts.map fun t => __eo_to_smt (replaceAll (us.zip ks) t)).filter (!·.isEmpty) }
    let l := lift e us
    some (match liftedEq r c with
      | some (xs, b) =>
        let l' := lift b xs
        if l'.eq.term == l.eq.term then [l] else [l', l]
      | none => [l])) ++
  -- also those that the body of another lambda has as such calls, and that no constant names
  (r.lifts.flatMap fun d => Option.getD (dflt := []) do
    let (call, v) ← match d.term with
      | .Apply (.Apply (.UOp .eq) call) v => some (call, v)
      | _ => none
    let f ← headOf (__eo_to_smt call)
    let e ← r.lifts.find? fun e => e.args.head? == some v
    let s ← S.find? fun s => nm s.name == f
    let calls := ((r.lambdas ++ insts).flatMap fun l => (liftCallsIn f d.args.length l.term).filter fun t =>
      !l.args.any fun a => (constsOf t).contains a).eraseDups.filter fun t =>
        !r.fresh.any fun | .define _ rhs => rhs == t | _ => false
    some (calls.filterMap fun t => do
      let us ← liftArgs t
      let ks := us.zipIdx.map fun (u, i) => capConst i (__eo_typeof u)
      let ids ← ks.mapM fun k => (asConst (__eo_to_smt k)).map (idOf ·.1)
      some {
        sig := s
        caps := ((lamCaps L s.name).zip (ids.zip (s.params.zip us))).map
          fun (p, x, q, u) => ⟨p.1, x, q.2, __eo_to_smt u⟩
        eq := { e with
          term := replaceAll (d.args.zip ks) e.term
          source := e.source.map (replaceAll (d.args.zip ks))
          locals := ids ++ vars }
        defs := (us.flatMap fun u => liftDefs tups ds (__eo_to_smt u)).dedup
        places := [] }))

/-- A function that lifts a lambda of the input, with the lets around the lambda, its parameters and
its body, and the variables that it captures, with their types. -/
abbrev Lifted := Id × List (Id × Expr) × List Param × Expr × List (Id × Ty)

/-- The matches `ms` of lambdas with calls of the functions that lift them, but those of functions
that `known` has, with the types of the captured variables that `vars` gives. -/
def liftedOf (known : List Lifted) (vars : List (Id × Id × Ty))
    (ms : List (Id × List (Id × Expr) × List Param × Expr × List Id)) : List Lifted :=
  ms.foldl (init := []) fun acc (c, ds, ps, b, ys) =>
    if (known ++ acc).any (·.1 == c) then acc
    else match ys.mapM fun y => vars.lookup y with
      | some xs => acc ++ [(c, ds, ps, b, xs)]
      | none => acc

/-- The variables that the lets of `e` that aren't in a lambda bind, `n` deep, with their types in the
context `Γ`, before the variables of `Γ`. -/
def letsCtx (ty : List (Id × Ty) → Expr → Option Ty) : Nat → List (Id × Ty) → Expr → List (Id × Ty)
  | 0, Γ, _ => Γ
  | n + 1, Γ, e =>
    let all (es : List Expr) : List (Id × Ty) := es.foldl (letsCtx ty n) Γ
    match e with
    | .Let y a c =>
      let Γ := letsCtx ty n Γ a
      letsCtx ty n (match ty Γ a with | some T => (y, T) :: Γ | none => Γ) c
    | .Lambda _ _ => Γ
    | .Application f es => all (f :: es)
    | .FunctionInvocation _ _ es | .UninterpretedCall _ _ es | .ADT _ _ es => all es
    | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => letsCtx ty n Γ a
    | e => match operands e with
      | some (_, es) => all es
      | none => Γ

/-- Whether the parameters `xs` of the solver's lambda for an operation, whose body is `c`, are those of the operands
of the operation `t` that mention a variable of `own`. -/
def takesOwn (own xs : List Id) (c t : Expr) : Bool := match opArgs t, opArgs c with
  | some es, some cs => (es.zip cs).all fun (e, c) =>
      own.any (occurs_free · e) == (match c with | .Variable x => xs.contains x | _ => false)
  | _, _ => false

/-- Whether `c'` of the query may be the constructor or the function `c` of the input: the link matches it with no
other. -/
def Link.sameName (L : Link) (c c' : Id) : Bool :=
  (match L.κ.find? (·.2 == c') with | some ((c0, _), _) => c0 == c | none => true) &&
    match L.φ.find? (·.2 == c') with | some (h, _) => L.fn h == c | none => true

/-- The bodies `bs`, and those with the operations that the body `q` of the query applies as lambdas
as such applications (`asAppliedIn`, `appliedOps`): those whose equation in the certificate is that of a function
that `q` calls (`TermSteps.lifts`). `tys` are the types of the variables of the input. The operands are
of the types that they type check at, and not those of the query, which has function values as
integers. `own` are the parameters of the lambda of the body. Where several of these lambdas may stand for an
operation, it is the one that takes the operands that mention these (`takesOwn`). `L` tells which constructors and
functions are the same (`Link.sameName`). -/
def withLifts (R : InputRead) (r : TermSteps) (L : Link) (own : List Id) (tys : List (Id × Ty)) (q : Expr) (bs : List Expr) :
    List Expr :=
  let es := if r.lifts.isEmpty then [] else (calleesIn 1000 q).eraseDups.filterMap fun c => do
    let v ← r.lifts.findSome? fun d => match d.term with
      | .Apply (.Apply (.UOp .eq) u) v => if headOf (__eo_to_smt u) == some (nm c) then some v else none
      | _ => none
    r.lifts.find? fun e => e.args.head? == some v
  if es.isEmpty then bs else
    let found := bs.map fun b =>
      let ty := tcE R.ctors R.sorts (instL (lamGt R b)) []
      let Γ := letsCtx ty 1000 (tys.map fun (x, T) => (x, erase T)) b
      let known (x : Id) : Bool := R.vars.any (·.1 == x)
      -- also what the body binds itself
      let own := own ++ (binders 1000 b).map Prod.fst ++ (Γ.take (Γ.length - tys.length)).map Prod.fst
      let ms := es.map fun e =>
        asAppliedIn L.sameName (fun T a => (ty Γ a).getD T) (sigOf e).params.tail (Inox.Bridge.bodyOf e)
      let ms' := (es.zip ms).map fun (e, m) => fun t =>
        if takesOwn own ((sigOf e).params.tail.map Prod.fst) (Inox.Bridge.bodyOf e) t then m t else none
      let bs' := appliedOps known ms' b
      (bs', (appliedOps known ms b).filter fun b' => !bs'.any (Inox.exprBeq b'))
    bs ++ found.flatMap Prod.fst ++ found.flatMap Prod.snd

/-- The equations of the applications of the lambdas of the certificate, whose bodies read the
variables of the query as variables, and not as calls of functions of no parameters
(`globalsOf`). -/
def lamEqs (r : TermSteps) : List Equation :=
  r.lambdas.map fun e => { e with locals :=
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst }

/-- `lamEqs`, which reads the variables of the query once for all lambdas, with the signatures of
`O`. -/
def lamEqsO (O : StepsOnce) (r : TermSteps) : List Equation :=
  let xs := (varsOf r.tuples (fnVars r.tuples r.fns) O.sigs r.query).map Prod.fst
  r.lambdas.map fun e => { e with locals := xs }

/-- `lamEqs`, which reads the variables of the query once for all lambdas. -/
def lamEqsOnce (r : TermSteps) : List Equation := lamEqsO (stepsOnce r) r

@[csimp] theorem lamEqs_eq_once : @lamEqs = @lamEqsOnce := rfl

/-- The functions that lift the lambdas of the bodies of the lambdas `lams` of the constraints,
which constants of the query name: the calls of the equations of these constants. They capture the
variables of the input, which `L` matches with those of the query, and the parameters of the
lambdas. -/
def queryLifted (R : InputRead) (r : TermSteps) (L : Link) (lams : List (Id × List Param × Expr)) :
    List Lifted :=
  let eqs := lamEqs r
  let given := R.vars.filterMap fun (x, T) => (L.ρ.lookup x).map fun y => (y, x, T)
  lams.foldl (init := []) fun acc (y, ps, b) =>
    match eqs.find? fun e => (sigOf e).params.head?.any (·.1 == y) with
    | some e =>
      let vars := ((sigOf e).params.tail.map Prod.fst).zip
        ((param_ids ps).zip (erase_all (param_types ps))) ++ given
      let q := Inox.Bridge.bodyOf e
      acc ++ liftedOf acc vars ((withLifts R r L (param_ids ps) (vars.map Prod.snd) q
        (b :: simpBodies R (lamBodyStep R (vars.map Prod.snd) false) [] ps b)).flatMap fun b => (pairs 1000 b q).lfs)
    | none => acc

/-- The body `b` of a lambda of the parameters `ps` of the simplified input, or that of the lambda of the input whose
closures the oracle admits (`InputRead.admits`) that the steps of the simplification make it of (`simpBodies`), where
it admits none of the first. -/
def beforeSimps (R : InputRead) (ps : List Param) (b : Expr) : Expr := match R.admits with
  | none => b
  | some A =>
    let A := A.filter fun e => Inox.Lowered.paramsEq 1000 e.1 ps
    if A.any fun e => Inox.Lowered.exprEq 1000 e.2.1 b then b else
      ((A.find? fun e => (simpBodies R (lamBodyStep R ((param_ids ps).zip (erase_all (param_types ps)) ++ R.vars) false)
        [] ps e.2.1).any (Inox.Lowered.exprEq 1000 · b)).map (·.2.1)).getD b

/-- The lambdas `lams` that variables of the query name, followed by those of their bodies that read
no parameter of the lambda around them, `n` deep, with the variables that name them (`named`) in the
equations `eqs` of the applications of the lambda around them (`lamEqs`). A lambda that `lams` has
with other names is
kept with these too. -/
def innerLams (eqs : List Equation) (named : Id → Bool) :
    Nat → List (Id × List Param × Expr) → List (Id × List Param × Expr)
  | 0, lams => lams
  | n + 1, lams =>
    let more := lams.foldl (init := []) fun acc (y, ps, b) =>
      if !Inox.Lowered.hasLam 1000 b then acc else
      eqs.foldl (init := acc) fun acc e =>
        if !(sigOf e).params.head?.any (·.1 == y) then acc else
        (pairs 1000 b (Inox.Bridge.bodyOf e)).lams.foldl (init := acc) fun acc (y', ps', b') =>
          if !named y' || (param_ids ps).any (occurs_free · (.Lambda ps' b')) ||
              (lams ++ acc).any (fun (y0, ps0, b0) => y0 == y' && Inox.Lowered.paramsEq 1000 ps0 ps' &&
                Inox.Lowered.exprEq 1000 b0 b') then acc
          else acc ++ [(y', ps', b')]
    if more.isEmpty then lams else innerLams eqs named n (lams ++ more)

/-- The operands `es` of an operation in the body of a lambda of the parameters `xs` that the solver's lambda for it
takes, `n` of them: those that mention these parameters, each once if there are more than `n`. -/
def ownOperands (xs : List Id) (n : Nat) (es : List Expr) : List Expr :=
  let all := es.filter fun e => xs.any (occurs_free · e)
  if all.length == n then all else all.foldl (init := []) fun acc e =>
    if acc.any (exprEq 1000 e) then acc else acc ++ [e]

/-- The operations of the body `b` of a lambda of the parameters `xs` of the input in the places of the applications of
codes that are constants in the body `q` of its equation: the constant, the function that applies it, the number of
its operands and the operation, to the depth `n`. -/
def opsAt (xs : List Id) : Nat → Expr → Expr → List (Id × Id × Nat × Expr)
  | 0, _, _ => []
  | n + 1, b, q =>
    let kids (e : Expr) : List Expr := match e with
      | .Let _ a b => [a, b]
      | .Application f es => f :: es
      | .FunctionInvocation _ _ es | .ADT _ _ es => es
      | .IsConstructor a _ | .ADTSelector a _ => [a]
      | .IfExpr c a b => [c, a, b]
      | e => match operands e with
        | some (_, es) => es
        | none => []
    let all (bs qs : List Expr) := (bs.zip qs).flatMap fun (b, q) => opsAt xs n b q
    match q, opArgs b with
    | .FunctionInvocation g _ (.FunctionInvocation c _ [] :: es), some bs
    | .FunctionInvocation g _ (.Variable c :: es), some bs =>
      (c, g, es.length, b) :: all (ownOperands xs es.length bs) es
    | _, _ => all (kids b) (kids q)

/-- The lambda that the solver makes of the operation `t` of the body of a lambda of the parameters `xs`, which takes
`n` operands, of the types `Ts`: those of `ownOperands`. Its own parameters are named after `c`. -/
def opLambda (c : Id) (xs : List Id) (n : Nat) (Ts : List Ty) (t : Expr) : Option (List Param × Expr) := do
  let es ← opArgs t
  let own := ownOperands xs n es
  if own.length != n || Ts.length != n then failure
  let zs := own.zipIdx.map fun (e, i) => (e, c ++ "$" ++ toString i)
  -- an operand that stands twice among those of the lambda has two parameters
  let twice := (es.filter fun e => xs.any (occurs_free · e)).length == n
  let args := es.foldl (init := (([] : List Expr), zs)) fun (acc, left) e =>
    match (if twice then left else zs).find? fun (e', _) => exprEq 1000 e e' with
    | some (_, z) => (acc ++ [.Variable z], left.filter (·.2 != z))
    | none => (acc ++ [e], left)
  let t' ← withArgs t args.1
  some ((zs.zip Ts).map fun ((_, z), T) => .Param z T, t')

/-- The lambdas that the solver makes of operations of the bodies of the lambdas `lams` (`opLambda`) and that the
certificate has no equation of in `eqs`, as it unfolds no application of them: constants (`named`) that the equations
of `lams` apply. `apps` gives the types of the function values that functions of the query apply. -/
def unstatedOps (eqs : List Equation) (named : Id → Bool) (apps : List (Id × Ty))
    (lams : List (Id × List Param × Expr)) : List (Id × List Param × Expr) :=
  eqs.foldl (init := []) fun acc e => match (sigOf e).params.head? with
    | none => acc
    | some (y, _) => lams.foldl (init := acc) fun acc (y', ps, b) =>
      if y' != y then acc else
      (opsAt (param_ids ps) 1000 b (Inox.Bridge.bodyOf e)).foldl (init := acc) fun acc (c, g, n, t) =>
        if !named c || (lams ++ acc).any (·.1 == c) || eqs.any (fun e => (sigOf e).params.head?.any (·.1 == c)) then acc
        else match apps.lookup g with
          | some (.FunctionType Ts _) => match opLambda c (param_ids ps) n Ts t with
            | some (ps', b') => acc ++ [(c, ps', b')]
            | none => acc
          | _ => acc

/-- `ls` with what `step` finds of it, and so on, up to `n` times or until it finds nothing more. -/
def liftedIter (step : List Lifted → List Lifted) : Nat → List Lifted → List Lifted
  | 0, ls => ls
  | n + 1, ls =>
    let more := step ls
    if more.isEmpty then ls else liftedIter step n (ls ++ more)

/-- The functions of `ls`, followed by those that lift the lambdas of the bodies of their lambdas,
`n` deep: the calls of the equations of the lambdas that the certificate defines (`liftLams`), whose
bodies are those of the input or what the steps of the simplification make of these (`simpBodies`). -/
def nestedLams (R : InputRead) (r : TermSteps) (S : List Sig) (L : Link) (n : Nat)
    (ls : List Lifted) : List Lifted :=
  let step (ls : List Lifted) : List Lifted :=
    (liftLams r S { L with la := ls.map fun (c, _, _, _, xs) =>
        (c, xs.map fun (x, _) => (x, x)) }).foldl (init := []) fun acc l =>
      match ls.lookup l.sig.name with
      | some (ds, ps, b, xs) =>
        let vars := (l.caps.filterMap fun p => (xs.lookup p.src).map fun T => (p.id, p.src, T)) ++
          ((sigOf l.eq).params.tail.map Prod.fst).zip
            ((param_ids ps).zip (erase_all (param_types ps)))
        let b0 := letsE ds b
        let q := Inox.Bridge.bodyOf l.eq
        acc ++ liftedOf (ls ++ acc) vars ((withLifts R r L (param_ids ps) (vars.map Prod.snd) q
          (b0 :: simpBodies R (lamBodyStep R (vars.map Prod.snd) false) (ds.map Prod.fst) ps b0)).flatMap fun b0 =>
            (pairs 1000 b0 q).lfs)
      | none => acc
  liftedIter step n ls

/-- The types of the type parameters of the function of the input whose body, at the instance that
the function of the query is of, has the lambda that `c` lifts: the function whose equation calls
`c`, or that of the lambda whose body has it. -/
def instTypes (R : InputRead) (r : TermSteps) (L : Link) (ls : List Lifted) :
    Nat → Id → List (Id × Ty)
  | 0, _ => []
  | n + 1, c =>
    let outer (c : Id) : List (Id × Ty) := match ls.lookup c with
      | some (_, ps, b, _) =>
        match ls.find? fun (c', ds', _, b', _) => c' != c && (lamsIn 1000 (letsE ds' b')).any
            fun (ps0, b0) => Inox.Lowered.paramsEq 1000 ps0 ps && Inox.Lowered.exprEq 1000 b0 b with
        | some (c', _) => instTypes R r L ls n c'
        | none => []
      | none => []
    match r.equations.find? fun e => (calleesIn 1000 (Inox.Bridge.bodyOf e)).contains c with
    | some e => match L.φ.find? (·.2 == (sigOf e).name) with
      | some (f, _) => match lookup_fun R.funs (L.fn f) with
        | .Ok (.FunDef _ tps _ _ _ _) => tps.zip ((L.θs.lookup f).getD [])
        | _ => outer c
      | none => outer c
    | none => outer c

/-- The lambdas of `ls` with the types of the instance of the function that has them (`instTypes`) in
place of its type parameters, which a lifted function has none of. -/
def atInstances (R : InputRead) (r : TermSteps) (L : Link) (ls : List Lifted) : List Lifted :=
  ls.map fun (c, ds, ps, b, xs) =>
    let Θ := instTypes R r L ls 100 c
    if Θ.isEmpty then (c, ds, ps, b, xs) else
    let σ := Inox.TypeSubst.instS Θ
    (c, ds.map fun (x, a) => (x, Inox.TypeSubst.esubst σ a), Inox.TypeSubst.psubst σ ps,
      Inox.TypeSubst.esubst σ b, xs.map fun (x, T) => (x, erase (Inox.TypeSubst.dsubst σ T)))

/-- `instTypes`, where `T` has the names of the functions of the equations with the functions that their
bodies call. -/
def instTypesT (T : List (Id × List Id)) (R : InputRead) (L : Link) (ls : List Lifted) :
    Nat → Id → List (Id × Ty)
  | 0, _ => []
  | n + 1, c =>
    let outer (c : Id) : List (Id × Ty) := match ls.lookup c with
      | some (_, ps, b, _) =>
        match ls.find? fun (c', ds', _, b', _) => c' != c && (lamsIn 1000 (letsE ds' b')).any
            fun (ps0, b0) => Inox.Lowered.paramsEq 1000 ps0 ps && Inox.Lowered.exprEq 1000 b0 b with
        | some (c', _) => instTypesT T R L ls n c'
        | none => []
      | none => []
    match T.find? fun q => q.2.contains c with
    | some q => match L.φ.find? (·.2 == q.1) with
      | some (f, _) => match lookup_fun R.funs (L.fn f) with
        | .Ok (.FunDef _ tps _ _ _ _) => tps.zip ((L.θs.lookup f).getD [])
        | _ => outer c
      | none => outer c
    | none => outer c

theorem instTypesT_eq (R : InputRead) (r : TermSteps) (L : Link) (ls : List Lifted) :
    instTypesT (r.equations.map fun e => ((sigOf e).name, calleesIn 1000 (Inox.Bridge.bodyOf e))) R L ls =
      instTypes R r L ls := by
  funext n
  induction n with
  | zero => funext c; simp only [instTypesT, instTypes]
  | succ n ih =>
    funext c
    simp only [instTypesT, instTypes, ih, List.find?_map, Function.comp_def]
    cases r.equations.find? fun e => (calleesIn 1000 (Inox.Bridge.bodyOf e)).contains c <;> rfl

/-- `atInstances`, which reads the equations of the query once for all lambdas. -/
def atInstancesOnce (R : InputRead) (r : TermSteps) (L : Link) (ls : List Lifted) : List Lifted :=
  if ls.isEmpty then [] else
  let T := r.equations.map fun e => ((sigOf e).name, calleesIn 1000 (Inox.Bridge.bodyOf e))
  ls.map fun (c, ds, ps, b, xs) =>
    let Θ := instTypesT T R L ls 100 c
    if Θ.isEmpty then (c, ds, ps, b, xs) else
    let σ := Inox.TypeSubst.instS Θ
    (c, ds.map fun (x, a) => (x, Inox.TypeSubst.esubst σ a), Inox.TypeSubst.psubst σ ps,
      Inox.TypeSubst.esubst σ b, xs.map fun (x, T) => (x, erase (Inox.TypeSubst.dsubst σ T)))

@[csimp] theorem atInstances_eq_once : @atInstances = @atInstancesOnce := by
  funext R r L ls
  cases ls with
  | nil => rfl
  | cons l ls => simp only [atInstances, atInstancesOnce, instTypesT_eq, List.isEmpty_cons, Bool.false_eq_true, ite_false]

end Inox.Joined
