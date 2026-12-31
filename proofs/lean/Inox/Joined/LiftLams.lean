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
  let ds := r.fresh.filterMap fun
    | .define k rhs => some (__eo_to_smt k, __eo_to_smt rhs)
    | _ => none
  let tups := ((dataOf r).filter (·.tuple)).map fun d => nm d.name
  let vars := (varsOf r.tuples (fnVars r.tuples r.fns) S r.query).map Prod.fst
  r.lambdas.flatMap fun e => Option.getD (dflt := []) do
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
      defs := (us.flatMap fun u => defsIn tups ds 1000 (__eo_to_smt u)).dedup
      places := ((placeConds r c).map fun ts =>
        ts.map fun t => __eo_to_smt (replaceAll (us.zip ks) t)).filter (!·.isEmpty) }
    let l := lift e us
    some (match liftedEq r c with
      | some (xs, b) =>
        let l' := lift b xs
        if l'.eq.term == l.eq.term then [l] else [l', l]
      | none => [l])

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

/-- The bodies `bs`, and those with the operations that the body `q` of the query applies as lambdas
as such applications (`asAppliedIn`, `appliedOps`): those whose equation in the certificate is that of a function
that `q` calls (`TermSteps.lifts`). `tys` are the types of the variables of the input. The operands are
of the types that they type check at, and not those of the query, which has function values as
integers. -/
def withLifts (R : InputRead) (r : TermSteps) (tys : List (Id × Ty)) (q : Expr) (bs : List Expr) :
    List Expr :=
  let es := if r.lifts.isEmpty then [] else (calleesIn 1000 q).eraseDups.filterMap fun c => do
    let v ← r.lifts.findSome? fun d => match d.term with
      | .Apply (.Apply (.UOp .eq) u) v => if headOf (__eo_to_smt u) == some (nm c) then some v else none
      | _ => none
    r.lifts.find? fun e => e.args.head? == some v
  if es.isEmpty then bs else bs ++ bs.flatMap fun b =>
    let ty := tcE R.ctors R.sorts (instL (lamGt R b)) []
    let Γ := letsCtx ty 1000 (tys.map fun (x, T) => (x, erase T)) b
    appliedOps (fun x => R.vars.any (·.1 == x)) (es.map fun e => asAppliedIn (fun T a => (ty Γ a).getD T)
      (sigOf e).params.tail (Inox.Bridge.bodyOf e)) b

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
      acc ++ liftedOf acc vars ((withLifts R r (vars.map Prod.snd) q
        (b :: simpBodies R (lamBodyStep R (vars.map Prod.snd) false) [] ps b)).flatMap fun b => (pairs 1000 b q).lfs)
    | none => acc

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
        acc ++ liftedOf (ls ++ acc) vars ((withLifts R r (vars.map Prod.snd) q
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
