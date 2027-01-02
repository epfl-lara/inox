/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamInner
public import Inox.Certify.OwnVars
public import Inox.Joined.MadeLams
public import Inox.Joined.NamedLets
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Constants of the solver for the lets that lambdas capture

A lambda of a constraint may capture the variable of a let, as `let m = n * n in k(x => x + m)` does. The
solver has a constant for the value, which the lambda of the query captures and which only a step of the
certificate defines. The input is then read with the variable of the let as one of its own
(`InputRead.nameLets`), which a constraint says to equal the expression that the let binds, and the query with
the definition of the constant (`withLets`), so that the lambdas are linked as others are. This assumes nothing more
of the query than the certificate does: the definition holds in the model that a solution of the input
gives, by the constraint.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Semantics

/-- The lets of `e`, outside of lambdas, `n` deep, whose variables lambdas capture, or other such lets mention:
each after those that it may mention. Those in quantifiers mention none of their variables. -/
def capturedLets : Nat → Expr → List (Id × Expr)
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List (Id × Expr) := es.flatMap (capturedLets n)
    match e with
    | .Let x v b =>
      let ls := capturedLets n b
      capturedLets n v ++
        (if (Inox.Joined.lamsIn 1000 b).any (fun l => occurs_free x (.Lambda l.1 l.2)) ||
          ls.any (fun l => occurs_free x l.2) then [(x, v)] else []) ++ ls
    | .Lambda _ _ => []
    | .Forall ps b => (capturedLets n b).filter fun l => !(param_ids ps).any (occurs_free · l.2)
    | .PropAssume _ a | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => capturedLets n a
    | .PropImplies a b | .PropEquals a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => all [a, b]
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match Inox.Joined.operands e with
      | some (_, es) => all es
      | none => []

/-- The name of a constant of the query. -/
def constId (c : Term) : Id := match __eo_to_smt c with
  | .UConst s _ => idOf s
  | _ => ""

/-- Whether the expression `e` of the input is lowered to the term `t` of the query, by the link `L`. -/
def lowersTo (R : InputRead) (r : TermSteps) (L : Link) (e : Expr) (t : Term) : Bool :=
  match Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) e with
  | some (_, k) => (queryOf r.tuples (appIds r) [t]).any fun t' =>
    Inox.Lowered.lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L t') k
  | none => false

/-- The lets of the constraints of `R` that lambdas capture (`capturedLets`), after the simplifications. -/
def letsOf (R : InputRead) : List (Id × Expr) := R.query.flatMap fun q => capturedLets 1000 (R.steppedOf q)

/-- A variable for a let, with the constant `c` that the certificate defines as the term `t`. -/
structure LetDef where
  d : NamedLet
  c : Term
  t : Term

/-- What the arm with variables for lets names: the lets, and the lambdas in their values, each with its constant
of the query. -/
structure LetNames where
  lets : List LetDef := []
  lams : List (Term × Expr) := []
  /-- Constants for other lambdas that a constant of the query stands for too, each with that constant: the
  solver has one for lambdas that differ in the names of their parameters. -/
  copies : List (Term × Term) := []

/-- The constraints `true ∨ λ = λ` of the lambdas `ls`, that the link reads their constants from, as those of
the lambdas that the solver makes (`madeLams`). -/
def letLamConstraints (ls : List (Term × Expr)) : List Expr :=
  ls.map fun (_, l) => .Or [.BooleanLiteral true, .Equals l l]

/-- The clauses `true ∨ c = c` of the constants of `ls`, as those of the lambdas that the solver makes
(`madeClauses`). -/
def letLamClauses (ls : List (Term × Expr)) : List Term := ls.map fun (c, _) =>
  .Apply (.Apply (.UOp .or) (.Boolean true)) (.Apply (.Apply (.UOp .or) (Extend.mkEq c c)) (.Boolean false))

/-- The names of the query of the variables of `ds`. -/
def LetNames.own (ds : LetNames) : List (Id × Id) := ds.lets.map fun d => (d.d.x, constId d.c)

/-- The constants that the steps of `r` define, with their definitions. -/
def definedConsts (r : TermSteps) : List (Term × Term) :=
  r.fresh.filterMap fun
    | .define c t | .defineGuarded c _ t | .defineGuardedR c _ t => some (c, t)
    | _ => none

/-- The steps `r` that define none of the constants that `named` says, nor choose them as counterexamples of a
quantifier: the clauses of the script that did so are facts, and other definitions, which the steps chose, are gone. -/
def withFree (r : TermSteps) (named : Term → Bool) : TermSteps :=
  let (gone, fresh) := r.fresh.partition fun
    | .define c _ | .defineGuarded c _ _ | .defineGuardedR c _ _ | .skolem c _ _ => named c
    | _ => false
  { r with fresh, facts := r.facts ++ (gone.flatMap (·.clauses)).filter r.assums.contains }

/-- The steps `r` whose query has the constants `cs` of variables of the input: its steps define none of them, and
it says that those that nothing else in it mentions are equal to themselves (`Inox.Bridge.namedVars`). -/
def withVars (r : TermSteps) (cs : List Term) : TermSteps :=
  let names := addClauseNames {} r.base
  let new := cs.filter fun c => match asConst (__eo_to_smt c) with
    | some (s, T) => !names.contains s && match r.fns.vars.lookup s with
      | some A => r.fns.apps.any fun p => beqFnTy A p.2
      | none => match T with
        | .Int | .Bool | .Real | .BitVec _ | .Seq .Char => true
        | .Datatype _ _ | .Set _ | .Map _ _ => r.fns.fields.isEmpty
        | _ => false
    | none => false
  if new.isEmpty then r else
    let es := new.eraseDups.map fun c => Extend.mkEq c c
    let r := withFree r new.contains
    { r with base := r.base ++ es, query := r.query ++ es }

theorem withVars_same (r : TermSteps) (cs : List Term) :
    (withVars r cs).assums = r.assums ∧ (withVars r cs).trusted = r.trusted := by
  unfold withVars
  extract_lets names new es
  split <;> exact ⟨rfl, rfl⟩

/-- The variables among `ys` whose constants no step of `r` defines (`definedIds`): `withVars` would drop the definitions. -/
def undefinedOf (r : TermSteps) (ys : List Id) : List Id :=
  if ys.isEmpty then [] else
  let defined := definedIds r
  ys.filter (!defined.contains ·)

/-- The steps `r` whose query has the constants that the variables `ys` stand for (`withVars`). -/
def withNamed (r : TermSteps) (ys : List Id) : TermSteps :=
  if ys.isEmpty then r else withVars r (constsNamed r ys)

theorem withNamed_same (r : TermSteps) (ys : List Id) :
    (withNamed r ys).assums = r.assums ∧ (withNamed r ys).trusted = r.trusted := by
  unfold withNamed
  split
  · exact ⟨rfl, rfl⟩
  · exact withVars_same r _

/-- The function values that the facts of `r` mention and that neither its query nor its steps say anything of, by the types
`tys` of the solver's variables: those that the solver makes up for the parameters of quantifiers over functions, such as
the one that it takes the instance of an assumption at. -/
def openFns (r : TermSteps) (tys : List (Id × Ty)) : List Term :=
  let fns := tys.filter fun p => isFnTy p.2
  if fns.isEmpty then [] else
  let said := addClauseNames (addClauseNames {} r.base) (r.fresh.map (·.const))
  (r.facts.foldl constTerms []).filter fun c => match asConst (__eo_to_smt c) with
    | some (s, _) => !said.contains s && fns.any (·.1 == idOf s)
    | none => false

/-- The lambdas of `e` that no other lambda of `e` is around, `n` deep. Those that mention the variables of lets around them are
given under these lets, whose code the link has, and with the values of the lets. Quantifiers are given as lambdas of
their variables: the solver compares the lambdas in their bodies where it takes instances of them. -/
def openLams : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List Expr := es.flatMap (openLams n)
    match e with
    | .Lambda ps b | .Forall ps b => [.Lambda ps b]
    | .Let x a b => openLams n a ++ (openLams n b).flatMap fun l =>
        if occurs_free x l then .Let x a l :: (substExOpt [(x, a)] l).toList else [l]
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => openLams n a
    | .PropAssume a b | .PropImplies a b | .PropEquals a b | .ExtEquals a b => all [a, b]
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match Inox.Joined.operands e with
      | some (_, es) => all es
      | none => []

/-- The lists of variables of `vs` of the types `Ts`, one variable for each. -/
def argLists (vs : List (Id × Ty)) : List Ty → List (List Id)
  | [] => [[]]
  | T :: Ts =>
    let rest := argLists vs Ts
    (vs.filter fun w => tyBeq (erase w.2) T).flatMap fun w => rest.map (w.1 :: ·)

/-- The lambda under the lets of `e`, with the function that puts an expression under these. -/
def underLets : Expr → Expr × (Expr → Expr)
  | .Let x a b => let (l, f) := underLets b; (l, fun e => .Let x a (f e))
  | e => (e, id)

/-- The expression `e` of the parameters `ps` at the arguments `ws`: an application where these are variables, and lets of
them otherwise, in which the link finds what the lambda `e` captures. -/
def withArgs (ps : List Param) (ws : List Expr) (e : Expr) : Expr :=
  if ws.all fun | .Variable _ => true | _ => false then .Application (.Lambda ps e) ws
  else ((param_ids ps).zip ws).foldr (fun (x, w) e => .Let x w e) e

/-- The lambdas in the bodies of the lambdas `ls`, `n` deep: those that mention none of their parameters, and the others with
each list of expressions that `args` gives for the types of the parameters as their arguments. The solver compares such lambdas where
it applies the ones around them. Each lambda of `ls` has a function that puts an expression of its variables under the parameters
of the lambdas around it, applied to such arguments: the lambda is then one of the input itself, whose code the link has. -/
def innerLams (args : List Ty → List (List Expr)) : Nat → List (Expr × (Expr → Expr)) → List Expr
  | 0, _ => []
  | n + 1, ls =>
    let new := ls.flatMap fun (l, wrap) =>
      let (l, lets) := underLets l
      match l with
      | .Lambda ps b =>
        let wrap := wrap ∘ lets
        let (closed, under) := (openLams 1000 b).partition fun l => !(param_ids ps).any (occurs_free · l)
        closed.map (·, wrap) ++ if under.isEmpty then [] else (args ((param_types ps).map erase)).flatMap fun ws =>
          under.map (·, fun e => wrap (withArgs ps ws e))
      | _ => []
    new.map (fun (l, wrap) => wrap l) ++ innerLams args n new

/-- The arguments of the types `Ts` of a function of the input whose result a witness of `r` compares: those of another witness,
or variables that the solver only names, where the function values that the witnesses compare mention them. The types of the
variables are `tys`. -/
def comparedArgs (r : TermSteps) (tys : List (Id × Ty)) : List Ty → List (List Id) :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let qs := witTsOf r (dataOf r) (sigsR r) Γ
  let sides := (qs.flatMap fun w => [w.a, w.b]).filter fun | .Variable _ => false | _ => true
  let vs := tys.filter fun w => sides.any (occurs_free w.1)
  let ws := (qs.map (·.ws.map Prod.fst) ++ (witFsC r (dataOf r) (sigsR r) Γ).map (·.2.2.2.2.map Prod.fst)).eraseDups
  let ws := (ws.filter (·.any fun w => vs.any (·.1 == w))).filterMap (·.mapM fun w => (tys.lookup w).map (w, ·))
  fun Ts =>
    let ws := ws.filter fun w => w.length == Ts.length && (w.zip Ts).all fun (w, T) => tyBeq (erase w.2) T
    (ws.map (·.map Prod.fst) ++ (argLists vs Ts).take 100).eraseDups

/-- How often the constant `c` is one that a step defines as a function of a constant of this kind, `n` times at most, where
`ds` has the arguments of the functions in the definitions. -/
def nestedDefs (ds : List (Id × List Id)) : Nat → Id → Nat
  | 0, _ => 0
  | n + 1, c => match ds.lookup c with
    | some cs => (cs.map (nestedDefs ds n)).foldl max 0 + 1
    | none => 0

/-- How deep the lambdas that the witnesses of `r` compare capture others that the solver has made too. -/
def comparedDepth (r : TermSteps) : Nat :=
  let ds : List (Id × List Id) := (definedConsts r).filterMap fun p =>
    match queryOf r.tuples (appIds r) [p.2] with
    | [.UninterpretedCall _ _ es] | [.FunctionInvocation _ _ es] =>
      some (constId p.1, es.filterMap fun | .Variable x => some x | _ => none)
    | _ => none
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let qs := (witFsC r (dataOf r) (sigsR r) Γ).flatMap fun w => [w.2.2.1.1, w.2.2.2.1.1]
  -- the sides of the other witnesses have the definitions of such constants in their place
  let rec calls : Expr → Nat
    | .UninterpretedCall _ _ es | .FunctionInvocation _ _ es => (es.attach.map fun ⟨e, _⟩ => calls e).foldl max 0 + 1
    | _ => 0
  let ts := (witTsOf r (dataOf r) (sigsR r) Γ).flatMap fun w => [calls w.a, calls w.b]
  (qs.map (nestedDefs ds 4) ++ ts).foldl max 0

/-- The lambdas in the bodies of the lambdas `ls` (`innerLams`), where the arguments of a parameter of a type of functions may
also be such lambdas, `n` deep: a lambda can capture the value of another. -/
def innerLamsIn (args : List Ty → List (List Expr)) (ls : List Expr) : Nat → List Expr
  | 0 => innerLams args 3 (ls.map (·, id))
  | n + 1 =>
    let es := innerLamsIn args ls n
    -- the parameters of the lambda that `e` is, under applications
    let rec params : Expr → Option (List Ty)
      | .Application (.Lambda _ b) _ => params b
      | .Let _ _ b => params b
      | .Lambda ps _ => some ((param_types ps).map erase)
      | _ => none
    let of (T : Ty) : List Expr := match T with
      | .FunctionType Ts _ => es.filter fun e => (params e).any fun Us => tysBeq Us Ts
      | _ => []
    let more (Ts : List Ty) : List (List Expr) :=
      if Ts.any (· matches .FunctionType _ _) then
        -- each parameter of a type of functions, with the arguments of the others
        (args Ts).flatMap fun as => (List.range Ts.length).flatMap fun i =>
          (((Ts[i]?).map of).getD []).map fun e => as.set i e
      else []
    es ++ (innerLams (fun Ts => (more Ts).take 100) 3 (ls.map (·, id))).filter fun e => !es.any (exprBeq e)

/-- The lambdas that the witnesses of `r` may compare beside the expressions of the input `R`: those of `late`, and those in the
bodies of other lambdas (`innerLams`), also as Inox simplifies them (`InputRead.steppedOf`). -/
def comparedLams (R : InputRead) (r : TermSteps) (tys : List (Id × Ty)) (late : List Expr) : List Expr :=
  let ls := (R.query ++ late ++ R.query.map R.steppedOf).flatMap (openLams 1000)
  let ls := ls.foldl (fun acc e => if acc.any (Inox.Lowered.exprEq 1000 e) then acc else acc ++ [e]) []
  late ++ innerLamsIn (fun Ts => (comparedArgs r tys Ts).map (·.map .Variable)) ls (comparedDepth r - 1)

/-- The steps `r` whose query has the definitions of the constants of the lets of `ds`, without their guards, and
the constants of its lambdas (`letLamClauses`). That a copy of a constant is equal to it is a fact. -/
def withLets (r : TermSteps) (ds : LetNames) : TermSteps :=
  let es := (ds.lets.map fun d => Term.Apply (.Apply (.UOp .eq) d.c) d.t).eraseDups ++ letLamClauses ds.lams
  let named (c : Term) : Bool := ds.lets.any (·.c == c) || ds.lams.any (·.1 == c)
  let r := withFree r named
  { r with
    base := r.base ++ es
    query := r.query.take r.expressions ++ es ++ (r.query.drop r.expressions).filter (!es.contains ·)
    expressions := r.expressions + es.length
    facts := ds.copies.map (fun (c, c') => Extend.mkEq c c') ++ r.facts
    kinds := ds.copies.map (fun _ => ("Copy", .atom "true")) ++ r.kinds
    tags := ds.copies.map (fun _ => none) ++ r.tags }

theorem withLets_same (r : TermSteps) (ds : LetNames) :
    (withLets r ds).assums = r.assums ∧ (withLets r ds).trusted = r.trusted := ⟨rfl, rfl⟩

/-- The lambdas of `e`, outside of other lambdas, that the expression `t` has variables for, each with the
variable: the two are of one form otherwise. -/
def lamsAt : Nat → Expr → Expr → List (Expr × Id)
  | 0, _, _ => []
  | n + 1, e, t =>
    let all (es ts : List Expr) : List (Expr × Id) := (es.zip ts).flatMap fun (e, t) => lamsAt n e t
    match e, t with
    | .Lambda ps b, .Variable x => [(.Lambda ps b, x)]
    | .IsConstructor a _, .IsConstructor b _ | .ADTSelector a _, .ADTSelector b _ => lamsAt n a b
    | .ADT _ _ es, .ADT _ _ ts => all es ts
    | .FunctionInvocation _ _ es, .FunctionInvocation _ _ ts | .UninterpretedCall _ _ es, .UninterpretedCall _ _ ts => all es ts
    -- the query may apply a function value by a function that takes its code
    | .Application f es, .Application g ts => if ts.length == es.length + 1 then all (f :: es) ts else all (f :: es) (g :: ts)
    | .Application f es, .FunctionInvocation _ _ ts | .Application f es, .UninterpretedCall _ _ ts => all (f :: es) ts
    | .IfExpr c a b, .IfExpr c' a' b' => all [c, a, b] [c', a', b']
    | .Tuple es, .Tuple ts => all es ts
    | e, t => match Inox.Joined.operands e, Inox.Joined.operands t with
      | some (i, es), some (j, ts) => if i == j then all es ts else []
      | _, _ => []

/-- The term `t` with the constant `c'` in the place of `c`. -/
def replaceConst (c c' : Term) : Term → Term
  | .Apply f a => .Apply (replaceConst c c' f) (replaceConst c c' a)
  | t => if t == c then c' else t

/-- The number of a constant that `r` doesn't have, nor any after it. -/
def nextConst (r : TermSteps) : Nat :=
  let cs := (r.assums ++ r.base ++ r.query ++ r.facts ++ r.equations.map (·.term) ++
    r.lambdas.map (·.term) ++ r.fresh.map (·.const)).foldl constTerms []
  (cs.filterMap constNumber).foldl max 0 + 1

/-- The conjunction or disjunction `t`, whose last operand may be one that the guards of a definition leave, with the
operands of that one in its place. -/
def flatOps : Term → Term
  | .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .and) a) b)) (.Boolean true) => flatOps (.Apply (.Apply (.UOp .and) a) b)
  | .Apply (.Apply (.UOp .or) (.Apply (.Apply (.UOp .or) a) b)) (.Boolean false) => flatOps (.Apply (.Apply (.UOp .or) a) b)
  | .Apply (.Apply (.UOp .and) a) b => .Apply (.Apply (.UOp .and) a) (flatOps b)
  | .Apply (.Apply (.UOp .or) a) b => .Apply (.Apply (.UOp .or) a) (flatOps b)
  | t => t

/-- The variables for the lets `lets` (`letsOf`), each with a constant that a step of `r` defines as
what its expression is lowered to, up to nested conjunctions and disjunctions (`flatOps`): one that a lambda of the
certificate mentions, if there is one. Where the expression has lambdas, the definition gives their constants. The link of
an input and steps is `choose`, with names of variables of the input. -/
def chooseLets (choose : InputRead → TermSteps → List (Id × Id) → Link) (R : InputRead) (r : TermSteps)
    (lets : List (Id × Expr)) : LetNames :=
  let cs := r.lambdas.foldl (fun l e => constTerms l e.term) []
  let defs := definedConsts r
  -- first those that a lambda of the certificate mentions
  let defs := defs.filter (cs.contains ·.1) ++ defs.filter (!cs.contains ·.1)
  let n := nextConst r
  let name (st : InputRead × Link × LetNames) (x : Id) (e : Expr) (p : Term × Term) : Option (InputRead × Link × LetNames) :=
    let (R', L', ds) := st
    let consts := constTerms [] p.2
    let lams := (queryOf r.tuples (appIds r) [p.2]).flatMap (lamsAt 1000 e)
    let lams := lams.filterMap fun (l, c) => (consts.find? (constId · == c)).map (·, l)
    if lams.length != (topLams 1000 e).length then none else
    -- one constant for each lambda, up to the names in it
    let same (l l' : Expr) : Bool := Inox.Lowered.exprEq 1000 l l'
    let (t, ds, new) := lams.foldl (fun (t, ds, new) (c, l) =>
      match ds.lams.find? fun p => (p.1 == c || ds.copies.contains (p.1, c)) && same p.2 l with
      | some (c', _) => (replaceConst c c' t, ds, new)
      | none => if ds.lams.all (·.1 != c) then (t, { ds with lams := ds.lams ++ [(c, l)] }, true) else
          match c with
          | .UConst _ S =>
            let c' := .UConst (n + ds.copies.length) S
            (replaceConst c c' t, { ds with lams := ds.lams ++ [(c', l)], copies := ds.copies ++ [(c', c)] }, true)
          | _ => (t, ds, new)) (p.2, ds, false)
    let L' := if !new then L' else choose (R'.addMade (letLamConstraints ds.lams)) (withLets r ds) ds.own
    match tcE R.ctors R.sorts (R'.stepGt e) [] (sideCtx R' e) e with
    | some T => match [t, flatOps t].find? (lowersTo R' r L' e) with
      | some t =>
        let d : NamedLet := ⟨x, e, erase T, !(shB R'.program (erase T) && foTy R.sorts (foSorts R.ctors R.sorts) (erase T))⟩
        some (R'.nameLet d, { L' with
          ρ := L'.ρ ++ [(x, constId p.1)]
          ψ := L'.ψ ++ if isFunArrow d.T then ((fnTyGraph L'.fg d.T).map (x, ·)).toList else [] },
          { ds with lets := ds.lets ++ [⟨d, p.1, t⟩] })
      | none => none
    | none => none
  (lets.foldl (fun st (x, e) =>
    if st.2.2.lets.any (·.d.x == x) then st else
    let e := st.2.2.lets.foldl (fun e d => d.d.naming.expr e) e
    (defs.findSome? fun p => if st.2.2.lets.any (·.c == p.1) then none else name st x e p).getD st)
    (R, choose R r [], {})).2.2

end Inox.Certify
