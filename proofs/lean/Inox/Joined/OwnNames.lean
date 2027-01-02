/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.InlineCalls
public import Inox.Joined.LetSteps
public import Inox.Lowered.Kinds

@[expose] public section

/-!
# The names of the parameters of lambdas in the steps of simplifications

Inox compares lambdas up to the names of their parameters, so that the result of a step may have
lambdas of the expression before it with other names, while closures of these are different values.
A step is taken with the names that the expression has (`ownNames`), of a definition
(`Inox.Joined.bodyStep`) as of a constraint (`Inox.Joined.stepXC`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Simplified

/-- Whether the lambda of the parameters `ps'` and the body `b'` is that of `ps` and `b` with other
names for its parameters. -/
def renamedLam (ps : List Param) (b : Expr) (ps' : List Param) (b' : Expr) : Bool :=
  ps.length == ps'.length && tysEqB (param_types ps) (param_types ps') &&
    (((param_ids ps).zip (param_ids ps')).foldlM (m := Option)
      (fun e (x, y) => if x = y then some e else subst x (.Variable y) 1000 e) b).any (exprEq 1000 · b')

/-- `e` with `f` of each of its lambdas that `f` gives another expression, the outermost first, `n`
deep. -/
def mapLams (f : List Param → Expr → Option Expr) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let go := mapLams f n
    match e with
    | .Lambda ps b => (f ps b).getD (.Lambda ps (go b))
    | e =>
      let (ks, op) := kidsAt e
      if ks.isEmpty then e else op (ks.map fun q => go q.2)

/-- The lambdas of `e` that `mapLams` reaches, `n` deep, the outermost first. -/
def lamsAt : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .Lambda ps b => (ps, b) :: lamsAt n b
    | e => (kidsAt e).1.flatMap fun q => lamsAt n q.2

/-- The parameters of the quantifiers of `e` outside of its lambdas, `n` deep, the outermost first. -/
def quantIds : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, e =>
    match e with
    | .Lambda _ _ => []
    | e =>
      (match e with
        | .Forall ps _ => param_ids ps
        | _ => []) ++ (kidsAt e).1.flatMap fun q => quantIds n q.2

/-- `e` with the names that `ρ` gives the parameters of its quantifiers outside of its lambdas, `n` deep. -/
def renQuants (ρ : List (Id × Id)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    match e with
    | .Lambda _ _ => e
    | .Forall ps b =>
      let name (x : Id) : Id := (ρ.lookup x).getD x
      let b' := renVars 1000 (fun x => if (param_ids ps).contains x then name x else x) b
      .Forall (ps.map fun | .Param x T => .Param (name x) T) (renQuants ρ n b')
    | e =>
      let (ks, op) := kidsAt e
      if ks.isEmpty then e else op (ks.map fun q => renQuants ρ n q.2)

/-- The names that `t` has for the parameters of the quantifiers of `t'`, in their order, where both have as many and some are
others: a step that takes a quantifier out of the body of another one may rename its parameters, which lambdas may capture. -/
def stepNames (t t' : Expr) : List (Id × Id) :=
  let (xs, ys) := (quantIds 1000 t, quantIds 1000 t')
  if xs.length == ys.length then (ys.zip xs).filter fun p => p.1 != p.2 else []

/-- The result `t'` of a step of `t` with the names of `t` for the parameters of its lambdas: a step
may rename them, as Inox compares lambdas up to these names, where the closures of the two lambdas are
not the same value. The lambdas that only `t'` has stand for those that only `t` has, each for the
first with other names that no lambda before it stands for. The parameters of the quantifiers also have
the names of `t` (`stepNames`). -/
def ownNames (t t' : Expr) : Expr :=
  let same (l l' : List Param × Expr) : Bool := paramsEq 1000 l.1 l'.1 && exprEq 1000 l.2 l'.2
  let ls := lamsAt 1000 t
  if ls.isEmpty then t' else
  let t' := renQuants (stepNames t t') 1000 t'
  let ls' := lamsAt 1000 t'
  let new := ls'.filter fun l' => !ls.any (same · l')
  if new.isEmpty then t' else
  let old := ls.filter fun l => !ls'.any (same l)
  let (table, _) := new.foldl (fun (table, old) l' =>
    if table.any fun (p : (List Param × Expr) × (List Param × Expr)) => same p.1 l' then (table, old) else
    match old.find? fun (l : List Param × Expr) => renamedLam l.1 l.2 l'.1 l'.2 with
    | some l => (table ++ [(l', l)], old.filter fun m => !same l m)
    | none => (table, old)) (([] : List ((List Param × Expr) × (List Param × Expr))), old)
  mapLams (fun ps b => (table.find? fun p => same p.1 (ps, b)).map fun p => .Lambda p.2.1 p.2.2) 1000 t'

/-- The part of `e` at the position `p`, `n` deep, also of propositions. -/
def subPart : Nat → List Nat → Expr → Option Expr
  | _, [], e => some e
  | 0, _, _ => none
  | n + 1, p, e => ((kidsAt e).1.find? fun q => !q.1.isEmpty && q.1.isPrefixOf p).bind fun q => subPart n (p.drop q.1.length) q.2

/-- The step `s` of `e`, whose result has the names of `e` for the parameters of its lambdas
(`ownNames`), where it has others. -/
def ownStep (e : Expr) (s : Step) : Option Step :=
  ((Inox.Closures.subAt s.pos e).or (subPart 1000 s.pos e)).bind fun t =>
    let r := ownNames t s.result
    if exprEq 1000 r s.result then none else some { s with result := r }

end Inox.Joined
