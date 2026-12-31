/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.PredCheck
public import Inox.Reached.BodyInst2
public import Inox.SelGuards
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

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

/-! ## Failures of the applications of lambdas -/

/-- The code of the lambda of the equation `e`, with its type, where it is not a variable of
`Γ`. -/
def codeOf (Γ : List (Id × Ty)) (e : Equation) : Option (Id × Ty) :=
  match (sigOf e).params with
  | (c, C) :: _ => if (Γ.lookup c).isNone then some (c, C) else none
  | [] => none

/-- `lamCtxs` from the codes `Λ` of the lambdas before. -/
def lamCtxsFrom (Γ : List (Id × Ty)) : List (Id × Ty) → List Equation →
    List (Equation × List (Id × Ty))
  | _, [] => []
  | Λ, e :: es => (e, Γ ++ Λ) :: lamCtxsFrom Γ (Λ ++ (codeOf Γ e).toList) es

/-- Each lambda of `Lc` with the context in which its body is read: the variables of the query `Γ`
and the codes of the lambdas before it that are not variables of `Γ` (`codeOf`), which the intended
model gives the closures of their bodies, in that order. -/
def lamCtxs (Γ : List (Id × Ty)) (Lc : List Equation) : List (Equation × List (Id × Ty)) :=
  lamCtxsFrom Γ [] Lc

/-- Whether the parameters `xs` of a lambda are neither variables of the query `Γ` nor codes of
`K`, those of the lambdas that are not variables of the query. -/
def apartB (Γ K : List (Id × Ty)) (xs : List (Id × Ty)) : Bool :=
  xs.all fun p => (Γ.lookup p.1).isNone && (K.lookup p.1).isNone

/-- The failure terms (`failT`) of the applications of the codes of the lambdas of `Lq`, each with
the context of its body, at the arguments `ts`: those of the bodies of the lambdas at the arguments,
whose own applications of codes are those of the lambdas after them in `Lq`: of lambdas whose codes
are of the types of the functions of their parameters and whose parameters are apart from the query
`Γ` and the codes `K` (`apartB`). -/
def lamApp (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ K : List (Id × Ty)) : List (Equation × List (Id × Ty)) → Id → List SmtTerm → Option SmtTerm
  | [], _, _ => none
  | q :: Lq, c, ts =>
    match (sigOf q.1).params with
    | (c', C') :: xs =>
      if decide (c' = c) = true then
        if (tyEqB D C' (.FunctionType (xs.map Prod.snd) (sigOf q.1).ret) && apartB Γ K xs) = true
        then
          (failT D S call
              (fun c ts => if c ∈ xs.map Prod.fst then none else lamApp D S call Γ K Lq c ts)
              (xs ++ q.2) (bodyOf q.1)).bind fun ft =>
            if (noBinder ft && paramsB q.1.params (.UConst (nm c') (trT D C') :: ts)) = true then
              some (substSmt (bindParams q.1.params (.UConst (nm c') (trT D C') :: ts)) ft)
            else none
        else none
      else lamApp D S call Γ K Lq c ts
    | [] => lamApp D S call Γ K Lq c ts

/-- The failure terms of the applications of the codes of the lambdas of `Lc` in a body of a lambda
of the parameters `xs` (`lamApp`), the last lambdas first, where the parameters are apart from the
query and the codes. -/
def lamAppOf (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (Lc : List Equation) (xs : List (Id × Ty)) :
    Id → List SmtTerm → Option SmtTerm :=
  if apartB Γ (Lc.filterMap (codeOf Γ)) xs then
    fun c ts => if c ∈ xs.map Prod.fst then none
      else lamApp D S call Γ (Lc.filterMap (codeOf Γ)) (lamCtxs Γ Lc).reverse c ts
  else fun _ _ => none

/-- The types `As` are those `Bs`, as `simpleEq` decides. -/
def simpleEqs : List Ty → List Ty → Bool
  | [], [] => true
  | A :: As, B :: Bs => simpleEq A B && simpleEqs As Bs
  | _, _ => false

/-- The variable of the query `Γ` whose constant is `t`, with its type. -/
def gvar (D : List Data) (Γ : List (Id × Ty)) (t : SmtTerm) : Option (Id × Ty) :=
  Γ.findSome? fun q => match Γ.lookup q.1 with
    | some A => if t = .UConst (nm q.1) (trT D A) then some (q.1, A) else none
    | none => none

/-- `(not φ)` where `φ` is the application `(F l us)` of a function of failures `F` of `Fl` to a
variable `l` of the query, a lambda whose equation in `Ls` has a body that evaluation can't fail
on, and to integers: the application of the lambda doesn't fail. -/
def noFailB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (Ls : List Equation)
    (Fl : List SmtTerm) (φ : SmtTerm) : Bool :=
  Fl.contains (smtHead φ) && decide (spine (smtHead φ) (smtArgs φ) = φ) &&
    match smtArgs φ with
    | l :: us =>
      us.all (fun u => decide (__smtx_typeof u = .Int)) &&
        S.any fun s => decide (smtHead φ = .UConst (nm s.name) (s.toDef D).ty) && !s.prop &&
          simpleEqs (s.params.map Prod.snd) ((l :: us).map fun _ => .IntegerType) &&
          match gvar D Γ l with
          | some (x, .IntegerType) => Ls.any fun e => totalB (bodyOf e) && intBool (sigOf e).ret &&
              simpleEqs ((sigOf e).params.map Prod.snd) (s.params.map Prod.snd) &&
              decide (e.params.head? = some (nm x, .Int))
          | _ => false
    | [] => false

/-- The clauses `(not φ)` of the definitions `(= c φ)` of the steps where `noFailB` holds. -/
def noFailClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ls : List Equation) (Fl : List SmtTerm) : List SmtTerm :=
  r.fresh.filterMap fun st => match st with
    | .define _ rhs => if noFailB D S Γ Ls Fl (__eo_to_smt rhs) then some (.not (__eo_to_smt rhs))
      else none
    | _ => none

/-- A witness that two lambdas differ: the function of failures `s` of their applications, the
variables of the query of the two lambdas, of the arguments where they differ, and of whether
their values there differ. -/
abbrev Wit := Sig × (Id × Ty) × (Id × Ty) × List (Id × Ty) × (Id × Ty)

/-- The constant of a variable of the query. -/
def gconst (D : List Data) (q : Id × Ty) : SmtTerm := .UConst (nm q.1) (trT D q.2)

/-- The clause of a witness: where the two lambdas differ, their applications at the arguments
fail differently, or they don't fail and their values differ. -/
def witClause (D : List Data) (w : Wit) : SmtTerm :=
  let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
  let A := spine F (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))
  let B := spine F (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))
  .imp (.not (.eq (gconst D w.2.1) (gconst D w.2.2.1)))
    (.or (.not (.eq A B))
      (.or (.and (.not A) (.and (.not B) (.and (gconst D w.2.2.2.2) (.Boolean true))))
        (.Boolean false)))

/-- The witness of the applications `A` and `B` of a function of `S` to two variables of the query
and to the same variables of the query, with the variable `d` of the query of whether they
differ. -/
def witOfDefs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (A B d : SmtTerm) :
    Option Wit :=
  match smtArgs A, smtArgs B with
  | a :: as, b :: bs => do
    let s ← S.find? fun s => decide (smtHead A = .UConst (nm s.name) (s.toDef D).ty)
    let av ← gvar D Γ a
    let bv ← gvar D Γ b
    let ws ← as.mapM (gvar D Γ)
    let dv ← gvar D Γ d
    if as = bs ∧ smtHead A = smtHead B ∧ (!s.prop && tysEqB D (s.params.map Prod.snd)
        (av.2 :: ws.map Prod.snd) && tyEqB D bv.2 av.2 && simpleEq dv.2 .BooleanType) = true then
      some (s, av, bv, ws, dv)
    else none
  | _, _ => none

/-- The witness of a fact `(=> g (or (not (= fa fb)) (or (and (not fa) (and (not fb) (and d
true))) false)))`, where the steps define `fa` and `fb` as applications of a function of `S` to
two variables of the query and to the same variables of the query. -/
def witOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    SmtTerm → Option Wit
  | .imp _ (.or (.not (.eq fa fb))
      (.or (.and (.not fa') (.and (.not fb') (.and d (.Boolean true)))) (.Boolean false))) =>
    if fa' = fa ∧ fb' = fb then
      (defOf r fa).bind fun A => (defOf r fb).bind fun B => witOfDefs D S Γ A B d
    else none
  | _ => none

/-- The witnesses of the facts. -/
def witsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List Wit :=
  (r.facts.map __eo_to_smt).filterMap (witOf r D S Γ)

/-- A witness that two lambdas differ whose applications may fail, where whether their values
differ at the arguments is a step of its own rather than a variable of the query: the function of
failures of their applications, the function that applies them, and the variables of the query of
the two lambdas and of the arguments where they differ. -/
abbrev WitF := Sig × Sig × (Id × Ty) × (Id × Ty) × List (Id × Ty)

/-- The right-hand side of the guarded definition `(=> g (= c rhs))` of the constant `c` among the
steps. -/
def gdefOf (r : TermSteps) (c : SmtTerm) : Option SmtTerm :=
  r.fresh.findSome? fun st => match st with
    | .defineGuarded c' _ rhs => if __eo_to_smt c' = c then some (__eo_to_smt rhs) else none
    | _ => none

/-- The witness of the applications `FA` and `FB` of a function of failures of `S` to two variables
of the query and to the same variables of the query, compared by the applications `A` and `B` of a
function of `S` that applies function values or that is called with their codes. -/
def witFOfDefs (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (FA FB A : SmtTerm) :
    Option WitF :=
  match smtArgs FA, smtArgs FB with
  | a :: as, b :: bs => do
    let s ← S.find? fun s => decide (smtHead FA = .UConst (nm s.name) (s.toDef D).ty)
    let t ← S.find? fun t => decide (smtHead A = .UConst (nm t.name) (t.toDef D).ty)
    let av ← gvar D Γ a
    let bv ← gvar D Γ b
    let ws ← as.mapM (gvar D Γ)
    if as = bs ∧ smtHead FA = smtHead FB ∧ (!s.prop && !t.prop &&
        tysEqB D (s.params.map Prod.snd) (av.2 :: ws.map Prod.snd) &&
        tysEqB D (t.params.map Prod.snd) (av.2 :: ws.map Prod.snd) && tyEqB D bv.2 av.2) = true then
      some (s, t, av, bv, ws)
    else none
  | _, _ => none

/-- The witness of a fact `(=> g (or (not (= fa fb)) (or (and (not fa) (and (not fb) (and d
true))) false)))` of a `Witness` rule with failures, where the steps define `fa` and `fb` as
applications of a function of failures to two variables of the query and to the same variables
of the query, and `d`, under a guard, as `(not (= A B))`, where `A` applies a function value. -/
def witFOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    SmtTerm → Option WitF
  | .imp _ (.or (.not (.eq fa fb))
      (.or (.and (.not fa') (.and (.not fb') (.and d (.Boolean true)))) (.Boolean false))) =>
    if fa' = fa ∧ fb' = fb then
      (defOf r fa).bind fun FA => (defOf r fb).bind fun FB => (gdefOf r d).bind fun δ =>
        match δ with
        | .not (.eq A _) => witFOfDefs D S Γ FA FB A
        | _ => none
    else none
  | _ => none

/-- The witnesses with failures of the facts whose `d` is a step. -/
def witFsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List WitF :=
  (r.facts.map __eo_to_smt).filterMap (witFOf r D S Γ)

/-- Those of `witFsOf` whose function of failures is one of the failures of applications of function
values, or whose function of applications is called with codes. -/
def witFsC (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List WitF :=
  (witFsOf r D S Γ).filter fun w => w.1.fail || !w.2.1.app

/-- The clause of such a witness: where the two lambdas differ, their applications at the
arguments fail differently, or neither fails and their values differ. -/
def witClauseF (D : List Data) (w : WitF) : SmtTerm :=
  let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
  let T := SmtTerm.UConst (nm w.2.1.name) (w.2.1.toDef D).ty
  let args := w.2.2.2.2.map (gconst D)
  let FA := spine F (gconst D w.2.2.1 :: args)
  let FB := spine F (gconst D w.2.2.2.1 :: args)
  let A := spine T (gconst D w.2.2.1 :: args)
  let B := spine T (gconst D w.2.2.2.1 :: args)
  .imp (.not (.eq (gconst D w.2.2.1) (gconst D w.2.2.2.1)))
    (.or (.not (.eq FA FB))
      (.or (.and (.not FA) (.and (.not FB) (.and (.not (.eq A B)) (.Boolean true))))
        (.Boolean false)))

/-- The conjuncts of a conjunction. -/
def conjs : SmtTerm → List SmtTerm
  | .and a b => a :: conjs b
  | t => [t]

/-- A witness that two function values differ, of any two expressions of the query: the function that applies
function values, or their codes, the expressions of the query of the two function values, their type,
and the variables of the query of the arguments where their values differ. -/
structure WitT where
  /-- the function that applies the function values -/
  app : Sig
  /-- the function values -/
  a : Expr
  b : Expr
  /-- their type -/
  ty : Ty
  /-- the arguments -/
  ws : List (Id × Ty)

/-- The expression that the term `t` of a function value reads as: a variable of the query, or an
expression of the query. -/
def sideExpr (r : TermSteps) (D : List Data) (Γ : List (Id × Ty)) (t : SmtTerm) : Expr :=
  match gvar D Γ t with
  | some (y, _) => .Variable y
  | none => back r.tuples (appIds r) t

/-- The term of a function value `e` of the type `T`. -/
def sideT (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (T : Ty) : Expr → SmtTerm
  | .Variable y => gconst D (y, T)
  | e => tr D S Γ e

/-- The expression `e` of the query is of the type `T`. -/
def sideOk (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (T : Ty) : Expr → Bool
  | .Variable y => match Γ.lookup y with
    | some U => tyEqB D U T
    | none => false
  | e => match infer D S Γ e with
    | some k => tyEqB D k.ty T
    | none => false

/-- The condition under which the function values of the witness `w` exist. -/
def witGuard (D : List Data) (w : WitT) : Expr := sideGuard (dataGuard D) w.a w.b

/-- The witness of the applications of the function `h` of `S`, which applies function values or their
codes, to `a` and to `b`, and to the same variables `as` of the query. -/
def witTOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (h a b : SmtTerm)
    (as : List SmtTerm) : Option WitT := do
  let t ← S.find? fun t => decide (h = .UConst (nm t.name) (t.toDef D).ty)
  let ws ← as.mapM (gvar D Γ)
  match t.params with
  | (_, T) :: ps =>
    let w : WitT := ⟨t, sideExpr r D Γ a, sideExpr r D Γ b, T, ws⟩
    if (!t.prop && tysEqB D (ps.map Prod.snd) (ws.map Prod.snd) && sideOk D S Γ T w.a &&
        sideOk D S Γ T w.b && sideOk D S Γ .BooleanType (witGuard D w)) = true then some w else none
  | [] => none

/-- The literals that hold where the literal `g` does, through the definitions of the steps, at most
`n` deep. -/
def underLits (r : TermSteps) : Nat → SmtTerm → List SmtTerm
  | 0, g => [g]
  | n + 1, g => g :: match defOf r g with
    | some G => (conjs G).flatMap (underLits r n)
    | none => match g with
      | .and _ _ => (conjs g).flatMap (underLits r n)
      | _ => []

/-- The application `t` with the applications and the constants that the steps define its arguments as in their place, also
in arguments that are applications themselves, `n` deep at most,
but for those that `known` says that the query has variables for. -/
def inlineArgs (r : TermSteps) (known : SmtTerm → Bool) : Nat → SmtTerm → SmtTerm
  | n + 1, .Apply f a =>
    .Apply (inlineArgs r known (n + 1) f) (if known a then a else match defOf r a with
      | some (.Apply g b) => inlineArgs r known n (.Apply g b)
      | some (.UConst s T) => .UConst s T
      | _ => match a with
        | .Apply g b => inlineArgs r known n (.Apply g b)
        | _ => a)
  | _, t => t

/-- The terms that the facts say equal to the constant `t` where the literals `G` hold, `t`, and what a step
defines it as, such as the call of the function that lifts a lambda, whose arguments may be such constants too. -/
def eqSides (r : TermSteps) (D : List Data) (Γ : List (Id × Ty)) (G : List SmtTerm) (t : SmtTerm) : List SmtTerm :=
  t :: (defOf r t).toList.map (inlineArgs r (fun a => (gvar D Γ a).isSome) 4) ++ if (asConst t).isNone then [] else (r.facts.map __eo_to_smt).filterMap fun φ => match φ with
    | .imp g (.eq u v) =>
      if (conjs g).all fun c => G.any fun d => decide (c = d) then
        if v = t then some u else if u = t then some v else none
      else none
    | _ => none

/-- The constant of whether the values of the applications differ in the conclusion of a `Witness` rule:
all of it where no application fails, and otherwise as `witFOf` reads it. -/
def differOf : SmtTerm → SmtTerm
  | .or (.not (.eq _ _)) (.or (.and _ (.and _ (.and d (.Boolean true)))) (.Boolean false)) => d
  | d => d

/-- The witnesses of a fact `(=> g d)` of a `Witness` rule, where applications may fail or not (`differOf`):
the steps define `d`, under a guard, as `(not (= A B))`, where `A` and `B` apply two function values to the same variables of
the query. A function value that a constant names may also be read as one that it equals where `g`
holds. -/
def witsTOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    SmtTerm → List WitT
  | .imp g d => match gdefOf r (differOf d) with
    | some (.not (.eq A B)) => match smtArgs A, smtArgs B with
      | a :: as, b :: bs =>
        if as = bs ∧ smtHead A = smtHead B then
          let G := underLits r 10 g
          (eqSides r D Γ G a).flatMap fun a' => (eqSides r D Γ G b).filterMap fun b' =>
            if a' = b' then none else witTOf r D S Γ (smtHead A) a' b' as
        else []
      | _, _ => []
    | _ => []
  | _ => []

/-- The witnesses of the facts whose `d` is a step (`witsTOf`). -/
def witTsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List WitT :=
  (r.facts.map __eo_to_smt).flatMap (witsTOf r D S Γ)

/-- The clause `c` where the condition `g` holds. -/
def underGuard (g c : SmtTerm) : SmtTerm :=
  if g = .Boolean true then c else if __smtx_typeof c = .Bool then .imp g c else .Boolean true

/-- The clause of such a witness where no application fails: where the two function values exist
(`witGuard`) and differ, their values at the arguments do. -/
def witClauseT (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : WitT) : SmtTerm :=
  let T := SmtTerm.UConst (nm w.app.name) (w.app.toDef D).ty
  let args := w.ws.map (gconst D)
  let a := sideT D S Γ w.ty w.a
  let b := sideT D S Γ w.ty w.b
  underGuard (sideT D S Γ .BooleanType (witGuard D w))
    (.imp (.not (.eq a b)) (.not (.eq (spine T (a :: args)) (spine T (b :: args)))))

/-- The clause of a witness in terms of the constants `fa` and `fb` of the applications, where
they are those applications. -/
def witClauseC (D : List Data) (w : Wit) (fa fb : SmtTerm) : SmtTerm :=
  let F := SmtTerm.UConst (nm w.1.name) (w.1.toDef D).ty
  let A := spine F (gconst D w.2.1 :: w.2.2.2.1.map (gconst D))
  let B := spine F (gconst D w.2.2.1 :: w.2.2.2.1.map (gconst D))
  .imp (.and (.eq fa A) (.and (.eq fb B) (.not (.eq (gconst D w.2.1) (gconst D w.2.2.1)))))
    (.or (.not (.eq fa fb))
      (.or (.and (.not fa) (.and (.not fb) (.and (gconst D w.2.2.2.2) (.Boolean true))))
        (.Boolean false)))

/-- The witnesses of the facts, with the constants of their applications. -/
def witConstsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List (Wit × SmtTerm × SmtTerm) :=
  (r.facts.map __eo_to_smt).filterMap fun φ => match φ with
    | .imp _ (.or (.not (.eq fa fb)) _) =>
      if __smtx_typeof fa = .Bool ∧ __smtx_typeof fb = .Bool then
        (witOf r D S Γ φ).map fun w => (w, fa, fb)
      else none
    | _ => none

/-- The Boolean of a Boolean literal. -/
def litB : Expr → Option Bool
  | .BooleanLiteral c => some c
  | _ => none

/-- The applications of variables at Boolean literals whose values `e` needs: those of its
equalities. -/
def boolApps : Expr → List (Id × List Bool)
  | .Equals a b => boolApps a ++ boolApps b
  | .Application (.Variable f) es =>
    match es.mapM litB with
    | some cs => [(f, cs)]
    | none => []
  | _ => []

/-- `boolApps` of the conjuncts of a conjunction, or of the expression. -/
def boolAppsT : Expr → List (Id × List Bool)
  | .And es => es.flatMap boolApps
  | e => boolApps e

/-- An application of a variable of the query of function values at Boolean literals that a
constraint of the query needs, which compares no function values, with the function of `S` that
says where such applications fail. -/
abbrev AppOk := Sig × (Id × Ty) × List Bool

/-- The applications of `AppOk` of the constraints of the query. -/
def appOksOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : List AppOk :=
  (queryOf r.tuples (appIds r) r.query).flatMap fun q =>
    (boolAppsT q).filterMap fun (f, cs) => do
      let T ← Γ.lookup f
      let s ← S.find? fun s => s.fail &&
        tysEqB D (s.params.map Prod.snd) (T :: cs.map fun _ => .BooleanType)
      pure (s, (f, T), cs)

/-- The clause of such an application: it doesn't fail. -/
def appOkClause (D : List Data) (a : AppOk) : SmtTerm :=
  .not (spine (.UConst (nm a.1.name) (a.1.toDef D).ty)
    (gconst D a.2.1 :: a.2.2.map .Boolean))

/-- The clauses of the witnesses with failures, where `wit` asks for them: these hold where the values of the
variables of the witnesses are witnesses (`WitsV`). -/
def witClausesV (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (wit : Bool) : List SmtTerm :=
  if wit then
    (appOksOf r D S Γ).map (appOkClause D) ++
    (witFsC r D S Γ).map (witClauseF D)
  else []

/-- `o` is the type `T` of integers or of Booleans. -/
def tyIs : Option Ty → Ty → Bool
  | some .IntegerType, .IntegerType | some .BooleanType, .BooleanType => true
  | _, _ => false

/-- `u` is a term of the sort of `T`, the type of integers or of Booleans. -/
def argOk (T : Ty) (u : SmtTerm) : Bool :=
  match T with
  | .IntegerType => decide (__smtx_typeof u = .Int)
  | .BooleanType => decide (__smtx_typeof u = .Bool)
  | _ => false

/-- `u` is a literal of the bit vectors of the type `T`. -/
def argBv (T : Ty) (u : SmtTerm) : Bool :=
  match T, u with
  | .BVType _ w, .Binary w' x => decide (w' = w ∧ 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat)
  | _, _ => false

/-- `argOk`, a literal of bit vectors (`argBv`), or `u` is the constant of a variable of the query
`Γ` of the type `T`: a function value that the query names is an argument too. -/
def argOkV (D : List Data) (Γ : List (Id × Ty)) (T : Ty) (u : SmtTerm) : Bool :=
  argOk T u || argBv T u || Γ.any fun q => decide (u = .UConst (nm q.1) (trT D T)) &&
    match Γ.lookup q.1 with
    | some T' => tyEqB D T' T
    | none => false

/-- The clause of the application `t` of a function of `eqs` whose body is an assumption `c` of
a body `a`, pure expressions of its parameters, to terms of the types of its parameters: where
`c` holds at the terms, the application is `a` at the terms. -/
def callClause (D : List Data) (eqs : List Equation) (t : SmtTerm) : Option SmtTerm :=
  match eqs.find? fun e =>
      decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) with
  | some e =>
    match bodyOf e with
    | .Assume c a =>
      let ps := (sigOf e).params
      let ts := smtArgs t
      let σ := (ps.map Prod.fst).zip ts
      if ps.length = ts.length ∧ (ps.zip ts).all (fun q => argOk q.1.2 q.2) ∧
          tyIs (pTy ps c) .BooleanType ∧ (pTy ps a).isSome ∧ e.refs = [] then
        some (.imp (trF σ c)
          (.eq (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) ts) (trF σ a)))
      else none
    | _ => none
  | none => none

/-- The clauses of the applications in the facts of functions of an assumption. -/
def callClauses (r : TermSteps) (D : List Data) : List SmtTerm :=
  ((r.facts.map __eo_to_smt).flatMap appTerms).eraseDups.filterMap (callClause D (funEqs r))

/-- The clause of whether the application of the function of failures of the witness `w` to the
lambda `lv` and the arguments of the witness fails, where the equation `e` of the lambda has a
body that calls a function of `eqs` whose body is an assumption `c` of a body, pure expressions,
with pure arguments: it fails where `c` is false at the arguments. -/
def failClause (D : List Data) (eqs : List Equation) (w : Wit) (lv : Id × Ty) (e : Equation) :
    Option SmtTerm :=
  let us := gconst D lv :: w.2.2.2.1.map (gconst D)
  let ps := (sigOf e).params
  let σ := (ps.map Prod.fst).zip us
  match bodyOf e with
  | .FunctionInvocation f tps args =>
    match eqs.find? fun ef => (sigOf ef).name == f with
    | some ef =>
      match bodyOf ef with
      | .Assume c a =>
        let qs := (sigOf ef).params
        if tps.isEmpty ∧ simpleEq lv.2 .IntegerType ∧ e.params.head? = some (nm lv.1, .Int) ∧
            simpleEqs (ps.map Prod.snd) (w.1.params.map Prod.snd) ∧
            simpleEqs (w.1.params.map Prod.snd) (lv.2 :: w.2.2.2.1.map Prod.snd) ∧
            qs.length = args.length ∧ (qs.zip args).all (fun q => tyIs (pTy ps q.2) q.1.2) ∧
            tyIs (pTy qs c) .BooleanType ∧ (pTy qs a).isSome ∧ ef.refs = [] then
          some (.eq (spine (.UConst (nm w.1.name) (w.1.toDef D).ty) us)
            (.not (trF ((qs.map Prod.fst).zip (args.map (trF σ))) c)))
        else none
      | _ => none
    | none => none
  | _ => none

/-- The equation `e` of the applications of the lambda `lv` of the witness `w` at the arguments of
the witness, which holds unless the function of failures of the witness says that the application
fails. -/
def lamFailClause (D : List Data) (w : Wit) (lv : Id × Ty) (e : Equation) : Option SmtTerm :=
  let us := gconst D lv :: w.2.2.2.1.map (gconst D)
  if (simpleEq lv.2 .IntegerType && decide (e.params.head? = some (nm lv.1, .Int)) &&
      simpleEqs ((sigOf e).params.map Prod.snd) (w.1.params.map Prod.snd) &&
      simpleEqs (w.1.params.map Prod.snd) (lv.2 :: w.2.2.2.1.map Prod.snd) &&
      paramsB e.params us && noBinder (__eo_to_smt e.term)) = true then
    some (.imp (.not (spine (.UConst (nm w.1.name) (w.1.toDef D).ty) us))
      (substSmt (bindParams e.params us) (__eo_to_smt e.term)))
  else none

/-- The clauses of the failures of the applications of the witnesses to their lambdas, and their
equations where they don't fail. -/
def failClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ls : List Equation) : List SmtTerm :=
  (witsOf r D S Γ).flatMap fun w => [w.2.1, w.2.2.1].flatMap fun lv =>
    Ls.filterMap (failClause D (funEqs r) w lv) ++ Ls.filterMap (lamFailClause D w lv)

/-- The functions of failures: those of the witnesses. -/
def failFnsOf (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List SmtTerm :=
  (witsOf r D S Γ).map fun w => .UConst (nm w.1.name) (w.1.toDef D).ty

/-- The clause of the application of a function of failures to the lambda of the equation `e` of
`LamClos`, a variable of the query, and the arguments of the application `t` of that function to
a function value, of the sorts of integers and Booleans: it is the failure term (`failT`) of the
body of the lambda at the arguments, which is true exactly where the body has no value. -/
def closFailClause (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm) (Γ Γe : List (Id × Ty)) (e : Equation) (t : SmtTerm) : Option SmtTerm :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    if (S.any (fun sF => sF.fail && decide (smtHead t = .UConst (nm sF.name) (sF.toDef D).ty) &&
          tysBeq (sF.params.map Prod.snd) ((sigOf e).params.map Prod.snd)) &&
        paramsB e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail) &&
        decide (xs.length = (smtArgs t).tail.length) &&
        (xs.zip (smtArgs t).tail).all (fun q => argOkV D Γ q.1.2 q.2)) = true then
      match failT D S call (app xs) (xs ++ Γe) (bodyOf e) with
      | some ft =>
        if noBinder ft = true then
          some (.eq (spine (smtHead t) (.UConst (nm c) (trT D C) :: (smtArgs t).tail))
            (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail)) ft))
        else none
      | none => none
    else none
  | [] => none

/-- The equation `φ` of an application whose first argument is `c`, with what it says of `t`, the
same application at a first argument `u`, where `c` and `u` are the same integer. -/
def guardedAtEq (t : SmtTerm) : SmtTerm → List SmtTerm
  | .eq l r =>
    match smtArgs l, smtArgs t with
    | c :: _cs, u :: us =>
      if (decide (spine (smtHead t) (u :: us) = t) && decide (l = spine (smtHead t) (c :: us)) &&
          plainHead (smtHead t) && decide (__smtx_typeof c = .Int) &&
          decide (__smtx_typeof u = .Int)) = true then
        [.eq l r, .imp (.eq c u) (.eq t r), .imp (.eq u c) (.eq t r)]
      else [.eq l r]
    | _, _ => [.eq l r]
  | φ => [φ]

/-- `guardedAtEq`, also of an equation that holds unless `F` does, `(or F (= l r))`: what it says
of `t` holds unless `F` does. -/
def guardedAt (t : SmtTerm) : SmtTerm → List SmtTerm
  | .or F (.eq l r) => (guardedAtEq t (.eq l r)).map (.or F ·)
  | φ => guardedAtEq t φ

/-- The clauses of the applications of the functions of failures to the lambdas of `Lc`, among
the definitions of the steps and the applications in the facts, and what they say of the
applications to a function value that is one of these lambdas (`guardedAt`). -/
def closFailClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms).filter
      fun t => S.any fun sF =>
        sF.fail && decide (smtHead t = .UConst (nm sF.name) (sF.toDef D).ty)).eraseDups.flatMap
    fun t => ((lamCtxs Γ Lc).filterMap fun q => closFailClause D S
      (failK D S (failBodies r) ((funEqs r).length + 1))
      (lamAppOf D S (failK D S (failBodies r) ((funEqs r).length + 1)) Γ Lc) Γ q.2 q.1
        t).flatMap (guardedAt t)

/-- The failure term `t` is false as it is written: a disjunction of `false`. -/
def trivF : SmtTerm → Bool
  | .Boolean false => true
  | .or a b => trivF a && trivF b
  | _ => false

/-- The clause of the value of the application `t` of the dispatcher to the lambda of the
equation `e`: the application is the body of the lambda at the arguments, or the body fails
there, which is left out where its failure term is false as it is written. -/
def closValClause (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm) (Γ Γe : List (Id × Ty)) (e : Equation) (t : SmtTerm) : Option SmtTerm :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    if (decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
        paramsB e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail) &&
        decide (xs.length = (smtArgs t).tail.length) &&
        (xs.zip (smtArgs t).tail).all (fun q => argOkV D Γ q.1.2 q.2)) = true then
      match failT D S call (app xs) (xs ++ Γe) (bodyOf e) with
      | some ft =>
        if (noBinder ft && noBinder (tr D S (xs ++ Γe) (bodyOf e))) = true then
          let σ := bindParams e.params (.UConst (nm c) (trT D C) :: (smtArgs t).tail)
          let eq := SmtTerm.eq (spine (smtHead t) (.UConst (nm c) (trT D C) :: (smtArgs t).tail))
            (substSmt σ (tr D S (xs ++ Γe) (bodyOf e)))
          some (if trivF ft then eq else .or (substSmt σ ft) eq)
        else none
      | none => none
    else none
  | [] => none

/-- The clauses of the values of the applications of the dispatchers to the lambdas of `Lc`, among
the definitions of the steps and the applications in the facts, and what they say of the
applications to a function value that is one of these lambdas (`guardedAt`). -/
def closValClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups.flatMap
    fun t => ((lamCtxs Γ Lc).filterMap fun q => closValClause D S
      (failK D S (failBodies r) ((funEqs r).length + 1))
      (lamAppOf D S (failK D S (failBodies r) ((funEqs r).length + 1)) Γ Lc) Γ q.2 q.1
        t).flatMap (guardedAt t)

/-- The term and the type of an atom of the body of a lambda with the parameters `ps`: a literal of
the integers or the Booleans, or a variable of the query `Γ` of one of these types that is no
parameter. -/
def lamAtom (D : List Data) (Γ : List (Id × Ty)) (ps : List Id) : Expr → Option (SmtTerm × Ty)
  | .IntegerLiteral i => some (.Numeral i, .IntegerType)
  | .BooleanLiteral b => some (.Boolean b, .BooleanType)
  | .Variable x =>
    if x ∈ ps then none
    else match Γ.lookup x with
      | some .IntegerType => some (.UConst (nm x) (trT D .IntegerType), .IntegerType)
      | some .BooleanType => some (.UConst (nm x) (trT D .BooleanType), .BooleanType)
      | _ => none
  | _ => none

/-- A literal of the integers or the Booleans. -/
def litE : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | _ => false

/-- What a pair of atoms where the bodies of two lambdas with the parameters `ps1` and `ps2` part
asks: the equality of their terms, where they are of the same type, or nothing where their terms
are the same. Two different literals are refused: the clause would hold for want of a premise. -/
def lamPairAtoms (D : List Data) (Γ : List (Id × Ty)) (ps1 ps2 : List Id) (p : Expr × Expr) :
    Option (List SmtTerm) :=
  match lamAtom D Γ ps1 p.1, lamAtom D Γ ps2 p.2 with
  | some (ta, A), some (tb, B) =>
    if simpleEq A B = true then
      if ta = tb then some []
      else if (litE p.1 && litE p.2) = true then none
      else some [.eq ta tb]
    else none
  | _, _ => none

/-- What a pair of leaves where the bodies of two lambdas with the parameters `ps1` and `ps2`
part asks: nothing for parameters at the same position, that of `lamPairAtoms` for atoms, and the
pair is refused otherwise. -/
def lamPair (D : List Data) (Γ : List (Id × Ty)) (ps1 ps2 : List Id) (p : Expr × Expr) :
    Option (List SmtTerm) :=
  match p with
  | (.Variable x, .Variable y) =>
    if (x, y) ∈ ps1.zip ps2 then some [] else lamPairAtoms D Γ ps1 ps2 p
  | _ => lamPairAtoms D Γ ps1 ps2 p

/-- The clause of the equality of the lambdas of the equations `e1` and `e2` of one dispatcher:
their bodies are the same up to their parameters, at the same positions, and to atoms (`lamAtom`,
`lamPair`), so the two closures have the same results at every argument and fuel where these atoms
have the same values, and are then the same function value where the coding gives such closures
one integer (`AppExt`). The clause says that the lambdas are equal where the atoms where the
bodies part are. -/
def lamEqClause (D : List Data) (Γ : List (Id × Ty)) (e1 e2 : Equation) : Option SmtTerm :=
  match (sigOf e1).params, (sigOf e2).params with
  | (c1, C1) :: xs1, (c2, C2) :: xs2 =>
    if (decide ((sigOf e1).name = (sigOf e2).name) && tyEqB D C1 C2 &&
        tysEqB D (xs1.map Prod.snd) (xs2.map Prod.snd)) = true then
      match Inox.SameUpTo.pairsE 1000 (bodyOf e1) (bodyOf e2) with
      | some L =>
        if (L.all fun p => (lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p).isSome) = true then
          let eqs := (L.flatMap fun p =>
            (lamPair D Γ (xs1.map Prod.fst) (xs2.map Prod.fst) p).getD []).eraseDups
          let concl := SmtTerm.eq (.UConst (nm c1) (trT D C1)) (.UConst (nm c2) (trT D C2))
          some (if eqs.isEmpty then concl else .imp (andT eqs) concl)
        else none
      | none => none
    else none
  | _, _ => none

/-- The conclusion of a clause: that of an implication, or the clause. -/
def conclOf : SmtTerm → SmtTerm
  | .imp _ q => q
  | t => t

/-- The clauses of the equalities of the lambdas of `Lc` (`lamEqClause`) that conclude what one of
the facts `fs` concludes, where the check reads function values as the coding by their values does
(`wit`): the theorems then ask that coding of them (`AppExts`) only where a fact needs one. -/
def lamEqClauses (D : List Data) (Γ : List (Id × Ty)) (Lc : List Equation) (wit : Bool)
    (fs : List SmtTerm) : List SmtTerm :=
  if wit then
    (Lc.flatMap fun e1 => Lc.filterMap fun e2 => lamEqClause D Γ e1 e2).filter fun c =>
      fs.any fun f => conclOf f == conclOf c
  else []

/-- The clause that the body of the lambda of the equation `e` has a value at the arguments of the
application `t` of the dispatcher, where `g` is true: the literals `K` that `g` makes known make
the function value of `t` the lambda, and evaluation goes through `t` under them (`reached`), so
the application has a value, and so has the body of the lambda there, whose failure term is then
false. The clause has the failure term reduced, so that it makes its literals known, and nothing
is said where the failure term is false as it is written. -/
def closHoldClause (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (app : List (Id × Ty) → Id → List SmtTerm → Option SmtTerm) (Γe : List (Id × Ty)) (reached : SmtTerm → Bool) (K : List (SmtTerm × Bool)) (g : SmtTerm)
    (e : Equation) (t : SmtTerm) : Option SmtTerm :=
  match (sigOf e).params, smtArgs t with
  | (c, C) :: xs, u :: us =>
    if (decide (__smtx_typeof g = .Bool) &&
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) &&
        paramsB e.params (.UConst (nm c) (trT D C) :: us) &&
        (decide (u = .UConst (nm c) (trT D C)) ||
          decide (known K (.eq (.UConst (nm c) (trT D C)) u) = some true) ||
          decide (known K (.eq u (.UConst (nm c) (trT D C))) = some true))) = true then
      match failT D S call (app xs) (xs ++ Γe) (bodyOf e) with
      | some ft =>
        if (noBinder ft && !trivF ft &&
            decide (__smtx_typeof
              (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft) = .Bool) &&
            reached t) = true then
          some (.imp g (.not
            (red [] (substSmt (bindParams e.params (.UConst (nm c) (trT D C) :: us)) ft))))
        else none
      | none => none
    else none
  | _, _ => none

/-- The guards of the facts: the premises of those that are implications. -/
def factGuards (r : TermSteps) : List SmtTerm :=
  ((r.facts.map __eo_to_smt).filterMap fun φ => match φ with
    | .imp g _ => some g
    | _ => none).eraseDups

/-- The clauses that the bodies of the lambdas of `Lc` have values at the applications of the
dispatchers that evaluation goes through (`closHoldClause`), under no guard, or under the guards of
the facts for those that evaluation doesn't go through otherwise. -/
def closHoldClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else
    let ts := (((pathsOf r).defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms ++
        (r.base.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups
    let under (g : SmtTerm) : List SmtTerm :=
      let K := (pathsOf r).under g
      ts.flatMap fun t => (lamCtxs Γ Lc).filterMap fun q =>
        closHoldClause D S
          (failK D S (failBodies r) ((funEqs r).length + 1))
          (lamAppOf D S (failK D S (failBodies r) ((funEqs r).length + 1)) Γ Lc) q.2
          (reachedBy (pathsOf r).eqs (pathsOf r).base (pathsOf r).alls (guardedCalls r) K) K g q.1 t
    let U := under (.Boolean true)
    U ++ (factGuards r).flatMap fun g => (under g).filter fun c => match c with
      | .imp _ q => !U.contains (.imp (.Boolean true) q)
      | _ => true

/-- `closHoldClauses`, reading the paths, the guarded calls and the failure conditions of the
steps once and not at each application. -/
def closHoldClausesOnce (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else
    let p := pathsOf r
    let J := guardedCalls r
    let fk := failK D S (failBodies r) ((funEqs r).length + 1)
    let ts := ((p.defs.map Prod.snd ++ (r.facts.map __eo_to_smt).flatMap appTerms ++
        (r.base.map __eo_to_smt).flatMap appTerms).filter
      fun t => Lc.any fun e =>
        decide (smtHead t = .UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)).eraseDups
    let under (g : SmtTerm) : List SmtTerm :=
      let K := p.under g
      let reached := reachedBy p.eqs p.base p.alls J K
      ts.flatMap fun t => (lamCtxs Γ Lc).filterMap fun q =>
        closHoldClause D S fk (lamAppOf D S fk Γ Lc) q.2 reached K g q.1 t
    let U := under (.Boolean true)
    U ++ (factGuards r).flatMap fun g => (under g).filter fun c => match c with
      | .imp _ q => !U.contains (.imp (.Boolean true) q)
      | _ => true

omit [FunTyping] [FunCodes] in
@[csimp] theorem closHoldClauses_eq_once : @closHoldClauses = @closHoldClausesOnce := rfl

/-- `callClauses`, where the check takes the lambdas of `Lc` as the closures of their bodies:
their bodies may call the functions of an assumption. -/
def closCallClauses (r : TermSteps) (D : List Data) (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then [] else callClauses r D

/-- Whether the closure of the body `b` with the parameters `ps` captures the variable `y`: it
occurs free in the body (`occursFree`) and is no parameter (`Captures`). -/
def capturesB (ps : List (Id × Ty)) (b : Expr) (y : Id) : Bool :=
  !(ps.any fun p => decide (p.1 = y)) && occursFree y b

/-- Whether `T` is a function type. -/
def isFnTyB : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- The clause that the function value of the variable `y` of the query, which the body of the
lambda of the equation `e` captures, comes before the lambda in the orders `o` and `o'` of their
types: `(< (o y) (o' l))`, where `l` is the variable of the lambda. -/
def ordClause (D : List Data) (Γ : List (Id × Ty)) (e : Equation) (o o' : Sig) (y : Id) :
    Option SmtTerm :=
  match (sigOf e).params, o.params, o'.params, Γ.lookup y with
  | (l, L) :: xs, [(_, T)], [(_, T')], some Y =>
    if o.ord && o'.ord && tyBeq T Y && tyBeq T' L && isFnTyB Y && isFnTyB L &&
        capturesB xs (bodyOf e) y then
      some (.lt (.Apply (.UConst (nm o.name) (o.toDef D).ty) (.UConst (nm y) (trT D Y)))
        (.Apply (.UConst (nm o'.name) (o'.toDef D).ty) (.UConst (nm l) (trT D L))))
    else none
  | _, _, _, _ => none

/-- The clauses that the facts `(=> g (< (o y) (o' l)))` that order the captures of the lambdas
of `Lc` follow from (`ordClause`): the function values of the variables of the query that a lambda
captures come before it. -/
def ordClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Lc : List Equation) : List SmtTerm :=
  if Lc.isEmpty then []
  else (r.facts.map __eo_to_smt).flatMap fun φ => match φ with
    | .imp _ (.lt (.Apply (.UConst so _) (.UConst sy _)) (.Apply (.UConst so' _) (.UConst sl _))) =>
      (S.filter fun o => o.ord && decide (nm o.name = so)).flatMap fun o =>
        (S.filter fun o' => o'.ord && decide (nm o'.name = so')).flatMap fun o' =>
          (Γ.filter fun p => decide (nm p.1 = sy)).flatMap fun p =>
            (Lc.filter fun e => match (sigOf e).params with
              | (l, _) :: _ => decide (nm l = sl)
              | [] => false).filterMap fun e => ordClause D Γ e o o' p.1
    | _ => []

/-- The clauses about the applications of lambdas: they don't fail where their bodies can't, and
the witnesses. -/
def lamClauses (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Ls : List Equation) : List SmtTerm :=
  if Ls.isEmpty then []
  else noFailClauses r D S Γ Ls (failFnsOf r D S Γ) ++ (witsOf r D S Γ).map (witClause D) ++
    (witConstsOf r D S Γ).map (fun (w, fa, fb) => witClauseC D w fa fb) ++
    failClauses r D S Γ Ls ++ callClauses r D

set_option linter.internalConstructors false in
/-- `ψ` is an instance of `Q`, a quantifier of one variable, at a variable of the query `Γ` of the
type of the variable of `Q`. -/
def varInst (D : List Data) (Γ : List (Id × Ty)) (Q ψ : Term) : Bool :=
  match Q with
  | .Apply (.Apply (.UOp .forall)
      (.Apply (.Apply .__eo_List_cons (.Var (.String _) T)) .__eo_List_nil)) _ =>
    Inox.Instantiate.instanceOf Q ψ &&
      match Inox.Instantiate.instTerm Q ψ, tyOfD D (__eo_to_smt_type T) with
      | some u, some A => Γ.any fun p => match Γ.lookup p.1 with
        | some B => simpleEq B A && decide (__eo_to_smt u = .UConst (nm p.1) (trT D A))
        | none => false
      | _, _ => false
  | _ => false

/-- `varInst`, maybe implied by a Boolean `τ`, `(=> τ φ)`. -/
def varInstW (D : List Data) (Γ : List (Id × Ty)) (Q ψ : Term) : Bool :=
  varInst D Γ Q ψ || match impOf ψ with
    | some (τ, φ) => decide (__smtx_typeof (__eo_to_smt τ) = .Bool) && varInst D Γ Q φ
    | none => false

/-- The failure term (`failT`) of the body of the quantifier `p` of one parameter, with the term
`u` for the parameter, where `B` gives the bodies of the functions that the body calls. -/
def failAt (D : List Data) (S : List Sig) (B : List (Sig × Expr)) (Γ : List (Id × Ty))
    (p : Expr) (u : SmtTerm) : Option SmtTerm :=
  match p with
  | .Forall [.Param x T] b =>
    (failT D S (failK D S B (B.length + 1)) (fun _ _ => none) ((x, T) :: Γ) b).bind fun ft =>
      if noBinder ft then some (substSmt (bindParams (ptys D [(x, T)]) [u]) ft) else none
  | _ => none

/-- `ψ` is `(or φ l)`, where `φ` is the instance of the quantifier `Q` at a variable of the query
of the type of its parameter (`varInst`), and where, for each quantifier that the expression `q`
of the query assumes, whose term is `Q` and whose body may get stuck, the failure term of the body
at that variable (`failAt`) implies `l` by the clauses `C` under the literals `K`: the instance
holds where the body has a value, and its failure term where it has none. -/
def orFailInst (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (B : List (Sig × Expr))
    (C : List SmtTerm) (K : List (SmtTerm × Bool)) (q : Expr) (Q ψ : Term) : Bool :=
  match ψ with
  | .Apply (.Apply (.UOp .or) φ) l =>
    decide (__smtx_typeof (__eo_to_smt φ) = .Bool) && decide (__smtx_typeof (__eo_to_smt l) = .Bool) &&
    varInst D Γ Q φ && match Inox.Instantiate.instTerm Q φ with
    | some u => (qForalls q).all fun p =>
        !decide (tr D S Γ p = __eo_to_smt Q) || fsafeB D S Γ p ||
          match failAt D S B Γ p (__eo_to_smt u) with
          | some f => entailedBy [] C K (.imp f (__eo_to_smt l))
          | none => false
    | none => false
  | _ => false

/-- `orFailInst`, maybe implied by a Boolean `τ`, `(=> τ ψ)`. -/
def orFailInstW (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (B : List (Sig × Expr))
    (C : List SmtTerm) (K : List (SmtTerm × Bool)) (q : Expr) (Q ψ : Term) : Bool :=
  orFailInst D S Γ B C K q Q ψ || match impOf ψ with
    | some (τ, φ) => decide (__smtx_typeof (__eo_to_smt τ) = .Bool) && orFailInst D S Γ B C K q Q φ
    | none => false

/-- `t` is `(=> g ψ)`, where `ψ` is an instance "body or failure" (`orFailInstW`) of a universal
quantifier `Q` of `Qs` that is an assumption that the evaluation of an expression of the query
`qs` goes through, under the literals that `g` makes known, by the clauses `C`. -/
def Paths.orFailQuery (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (Qs : List Term) (B : List (Sig × Expr)) (C : List SmtTerm) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) ψ =>
    decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
      let K := p.under (__eo_to_smt g)
      Qs.any fun Q => qs.any fun q =>
        assumesW D S Γ (fun t => t) K (__eo_to_smt Q) q && orFailInstW D S Γ B C K q Q ψ
  | _ => false

/-- `t` is `(=> g ψ)`, where `ψ` is an instance of a universal quantifier `Q` of `Qs` that is an
assumption that the evaluation of an expression of the query `qs` goes through, under the literals
that `g` makes known, whose quantifiers of that term can't get stuck (`qSafeB`), maybe implied by
the typing of its terms (`instanceOfW`). Where the program
has the refinements `R`, the instance is at a ground term of a value of the program
(`groundInstW`), or, where the variables of the query are of their types in the program
(`typed`), at a variable of the query (`varInstW`). -/
def Paths.instQuery (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (qs : List Expr) (Qs : List Term) (R : List Refinement) (typed : Bool) : Term → Bool
  | .Apply (.Apply (.UOp .imp) g) ψ =>
    decide (__smtx_typeof (__eo_to_smt g) = .Bool) &&
      decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
      Qs.any fun Q => (R.isEmpty && qNoReal (__eo_to_smt Q) && instanceOfW Q ψ ||
          groundInstW D R Q ψ ||
          typed && varInstW D Γ Q ψ) &&
        qs.any fun q => assumesW D S Γ (fun t => t)
          (p.under (__eo_to_smt g)) (__eo_to_smt Q) q && qSafeB D S Γ q (__eo_to_smt Q)
  | _ => false

/-- The fact `t` holds where the calls that evaluation goes through have values: it holds without
the defining equations, or it is, as it is or as the clause of an instance of a template, an
instance of a defining equation whose guard guards its call, or an assumption of a call whose
guard holds, or one of the query, in the program with the refinements `R`. -/
def reachedCovered0T (r : TermSteps) (R : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (Ls : List Equation := []) (Lc : List Equation := []) : Term → Bool :=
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
  let inst := Std.HashSet.ofList (sub.map Prod.fst)
  let Qs := Inox.Instantiate.quantifiers r.query
  let iq := fun t => p.instQuery D S Γ qs Qs R typed t ||
    typed && p.orFailQuery D S Γ qs Qs (((funEqs r).filter fun e => e.unfolds).map fun e => (sigOf e, bodyOf e))
      ((extend r.base r.fresh).map __eo_to_smt) t
  let instE := Std.HashSet.ofList (((substitutedE r ++ foldedE r).filter fun q =>
    decide (__eo_to_smt q.2.2 = q.2.1) && iq q.2.2).map (·.1))
  fun t => ({ r with equations := [] } : TermSteps).covered t || ok (__eo_to_smt t) ||
    inst.contains t || iq t || instE.contains t

/-- The disjunction of the terms `bs`. -/
def orAll : List SmtTerm → SmtTerm
  | [] => .Boolean false
  | b :: bs => .or b (orAll bs)

/-- The disjunction of Booleans is a Boolean, and true where one of them is. -/
theorem eval_orAll {M : SmtModel} : ∀ bs : List SmtTerm,
    (∀ b ∈ bs, ∃ v, __smtx_model_eval M b = SmtValue.Boolean v) →
    ∃ v, __smtx_model_eval M (orAll bs) = SmtValue.Boolean v ∧
      ((∃ b ∈ bs, __smtx_model_eval M b = SmtValue.Boolean true) → v = true)
  | [], _ => ⟨false, by simp [orAll, __smtx_model_eval], by rintro ⟨b, hb, _⟩; cases hb⟩
  | b :: bs, h => by
    obtain ⟨vb, hvb⟩ := h b List.mem_cons_self
    obtain ⟨v, hv, hv'⟩ := eval_orAll bs fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨vb || v, ?_, ?_⟩
    · simp only [orAll, __smtx_model_eval, hvb, hv]
      cases vb <;> cases v <;> rfl
    · rintro ⟨x, hx, hxv⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hvb] at hxv
        cases hxv
        rfl
      · rw [hv' ⟨x, hx, hxv⟩]
        cases vb <;> rfl

/-- What the models of the steps have that their clauses don't say (`Step.Only`), as clauses. The
disjunctions `(or g c)` of the guarded definitions `(=> g (= c rhs))` of Booleans: the constant is
true where the guard is false, and so `c` itself when `rhs` is `true`. The implications
`(=> c (or b ...))` of the targets `c` of the `Enables` rules: a target holds only if one of the
blockers that it is introduced with does. -/
def guardedTrue (r : TermSteps) : List SmtTerm :=
  r.fresh.filterMap fun st => match st with
    | .enables c bs =>
      if (cycTargets r).contains (__eo_to_smt c) then none else
      if bs ≠ [] ∧ __smtx_typeof (__eo_to_smt c) = .Bool ∧
          ∀ b ∈ bs, __smtx_typeof (__eo_to_smt b) = .Bool then
        some (.imp (__eo_to_smt c) (orAll (bs.map __eo_to_smt)))
      else none
    | .defineGuarded c g rhs =>
      if __smtx_typeof (__eo_to_smt c) = .Bool ∧ __smtx_typeof (__eo_to_smt g) = .Bool then
        some (if rhs = .Boolean true then __eo_to_smt c else .or (__eo_to_smt g) (__eo_to_smt c))
      else none
    | _ => none

end Inox.Bridge
