/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CapCalls
public import Inox.Certify.FieldTerms
public import Inox.Joined.Inhabited
public import Inox.Joined.LamFails
public import Inox.Joined.LiftLams
public import Inox.Joined.Valued
public import Inox.Rules.Complete
public import Inox.SameClosures
public import Inox.Rules.LamRule
public import Inox.TypedTerms.Symbols
import all Inox.FEval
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

/-!
# The lambdas of the query of a certificate

The query names the lambdas of the input by constants, and states the applications of each by an
equation (`lamEqs`). The link reads such a constant as the code of the closures of a lambda of the
input (`Link.lc`), or as the closure that applies this code (`Link.lm`). `lamCodesOf` are those of
these equations whose body is the lowering of the body of the lambda, as the check of the link
decides it. In the graph of the link their applications run the body of the equation
(`lamCodes_run`), and two that come from one lambda of the input and capture the same variables have
one code (`lamCodes_same`), so the rules about lambdas hold of them (`Inox.Rules.lamRule`).

The body of a function creates other lambdas, which the query knows by calls of the functions that
lift them, at the values that they capture. `liftCodesOf` are those that a step of the certificate
names. Their applications run their bodies too, in every model where the calls agree with the graph
(`liftLam_runs`).

The parameters, the results and the captured variables are of any types that the link reads.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The lambda of the input that the variable `c` of the query names, with the function that its
applications call, and whether `c` is a closure that applies the code of the lambda rather than
this code. -/
def lamInfo (L : Link) (c : Id) : Option (Bool × List Param × Expr × Id) :=
  match L.lc.lookup c with
  | some (ps, b, h) => some (false, ps, b, h)
  | none => (L.lm.lookup c).map fun (ps, b, h) => (true, ps, b, h)

/-- The variables that a lambda captures, with their kinds `kd`. -/
def lamCapCtx (kd : Id → LK) (as : List (Id × Id)) : Id → Option (Expr × LK) := fun z =>
  (as.lookup z).map fun y => (.Variable y, kd z)

/-- The functions of the input, with their parameters and bodies. -/
def srcFun (R : InputRead) (f : Id) : Option (List Id × Expr) :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef _ _ ps _ _ b) => some (ps, b)
  | _ => none

/-- The constructors of the datatypes of the input without invariants, with their fields. -/
def srcCtor (R : InputRead) (c : Id) : Option (List Id) :=
  match lookup_ctor R.ctors c with
  | .Ok (.Constructor _ s ps) => match lookup_sort R.sorts s with
    | .Ok (.Sort _ _ none _) => some (param_ids ps)
    | _ => none
  | _ => none

/-- The class of the values of the kind `k` that the link gives: the values of a datatype of one
constructor are of this constructor, to the depth `n`. -/
def kindClass (R : InputRead) (L : Link) : Nat → LK → ValClass
  | n + 1, .data s => match L.κ.filter (·.1.2 == s) with
    | [((c, _), _)] => match (L.sig R).kinds c (L.instTargs R s) with
      | some (_, ks) => .data c (ks.map (kindClass R L n))
      | none => .adt
    | _ => .adt
  | _, k => .ofKind k

/-- The expression `e` has a value wherever its variables have ones of the classes `Γ`: one that `classOf` accepts, or a
conditional or a construction of such expressions, where the arguments tell that the invariant of the datatype, if it has
one, holds (`ctorInvB`). -/
def valuedE (R : InputRead) (Γ : List (Id × ValClass)) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (classOf (srcFun R) (srcCtor R) 1000 Γ e).isSome || match e with
    | .IfExpr c a b => classOf (srcFun R) (srcCtor R) 1000 Γ c == some .bool && valuedE R Γ n a && valuedE R Γ n b
    | .ADT c _ es => es.all (valuedE R Γ n) && ((srcCtor R c).isSome || ctorInvB R.funs R.ctors R.sorts c es)
    | _ => false

/-- `exprTerm?`, for the candidate whose literals of bit-vectors are signed if `sg` holds. -/
def exprTermAt? (sg : Bool) (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (pre : Id → Option Id) (ctx : Id → Option (Expr × LK)) (k : LK) (T : Ty) (u : SmtTerm) : Option Expr :=
  let e' := Inox.Bridge.backG ((D.filter (·.tuple)).map fun d => nm d.name) {} [] u
  let e := unlink sg pre ctx L.callOf (L.ctorOf R) L.fieldOf (fun _ => none) (fun _ => false) 1000 e'
  if decide (tr D S Γ e' = u) &&
    (match infer D S Γ e' with
      | some k' => tyBeq k'.ty T
      | none => false) &&
    valuedE R (((fvE e).eraseDups.filterMap fun x => (ctx x).map fun a => (x, kindClass R L 5 a.2))) 10 e &&
    lamLowersB (L.sig R) ctx e e' k then some e else none

/-- The expression of the input that is lowered at the kind `k` to an expression of the query whose term
is `u`, of the type `T`, and that always has a value (`valuedE`), if there is one: its variables are those
of `ctx`, and `pre` gives the candidates (`unlink`). -/
def exprTerm? (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (pre : Id → Option Id) (ctx : Id → Option (Expr × LK)) (k : LK) (T : Ty) (u : SmtTerm) : Option Expr :=
  (exprTermAt? false R L D S Γ pre ctx k T u).or (exprTermAt? true R L D S Γ pre ctx k T u)

/-- The conditions of the input that hold in the closures of a lambda of the parameters `ps`, which
captures the variables `as` of the kinds `kd`, where the term `u` of the query is true: the conjuncts of
`u` that are lowerings of expressions of the captured variables (`exprTerm?`). -/
def lamCond (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (kd : Id → LK) (as : List (Id × Id)) (ps : List Param) (u : SmtTerm) : List Expr :=
  (conjuncts u).filterMap fun t => if dataCheck D then
      (exprTerm? R L D S Γ (fun y => (as.find? (·.2 == y)).map (·.1)) (lamCapCtx kd as) .bool
        .BooleanType t).filter fun e => (param_ids ps).all fun x => !occurs_free x e
      else none

/-- The lambda of the equation `e`, whose code is the variable `c` of the query of type `C`, where the
condition `u` of the query holds. -/
def lamCodeOf (D : List Data) (Γ : List (Id × Ty)) (u : SmtTerm) (e : Equation) (c : Id) (C : Ty) :
    LamCode where
  guard := u
  ctx := Γ
  caps := []
  code := .UConst (nm c) (trT D C)
  eq := e

/-- Whether the body `b` of the lambda of the parameters `ps`, whose applications `h` calls, is
lowered to that of the equation `e`, whose parameters after the code are `xs` (`LamLow`): the body
itself, or one that the steps of the simplification of the input make of it (`simpBodies`), with
the operations that the query applies as lambdas as such applications (`opBodies`), where the
constants `cs` of the body of the equation may be read as calls (`lamBodies`). The
lets around the lambda bind the variables `vs`, and the steps may use the conditions `cnd`. -/
def lamLowB (R : InputRead) (L : Link) (cs : List (Id × List Id)) (D : List Data) (cnd : List Expr)
    (e : Equation) (kd : Id → LK) (h : Id)
    (vs : List Id) (ps : List Param) (b : Expr) (as : List (Id × Id)) (xs : List (Id × Ty)) : Bool :=
  match L.appTy R h, (L.sig R).apps h with
  | some (.FunctionType Ts U), some (ks, k) =>
    Ts.all (fun T => (tabKeyOf T).isNone) &&
    argKindsB (foDatas D) ks (xs.map Prod.snd) && keysOkBs (keysCDatas D) ks (xs.map Prod.snd) &&
    (foDatas D).all (foData D (foDatas D)) && decide (xs.map Prod.fst).Nodup &&
    as.all (fun p => decide (p.2 ∉ xs.map Prod.fst)) &&
    (lamBodies cs xs (Inox.Bridge.bodyOf e)).any (fun e' => (opBodies L e'
      (b :: simpBodies R (condStep cnd (lamBodyStep R
        (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b)
        (stepResTy (erase U)))) vs ps b)).any (fun b =>
      lamLowersB (L.sig R) (lamBodyCtx (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks)
        b e' k ||
      (match primRes (erase U) with
        | some k' => k'.eqB k && lamLowersB (L.sig R)
            (lamBodyCtx (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks) b e' .prim
        | none => false))) &&
    detRes D (L.sig R).eqSorts (L.sig R).clSorts (fun h' => !L.jfTy (erase (L.dTy R h')))
      (L.detSorts R).contains (fun U => foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) U && foKeys (pCs R.program) (pSs R.program) U)
      k (erase U) (sigOf e).ret
  | _, _ => false

/-- Whether the lambda of the equation `e` is one of the input that the link `L` relates to it, where the
condition `u` of the query holds. -/
def lamOkB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (u : SmtTerm) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, C) :: xs => match lamInfo L c with
    | some (clo, ps, b, h) =>
      (match Γ.lookup c with | some C' => tyBeq C' C | none => false) &&
      (lamCaps L c).all (fun p => occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) &&
        L.capOk R c p) &&
      lamLowB R L (L.lmArgsW false) D (lamCond R L D S Γ ((L.sig R).lamKind c) (lamCaps L c) ps u) e
        ((L.sig R).lamKind c) h [] ps b (lamCaps L c) xs &&
      (if clo then
        (match C with | .FunctionType As _ => tysBeq (xs.map Prod.snd) As | _ => false) &&
          S.all fun s => !decide (s.name = (sigOf e).name) || s.app
      else (C matches .IntegerType) && decide ((sigOf e).name = h))
    | none => false
  | [] => false

/-- The lambda of the equation `e`, whose code is its first parameter, where the condition `u` holds. -/
def lamCode? (D : List Data) (Γ : List (Id × Ty)) (u : SmtTerm) (e : Equation) : Option LamCode :=
  match (sigOf e).params with
  | (c, C) :: _ => some (lamCodeOf D Γ u e c C)
  | [] => none

/-- The variable of the query that is the code of the lambda of `q`. -/
def LamCode.codeVar (q : LamCode) : Id := (((sigOf q.eq).params.map Prod.fst).head?).getD ""

/-- Whether the link accepts the lambda of the equation `e` under the condition `u` (`lamOkB`), whether it
lowers the refinements of the results of uninterpreted functions or not. -/
def lamOk2 (R : InputRead) (r : TermSteps) (L0 : Link) (u : SmtTerm) (e : Equation) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  lamOkB R { L0 with ur := [] } (dataOf r) (sigsR r) Γ u e &&
    lamOkB R (L0.withRefs R r) (dataOf r) (sigsR r) Γ u e

/-- The conditions under which the link accepts the lambda of the equation `e`: none, or those of the places
where the query has the lambda, of which the conjuncts that `lamCond` reads are kept. -/
def lamGuards (R : InputRead) (r : TermSteps) (L0 : Link) (e : Equation) : List SmtTerm :=
  if lamOk2 R r L0 (.Boolean true) e then [.Boolean true] else
    let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
    let reads (c : Id) (u : SmtTerm) : Bool := match lamInfo L0 c with
      | some (_, ps, _, _) => !(lamCond R { L0 with ur := [] } (dataOf r) (sigsR r) Γ
          ((L0.sig R).lamKind c) (lamCaps L0 c) ps u).isEmpty
      | none => false
    match e.args.head?, (sigOf e).params with
    | some t, (c, _) :: _ => (((placeConds r t).map fun ts =>
        ((ts.map __eo_to_smt).filter (reads c)).foldr .and (.Boolean true)).eraseDups).filter
          fun u => lamOk2 R r L0 u e
    | _, _ => []

/-- The lambdas of the query that come from lambdas of the input, whether the link lowers the
refinements of the results of uninterpreted functions or not. -/
def lamCodesOf (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  (lamEqs r).flatMap fun e => (lamGuards R r L0 e).filterMap fun u => lamCode? (dataOf r) Γ u e

/-- `lamOk2`, given the two links and what the certificate declares. -/
def lamOk2W (R : InputRead) (L1 L2 : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (u : SmtTerm) (e : Equation) : Bool :=
  lamOkB R L1 D S Γ u e && lamOkB R L2 D S Γ u e

/-- `lamGuards`, given what `lamOk2W` takes. -/
def lamGuardsW (R : InputRead) (r : TermSteps) (L0 L1 L2 : Link) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (e : Equation) : List SmtTerm :=
  if lamOk2W R L1 L2 D S Γ (.Boolean true) e then [.Boolean true] else
    let reads (c : Id) (u : SmtTerm) : Bool := match lamInfo L0 c with
      | some (_, ps, _, _) => !(lamCond R L1 D S Γ ((L0.sig R).lamKind c) (lamCaps L0 c) ps u).isEmpty
      | none => false
    match e.args.head?, (sigOf e).params with
    | some t, (c, _) :: _ => (((placeConds r t).map fun ts =>
        ((ts.map __eo_to_smt).filter (reads c)).foldr .and (.Boolean true)).eraseDups).filter
          fun u => lamOk2W R L1 L2 D S Γ u e
    | _, _ => []

/-- `lamCodesOf`, which reads the link with the refinements of results, and what the certificate declares,
once for all lambdas. -/
def lamCodesOfOnce (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  let es := lamEqs r
  if es.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let L1 := { L0 with ur := [] }
  let L2 := L0.withRefs R r
  es.flatMap fun e => (lamGuardsW R r L0 L1 L2 D S Γ e).filterMap fun u => lamCode? D Γ u e

omit [ByResults] in
@[csimp] theorem lamCodesOf_eq_once : @lamCodesOf = @lamCodesOfOnce := by
  funext R r L0
  unfold lamCodesOf lamCodesOfOnce
  dsimp only
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · rfl

theorem lamCodesOf_mem {R : InputRead} {r : TermSteps} {L0 : Link} {q : LamCode}
    (hq : q ∈ lamCodesOf R r L0) : ∃ u e, lamOk2 R r L0 u e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = some q := by
  obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hq
  obtain ⟨u, hu, hq⟩ := List.mem_filterMap.mp he
  refine ⟨u, e, ?_, hq⟩
  unfold lamGuards at hu
  split at hu
  · next h => rw [List.mem_singleton.mp hu]; exact h
  · split at hu
    · exact (List.mem_filter.mp hu).2
    · cases hu

theorem lamCode_eq {D : List Data} {Γ : List (Id × Ty)} {u : SmtTerm} {e : Equation} {q : LamCode}
    (h : lamCode? D Γ u e = some q) : q.eq = e ∧ q.guard = u := by
  unfold lamCode? at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

/-! ## The lambdas of the bodies of functions

A lambda that the body of a function creates is the call of a function of what it captures
(`Inox.liftLambdas`, `Link.lf`), at the arguments of an instance of the body: a step defines the
constant of the query that names it as that call (`Inox.liftDefined`). The equation of its
applications has the terms of the captured variables in the place of these variables. -/

/-- The condition that the definition `d` holds and `g` too. A test that holds is one with the value `true`. -/
def defGuard (d : SmtTerm × SmtTerm) (g : SmtTerm) : SmtTerm :=
  if d.2 = .Boolean true then .and d.1 g else .and (.eq d.1 d.2) g

/-- The code of a lambda that the body of a function creates, in a query of the variables `Γ`: its body
may read these, as where it names another lambda. -/
def _root_.Inox.Joined.LiftLam.code (l : LiftLam) (D : List Data) (Γ : List (Id × Ty)) : LamCode where
  guard := l.defs.foldr defGuard
    (substSmt (bindParams (ptys D (l.caps.map fun p => (p.id, p.ty))) (l.caps.map LiftCap.tm))
      (l.place.foldr .and (.Boolean true)))
  ctx := (l.caps.map fun p => (p.id, p.ty)) ++ Γ
  caps := l.caps.map fun p => (p.id, p.ty, p.tm)
  code := spine (.UConst (nm l.sig.name) (l.sig.toDef D).ty) (l.caps.map LiftCap.tm)
  eq := l.eq

/-- The term `u` has the value of a value of the type `T` in every model of the query: a term of the
sort of a type that reaches no real nor function, or a variable of the query. -/
def capValB (D : List Data) (Γ : List (Id × Ty)) (T : Ty) (u : SmtTerm) : Bool :=
  ((kind D T).isSome && invTyB D T && valueSortB u &&
      decide (__smtx_typeof u = trT D T)) ||
    Γ.any fun z => decide (u = .UConst (nm z.1) (trT D T)) &&
      match Γ.lookup z.1 with
      | some T' => tyBeq T' T
      | none => false

/-- The term `u` has the value of a code that the function `g` applies in every model of the query:
it is the variable of a function value of the input, or that of a lambda of the input, whose code
the link knows. The value of another integer may be no code, and then nothing is known of the
applications of a lambda that captures it. -/
def capCodeB (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) (g : Id)
    (u : SmtTerm) : Bool :=
  Γ.any fun z => decide (u = .UConst (nm z.1) (trT D .IntegerType)) &&
    (Γ.lookup z.1 matches some .IntegerType) &&
    ((match L.pre z.1 with
      | some x => match L.ctx R x with
        | some (.Variable y, .code g') => y == z.1 && g' == g
        | _ => false
      | none => false) ||
    match lamInfo L z.1 with
    | some (false, ps, b, h) => h == g && (lamCaps L z.1).all fun p =>
        occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R z.1 p
    | _ => false)

/-- The term `u` of the type `T` is that of an expression of the query to which an expression of the
input is lowered at the kind `k` that always has a value (`classOf`), as a variable that the link
matches with one of the input, or a tuple of such variables. The constants of `X`, whose terms have
values of the input of the given types and kinds, are variables of both expressions. -/
def capExprB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (X : List (Id × Ty × LK)) (k : LK) (T : Ty) (u : SmtTerm) : Bool :=
  (exprTerm? R L D S (X.map (fun x => (x.1, x.2.1)) ++ Γ)
    (fun y => if X.any (·.1 == y) then some y else L.pre y)
    (fun x => match X.lookup x with
      | some a => some (.Variable x, a.2)
      | none => (L.ctx R x).filter fun a => X.all fun x => !occurs_free x.1 a.1) k T u).isSome

/-- The constants of the term `u` that may be such variables, with their types and kinds: those that
name the lambdas of the query, and those that `Δ` defines, as calls of the functions that lift the
lambdas of the bodies of functions or as other expressions, and the other variables of the query that the link relates to
none of the input, such as the witnesses that two function values differ at. -/
def capVars (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Δ : List (SmtTerm × SmtTerm)) (u : SmtTerm) : List (Id × Ty × LK) :=
  let back := Inox.Bridge.backG ((D.filter (·.tuple)).map fun d => nm d.name) {} []
  let names := match u with
    | .UConst _ _ => []
    | _ => (fvE (back u)).eraseDups
  names.filterMap fun z => match lamInfo L z with
    | some (false, _, _, h) => some (z, .IntegerType, .code h)
    | _ => match Δ.find? fun d => match d.1 with
        | .UConst n _ => n == nm z
        | _ => false with
      | none => if (L.pre z).isSome then none else (Γ.lookup z).map fun T => (z, T, kindOfTy T)
      | some d => match S.find? fun s => decide (smtHead d.2 = .UConst (nm s.name) (s.toDef D).ty) &&
          ((L.sig R).lams s.name).isSome with
      | some s => ((L.sig R).lams s.name).map fun q => (z, s.ret, q.2.2)
      | none =>
        let e := unlink false L.pre (L.ctx R) L.callOf (L.ctorOf R) L.fieldOf (fun _ => none)
          (fun _ => false) 1000 (back d.2)
        match infer D S Γ (back d.2), kindOf (L.sig R) (L.ctx R) e with
        | some T, some k => some (z, T.ty, k)
        | _, _ => none

/-- The context of the variables of `xs`, of the given kinds. -/
def varsCtx (xs : List (Id × LK)) : Id → Option (Expr × LK) := fun z =>
  (xs.lookup z).map fun k => (.Variable z, k)

/-- The constructors of the input at the type arguments of the instances that `L` matches with
constructors of Logos. -/
def ctorInsts (R : InputRead) (L : Link) : List (Id × List Ty) :=
  L.κ.map fun ((c, i), _) => (c, L.instTargs R i)

/-- The types of the parameters and of the results of the function values that the function `h` of the
query applies, and the kind of the results, where the results have a value of their type without its
refinements, and so do the functions. -/
def dfltTy (R : InputRead) (L : Link) (h : Sig) : Option (List Ty × Ty × LK) :=
  match L.appTy R h.name, (L.sig R).apps h.name, h.params.map Prod.snd with
  | some (.FunctionType Ts U), some (ks, k), .IntegerType :: _ =>
    if !R.exact && !(h.fail || h.noVal.isSome) && ks.length == Ts.length && declared_type R.sorts (erase U) &&
        inhabitedR true (!R.total) R.ctors R.sorts noQe 64 [] true (erase U) then some (Ts, U, k) else none
  | _, _, _ => none

/-- The kinds of the parameters after the function value and of the results of the function `s` of the query,
which applies the codes of function values, where its calls have the value of a result of their type also
where the function value has none (`dfltTy`), and the values of its arguments are those of one normal form. -/
def appRes (R : InputRead) (L : Link) (D : List Data) (s : Sig) : Option (List LK × LK) :=
  if !s.app && (dfltTy R L s).isSome && (foDatas D).all (foData D (foDatas D)) &&
      (s.params.map Prod.snd).all (qArgF D (foDatas D)) then (L.sig R).apps s.name else none

/-- The terms of the calls of functions of the input and of the applications of function values that the term `u` may be
(`callTm`, `appTm`), with the terms of their arguments. -/
def callParts (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (u : SmtTerm) : List (Option CapTm × List CapTm) :=
  let us := smtArgs u
  match S.find? fun s => !s.prop && !s.app && decide (smtHead u = .UConst (nm s.name) (s.toDef D).ty) &&
      decide (us.length = s.params.length) with
  | none => []
  | some s =>
    let mk (ks : List LK) : List CapTm := (us.zip (ks.zip s.params)).map fun a => ⟨a.2.1, a.2.2.2, a.1, []⟩
    (L.φ.flatMap fun (h, _) =>
      let f := L.fn h
      let θ := (L.θs.lookup h).getD []
      (L.callInsts f).filterMap fun o => match (L.sig R).funs f o with
        | some (g, ks, _) => if g == s.name then some (callTm R L D S f θ (mk ks), mk ks) else none
        | none => none) ++
    match (L.sig R).apps s.name with
    | some (ks, _) => match mk (.code s.name :: ks) with
      | tf :: ts => [(appTm R L D S tf ts, tf :: ts)]
      | [] => []
    | none => []

theorem callParts_mem {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {u : SmtTerm}
    {q : Option CapTm × List CapTm} (h : q ∈ callParts R L D S u) :
    (∃ f θ, q.1 = callTm R L D S f θ q.2) ∨ ∃ tf ts, q.2 = tf :: ts ∧ q.1 = appTm R L D S tf ts := by
  unfold callParts at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨h', _⟩, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨o, -, h⟩ := List.mem_filterMap.mp h
    split at h
    swap
    · cases h
    rw [Option.ite_none_right_eq_some] at h
    cases h.2
    exact .inl ⟨_, _, rfl⟩
  · split at h
    swap
    · cases h
    split at h
    swap
    · cases h
    next tf ts he =>
    cases List.mem_singleton.mp h
    exact .inr ⟨tf, ts, rfl, rfl⟩

/-- The type and the kind of the values of the call `u` of a function of the query that applies the codes of
function values (`appRes`), that lifts a lambda of the body of a function, or that is one of `W` (`callParts`). -/
def cutKind (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (W : List SmtTerm) (u : SmtTerm) : Option (Ty × LK) :=
  ((S.find? fun s => !s.prop && decide (u = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs u)) &&
      decide ((smtArgs u).length = s.params.length) && !s.params.isEmpty).bind fun s =>
    match (L.sig R).lams s.name with
    | some (_, _, k) => some (s.ret, k)
    | none => (appRes R L D s).map fun a => (s.ret, a.2)).or
    (if W.any fun c => decide (c = u) then
      (callParts R L D S u).findSome? fun q => q.1.map fun t => (t.ty, t.k) else none)

/-- The largest subterms of `t` that `f` gives a result, with the results. -/
def topCuts {α : Type} (f : SmtTerm → Option α) (t : SmtTerm) : List (SmtTerm × α) :=
  match f t with
  | some a => [(t, a)]
  | none => (argsOf t).attach.flatMap fun ⟨a, _⟩ => topCuts f a
termination_by sizeOf t
decreasing_by exact argsOf_lt ‹_›

/-- The largest calls in the term `u` other than itself that `cutKind` accepts, with constants for them, their
types and their kinds, and `u` with the constants in their place. The larger ones are replaced first, as
others may be in them. -/
def capCuts (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (W : List SmtTerm) (u : SmtTerm) :
    List ((Id × Ty × LK) × SmtTerm) × SmtTerm :=
  let cs := (((argsOf u).flatMap (topCuts (cutKind R L D S W))).map fun c => ((subterms c.1).length, c)).mergeSort
    fun a b => b.1 ≤ a.1
  let cs := (cs.map (·.2)).foldl (fun l c => if l.any (·.1 == c.1) then l else l ++ [c]) []
  let hs := cs.zipIdx.map fun (c, i) => (("cap!" ++ toString i, c.2), c.1)
  (hs, hs.foldl (fun t h => replT [(h.2, .UConst (nm h.1.1) (trT D h.1.2.1))] t) u)

/-- The values of the datatypes of the link whose field the term `u` may select: their terms, kinds and types, and the
fields. -/
def selParts (R : InputRead) (L : Link) (D : List Data) (u : SmtTerm) : List (SmtTerm × LK × Ty × Id) :=
  match u with
  | .Apply (.DtSel s _ i j) a => L.κ.filterMap fun p => match findCtor D p.2, lookup_ctor R.ctors p.1.1 with
    | some (d, i', _), .Ok (.Constructor _ _ fs) =>
      if decide (nm d.name = s) && i == i' then
        (Inox.Lowered.fieldNames fs)[j]?.map fun f => (a, .data p.1.2, .ADTType d.name [], f) else none
    | _, _ => none
  | _ => []

/-- Whether the term `u`, of the type `T`, has the value of a value of the input of the kind `k`, to
the depth `n`: an expression of the input that always has a value (`capExprB`), also of variables that
are constants of the term with such values (`capVars`), a code (`capCodeB`),
a term of a type whose values are all lowerings of values of the kind, a constant that `Δ` defines
as such a term, the call of a function that lifts a lambda of the body of a function, at values that
the lambda captures, the call of a function of the input that always gives a value (`classOf`),
whose arguments have values of the kinds of its parameters, or the application of a code to such arguments,
which has the value of a result of its type also where the function value has none (`appRes`), an expression
of the input of such calls (`capCuts`), or a field of a value of a datatype, of a constructor that has the field, as a test
in `Δ` says if there are others (`fieldTm`), or a call of `W` that evaluation goes through (`callParts`). -/
def capTermB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (Δ : List (SmtTerm × SmtTerm)) (W : List SmtTerm) : Nat → LK → Ty → SmtTerm → Bool
  | 0, _, _, _ => false
  | n + 1, k, T, u =>
    ((capVars R L D S Γ Δ u).all (fun x =>
        capTermB R L D S Γ Δ W n x.2.2 x.2.1 (.UConst (nm x.1) (trT D x.2.1))) &&
      capExprB R L D S Γ (capVars R L D S Γ Δ u) k T u) || (match k with
    | .code g => (T matches .IntegerType) && capCodeB R L D Γ g u
    | k => capValB D Γ T u &&
      lamArgsB D (L.sig R).ctors (L.sig R).kinds (ctorInsts R L) [k] [T]) ||
    (Δ.any fun d => decide (d.1 = u) && valueSortB d.2 && capTermB R L D S Γ Δ W n k T d.2) ||
    (S.any fun s => !s.prop && tyBeq s.ret T &&
      decide (u = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs u)) &&
      match (L.sig R).lams s.name with
      | some (_, _, k') => k'.eqB k &&
        decide (((L.sig R).lamArgs s.name).length = s.params.length) &&
        decide ((smtArgs u).length = s.params.length) &&
        decide (((L.sig R).lamArgs s.name).map Prod.fst).Nodup &&
        ((smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params)).all fun a =>
          capTermB R L D S Γ Δ W n ((L.sig R).lamKind s.name a.2.1.1) a.2.2.2 a.1
      | none => false) ||
    (S.any fun s => !s.prop && tyBeq s.ret T &&
      decide (u = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs u)) &&
      decide ((s.params.map Prod.fst).Nodup) &&
      L.φ.any fun (h, _) =>
        let f := L.fn h
        let θ := (L.θs.lookup h).getD []
        match (L.sig R).funAt f θ with
        | some (g, ks, _) => g == s.name && decide (ks.length = s.params.length) &&
          decide ((smtArgs u).length = s.params.length) &&
          (classOf (srcFun R) (srcCtor R) 1000 ((s.params.map Prod.fst).zip (ks.map (kindClass R L 5)))
            (.FunctionInvocation f θ ((s.params.map Prod.fst).map .Variable))).isSome &&
          lowersCheck (L.sig R) 1000 (varsCtx ((s.params.map Prod.fst).zip ks))
            (.FunctionInvocation f θ ((s.params.map Prod.fst).map .Variable))
            (.FunctionInvocation s.name [] ((s.params.map Prod.fst).map .Variable)) k &&
          (((smtArgs u).zip (ks.zip s.params)).all fun a => capTermB R L D S Γ Δ W n a.2.1 a.2.2.2 a.1)
        | none => false) ||
    (S.any fun s => !s.prop && tyBeq s.ret T &&
      decide (u = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs u)) &&
      match appRes R L D s with
      | some (ks, k') => k'.eqB k && decide (ks.length + 1 = s.params.length) &&
        decide ((smtArgs u).length = s.params.length) &&
        ((smtArgs u).zip ((.code s.name :: ks).zip s.params)).all fun a =>
          capTermB R L D S Γ Δ W n a.2.1 a.2.2.2 a.1
      | none => false) ||
    ((selParts R L D u).any fun q => (match fieldTm R L D q.2.1 q.2.2.1 q.1 q.2.2.2 with
      | some (k', T', u', gs) => k'.eqB k && tyBeq T' T && decide (u' = u) &&
        gs.all fun g => Δ.any fun d => decide (d = (g, .Boolean true))
      | none => false) && capTermB R L D S Γ Δ W n q.2.1 q.2.2.1 q.1) ||
    (W.any (fun c => decide (c = u)) && (callParts R L D S u).any fun q =>
      (q.1.any fun t => t.k.eqB k && tyBeq t.ty T && decide (t.tm = u)) &&
        q.2.all fun a => capTermB R L D S Γ Δ W n a.k a.ty a.tm) ||
    let (hs, u') := capCuts R L D S W u
    let X := capVars R L D S Γ Δ u'
    let ps := hs.map fun h => (h.1.1, h.1.2.1)
    !hs.isEmpty && noBinder u' && paramsB (ptys D ps) (hs.map Prod.snd) &&
      decide (u = substSmt (bindParams (ptys D ps) (hs.map Prod.snd)) u') && decide (ps.map Prod.fst).Nodup &&
      (ps.all fun p => (S.all fun s => p.1 != s.name) && (Γ.all fun z => p.1 != z.1) && X.all fun x => p.1 != x.1) &&
      capExprB R L D S Γ (hs.map Prod.fst ++ X) k T u' &&
      (X.all fun x => capTermB R L D S Γ Δ W n x.2.2 x.2.1 (.UConst (nm x.1) (trT D x.2.1))) &&
      hs.all fun h => capTermB R L D S Γ Δ W n h.1.2.2 h.1.2.1 h.2

/-- The conditions of the input that hold in the closures of the lambda `l` of the body of a function, of
the parameters `ps`, where the query creates it (`lamCond`). -/
def liftCond (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (l : LiftLam) (ps : List Param) :
    List Expr :=
  let Γ := l.caps.map fun p => (p.id, p.ty)
  let u := l.place.foldr .and (.Boolean true)
  if !l.place.isEmpty && noBinder u && paramsB (ptys D Γ) (l.caps.map LiftCap.tm) &&
      Γ.all fun p => S.all fun s => p.1 != s.name then
    lamCond R L D S Γ ((L.sig R).lamKind l.sig.name) l.vars ps u
  else []

/-- Whether the lambda `l` of the body of a function is one of the input that the link `L` relates
to its function, and its captured variables have values of the input in the query. -/
def liftOkB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (l : LiftLam) : Bool :=
  match (L.sig R).lams l.sig.name, (sigOf l.eq).params with
  | some (ps, b, .code h), (_, .IntegerType) :: xs =>
    dataCheck D && decide (((lamCaps L l.sig.name).map Prod.fst) = l.caps.map LiftCap.src) &&
    decide (l.caps.map LiftCap.src).Nodup && decide (l.caps.map LiftCap.id).Nodup &&
    l.caps.all (fun p =>
      capTermB R L D S Γ l.defs [] 1000 ((L.sig R).lamKind l.sig.name p.src) p.ty p.tm) &&
    l.caps.all (fun p => !Inox.Subst.bound (L.lmArgsW false) p.id) &&
    lamLowB R L (L.lmArgsW false) D (liftCond R L D S l ps) l.eq ((L.sig R).lamKind l.sig.name) h
      (((L.sig R).lamDefs l.sig.name).map Prod.fst) ps
      (letsE ((L.sig R).lamDefs l.sig.name) b) l.vars xs &&
    decide ((sigOf l.eq).name = h) &&
    S.any (fun s => decide (s.name = l.sig.name) && decide ((s.toDef D).ty = (l.sig.toDef D).ty) &&
      !s.prop && tysBeq (s.params.map Prod.snd) (l.caps.map LiftCap.ty)) &&
    (lamInfo L (LamCode.codeVar (l.code D Γ))).isNone
  | _, _ => false

/-- Whether `q1` and `q2` are lambdas of the bodies of functions that the same function lifts, whose
bodies read each captured variable. -/
def liftPairB (q1 q2 : LamCode) : Bool :=
  match smtHead q1.code with
  | .UConst f A =>
    decide (q1.code = spine (.UConst f A) q1.capTerms) &&
    decide (q2.code = spine (.UConst f A) q2.capTerms) &&
    decide (q1.caps.map Prod.fst = q2.caps.map Prod.fst) &&
    decide (q1.caps.map Prod.fst).Nodup &&
    q1.caps.all fun p => decide (p.1 ∈ lamFVs q1.lamPars (bodyOf q1.eq))
  | _ => false

/-- `Link.rfreeOf`, where `O` has the functions of the query, and `es` those of the equations. -/
def rfreeOnce (O : StepsOnce) (es : List FunDef) (R : InputRead) (r : TermSteps) : Nat → Link → List Id
  | 0, L => L.rf
  | n + 1, L =>
    let S := L.sig R
    let ds := es ++ freeDefs O.free (freeBodiesO O R L)
    let rf := L.rf.filter fun f => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R ds (L.fn f) (L.θs.lookup f) g ks k
      | none => false
    if rf.length == L.rf.length then rf else rfreeOnce O es R r n { L with rf }

omit [ByResults] in
theorem rfreeOnce_eq (R : InputRead) (r : TermSteps) : ∀ (n : Nat) (L : Link),
    rfreeOnce (stepsOnce r) (r.equations.map funOf) R r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    unfold rfreeOnce Link.rfreeOf
    simp only [rfreeOnce_eq R r n]
    rfl

/-- `Link.withRefs`, which reads the functions of the query once. -/
def withRefsOnce (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  let L0 := { L with ur := L.refsOf R, rf := L.φ.map Prod.fst }
  { L0 with rf := rfreeOnce (stepsOnce r) (r.equations.map funOf) R r (L.φ.length + 1) L0 }

omit [ByResults] in
@[csimp] theorem withRefs_eq_once : @Link.withRefs = @withRefsOnce := by
  funext L R r
  exact congrArg (fun rf => { L with ur := L.refsOf R, rf := rf }) (rfreeOnce_eq R r _ _).symm

/-- Whether the link accepts the lambda `l` of the body of a function (`liftOkB`), whether it lowers the
refinements of the results of uninterpreted functions or not. -/
def liftOk2 (R : InputRead) (r : TermSteps) (L0 : Link) (l : LiftLam) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  liftOkB R { L0 with ur := [] } (dataOf r) (sigsR r) Γ l &&
    liftOkB R (L0.withRefs R r) (dataOf r) (sigsR r) Γ l

/-- The tests of the constructors that the selections in `ts` need, of the datatypes `D` with others. -/
def selTests (D : List Data) (ts : List SmtTerm) : List SmtTerm :=
  ((ts.flatMap subterms).filterMap fun
    | .Apply (.DtSel s dd i _) a =>
      if D.any fun d => decide (nm d.name = s) && decide (1 < d.ctors.length) then
        some (.Apply (.DtTester s dd i) a) else none
    | _ => none).dedup

/-- The tests that the terms that `l` captures need (`selTests`), with those of the definitions of their constants. -/
def _root_.Inox.Joined.LiftLam.tests (l : LiftLam) (D : List Data) : List SmtTerm :=
  selTests D (l.caps.map LiftCap.tm ++ l.defs.map Prod.snd)

/-- What `ok` accepts of the lambda `l`: `l` itself, or else `l` where the tests that what it captures needs hold
(`LiftLam.tests`), or else `l` under the conditions of the places where the query has it, with these tests or without
them, of which the conjuncts that `reads` says are kept. -/
def liftPick (ok : LiftLam → Bool) (reads : LiftLam → SmtTerm → Bool) (D : List Data) (l : LiftLam) : List LiftLam :=
  if ok l then [l] else
    let placed (l : LiftLam) := (l.places.map fun ts => { l with place := ts.filter (reads l) }).filter ok
    let ts := l.tests D
    if ts.isEmpty then placed l else
      let t := { l with defs := l.defs ++ ts.map (·, .Boolean true) }
      if ok t then [t] else placed l ++ placed t

omit [ByResults] in
theorem liftPick_ok {ok : LiftLam → Bool} {reads : LiftLam → SmtTerm → Bool} {D : List Data} {l l' : LiftLam}
    (h : l' ∈ liftPick ok reads D l) : ok l' = true := by
  unfold liftPick at h
  dsimp only at h
  split at h
  · next h0 => rw [List.mem_singleton.mp h]; exact h0
  split at h
  · exact (List.mem_filter.mp h).2
  split at h
  · next h0 => rw [List.mem_singleton.mp h]; exact h0
  · exact (List.mem_append.mp h).elim (fun h => (List.mem_filter.mp h).2) fun h => (List.mem_filter.mp h).2

/-- The lambdas of `liftLams` that the link accepts, those that it doesn't accept otherwise under the
tests that what they capture needs, or the conditions of the places where the query has them, of which the conjuncts
that `liftCond` reads are kept (`liftPick`). -/
def liftsOf (R : InputRead) (r : TermSteps) (L0 : Link) : List LiftLam :=
  let L1 := { L0 with ur := [] }
  (liftLams r (sigsR r) L0).flatMap (liftPick (liftOk2 R r L0) (fun l t =>
    !(liftCond R L1 (dataOf r) (sigsR r) { l with place := [t] }
      (((L0.sig R).lams l.sig.name).elim [] (·.1))).isEmpty) (dataOf r))

/-- `liftOk2`, given what `lamOk2W` takes. -/
def liftOk2W (R : InputRead) (L1 L2 : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (l : LiftLam) : Bool :=
  liftOkB R L1 D S Γ l && liftOkB R L2 D S Γ l

/-- `liftsOf`, which reads the link with the refinements of results, and what the certificate declares,
once for all lambdas. -/
def liftsOfOnce (R : InputRead) (r : TermSteps) (L0 : Link) : List LiftLam :=
  let S := sigsR r
  let ls := liftLams r S L0
  if ls.isEmpty then [] else
  let D := dataOf r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let L1 := { L0 with ur := [] }
  let L2 := L0.withRefs R r
  ls.flatMap (liftPick (liftOk2W R L1 L2 D S Γ) (fun l t =>
    !(liftCond R L1 D S { l with place := [t] }
      (((L0.sig R).lams l.sig.name).elim [] (·.1))).isEmpty) D)

omit [ByResults] in
@[csimp] theorem liftsOf_eq_once : @liftsOf = @liftsOfOnce := by
  funext R r L0
  unfold liftsOf liftsOfOnce
  dsimp only
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · rfl

/-- The lambdas of the bodies of functions whose values steps of the certificate define, whether
the link lowers the refinements of the results of uninterpreted functions or not. -/
def liftCodesOf (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  (liftsOf R r L0).map (·.code (dataOf r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))

/-! ## Where applications fail -/

/-- The functions of the query, with their parameters and bodies: those of the equations, which check
the refinements of their results, but for the ones whose calls aren't unfolded (`answered`), and those
that no equation defines, as the certificate never unfolds
them, with the bodies that the link gives them (`freeBodies`), where the graph doesn't answer their
calls, but for those that say where calls have no value, which the model interprets. -/
def qryFun (R : InputRead) (r : TermSteps) (L : Link) (g : Id) : Option (List Id × Expr) :=
  match ((funEqs r).filter fun e => !e.answered).find? fun e => decide ((sigOf e).name = g) with
  | some e => some ((sigOf e).params.map Prod.fst,
      Inox.Bridge.wrapRefs (Inox.Bridge.refsOf e) (Inox.Bridge.bodyOf e))
  | none => if L.answers g then none else
      ((freeSigs r).find? fun s => decide (s.name = g) && !s.app && !s.fail && s.noVal.isNone).map fun s =>
        (s.params.map Prod.fst, (freeBody R L s).getD (if mergeFails r L s then .BooleanLiteral false
          else dfltBody (dataLiterals (dataOf r)) s))

/-- Whether the applications of the lambda of the equation `e`, whose code is a closure, fail
exactly where its body does (`failsOn_of_clo`): the body has a value only where that of the lambda
of the input has one, where the condition `u` holds. If `all` holds, they do at all values of the types of the parameters, and
otherwise at those of `CodeArgs`. -/
def lamFailOkB (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (u : SmtTerm) (e : Equation) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  match (sigOf e).params with
  | (c, _) :: xs => match lamInfo L c with
    | some (true, ps, b, h) => match (L.sig R).apps h with
      | some (ks, _) =>
        (!all || lamArgsB (dataOf r) (L.sig R).ctors (L.sig R).kinds (ctorInsts R L) ks
          (xs.map Prod.snd)) &&
        decide (ps.length = xs.length) &&
        (lamBodies (L.lmArgsW false) xs (Inox.Bridge.bodyOf e)).any fun e' =>
        (opBodies L e' (b :: simpBodies R (condStep (lamCond R L (dataOf r) (sigsR r) Γ
          ((L.sig R).lamKind c) (lamCaps L c) ps u) (lamBodyStepRev R (bodyTys R L
          (lamCapCtx ((L.sig R).lamKind c) (lamCaps L c)) (param_ids ps)
          (xs.map Prod.fst) ks b))) [] ps b)).any fun b =>
          reflB R (L.sig R) (qryFun R r L) 1000
            (lamBodyCtx (lamCapCtx ((L.sig R).lamKind c) (lamCaps L c)) (param_ids ps)
              (xs.map Prod.fst) ks) b e'
      | none => false
    | _ => false
  | [] => false

/-- The lambdas of `lamCodesOf` whose applications fail exactly where their bodies do, at the arguments
that `all` says (`lamFailOkB`). -/
def lamFailsOf (all : Bool) (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  (lamCodesOf R r L0).filter fun q =>
    lamFailOkB all R r { L0 with ur := [] } q.guard q.eq &&
      lamFailOkB all R r (L0.withRefs R r) q.guard q.eq

/-- The function of the link that applies the lambda of `q`. -/
def lamDisp (L : Link) (q : LamCode) : Id := ((lamInfo L (LamCode.codeVar q)).map (·.2.2.2)).getD ""

/-- Whether the lambdas `c1` and `c2` have the same type for the variable `x` that they capture. -/
def ltSameB (L : Link) (c1 c2 x : Id) : Bool :=
  match L.lt.lookup (c1, x), L.lt.lookup (c2, x) with
  | none, none => true
  | some T, some U => tyBeq T U
  | _, _ => false

theorem ltSameB_eq {L : Link} {c1 c2 x : Id} (h : ltSameB L c1 c2 x = true) :
    L.lt.lookup (c1, x) = L.lt.lookup (c2, x) := by
  unfold ltSameB at h
  split at h
  · next h1 h2 => rw [h1, h2]
  · next h1 h2 => rw [h1, h2, tyBeq_eq _ _ h]
  · cases h

/-- The values `ws` are arguments of the function `h` of the link that applies codes: values of the input
of the kinds of its parameters are lowered to them, unless `all` says that this isn't needed. -/
def CodeArgs [Inox.Bridge.FunTyping] (O : Oracle) (R : InputRead) (L : Link) (all : Bool) (h : Id)
    (ws : List Value) : Prop :=
  all = true ∨ ∃ ks k vs, (L.sig R).apps h = some (ks, k) ∧
    Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) ∧
    VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)

/-- Whether the lambdas of `q1` and `q2` come from one lambda of the input, whose captured variables
the query reads from the same variables, at the same types. -/
def lamPairB (L : Link) (q1 q2 : LamCode) : Bool :=
  (match lamInfo L (LamCode.codeVar q1), lamInfo L (LamCode.codeVar q2) with
    | some (c1, ps1, b1, h1), some (c2, ps2, b2, h2) => c1 == c2 && h1 == h2 &&
      exprBeq (.Lambda ps1 b1) (.Lambda ps2 b2)
    | _, _ => false) &&
  decide (lamCaps L (LamCode.codeVar q1) = lamCaps L (LamCode.codeVar q2)) &&
  (lamCaps L (LamCode.codeVar q2)).all fun p =>
    ltSameB L (LamCode.codeVar q1) (LamCode.codeVar q2) p.1

section
variable [inst : Inox.Bridge.FunTyping]

theorem lamLow_of_B {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program)
    (hG : ∀ e, GTSub R.program (R.stepGt e))
    {L : Link} {cs : List (Id × List Id)} {D : List Data} {q : LamCode} {kd : Id → LK} {h : Id}
    {vs : List Id} {ps : List Param} {b : Expr} {as : List (Id × Id)} {c : Id × Ty} {xs : List (Id × Ty)}
    {cnd : List Expr} (hpar : (sigOf q.eq).params = c :: xs)
    (hb : lamLowB R L cs D cnd q.eq kd h vs ps b as xs = true) :
    ∃ Ts U ks k b', RunTo O R.program (BodyH O R.program
        (bodyTys R L (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks b) cnd) (stepResTy (erase U)) b b' ∧
      LamLow R L cs D q h ps b' (lamCapCtx kd as) xs Ts U ks k := by
  unfold lamLowB at hb
  split at hb
  swap
  · cases hb
  next Ts U ks k hT hA =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hk⟩, hp⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hb
  obtain ⟨e', he', h4⟩ := List.any_eq_true.mp h4
  obtain ⟨b', hb', h4⟩ := List.any_eq_true.mp h4
  refine ⟨Ts, U, ks, k, b', ?_, by rw [hpar]; rfl, hT, hA, h1, hk, List.all_eq_true.mpr hp, h2, ?_, ?_,
    h5, fun T hT' => Option.isNone_iff_eq_none.mp (h0 T hT')⟩
  · obtain ⟨b1, hb1, h1, -⟩ := runTo_of_opBodies (P := R.program) hO hb'
    refine runTo_trans ?_ (runTo_weaken h1)
    rcases List.mem_cons.mp hb1 with rfl | hb1
    · exact runTo_refl
    · exact runTo_of_simpBodies hO hRsp hTW hG hb1
  · intro z e k' _ hz
    simp only [lamCapCtx, Option.map_eq_some_iff, Prod.mk.injEq] at hz
    obtain ⟨y, hy, rfl, -⟩ := hz
    exact ⟨y, rfl, h3 _ (Inox.Lowered.mem_of_lookup hy)⟩
  · rcases Bool.or_eq_true_iff.mp h4 with h4 | h4
    · exact ⟨e', he', k, lamLowersB_sound h4, .inl rfl⟩
    · split at h4
      · next k' hk' =>
        rw [Bool.and_eq_true] at h4
        rw [Inox.Lowered.LK.eqB_eq _ _ h4.1] at hk'
        exact ⟨e', he', .prim, lamLowersB_sound h4.2, .inr ⟨rfl, hk'⟩⟩
      · cases h4

/-- The variables that a closure of a lambda captures have their values in the query. -/
theorem envOk_caps {G : Graph} {O : Oracle} {P : Program} {S : LSig} {C : Inox.Lowered.Codes}
    {Cd : Vals} {CT : DCodes} {kd : Id → LK} {as : List (Id × Id)}
    {vs bs : List Binding} {ws : List Value}
    (h : List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧ lookup_var bs p.2 = .Ok v ∧
      CapVal S C Cd CT kd p.1 w v) as ws) :
    EnvOk G O P S.cmap C S.kinds Cd 1 (lamCapCtx kd as) (.Env [] vs) (.Env [] bs) CT := by
  intro z e k hz
  simp only [lamCapCtx, Option.map_eq_some_iff, Prod.mk.injEq] at hz
  obtain ⟨y, hy, rfl, rfl⟩ := hz
  obtain ⟨v, -, w, h1, h2, h3⟩ : ∃ v, v ∈ ws ∧ ∃ w, lookup_var vs z = .Ok w ∧
      lookup_var bs y = .Ok v ∧
      CapVal S C Cd CT kd z w v := by
    have hm := Inox.Lowered.mem_of_lookup hy
    clear hy
    induction h with
    | nil => cases hm
    | cons h _ ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨v, hv, h⟩ := ih hm
        exact ⟨v, List.mem_cons_of_mem _ hv, h⟩
  exact ⟨w, h1, h3.1, v, h3.2, fun f hf => by rw [fevalA]; exact h2⟩

/-- What the link gives of the lambda that the variable `c` of the query names: `c` has the code
of a closure of it, or the closure that applies the code, at the values that the query reads the
captured variables from. -/
theorem lamVarAll_of_info {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {c : Id} {clo : Bool} {ps : List Param} {b : Expr} {h : Id}
    (hi : lamInfo L c = some (clo, ps, b, h))
    (hf : (lamCaps L c).all (fun p => occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) &&
        L.capOk R c p) = true) :
    LamVarAll (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L)
      ((L.sig R).lamKind c)
      (if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
      (L.lcCode O (linkCd O R.program) R c ps b h ((lamCaps L c).map Prod.fst)) bs c ps b h
      (lamCaps L c) := by
  have hf' := List.all_eq_true.mp hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hf'
  unfold lamInfo at hi
  split at hi
  · next ps' b' h' hlc =>
    cases hi
    exact hL.vars bs hbs c ps b h hlc hf'
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hi
    obtain ⟨ps', b', h', hlm, rfl, rfl, rfl, rfl⟩ := hi
    exact hL.varsFn bs hbs c _ _ _ hlm hf'

/-- `lamVarAll_of_info`, for the values that the query has. -/
theorem lamVar_of_info {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {c : Id} {clo : Bool} {ps : List Param} {b : Expr} {h : Id}
    (hi : lamInfo L c = some (clo, ps, b, h))
    (hf : (lamCaps L c).all (fun p => occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) &&
        L.capOk R c p) = true) :
    LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L)
      ((L.sig R).lamKind c)
      (if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
      (L.lcCode O (linkCd O R.program) R c ps b h ((lamCaps L c).map Prod.fst)) bs c ps b h
      (lamCaps L c) :=
  (lamVarAll_of_info hL hbs hi hf).1

theorem defines_srcFun (R : InputRead) : DefinesAny noGraph R.program (srcFun R) := by
  intro f ps b h
  unfold srcFun at h
  split at h
  · next f0 tps ps' Ts U b' hl => cases h; exact ⟨rfl, f0, tps, Ts, U, hl⟩
  · cases h

theorem hasCtors_srcCtor (R : InputRead) : HasCtors R.program (srcCtor R) := by
  intro c fs h
  unfold srcCtor at h
  split at h
  · next c0 s ps hl =>
    split at h
    · next s0 Ts eq hs => cases h; exact ⟨c0, s, ps, s0, Ts, eq, hl, hs, rfl⟩
    · cases h
  · cases h

/-- The expressions that `valuedE` accepts have values. -/
theorem valuedE_val {O : Oracle} (hO : O.Sound) {R : InputRead} {Γ : List (Id × ValClass)} {env : Env} (hE : ClassEnv Γ env) :
    ∀ {n : Nat} {e : Expr}, valuedE R Γ n e = true → HasVal noGraph O R.program env e := by
  have cls : ∀ {e : Expr} {c : ValClass}, classOf (srcFun R) (srcCtor R) 1000 Γ e = some c →
      HasClass noGraph O R.program env e c := fun h =>
    classOf_val hO (defines_srcFun R) (hasCtors_srcCtor R) h hE
  intro n
  induction n with
  | zero => intro e h; cases h
  | succ n ih =>
    intro e h
    unfold valuedE at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨m, v, hv, -⟩ := cls hc
      exact ⟨m, v, hv⟩
    split at h
    · next c a b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨m, _, hc, t, rfl⟩ := cls h.1.1
      obtain ⟨m1, v1, h1⟩ := ih h.1.2
      obtain ⟨m2, v2, h2⟩ := ih h.2
      cases t
      · have hc := (Inox.FMono.feval_mono_all hO (Int.le_max_left m m2) c env).ok hc
        have h2 := (Inox.FMono.feval_mono_all hO (Int.le_max_right m m2) b env).ok h2
        exact ⟨max m m2, v2, by rw [fevalA, feval_boolA, hc]; exact h2⟩
      · have hc := (Inox.FMono.feval_mono_all hO (Int.le_max_left m m1) c env).ok hc
        have h1 := (Inox.FMono.feval_mono_all hO (Int.le_max_right m m1) a env).ok h1
        exact ⟨max m m1, v1, by rw [fevalA, feval_boolA, hc]; exact h1⟩
    · next c As es =>
      rw [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
      obtain ⟨m, vs, hvs⟩ := list_total hO fun a ha => ih (h.1 a ha)
      rcases h.2 with hk | hi
      · obtain ⟨fs, hk⟩ := Option.isSome_iff_exists.mp hk
        obtain ⟨c0, s, ps, s0, Ts, eq, h1, h2, -⟩ := hasCtors_srcCtor R c fs hk
        exact ⟨m, _, by rw [fevalA, hvs]; simp only [InputRead.program, fconstructA, h1, h2]; rfl⟩
      · exact ctorInv_val hO rfl hi hvs
    · cases h

/-- The values of a kind are of its class. -/
theorem kindClass_is {R : InputRead} {L : Link} {Cd : Vals} : ∀ {n : Nat} {k : LK} {v : Value},
    Has (L.sig R).kinds Cd k v → (kindClass R L n k).Is v
  | 0, k, v, h => by
    unfold kindClass
    exact ValClass.is_ofKind h
  | n + 1, k, v, h => by
    unfold kindClass
    split
    · next s heq =>
      cases heq
      split
      · next c i c' hf =>
        split
        · next s' ks hk =>
          cases h with
          | @data _ c0 tps ks0 vs hc hvs hd =>
          obtain ⟨ht, c1, hm⟩ := kinds_targs hc
          have hm := (List.mem_filter (p := fun q => q.1.2 == s)).mpr ⟨hm, beq_self_eq_true s⟩
          rw [hf] at hm
          cases List.mem_singleton.mp hm
          have ht : L.instTargs R s = tps := ht
          rw [ht, hc] at hk
          cases hk
          refine ⟨tps, vs, rfl, ?_⟩
          clear hc hf hm ht hd
          induction ks generalizing vs with
          | nil => cases hvs; trivial
          | cons k ks ih => cases hvs with | tupleCons h1 h2 => exact ⟨kindClass_is h1, ih h2⟩
        · exact ValClass.is_ofKind h
      · exact ValClass.is_ofKind h
    · exact ValClass.is_ofKind h

/-- A term that `exprTerm?` accepts has the value of its expression of the input, in an environment of the
input whose variables are lowered as `ctx` says. -/
theorem exprTerm_spec {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    {Γ : List (Id × Ty)}
    (hEnv : EnvTy (dataOf r) Γ
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) Γ
      (.Env [] bs) M) {pre : Id → Option Id}
    {ctx : Id → Option (Expr × LK)} {B0 : Int} {bsI : List Binding}
    (hE : EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (L.sig R).kinds (CodeTy O R L) B0 ctx (.Env [] bsI) (.Env [] bs)
      (linkCT O (linkCd O R.program) R L)) {k : LK} {T : Ty} {u : SmtTerm} {e : Expr}
    (h : exprTerm? R L (dataOf r) (sigsR r)
      Γ pre ctx k T u = some e) :
    ∃ m v w, feval noGraph O R.program m (.Env [] bsI) e = .Ok w ∧
      HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) k w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w v
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨sg, h⟩ : ∃ sg, exprTermAt? sg R L (dataOf r) (sigsR r) Γ pre ctx k T u = some e :=
    (Option.or_eq_some_iff.mp h).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.2⟩
  unfold exprTermAt? at h
  extract_lets e' e0 at h
  obtain ⟨h, he⟩ := Option.ite_none_right_eq_some.mp h
  rw [← Option.some.inj he]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hT⟩, hval⟩, hlow⟩ := h
  split at hT
  swap
  · cases hT
  next k' hk' =>
  cases tyBeq_eq _ _ hT
  -- the variables of the input have values of the classes of their kinds
  obtain ⟨m, w, hwv⟩ := valuedE_val hO (env := .Env [] bsI) (by
    intro x d hx
    obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
    obtain ⟨⟨a, k0⟩, hctx, he⟩ := Option.map_eq_some_iff.mp hy
    cases he
    obtain ⟨w, h1, h2, -⟩ := hE _ _ _ hctx
    exact ⟨w, h1, kindClass_is h2⟩) hval
  obtain ⟨hHas, v, hVK, B, hB⟩ := (lamLowersB_sound hlow).elim (fun h => hL.sim.low h hE rfl m w hwv)
    (fun h => hL.sim.low h (envOk_sbvView hE) rfl m w hwv)
  obtain ⟨hvT, hve⟩ := ev hO hty hS hP.data (call_ty' hO hty hS hP B)
    (infer_sound (dataOk_of_check hD) (foData_of_check hD) _ _ _ _ hk') _ v hEnv (hB B le_rfl)
  exact ⟨m, v, w, hwv, hvT, hu ▸ hve M hw (hcalls B) hV, hHas, hVK⟩

/-- **The condition of a lambda holds in its closures**, at any arguments, where that of the query does. -/
theorem lamCond_true {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    {Γ : List (Id × Ty)}
    (hEnv : EnvTy (dataOf r) Γ
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) Γ
      (.Env [] bs) M) {kd : Id → LK} {as : List (Id × Id)}
    {B0 : Int} {bsI : List Binding}
    (hE : EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (L.sig R).kinds (CodeTy O R L) B0 (lamCapCtx kd as) (.Env [] bsI) (.Env [] bs)
      (linkCT O (linkCd O R.program) R L)) {ps : List Param} {u : SmtTerm}
    (hu : __smtx_model_eval M u = SmtValue.Boolean true) :
    ∀ xs bx, bind_all (param_ids ps) xs = .Ok bx → ∀ e ∈ lamCond R L (dataOf r) (sigsR r)
      Γ kd as ps u,
      ∃ m, feval noGraph O R.program m (.Env [] (append_env bx bsI)) e = .Ok (.BoolV true) := by
  intro xs bx hbx e he
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp he
  obtain ⟨hD, he⟩ := Option.ite_none_right_eq_some.mp he
  obtain ⟨he, hx⟩ := Option.filter_eq_some_iff.mp he
  obtain ⟨m, v, w, hwv, hv, hev, hH, hVK⟩ :=
    exprTerm_spec hO hL hty hS hD hP hEnv hw hcalls hV hE he
  rw [eval_of_conjuncts hu t ht] at hev
  have hwb : w = .BoolV true := by
    cases hH
    next b =>
    cases vk_bool_eq hVK
    cases b
    · simp [trV] at hev
    · rfl
  subst hwb
  refine ⟨m, ?_⟩
  rw [← hwv]
  refine Inox.FLocal.feval_local (fun z hz => lookup_bind_not bsI hbx fun hm => ?_) m
  have := List.all_eq_true.mp hx z hm
  simp [hz] at this

/-- **The applications of the lambdas of the query run their bodies**, in the graph of the link. -/
theorem lamCode_runs {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs : List Value} (hD : Decides O R.program) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hG : G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {u : SmtTerm} {e : Equation}
    (he : lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true) {q : LamCode}
    (hq : lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e =
      some q) :
    q.Runs G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamOkB at he
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c C xs hpar =>
  rw [hpar] at hq
  cases hq
  split at he
  swap
  · cases he
  next clo ps b h hi =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨hc, hf⟩, hlow⟩, hC⟩ := he
  have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
    split at hc
    · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
    · cases hc
  obtain ⟨Ts, U, ks, k, b', hbb, hl⟩ :=
    lamLow_of_B hO hRsp hTW hL.steps (q := lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e c C) hpar hlow
  obtain ⟨ws0, ws, B, hcv, hj, hB, hcd, hcap⟩ := lamVar_of_info hL hbs hi hf
  have hcode := hV c C hc _ hcv
  intro hg
  replace hbb : AppsTo O R.program _ _ _ _ := appsTo_of_body hO hbb (w := .ClosureV ps b (.Env [] ws0))
    (lamCond_true hO hL hty hS hP hEnv hw hcalls hV (envOk_caps hcap) hg) fun h => ⟨_, h⟩
  refine ⟨[], bs, ⟨hEnv, fun z T hz => ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
    exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩
  · cases clo with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hC
      obtain ⟨hCi, hname⟩ := hC
      obtain rfl : C = .IntegerType := by cases C <;> simp_all
      exact runsIn_of_code (hinst ▸ mkTyping_params Hs) hO hD hTW (classCd_link hO.toSoundRest) hG hL.sim hty hS hP hl hpar hname hj hB hcd
        hbb (envOk_caps hcap) (hL.names bs hbs) hEnv hcode
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hC
      obtain ⟨hCf, happ⟩ := hC
      split at hCf
      swap
      · cases hCf
      next As B' =>
      exact runsIn_of_clo hinst hO hD hTW (classCd_link hO.toSoundRest) hG hL.sim hty hS hP hl hpar (tysBeq_eq _ _ hCf)
        (fun s hs hn => (happ s hs).resolve_left fun h => h hn) hj hB hcd hbb (envOk_caps hcap)
        (hL.names bs hbs) hEnv hcode

/-! ### The lambdas of the bodies of functions -/

/-- Distinct variables bound to values have these. -/
theorem lookups_zipBind {α : Type} {R : α → Value → Prop} (g : α → Id) :
    ∀ {as : List α} {ws : List Value}, (as.map g).Nodup → List.Forall₂ R as ws →
      List.Forall₂ (fun a w => lookup_var (Inox.Classes.zipBind (as.map g) ws) (g a) = .Ok w ∧
        R a w) as ws
  | [], [], _, .nil => .nil
  | a :: as, w :: ws, hn, .cons h hs => by
    simp only [List.map_cons, List.nodup_cons] at hn
    refine .cons ⟨by simp [Inox.Classes.zipBind, lookup_var], h⟩ ?_
    refine (forall₂_mem (lookups_zipBind g hn.2 hs)).imp fun a' w' ⟨ha', hw', hr⟩ => ⟨?_, hr⟩
    have hne : g a' ≠ g a := fun e => hn.1 (e ▸ List.mem_map_of_mem ha')
    simp only [Inox.Classes.zipBind, List.map_cons, List.zip_cons_cons, lookup_var] at hw' ⊢
    simp only [hne, ↓reduceDIte, hw']
where
  forall₂_mem {α β : Type} {P : α → β → Prop} : ∀ {as : List α} {bs : List β},
      List.Forall₂ P as bs → List.Forall₂ (fun a b => a ∈ as ∧ P a b) as bs
    | [], [], .nil => .nil
    | _ :: _, _ :: _, .cons h hs =>
      .cons ⟨List.mem_cons_self, h⟩ ((forall₂_mem hs).imp fun _ _ ⟨h1, h2⟩ =>
        ⟨List.mem_cons_of_mem _ h1, h2⟩)

theorem exists_of_forall₂ {α β : Type} {P : α → β → Prop} : ∀ {as : List α} {bs : List β},
    List.Forall₂ P as bs → ∀ a ∈ as, ∃ b, P a b
  | _ :: _, _ :: _, .cons h hs, a, ha => (List.mem_cons.mp ha).elim (fun e => e ▸ ⟨_, h⟩)
    (exists_of_forall₂ hs a)

/-- A term that `capValB` accepts has the value of a value of its type. -/
theorem capVal_spec {D : List Data} (hty : LogosTyping) (hD : dataCheck D = true)
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hw : model_wf M) (hEnv : EnvTy D Γ env)
    (hV : VarsOk D Γ env M) (hB : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {T : Ty} {u : SmtTerm} (h : capValB D Γ T u = true) :
    ∃ v, HasV D v T ∧ __smtx_model_eval M u = trV D v := by
  simp only [capValB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨⟨⟨hk, hnr⟩, hv⟩, ht⟩ | ⟨z, -, hu, hz⟩
  · simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    obtain ⟨h1, h2⟩ := hty.1 M u hw hv.1
    exact typed_invB (dataOk_of_check hD) (fragTy_of_kind (foData_of_check hD) hk) hnr
      (h1.trans ht) h2
  · split at hz
    · next T' hT' =>
      cases tyBeq_eq _ _ hz
      obtain ⟨v, hv⟩ := hB _ _ hT'
      exact ⟨v, hEnv _ _ hT' v hv, by rw [hu]; exact hV _ _ hT' v hv⟩
    · cases hz

/-- A term that `capCodeB` accepts has the value of the code of a function value of the input that
the function `g` applies. -/
theorem capCode_spec {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph} [G.Reads]
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {g : Id} {u : SmtTerm}
    (h : capCodeB R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) g u =
      true) :
    ∃ v w, HasV (dataOf r) v .IntegerType ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) (.code g) w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) w v
        (linkCT O (linkCd O R.program) R L) := by
  simp only [capCodeB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨z, -, ⟨rfl, hz⟩, h⟩ := h
  have hz : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup z.1 =
      some .IntegerType := by
    split at hz
    · assumption
    · cases hz
  suffices h : ∃ v w, lookup_var bs z.1 = .Ok v ∧
      Has (L.sig R).kinds (CodeTy O R L) (.code g) w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) w v
        (linkCT O (linkCd O R.program) R L) by
    obtain ⟨v, w, h1, h2, h3⟩ := h
    refine ⟨v, w, ?_, hV _ _ hz v h1, h2, h3⟩
    obtain ⟨ps, b, e, rfl⟩ : ∃ ps b e, w = .ClosureV ps b e := by
      cases h2 with | code hcd => exact codeTy_clo hcd
    obtain ⟨_, _, _, j, B, -, rfl, -, -⟩ := vk_code_clo h3
    simp [HasV]
  rcases h with h | h
  · split at h
    swap
    · cases h
    next x hx =>
    split at h
    swap
    · cases h
    next y g' hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨bsI, B0, hE⟩ := hL.env bs hbs
    obtain ⟨w, -, h1, v, h2, h3⟩ := hE _ _ _ hc
    have h3 := h3 (max B0 1) (le_max_left _ _)
    simp only [fevalA, env_vars] at h3
    exact ⟨v, w, h3, h1, h2⟩
  · split at h
    swap
    · cases h
    next ps b h' hi =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hf⟩ := h
    obtain ⟨ws0, ws, B, h1, h2, h3, h4, -⟩ := lamVar_of_info hL hbs hi hf
    exact ⟨_, _, h1, .code h4, Inox.Lowered.vk_code_of h2 h3⟩

/-- The guard of a lambda of the body of a function gives its definitions. -/
theorem guard_defs {M : SmtModel} {g : SmtTerm} : ∀ {ds : List (SmtTerm × SmtTerm)},
    __smtx_model_eval M (ds.foldr defGuard g) = SmtValue.Boolean true →
    (∀ d ∈ ds, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) ∧
      __smtx_model_eval M g = SmtValue.Boolean true
  | [], h => ⟨fun _ hd => (List.not_mem_nil hd).elim, h⟩
  | (a, b) :: ds, h => by
    simp only [List.foldr_cons, defGuard] at h
    split at h
    · next hb =>
      subst hb
      obtain ⟨h1, h2⟩ := (eval_and_true_iff M _ _).mp h
      obtain ⟨h3, h4⟩ := guard_defs h2
      exact ⟨List.forall_mem_cons.mpr
        ⟨by simp [__smtx_model_eval, __smtx_model_eval_eq, native_veq, h1], h3⟩, h4⟩
    · obtain ⟨h1, h2⟩ := (eval_and_true_iff M _ _).mp h
      obtain ⟨h3, h4⟩ := guard_defs h2
      exact ⟨List.forall_mem_cons.mpr ⟨h1, h3⟩, h4⟩

/-- **The model of the captured variables.** Where the terms `ts` have the values `fs`, a term with these
in the place of the constants `ps` has its value in a model where the constants are `fs`, and where the
calls agree still. -/
theorem caps_model {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hty : LogosTyping) (hS : SigOk D S) {M : SmtModel} (hw : model_wf M) {ps : List (Id × Ty)}
    {ts : List SmtTerm} {fs : List Value} (hn : (ps.map Prod.fst).Nodup)
    (hfr : ∀ p ∈ ps, ∀ s ∈ S, p.1 ≠ s.name) (hv : List.Forall₂ (HasV D) fs (ps.map Prod.snd))
    (he : ts.map (__smtx_model_eval M) = fs.map (trV D)) (hp : paramsB (ptys D ps) ts = true) :
    ∃ M', model_wf M' ∧ (∀ m, CallsOk G O P D S m M → CallsOk G O P D S m M') ∧
      (∀ x T v, ((x, T), v) ∈ ps.zip fs →
        __smtx_model_eval M' (.UConst (nm x) (trT D T)) = trV D v) ∧
      ∀ t, noBinder t = true →
        __smtx_model_eval M (substSmt (bindParams (ptys D ps) ts) t) = __smtx_model_eval M' t := by
  obtain ⟨hwf, hcalls, -⟩ := bound_model' (G := G) (O := O) (P := P) hS
    (s := { name := "", params := ps, ret := .BooleanType }) hfr hw hv
  refine ⟨_, hwf, hcalls, fun x T v h => ?_, fun t ht => ?_⟩
  · simp only [__smtx_model_eval]
    rw [lookup_setConsts, bindingOf_zip hn h]
  · rw [eval_subst (params_of_paramsB hty hw hp).1 M t ht, bindingValues_bindParams, he]

omit [ByResults] in
/-- A constant whose name is none of `ps` stays where terms replace the constants of `ps`. -/
theorem substSmt_const {D : List Data} {ps : List (Id × Ty)} {ts : List SmtTerm} {x : Id} {T : SmtType}
    (h : ∀ p ∈ ps, p.1 ≠ x) : substSmt (bindParams (ptys D ps) ts) (.UConst (nm x) T) = .UConst (nm x) T := by
  have : (bindParams (ptys D ps) ts).find? (fun e => e.1 == nm x && e.2.1 == T) = none := by
    refine List.find?_eq_none.mpr fun e he h' => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    simp only [bindParams, List.mem_iff_getElem, List.length_zipWith, List.getElem_zipWith] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hi : i < ps.length := by simp only [ptys, List.length_map] at hi; omega
    exact h _ (List.getElem_mem hi) (nm_inj (by simpa [ptys] using h'.1))
  simp only [substSmt, substConst, this]

/-- A term that `capExprB` accepts has the value of an expression of the input. -/
theorem capExpr_spec {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {X : List (Id × Ty × LK)}
    (hX : ∀ x ∈ X, ∃ v w, HasV (dataOf r) v x.2.1 ∧
      __smtx_model_eval M (.UConst (nm x.1) (trT (dataOf r) x.2.1)) = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) x.2.2 w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) x.2.2 w v
        (linkCT O (linkCd O R.program) R L)) {k : LK} {T : Ty} {u : SmtTerm}
    (h : capExprB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) X k T u = true) :
    ∃ v w, HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) k w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w v
        (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨bsI, B0, hE⟩ := hL.env bs hbs
  have : Nonempty Value := ⟨.UnitV⟩
  choose! q w hq hqe hwh hwk using hX
  -- the variables of the constants, and the others
  have look : ∀ (g : Id × Ty × LK → Value) (bs' : List Binding) (y : Id),
      (∃ a, (y, a) ∈ X ∧ X.lookup y = some a ∧
        lookup_var (X.map (fun x => Binding.Binding x.1 (g x)) ++ bs') y = .Ok (g (y, a))) ∨
      (X.lookup y = none ∧ (∀ x ∈ X, x.1 ≠ y) ∧
        lookup_var (X.map (fun x => Binding.Binding x.1 (g x)) ++ bs') y = lookup_var bs' y) := by
    intro g bs' y
    clear hq hqe hwh hwk he h
    induction X with
    | nil => exact .inr ⟨rfl, fun _ h => (List.not_mem_nil h).elim, rfl⟩
    | cons x X ih =>
      obtain ⟨z, a⟩ := x
      by_cases hy : y = z
      · subst hy
        exact .inl ⟨a, .head _, by simp, by simp [lookup_var]⟩
      · rcases ih with ⟨a', h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact .inl ⟨a', .tail _ h1, by simp [List.lookup_cons, beq_false_of_ne hy, h2],
            by simp [lookup_var, hy, h3]⟩
        · exact .inr ⟨by simp [List.lookup_cons, beq_false_of_ne hy, h1],
            List.forall_mem_cons.mpr ⟨fun h => hy h.symm, h2⟩, by simp [lookup_var, hy, h3]⟩
  have lookT : ∀ (Γ : List (Id × Ty)) (y : Id), (X.map (fun x => (x.1, x.2.1)) ++ Γ).lookup y =
      match X.lookup y with
      | some a => some a.1
      | none => Γ.lookup y := by
    intro Γ y
    clear hq hqe hwh hwk he h look
    induction X with
    | nil => rfl
    | cons x X ih =>
      obtain ⟨z, a⟩ := x
      simp only [List.map_cons, List.cons_append, List.lookup_cons]
      cases y == z
      · exact ih
      · rfl
  obtain ⟨-, v, w', -, h⟩ := exprTerm_spec hO hL hty hS hD hP
    (bs := X.map (fun x => Binding.Binding x.1 (q x)) ++ bs)
    (bsI := X.map (fun x => Binding.Binding x.1 (w x)) ++ bsI) (B0 := B0) (by
      intro y T' hy v hv
      rw [lookT] at hy
      rcases look q bs y with ⟨a, h1, h2, h3⟩ | ⟨h1, -, h3⟩
      · simp only [h2, Option.some.injEq] at hy
        simp only [env_vars, h3, Result.Ok.injEq] at hv
        rw [← hy, ← hv]
        exact hq _ h1
      · simp only [h1] at hy
        simp only [env_vars, h3] at hv
        exact hEnv _ _ hy v hv) hw hcalls (by
      intro y T' hy v hv
      rw [lookT] at hy
      rcases look q bs y with ⟨a, h1, h2, h3⟩ | ⟨h1, -, h3⟩
      · simp only [h2, Option.some.injEq] at hy
        simp only [env_vars, h3, Result.Ok.injEq] at hv
        rw [← hy, ← hv]
        exact hqe _ h1
      · simp only [h1] at hy
        simp only [env_vars, h3] at hv
        exact hV _ _ hy v hv) (by
      intro x e' k' hx
      rcases look w bsI x with ⟨a, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only [h2, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        refine ⟨_, h3, hwh _ h1, _, hwk _ h1, fun fuel _ => ?_⟩
        rcases look q bs x with ⟨a', -, h2', h3'⟩ | ⟨h1', -, -⟩
        · rw [h2] at h2'
          cases h2'
          rw [fevalA]
          exact h3'
        · rw [h2] at h1'
          cases h1'
      · simp only [h1] at hx
        obtain ⟨hx, hfr⟩ := Option.filter_eq_some_iff.mp hx
        obtain ⟨w0, h4, h5, v0, h6, h7⟩ := hE _ _ _ hx
        refine ⟨w0, by simp only [env_vars, h3]; exact h4, h5, v0, h6, fun fuel hfl => ?_⟩
        rw [← h7 fuel hfl]
        refine Inox.FLocal.feval_local (fun z hz => ?_) fuel
        rcases look q bs z with ⟨a, h1', -, -⟩ | ⟨-, -, h3'⟩
        · have := List.all_eq_true.mp hfr _ h1'
          simp [hz] at this
        · exact h3') he
  exact ⟨v, w', h⟩

/-- **The call of a function that lifts a lambda of the body of a function has the value of the
code of the function value of the lambda** (`letsFn`), in the values `wf` of the variables that it
captures, where the terms of its arguments have the values `f` that these are lowered to. -/
theorem liftCall_spec {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {M : SmtModel}
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {ps : List Param} {b : Expr} {k : LK}
    (hlk : (L.sig R).lams s.name = some (ps, b, k)) {α : Type} {as : List α} {src : α → Id}
    {ty : α → Ty} {tm : α → SmtTerm} {f wf : α → Value}
    (hsrc : ((L.sig R).lamArgs s.name).map Prod.fst = as.map src)
    (hst : s.params.map Prod.snd = as.map ty) (hn : (as.map src).Nodup)
    (hf : ∀ a ∈ as, HasV (dataOf r) (f a) (ty a))
    (hfe : ∀ a ∈ as, __smtx_model_eval M (tm a) = trV (dataOf r) (f a))
    (hwf : ∀ a ∈ as, Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind s.name (src a)) (wf a))
    (hwfk : ∀ a ∈ as, VK (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      ((L.sig R).lamKind s.name (src a)) (wf a) (f a) (linkCT O (linkCd O R.program) R L)) :
    letsIn ps ((L.sig R).lamDefs s.name) = true ∧
    (∀ a ∈ as, lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) (src a) = .Ok (wf a)) ∧
    Has (L.sig R).kinds (CodeTy O R L) k (letsFn O R.program ((L.sig R).lamDefs s.name) ps b
      (Inox.Classes.zipBind (as.map src) (as.map wf))) ∧
    ∃ v', VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k
        (letsFn O R.program ((L.sig R).lamDefs s.name) ps b
          (Inox.Classes.zipBind (as.map src) (as.map wf))) v' (linkCT O (linkCd O R.program) R L) ∧
      HasV (dataOf r) v' s.ret ∧
      __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (as.map tm)) =
        trV (dataOf r) v' ∧
      Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M
        (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (as.map tm)) := by
  have hb : ∀ a ∈ as,
      lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) (src a) = .Ok (wf a) := by
    intro a ha
    obtain ⟨w, h1, rfl⟩ := exists_of_forall₂ (lookups_zipBind src hn
      (Inox.Joined.forall₂_of_map (P := fun a v => v = wf a) wf as fun _ _ => rfl)) a ha
    exact h1
  obtain ⟨hds, hLf⟩ := hL.lifts _ ps b _ hlk
  have hargs : List.Forall₂ (fun x v => ∃ w,
      lookup_var (Inox.Classes.zipBind (as.map src) (as.map wf)) x = .Ok w ∧
      LamArgV (linkCT O (linkCd O R.program) R L) (L.sig R) (codesT O R.program (linkCd O R.program))
        (CodeTy O R L) s.name x w v) (as.map src) (as.map f) :=
    List.forall₂_map_left_iff.mpr (Inox.Joined.forall₂_of_map f as fun a ha =>
      ⟨wf a, hb a ha, hwf a ha, hwfk a ha⟩)
  obtain ⟨hhas, v', hvk, gc, hgc, hgv⟩ := hLf (Inox.Classes.zipBind (as.map src) (as.map wf)) _
    (List.forall₂_map_left_iff.mp
      (Eq.subst (motive := fun l => List.Forall₂ _ l (as.map f)) hsrc.symm hargs))
  have hvs : List.Forall₂ (HasV (dataOf r)) (as.map f) (s.params.map Prod.snd) := by
    rw [hst]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (List.forall₂_same.mpr hf))
  have hsr : SRes G O (linkProgram R r L0) 1 s (as.map f) v' := .inl ⟨hsp, by
    rw [Inox.Bridge.fcall_graph hgc (by decide)]
    exact hgv⟩
  have hfe' : (as.map tm).map (__smtx_model_eval M) = (as.map f).map (trV (dataOf r)) := by
    simp only [List.map_map]
    exact List.map_congr_left hfe
  refine ⟨hds, hb, hhas, v', hvk, sres_hasV hO hty hS hP hs hvs hsr, ?_,
    s, hs, _, _, rfl, hfe', hvs, 1, v', hsr⟩
  rw [eval_spine _ _ _ rfl, ← eval_of_sres hcalls hs hvs hsr, hfe']

/-- The call `u` of the function that lifts a lambda of the body of a function has the value of the
code of the function value of the lambda (`letsFn`) in values of the variables that it captures, of
their kinds, where its arguments have values of the input, of which `Q` holds. -/
theorem liftTerm_specQ {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {M : SmtModel}
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {u : SmtTerm}
    (hu : u = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs u))
    {ps : List Param} {b : Expr} {k : LK} (hlk : (L.sig R).lams s.name = some (ps, b, k))
    (hla : ((L.sig R).lamArgs s.name).length = s.params.length)
    (hlu : (smtArgs u).length = s.params.length)
    (hnd : (((L.sig R).lamArgs s.name).map Prod.fst).Nodup)
    {Q : SmtTerm × (Id × Id) × (Id × Ty) → Value → Prop}
    (hargs : ∀ a ∈ (smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params),
      ∃ v w, HasV (dataOf r) v a.2.2.2 ∧ __smtx_model_eval M a.1 = trV (dataOf r) v ∧
        Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind s.name a.2.1.1) w ∧
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          ((L.sig R).lamKind s.name a.2.1.1) w v (linkCT O (linkCd O R.program) R L) ∧ Q a w) :
    ∃ vs v', (∀ a ∈ (smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params), ∃ w,
        lookup_var vs a.2.1.1 = .Ok w ∧ Q a w) ∧
      (∀ p ∈ (L.sig R).lamArgs s.name, ∃ w, lookup_var vs p.1 = .Ok w ∧
        Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind s.name p.1) w) ∧
      HasV (dataOf r) v' s.ret ∧ __smtx_model_eval M u = trV (dataOf r) v' ∧
      Has (L.sig R).kinds (CodeTy O R L) k (letsFn O R.program ((L.sig R).lamDefs s.name) ps b vs) ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k
        (letsFn O R.program ((L.sig R).lamDefs s.name) ps b vs) v'
        (linkCT O (linkCd O R.program) R L) ∧
      Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M u := by
  generalize hl : (smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params) = l at hargs ⊢
  have hl1 : l.map (·.1) = smtArgs u := by
    rw [← hl]; exact List.map_fst_zip (by simp; omega)
  have hl2 : l.map (·.2) = ((L.sig R).lamArgs s.name).zip s.params := by
    rw [← hl]; exact List.map_snd_zip (by simp; omega)
  have hl3 : (L.sig R).lamArgs s.name = l.map (·.2.1) := by
    rw [show l.map (·.2.1) = (l.map (·.2)).map (·.1) by simp only [List.map_map]; rfl, hl2,
      List.map_fst_zip (by omega)]
  have hsrc : ((L.sig R).lamArgs s.name).map Prod.fst = l.map (·.2.1.1) := by
    rw [hl3, List.map_map]; rfl
  have hst : s.params.map Prod.snd = l.map (·.2.2.2) := by
    rw [show l.map (·.2.2.2) = ((l.map (·.2)).map (·.2)).map (·.2) by
      simp only [List.map_map]; rfl, hl2, List.map_snd_zip (by omega)]
  have : Nonempty Value := ⟨.UnitV⟩
  choose! q w hq hqe hwh hwk hwQ using hargs
  obtain ⟨-, hb, hh, v', hvk, hvT, hve, hcd⟩ := liftCall_spec hO hL hty hS hP hcalls hs hsp hlk
    hsrc hst (hsrc ▸ hnd) hq hqe hwh hwk
  refine ⟨_, v', fun a ha => ⟨_, hb a ha, hwQ a ha⟩, fun p hp => ?_, hvT, ?_, hh, hvk, ?_⟩
  · rw [hl3] at hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, hb a ha, hwh a ha⟩
  · rw [hu, ← hve, hl1]
  · rw [hu, ← hl1]
    exact hcd

/-- The call `u` of the function that lifts a lambda of the body of a function has the value of the
code of the function value of the lambda (`letsFn`) in values of the variables that it captures, of
their kinds, where its arguments have values of the input. -/
theorem liftTerm_spec {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {M : SmtModel}
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {u : SmtTerm}
    (hu : u = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs u))
    {ps : List Param} {b : Expr} {k : LK} (hlk : (L.sig R).lams s.name = some (ps, b, k))
    (hla : ((L.sig R).lamArgs s.name).length = s.params.length)
    (hlu : (smtArgs u).length = s.params.length)
    (hnd : (((L.sig R).lamArgs s.name).map Prod.fst).Nodup)
    (hargs : ∀ a ∈ (smtArgs u).zip (((L.sig R).lamArgs s.name).zip s.params),
      ∃ v w, HasV (dataOf r) v a.2.2.2 ∧ __smtx_model_eval M a.1 = trV (dataOf r) v ∧
        Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind s.name a.2.1.1) w ∧
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          ((L.sig R).lamKind s.name a.2.1.1) w v (linkCT O (linkCd O R.program) R L)) :
    ∃ vs v', (∀ p ∈ (L.sig R).lamArgs s.name, ∃ w, lookup_var vs p.1 = .Ok w ∧
        Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind s.name p.1) w) ∧
      HasV (dataOf r) v' s.ret ∧ __smtx_model_eval M u = trV (dataOf r) v' ∧
      Has (L.sig R).kinds (CodeTy O R L) k (letsFn O R.program ((L.sig R).lamDefs s.name) ps b vs) ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k
        (letsFn O R.program ((L.sig R).lamDefs s.name) ps b vs) v'
        (linkCT O (linkCd O R.program) R L) ∧
      Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M u := by
  obtain ⟨vs, v', -, h⟩ := liftTerm_specQ hO hL hty hS hP hcalls hs hsp hu hlk hla hlu hnd (Q := fun _ _ => True)
    fun a ha => let ⟨v, w, h1, h2, h3, h4⟩ := hargs a ha; ⟨v, w, h1, h2, h3, h4, trivial⟩
  exact ⟨vs, v', h⟩

/-- The applications of codes of function values, by the functions `s` of the query that `appRes` accepts,
have in the model the value of the lowering of a result of a function value `f` at some arguments: that which
the code is of, or another where the application has no value (`DefaultsOk`). -/
class AppsValued (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (M : SmtModel) : Prop where
  val : ∀ s ∈ sigsR r, s.prop = false → ∀ ks k, appRes R L (dataOf r) s = some (ks, k) →
    ∀ c, CodeTy O R L s.name c → ∀ j B,
      codesAt (linkCT O (linkCd O R.program) R L) s.name (codesT O R.program (linkCd O R.program)) j = some B →
      B c → ∀ vs ws, Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
        (linkCT O (linkCd O R.program) R L) →
      List.Forall₂ (HasV (dataOf r)) (.IntV j :: ws) (s.params.map Prod.snd) →
      ∃ w, HasV (dataOf r) w s.ret ∧
        applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef (dataOf r)).ty))
          ((.IntV j :: ws).map (trV (dataOf r))) = trV (dataOf r) w ∧
        ∃ v, VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v w
            (linkCT O (linkCd O R.program) R L) ∧
          ∃ f i B' xs xs' n, CodeTy O R L s.name f ∧
            codesAt (linkCT O (linkCd O R.program) R L) s.name (codesT O R.program (linkCd O R.program)) i =
              some B' ∧ B' f ∧
            Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs) ∧
            VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks xs xs'
              (linkCT O (linkCd O R.program) R L) ∧ apply O R.program true n f xs = .Ok v

/-- The values of the arguments of a call, with those of the input that they are lowered from. -/
theorem capArgs {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {M : SmtModel} :
    ∀ {us : List SmtTerm} {ks : List LK} {ps : List (Id × Ty)}, us.length = ps.length → ks.length = ps.length →
    (∀ a ∈ us.zip (ks.zip ps), ∃ v w, HasV (dataOf r) v a.2.2.2 ∧
      __smtx_model_eval M a.1 = trV (dataOf r) v ∧ Has (L.sig R).kinds (CodeTy O R L) a.2.1 w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) a.2.1 w v
        (linkCT O (linkCd O R.program) R L)) →
    ∃ vs ws, Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) ∧
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
        (linkCT O (linkCd O R.program) R L) ∧
      List.Forall₂ (HasV (dataOf r)) ws (ps.map Prod.snd) ∧
      us.map (__smtx_model_eval M) = ws.map (trV (dataOf r))
  | [], [], [], _, _, _ => ⟨[], [], .tupleNil, trivial, .nil, rfl⟩
  | u :: us, k :: ks, p :: ps, h1, h2, h => by
    obtain ⟨v, w, hv, he, hw, hk⟩ := h (u, k, p) (by simp)
    obtain ⟨vs, ws, h3, h4, h5, h6⟩ := capArgs (us := us) (ks := ks) (ps := ps) (by simpa using h1)
      (by simpa using h2) fun a ha => h a (by simp only [List.zip_cons_cons]; exact .tail _ ha)
    exact ⟨w :: vs, v :: ws, .tupleCons hw h3, ⟨hk, h4⟩, .cons hv h5, by simp only [List.map_cons, he, h6]⟩
  | [], _ :: _, [], _, h, _ | _ :: _, _, [], h, _, _ | [], _, _ :: _, h, _, _ | _ :: _, [], _ :: _, _, h, _ => by
    simp at h

theorem AppsValued.congr {O : Oracle} {R : InputRead} {r : TermSteps} {L L' : Link} {M : SmtModel}
    (h : AppsValued O R r L M) (h1 : ∀ s, appRes R L' (dataOf r) s = appRes R L (dataOf r) s)
    (h2 : CodeTy O R L' = CodeTy O R L) (h3 : linkCT O (linkCd O R.program) R L' = linkCT O (linkCd O R.program) R L)
    (h4 : (L'.sig R).kinds = (L.sig R).kinds) (h5 : (L'.sig R).cmap = (L.sig R).cmap) :
    AppsValued O R r L' M := by
  refine ⟨fun s hs hp ks k hr => ?_⟩
  rw [h1] at hr
  rw [h2, h3, h4, h5]
  exact h.val s hs hp ks k hr

theorem AppsValued.link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph} {vs : List Value}
    {M : SmtModel} (h : AppsValued O R r L0 M) (hL : LamsLinked O R r L0 L G vs) : AppsValued O R r L M := by
  obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact h.congr (fun _ => rfl) rfl rfl rfl rfl

/-- The application of a code to arguments that have values of the kinds of its parameters has the value of a
result of its type. -/
theorem capApp_spec {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0) {M : SmtModel}
    [hdv : AppsValued O R r L0 M] {s : Sig} (hs : s ∈ sigsR r) (hsp : s.prop = false) {u : SmtTerm}
    (hu : u = spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (smtArgs u)) {ks : List LK} {k : LK}
    (hr : appRes R L (dataOf r) s = some (ks, k)) (hlk : ks.length + 1 = s.params.length)
    (hlu : (smtArgs u).length = s.params.length)
    (hargs : ∀ a ∈ (smtArgs u).zip ((.code s.name :: ks).zip s.params), ∃ v w, HasV (dataOf r) v a.2.2.2 ∧
      __smtx_model_eval M a.1 = trV (dataOf r) v ∧ Has (L.sig R).kinds (CodeTy O R L) a.2.1 w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) a.2.1 w v
        (linkCT O (linkCd O R.program) R L)) :
    ∃ v w, HasV (dataOf r) v s.ret ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) k w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w v (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨vs, ws, hHas, hvks, hvT, hev⟩ := capArgs (R := R) (L := L) (r := r) (O := O) (M := M) hlu
    (by simpa using hlk) hargs
  cases hHas with
  | @tupleCons _ _ c vs hc hHas =>
  cases hc with
  | code hcd =>
  cases ws with
  | nil => simp [VKs] at hvks
  | cons w0 ws =>
  simp only [VKs] at hvks
  obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
  obtain ⟨_, _, _, j, B, hcv, rfl, hj, hBj⟩ := vk_code_clo hvks.1
  rw [← hcv] at hBj
  obtain ⟨w, hwT, hwe, v, hvk, f, i, B', xs, xs', n', hf, hi, hBi, hxs, hxk, hap⟩ :=
    (hdv.link hL).val s hs hsp ks k hr _ hcd j B hj hBj vs ws hHas hvks.2 hvT
  have hka : (L.sig R).apps s.name = some (ks, k) := by
    unfold appRes at hr
    split at hr
    · exact hr
    · cases hr
  obtain ⟨_, -, -, h3⟩ := hL.apps _ _ _ hka f hf i B' hi hBi xs xs' hxs hxk
  refine ⟨w, v, hwT, ?_, (h3 n' v hap).1, hvk⟩
  rw [hu, eval_spine _ _ _ rfl, hev, hwe]

/-- A term that `capTermB` accepts has the value of a value of its type, which one of the input of
the kind `k` is lowered to. -/
theorem capTerm_spec {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hD : dataCheck (dataOf r) = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [hdv : AppsValued O R r L0 M] {Δ : List (SmtTerm × SmtTerm)}
    (hΔ : ∀ d ∈ Δ, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true) {W : List SmtTerm}
    (hW : ∀ c ∈ W, CallsBack O R L G (linkProgram R r L0) ∧ Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M c) :
    ∀ {n : Nat} {k : LK} {T : Ty} {u : SmtTerm},
    capTermB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Δ W n k T u = true →
    ∃ v w, HasV (dataOf r) v T ∧ __smtx_model_eval M u = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) k w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w v (linkCT O (linkCd O R.program) R L)
  | 0, _, _, _, h => by simp [capTermB] at h
  | n + 1, k, T, u, h0 => by
    unfold capTermB at h0
    simp only [Bool.or_eq_true (_ || _), Bool.or_eq_true] at h0
    rcases h0 with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact capExpr_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV
        (fun x hx => capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (h.1 x hx)) h.2
    · split at h
      · next g =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hT, h⟩ := h
        obtain rfl : T = .IntegerType := by
          split at hT
          · rfl
          · cases hT
        exact capCode_spec hL hbs hV h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨v, hv, he⟩ := capVal_spec hty hD hw hEnv hV (fun x T hx =>
          bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hx))) h.1
        obtain ⟨ws, hws, hwv⟩ := lamArgs_back (K := (L.sig R).cmap) (Cd := CodeTy O R L)
          (C := codesT O R.program (linkCd O R.program)) (CT := linkCT O (linkCd O R.program) R L) h.2
          (fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩) (.cons hv .nil)
        cases hws with
        | tupleCons hw1 hw2 =>
          simp only [VKs] at hwv
          exact ⟨v, _, hv, he, hw1, hwv.1⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨d, hd, ⟨rfl, hv⟩, h⟩ := h
      rw [eval_eq_true_eq (hΔ d hd) (ne_regLan_of_valueSortB hty hw hv)]
      exact capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW h
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨s, hs, ⟨⟨hsp, hsT⟩, hu⟩, h⟩ := h
      cases tyBeq_eq _ _ hsT
      split at h
      swap
      · cases h
      next ps b k' hlk =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hk, hla⟩, hlu⟩, hnd⟩, hargs⟩ := h
      cases LK.eqB_eq _ _ hk
      obtain ⟨_, v', -, hvT, hve, hh, hvk, -⟩ := liftTerm_spec hO hL hty hS hP hcalls hs hsp hu hlk hla
        hlu hnd fun a ha => capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (hargs a ha)
      exact ⟨v', _, hvT, hve, hh, hvk⟩
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨s, hs, ⟨⟨⟨hsp, hsT⟩, hu⟩, hnd⟩, _, -, h⟩ := h
      cases tyBeq_eq _ _ hsT
      split at h
      swap
      · cases h
      next g ks k0 hf =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨-, hlk⟩, hlu⟩, hval⟩, hlow⟩, hargs⟩ := h
      -- the values of the arguments, in the query and in the input
      generalize hl : (smtArgs u).zip (ks.zip s.params) = l at hargs
      have hl1 : l.map (·.1) = smtArgs u := by
        rw [← hl]; exact List.map_fst_zip (by simp; omega)
      have hl2 : l.map (·.2.2) = s.params := by
        have h1 : l.map (·.2) = ks.zip s.params := by
          rw [← hl]; exact List.map_snd_zip (by simp; omega)
        rw [show l.map (·.2.2) = (l.map (·.2)).map (·.2) by rw [List.map_map]; rfl, h1]
        exact List.map_snd_zip (by omega)
      have hl3 : l.map (fun a => (a.2.2.1, a.2.1)) = (s.params.map Prod.fst).zip ks := by
        have h1 : l.map (·.2) = ks.zip s.params := by
          rw [← hl]; exact List.map_snd_zip (by simp; omega)
        rw [show l.map (fun a => (a.2.2.1, a.2.1)) =
          (l.map (·.2)).map (fun a => (a.2.1, a.1)) by rw [List.map_map]; rfl, h1]
        rw [List.zip_map_left, ← List.zip_swap ks s.params, List.map_map]
        rfl
      have hnm : s.params.map Prod.fst = l.map (·.2.2.1) := by rw [← hl2, List.map_map]; rfl
      rw [hnm] at hnd
      have : Nonempty Value := ⟨.UnitV⟩
      have hv : ∀ a ∈ l, ∃ v w, HasV (dataOf r) v a.2.2.2 ∧
          __smtx_model_eval M a.1 = trV (dataOf r) v ∧
          Has (L.sig R).kinds (CodeTy O R L) a.2.1 w ∧
          VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) a.2.1 w v
            (linkCT O (linkCd O R.program) R L) := fun a ha =>
        capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (hargs a ha)
      choose! q w hq hqe hwh hwk using hv
      have hbQ := lookups_zipBind (fun a : SmtTerm × LK × Id × Ty => a.2.2.1) hnd
        (Inox.Joined.forall₂_of_map (P := fun a v => v = q a ∧ a ∈ l) q l fun a ha => ⟨rfl, ha⟩)
      have hbI := lookups_zipBind (fun a : SmtTerm × LK × Id × Ty => a.2.2.1) hnd
        (Inox.Joined.forall₂_of_map (P := fun a v => v = w a ∧ a ∈ l) w l fun a ha => ⟨rfl, ha⟩)
      have hE : EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program))
          (L.sig R).kinds (CodeTy O R L) 1 (varsCtx ((s.params.map Prod.fst).zip ks))
          (.Env [] (Inox.Classes.zipBind (l.map (·.2.2.1)) (l.map w)))
          (.Env [] (Inox.Classes.zipBind (l.map (·.2.2.1)) (l.map q)))
          (linkCT O (linkCd O R.program) R L) := by
        intro z e k' hz
        simp only [varsCtx, Option.map_eq_some_iff, Prod.mk.injEq] at hz
        obtain ⟨k1, hz, rfl, rfl⟩ := hz
        have hz := Inox.Lowered.mem_of_lookup hz
        rw [← hl3] at hz
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hz
        cases he
        obtain ⟨v1, h1, rfl, -⟩ := exists_of_forall₂ hbQ a ha
        obtain ⟨w1, h2, rfl, -⟩ := exists_of_forall₂ hbI a ha
        exact ⟨_, h2, hwh a ha, _, hwk a ha, fun fuel _ => by rw [fevalA]; exact h1⟩
      -- the call gives a value in the input, so its lowering gives one in the query
      have hEc : ClassEnv ((s.params.map Prod.fst).zip (ks.map (kindClass R L 5)))
          (.Env [] (Inox.Classes.zipBind (l.map (·.2.2.1)) (l.map w))) := by
        intro x c hx
        have hx := Inox.Lowered.mem_of_lookup hx
        rw [List.zip_map_right, ← hl3, List.map_map] at hx
        obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
        cases he
        obtain ⟨w1, h2, rfl, -⟩ := exists_of_forall₂ hbI a ha
        exact ⟨_, h2, kindClass_is (hwh a ha)⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hval
      obtain ⟨m, wr, hwr, -⟩ := classOf_val hO (defines_srcFun R) (hasCtors_srcCtor R) hc hEc
      obtain ⟨hHas, v', hVK, B', hB'⟩ := hL.sim.low ((lowers_sound _ _).1 _ _ _ _ hlow) hE rfl
        m wr hwr
      have hcall := hB' B' le_rfl
      have hvars : List.Forall₂ (fun x v => lookup_var (env_vars
          (.Env [] (Inox.Classes.zipBind (l.map (·.2.2.1)) (l.map q)))) x = .Ok v)
          (l.map (·.2.2.1)) (l.map q) :=
        List.forall₂_map_left_iff.mpr (hbQ.imp fun _ _ h => h.1)
      rw [fevalA, hnm, Inox.Lowered.feval_list_vars hvars] at hcall
      have hsr : SRes G O (linkProgram R r L0) B' s (l.map q) v' := .inl ⟨hsp, hcall⟩
      have hvs : List.Forall₂ (HasV (dataOf r)) (l.map q) (s.params.map Prod.snd) := by
        rw [← hl2, List.map_map]
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
          (List.forall₂_same.mpr hq))
      refine ⟨v', wr, sres_hasV hO hty hS hP hs hvs hsr, ?_, hHas, hVK⟩
      rw [hu, eval_spine _ _ _ rfl, ← eval_of_sres hcalls hs hvs hsr, ← hl1]
      simp only [List.map_map]
      exact congrArg _ (List.map_congr_left hqe)
    · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨s, hs, ⟨⟨hsp, hsT⟩, hu⟩, h⟩ := h
      cases tyBeq_eq _ _ hsT
      split at h
      swap
      · cases h
      next ks k' hr =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hk, hlk⟩, hlu⟩, hargs⟩ := h
      cases LK.eqB_eq _ _ hk
      exact capApp_spec hL hs hsp hu hr hlk hlu fun a ha =>
        capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (hargs a ha)
    · simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨q, -, h, hq⟩ := h
      split at h
      swap
      · cases h
      next k' T' u' gs hf =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hk, hT⟩, rfl⟩, hgs⟩ := h
      cases LK.eqB_eq _ _ hk
      cases tyBeq_eq _ _ hT
      obtain ⟨v, w, hv, he, hw1, hk1⟩ := capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW hq
      obtain ⟨_, _, _, _, _, _, u, u', -, -, -, -, hu, hvu, hut, hue⟩ := fieldTm_holds hS.data hf (fun c hc => by
        obtain ⟨d, hd, rfl⟩ := hgs c hc
        simpa [__smtx_model_eval, __smtx_model_eval_eq, native_veq] using hΔ _ hd) hw1 hk1 hv he
      exact ⟨u', u, hut, hue, hu, hvu⟩
    · simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨⟨c, hc, rfl⟩, q, hq, ⟨t, ht, ⟨hk, hT⟩, rfl⟩, hts⟩ := h
      cases LK.eqB_eq _ _ hk
      cases tyBeq_eq _ _ hT
      obtain ⟨hB, hc⟩ := hW _ hc
      have hv : ∀ a ∈ q.2, a.Valued O R L (dataOf r) M := fun a ha =>
        capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (hts a ha)
      rcases callParts_mem hq with ⟨f, θ, he⟩ | ⟨tf, ts, he, he'⟩
      · exact callTm_valued hO hty hS hP hB hcalls (he.symm.trans ht) hc hv
      · rw [he] at hv
        exact appTm_valued hO hty hS hP hL.apps hcalls (he'.symm.trans ht) hc (hv _ (.head _)) fun t h => hv t (.tail _ h)
    · generalize capCuts R L (dataOf r) (sigsR r) W u = c at h
      obtain ⟨hs, u'⟩ := c
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hnb⟩, hpar⟩, hu⟩, hnd⟩, hfr⟩, hex⟩, hX⟩, hhs⟩ := h
      have hX := fun x hx => capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (hX x hx)
      have hhs := fun x hx => capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV hΔ hW (hhs x hx)
      have : Nonempty Value := ⟨.UnitV⟩
      choose! q w hq hqe hwh hwk using hhs
      obtain ⟨M', hw', hcalls', hlk, hsub⟩ := caps_model (G := G) (O := O) (P := linkProgram R r L0) hty hS hw
        (ps := hs.map fun h => (h.1.1, h.1.2.1)) (ts := hs.map Prod.snd) (fs := hs.map q) hnd
        (by simpa only [List.forall_mem_map] using fun p hp s hs' => (hfr p hp).1.1 s hs')
        (by
          rw [List.map_map]
          exact Inox.Joined.forall₂_of_map (P := fun _ _ => True) q hs (fun _ _ => trivial) |> fun _ =>
            List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr hq)))
        (by simp only [List.map_map]; exact List.map_congr_left hqe) hpar
      have hkeep : ∀ x T, (∀ p ∈ hs, p.1.1 ≠ x) →
          __smtx_model_eval M' (.UConst (nm x) T) = __smtx_model_eval M (.UConst (nm x) T) := fun x T hx => by
        rw [← hsub _ rfl, substSmt_const (by simpa only [List.forall_mem_map] using hx)]
      rw [hu, hsub _ hnb]
      refine capExpr_spec hO hL hty hS hD hP hbs hEnv hw' (fun m => hcalls' m (hcalls m)) (fun x T hx v hv => ?_)
        (fun x hx => ?_) hex
      · rw [hkeep x _ fun p hp => (hfr p hp).1.2 _ (Inox.Lowered.mem_of_lookup hx)]
        exact hV x T hx v hv
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
          refine ⟨q h, w h, hq h hh, hlk _ _ _ ?_, hwh h hh, hwk h hh⟩
          rw [List.zip_map']
          exact List.mem_map.mpr ⟨h, hh, rfl⟩
        · obtain ⟨v, w, h1, h2, h3⟩ := hX x hx
          exact ⟨v, w, h1, by rw [hkeep x.1 _ fun p hp => (hfr p hp).2 x hx]; exact h2, h3⟩

/-- What the guard of a lambda of the body of a function gives: the lambda of the input that it is
the lowering of, whose function value has the code of the lambda in the values of the captured
variables, those of the query and those of the input. -/
theorem liftLam_at {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hDc : Decides O R.program) (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] {l : LiftLam}
    (h : liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true) :
    __smtx_model_eval M (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).guard = SmtValue.Boolean true →
    ∃ ps b h c xs Ts U ks k b' vsI vars w j B,
      (L.sig R).lams l.sig.name = some (ps, b, .code h) ∧
      (sigOf l.eq).params = (c, .IntegerType) :: xs ∧ (sigOf l.eq).name = h ∧
      RunTo O R.program (BodyH O R.program (bodyTys R L (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars)
          (param_ids ps) (xs.map Prod.fst) ks (letsE ((L.sig R).lamDefs l.sig.name) b))
          (liftCond R L (dataOf r) (sigsR r) l ps))
        (stepResTy (erase U)) (letsE ((L.sig R).lamDefs l.sig.name) b) b' ∧
      (∀ xs bx, bind_all (param_ids ps) xs = .Ok bx →
        CondsH O R.program (liftCond R L (dataOf r) (sigsR r) l ps) (.Env [] (append_env bx vsI))) ∧
      LamLow R L (L.lmArgsW false) (dataOf r)
        (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) h ps b'
        (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) xs Ts U ks k ∧
      codesAt (linkCT O (linkCd O R.program) R L) h (codesT O R.program (linkCd O R.program)) j =
        some B ∧ B w ∧ CodeTy O R L h w ∧
      (∀ {n as v}, fapply noGraph O R.program n w as = .Ok v → ∃ m, fapply noGraph O R.program m
        (.ClosureV ps (letsE ((L.sig R).lamDefs l.sig.name) b) (.Env [] vsI)) as = .Ok v) ∧
      (∀ {n as v}, fapply noGraph O R.program n
        (.ClosureV ps (letsE ((L.sig R).lamDefs l.sig.name) b) (.Env [] vsI)) as = .Ok v →
        fapply noGraph O R.program n w as = .Ok v) ∧
      (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).EnvOk (dataOf r) M [] vars ∧
      Inox.Subst.ConstsOk G (L.lmArgsW false) vars ∧
      EnvOk G O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (L.sig R).kinds (CodeTy O R L) 1
        (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) (.Env [] vsI) (.Env [] vars)
        (linkCT O (linkCd O R.program) R L) ∧
      __smtx_model_eval M (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).code = .Numeral j := by
  unfold liftOkB at h
  split at h
  swap
  · cases h
  next ps b h c xs hlk hpar =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hla⟩, hns⟩, hni⟩, hcaps⟩, hbd⟩, hlow⟩, hname⟩, s, hs, ⟨⟨hsn, hsd⟩, hsp⟩, hst⟩, -⟩ := h
  have hst := tysBeq_eq _ _ hst
  obtain ⟨Ts, U, ks, k, b', hbb, hl⟩ :=
    lamLow_of_B hO hRsp hTW hL.steps (q := l.code (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) hpar hlow
  intro hg
  -- the values of the captured variables, in the query and in the input
  have : Nonempty Value := ⟨.UnitV⟩
  have hval : ∀ p ∈ l.caps, ∃ v w, HasV (dataOf r) v p.ty ∧
      __smtx_model_eval M p.tm = trV (dataOf r) v ∧
      Has (L.sig R).kinds (CodeTy O R L) ((L.sig R).lamKind l.sig.name p.src) w ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ((L.sig R).lamKind l.sig.name p.src) w v
        (linkCT O (linkCd O R.program) R L) := fun p hp =>
    capTerm_spec hO hL hty hS hD hP hbs hEnv hw hcalls hV (guard_defs hg).1 (W := []) (fun _ h => (List.not_mem_nil h).elim) (hcaps p hp)
  choose! f wf hf hfe hwf hwfk using hval
  have hvs : List.Forall₂ (fun p v => v = f p ∧ p ∈ l.caps) l.caps (l.caps.map f) :=
    Inox.Joined.forall₂_of_map _ _ fun p hp => ⟨rfl, hp⟩
  have hbQ := lookups_zipBind LiftCap.id hni hvs
  -- the function value of the lambda in these values, whose code the graph gives
  let vsI := Inox.Classes.zipBind (l.caps.map LiftCap.src) (l.caps.map wf)
  obtain ⟨hds, hbI, hhas, v', hvk, -, hcode, -⟩ := liftCall_spec hO hL hty hS hP hcalls hs
    (by simpa using hsp) (hsn ▸ hlk) (hsn ▸ hla) hst hns hf hfe
    (hsn ▸ hwf) (hsn ▸ hwfk)
  rw [hsn] at hds hhas hvk hcode
  have hcd : CodeTy O R L h (letsFn O R.program ((L.sig R).lamDefs l.sig.name) ps b vsI) := by
    cases hhas; assumption
  obtain ⟨ps1, b1, e1, hclo⟩ := Inox.Joined.clo_of_code hcd
  obtain ⟨_, _, _, j, B, hcv, rfl, hj, hBj⟩ := vk_code_clo hvk
  rw [← hcv] at hBj
  replace hcode : __smtx_model_eval M (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).code = .Numeral j := by
    rw [hsd] at hcode
    exact hcode
  have hlkc : ∀ z T, (l.caps.map fun p => (p.id, p.ty)).lookup z = some T →
      ∃ p ∈ l.caps, p.id = z ∧ p.ty = T := fun z T hz => by
    obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hz)
    cases he
    exact ⟨p, hp, rfl, rfl⟩
  have hbQ : ∀ p ∈ l.caps, lookup_var (Inox.Classes.zipBind (l.caps.map LiftCap.id)
      (l.caps.map f)) p.id = .Ok (f p) := fun p hp => by
    obtain ⟨v, h1, rfl, -⟩ := exists_of_forall₂ hbQ p hp
    exact h1
  -- the body also reads the variables of the query
  have hbind : bind_all (l.caps.map LiftCap.id) (l.caps.map f) =
      .Ok (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)) :=
    Inox.Joined.bind_all_zip (by simp)
  let vars := append_env (Inox.Classes.zipBind (l.caps.map LiftCap.id) (l.caps.map f)) bs
  have hbV : ∀ p ∈ l.caps, lookup_var vars p.id = .Ok (f p) := fun p hp => by
    rw [Inox.Closures.lookup_append _ _ hbind, ite_eq_left (List.mem_map_of_mem hp)]
    exact hbQ p hp
  have hlkq : ∀ z T, (l.caps.map fun p => (p.id, p.ty)).lookup z = none →
      ((l.caps.map fun p => (p.id, p.ty)) ++
        varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup z = some T →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup z = some T ∧
        lookup_var vars z = lookup_var bs z ∧ z ∉ l.caps.map LiftCap.id := fun z T hn hz => by
    have hni : z ∉ l.caps.map LiftCap.id := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact absurd rfl (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hn _ (List.mem_map_of_mem
        (f := fun p : LiftCap => (p.id, p.ty)) hp)))
    exact ⟨by rwa [lookup_append_none hn] at hz, lookup_append_notMem hbind hni, hni⟩
  have hEt : EnvTy (dataOf r) (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).ctx
      (.Env [] vars) := by
    intro z T hz v hv
    simp only [env_vars] at hv
    cases hn : (l.caps.map fun p => (p.id, p.ty)).lookup z with
    | some T' =>
      obtain rfl : T' = T := by
        simpa only [LiftLam.code, lookup_append_some hn, Option.some.injEq] using hz
      obtain ⟨p, hp, rfl, rfl⟩ := hlkc z _ hn
      rw [hbV p hp] at hv
      cases hv
      exact hf p hp
    | none =>
      obtain ⟨hz, h1, -⟩ := hlkq z T hn hz
      exact hEnv z T hz v (h1 ▸ hv)
  have hcs : Inox.Subst.ConstsOk G (L.lmArgsW false) vars :=
    Inox.Subst.constsOk_append (hL.names bs hbs) (by simpa using hbd) hbind
  have hEv : EnvOk G O (linkProgram R r L0) (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (L.sig R).kinds (CodeTy O R L) 1
      (lamCapCtx ((L.sig R).lamKind l.sig.name) l.vars) (.Env [] vsI) (.Env [] vars)
      (linkCT O (linkCd O R.program) R L) := by
    refine envOk_caps (ws := l.caps.map f) (List.forall₂_map_left_iff.mpr
      (Inox.Joined.forall₂_of_map f l.caps fun p hp => ?_))
    exact ⟨wf p, hbI p hp, hbV p hp, hwf p hp, hwfk p hp⟩
  refine ⟨ps, b, h, c, xs, Ts, U, ks, k, b', vsI, _, _, j, B, hlk, hpar, hname, hbb, ?_, hl, hj, hBj,
    hcd, letsFn_apply hO hDc hds, apply_letsFn hO hDc hds, ⟨hEt, fun z T hz => ?_⟩, hcs, hEv, hcode⟩
  · -- the condition holds in the model where the captured variables have their values
    intro as bx hbx e he
    unfold liftCond at he
    extract_lets Γ u at he
    split at he
    swap
    · cases he
    next hB =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hB
    obtain ⟨⟨⟨-, hnb⟩, hpB⟩, hfr⟩ := hB
    have hmap : Γ.map Prod.snd = l.caps.map LiftCap.ty := by simp [Γ]
    obtain ⟨M', hw', hcalls', hvals, hsub⟩ := caps_model (G := G) (O := O) (P := linkProgram R r L0)
      (fs := l.caps.map f) hty hS hw (by simpa [Γ, Function.comp_def] using hni) hfr
      (by
        rw [hmap]
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
          (List.forall₂_same.mpr hf)))
      (by
        simp only [List.map_map]
        exact List.map_congr_left hfe) hpB
    refine lamCond_true hO hL hty hS hP (fun z T hz v hv => ?_) hw' (fun m => hcalls' m (hcalls m)) (fun z T hz v hv => ?_)
      hEv (hsub _ hnb ▸ (guard_defs hg).2) as bx hbx e he
    all_goals
      obtain ⟨p, hp, rfl, rfl⟩ := hlkc z T hz
      simp only [env_vars] at hv
      rw [hbV p hp] at hv
      cases hv
    · exact hf p hp
    refine hvals _ _ _ ?_
    simp only [Γ, List.zip_map', List.mem_map]
    exact ⟨p, hp, rfl⟩
  · cases hn : (l.caps.map fun p => (p.id, p.ty)).lookup z with
    | none =>
      obtain ⟨hz, h1, hni⟩ := hlkq z T hn hz
      obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
      refine ⟨v, h1 ▸ hv, ?_⟩
      have h2 : (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).caps.lookup z = none := List.lookup_eq_none_iff.mpr fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact bne_iff_ne.mpr fun e => hni (e ▸ List.mem_map_of_mem hp)
      simpa only [LamCode.term, h2] using hV z T hz v hv
    | some T' =>
    obtain rfl : T' = T := by
      simpa only [LiftLam.code, lookup_append_some hn, Option.some.injEq] using hz
    obtain ⟨p, hp, rfl, rfl⟩ := hlkc z _ hn
    refine ⟨f p, hbV p hp, ?_⟩
    have h1 : (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).caps.lookup p.id = some (p.ty, p.tm) :=
      Inox.Joined.lookup_nodup (p := (p.id, p.ty, p.tm))
        (by simpa only [LiftLam.code, List.map_map, Function.comp_def] using hni)
        (List.mem_map_of_mem (f := fun p : LiftCap => (p.id, p.ty, p.tm)) hp)
    simp only [LamCode.term, h1]
    exact hfe p hp

/-- **The applications of the lambdas of the bodies of functions run their bodies**, in the graph of
the link. -/
theorem liftLam_runs (hFP : FnParamsTy) {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] {vs0 : List Value} (hDc : Decides O R.program) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hG : G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs0)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs0 =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) [AppsValued O R r L0 M] {l : LiftLam}
    (h : liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true) :
    (l.code (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).Runs G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  intro hg
  obtain ⟨ps, b, h, c, xs, Ts, U, ks, k, b', vsI, vars, w, j, B, -, hpar, hname, hbb, hcnd, hl, hj, hB, hcd,
    hap, -, hE, hcs, hEv, hcode⟩ := liftLam_at hO hRsp hDc hTW hL hty hS hP hbs hEnv hw hcalls hV h hg
  exact ⟨[], vars, hE, runsIn_of_code hFP hO hDc hTW (classCd_link hO.toSoundRest) hG hL.sim hty hS hP hl hpar hname hj hB hcd
    (appsTo_of_body hO hbb hcnd hap) hEv hcs hE.ty hcode⟩

/-- Lambdas that `liftPairB` pairs have one code where they capture the same values. -/
theorem liftPair_same {D : List Data} {S : List Sig} {M : SmtModel} {q1 q2 : LamCode}
    (h : liftPairB q1 q2 = true) {xs : List (Id × Ty)} (hT : LamTwin D S q1 q2 xs)
    (hC : LamCode.SameCaps D q1 q2 xs M) :
    __smtx_model_eval M q1.code = __smtx_model_eval M q2.code := by
  unfold liftPairB at h
  split at h
  swap
  · cases h
  next f A _ =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hn⟩, hnd⟩, hfv⟩ := h
  obtain ⟨c1, c2, C, s, hh1, hh2⟩ := hT.head
  have hxs : q1.lamPars = xs := by rw [LamCode.lamPars, hh1.params]; rfl
  rw [hxs] at hfv
  rw [h1, h2, eval_spine _ _ _ rfl, eval_spine _ _ _ rfl]
  refine congrArg _ ?_
  have key : ∀ {as bs : List (Id × Ty × SmtTerm)}, as.map Prod.fst = bs.map Prod.fst →
      (∀ a ∈ as, ∀ b ∈ bs, a.1 = b.1 → __smtx_model_eval M a.2.2 = __smtx_model_eval M b.2.2) →
      (as.map (·.2.2)).map (__smtx_model_eval M) = (bs.map (·.2.2)).map (__smtx_model_eval M) := by
    intro as
    induction as with
    | nil => intro bs h _; cases bs <;> simp at h ⊢
    | cons a as ih =>
      intro bs h hv
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at h ⊢
        exact ⟨hv a (.head _) b (.head _) h.1,
          ih h.2 fun a ha b hb => hv a (.tail _ ha) b (.tail _ hb)⟩
  refine key hn fun a ha b hb hab => ?_
  obtain ⟨T, hT1, hT2⟩ := hT.ctx a.1 (hfv a ha)
  have := hC a.1 (hfv a ha) T hT1 hT2
  have l1 : q1.caps.lookup a.1 = some a.2 := Inox.Joined.lookup_nodup hnd ha
  have l2 : q2.caps.lookup a.1 = some b.2 := hab ▸ Inox.Joined.lookup_nodup (hn ▸ hnd) hb
  simpa only [LamCode.term, l1, l2] using this

/-- A function of the query that no equation defines, whose calls the graph doesn't answer, has the body
that the link gives it. -/
theorem hasBody_free {G : Graph} {R : InputRead} {r : TermSteps} {L : Link}
    (hS : ((sigsR r).map Sig.name).Nodup) {s : Sig} {b : Expr}
    (hp : (s, b) ∈ (freeSigs r).zip (freeBodies R r L)) (hA : (s.app || s.fail) = false)
    (hG : G s.name = none) : HasBody G (linkProgram R r L) s b := by
  refine ⟨hG, ?_⟩
  unfold sigsR at hS
  rw [List.map_append] at hS
  obtain ⟨-, hnd2, hdis⟩ := List.nodup_append.mp hS
  show lookup_fun (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) s.name = _
  rw [lookup_fun_append_right _ (fun fd hfd heq => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hfd
    exact hdis _ (List.mem_map_of_mem (List.mem_map_of_mem he)) _
      (List.mem_map_of_mem (List.of_mem_zip hp).1) heq)]
  exact lookup_freeDefs hS.of_append_right (s, b) hp hA

theorem defines_qryFun {G : Graph} {R : InputRead} {r : TermSteps} {L : Link}
    (hS : SigOk (dataOf r) (sigsR r))
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (hAns : ∀ g, L.answers g = false → G g = none) :
    Defines G (linkProgram R r L) (qryFun R r L) := by
  intro g ps b h
  unfold qryFun at h
  split at h
  · next e he =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn := List.find?_some he
    simp only [decide_eq_true_eq] at hn
    obtain ⟨he', ha⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some he)
    obtain ⟨hG, hl⟩ := (hEB e he').hasBodyW (by simpa using ha)
    subst hn
    exact ⟨hG, _, _, _, hl⟩
  · split at h
    · cases h
    · next hans =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨s, hs, rfl, rfl⟩ := h
      have hn := List.find?_some hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hn
      obtain ⟨⟨⟨rfl, hA⟩, hF⟩, hN⟩ := hn
      have hN : s.noVal.isSome = false := by rw [Option.isSome_eq_false_iff]; exact hN
      have hm : (s, (freeBody R L s).getD (if mergeFails r L s then .BooleanLiteral false
          else dfltBody (dataLiterals (dataOf r)) s)) ∈ (freeSigs r).zip (freeBodies R r L) := by
        unfold freeBodies
        rw [List.zip_map_right, List.mem_map]
        exact ⟨(s, s), Inox.Joined.zip_self_mem (List.mem_of_find?_eq_some hs), by simp [Prod.map, hN]⟩
      obtain ⟨hG, hl⟩ := hasBody_free hS.nodup hm (by simp [hA, hF]) (hAns _ (by simpa using hans))
      exact ⟨hG, _, _, _, hl⟩

/-- **The applications of the lambdas of the query fail exactly where their bodies do**, in the
graph of the link, where `lamFailOkB` accepts them, at the arguments of `CodeArgs`. -/
theorem lamCode_failsOn {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {all : Bool} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hF : Defines G (linkProgram R r L0) (qryFun R r L))
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {u : SmtTerm} {e : Equation}
    (he : lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true)
    (hfe : lamFailOkB all R r L u e = true) {q : LamCode}
    (hq : lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e =
      some q) :
    LamCode.FailsOn (CodeArgs O R L all (lamDisp L q)) G O (linkProgram R r L0) (dataOf r) (sigsR r) q M := by
  unfold lamOkB at he
  unfold lamFailOkB at hfe
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c C xs hpar =>
  rw [hpar] at hq
  simp only [hpar] at hfe
  cases hq
  split at he
  swap
  · cases he
  next clo ps b h hi =>
  simp only [hi] at hfe
  cases clo with
  | false => cases hfe
  | true =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨hc, hf⟩, hlow⟩, hC⟩ := he
  have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
    split at hc
    · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
    · cases hc
  obtain ⟨Ts, U, ks, k, b', hbb, hl⟩ :=
    lamLow_of_B hO hRsp hTW hL.steps (q := lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e c C) hpar hlow
  simp only [hl.kinds, Bool.and_eq_true, decide_eq_true_eq] at hfe
  obtain ⟨⟨hargs, hlen⟩, hr⟩ := hfe
  obtain ⟨e', he', hr⟩ := List.any_eq_true.mp hr
  obtain ⟨b2, hb2, hr⟩ := List.any_eq_true.mp hr
  have hb1 : RunTo O R.program (BodyH O R.program (bodyTys R L
      (lamCapCtx ((L.sig R).lamKind c) (lamCaps L c)) (param_ids ps) (xs.map Prod.fst) ks b)
      (lamCond R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        ((L.sig R).lamKind c) (lamCaps L c) ps u)) false b2 b := by
    obtain ⟨b1, hb1, -, h1⟩ := runTo_of_opBodies (P := R.program) hO hb2
    refine runTo_trans h1 ?_
    rcases List.mem_cons.mp hb1 with rfl | hb1
    · exact runTo_refl
    · exact runTo_of_simpBodiesRev hO hL.steps hb1
  obtain ⟨ws0, ws, B, hcv, hj, hB, hcd, hcap⟩ := lamVar_of_info hL hbs hi hf
  have hcode := hV c C hc _ hcv
  have hfT := hEnv c C hc _ hcv
  simp only [↓reduceIte, Bool.and_eq_true] at hC
  obtain ⟨hCf, -⟩ := hC
  split at hCf
  swap
  · cases hCf
  next As B' =>
  have hdisp : ∀ C, lamDisp L (lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e c C) = h := fun C => by
    simp only [lamDisp, LamCode.codeVar, lamCodeOf, hpar, List.map_cons, List.head?_cons,
      Option.getD_some, hi, Option.map_some]
  rw [hdisp _]
  intro hg
  have hcnd := lamCond_true hO hL hty hS hP hEnv hw hcalls hV (envOk_caps hcap) (ps := ps) hg
  refine failsOn_of_clo hinst hO hRsp hTW.toAnswered hD hL.sim hL.apps
    hF hl he' hpar (tysBeq_eq _ _ hCf) (fun ws hws hQ => ?_) hr hlen hj hB hcd
    rfl (appsTo_of_body hO hbb hcnd fun h => ⟨_, h⟩) (appsTo_of_body hO hb1 hcnd fun h => ⟨_, h⟩)
    (envOk_caps hcap) (hL.names bs hbs)
    ⟨hEnv, fun z T hz => ?_⟩ ⟨_, hfT, hcode.symm⟩ hcode hg
  · rcases hQ with rfl | ⟨ks', k', us, hk', hH, hVk⟩
    · exact lamArgs_back (K := (L.sig R).cmap)
        (by simpa only [Bool.not_true, Bool.false_or] using hargs)
        (fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩) hws
    · rw [hl.kinds] at hk'
      cases hk'
      exact ⟨us, hH, hVk⟩
  obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
  exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩

/-- **Lambdas of the query that come from one lambda of the input, whose captured variables it
reads from the same variables, have one code.** -/
theorem lamCodes_same {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, ∃ u e, lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = some q) :
    LamsSame (dataOf r) (sigsR r) qs (lamPairB L) M := by
  -- the value of the code of a lambda
  have hcode : ∀ q ∈ qs, ∃ clo ps b h, lamInfo L (LamCode.codeVar q) = some (clo, ps, b, h) ∧
      ∃ ws : List Value, List.Forall₂ (fun p v => lookup_var bs p.2 = .Ok v)
        (lamCaps L (LamCode.codeVar q)) ws ∧
      __smtx_model_eval M q.code = trV (dataOf r)
        ((if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
          (L.lcCode O (linkCd O R.program) R (LamCode.codeVar q) ps b h
            ((lamCaps L (LamCode.codeVar q)).map Prod.fst) ws)) := by
    intro q hq
    obtain ⟨u, e, he, hqe⟩ := hqs q hq
    unfold lamOkB at he
    unfold lamCode? at hqe
    split at he
    swap
    · cases he
    next c C xs hpar =>
    rw [hpar] at hqe
    cases hqe
    split at he
    swap
    · cases he
    next clo ps b h hi =>
    simp only [Bool.and_eq_true] at he
    obtain ⟨⟨⟨hc, hf⟩, -⟩, -⟩ := he
    have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
      split at hc
      · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
      · cases hc
    obtain ⟨ws0, ws, B, hcv, -, -, -, hcap⟩ := lamVar_of_info hL hbs hi hf
    have hcV : LamCode.codeVar (lamCodeOf (dataOf r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e c C) = c := by
      simp [LamCode.codeVar, lamCodeOf, hpar]
    rw [hcV]
    exact ⟨clo, ps, b, h, hi, ws, hcap.imp fun _ _ ⟨_, _, h, _⟩ => h, hV c C hc _ hcv⟩
  intro q1 hq1 q2 hq2 hE _ _ _ _ _
  obtain ⟨c1, ps1, b1, h1, hi1, ws1, hw1, he1⟩ := hcode q1 hq1
  obtain ⟨c2, ps2, b2, h2, hi2, ws2, hw2, he2⟩ := hcode q2 hq2
  simp only [lamPairB, hi1, hi2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hpb⟩, hcaps⟩, hlt⟩ := hE
  obtain ⟨rfl, rfl⟩ := Expr.Lambda.inj (exprBeq_eq _ _ hpb)
  rw [hcaps] at he1 hw1
  have hws : ws1 = ws2 := by
    clear he1 he2
    generalize lamCaps L (LamCode.codeVar q2) = as at hw1 hw2
    induction hw1 generalizing ws2 with
    | nil => cases hw2; rfl
    | cons h _ ih =>
      cases hw2 with
      | cons h' hr =>
        rw [h] at h'
        cases h'
        rw [ih _ hr]
  -- the types of the captured variables are the same, so that their values are read in the same way
  have hdec : ((lamCaps L (LamCode.codeVar q2)).map Prod.fst).map
      (L.dec O (linkCd O R.program) R (LamCode.codeVar q1)) =
      ((lamCaps L (LamCode.codeVar q2)).map Prod.fst).map
        (L.dec O (linkCd O R.program) R (LamCode.codeVar q2)) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h := ltSameB_eq (List.all_eq_true.mp hlt p hp)
    simp only [Link.dec, Link.capG, Link.ltTy, h]
  rw [he1, he2, hws]
  simp only [Link.lcCode, hdec]

end

theorem capData_congr {L L' : Link} {R R' : InputRead}
    (h1 : ∀ s, L'.dataKind R' s = L.dataKind R s)
    (h2 : ∀ s θ, L'.nm s θ = L.nm s θ)
    (h3 : ∀ i s Us, L'.instIs R' i s Us = L.instIs R i s Us) (T : Ty) :
    L'.capData R' T = L.capData R T := by
  cases T with
  | RefinementType x B p => simp only [Link.capData]; exact capData_congr h1 h2 h3 B
  | ADTType s Us => simp only [Link.capData, h1, h2, h3]
  | _ => rfl

theorem kindClass_congr {R R' : InputRead} {L L' : Link} (h1 : (L'.sig R').kinds = (L.sig R).kinds)
    (h2 : L'.κ = L.κ) (h3 : L'.instTargs R' = L.instTargs R) :
    ∀ n k, kindClass R' L' n k = kindClass R L n k
  | 0, k => by simp only [kindClass]
  | n + 1, k => by
    have ih : kindClass R' L' n = kindClass R L n := funext (kindClass_congr h1 h2 h3 n)
    cases k <;> simp only [kindClass, h1, h2, h3, ih]

theorem exprTerm?_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    exprTerm? R (L.withInBs bs) = exprTerm? R L := by
  funext D S Γ pre ctx k T u
  unfold exprTerm? exprTermAt?
  simp only [sig_inBs, kindClass_congr (R := R) (L := L) (L' := L.withInBs bs) rfl rfl rfl]
  rfl

theorem exprTerm?_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    exprTerm? { R with interps := is } L = exprTerm? R L := by
  funext D S Γ pre ctx k T u
  unfold exprTerm? exprTermAt?
  simp only [sig_interps,
    kindClass_congr (R := R) (R' := { R with interps := is }) (L := L) (L' := L) rfl rfl rfl]
  rfl

theorem lamCond_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamCond R (L.withInBs bs) = lamCond R L := by
  funext D S Γ kd as ps u
  simp only [lamCond, exprTerm?_inBs]

theorem lamCond_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    lamCond { R with interps := is } L = lamCond R L := by
  funext D S Γ kd as ps u
  simp only [lamCond, exprTerm?_interps]

theorem lamOkB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamOkB R (L.withInBs bs) = lamOkB R L := by
  funext D S Γ u e
  have h : (L.withInBs bs).capData R = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L.withInBs bs) (R := R) (R' := R)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) T
  simp only [lamOkB, lamLowB, lamCond_inBs, Link.capOk, h, sig_inBs]
  rfl

theorem capCodeB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    capCodeB R (L.withInBs bs) = capCodeB R L := by
  funext D Γ g u
  have h : (L.withInBs bs).capData R = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L.withInBs bs) (R := R) (R' := R)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) T
  simp only [capCodeB, Link.capOk, h]
  rfl

theorem capCodeB_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capCodeB { R with interps := is } L = capCodeB R L := by
  funext D Γ g u
  have h : L.capData { R with interps := is } = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L) (R := R) (R' := { R with interps := is }) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) T
  simp only [capCodeB, Link.capOk, h]
  rfl

theorem capExprB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    capExprB R (L.withInBs bs) = capExprB R L := by
  funext D S Γ X k T u
  unfold capExprB
  rw [exprTerm?_inBs]
  rfl

theorem capExprB_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capExprB { R with interps := is } L = capExprB R L := by
  funext D S Γ X k T u
  unfold capExprB
  rw [exprTerm?_interps]
  rfl

theorem capVars_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    capVars R (L.withInBs bs) = capVars R L := by
  funext D S Γ Δ u
  unfold capVars
  rw [sig_inBs]
  rfl

theorem capVars_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capVars { R with interps := is } L = capVars R L := by
  funext D S Γ Δ u
  unfold capVars
  rw [sig_interps]
  rfl

theorem callParts_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    callParts R (L.withInBs bs) = callParts R L := rfl

theorem callParts_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    callParts { R with interps := is } L = callParts R L := by
  funext D S u
  unfold callParts
  simp only [callTm_interps]
  rfl

theorem capCuts_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    capCuts R (L.withInBs bs) = capCuts R L := by
  funext D S W u
  have h : cutKind R (L.withInBs bs) = cutKind R L := by
    funext D S W u
    unfold cutKind
    rw [sig_inBs, callParts_inBs]
    rfl
  unfold capCuts
  rw [h]

theorem cutKind_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    cutKind { R with interps := is } L = cutKind R L := by
  funext D S W u
  unfold cutKind
  rw [sig_interps, callParts_interps]
  rfl

theorem capCuts_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capCuts { R with interps := is } L = capCuts R L := by
  funext D S W u
  unfold capCuts
  rw [cutKind_interps]

theorem capTermB_inBs (R : InputRead) (L : Link) (bs : List Binding) (D : List Data)
    (S : List Sig) (Γ : List (Id × Ty)) (Δ : List (SmtTerm × SmtTerm)) (W : List SmtTerm) : ∀ (n : Nat) (k : LK) (T : Ty) (u : SmtTerm),
    capTermB R (L.withInBs bs) D S Γ Δ W n k T u = capTermB R L D S Γ Δ W n k T u
  | 0, _, _, _ => rfl
  | n + 1, k, T, u => by
    simp only [capTermB, sig_inBs, capCuts_inBs, capVars_inBs, capExprB_inBs, capCodeB_inBs, callParts_inBs, capTermB_inBs R L bs D S Γ Δ W n,
      funext (kindClass_congr (R := R) (L := L) (L' := L.withInBs bs) rfl rfl rfl 5)]
    rfl

theorem capTermB_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data)
    (S : List Sig) (Γ : List (Id × Ty)) (Δ : List (SmtTerm × SmtTerm)) (W : List SmtTerm) : ∀ (n : Nat) (k : LK) (T : Ty) (u : SmtTerm),
    capTermB { R with interps := is } L D S Γ Δ W n k T u = capTermB R L D S Γ Δ W n k T u
  | 0, _, _, _ => rfl
  | n + 1, k, T, u => by
    simp only [capTermB, sig_interps, capCuts_interps, capVars_interps, capExprB_interps, capCodeB_interps,
      callParts_interps, capTermB_interps R is L D S Γ Δ W n,
      funext (kindClass_congr (R := R) (R' := { R with interps := is }) (L := L) (L' := L)
        rfl rfl rfl 5)]
    rfl

theorem liftOkB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    liftOkB R (L.withInBs bs) = liftOkB R L := by
  funext D S Γ l
  simp only [liftOkB, lamLowB, liftCond, lamCond_inBs, sig_inBs, capTermB_inBs]
  rfl

/-- The lambdas of `liftsOf` are ones of the link of the graph. -/
theorem liftsOf_ok {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {l : LiftLam} (hl : l ∈ liftsOf R r L0) :
    liftOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) l = true := by
  have hl : liftOk2 R r L0 l = true := by
    obtain ⟨l0, -, h⟩ := List.mem_flatMap.mp hl
    exact liftPick_ok h
  simp only [liftOk2, Bool.and_eq_true] at hl
  obtain ⟨_, rfl | rfl⟩ := hL.link
  · rw [← hl.1]; exact congrFun (congrFun (congrFun (congrFun (liftOkB_inBs R _ _) _) _) _) l
  · rw [← hl.2]; exact congrFun (congrFun (congrFun (congrFun (liftOkB_inBs R _ _) _) _) _) l

theorem liftOkB_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    liftOkB { R with interps := is } L = liftOkB R L := by
  funext D S Γ l
  simp only [liftOkB, lamLowB, liftCond, lamCond_interps, sig_interps, capTermB_interps,
    simpBodies_interps]
  rfl

theorem liftsOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    liftsOf { R with interps := is } r L = liftsOf R r L := by
  have h : liftOk2 { R with interps := is } r L = liftOk2 R r L := by
    funext l
    simp only [liftOk2, liftOkB_interps, withRefs_interps]
  simp only [liftsOf, liftCond, lamCond_interps, sig_interps, h]

unseal Inox.Joined.Link.rtypSym in
theorem lamFailOkB_inBs (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    lamFailOkB all R r (L.withInBs bs) = lamFailOkB all R r L := by
  funext u e
  simp only [lamFailOkB, lamCond_inBs, sig_inBs]
  rfl

/-- The lambdas of `lamCodesOf` are ones of the link of the graph. -/
theorem lamCodesOf_ok {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {q : LamCode} (hq : q ∈ lamCodesOf R r L0) :
    ∃ u e, lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) u e = some q := by
  obtain ⟨u, e, he, hqe⟩ := lamCodesOf_mem hq
  simp only [lamOk2, Bool.and_eq_true] at he
  refine ⟨u, e, ?_, hqe⟩
  obtain ⟨_, rfl | rfl⟩ := hL.link
  · rw [← he.1]; exact congrFun (congrFun (congrFun (congrFun (congrFun (lamOkB_inBs R _ _) _) _) _) u) e
  · rw [← he.2]; exact congrFun (congrFun (congrFun (congrFun (congrFun (lamOkB_inBs R _ _) _) _) _) u) e

/-- The applications of the lambdas of `lamFailsOf` fail exactly where their bodies do, at the arguments
of `CodeArgs`. -/
theorem lamFailsOf_ok [inst : Inox.Bridge.FunTyping] {all : Bool} {O : Oracle} (hO : O.Sound)
    (hR : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hF : Defines G (linkProgram R r L0) (qryFun R r L))
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    ∀ q ∈ lamFailsOf all R r L0, LamCode.FailsOn (CodeArgs O R L0 all (lamDisp L0 q)) G O
      (linkProgram R r L0) (dataOf r) (sigsR r) q M := by
  intro q hq
  have hD : Decides O R.program := decides hO hR hTW _
  have hQ : CodeArgs O R L0 all (lamDisp L0 q) = CodeArgs O R L all (lamDisp L q) := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> rfl
  rw [hQ]
  obtain ⟨hq, hf⟩ := List.mem_filter.mp hq
  obtain ⟨u, e, he, hqe⟩ := lamCodesOf_ok hL hq
  obtain ⟨rfl, rfl⟩ := lamCode_eq hqe
  simp only [Bool.and_eq_true] at hf
  refine lamCode_failsOn hO hR hD hTW hL hinst hty hS hP hF hbs hEnv hw hcalls hV he ?_ hqe
  obtain ⟨_, rfl | rfl⟩ := hL.link
  · exact (congrFun (congrFun (lamFailOkB_inBs all R r _ _) _) _).trans hf.1
  · exact (congrFun (congrFun (lamFailOkB_inBs all R r _ _) _) _).trans hf.2

theorem lamCodesOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamCodesOf { R with interps := is } r L = lamCodesOf R r L := by
  have h1 : ∀ L', lamOkB { R with interps := is } L' = lamOkB R L' := fun L' => by
    funext D S Γ u e
    have h : L'.capData { R with interps := is } = L'.capData R := funext fun T =>
      capData_congr (L := L') (L' := L') (R := R) (R' := { R with interps := is }) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) T
    simp only [lamOkB, lamLowB, lamCond_interps, Link.capOk, h, sig_interps, simpBodies_interps]
    rfl
  have h2 : lamOk2 { R with interps := is } r L = lamOk2 R r L := by
    funext u e
    simp only [lamOk2, h1, withRefs_interps]
  simp only [lamCodesOf, lamGuards, lamCond_interps, sig_interps, h2]

end Inox.Certify
