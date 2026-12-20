/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.PredCheck
import Inox.Reached.BodyInst2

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

/-- The conjuncts of a conjunction. -/
def conjs : SmtTerm → List SmtTerm
  | .and a b => a :: conjs b
  | t => [t]

/-- `T` is a type of function values. -/
def fnTyB : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

/-- A witness that two function values differ where no application fails: the variables of the
query of the two function values, and of whether their values differ at the witness. -/
abbrev Wit0 := (Id × Ty) × (Id × Ty) × (Id × Ty)

/-- The witness of a fact `(=> g d)`, where the steps define `g` as a conjunction that has
`(not (= a b))` for two variables `a` and `b` of the query of the same type of function values,
and `d` is a Boolean variable of the query. -/
def wit0Of (r : TermSteps) (D : List Data) (Γ : List (Id × Ty)) : SmtTerm → Option Wit0
  | .imp g d => (gvar D Γ d).bind fun dv => (defOf r g).bind fun G =>
    if simpleEq dv.2 .BooleanType then
      (conjs G).findSome? fun c => match c with
        | .not (.eq a b) => (gvar D Γ a).bind fun av => (gvar D Γ b).bind fun bv =>
          if tyEqB D bv.2 av.2 && fnTyB av.2 then some (av, bv, dv) else none
        | _ => none
    else none
  | _ => none

/-- The witnesses of the facts where no application fails. -/
def wits0Of (r : TermSteps) (D : List Data) (Γ : List (Id × Ty)) : List Wit0 :=
  (r.facts.map __eo_to_smt).filterMap (wit0Of r D Γ)

/-- The clause of such a witness: where the two function values differ, the variable of whether
their values differ is true. -/
def wit0Clause (D : List Data) (w : Wit0) : SmtTerm :=
  .imp (.not (.eq (gconst D w.1) (gconst D w.2.1))) (gconst D w.2.2)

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

/-- The clauses of the witnesses, where `wit` asks for them: these hold where the values of the
variables of the witnesses are witnesses (`WitsV`). -/
def witClausesV (r : TermSteps) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (wit : Bool) : List SmtTerm :=
  if wit then ((witsOf r D S Γ).filter fun w => w.1.fail).map (witClause D) ++
    ((witConstsOf r D S Γ).filter fun q => q.1.1.fail).map
      (fun (w, fa, fb) => witClauseC D w fa fb) ++ (wits0Of r D Γ).map (wit0Clause D) ++
    (appOksOf r D S Γ).map (appOkClause D)
  else []

/-- `o` is the type `T` of integers or of Booleans. -/
def tyIs : Option Ty → Ty → Bool
  | some .IntegerType, .IntegerType | some .BooleanType, .BooleanType => true
  | _, _ => false

theorem tyIs_eq {o : Option Ty} {T : Ty} (h : tyIs o T = true) : o = some T := by
  unfold tyIs at h
  split at h <;> simp_all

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
          tyIs (pTy ps c) .BooleanType ∧ (pTy ps a).isSome then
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
            tyIs (pTy qs c) .BooleanType ∧ (pTy qs a).isSome then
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
      (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1))
      (lamAppOf D S (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1)) Γ Lc) Γ q.2 q.1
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
      (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1))
      (lamAppOf D S (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1)) Γ Lc) Γ q.2 q.1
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
          (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1))
          (lamAppOf D S (failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1)) Γ Lc) q.2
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
    let fk := failK D S ((funEqs r).map fun e => (sigOf e, bodyOf e)) ((funEqs r).length + 1)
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

/-- `t` is `(=> g ψ)`, where `ψ` is an instance of a universal quantifier `Q` of `Qs` that is an
assumption that the evaluation of an expression of the query `qs` goes through, under the literals
that `g` makes known, maybe implied by the typing of its terms (`instanceOfW`). Where the program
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
          (p.under (__eo_to_smt g)) (__eo_to_smt Q) q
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
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  let instE := Std.HashSet.ofList (((substitutedE r ++ foldedE r).filter fun q =>
    decide (__eo_to_smt q.2.2 = q.2.1) && p.instQuery D S Γ qs Qs R typed q.2.2).map (·.1))
  fun t => ({ r with equations := [] } : TermSteps).covered t || ok (__eo_to_smt t) ||
    inst.contains t || p.instQuery D S Γ qs Qs R typed t || instE.contains t

/-- `reachedCovered0T` where the variables of the query may not be of their types. -/
def reachedCovered0X (r : TermSteps) (R : List Refinement) (Rr : List ResultRef) :
    Term → Bool :=
  reachedCovered0T r R Rr false []

/-- `reachedCovered0X` without refinements of results. -/
def reachedCovered0R (r : TermSteps) (R : List Refinement) : Term → Bool :=
  reachedCovered0X r R []

/-- `reachedCovered0R` in the program without refinements. -/
def reachedCovered0 (r : TermSteps) : Term → Bool := reachedCovered0R r []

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
