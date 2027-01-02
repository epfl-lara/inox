/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Rules.Ctx
public import Inox.Rules.LamReachOnce
public import Inox.Rules.RatTerms
public import Inox.Reached.Total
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
# The rules about lambdas, as a fact rule

The facts of a certificate that are about lambdas, over the codes of the lambdas that the query
knows (`LamCode`). Each kind asks one thing of what the codes mean in the models:

- `lamUnfoldRule`, the unfolding of an application and the assumptions of the body: the
  applications of the code run the body (`LamCode.Runs`);
- `lamCallRule`, the unfolding of the functions that the bodies of the lambdas call, with their
  assumptions, which needs the same;
- `lamUnreachRule`, whatever is said where a body would go through a false assumption, such as a
  division by zero, which needs the same;
- `lamFailRule`, the failure of an application: they fail exactly where the body does
  (`LamCode.FailsAs`);
- `lamSameRule`, the equality of lambdas with equal captured variables: these have one code
  (`LamsSame`);
- `lamApartRule`, the comparison of lambdas by their closures: the coding of these lambdas is
  injective (`LamsApart`).

The types of the parameters, the results and the captured variables are any types of the fragment.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! ## The facts -/

/-- The definitions of constants, which hold everywhere. -/
def _root_.Inox.Bridge.Paths.eqLits (p : Paths) : List (SmtTerm × Bool) :=
  p.defs.map fun d => (.eq d.1 d.2, true)

/-- The terms that are known under `prem`, with the definitions of constants. -/
def _root_.Inox.Bridge.Paths.underDefs (p : Paths) (prem : SmtTerm) : List (SmtTerm × Bool) :=
  p.under prem ++ p.eqLits

/-- The conjuncts of `g` are definitions of constants, which hold everywhere. -/
def _root_.Inox.Bridge.Paths.settled (p : Paths) (g : SmtTerm) : Bool :=
  conjunctsTrueIn p.eqLits (.Boolean true) g

/-- The literals of `K`, or the equations of `Paths.eqLits`, make each conjunct of `g` true under `prem`: only the
conjuncts that are equations are looked up in these, and `K` is read for those that they aren't. -/
def knownIn (p : Paths) (K : Thunk (List (SmtTerm × Bool))) (prem g : SmtTerm) : Bool :=
  ((conjuncts g).all fun c => decide (c = .Boolean true) || decide (c = prem) ||
    (match c with
      | .eq a b => p.defs.contains (a, b)
      | _ => false) || K.get.contains (c, true)) && decide (__smtx_typeof g = SmtType.Bool)

theorem contains_eqLits (p : Paths) (c : SmtTerm) :
    p.eqLits.contains (c, true) = match c with
      | .eq a b => p.defs.contains (a, b)
      | _ => false := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, Inox.Bridge.Paths.eqLits, List.mem_map]
  split
  · rw [List.contains_iff_mem]
    constructor
    · rintro ⟨d, hd, h⟩; cases h; exact hd
    · exact fun h => ⟨_, h, rfl⟩
  · next h =>
    refine ⟨?_, fun h => by cases h⟩
    rintro ⟨d, -, hd⟩
    cases hd
    exact absurd rfl (h _ _)

theorem knownIn_eq (p : Paths) (K : List (SmtTerm × Bool)) (prem g : SmtTerm) :
    knownIn p (Thunk.mk fun _ => K) prem g = conjunctsTrueIn (K ++ p.eqLits) prem g := by
  unfold knownIn conjunctsTrueIn
  rw [Bool.and_comm]
  congr 2
  funext c
  rw [termTrueIn, ← contains_eqLits, List.contains_append, Bool.or_assoc, Bool.or_comm (p.eqLits.contains _)]
  rfl

/-- `Paths.settled`, by `knownIn`. -/
def settledFast (p : Paths) (g : SmtTerm) : Bool := knownIn p (Thunk.mk fun _ => []) (.Boolean true) g

@[csimp] theorem settled_eq_fast : @Inox.Bridge.Paths.settled = @settledFast := by
  funext p g
  rw [settledFast, knownIn_eq]
  rfl

/-- The calls `J`, without the guards that are definitions of constants (`Paths.settled`). -/
def settledCalls (p : Paths) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  J.map fun q => if p.settled q.1 then (.Boolean true, q.2) else q

/-- The term `g` is the negation of definitions of constants (`Paths.settled`), which holds nowhere. -/
def _root_.Inox.Bridge.Paths.never (p : Paths) (g : SmtTerm) : Bool := match g with
  | .not g => p.settled g
  | _ => false

/-- `call` is called where `prem` holds: evaluation goes through it, or it is a call of a start
that holds. -/
def reachedIn (p : Paths) (J : List (SmtTerm × SmtTerm)) (prem call : SmtTerm) : Bool :=
  callReached p J prem call ||
    J.any fun j => decide (j.2 = call) && conjunctsTrueIn (p.underDefs prem) prem j.1

/-- What of `reachedIn` reads the calls of `J` alone, where `K` is what `prem` makes known. -/
def reachedQuick (p : Paths) (J : List (SmtTerm × SmtTerm)) (K : Thunk (List (SmtTerm × Bool)))
    (prem call : SmtTerm) : Bool :=
  J.any fun j => decide (j.2 = call) && (decide (j.1 = prem) || knownIn p K prem j.1)

theorem reachedQuick_eq (p : Paths) (J : List (SmtTerm × SmtTerm)) (prem call : SmtTerm) :
    reachedQuick p J (Thunk.mk fun _ => p.under prem) prem call = (J.contains (prem, call) ||
      J.any fun j => decide (j.2 = call) && conjunctsTrueIn (p.underDefs prem) prem j.1) := by
  rw [Bool.eq_iff_iff]
  simp only [reachedQuick, knownIn_eq, Inox.Bridge.Paths.underDefs, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨j, hj, rfl, rfl | h⟩
    · exact .inl hj
    · exact .inr ⟨j, hj, rfl, h⟩
  · rintro (h | ⟨j, hj, rfl, h⟩)
    · exact ⟨_, h, rfl, .inl rfl⟩
    · exact ⟨j, hj, rfl, .inr h⟩

/-- `reachedIn`, which asks the calls of `J` before evaluation is followed (`reachedBy`), and reads what `prem` makes
known once. -/
def reachedInK (p : Paths) (J : List (SmtTerm × SmtTerm)) (K : Thunk (List (SmtTerm × Bool)))
    (prem call : SmtTerm) : Bool :=
  reachedQuick p J K prem call || reachedBy p.eqs p.base p.alls J K.get call

theorem reachedInK_eq (p : Paths) (J : List (SmtTerm × SmtTerm)) (prem call : SmtTerm) :
    reachedInK p J (Thunk.mk fun _ => p.under prem) prem call = reachedIn p J prem call := by
  simp only [reachedInK, reachedQuick_eq, reachedIn, callReached]
  exact Bool.or_right_comm _ _ _

/-- `reachedIn`, by `reachedInK`. -/
def reachedInFast (p : Paths) (J : List (SmtTerm × SmtTerm)) (prem call : SmtTerm) : Bool :=
  reachedInK p J (Thunk.mk fun _ => p.under prem) prem call

@[csimp] theorem reachedIn_eq_fast : @reachedIn = @reachedInFast := by
  funext p J prem call
  exact (reachedInK_eq p J prem call).symm

/-- Under `prem`, the lambda of `q` is known and `u` is its code, or a constant that a definition
makes it. -/
def lamIsB (p : Paths) (D : List Data) (S : List Sig) (prem u : SmtTerm) (q : LamCode) : Bool :=
  conjunctsTrueIn (p.underDefs prem) prem q.guard && lamCodeB D S q && valueSortB q.code &&
    (termEqIn (p.under prem) u q.code || p.defs.contains (u, q.code))

/-- `lamIsB`, where `K` is what `prem` makes known. -/
def lamIsK (p : Paths) (D : List Data) (S : List Sig) (K : Thunk (List (SmtTerm × Bool))) (prem u : SmtTerm)
    (q : LamCode) : Bool :=
  (decide (u = q.code) || p.defs.contains (u, q.code) || termEqIn K.get u q.code) &&
    (knownIn p K prem q.guard && (lamCodeB D S q && valueSortB q.code))

theorem lamIsK_eq (p : Paths) (D : List Data) (S : List Sig) (prem u : SmtTerm) (q : LamCode) :
    lamIsK p D S (Thunk.mk fun _ => p.under prem) prem u q = lamIsB p D S prem u q := by
  rw [Bool.eq_iff_iff]
  simp only [lamIsK, lamIsB, knownIn_eq, Inox.Bridge.Paths.underDefs, termEqIn, Thunk.get, Bool.and_eq_true, Bool.or_eq_true]
  tauto

/-- `lamIsB`, by `lamIsK`. -/
def lamIsFast (p : Paths) (D : List Data) (S : List Sig) (prem u : SmtTerm) (q : LamCode) : Bool :=
  lamIsK p D S (Thunk.mk fun _ => p.under prem) prem u q

@[csimp] theorem lamIsB_eq_fast : @lamIsB = @lamIsFast := by
  funext p D S prem u q
  exact (lamIsK_eq p D S prem u q).symm

/-- The unfolding `(= lhs rhs)` under `prem` of an application `lhs` of the lambda of `q`: `rhs`
is the body with the terms of its constants in place, or a constant that a definition makes it, or the
same as the body once the definitions of constants, such as those of the lets around the lambda, are in
place in both and what `prem` decides is left out (`Paths.same`). -/
def lamUnfoldAtB (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem lhs rhs : SmtTerm) (q : LamCode) : Bool :=
  match smtArgs lhs with
  | u :: us =>
    decide (lhs = spine (q.head D) (u :: us)) && lamIsB p D S prem u q &&
      paramsB q.eq.params (q.code :: us) && noBinder (q.bodyT D S) &&
      (decide (rhs = substSmt (q.subst D us) (q.bodyT D S)) ||
        p.defs.contains (rhs, substSmt (q.subst D us) (q.bodyT D S)) ||
        p.same (p.under prem) rhs (substSmt (q.subst D us) (q.bodyT D S))) &&
      (reachedIn p J prem (q.call D (q.code :: us)) || reachedIn p J prem lhs)
  | [] => false

/-- `lamUnfoldAtB`, where `h` is the head of the applications of the lambda of `q` and `K` is what `prem` makes known. The
calls of `J` are asked before evaluation is followed (`reachedBy`). -/
def lamUnfoldAtH (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (K : Thunk (List (SmtTerm × Bool))) (prem lhs rhs : SmtTerm) (q : LamCode) (h : SmtTerm) : Bool :=
  match smtArgs lhs with
  | u :: us =>
    decide (lhs = spine h (u :: us)) && lamIsK p D S K prem u q &&
      paramsB q.eq.params (q.code :: us) &&
      (let b := q.bodyT D S
       noBinder b &&
        (let b' := substSmt (q.subst D us) b
         decide (rhs = b') || p.defs.contains (rhs, b') || p.same K.get rhs b')) &&
      (let c := q.call D (q.code :: us)
       (reachedQuick p J K prem lhs || reachedQuick p J K prem c) ||
        (reachedBy p.eqs p.base p.alls J K.get c || reachedBy p.eqs p.base p.alls J K.get lhs))
  | [] => false

theorem lamUnfoldAtH_eq (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem lhs rhs : SmtTerm) (q : LamCode) :
    lamUnfoldAtH p J D S (Thunk.mk fun _ => p.under prem) prem lhs rhs q (q.head D) =
      lamUnfoldAtB p J D S prem lhs rhs q := by
  unfold lamUnfoldAtH lamUnfoldAtB
  split
  · simp only [lamIsK_eq, ← reachedInK_eq, reachedInK, Bool.and_assoc]
    congr 5
    ac_rfl
  · rfl

/-- `lamUnfoldAtB`, by `lamUnfoldAtH`. -/
def lamUnfoldAtFast (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem lhs rhs : SmtTerm) (q : LamCode) : Bool :=
  lamUnfoldAtH p J D S (Thunk.mk fun _ => p.under prem) prem lhs rhs q (q.head D)

@[csimp] theorem lamUnfoldAtB_eq_fast : @lamUnfoldAtB = @lamUnfoldAtFast := by
  funext p J D S prem lhs rhs q
  exact (lamUnfoldAtH_eq p J D S prem lhs rhs q).symm

/-- An assumption `ψ` under `prem` of the body of the lambda of `q` at the arguments of an
application of it that is called. -/
def lamAssumesAtB (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem ψ : SmtTerm) (q : LamCode) : Bool :=
  noBinder ψ && (J.map (·.2)).any fun call =>
    match smtArgs call with
    | u :: us =>
      decide (call = spine (q.head D) (u :: us)) &&
        assumesW D S (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) (p.under prem) ψ (bodyOf q.eq) &&
        lamIsB p D S prem u q && paramsB q.eq.params (q.code :: us) && reachedIn p J prem call
    | [] => false

/-- Under `prem`, the term `u` has the value of a value of the type `T`: any term of the sort of a
type that reaches no real nor function, a variable that the lambda of `q` captures, and a call that
evaluation goes through. A real of the models needn't be a fraction, nor an integer the code of a
function value. -/
def argLeafB (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem : SmtTerm) (q : LamCode) (T : Ty) (u : SmtTerm) : Bool :=
  ((kind D T).isSome && invTyB D T && valueSortB u &&
      decide (__smtx_typeof u = trT D T)) ||
    (q.ctx.any fun z => decide (u = q.term D z.1 T) &&
      match q.ctx.lookup z.1 with
      | some T' => tyEqB D T' T
      | none => false) ||
    ((S.any fun s => tyEqB D s.ret T && decide (smtHead u = .UConst (nm s.name) (s.toDef D).ty)) &&
      reachedIn p J prem u)

/-- Under `prem`, the term `u` has the value of a value of the type `T`: as `argLeafB` says, or as a term of the
arithmetic of reals over literals and such terms. -/
def argValB (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem : SmtTerm) (q : LamCode) (T : Ty) (u : SmtTerm) : Bool :=
  argLeafB p J D S prem q T u ||
    tyBeq T .RealType && valueSortB u && decide (__smtx_typeof u = SmtType.Real) &&
      ratB ((ratLeaves u).filter (argLeafB p J D S prem q .RealType)) u

/-- The failure `(= lhs rhs)` under `prem` of an application of the lambda of `q`: `lhs` is the
function of the failures of the applications of its type, at the code, and `rhs` the term of the
failure of the body, or the same as it once the definitions of constants are in place in both. -/
def lamFailAtB (p : Paths) (J : List (SmtTerm × SmtTerm)) (r : TermSteps) (D : List Data)
    (S : List Sig) (prem lhs rhs : SmtTerm) (q : LamCode) : Bool :=
  match smtArgs lhs with
  | u :: us =>
    lamIsB p D S prem u q && paramsB q.eq.params (q.code :: us) &&
      (S.any fun sF => sF.fail &&
        tysEqB D (sF.params.map Prod.snd) ((sigOf q.eq).params.map Prod.snd) &&
        decide (lhs = spine (.UConst (nm sF.name) (sF.toDef D).ty) (u :: us))) &&
      decide (q.lamPars.length = us.length) &&
      ((q.lamPars.zip us).all fun a => argValB p J D S prem q a.1.2 a.2) &&
      match failT D S (failCall r D S) (failApp D S (q.lamPars ++ q.ctx)) (q.lamPars ++ q.ctx)
          (bodyOf q.eq) with
      | some ft => noBinder ft && (decide (rhs = substSmt (q.subst D us) ft) ||
          p.same (p.under prem) rhs (substSmt (q.subst D us) ft))
      | none => false
  | [] => false

/-- The lambdas of `q1` and `q2` are of one dispatcher, with the same parameters, body and types
of the captured variables (`LamTwin`). -/
def lamTwinB (q1 q2 : LamCode) : Bool :=
  decide ((sigOf q1.eq).name = (sigOf q2.eq).name) &&
  (match lamSigSplit q1.eq, lamSigSplit q2.eq with
    | some (_, C1, xs), some (_, C2, ys) => tyBeq C1 C2 && paramsTyBeq xs ys
    | _, _ => false) &&
  exprBeq (bodyOf q1.eq) (bodyOf q2.eq) &&
  (lamFVs q1.lamPars (bodyOf q1.eq)).all fun z =>
    match q1.ctx.lookup z, q2.ctx.lookup z with
    | some T1, some T2 => tyBeq T1 T2
    | _, _ => false

/-- The captured variables of the lambdas of `q1` and `q2` are equal under `K`. -/
def sameCapsB (K : List (SmtTerm × Bool)) (D : List Data) (q1 q2 : LamCode) : Bool :=
  (lamFVs q1.lamPars (bodyOf q1.eq)).all fun z =>
    match q1.ctx.lookup z with
    | some T => termEqIn K (q1.term D z T) (q2.term D z T)
    | none => false

/-- The equality `(= lhs rhs)` under `prem` of the lambdas of `q1` and `q2`, whose captured
variables are equal. -/
def lamSameAtB (p : Paths) (D : List Data) (S : List Sig) (prem lhs rhs : SmtTerm)
    (q1 q2 : LamCode) : Bool :=
  lamIsB p D S prem lhs q1 && lamIsB p D S prem rhs q2 && lamTwinB q1 q2 &&
    sameCapsB (p.under prem) D q1 q2

/-- Each conjunct of `eqs` holds under `prem`, or equates a captured variable of the lambdas of
`q1` and `q2`. -/
def eqsOfCapsB (K : List (SmtTerm × Bool)) (prem eqs : SmtTerm) (D : List Data)
    (q1 q2 : LamCode) : Bool :=
  (conjuncts eqs).all fun c => termTrueIn K prem c ||
    match asEq c with
    | some (a, b) => decide (a = b) || (exprIds (bodyOf q1.eq)).any fun z =>
        !(q1.lamPars.map Prod.fst).contains z && occursFree z (bodyOf q1.eq) &&
        match q1.ctx.lookup z, q2.ctx.lookup z with
        | some T1, some T2 => tyBeq T1 T2 &&
          ((termEqIn K a (q1.term D z T1) && termEqIn K b (q2.term D z T1)) ||
            (termEqIn K a (q2.term D z T1) && termEqIn K b (q1.term D z T1)))
        | _, _ => false
    | none => false

/-- The equivalence of the equality of the lambdas of `q1` and `q2` with `eqs`, the equalities of
their captured variables. -/
def lamIffAtB (p : Paths) (D : List Data) (S : List Sig) (prem eqs lhs rhs : SmtTerm)
    (q1 q2 : LamCode) : Bool :=
  lamIsB p D S prem lhs q1 && lamIsB p D S prem rhs q2 && lamTwinB q1 q2 &&
    sameCapsB (p.under prem ++ (conjuncts eqs).map (·, true)) D q1 q2 &&
    eqsOfCapsB (p.under prem) prem eqs D q1 q2

/-- The lambdas of `q1` and `q2`, of one type, don't match, so `lhs` and `rhs` differ. -/
def lamDiffAtB (p : Paths) (D : List Data) (S : List Sig) (prem lhs rhs : SmtTerm)
    (q1 q2 : LamCode) : Bool :=
  lamIsB p D S prem lhs q1 && lamIsB p D S prem rhs q2 &&
    match lamSigSplit q1.eq, lamSigSplit q2.eq with
    | some (_, C1, xs), some (_, C2, ys) => tyBeq C1 C2 &&
      pairExprIsNone [] (.Lambda (lamParams xs) (bodyOf q1.eq)) (.Lambda (lamParams ys) (bodyOf q2.eq))
    | _, _ => false

/-- The implications `(=> prem conc)` of the sort of Booleans that `at'` accepts. -/
def impB (at' : SmtTerm → SmtTerm → Bool) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = SmtType.Bool) &&
  match asImp (__eo_to_smt t) with
  | some (prem, conc) => at' prem conc
  | none => false

/-- The unfoldings of the applications of the lambdas `qs`, and the assumptions of their bodies. -/
def lamUnfoldB' (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (qs : List LamCode) : Term → Bool :=
  impB fun prem conc =>
    (match unfoldConc conc with
      | some (lhs, rhs) => qs.any (lamUnfoldAtB p J D S prem lhs rhs)
      | none => false) ||
    qs.any (lamAssumesAtB p J D S prem conc)

/-- `lamAssumesAtB`, where `K` is what `prem` makes known and `h` is the head of the applications of the lambda
of `q`. -/
def lamAssumesAtK (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem ψ : SmtTerm) (K : Thunk (List (SmtTerm × Bool))) (q : LamCode) (h : SmtTerm) : Bool :=
  J.any fun j =>
    match smtArgs j.2 with
    | u :: us =>
      decide (j.2 = spine h (u :: us)) &&
        assumesW D S (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) K.get ψ (bodyOf q.eq) &&
        lamIsK p D S K prem u q && paramsB q.eq.params (q.code :: us) && reachedInK p J K prem j.2
    | [] => false

/-- `lamUnfoldB'`, which reads what the premise makes known and the heads of the applications once. -/
def lamUnfoldOnce (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (qs : List LamCode) : Term → Bool :=
  impB fun prem conc =>
    let hs := qs.map fun q => (q, q.head D)
    let K := Thunk.mk fun _ => p.under prem
    (match unfoldConc conc with
      | some (lhs, rhs) => hs.any fun q => lamUnfoldAtH p J D S K prem lhs rhs q.1 q.2
      | none => false) ||
    (noBinder conc &&
      hs.any fun q => lamAssumesAtK p J D S prem conc K q.1 q.2)

@[csimp] theorem lamUnfoldB'_eq_once : @lamUnfoldB' = @lamUnfoldOnce := by
  funext p J D S qs
  unfold lamUnfoldB' lamUnfoldOnce
  congr 1
  funext prem conc
  simp only [List.any_map, Function.comp_def, lamUnfoldAtH_eq]
  congr 1
  have h : lamAssumesAtB p J D S prem conc = fun q =>
      noBinder conc && lamAssumesAtK p J D S prem conc (Thunk.mk fun _ => p.under prem) q (q.head D) := by
    funext q
    unfold lamAssumesAtB lamAssumesAtK
    rw [List.any_map]
    simp only [lamIsK_eq, reachedInK_eq]
    rfl
  simp only [h]
  cases noBinder conc <;> simp

/-- `Paths.assumed`, which reads what the guard makes known and the heads of the equations once. -/
def assumedOnce (p : Paths) (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) : SmtTerm → Bool
  | .imp g ψ =>
    noBinder ψ && (decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof ψ = .Bool) &&
      let K := p.under g
      let es := p.eqs.map fun e => (e, smtHead (lhsOf e))
      J.any fun q => decide (known K q.1 = some true) &&
        let h := smtHead q.2
        let us := smtArgs q.2
        es.any fun e => decide (e.2 = h) &&
          (assumesW D S (sigOf e.1).params (substSmt (Inox.bindParams e.1.params us)) K ψ (bodyOf e.1) &&
            paramsB e.1.params us))
  | _ => false

@[csimp] theorem assumed_eq_once : @Paths.assumed = @assumedOnce := by
  funext p D S J φ
  cases φ <;> try rfl
  next g ψ =>
  have h : ∀ q : SmtTerm × SmtTerm, assumesBody D S p.eqs (p.under g) ψ q.2 =
      (noBinder ψ && p.eqs.any fun e => decide (smtHead (lhsOf e) = smtHead q.2) &&
        (assumesW D S (sigOf e).params (substSmt (Inox.bindParams e.params (smtArgs q.2))) (p.under g) ψ
          (bodyOf e) && paramsB e.params (smtArgs q.2))) := by
    intro q
    rw [assumesBody_eq_late]
    unfold assumesBodyLate
    cases noBinder ψ <;> simp
  simp only [Paths.assumed, assumedOnce, List.any_map, Function.comp_def, h]
  cases noBinder ψ <;> simp

/-- Evaluation doesn't get where `prem` holds: it goes through the body of a lambda of `qs` or of a
function whose assumption `ψ`, such as that a divisor isn't zero, is false there. -/
def lamUnreachB (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (qs : List LamCode) (prem : SmtTerm) : Bool :=
  let K := p.under prem
  let Js := J.filter fun j => termTrueIn K prem j.1
  (Js.any fun j => match smtArgs j.2 with
    | u :: us => qs.any fun q => decide (j.2 = spine (q.head D) (u :: us)) &&
      (candAssumsW D S (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) (bodyOf q.eq)).any fun ψ =>
        decide (red K ψ = .Boolean false) && lamAssumesAtB p J D S prem ψ q
    | [] => false) ||
  Js.any fun j => p.eqs.any fun e => decide (smtHead (lhsOf e) = smtHead j.2) &&
    (candAssumsW D S (sigOf e).params (substSmt (Inox.bindParams e.params (smtArgs j.2)))
        (bodyOf e)).any fun ψ =>
      decide (red K ψ = .Boolean false) && p.assumed D S J (.imp prem ψ)

/-- `lamUnreachB`, which reads the heads of the lambdas and of the equations once for all calls. -/
def lamUnreachOnce (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (qs : List LamCode) (prem : SmtTerm) : Bool :=
  let K := p.under prem
  let Js := J.filter fun j => termTrueIn K prem j.1
  if Js.isEmpty then false else
  let hs := qs.map fun q => (q, q.head D)
  let es := p.eqs.map fun e => (e, smtHead (lhsOf e))
  (Js.any fun j => match smtArgs j.2 with
    | u :: us => hs.any fun q => decide (j.2 = spine q.2 (u :: us)) &&
      (candAssumsW D S (q.1.lamPars ++ q.1.ctx) (substSmt (q.1.subst D us)) (bodyOf q.1.eq)).any fun ψ =>
        decide (red K ψ = .Boolean false) && lamAssumesAtB p J D S prem ψ q.1
    | [] => false) ||
  Js.any fun j =>
    let h := smtHead j.2
    es.any fun e => decide (e.2 = h) &&
    (candAssumsW D S (sigOf e.1).params (substSmt (Inox.bindParams e.1.params (smtArgs j.2)))
        (bodyOf e.1)).any fun ψ =>
      decide (red K ψ = .Boolean false) && p.assumed D S J (.imp prem ψ)

@[csimp] theorem lamUnreachB_eq_once : @lamUnreachB = @lamUnreachOnce := by
  funext p J D S qs prem
  simp only [lamUnreachB, lamUnreachOnce, List.any_map, Function.comp_def]
  split
  · next h => rw [List.isEmpty_iff.mp h]; rfl
  · rfl

/-- The failures of the applications of the lambdas `qs`. -/
def lamFailB (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (qs : List LamCode) : Term → Bool :=
  impB fun prem conc =>
    match asEq conc with
    | some (lhs, rhs) => qs.any (lamFailAtB p J r D S prem lhs rhs)
    | none => false

/-- The equalities of the lambdas `qs` that `E` pairs, whose captured variables are equal. -/
def lamSameB (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (E : LamCode → LamCode → Bool) : Term → Bool :=
  impB fun prem conc =>
    match asEq conc with
    | some (lhs, rhs) => qs.any fun q1 => qs.any fun q2 =>
      E q1 q2 && lamSameAtB p D S prem lhs rhs q1 q2
    | none => false

/-- The comparisons of the lambdas `qs` by their closures. -/
def lamApartB (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (E : LamCode → LamCode → Bool) : Term → Bool :=
  impB fun prem conc =>
    (match asEq conc with
      | some (a, b) =>
        (match asEq b with
          | some (lhs, rhs) => qs.any fun q1 => qs.any fun q2 =>
            E q1 q2 && lamIffAtB p D S prem a lhs rhs q1 q2
          | none => false) ||
        (match asEq a with
          | some (lhs, rhs) => qs.any fun q1 => qs.any fun q2 =>
            E q1 q2 && lamIffAtB p D S prem b lhs rhs q1 q2
          | none => false)
      | none => false) ||
    match asNot conc with
    | some e =>
      match asEq e with
      | some (lhs, rhs) => qs.any fun q1 => qs.any (lamDiffAtB p D S prem lhs rhs q1)
      | none => false
    | none => false

/-- The clause `(=> prem (= lhs ft))` of the failure `lhs` under `prem` of an application of the lambda
of `q`, where `ft` is the term of the failure of the body, if `lamFailAtB` accepts it. -/
def lamFailClause? (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (prem lhs : SmtTerm) (q : LamCode) : Option SmtTerm :=
  match smtArgs lhs, failT D S (failCall r D S) (failApp D S (q.lamPars ++ q.ctx))
      (q.lamPars ++ q.ctx) (bodyOf q.eq) with
  | _ :: us, some ft =>
    let rhs := substSmt (q.subst D us) ft
    if lamFailAtB p J r D S prem lhs rhs q &&
        decide (__smtx_typeof (.imp prem (.eq lhs rhs)) = SmtType.Bool) then
      some (.imp prem (.eq lhs rhs)) else none
  | _, _ => none

/-- What the failures of the applications of the lambdas `qs` are, for those that a fact of `r`
equates under a guard, or whose constant one does. A fact that names the failures of the parts of
the body follows from these clauses. -/
def lamFailClauses (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (qs : List LamCode) : List SmtTerm :=
  if qs.isEmpty || !dataCheck D then [] else
  let fs := (S.filter Sig.fail).map fun s => SmtTerm.UConst (nm s.name) (s.toDef D).ty
  (r.facts.flatMap fun t => match asImp (__eo_to_smt t) with
    | some (prem, conc) => match asEq conc with
      | some (a, b) => [a, b].flatMap fun c =>
          ((c :: (p.defs.filter fun d => decide (d.1 = c)).map Prod.snd).filter fun lhs =>
            fs.contains (smtHead lhs)).flatMap fun lhs =>
              qs.filterMap (lamFailClause? r p J D S prem lhs)
      | none => []
    | none => []).uniqT

/-- A term of the query that is the code of a lambda, `ref`, where `guard` holds. The query may never
apply the lambda. -/
structure LamName (α : Type) where
  guard : SmtTerm
  code : SmtTerm
  ref : α

/-- The conjunction of `gs` implies `c`. -/
def impAll (gs : List SmtTerm) (c : SmtTerm) : SmtTerm :=
  if gs.isEmpty then c else .imp (gs.foldr .and (.Boolean true)) c

/-- The equality of the lambdas `n1` and `n2` where the terms of each pair of `ts` are equal. -/
def lamEqClause {α : Type} (n1 n2 : LamName α) (ts : List (SmtTerm × SmtTerm)) : SmtTerm :=
  impAll ([n1.guard, n2.guard].filter (· ≠ .Boolean true) ++
    (ts.filter fun t => t.1 ≠ t.2).map fun t => .eq t.1 t.2) (.eq n1.code n2.code)

/-- The equalities of the lambdas that `ns` names that the equalities of the terms of the lists of `Q`
imply, in both directions, as the facts have them. -/
def lamEqClauses {α : Type} (ns : List (LamName α)) (Q : α → α → List (List (SmtTerm × SmtTerm))) :
    List SmtTerm :=
  ns.flatMap fun n1 => ns.flatMap fun n2 => if n1.code = n2.code then [] else
    ((Q n1.ref n2.ref).map (lamEqClause n1 n2)).filter fun c => decide (__smtx_typeof c = .Bool)

/-- The equality of two lambdas that `ns` names is among the clauses for each list of `Q`. -/
theorem mem_lamEqClauses {α : Type} {ns : List (LamName α)} {Q : α → α → List (List (SmtTerm × SmtTerm))}
    {n1 n2 : LamName α} {ts : List (SmtTerm × SmtTerm)} (h1 : n1 ∈ ns) (h2 : n2 ∈ ns)
    (hc : n1.code ≠ n2.code) (hts : ts ∈ Q n1.ref n2.ref)
    (hty : __smtx_typeof (lamEqClause n1 n2 ts) = .Bool) : lamEqClause n1 n2 ts ∈ lamEqClauses ns Q :=
  List.mem_flatMap.mpr ⟨n1, h1, List.mem_flatMap.mpr ⟨n2, h2, by
    rw [ite_eq_right hc]
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem hts, decide_eq_true hty⟩⟩⟩

/-! ## Their soundness -/

/-- **Equal terms give equal lambdas**: two lambdas that `ns` names have the same code where the terms of
each pair of a list of `Q` have the same value. -/
def LamsEq {α : Type} (ns : List (LamName α)) (Q : α → α → List (List (SmtTerm × SmtTerm)))
    (M : SmtModel) : Prop :=
  ∀ q1 ∈ ns, ∀ q2 ∈ ns, __smtx_model_eval M q1.guard = SmtValue.Boolean true →
    __smtx_model_eval M q2.guard = SmtValue.Boolean true → ∀ ts ∈ Q q1.ref q2.ref,
    (∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) →
      __smtx_model_eval M t.1 = __smtx_model_eval M t.2) →
    __smtx_model_eval M q1.code = __smtx_model_eval M q2.code

theorem eval_foldr_and {M : SmtModel} : ∀ {gs : List SmtTerm},
    __smtx_model_eval M (gs.foldr .and (.Boolean true)) = SmtValue.Boolean true →
    ∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true
  | [], _, _, h => by cases h
  | g :: gs, h, g', hg => by
    obtain ⟨h1, h2⟩ := (eval_and_true_iff M _ _).mp h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h1
    · exact eval_foldr_and h2 g' hg

theorem eval_impAll (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {gs : List SmtTerm}
    {c : SmtTerm} (hb : __smtx_typeof (impAll gs c) = .Bool)
    (h : (∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) →
      __smtx_model_eval M c = SmtValue.Boolean true) :
    __smtx_model_eval M (impAll gs c) = SmtValue.Boolean true := by
  unfold impAll at hb ⊢
  split at hb
  · next hg =>
    rw [List.isEmpty_iff.mp hg] at h ⊢
    exact h fun _ hm => by cases hm
  · next hg =>
    simp only [hg]
    exact eval_imp_of hty hw hb fun hp => h (eval_foldr_and hp)

theorem eval_eq_of_eq {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M a = __smtx_model_eval M b) :
    __smtx_model_eval M (.eq a b) = SmtValue.Boolean true := by
  simp only [__smtx_model_eval, h]
  exact eval_eq_refl _

/-- The clauses of `lamEqClauses` hold where equal terms give equal lambdas. -/
theorem lamEqClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {α : Type}
    {ns : List (LamName α)} {Q : α → α → List (List (SmtTerm × SmtTerm))} (h : LamsEq ns Q M) :
    ∀ c ∈ lamEqClauses ns Q, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨n1, h1, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨n2, h2, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · cases hc
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hc
  refine eval_impAll hty hw (of_decide_eq_true hb) fun hg => eval_eq_of_eq ?_
  have hgd : ∀ g ∈ [n1.guard, n2.guard], __smtx_model_eval M g = SmtValue.Boolean true := by
    intro g hm
    by_cases hgt : g = .Boolean true
    · rw [hgt]; rfl
    · exact hg g (List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true hgt⟩))
  refine h n1 h1 n2 h2
    (hgd _ (by simp)) (hgd _ (by simp)) ts hts fun t ht hne => ?_
  by_cases he : t.1 = t.2
  · rw [he]
  · exact eval_eq_true_eq (hg _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨ht, decide_eq_true he⟩)))) hne

section Sound
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

theorem kSound_eqLits {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) : KSound M p.eqLits := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact hctx.defs e he

theorem kSound_underDefs {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    {prem : SmtTerm} (hK : KSound M (p.under prem)) : KSound M (p.underDefs prem) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (hK d) (kSound_eqLits hctx d)

theorem settled_eval (hty : LogosTyping) {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {g : SmtTerm}
    (h : p.settled g = true) : __smtx_model_eval M g = SmtValue.Boolean true :=
  eval_of_conjunctsTrueIn hty hctx.wf (kSound_eqLits hctx) (by simp [__smtx_model_eval]) h

theorem never_eval (hty : LogosTyping) {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {g : SmtTerm}
    (h : p.never g = true) : __smtx_model_eval M g ≠ SmtValue.Boolean true := by
  unfold Inox.Bridge.Paths.never at h
  split at h
  · rw [__smtx_model_eval, settled_eval hty hctx h]
    simp [__smtx_model_eval_not, native_not]
  · cases h

/-- The calls of `settledCalls` have values where those of `J` do. -/
theorem inv_settledCalls [G.Reads] (hty : LogosTyping) {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) : Inv G O P D S M (settledCalls p J) := by
  intro q hq hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  split at hg
  · next h => rw [ite_eq_left h]; exact hJ j hj (settled_eval hty hctx h)
  · next h => rw [ite_eq_right h]; exact hJ j hj hg

theorem called_of_reachedIn [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {p : Paths}
    {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {prem call : SmtTerm}
    (hq : __smtx_model_eval M prem = SmtValue.Boolean true) (h : reachedIn p J prem call = true) :
    Called G O P D S M call := by
  simp only [reachedIn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hTW := C.hTW
  rcases h with h | ⟨j, hj, rfl, h⟩
  · exact called_of_callReached C.hO hTW C.hty C.hS C.hP C.hEnv hctx hJ hq h
  · exact hJ j hj (eval_of_conjunctsTrueIn C.hty hctx.wf (kSound_underDefs hctx (kSound_under_prem C.hty hctx hq)) hq h)

/-- What `lamIsB` says in a model of the paths. -/
theorem lamIs_spec (hty : LogosTyping) (hD : dataCheck D = true) {p : Paths} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) {prem u : SmtTerm}
    (hq : __smtx_model_eval M prem = SmtValue.Boolean true) {q : LamCode}
    (h : lamIsB p D S prem u q = true) :
    __smtx_model_eval M q.guard = SmtValue.Boolean true ∧
      (∃ c C xs s, LamHead D S q c C xs s ∧ xs = q.lamPars) ∧
      (∀ r, __smtx_model_eval M q.code ≠ .RegLan r) ∧
      __smtx_model_eval M u = __smtx_model_eval M q.code := by
  simp only [lamIsB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg, hc⟩, hv⟩, hu⟩ := h
  have hK := kSound_under_prem hty hctx hq
  have hne := ne_regLan_of_valueSortB hty hctx.wf hv
  obtain ⟨c, C, xs, s, hh⟩ := lamHead_of_lamCodeB (dataOk_of_check hD) (foData_of_check hD) hc
  exact ⟨eval_of_conjunctsTrueIn hty hctx.wf (kSound_underDefs hctx hK) hq hg,
    ⟨c, C, xs, s, hh, by rw [LamCode.lamPars, hh.params]; rfl⟩, hne,
    (Bool.or_eq_true_iff.mp hu).elim (eval_eq_of_termEqIn_left hK · hne) fun hd =>
      eval_eq_true_eq (hctx.defs _ (List.contains_iff_mem.mp hd)) hne⟩

/-- A fact that `impB` accepts holds where its conclusion does under its premise. -/
theorem impB_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {at' : SmtTerm → SmtTerm → Bool} {t : Term} (h : impB at' t = true)
    (hs : ∀ prem conc, __smtx_model_eval M prem = SmtValue.Boolean true →
      __smtx_typeof conc = SmtType.Bool → at' prem conc = true →
      __smtx_model_eval M conc = SmtValue.Boolean true) :
    __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [impB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, h⟩ := h
  cases hi : asImp (__eo_to_smt t) with
  | none => rw [hi] at h; cases h
  | some pc =>
    obtain ⟨prem, conc⟩ := pc
    rw [hi] at h
    rw [asImp_eq hi] at hb ⊢
    exact eval_imp_of hty hw hb fun hp => hs prem conc hp (typeof_imp_bool hb).2 h

/-- The sides of an equality with an equality on its right are Booleans. -/
theorem typeof_eq_eq_bool {a x y : SmtTerm} (h : __smtx_typeof (.eq a (.eq x y)) = SmtType.Bool) :
    __smtx_typeof a = SmtType.Bool ∧ __smtx_typeof (.eq x y) = SmtType.Bool := by
  obtain ⟨h1, h2⟩ := typeof_eq_bool h
  have : __smtx_typeof (.eq x y) = SmtType.Bool ∨ __smtx_typeof (.eq x y) = SmtType.None := by
    simp only [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]
    by_cases ha : decide (__smtx_typeof x = SmtType.None) = true
    · exact .inr (ite_eq_left ha)
    · by_cases hb : decide (__smtx_typeof x = __smtx_typeof y) = true
      · exact .inl ((ite_eq_right ha).trans (ite_eq_left hb))
      · exact .inr ((ite_eq_right ha).trans (ite_eq_right hb))
  rcases this with h3 | h3
  · exact ⟨h1.symm.trans h3, h3⟩
  · exact absurd (h1.symm.trans h3) h2

/-- The sides of an equality with an equality on its left are Booleans. -/
theorem typeof_eq_eq_bool' {b x y : SmtTerm} (h : __smtx_typeof (.eq (.eq x y) b) = SmtType.Bool) :
    __smtx_typeof b = SmtType.Bool ∧ __smtx_typeof (.eq x y) = SmtType.Bool := by
  obtain ⟨h1, h2⟩ := typeof_eq_bool h
  exact typeof_eq_eq_bool (by
    simp only [__smtx_typeof, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]
      at h h1 h2 ⊢
    simp_all)

theorem lamUnfoldAt_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {q : LamCode} (hq : q.Runs G O P D S M) {prem lhs rhs : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : lamUnfoldAtB p J D S prem lhs rhs q = true) :
    __smtx_model_eval M (.eq lhs rhs) = SmtValue.Boolean true := by
  unfold lamUnfoldAtB at h
  split at h
  swap
  · cases h
  next u us _ =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hlhs, his⟩, hpar⟩, hnb⟩, hrhs⟩, hre⟩ := h
  obtain ⟨hg, ⟨c, C', xs, s, hh, hxs⟩, -, hu⟩ := lamIs_spec C.hty hD hctx hp his
  have hcalled : Called G O P D S M (q.call D (q.code :: us)) := by
    rcases hre with hre | hre
    · exact called_of_reachedIn C hctx hJ hp hre
    · have := called_of_reachedIn C hctx hJ hp hre
      rw [hlhs] at this
      exact Called.congr_head this hu
  subst hxs
  obtain ⟨a, h1, h2⟩ := lamCode_unfold C.hO C.hty C.hS C.hP hctx.wf hctx.calls hh hq hg hpar hnb
    hcalled
  have hl : __smtx_model_eval M lhs = trV D a := by
    rw [← h1, hlhs, LamCode.call, LamCode.head, eval_spine _ _ _ rfl, eval_spine _ _ _ rfl]
    simp only [List.map_cons, hu]
  rcases hrhs with (rfl | hdef) | hn
  · exact eval_eq_of_eq (hl.trans h2.symm)
  rotate_left
  · have := eval_same hctx C.hty (kSound_under_prem C.hty hctx hp) hn
    exact eval_eq_of_eq (hl.trans (this.trans h2).symm)
  · have hd := hctx.defs _ (List.contains_iff_mem.mp hdef)
    have := eval_eq_true_eq hd (by rw [LamCode.bodyT, h2]; exact trV_ne_regLanV D a)
    exact eval_eq_of_eq (hl.trans (this.trans h2).symm)

theorem lamAssumesAt_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {q : LamCode} (hq : q.Runs G O P D S M) {prem ψ : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : lamAssumesAtB p J D S prem ψ q = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [lamAssumesAtB, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hnb, call, -, h⟩ := h
  split at h
  swap
  · cases h
  next u us _ =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hcall, has⟩, his⟩, hpar⟩, hre⟩ := h
  obtain ⟨hg, ⟨c, C', xs, s, hh, hxs⟩, -, hu⟩ := lamIs_spec C.hty hD hctx hp his
  have hcalled := called_of_reachedIn C hctx hJ hp hre
  rw [hcall] at hcalled
  subst hxs
  exact lamCode_assumed C.hO C.hty C.hS C.hP hctx.wf hctx.calls hh hq hg hpar
    (Called.congr_head hcalled hu) (kSound_under_prem C.hty hctx hp) has hnb

theorem argLeaf_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {q : LamCode} {tys : List TypeBinding} {vars : List Binding}
    (hE : q.EnvOk D M tys vars) {prem : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true) {T : Ty} {u : SmtTerm}
    (h : argLeafB p J D S prem q T u = true) :
    ∃ v, HasV D v T ∧ __smtx_model_eval M u = trV D v := by
  simp only [argLeafB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with (⟨⟨⟨hk, hnr⟩, hv⟩, ht⟩ | ⟨z, -, hu, hz⟩) | ⟨⟨s, hs, hsT, hsu⟩, hre⟩
  · simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
    obtain ⟨h1, h2⟩ := C.hty.1 M u hctx.wf hv.1
    exact typed_invB (dataOk_of_check hD) (fragTy_of_kind (foData_of_check hD) hk) hnr (h1.trans ht) h2
  · split at hz
    · next T' hT' =>
      cases tyEqB_eq hz
      obtain ⟨v, hv, hm⟩ := hE.val _ _ hT'
      exact ⟨v, hE.ty _ _ hT' v hv, by rw [hu, hm]⟩
    · cases hz
  · obtain ⟨s', hs', us, vs, hc, hus, hvs, n, a, hres⟩ := called_of_reachedIn C hctx hJ hp hre
    rw [hc, smtHead_uconst_spine] at hsu
    cases sig_eq_of_name C.hS.nodup hs' hs (nm_inj (uconst_inj hsu))
    refine ⟨a, tyEqB_eq hsT ▸ sres_hasV C.hO C.hty C.hS C.hP hs hvs hres, ?_⟩
    rw [hc, eval_spine _ _ _ rfl, hus]
    exact eval_of_sres hctx.calls hs hvs hres

theorem argVal_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {q : LamCode} {tys : List TypeBinding} {vars : List Binding}
    (hE : q.EnvOk D M tys vars) {prem : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true) {T : Ty} {u : SmtTerm}
    (h : argValB p J D S prem q T u = true) :
    ∃ v, HasV D v T ∧ __smtx_model_eval M u = trV D v := by
  simp only [argValB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨hT, hv⟩, ht⟩, h⟩
  · exact argLeaf_sound C hD hctx hJ hE hp h
  obtain rfl := tyBeq_eq _ _ hT
  simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
  refine ratV_hasV (ratB_ok (fun c hc => ?_) h) ((C.hty.1 M u hctx.wf hv.1).1.trans ht)
  obtain ⟨v, hv, he⟩ := argLeaf_sound C hD hctx hJ hE hp (List.mem_filter.mp hc).2
  obtain ⟨x, rfl⟩ := hasV_real hv
  exact .inr (.inr ⟨x, by simp [he, trV, ratOf_num_den, native_rat_to_real]⟩)

theorem argVals_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {q : LamCode} {tys : List TypeBinding} {vars : List Binding}
    (hE : q.EnvOk D M tys vars) {prem : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true) :
    ∀ {xs : List (Id × Ty)} {us : List SmtTerm}, xs.length = us.length →
      ((xs.zip us).all fun a => argValB p J D S prem q a.1.2 a.2) = true →
      ∃ ws, List.Forall₂ (fun u x => HasV D u x.2) ws xs ∧
        us.map (__smtx_model_eval M) = ws.map (trV D)
  | [], [], _, _ => ⟨[], .nil, rfl⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, u :: us, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ws, h1, h2⟩ := argVals_sound C hD hctx hJ hE hp (by simpa using hl) h.2
    obtain ⟨v, hv, hm⟩ := argVal_sound C hD hctx hJ hE hp h.1
    exact ⟨v :: ws, .cons hv h1, by simp only [List.map_cons, hm, h2]⟩

theorem failCall_spec [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) : CallSpec G O P D S (failCall r D S) :=
  failK_spec C.hO C.hty C.hS C.hP (B := failBodies r)
    (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨he, hr⟩ := List.mem_filter.mp he
      exact ⟨(C.hEB e he).1, hasBody_of_unfolds (C.hEB e he).2.1 hr,
        (C.hEB e he).2.2.1⟩)
    ((funEqs r).length + 1)

theorem lamFailAt_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {q : LamCode} (hq : q.FailsAs G O P D S M) {prem lhs rhs : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : lamFailAtB p J r D S prem lhs rhs q = true) :
    __smtx_model_eval M (.eq lhs rhs) = SmtValue.Boolean true := by
  unfold lamFailAtB at h
  split at h
  swap
  · cases h
  next u us _ =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨his, hpar⟩, sF, hsF, ⟨hfail, htys⟩, hlhs⟩, hlen⟩, hargs⟩, hft⟩ := h
  split at hft
  swap
  · cases hft
  next ft hftm =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hft
  obtain ⟨hnb, hrhs⟩ := hft
  have hrhs : __smtx_model_eval M rhs = __smtx_model_eval M (substSmt (q.subst D us) ft) := by
    rcases hrhs with rfl | hn
    · rfl
    · exact eval_same hctx C.hty (kSound_under_prem C.hty hctx hp) hn
  obtain ⟨hg, ⟨c, C', xs, s, hh, hxs⟩, -, hu⟩ := lamIs_spec C.hty hD hctx hp his
  subst hxs
  obtain ⟨vars, hE, -⟩ := hq hg
  obtain ⟨ws, hws, hus⟩ := argVals_sound C hD hctx hJ hE hp hlen hargs
  obtain ⟨b, h1, h2⟩ := lamCode_fails C.hO C.hty C.hS C.hP hctx.wf hctx.calls hh hq hg hpar hsF
    hfail (by rw [tysEqB_eq htys, hh.params]; rfl) hws trivial hus (failCall_spec C) hftm hnb
  refine eval_eq_of_eq ?_
  rw [hrhs, h2, ← h1, hlhs, eval_spine _ _ _ rfl, eval_spine _ _ _ rfl]
  simp only [List.map_cons, hu]

theorem lamTwin_spec (hS : SigOk D S) {q1 q2 : LamCode} (h : lamTwinB q1 q2 = true)
    {c1 c2 : Id} {C1 C2 : Ty} {xs ys : List (Id × Ty)} {s1 s2 : Sig}
    (h1 : LamHead D S q1 c1 C1 xs s1) (h2 : LamHead D S q2 c2 C2 ys s2) :
    LamTwin D S q1 q2 xs := by
  simp only [lamTwinB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hsp⟩, hb⟩, hctx⟩ := h
  simp only [lamSigSplit, h1.params, h2.params, Bool.and_eq_true] at hsp
  cases tyBeq_eq _ _ hsp.1
  cases paramsTyBeq_eq _ _ hsp.2
  cases sig_eq_of_name hS.nodup h1.mem h2.mem (by rw [h1.name, h2.name, hn])
  refine ⟨⟨c1, c2, _, _, h1, h2⟩, exprBeq_eq _ _ hb, fun z hz => ?_⟩
  have := List.all_eq_true.mp hctx z (by rw [LamCode.lamPars, h1.params]; exact hz)
  split at this
  · next T1 T2 hT1 hT2 => exact ⟨T1, hT1, by rw [hT2, tyBeq_eq _ _ this]⟩
  · cases this

/-- The code of a lambda in the models: the variables that it captures have values. -/
def LamCode.Valued (D : List Data) (q : LamCode) (M : SmtModel) : Prop :=
  __smtx_model_eval M q.guard = SmtValue.Boolean true →
    ∀ z T, q.ctx.lookup z = some T → ∃ v, __smtx_model_eval M (q.term D z T) = trV D v

theorem LamCode.Runs.valued {q : LamCode} {M : SmtModel} (h : q.Runs G O P D S M) :
    q.Valued D M := fun hg z T hz => by
  obtain ⟨tys, vars, hE, -⟩ := h hg
  obtain ⟨v, -, hv⟩ := hE.val z T hz
  exact ⟨v, hv⟩

theorem sameCaps_sound {M : SmtModel} {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {q1 q2 : LamCode} (hV : q2.Valued D M)
    (hg : __smtx_model_eval M q2.guard = SmtValue.Boolean true)
    (h : sameCapsB K D q1 q2 = true) : q1.SameCaps D q2 q1.lamPars M := by
  intro z hz T hT1 hT2
  have := List.all_eq_true.mp h z hz
  rw [hT1] at this
  obtain ⟨v, hv⟩ := hV hg z T hT2
  exact eval_eq_of_termEqIn_left hK this (by rw [hv]; exact trV_ne_regLanV D v)

theorem lamSameAt_sound (hty : LogosTyping) (hS : SigOk D S) (hD : dataCheck D = true)
    {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {qs : List LamCode}
    {E : LamCode → LamCode → Bool} (hV : ∀ q ∈ qs, q.Valued D M) (hs : LamsSame D S qs E M) {q1 q2 : LamCode} (hq1 : q1 ∈ qs)
    (hq2 : q2 ∈ qs) (hE : E q1 q2 = true) {prem lhs rhs : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true) {K : List (SmtTerm × Bool)}
    (hK : KSound M K) (h1 : lamIsB p D S prem lhs q1 = true) (h2 : lamIsB p D S prem rhs q2 = true)
    (ht : lamTwinB q1 q2 = true) (hc : sameCapsB K D q1 q2 = true) :
    __smtx_model_eval M (.eq lhs rhs) = SmtValue.Boolean true := by
  obtain ⟨hg1, ⟨c1, C1, xs, s1, hh1, rfl⟩, -, hu1⟩ := lamIs_spec hty hD hctx hp h1
  obtain ⟨hg2, ⟨c2, C2, ys, s2, hh2, -⟩, -, hu2⟩ := lamIs_spec hty hD hctx hp h2
  refine eval_eq_of_eq ?_
  rw [hu1, hu2]
  exact hs q1 hq1 q2 hq2 hE hg1 hg2 _ (lamTwin_spec hS ht hh1 hh2)
    (sameCaps_sound hK (hV q2 hq2) hg2 hc)

theorem lamIffAt_sound (hty : LogosTyping) (hS : SigOk D S) (hD : dataCheck D = true)
    {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {qs : List LamCode}
    {E : LamCode → LamCode → Bool} (hV : ∀ q ∈ qs, q.Valued D M) (hs : LamsSame D S qs E M) (ha : LamsApart D S qs M)
    {q1 q2 : LamCode} (hq1 : q1 ∈ qs) (hq2 : q2 ∈ qs) (hE : E q1 q2 = true) {prem eqs lhs rhs : SmtTerm}
    (hp : __smtx_model_eval M prem = SmtValue.Boolean true)
    (hb : __smtx_typeof eqs = SmtType.Bool) (hb' : __smtx_typeof (.eq lhs rhs) = SmtType.Bool)
    (h : lamIffAtB p D S prem eqs lhs rhs q1 q2 = true) :
    __smtx_model_eval M (.eq eqs (.eq lhs rhs)) = SmtValue.Boolean true := by
  simp only [lamIffAtB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, ht⟩, hc⟩, he⟩ := h
  have hK := kSound_under_prem hty hctx hp
  refine eval_iff_of hty hctx.wf hb hb' ⟨fun heqs => ?_, fun heq => ?_⟩
  · refine lamSameAt_sound hty hS hD hctx hV hs hq1 hq2 hE hp (fun k hk => ?_) h1 h2 ht hc
    rcases List.mem_append.mp hk with hk | hk
    · exact hK k hk
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      exact eval_of_conjuncts heqs c hc
  · obtain ⟨hg1, ⟨c1, C1, xs, s1, hh1, rfl⟩, -, hu1⟩ := lamIs_spec hty hD hctx hp h1
    obtain ⟨hg2, ⟨c2, C2, ys, s2, hh2, -⟩, hne, hu2⟩ := lamIs_spec hty hD hctx hp h2
    have hcode := eval_eq_true_eq heq (by rw [hu2]; exact hne)
    rw [hu1, hu2] at hcode
    have hcaps := ha.caps q1 hq1 q2 hq2 hg1 hg2 _ (lamTwin_spec hS ht hh1 hh2) hcode
    refine conjuncts_eval hty hctx.wf hb fun c hc => ?_
    have := List.all_eq_true.mp he c hc
    simp only [Bool.or_eq_true] at this
    rcases this with h | h
    · exact eval_of_termTrueIn hK hp h
    split at h
    swap
    · cases h
    next a b hab =>
    rw [asEq_eq hab]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with rfl | ⟨z, -, ⟨hz, hocc⟩, h⟩
    · exact eval_eq_of_eq rfl
    split at h
    swap
    · cases h
    next T1 T2 hT1 hT2 =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hT, h⟩ := h
    cases tyBeq_eq _ _ hT
    have hz' : z ∉ q1.lamPars.map Prod.fst := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at hz
      cases hz
    have hcap := hcaps z T1 hz' hocc hT1 hT2
    obtain ⟨v1, hv1⟩ := hV q1 hq1 hg1 z T1 hT1
    obtain ⟨v2, hv2⟩ := hV q2 hq2 hg2 z T1 hT2
    have hn1 := fun r => hv1 ▸ trV_ne_regLanV D v1 r
    have hn2 := fun r => hv2 ▸ trV_ne_regLanV D v2 r
    refine eval_eq_of_eq ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [eval_eq_of_termEqIn_left hK h1 hn1, eval_eq_of_termEqIn_left hK h2 hn2, hcap]
    · rw [eval_eq_of_termEqIn_left hK h1 hn2, eval_eq_of_termEqIn_left hK h2 hn1, hcap]

theorem lamDiffAt_sound (hty : LogosTyping) (hD : dataCheck D = true)
    {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) {qs : List LamCode}
    (ha : LamsApart D S qs M) {q1 q2 : LamCode} (hq1 : q1 ∈ qs) (hq2 : q2 ∈ qs)
    {prem lhs rhs : SmtTerm} (hp : __smtx_model_eval M prem = SmtValue.Boolean true)
    (h : lamDiffAtB p D S prem lhs rhs q1 q2 = true) :
    __smtx_model_eval M (.not (.eq lhs rhs)) = SmtValue.Boolean true := by
  simp only [lamDiffAtB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  obtain ⟨hg1, ⟨c1, C1, xs, s1, hh1, -⟩, -, hu1⟩ := lamIs_spec hty hD hctx hp h1
  obtain ⟨hg2, ⟨c2, C2, ys, s2, hh2, -⟩, hne, hu2⟩ := lamIs_spec hty hD hctx hp h2
  simp only [lamSigSplit, hh1.params, hh2.params, Bool.and_eq_true] at h
  cases tyBeq_eq _ _ h.1
  refine eval_not_eq_of (by rw [hu2]; exact hne) ?_
  rw [hu1, hu2]
  exact ha.codes q1 hq1 q2 hq2 hg1 hg2 _ _ _ _ _ _ _ hh1 hh2 fun _ => pairExprIsNone_eq _ _ _ h.2

/-- The clauses of `lamFailClauses` hold where the applications of the lambdas fail exactly where
their bodies do. -/
theorem lamFailClauses_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {p : Paths}
    {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {qs : List LamCode} (hqs : ∀ q ∈ qs, q.FailsAs G O P D S M) :
    ∀ c ∈ lamFailClauses r p J D S qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold lamFailClauses at hc
  split at hc
  · cases hc
  next hD =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hD
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
  split at hc
  swap
  · cases hc
  split at hc
  swap
  · cases hc
  obtain ⟨_, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨lhs, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
  unfold lamFailClause? at hc
  split at hc
  swap
  · cases hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next h =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases hc
  exact eval_imp_of C.hty hctx.wf h.2 fun hp => lamFailAt_sound C hD.2 hctx hJ (hqs q hq) hp h.1

/-! ## The rules -/

/-- What the hypotheses of a rule about lambdas give in the models that the rule is about. -/
theorem lamCtx (C : RulesCtx G O P D S Γ env r Rf) {t : Term} {assums : List Term}
    (hsub : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)), a ∈ assums)
    {M : SmtModel} (hI : Intended G O P D S Γ env r M) (hsat : Satisfies M assums) :
    Ctx G O P D S Γ env (pathsI r) M :=
  ctx_intended C.hty hI C.nodup (fun a ha => hsub a (List.mem_append_left _ ha)) hsat C.hbase C.hE C.halls

/-- The models of a rule satisfy the clauses of the steps. -/
theorem lamSat {t : Term} {assums : List Term}
    (hsub : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)), a ∈ assums)
    {M : SmtModel} (hsat : Satisfies M assums) : Satisfies M (extend r.base r.fresh) :=
  ⟨hsat.1, fun a ha => hsat.2 a (hsub a (List.mem_append_left _ ha))⟩

/-- **The unfolding of the lambdas `qs`**: in the models where the applications of their codes run
their bodies, the facts of `Unfold` about them and the assumptions of the bodies hold, at the calls
that `J` or the bodies of the lambdas give values to. -/
def lamUnfoldRule [G.Reads] (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) (Good : SmtModel → Prop)
    (vals : ∀ M, Intended G O P D S Γ env r M → Good M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (runs : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      ∀ q ∈ qs, q.Runs G O P D S M) : FactRule G O P D S Γ env r Rf where
  Good := Good
  keeps := keeps
  covers := fun t => dataCheck D && lamUnfoldB' (pathsI r) (lamCalls r (pathsI r) D S qs J) D S qs t
  sound := by
    intro C t h assums hsub M ⟨hI, hG⟩ hsat
    simp only [Bool.and_eq_true] at h
    have hctx := lamCtx C hsub hI hsat
    have hR := runs C M hI hG hctx.wf
    have hJ := inv_lamCalls C hctx (vals M hI hG (lamSat hsub hsat)) hR
    refine impB_sound C.hty hctx.wf h.2 fun prem conc hp hb hat => ?_
    simp only [Bool.or_eq_true, List.any_eq_true] at hat
    rcases hat with hat | ⟨q, hq, hat⟩
    · split at hat
      · next lhs rhs hu =>
        obtain ⟨q, hq, hat⟩ := List.any_eq_true.mp hat
        have := lamUnfoldAt_sound C h.1 hctx hJ (hR q hq) hp hat
        rcases unfoldConc_eq hu with rfl | ⟨g, rfl⟩
        · exact this
        · exact eval_imp_of C.hty hctx.wf hb fun _ => this
      · cases hat
    · exact lamAssumesAt_sound C h.1 hctx hJ (hR q hq) hp hat

/-- **What the lambdas `qs` make unreachable**: in the models where the applications of the codes run
the bodies, a guard under which evaluation goes through an assumption that is false doesn't hold. -/
def lamUnreachRule [G.Reads] (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) (Good : SmtModel → Prop)
    (vals : ∀ M, Intended G O P D S Γ env r M → Good M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (runs : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      ∀ q ∈ qs, q.Runs G O P D S M) : FactRule G O P D S Γ env r Rf where
  Good := Good
  keeps := keeps
  covers := fun t => dataCheck D &&
    impB (fun prem _ => lamUnreachB (pathsI r) (lamCalls r (pathsI r) D S qs J) D S qs prem) t
  sound := by
    intro C t h assums hsub M ⟨hI, hG⟩ hsat
    simp only [Bool.and_eq_true] at h
    have hctx := lamCtx C hsub hI hsat
    have hR := runs C M hI hG hctx.wf
    have hJ := inv_lamCalls C hctx (vals M hI hG (lamSat hsub hsat)) hR
    refine impB_sound C.hty hctx.wf h.2 fun prem conc hp hb hat => ?_
    have hK := kSound_under_prem C.hty hctx hp
    exfalso
    have key : ∀ {ψ : SmtTerm}, red ((pathsI r).under prem) ψ = .Boolean false →
        __smtx_model_eval M ψ = SmtValue.Boolean true → False := fun {ψ} hr ht => by
      have := eval_red C.hty hctx.wf hK ψ
      rw [hr, ht] at this
      simp [__smtx_model_eval] at this
    simp only [lamUnreachB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hat
    rcases hat with ⟨j, -, hat⟩ | ⟨j, -, e, -, -, ψ, -, hr, ha⟩
    · split at hat
      · simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hat
        obtain ⟨q, hq, -, ψ, -, hr, ha⟩ := hat
        exact key hr (lamAssumesAt_sound C h.1 hctx hJ (hR q hq) hp ha)
      · cases hat
    · have := assumed_sound C.hO C.hty C.hS C.hP hctx C.hEB hJ ha
      rcases imp_true (by simpa only [__smtx_model_eval] using this) with h | h
      · rw [hp] at h; cases h
      · exact key hr h

/-- **The failures of the applications of the lambdas `qf`**, in the models where these fail
exactly where the bodies do, and where the applications of the lambdas `qs` run their bodies. -/
def lamFailRule [G.Reads] (qs qf : List LamCode) (J : List (SmtTerm × SmtTerm)) (Good : SmtModel → Prop)
    (vals : ∀ M, Intended G O P D S Γ env r M → Good M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (fails : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      (∀ q ∈ qs, q.Runs G O P D S M) ∧ ∀ q ∈ qf, q.FailsAs G O P D S M) : FactRule G O P D S Γ env r Rf where
  Good := Good
  keeps := keeps
  covers := fun t => dataCheck D && lamFailB r (pathsI r) (lamCalls r (pathsI r) D S qs J) D S qf t
  sound := by
    intro C t h assums hsub M ⟨hI, hG⟩ hsat
    simp only [Bool.and_eq_true] at h
    have hctx := lamCtx C hsub hI hsat
    obtain ⟨hR, hF⟩ := fails C M hI hG hctx.wf
    refine impB_sound C.hty hctx.wf h.2 fun prem conc hp hb hat => ?_
    split at hat
    · next lhs rhs he =>
      obtain ⟨q, hq, hat⟩ := List.any_eq_true.mp hat
      rw [asEq_eq he]
      exact lamFailAt_sound C h.1 hctx (inv_lamCalls C hctx (vals M hI hG (lamSat hsub hsat)) hR) (hF q hq) hp hat
    · cases hat

/-- The equation that `φ` guards with the definitions of the constants of the steps in its sides, such
as of those that name the lambdas of the body of a function. -/
def _root_.Inox.Bridge.Paths.normEq (p : Paths) : SmtTerm → SmtTerm
  | .imp g (.eq a b) => .imp g (.eq (p.norm a) (p.norm b))
  | .imp g (.imp h (.eq a b)) => .imp g (.imp h (.eq (p.norm a) (p.norm b)))
  | φ => φ

theorem eval_normEq {p : Paths} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M) (hty : LogosTyping)
    (φ : SmtTerm) : __smtx_model_eval M (p.normEq φ) = __smtx_model_eval M φ := by
  unfold Inox.Bridge.Paths.normEq
  split
  · next g a b =>
    show __smtx_model_eval_imp _ (__smtx_model_eval_eq (__smtx_model_eval M (p.norm a))
      (__smtx_model_eval M (p.norm b))) = _
    rw [eval_norm hctx hty, eval_norm hctx hty]
    rfl
  · next g h a b =>
    show __smtx_model_eval_imp _ (__smtx_model_eval_imp _ (__smtx_model_eval_eq
      (__smtx_model_eval M (p.norm a)) (__smtx_model_eval M (p.norm b)))) = _
    rw [eval_norm hctx hty, eval_norm hctx hty]
    rfl
  · rfl

/-- What the certificate says of the calls `J` that evaluation goes through: that a function's call
is the value of its body, the assumptions of the body, and that evaluation doesn't get where these
fail. -/
def callFactsB (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (φ : SmtTerm) : Bool :=
  guardedEq p.eqs J φ || p.unreach D S J φ || p.assumed D S J φ ||
    guardedEq p.eqs J (p.normEq φ)

/-- **The unfolding of the functions that the bodies of the lambdas `qs` call**: in the models where
the applications of the codes run the bodies, evaluation goes through these calls. -/
def lamCallRule [G.Reads] (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) (Good : SmtModel → Prop)
    (vals : ∀ M, Intended G O P D S Γ env r M → Good M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (runs : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      ∀ q ∈ qs, q.Runs G O P D S M) : FactRule G O P D S Γ env r Rf where
  Good := Good
  keeps := keeps
  covers := fun t => callFactsB (pathsI r) (lamCalls r (pathsI r) D S qs J) D S (__eo_to_smt t)
  sound := by
    intro C t h assums hsub M ⟨hI, hG⟩ hsat
    have hctx := lamCtx C hsub hI hsat
    have hJ := inv_lamCalls C hctx (vals M hI hG (lamSat hsub hsat)) (runs C M hI hG hctx.wf)
    have hTW := C.hTW
    simp only [callFactsB, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact guardedEq_sound C.hO C.hty C.hS C.hP hctx hJ h
    · exact unreach_sound C.hO hTW C.hty C.hS C.hP C.hEnv hctx hJ h
    · exact assumed_sound C.hO C.hty C.hS C.hP hctx C.hEB hJ h
    · exact (eval_normEq hctx C.hty _).symm.trans
        (guardedEq_sound C.hO C.hty C.hS C.hP hctx hJ h)

/-- **The equality of the lambdas `qs` that `E` pairs, with equal captured variables**, in the models
where these have one code. -/
def lamSameRule (qs : List LamCode) (E : LamCode → LamCode → Bool) (Good : SmtModel → Prop)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (same : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      (∀ q ∈ qs, q.Valued D M) ∧ LamsSame D S qs E M) : FactRule G O P D S Γ env r Rf where
  Good := Good
  keeps := keeps
  covers := fun t => dataCheck D && lamSameB (pathsI r) D S qs E t
  sound := by
    intro C t h assums hsub M ⟨hI, hG⟩ hsat
    simp only [Bool.and_eq_true] at h
    have hctx := lamCtx C hsub hI hsat
    obtain ⟨hV, hs⟩ := same C M hI hG hctx.wf
    refine impB_sound C.hty hctx.wf h.2 fun prem conc hp hb hat => ?_
    split at hat
    · next lhs rhs he =>
      simp only [List.any_eq_true, lamSameAtB, Bool.and_eq_true] at hat
      obtain ⟨q1, hq1, q2, hq2, hqE, ⟨⟨h1, h2⟩, ht⟩, hc⟩ := hat
      rw [asEq_eq he]
      exact lamSameAt_sound C.hty C.hS h.1 hctx hV hs hq1 hq2 hqE hp
        (kSound_under_prem C.hty hctx hp) h1 h2 ht hc
    · cases hat

/-- **The comparison of the lambdas `qs` by their closures**, in the models where the coding of
these lambdas is injective. -/
def lamApartRule (qs : List LamCode) (E : LamCode → LamCode → Bool) (Good : SmtModel → Prop)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (apart : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      (∀ q ∈ qs, q.Valued D M) ∧ LamsSame D S qs E M ∧ LamsApart D S qs M) :
    FactRule G O P D S Γ env r Rf where
  Good := Good
  keeps := keeps
  covers := fun t => dataCheck D && lamApartB (pathsI r) D S qs E t
  sound := by
    intro C t h assums hsub M ⟨hI, hG⟩ hsat
    simp only [Bool.and_eq_true] at h
    have hctx := lamCtx C hsub hI hsat
    obtain ⟨hV, hs, ha⟩ := apart C M hI hG hctx.wf
    refine impB_sound C.hty hctx.wf h.2 fun prem conc hp hb hat => ?_
    simp only [Bool.or_eq_true] at hat
    rcases hat with hat | hat
    · split at hat
      swap
      · cases hat
      next a b he =>
      rw [asEq_eq he] at hb ⊢
      simp only [Bool.or_eq_true] at hat
      rcases hat with hat | hat
      · split at hat
        swap
        · cases hat
        next lhs rhs he' =>
        obtain ⟨q1, hq1, hat⟩ := List.any_eq_true.mp hat
        obtain ⟨q2, hq2, hat⟩ := List.any_eq_true.mp hat
        obtain ⟨hqE, hat⟩ := Bool.and_eq_true_iff.mp hat
        rw [asEq_eq he'] at hb ⊢
        have hb2 := typeof_eq_eq_bool hb
        exact lamIffAt_sound C.hty C.hS h.1 hctx hV hs ha hq1 hq2 hqE hp hb2.1 hb2.2 hat
      · split at hat
        swap
        · cases hat
        next lhs rhs he' =>
        obtain ⟨q1, hq1, hat⟩ := List.any_eq_true.mp hat
        obtain ⟨q2, hq2, hat⟩ := List.any_eq_true.mp hat
        obtain ⟨hqE, hat⟩ := Bool.and_eq_true_iff.mp hat
        rw [asEq_eq he'] at hb ⊢
        have hb2 := typeof_eq_eq_bool' hb
        have hiff := lamIffAt_sound C.hty C.hS h.1 hctx hV hs ha hq1 hq2 hqE hp hb2.1 hb2.2 hat
        exact eval_eq_symm_of (fun r hr => by
          obtain ⟨x, hx⟩ := eval_bool C.hty hctx.wf hb2.2
          rw [hx] at hr
          cases hr) hiff
    · split at hat
      swap
      · cases hat
      next e hn =>
      split at hat
      swap
      · cases hat
      next lhs rhs he =>
      obtain ⟨q1, hq1, hat⟩ := List.any_eq_true.mp hat
      obtain ⟨q2, hq2, hat⟩ := List.any_eq_true.mp hat
      rw [asNot_eq hn, asEq_eq he]
      exact lamDiffAt_sound C.hty h.1 hctx ha hq1 hq2 hp hat

/-- What the codes of the lambdas `qs` mean in the model `M`: their applications run the bodies of
the lambdas, those of `qf` fail where the bodies do, and lambdas that `E` pairs, with the same
captured values, have one code. It says
nothing of how the codes of function values are chosen: neither that a code has one function value
nor that lambdas with other closures have other codes. -/
structure LamsMean (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (qs qf : List LamCode) (E : LamCode → LamCode → Bool) (M : SmtModel) : Prop where
  runs : ∀ q ∈ qs, q.Runs G O P D S M
  fails : ∀ q ∈ qf, q.FailsAs G O P D S M
  same : LamsSame D S qs E M

/-- **The lambda rules**: in the models where the codes of the lambdas `qs` have their meaning
(`LamsMean`), the unfoldings of their applications hold, with the assumptions of their bodies, what
fails of the lambdas `qf` is what the bodies fail at, and lambdas that `E` pairs, with the same
captured values, are equal. The parameters, the results and the captured variables have any type. The
functions that the bodies call unfold too, and nothing holds where evaluation would go through an
assumption that is false. -/
def lamRule [G.Reads] (qs qf : List LamCode) (E : LamCode → LamCode → Bool) (J : List (SmtTerm × SmtTerm))
    (Good : SmtModel → Prop)
    (vals : ∀ M, Intended G O P D S Γ env r M → Good M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (keeps : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (meaning : RulesCtx G O P D S Γ env r Rf → ∀ M, Intended G O P D S Γ env r M → Good M →
      model_wf M →
      LamsMean G O P D S qs qf E M) : FactRule G O P D S Γ env r Rf :=
  (lamUnfoldRule qs J Good vals keeps fun C M hI hG hw => (meaning C M hI hG hw).runs).or
    ((lamCallRule qs J Good vals keeps fun C M hI hG hw => (meaning C M hI hG hw).runs).or
    ((lamFailRule qs qf J Good vals keeps fun C M hI hG hw =>
        ⟨(meaning C M hI hG hw).runs, (meaning C M hI hG hw).fails⟩).or
    ((lamSameRule qs E Good keeps fun C M hI hG hw =>
        ⟨fun q hq => ((meaning C M hI hG hw).runs q hq).valued, (meaning C M hI hG hw).same⟩).or
      (lamUnreachRule qs J Good vals keeps fun C M hI hG hw => (meaning C M hI hG hw).runs))))

/-- The lambdas that the rules know of a query: those whose applications run their bodies, those
whose applications also fail where their bodies do, and which pairs come from one lambda. -/
structure LamTab where
  run : List LamCode
  fail : List LamCode
  same : LamCode → LamCode → Bool

/-- What the codes of the lambdas of `T` mean in the model `M`. -/
abbrev LamTab.Means (T : LamTab) (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (S : List Sig) (M : SmtModel) : Prop :=
  LamsMean G O P D S T.run T.fail T.same M

/-- The facts of `lamRule` about the lambdas of `T`, from the paths `p` of the certificate `r` and the
calls `J` that have values (`lamCalls`). -/
def lamFactsB (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (T : LamTab) (t : Term) : Bool :=
  !T.run.isEmpty && ((dataCheck D && lamUnfoldB' p J D S T.run t) ||
    (callFactsB p J D S (__eo_to_smt t) ||
      ((dataCheck D && lamFailB r p J D S T.fail t) || ((dataCheck D && lamSameB p D S T.run T.same t) ||
        (dataCheck D && impB (fun prem _ => lamUnreachB p J D S T.run prem) t)))))

/-- What the failures of the applications of the lambdas of `T` are (`lamFailClauses`), in the
intended models where their codes have their meaning. -/
theorem holds_lamFailClauses [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {T : LamTab} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hT : T.Means G O P D S M)
    (hsat : Satisfies M (extend r.base r.fresh)) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) :
    ∀ c ∈ lamFailClauses r (pathsI r) (lamCalls r (pathsI r) D S T.run J) D S T.fail,
      __smtx_model_eval M c = SmtValue.Boolean true :=
  have hctx := ctx_intended C.hty hI C.nodup (fun _ h => h) hsat C.hbase C.hE C.halls
  lamFailClauses_sound C hctx (inv_lamCalls C hctx hJ hT.runs) hT.fails

/-- **The facts about lambdas hold in the intended models** where their codes have their meaning, and
where the guards of `J` imply that its calls have values. -/
theorem holds_lamFactsB [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {T : LamTab}
    {J : List (SmtTerm × SmtTerm)} {K : SmtModel → Prop} (hKp : ∀ st ∈ r.fresh, KeepsConst K st.const)
    (vals : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      Inv G O P D S M J)
    (hT : ∀ M, Intended G O P D S Γ env r M → K M → model_wf M → T.Means G O P D S M) {t : Term}
    (h : lamFactsB r (pathsI r) (lamCalls r (pathsI r) D S T.run J) D S T t = true) {assums : List Term}
    (hsub : ∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
      a ∈ assums) : Holds (fun M => Intended G O P D S Γ env r M ∧ K M) assums t := by
  simp only [lamFactsB, Bool.and_eq_true] at h
  exact fun M hM hsat => (lamRule T.run T.fail T.same J K vals
    hKp fun _ M hM hK hw => hT M hM hK hw).sound C t h.2 assums hsub M
      ⟨hM.1, hM.2, hM.2, hM.2, hM.2, hM.2⟩ hsat

end Sound

end Inox.Rules
