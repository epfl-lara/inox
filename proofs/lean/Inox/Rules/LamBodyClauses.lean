/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamRule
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
# The bodies of lambdas as clauses

A fact of `Unfold` may state the body of a lambda in other terms than the input: the solver's lambdas
compare function values, which those of the input compare by their applications (`Inox.pointCompares`).
Such a fact isn't the body with the arguments in place (`lamUnfoldB'`), but it follows from what this is
equal to (`lamBodyClauses`) and from what the query says of the comparisons.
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

/-- The clause `(=> prem (= lhs b))` of the application `lhs` under `prem` of the lambda of `q`, where
`b` is its body at the arguments, if `lamUnfoldAtB` accepts it. -/
def lamBodyClause? (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig)
    (prem lhs : SmtTerm) (q : LamCode) : Option SmtTerm :=
  let b := substSmt (q.subst D (smtArgs lhs).tail) (q.bodyT D S)
  if lamUnfoldAtB p J D S prem lhs b q && decide (__smtx_typeof (.imp prem (.eq lhs b)) = SmtType.Bool) then
    some (.imp prem (.eq lhs b)) else none

/-- The applications in the guards of the facts of `r`, such as those in the terms that two lambdas capture, in the
fact that they are equal where these are. -/
def guardApps (r : TermSteps) : List SmtTerm :=
  (r.facts.flatMap fun t => match asImp (__eo_to_smt t) with
    | some (prem, _) => (appTerms prem).filter fun c => !(smtArgs c).isEmpty
    | none => []).uniqT

/-- The applications in the terms `ts` and in the definitions of the constants in these, up to `n` definitions
deep: an argument of a constructor may be a constant that the application of a lambda defines. -/
def appsThrough (p : Paths) : Nat → List SmtTerm → List SmtTerm
  | 0, ts => ts.flatMap appTerms
  | n + 1, ts =>
    let us := ts.flatMap subterms
    let ds := (p.defs.filter fun d => us.contains d.1).map (·.2)
    ts.flatMap appTerms ++ if ds.isEmpty then [] else appsThrough p n ds

/-- The arguments of the calls of `J`, without the function values that these apply. -/
def askedArgs (J : List (SmtTerm × SmtTerm)) : List (List SmtTerm) :=
  ((J.map fun j => (smtArgs j.2).tail).filter (!·.isEmpty)).eraseDups

/-- The applications of `cs` at arguments of `as`, those of calls (`askedArgs`). For others, only following the evaluation
of the query could tell that they are called, which takes long. -/
def askedIn (as : List (List SmtTerm)) (cs : List SmtTerm) : List SmtTerm :=
  cs.filter fun c => as.contains (smtArgs c).tail

/-- The applications in the right sides of the clauses `cs` of equations. -/
def bodyApps (cs : List SmtTerm) : List SmtTerm :=
  ((cs.flatMap fun | .imp _ (.eq _ b) => appTerms b | _ => []).uniqT).filter fun c => !(smtArgs c).isEmpty

/-- What the bodies of the lambdas `qs` are at the applications that a fact of `r` unfolds to a term that
isn't the body (`lamUnfoldAtB`), at the applications in this term, in the definitions of its constants, such as
that of the lambda that Inox makes of a part of the body, and in these bodies, if they may be called (`askedIn`), and at those
of `guardApps`. -/
def lamBodyClauses (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (qs : List LamCode) : List SmtTerm :=
  if qs.isEmpty || !dataCheck D then [] else
  let as := askedArgs J
  (r.facts.flatMap fun t => match asImp (__eo_to_smt t) with
    | some (prem, conc) => match unfoldConc conc with
      | some (lhs, rhs) =>
        if qs.any (lamUnfoldAtB p J D S prem lhs rhs) then [] else
          let cs := (lhs :: (appTerms rhs ++ askedIn as (appsThrough p 8 [rhs])).uniqT.filter fun c => !(smtArgs c).isEmpty).flatMap fun lhs =>
            qs.filterMap (lamBodyClause? p J D S prem lhs)
          cs ++ (askedIn as (bodyApps cs)).flatMap fun lhs => qs.filterMap (lamBodyClause? p J D S prem lhs)
      | none => []
    | none => []).uniqT ++
  ((guardApps r).flatMap fun lhs => qs.filterMap (lamBodyClause? p J D S (.Boolean true) lhs)).uniqT

/-- What `lamBodyClause?` gives for the application `lhs` under `prem` and each lambda of `hs`, which are given with the heads
of their applications, where `K` is what `prem` makes known. -/
def bodiesAt (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig) (hs : List (LamCode × SmtTerm))
    (K : Thunk (List (SmtTerm × Bool))) (prem lhs : SmtTerm) : List SmtTerm :=
  match smtArgs lhs with
  | u :: us => hs.filterMap fun q =>
    if decide (lhs = spine q.2 (u :: us)) && lamIsK p D S K prem u q.1 then lamBodyClause? p J D S prem lhs q.1 else none
  | [] => []

theorem bodiesAt_eq (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data) (S : List Sig) (qs : List LamCode)
    (prem lhs : SmtTerm) :
    bodiesAt p J D S (qs.map fun q => (q, q.head D)) (Thunk.mk fun _ => p.under prem) prem lhs =
      qs.filterMap (lamBodyClause? p J D S prem lhs) := by
  unfold bodiesAt
  split
  · next u us hu =>
    rw [List.filterMap_map]
    congr 1
    funext q
    simp only [Function.comp, lamIsK_eq]
    split
    · rfl
    next h =>
    rw [lamBodyClause?, ite_eq_right]
    intro h'
    rw [lamUnfoldAtB, hu] at h'
    simp only [Bool.and_eq_true] at h' h
    exact h h'.1.1.1.1.1
  · next hu =>
    symm
    rw [List.filterMap_eq_nil_iff]
    intro q _
    rw [lamBodyClause?, lamUnfoldAtB, hu]
    rfl

/-- `lamBodyClauses`, which reads the heads of the applications of the lambdas, and what each premise makes known, once. -/
def lamBodyClausesOnce (r : TermSteps) (p : Paths) (J : List (SmtTerm × SmtTerm)) (D : List Data)
    (S : List Sig) (qs : List LamCode) : List SmtTerm :=
  if qs.isEmpty || !dataCheck D then [] else
  let hs := qs.map fun q => (q, q.head D)
  let as := askedArgs J
  let T := Thunk.mk fun _ => p.under (.Boolean true)
  (r.facts.flatMap fun t => match asImp (__eo_to_smt t) with
    | some (prem, conc) => match unfoldConc conc with
      | some (lhs, rhs) =>
        let K := Thunk.mk fun _ => p.under prem
        if hs.any fun q => lamUnfoldAtH p J D S K prem lhs rhs q.1 q.2 then [] else
          let cs := (lhs :: (appTerms rhs ++ askedIn as (appsThrough p 8 [rhs])).uniqT.filter fun c => !(smtArgs c).isEmpty).flatMap fun lhs =>
            bodiesAt p J D S hs K prem lhs
          cs ++ (askedIn as (bodyApps cs)).flatMap fun lhs => bodiesAt p J D S hs K prem lhs
      | none => []
    | none => []).uniqT ++
  ((guardApps r).flatMap fun lhs => bodiesAt p J D S hs T (.Boolean true) lhs).uniqT

@[csimp] theorem lamBodyClauses_eq_once : @lamBodyClauses = @lamBodyClausesOnce := by
  funext r p J D S qs
  simp only [lamBodyClauses, lamBodyClausesOnce, bodiesAt_eq, lamUnfoldAtH_eq, List.any_map, Function.comp_def]

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

/-- The clauses of `lamBodyClauses` hold where the applications of the lambdas run their bodies. -/
theorem lamBodyClauses_sound [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {p : Paths}
    {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) {qs : List LamCode} (hqs : ∀ q ∈ qs, q.Runs G O P D S M) :
    ∀ c ∈ lamBodyClauses r p J D S qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold lamBodyClauses at hc
  split at hc
  · cases hc
  next hD =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hD
  have key : ∀ {prem lhs : SmtTerm}, c ∈ qs.filterMap (lamBodyClause? p J D S prem lhs) →
      __smtx_model_eval M c = SmtValue.Boolean true := by
    intro prem lhs hc
    obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
    unfold lamBodyClause? at hc
    dsimp only at hc
    split at hc
    swap
    · cases hc
    next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases hc
    exact eval_imp_of C.hty hctx.wf h.2 fun hp => lamUnfoldAt_sound C hD.2 hctx hJ (hqs q hq) hp h.1
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
    split at hc
    swap
    · cases hc
    split at hc
    swap
    · cases hc
    split at hc
    · cases hc
    exact (List.mem_append.mp hc).elim (fun hc => (List.mem_flatMap.mp hc).elim fun _ h => key h.2)
      fun hc => (List.mem_flatMap.mp hc).elim fun _ h => key h.2
  · obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hc)
    exact key hc

/-- What the bodies of the lambdas of `T` are (`lamBodyClauses`), in the intended models where their
codes have their meaning. -/
theorem holds_lamBodyClauses [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {T : LamTab} {M : SmtModel}
    (hI : Intended G O P D S Γ env r M) (hT : T.Means G O P D S M)
    (hsat : Satisfies M (extend r.base r.fresh)) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) :
    ∀ c ∈ lamBodyClauses r (pathsI r) (lamCalls r (pathsI r) D S T.run J) D S T.run,
      __smtx_model_eval M c = SmtValue.Boolean true :=
  have hctx := ctx_intended C.hty hI C.nodup (fun _ h => h) hsat C.hbase C.hE C.halls
  lamBodyClauses_sound C hctx (inv_lamCalls C hctx hJ hT.runs) hT.runs

end Sound

end Inox.Rules
