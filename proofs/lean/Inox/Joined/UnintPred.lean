/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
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
# The conclusions of the typings of the query

`Inox.TypedTerms.build` concludes that a term is of a refinement where the predicate holds, from the
negations of the predicate (`Inox.TypedTerms.negs`), which it only has for predicates of integers and
Booleans that call no uninterpreted functions: such a call may have no value, and then neither the
predicate nor its negation holds. Expressions of every type have values by `Inox.Joined.typeU_ok`:
where the functions of the input are total, also those that call uninterpreted functions at arguments
of the types of their parameters. `knownBuild` has the predicates that have a Boolean value so
(`boolT`), and the terms that hold values of their types (`typedAll`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query, where the conditions of `Inox.TypedTerms.build` don't hold. -/
def typsX [ByResults] (c : BuildSig) (ks : List SmtTerm) : List SmtTerm :=
  altsClauses c (buildStep c (build c 12)) ks

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the query,
of those that mention no variable (`typsX`) and of those that mention variables of the input
(`depTys`). -/
def typsXD [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (c : BuildSig) (ks : List SmtTerm) : List SmtTerm :=
  typsX c ks ++ (depTys R r L).flatMap fun (g, k, T, ctx) =>
    symClauses c (buildStep c (build c 12)) ks g k T ctx

/-- The clauses of `typsXD` hold in the models that agree with the evaluation, where the graph interprets
the typing symbols by `typingGS` and the terms `Y` hold values of their types. -/
theorem typsX_hold [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (R.CallsTyped O L.outer) (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals)
    {Y : List (List SmtTerm × TRef)} (hY : GHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M Y)
    (ks : List SmtTerm) :
    ∀ c ∈ typsXD R r L (knownBuild R r L V Y) ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hbl : Inox.TypedTerms.BoolsOk (dataOf r) O R.program (knownBuild R r L V Y).names
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (knownBuild R r L V Y).bools := fun _ _ _ _ h hc => boolT_ok hO hRsp hTW hit h hc
  have hkey := linkBuild_key (r := r) (V := V) (C := codesT O R.program (linkCd O R.program)) hO hTW codesT_plain hL.typed.inj.1
  have halts := buildStep_ok (c := knownBuild R r L V Y) hO hTW hty hw hS.data codesT_plain (fkOf_ok false _) hpr hbl
    (cmpTy_ok hO hTW) hkey hL.typed.syms hvals hG fnCodes_le hL.consts (hM.1 1)
    (build_ok hO hTW hty hw hS.data codesT_plain (fkOf_ok false _) hpr hbl (cmpTy_ok hO hTW) hkey hL.typed.syms hvals hG
      fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hY 12)
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact altsClauses_sound (c := knownBuild R r L V Y) hty hw hvals halts hY hG
      (fun _ h => fnCodes_none h) (fun _ _ _ _ _ hf h => ⟨mng_ty hf h, rfl⟩) (hM.1 1) ks t ht
  -- the types that mention variables of the input, which the graph reads at their values
  obtain ⟨⟨g, k, T, ctx⟩, hm, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨bs, E, hb, hGg, hE⟩ := depTys_ok hTW hM.2.1 hV hm
  exact symClauses_sound (c := knownBuild R r L V Y) hty hw hvals halts hY
    (CF := L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) hGg hb hE
    (fun _ h => fnCodes_none h) (fun _ h => by cases h) (hM.1 1) ks t ht

theorem typsXD_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (c : BuildSig) (ks : List SmtTerm) :
    typsXD { R with interps := is } r L c ks = typsXD R r L c ks := rfl

theorem knownBuild_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) (V : ValSig)
    (Y : List (List SmtTerm × TRef)) :
    knownBuild { R with interps := is } r L V Y = knownBuild R r L V Y := by
  have hb : linkBuild { R with interps := is } r L V = linkBuild R r L V := by
    unfold linkBuild
    rw [linkPredEval_interps]
    rfl
  simp only [knownBuild, hb, boolT_interps]

end Inox.Joined
