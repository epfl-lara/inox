/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CodeFails
public import Inox.Joined.TotalCalls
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
# The arguments of the codes of function values

An integer of the query is an argument of a parameter of function values only where it is the code of
one, so what the applications of codes are at arguments that are function values themselves depends
on the typings of these. The clauses `codeArgClauses` say it:

- an application of the code of a lambda fails exactly where the body of the lambda does, unless one
  of the conditions holds under which the terms of its arguments may not be codes of function values
  (`codeArgsAt`);
- under partial functions, the application of a function value that isn't of its type has a value at
  the arguments that the certificate names for it (`witValues`), as the results that the type
  excludes are values.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

/-- The conditions under which one of the terms `us` may not hold the lowering of an argument of the
function `h` of the link that applies codes, of the types `As` of the query, in several ways, given
the terms `gs`, each of its type unless one of its conditions holds. -/
def codeArgsAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig)
    (gs : List (List SmtTerm × TRef)) (h : Id) (As : List Ty) (us : List SmtTerm) : List (List SmtTerm) :=
  match L.appTy R h, (L.sig R).apps h with
  | some (.FunctionType Ts _), some (ks, _) =>
    let on := gs.filter fun g => us.any fun u => decide (g.2.z = u)
    let Gs := us.foldr (fun u Gs => (([] :: (on.filter fun g => decide (g.2.z = u)).map (·.1)).eraseDups.flatMap
      fun G => Gs.map (G ++ ·)).take altCap) [[]]
    Gs.flatMap fun G =>
      let known := on.filterMap fun g => if g.1.all (G.contains ·) then some g.2 else none
      (argAlts (appBuild R r L V gs []) R.total (linkKindTo R r L) (known ++ known.filterMap (eraseRef R)) [] []
        (Ts.map (.Param "")) As ks us).map fun a => G ++ a.1
  | _, _ => []

/-- The applications of the function values of `ws` that aren't of their types, by the functions of
`ps`, have values at the arguments that show it, under partial functions. -/
def witValues (R : InputRead) (r : TermSteps) (L : Link) (ps : List (Sig × Sig)) (ws : List ArgWit) :
    List SmtTerm :=
  let D := dataOf r
  if R.total then [] else ps.flatMap fun p => ws.flatMap fun w =>
    match (appHead D p.2 (argTerms D w.xs).length w.t.k).bind (L.sig R).apps,
      p.2.params.map Prod.snd with
    | some (ks, _), A0 :: As =>
      if tyBeq A0 w.t.A && (linkKindTo R r L [] (erase w.T) w.t.k w.t.k &&
          argsFit R.total (linkKindTo R r L) w.ps ks As w.xs) then
        condClause [.not w.con] (.not (callT D p.1 (w.t.z :: argTerms D w.xs)))
      else []
    | _, _ => []

/-- The clauses of the failures of the applications of codes to arguments that are function values,
and to those of `ws`, where the terms `gs` are of their types unless one of their conditions holds. -/
def codeArgClauses [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (gs : List (List SmtTerm × TRef)) (ws : List ArgWit) : List SmtTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  let V := linkVals R r L J
  witValues R r L ps ws ++
    lamClauses (dataOf r) (sigsR r) V ps
      (codeFailCall R r L) (codeArgsAt R r L V gs) [] ((lamCodeFailsOf false R r L).filter fun q =>
        !(lamCodeFailOkB true R r { L with ur := [] } q.guard q.eq &&
          lamCodeFailOkB true R r (L.withRefs R r) q.guard q.eq)) (scriptTerms r)

theorem codeArgClauses_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (gs : List (List SmtTerm × TRef)) (ws : List ArgWit) :
    codeArgClauses { R with interps := is } r L J gs ws = codeArgClauses R r L J gs ws := by
  have h1 : ∀ V, codeArgsAt { R with interps := is } r L V gs = codeArgsAt R r L V gs := fun V => by
    funext h As us
    unfold codeArgsAt
    rw [appBuild_interps, linkKindTo_interps]
    rfl
  have h2 : ∀ ps, witValues { R with interps := is } r L ps ws = witValues R r L ps ws := fun ps => by
    unfold witValues
    rw [linkKindTo_interps]
    rfl
  simp only [codeArgClauses, h1, h2, lamCodeFailsOf_interps, codeFailCall_interps, lamCodeFailOkB_interps, withRefs_interps,
    linkVals_interps]

section
variable [FunTyping] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- One of the conditions of `codeArgsAt` holds, or the terms hold arguments of the function. -/
theorem codeArgsAt_ok [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {gs : List (List SmtTerm × TRef)}
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs)
    {h : Id} {As : List Ty} {us : List SmtTerm} {ws : List Value} {B : List SmtTerm}
    (hB : B ∈ codeArgsAt R r L V gs h As us) (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hus : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r))) :
    (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨
      ∃ ws', List.Forall₂ (HasV (dataOf r)) ws' As ∧
        us.map (__smtx_model_eval M) = ws'.map (trV (dataOf r)) ∧ CodeArgs O R L false h ws' := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have happs := linkApps_ok hO hRsp hTW hty hsrc hP hL hM (A := [])
    fun _ h => absurd h List.not_mem_nil
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hb : BuildXOk (appBuild R r L V gs []) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L V gs []) hO hTW hty hw hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hL.interps) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := V) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts (hM.1 1) hgs
  unfold codeArgsAt at hB
  split at hB
  swap
  · cases hB
  next Ts U ks k hT hk =>
  obtain ⟨G0, -, hB⟩ := List.mem_flatMap.mp hB
  obtain ⟨⟨G1, ctx'⟩, hG1, rfl⟩ := List.mem_map.mp hB
  by_cases hG0 : ∃ g ∈ G0, __smtx_model_eval M g = .Boolean true
  · obtain ⟨g, hg, h⟩ := hG0
    exact .inl ⟨g, List.mem_append_left _ hg, h⟩
  have hkn : RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M
      ((gs.filter fun g => us.any fun u => decide (g.2.z = u)).filterMap fun g =>
        if g.1.all (G0.contains ·) then some g.2 else none) := by
    intro t ht
    obtain ⟨⟨Gt, t0⟩, h0, he⟩ := List.mem_filterMap.mp ht
    simp only [Option.ite_none_right_eq_some, List.all_eq_true, List.contains_iff_mem,
      Option.some.injEq] at he
    obtain ⟨he, rfl⟩ := he
    exact (hgs _ _ (List.mem_filter.mp h0).1).resolve_left fun ⟨g, hg, h⟩ => hG0 ⟨g, he g hg, h⟩
  rcases argAlts_ok (c := appBuild R r L V gs []) hO hTW (fkOf_ok false _) hpr
    (fun _ _ _ _ => boolT_ok hO hRsp hTW hL.interps) happs
    (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
    (linkKindTo_ok (r := r) codesT_plain hO hTW) (fun t ht => (List.mem_append.mp ht).elim (hkn t) fun ht => by
      obtain ⟨t0, h0, he⟩ := List.mem_filterMap.mp ht
      exact eraseRef_hold hO hTW (hkn t0 h0) he) (show CtxOk _ _ _ _ _ _ _ [] [] [] from trivial) hws hus
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws', -, hws', hus', hvh, hvks, -⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  · exact .inr ⟨ws', hws', hus', .inr ⟨ks, k, vs, hk, hvh, hvks⟩⟩

/-- What `witValues` says holds where the model takes the arguments of `ws`. -/
theorem witValues_ok [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G (sigsR r) p) {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    ∀ c ∈ witValues R r L ps ws, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold witValues at hc
  simp only at hc
  split at hc
  · cases hc
  next htot =>
  obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨w, hwm, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next ks k A0 As hhd hpp =>
  split at hc
  swap
  · cases hc
  next hcs =>
  simp only [Bool.and_eq_true] at hcs
  obtain ⟨hA0, hkt, hfit⟩ := hcs
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  refine condClause_ok hty hw ?_ c hc
  obtain ⟨E, f, f', -, ⟨hzv, hwA, ⟨hfT, -⟩, hfk⟩, -, ⟨h0, -⟩ | ⟨-, vs, hlen, hctx, hfail⟩⟩ := hws w hwm
  · refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [__smtx_model_eval, ArgWit.con] at h0 ⊢
    rw [h0]; rfl
  right
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) codesT_plain hO hTW _ _ _ _ hkt E f f' hfT hfk
  obtain ⟨-, -, ws', hws', hev, hvh', hvks⟩ :=
    argsFit_sound hO hTW (linkKindTo_ok (r := r) codesT_plain hO hTW) hfit hlen hctx
  obtain ⟨n, a, ha⟩ := hfail.1 (by simp [partialFns, InputRead.program, htot])
  have hcl := called_of_app hO hRsp hTW hL (hps p hp).memH (.inr (hps p hp).propH) hpp hg hgk hzv
    (tyBeq_eq _ _ hA0 ▸ hwA) hvh hvk hev hws' hvh' hvks ha
  simp only [__smtx_model_eval, failPair_called hS hC (hps p hp) hcl]
  rfl

theorem codeArgClauses_ok [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G) {env : Env} {M : SmtModel} (hw : model_wf M)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {J : List (SmtTerm × SmtTerm)} (hvals : ValsOk (dataOf r) M (linkVals R r L J).vals)
    (hcall : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailCall R r L))
    (hfail : ∀ q ∈ lamCodeFailsOf false R r L,
      q.FailsIn (CodeArgs O R L false) G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {gs : List (List SmtTerm × TRef)}
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs) {ws : List ArgWit}
    (hws : ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w) :
    ∀ c ∈ codeArgClauses R r L J gs ws, __smtx_model_eval M c = .Boolean true := by
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hps := failPairsOf_ok (S := sigsR r) fun p hp => (hL.fails p hp).2
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact witValues_ok hO hRsp hTW hty hS hL hw hM.1 hps hws c hc
  · exact lamClauses_ok hO hty hsrc'.1.1.1.1 hS hP hw hM.1 hvals hps hcall
      (fun _ h => absurd h List.not_mem_nil) (fun q hq => hfail q (List.mem_filter.mp hq).1)
      (fun _ _ _ _ _ h hv hu => codeArgsAt_ok hO hRsp hTW hty hsrc hP hG hL hM hw hvals hgs h hv hu) c hc

end

end Inox.Certify
