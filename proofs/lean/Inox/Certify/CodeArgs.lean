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
  (`codeArgsAt`), or the application fails, as it has a value only at codes of function values
  (`appConds`);
- the terms that a function applies are codes of function values where the application doesn't fail,
  under partial functions (`headRefs`);
- so does an application of the closure of a lambda (`appFailClauses`);
- under partial functions, the application of a function value that isn't of its type has a value at
  the arguments that the certificate names for it (`witValues`), as the results that the type
  excludes are values.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

/-- The term `t` at the erasure of its type, where the values of the type are of it too (`upErase`): the
functions of the link that apply codes take arguments of erased types. -/
def erasedRef (R : InputRead) (t : TRef) : Option TRef :=
  if t.tenv.isEmpty && upErase R.total (upTyped R) t.T then some { t with T := erase t.T } else none

/-- A term is also one of the erasure of its type, where `erasedRef` gives it. -/
theorem erasedRef_hold [FunTyping] {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {D : List Data} {K : CMap} {C : Lowered.Codes} {CT : DCodes} {M : SmtModel} {t t' : TRef}
    (ht : RefHold D O R.program K C CT M t) (h : erasedRef R t = some t') :
    RefHold D O R.program K C CT M t' := by
  unfold erasedRef at h
  split at h
  swap
  · cases h
  next hcond =>
  cases h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
  obtain ⟨hte, hT⟩ := hcond
  obtain ⟨bs, hctx, v, w, hz, hw, ⟨hvT, hall⟩, hvk⟩ := ht
  rw [hte] at hvT
  refine ⟨bs, hctx, v, w, hz, hw, ⟨?_, hall⟩, hvk⟩
  simp only [hte]
  exact upErase_sound hO hTW hT bs hvT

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
      (argAlts (appBuild R r L V gs []) R.total (linkKindTo R r L) (known ++ known.filterMap (erasedRef R)) [] []
        (Ts.map (.Param "")) As ks us).map fun a => G ++ a.1
  | _, _ => []

/-- `codeArgsAt`, where `B` and `kt` are what it reads of the typings and of the kinds. -/
def codeArgsOf [ByResults] (B : BuildSig) (kt : KindTo) (R : InputRead) (L : Link)
    (gs : List (List SmtTerm × TRef)) (h : Id) (As : List Ty) (us : List SmtTerm) : List (List SmtTerm) :=
  match L.appTy R h, (L.sig R).apps h with
  | some (.FunctionType Ts _), some (ks, _) =>
    let on := gs.filter fun g => us.any fun u => decide (g.2.z = u)
    let Gs := us.foldr (fun u Gs => (([] :: (on.filter fun g => decide (g.2.z = u)).map (·.1)).eraseDups.flatMap
      fun G => Gs.map (G ++ ·)).take altCap) [[]]
    Gs.flatMap fun G =>
      let known := on.filterMap fun g => if g.1.all (G.contains ·) then some g.2 else none
      (argAlts B R.total kt (known ++ known.filterMap (erasedRef R)) [] [] (Ts.map (.Param "")) As ks us).map
        fun a => G ++ a.1
  | _, _ => []

/-- The terms that the functions of `ps` apply in the query are codes of function values of their types,
under partial functions, unless the application fails. -/
def headRefs (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (ps : List (Sig × Sig)) :
    List (List SmtTerm × TRef) :=
  let D := dataOf r
  if R.total then [] else ps.flatMap fun p =>
    match L.appTy R p.2.name, (L.sig R).apps p.2.name, p.2.params.map Prod.snd with
    | some T, some _, A :: As =>
      if typedPart R.ctors R.sorts (erase T) then
        (failArgsIn D (scriptTerms r) p.1).filterMap fun us =>
          match us, valArgs V.vals (A :: As) us with
          | u :: us, some C =>
            some (callT D p.1 (u :: us) :: C, ⟨[], [], u, .code p.2.name, erase T, A⟩)
          | _, _ => none
      else []
    | _, _, _ => []

/-- The condition that the application by a function of `p` fails, of primitive arguments, which are of
the kinds of its parameters otherwise. -/
def appConds (R : InputRead) (r : TermSteps) (L : Link) (p : Sig × Sig) (As : List Ty) (u : SmtTerm)
    (us : List SmtTerm) : List (List SmtTerm) :=
  if ((L.sig R).apps p.2.name).isSome && As.all primElTy then [[callT (dataOf r) p.1 (u :: us)]] else []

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
          argsFit R.total (upTyped R) (linkKindTo R r L) w.ps ks As w.xs) then
        condClause [.not w.con] (.not (callT D p.1 (w.t.z :: argTerms D w.xs)))
      else []
    | _, _ => []

/-- The lambdas of `lamCodeFailsOf` whose applications fail exactly where their bodies do at the
arguments of `CodeArgs`, but aren't shown to at all values of the types of the parameters. -/
def lamCodeFailsAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List LamCode :=
  (lamCodeFailsOf false R r L).filter fun q =>
    !(lamCodeFailOkB true R r { L with ur := [] } q.guard q.eq &&
      lamCodeFailOkB true R r (L.withRefs R r) q.guard q.eq)

theorem lamCodeFailsAt_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : lamCodeFailsAt { R with interps := is } r L = lamCodeFailsAt R r L := by
  simp only [lamCodeFailsAt, lamCodeFailsOf_interps, lamCodeFailOkB_interps, withRefs_interps]

/-- The lambdas of `lamFailsOf` whose applications fail exactly where their bodies do at the arguments
of `CodeArgs`, but aren't shown to at all values of the types of the parameters. -/
def lamFailsAt (R : InputRead) (r : TermSteps) (L : Link) : List LamCode :=
  (lamFailsOf false R r L).filter fun q =>
    !(lamFailOkB true R r { L with ur := [] } q.guard q.eq &&
      lamFailOkB true R r (L.withRefs R r) q.guard q.eq)

theorem lamFailsAt_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamFailsAt { R with interps := is } r L = lamFailsAt R r L := by
  simp only [lamFailsAt, lamFailsOf_interps, lamFailOkB_interps, withRefs_interps]

theorem codeArgsAt_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : ValSig) (gs : List (List SmtTerm × TRef)) :
    codeArgsAt { R with interps := is } r L V gs = codeArgsAt R r L V gs := by
  funext h As us
  unfold codeArgsAt
  rw [appBuild_interps, linkKindTo_interps]
  rfl

/-- The clauses of the failures of the applications of codes to arguments that are function values,
and to those of `ws`, where the terms `gs` are of their types unless one of their conditions holds. -/
def codeArgClauses [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (gs : List (List SmtTerm × TRef)) (ws : List ArgWit) : List SmtTerm :=
  let ps := failPairsOf (sigsR r) L.nf
  let V := linkVals R r L J
  let gs' := gs ++ headRefs R r L V ps
  witValues R r L ps ws ++
    lamClauses (dataOf r) (sigsR r) V ps
      (codeFailTab R r L).call (fun p As u us =>
        codeArgsAt R r L V gs' p.2.name As us ++ appConds R r L p As u us) [] (lamCodeFailsAt R r L) (scriptTerms r) ++
    appFailClauses (dataOf r) (sigsR r) V (codeFailTab R r L).call
      (fun q => codeArgsAt R r L V gs (lamDisp L q))
      (lamFailsAt R r L)
      (scriptTerms r)

theorem codeArgClauses_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (gs : List (List SmtTerm × TRef)) (ws : List ArgWit) :
    codeArgClauses { R with interps := is } r L J gs ws = codeArgClauses R r L J gs ws := by
  have h2 : ∀ ps, witValues { R with interps := is } r L ps ws = witValues R r L ps ws := fun ps => by
    unfold witValues
    rw [linkKindTo_interps]
    rfl
  have h3 : ∀ V ps, headRefs { R with interps := is } r L V ps = headRefs R r L V ps := fun _ _ => rfl
  have h4 : ∀ p As u us, appConds { R with interps := is } r L p As u us = appConds R r L p As u us :=
    fun _ _ _ _ => rfl
  simp only [codeArgClauses, codeFailTab_interps, codeArgsAt_interps, h2, h3, h4, lamCodeFailsAt_interps,
    linkVals_interps, lamFailsAt_interps]

section
variable [FunTyping] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- One of the conditions of `codeArgsAt` holds, or the terms hold arguments of the function. -/
theorem codeArgsAt_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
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
      exact erasedRef_hold hO hTW (hkn t0 h0) he) (show CtxOk _ _ _ _ _ _ _ [] [] [] from trivial) hws hus
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws', -, hws', hus', hvh, hvks, -⟩
  · exact .inl ⟨x, List.mem_append_right _ hx, h⟩
  · exact .inr ⟨ws', hws', hus', .inr ⟨ks, k, vs, hk, hvh, hvks⟩⟩

/-- The values of primitive types are primitive. -/
theorem isPrim_of_primElTy {D : List Data} : ∀ {A : Ty} {v : Value}, primElTy A = true →
    HasV D v A → Inox.Encoded.IsPrim v = true
  | A, v, h, hv => by
    cases A <;> simp only [primElTy, Bool.false_eq_true] at h <;> cases v <;>
      simp_all [HasV, Inox.Encoded.IsPrim]

/-- Primitive values are the only ones of their normal forms. -/
theorem eq_of_canonDs_prim {D : List Data} : ∀ {As : List Ty} {ws xs : List Value},
    (∀ A ∈ As, primElTy A = true) → List.Forall₂ (HasV D) ws As → canonDs xs = canonDs ws → xs = ws
  | [], _, xs, _, .nil, h => by
    cases xs with
    | nil => rfl
    | cons => simp [canonDs] at h
  | A :: As, w :: ws, xs, hA, .cons hw hws, h => by
    cases xs with
    | nil => simp [canonDs] at h
    | cons x xs =>
      simp only [canonDs, List.cons.injEq] at h
      rw [canonD_prim_eq (isPrim_of_primElTy (hA _ (.head _)) hw) h.1.symm,
        eq_of_canonDs_prim (fun A h => hA A (.tail _ h)) hws h.2]

/-- Values of primitive types are primitive. -/
theorem prim_of_forall₂ {D : List Data} : ∀ {As : List Ty} {ws : List Value},
    (∀ A ∈ As, primElTy A = true) → List.Forall₂ (HasV D) ws As → ∀ y ∈ ws, Inox.Encoded.IsPrim y = true
  | [], [], _, .nil, _, h => by cases h
  | _ :: _, _ :: _, hA, .cons hw hws, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact isPrim_of_primElTy (hA _ (.head _)) hw
    · exact prim_of_forall₂ (fun A h => hA A (.tail _ h)) hws y hy

/-- An application that doesn't fail is one that the graph answers. -/
theorem answer_of_failPair [ByResults] [PerLink O R L] (hL : LinkTruth O R r L G) {M : SmtModel}
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M) {p : Sig × Sig}
    (hp : FailPair G (sigsR r) p) {ks : List LK} {k : LK} (hk : (L.sig R).apps p.2.name = some (ks, k))
    {us : List SmtTerm} {vs : List Value}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs (p.2.params.map Prod.snd))
    (hus : us.map (__smtx_model_eval M) = vs.map (trV (dataOf r)))
    (hf : __smtx_model_eval M (callT (dataOf r) p.1 us) ≠ .Boolean true) :
    ∃ j xs', vs = .IntV j :: xs' ∧
      (∃ Ts xs xs'', canonAs Ts xs'' = canonAs Ts xs' ∧
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs) ∧
          VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks xs xs''
            (linkCT O (linkCd O R.program) R L)) ∧
      (R.total = false → ∀ T, L.appTy R p.2.name = some T →
        typedPart R.ctors R.sorts (erase T) = true →
        ∃ w B, CodeTy O R L p.2.name w ∧
          (∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) ∧
          codesAt (linkCT O (linkCd O R.program) R L) p.2.name (codesT O R.program (linkCd O R.program)) j =
            some B ∧ B w) := by
  obtain ⟨b, hb, hbi⟩ := failPair_eval hC hp hvs hus
  obtain ⟨n, a, hr⟩ := hbi.mp (by cases b <;> simp_all)
  obtain ⟨gg, -, hgg, -, -⟩ := hp.fails
  rcases hr with ⟨-, hr⟩ | ⟨hA, -⟩
  · by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at hr; cases hr
    · rw [Inox.Bridge.fcall_graph hgg hn] at hr
      exact hL.answers _ _ _ hk _ hgg _ _ hr
  · rw [hp.appH] at hA; cases hA

/-- The terms of `headRefs` hold function values, unless one of their conditions holds. -/
theorem headRefs_ok [ByResults] [PerLink O R L] (hL : LinkTruth O R r L G) {M : SmtModel}
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M) {V : ValSig}
    (hvals : ValsOk (dataOf r) M V.vals) {ps : List (Sig × Sig)} (hps : ∀ p ∈ ps, FailPair G (sigsR r) p) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (headRefs R r L V ps) := by
  intro C t ht
  unfold headRefs at ht
  simp only at ht
  split at ht
  · cases ht
  next htot =>
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  swap
  · cases ht
  next T kk A As hT hk hA =>
  split at ht
  swap
  · cases ht
  next hty =>
  obtain ⟨us, -, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next u us C hC' =>
  cases ht
  by_cases hf : __smtx_model_eval M (callT (dataOf r) p.1 (u :: us)) = .Boolean true
  · exact .inl ⟨_, List.mem_cons_self, hf⟩
  rcases valArgs_ok hvals hC' with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
  · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h⟩
  obtain ⟨j, xs', rfl, -, h⟩ := answer_of_failPair hL hC (hps p hp) (k := kk.2) (ks := kk.1) hk
    (by rw [hA]; exact hvs) hus hf
  obtain ⟨w, B, hcw, hwt, hB, hw⟩ := h (by simpa using htot) T hT hty
  obtain ⟨ps', b, e, rfl⟩ := codeTy_clo hcw
  simp only [List.map_cons, List.cons.injEq] at hus
  cases hvs with
  | cons hv _ =>
    have hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code p.2.name)
        (.ClosureV ps' b e) (.IntV j) (linkCT O (linkCd O R.program) R L) := vk_code_of hB hw
    exact .inr ⟨[], trivial, _, .IntV j, hus.1, hv, ⟨hwt [], vk_all hvk⟩, hvk⟩

/-- Where the conditions of `appConds` don't hold, the arguments are ones of the function. -/
theorem appConds_ok [ByResults] [PerLink O R L] (hL : LinkTruth O R r L G) {M : SmtModel}
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M) {p : Sig × Sig}
    (hp : FailPair G (sigsR r) p) {As : List Ty} {u : SmtTerm} {us B : List SmtTerm} {f : Value}
    {ws : List Value} (hB : B ∈ appConds R r L p As u us)
    (hvs : List.Forall₂ (HasV (dataOf r)) (f :: ws) (p.2.params.map Prod.snd))
    (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hus : (u :: us).map (__smtx_model_eval M) = (f :: ws).map (trV (dataOf r))) :
    (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨ CodeArgs O R L false p.2.name ws := by
  unfold appConds at hB
  split at hB
  swap
  · cases hB
  next hc =>
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp hc.1
  obtain rfl := List.mem_singleton.mp hB
  by_cases hf : __smtx_model_eval M (callT (dataOf r) p.1 (u :: us)) = .Boolean true
  · exact .inl ⟨_, List.mem_singleton_self _, hf⟩
  obtain ⟨j, xs', he, ⟨Ts0, xs, xs'', h0, hH, h1⟩, -⟩ := answer_of_failPair hL hC hp hk hvs hus hf
  simp only [List.cons.injEq] at he
  obtain ⟨-, rfl⟩ := he
  obtain rfl := eq_of_canonDs_prim hc.2 hws (canonDs_of_canonAs_prims (prim_of_forall₂ hc.2 hws) h0)
  exact .inr (.inr ⟨ks, k, xs, hk, hH, h1⟩)

/-- What `witValues` says holds where the model takes the arguments of `ws`. -/
theorem witValues_ok [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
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
  simp only [__smtx_model_eval, failPair_called hS hw hC (hps p hp).saysFail hcl]
  rfl

theorem codeArgClauses_ok [G.Unfolds] [G.Reads] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G) {env : Env} {M : SmtModel} (hw : model_wf M)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    {J : List (SmtTerm × SmtTerm)} (hvals : ValsOk (dataOf r) M (linkVals R r L J).vals)
    (hcall : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailTab R r L).call)
    (hfail : ∀ q ∈ lamCodeFailsOf false R r L,
      q.FailsIn (CodeArgs O R L false) G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    (hfail' : ∀ q ∈ lamFailsOf false R r L, LamCode.FailsOn (CodeArgs O R L false (lamDisp L q)) G O
      (linkProgram R r L) (dataOf r) (sigsR r) q M)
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
  have hargs := fun h As us ws B (hB : B ∈ codeArgsAt R r L (linkVals R r L J) gs h As us) hv hu =>
    codeArgsAt_ok (ws := ws) hO hRsp hTW hty hsrc hP hG hL hM hw hvals hgs hB hv hu
  rcases List.mem_append.mp hc with hc | hc
  swap
  · exact appFailClauses_ok hO hty hsrc'.1.1.1.1 hS hP hw hM.1 hvals hcall
      (Q := fun q => CodeArgs O R L false (lamDisp L q))
      (fun q hq => hfail' q (List.mem_filter.mp hq).1) (fun q => hargs (lamDisp L q)) c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact witValues_ok hO hRsp hTW hty hS hL hw hM.1 hps hws c hc
  · exact lamClauses_ok hO hty hsrc'.1.1.1.1 hS hP hw hM.1 hvals (saysFail_of hps) hcall
      (fun _ h => absurd h List.not_mem_nil) (fun q hq => hfail q (List.mem_filter.mp hq).1)
      (fun p hp _ _ _ _ _ _ h hvs hv hu => (List.mem_append.mp h).elim
        (fun h => codeArgsAt_ok hO hRsp hTW hty hsrc hP hG hL hM hw hvals (fun C t ht =>
          (List.mem_append.mp ht).elim (hgs C t) (headRefs_ok hL hM.1 hvals hps C t)) h hv
          (List.cons.inj hu).2)
        fun h => (appConds_ok hL hM.1 (hps p hp) h hvs hv hu).imp_right fun h =>
          ⟨_, hv, (List.cons.inj hu).2, h⟩) c hc

end

end Inox.Certify
