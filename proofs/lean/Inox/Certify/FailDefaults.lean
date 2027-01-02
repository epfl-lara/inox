/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CodeArgs
public import Inox.Defaults
public import Inox.Joined.Inhabited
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
# The results of the applications that fail

The solver says that the result of the application of a function value is of the type of its results,
also where the application has no value. This holds of the intended models over default values
(`DefaultsOk`): the calls of a function of the query that applies the codes of function values have,
where they have no value, the lowering of a value of the type of the results (`dfltV`), if one exists.
It does where the type of the results has values (`inhabitedR`): a function value of the type that
gives one of these at any arguments has a code, and the call of the function of the query at this code
is what this value is lowered to (`dfltV_of`).

The typings that `dfltRefs` gives are those of the terms of such applications without the condition
that the applications have values.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

/-- The typings among `gs` of the terms of the applications that the functions of `ps` say to fail or
not, without the condition that they don't fail. -/
def dfltRefs [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (ps : List (Sig × Sig))
    (gs : List (List SmtTerm × TRef)) : List (List SmtTerm × TRef) :=
  let D := dataOf r
  ps.flatMap fun p => match dfltTy R L p.2 with
    | none => []
    | some (_, U, k) => (failArgsIn D (scriptTerms r) p.1).flatMap fun us =>
      let f := callT D p.1 us
      let on := gs.filter fun g => decide (g.2.z = callT D p.2 us) && decide (f ∈ g.1) &&
        g.2.tenv.isEmpty && g.2.ctx.isEmpty && LK.eqB g.2.k k && tyBeq g.2.T (erase U) &&
        tyBeq g.2.A p.2.ret
      if on.isEmpty then [] else match us, valArgs V.vals (p.2.params.map Prod.snd) us with
        | _ :: us', some C =>
          (codeArgsAt R r L V gs p.2.name ((p.2.params.map Prod.snd).drop 1) us').flatMap fun B =>
            on.map fun g => (g.1.filter (fun c => !decide (c = f)) ++ B ++ C, g.2)
        | _, _ => []

/-- The clauses of the typings of the results of the applications whether they fail or not (`dfltRefs`),
and of the parts of these results, given those of `gs`. -/
def dfltClauses [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm))
    (gs : List (List SmtTerm × TRef)) : List SmtTerm :=
  let d := dfltRefs R r L (linkVals R r L J) (failPairsOf (sigsR r) L.nf) gs
  if d.isEmpty then [] else
    let sc := typedScan R r L
    typedAppsX R r L J [] []
      (close (steps (dataOf r) R.ctors R.sorts (L.sig R).cmap sc) (typedDepth sc (d.map Prod.snd)) d d)

theorem dfltClauses_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) (gs : List (List SmtTerm × TRef)) :
    dfltClauses { R with interps := is } r L J gs = dfltClauses R r L J gs := by
  have h1 : ∀ V, codeArgsAt { R with interps := is } r L V gs = codeArgsAt R r L V gs := fun V => by
    funext h As us
    unfold codeArgsAt
    rw [appBuild_interps, linkKindTo_interps]
    rfl
  have h2 : ∀ V ps, dfltRefs { R with interps := is } r L V ps gs = dfltRefs R r L V ps gs := fun V ps => by
    unfold dfltRefs
    simp only [h1]
    rfl
  unfold dfltClauses
  simp only [h2, linkVals_interps, typedAppsX_interps]
  rfl

section
variable [FunTyping] {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The value `v` is a result of an application of a function value that the function `h` of the query
applies the code of, at arguments of the kinds of the parameters. -/
def ResOf [ByResults] (O : Oracle) (R : InputRead) (L : Link) (h : Id) (v : Value) : Prop :=
  ∃ ks k, (L.sig R).apps h = some (ks, k) ∧ ∃ f i B xs xs' n, CodeTy O R L h f ∧
    codesAt (linkCT O (linkCd O R.program) R L) h (codesT O R.program (linkCd O R.program)) i = some B ∧
    B f ∧ Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs) ∧
    VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks xs xs'
      (linkCT O (linkCd O R.program) R L) ∧ apply O R.program true n f xs = .Ok v

/-- The value `w` is what a value `v` of the type `U`, without its refinements, is lowered to, which is a result
of an application by the function `h`. -/
def LowersTo [ByResults] (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (h : Id) (U : Ty) (k : LK)
    (A : Ty) (w : Value) : Prop :=
  HasV (dataOf r) w A ∧ ∃ v, (∀ E, O.has_type R.program (.Env [] E) v (erase U) = true) ∧
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v w (linkCT O (linkCd O R.program) R L) ∧
    ResOf O R L h v

open Classical in
/-- The value of the calls without values of the function `h` of the query. -/
noncomputable def dfltV [ByResults] (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (h : Id) :
    Option Value :=
  if hw : ∃ w, ∃ s ∈ sigsR r, s.name = h ∧ ∃ Ts U k, dfltTy R L s = some (Ts, U, k) ∧
    LowersTo O R r L s.name U k s.ret w then some hw.choose else none

theorem dfltV_spec [ByResults] {s : Sig} (hn : ((sigsR r).map Sig.name).Nodup) (hs : s ∈ sigsR r) {Ts : List Ty} {U : Ty} {k : LK}
    (hd : dfltTy R L s = some (Ts, U, k)) (h : ∃ w, LowersTo O R r L s.name U k s.ret w) :
    ∃ w, dfltV O R r L s.name = some w ∧ LowersTo O R r L s.name U k s.ret w := by
  obtain ⟨w, hw⟩ := h
  have hx : ∃ w, ∃ s' ∈ sigsR r, s'.name = s.name ∧ ∃ Ts U k, dfltTy R L s' = some (Ts, U, k) ∧
    LowersTo O R r L s'.name U k s'.ret w := ⟨w, s, hs, rfl, Ts, U, k, hd, hw⟩
  refine ⟨hx.choose, by simp only [dfltV, hx, ↓reduceDIte], ?_⟩
  obtain ⟨s', hs', he, Ts', U', k', hd', hw'⟩ := hx.choose_spec
  have := sig_eq_of_name hn hs' hs he
  subst this
  rw [hd] at hd'
  cases hd'
  exact hw'

omit [FunTyping] in
theorem apply_constV_ok {P : Program} (Ts : List Ty) (v : Value) {vs : List Value} (h : vs.length = Ts.length) :
    apply O P true 1 (constV Ts v) vs = .Ok v := by
  obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length (param_ids (constParams Ts)) vs
    (by rw [Inox.Typing.param_ids_length', constParams_length]; exact h)
  simp only [constV, apply, hbs]
  simp [eval, env_vars, bind_all_skip (const_id_free Ts) hbs]

omit [FunTyping] in
theorem vks_length {K : CMap} {C : Lowered.Codes} {CT : DCodes} : ∀ {ks : List LK} {vs ws : List Value},
    VKs K C ks vs ws CT → vs.length = ks.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    simp [vks_length h.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [VKs] at h

/-- The calls of a function of the query whose results have a value of their type have a default
value, given arguments of the function. -/
theorem dfltV_of [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hNF : R.exact = false → O.NoOpaque R.program) (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    {s : Sig} (hs : s ∈ sigsR r) (hpr : s.prop = false) {Ts : List Ty} {U : Ty} {k : LK}
    (hd : dfltTy R L s = some (Ts, U, k)) {A : Ty} {As : List Ty} (hA : s.params.map Prod.snd = A :: As)
    {ws : List Value} (hws : List.Forall₂ (HasV (dataOf r)) ws As) (hca : CodeArgs O R L false s.name ws) :
    ∃ w, dfltV O R r L s.name = some w ∧ LowersTo O R r L s.name U k s.ret w := by
  refine dfltV_spec hS.nodup hs hd ?_
  unfold dfltTy at hd
  split at hd
  swap
  · cases hd
  next Ts0 U0 ks k0 As0 hT hk hA0 =>
  split at hd
  swap
  · cases hd
  next hc =>
  cases hd
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hex0, -⟩, hlen⟩, hdc⟩, hin⟩ := hc
  have hC := hTW.admitsConsts (hNF hex0)
  rw [hA] at hA0
  cases hA0
  obtain ⟨ks', k', vs, hk', hHas, hvks⟩ := hca.resolve_left (by decide)
  rw [hk] at hk'
  cases hk'
  obtain ⟨v0, hv0R⟩ := inhabitedR_typed (P := R.program) hO hTW.toAnswered (fun _ => hC) (pt := !R.total)
    (fun h => by
      have h : R.total = false := by simpa using h
      simp [InputRead.program, partialFns, h]) noQe_ok 64 [] true (erase U) hin
  have hv0 : ∀ E, O.has_type R.program (.Env [] E) v0 (erase U) = true := fun E => hTW.detC _ _ (hv0R.1.2 E)
  have hcl := (inhabR_constV (r := false) hO hTW.toAnswered hC (erase_all Ts) (Inox.Semantics.erase_erase U)
    hdc hv0R).1
  have htcv := hcl.1
  simp only [erase, Inox.Semantics.erase_erase, Inox.Semantics.erase_all_erase_all] at htcv
  have hcd : CodeTy O R L s.name (constV (erase_all Ts) v0) :=
    codeTy_of_typed hT ⟨rfl, htcv⟩ fun _ E => hTW.detC _ _ (hcl.2 E)
  obtain ⟨B, hj, hB⟩ := codesAt_cd (O := O) (cd := linkCd O R.program) (R := R) (L := L) linkCT_takes (h := s.name) rfl
    (constV (erase_all Ts) v0)
  have hvl : vs.length = (erase_all Ts).length := by
    rw [vks_length hvks, hlen, erase_all_len]
  have hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code s.name)
    (constV (erase_all Ts) v0) (.IntV (linkCd O R.program (L.dTy R s.name) (constV (erase_all Ts) v0)))
      (linkCT O (linkCd O R.program) R L) := vk_code_of hj hB
  obtain ⟨m, q, hq⟩ := call_of_app hO hRsp hTW hL hk hcd hvk hHas hvks (apply_constV_ok (O := O) (P := R.program) _ v0 hvl)
  obtain ⟨gg, hgg, -, hex⟩ := hL.apps _ _ _ hk _ hcd _ _ hj hB _ _ hHas hvks
  refine ⟨q, (call_ty' hO hty hS hP m).1 s hs hpr [] _ q (by rw [hA]; exact .cons trivial hws) hq, v0, hv0, ?_⟩
  by_cases hm : m ≤ 0
  · rw [fcall_zero hm] at hq; cases hq
  · rw [Inox.Bridge.fcall_graph hgg hm] at hq
    obtain ⟨n, v, hv, hvk'⟩ := hex q hq
    have := apply_constV (qa := O.answer) (by rw [apply_with_answer']; exact hv)
    subst this
    exact ⟨hvk', ks, k, hk, _, _, B, vs, ws, 1, hcd, hj, hB, hHas, hvks, apply_constV_ok (O := O) (P := R.program) _ _ hvl⟩

/-- The typings of `dfltRefs` hold in the models with the default values. -/
theorem dfltRefs_ok [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hdf : DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) Ts M)
    {V : ValSig} (hvals : ValsOk (dataOf r) M V.vals) {ps : List (Sig × Sig)}
    (hps : ∀ p ∈ ps, FailPair G (sigsR r) p) {gs : List (List SmtTerm × TRef)}
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs) :
    GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (dfltRefs R r L V ps gs) := by
  intro G1 t ht
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
  split at ht
  · cases ht
  next Ts U k hd =>
  obtain ⟨us, -, ht⟩ := List.mem_flatMap.mp ht
  simp only at ht
  split at ht
  · cases ht
  split at ht
  swap
  · cases ht
  next u us' C _ hC =>
  obtain ⟨B, hB, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨G0, t'⟩, hg, he⟩ := List.mem_map.mp ht
  cases he
  obtain ⟨hg, hc⟩ := List.mem_filter.mp hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨⟨⟨⟨⟨⟨hz, -⟩, hte⟩, hcx⟩, hk⟩, hT⟩, hA⟩ := hc
  dsimp only
  have hk := LK.eqB_eq _ _ hk
  have hT := tyBeq_eq _ _ hT
  have hA := tyBeq_eq _ _ hA
  by_cases hf : __smtx_model_eval M (callT (dataOf r) p.1 (u :: us')) = .Boolean true
  swap
  · refine (hgs G0 t' hg).imp_left fun ⟨g, hgm, h⟩ => ⟨g, ?_, h⟩
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hgm, ?_⟩))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    rintro rfl
    exact hf h
  have hfp := hps p hp
  rcases valArgs_ok hvals hC with ⟨g, hg, h⟩ | ⟨vs, hvs, hus⟩
  · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
  cases hps' : p.2.params.map Prod.snd with
  | nil => rw [hps'] at hvs; cases hvs; simp at hus
  | cons A As =>
  rw [hps', List.drop_one, List.tail_cons] at hB
  have hvs0 := hvs
  rw [hps'] at hvs
  cases hvs with
  | @cons w0 _ ws _ hw0 hws =>
  simp only [List.map_cons, List.cons.injEq] at hus
  rcases codeArgsAt_ok hO hRsp hTW hty hsrc hP hG hL hM hw hvals hgs hB hws hus.2 with
    ⟨g, hg, h⟩ | ⟨ws', hws', -, hca⟩
  · exact .inl ⟨g, List.mem_append_left _ (List.mem_append_right _ hg), h⟩
  obtain ⟨w, hdw, hwA, v, hv, hvk, -⟩ := dfltV_of hO hRsp hTW InterpsOk.noOpaque hty hS hP hL hfp.memH hfp.propH hd hps' hws' hca
  have hfl : p.2.fail = false ∧ p.2.noVal = none := by
    unfold dfltTy at hd
    split at hd
    swap
    · cases hd
    split at hd
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hc
      exact hc.1.1.1.2
    · cases hd
  have hev : (u :: us').map (__smtx_model_eval M) = (w0 :: ws).map (trV (dataOf r)) := by
    simp only [List.map_cons, hus.1, hus.2]
  have hno : NoVal G O (linkProgram R r L) (dataOf r) p.2 (w0 :: ws) := by
    intro ws1 n v1 h1 h2 h3
    obtain ⟨b, hb, hbi⟩ := failPair_eval hM.1 hfp h1 (hev.trans h2)
    rw [hf] at hb
    have := hbi.mpr ⟨n, v1, h3⟩
    subst this
    cases hb
  have := hdf.calls p.2 hfp.memH hfp.propH hfl.1 hfl.2 (fun h => by rw [h] at hps'; cases hps') w hdw hwA _ hvs0 hno
  refine .inr ⟨[], ?_, v, w, ?_, hA ▸ hwA, ⟨?_, ?_⟩, hk ▸ hvk⟩
  · rw [hcx]; trivial
  · rw [hz, callT, eval_spine _ _ _ rfl, hev]; exact this
  · rw [hte, hT]; exact hv []
  · exact hk ▸ vk_all hvk

/-- In the models with the default values, the applications of codes have the values of results of their
types. -/
theorem appsValued_of [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G) {M : SmtModel}
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hdf : DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) Ts M) :
    AppsValued O R r L M := by
  refine ⟨fun s hs hp ks k hr c hcd j B hj hB vs ws hHas hvks hws => ?_⟩
  unfold appRes at hr
  split at hr
  swap
  · cases hr
  next hc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hap, hd⟩, hfo⟩, hq⟩ := hc
  obtain ⟨⟨Ts, U, k0⟩, hd⟩ := Option.isSome_iff_exists.mp hd
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  by_cases hno : NoVal G O (linkProgram R r L) (dataOf r) s (.IntV j :: ws)
  · cases hps : s.params.map Prod.snd with
    | nil => rw [hps] at hws; cases hws
    | cons A As =>
    have hws0 := hws
    rw [hps] at hws
    cases hws with
    | cons h0 hws =>
    obtain ⟨w, hdw, hwA, v, -, hvk, ks', k', hk', f, i, B', xs, xs', n, h1, h2, h3, h4, h5, h6⟩ :=
      dfltV_of hO hRsp hTW InterpsOk.noOpaque hty hS hP hL hs hp hd hps hws (.inr ⟨ks, k, vs, hr, hHas, hvks⟩)
    rw [hr] at hk'
    cases hk'
    have hfl : (s.fail = false ∧ s.noVal = none) ∧ k0 = k := by
      unfold dfltTy at hd
      split at hd
      swap
      · cases hd
      next hap _ =>
      split at hd
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hc
        rw [hr] at hap
        cases hap
        cases hd
        exact ⟨hc.1.1.1.2, rfl⟩
      · cases hd
    obtain ⟨hfl, rfl⟩ := hfl
    exact ⟨w, hwA, hdf.calls s hs hp hfl.1 hfl.2 (fun h => by rw [h] at hps; cases hps) w hdw hwA _ hws0 hno, v, hvk,
      f, i, B', xs, xs', n, h1, h2, h3, h4, h5, h6⟩
  · unfold NoVal at hno
    push Not at hno
    obtain ⟨ws', n, w, hws', he, hsr⟩ := hno
    refine ⟨w, sres_hasV hO hty hS hP hs hws' hsr, ?_, ?_⟩
    · rw [he]
      exact eval_of_sres hcalls hs hws' hsr
    obtain ⟨gg, hgg, hcan, hex⟩ := hL.apps _ _ _ hr _ hcd _ _ hj hB _ _ hHas hvks
    have hfc : fcall G O (linkProgram R r L) n s.name [] [] ws' = .Ok w := by
      rcases hsr with ⟨-, h⟩ | ⟨h0, -⟩
      · exact h
      · rw [hap] at h0; cases h0
    have hn : 0 < n := by
      by_contra hm
      rw [fcall_zero (by omega)] at hfc
      cases hfc
    rw [Inox.Bridge.fcall_graph hgg (by omega)] at hfc
    have hce : canonDs (.IntV j :: ws) = canonDs ws' :=
      trVs_canonDs (dataOk_of_check hsrc'.1.1.1.1) hfo _ _ _
        (fun T hT => (qArgF_spec (List.all_eq_true.mp hq T hT)).1)
        (fun T hT => (qArgF_spec (List.all_eq_true.mp hq T hT)).2) (hasVs_iff.mpr hws) (hasVs_iff.mpr hws') he
    rw [← hcan _ _ hce] at hfc
    obtain ⟨m, v, hv, hvk⟩ := hex w hfc
    exact ⟨v, hvk, c, j, B, vs, ws, m, hcd, hj, hB, hHas, hvks, hv⟩

/-- The clauses of `dfltClauses` hold in the models with the default values. -/
theorem dfltClauses_ok [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G) (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hdf : DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) Ts M)
    (hVals : ValsHold G O R r L M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) {gs : List (List SmtTerm × TRef)}
    (hgs : GHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M gs) :
    ∀ c ∈ dfltClauses R r L J gs, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold dfltClauses at hc
  dsimp only at hc
  split at hc
  · cases hc
  have hd := dfltRefs_ok hO hRsp hTW hty hsrc hS hP hG hL hM hsat.1 hdf (hVals J hJ)
    (failPairsOf_ok fun p hp => (hL.fails p hp).2) hgs
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hD := dataOk_of_check hsrc'.1.1.1.1
  have hdefs : DefsOk M (typedScan R r L).defs := constDefs_ok hty hsat.1 fun c hc => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact hsat.2 t ht
  refine typedAppsX_hold hO hRsp hTW hty hsrc hP hG hL hM hsat hVals hJ
    (B := []) (fun _ h => absurd h List.not_mem_nil) (ws := []) (fun _ h => absurd h List.not_mem_nil)
    (close_sound (fun t ht => ?_) _ _ _ hd hd) c hc
  exact steps_sound hO hTW hD codesT_plain.repTyped hK hty hsat.1 hdefs
    (fun _ h => absurd h List.not_mem_nil) (foCtors_plain (plainSorts_ok L R)) (anyFields_link L R) ht

end

end Inox.Certify
