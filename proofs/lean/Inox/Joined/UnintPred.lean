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

/-- How many selections deep the terms whose typings are concluded from the constructors of their values may be:
those below them are concluded from the typing symbols of their types only. -/
def topDepth : Nat := 64

/-- The conditions under which a term may not hold a value of the type of a typing symbol of the query: those of
`Inox.TypedTerms.build`, with the negations of the predicates that apply function values (`partWays`). -/
def typAlts [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (c : BuildSig) : Alts :=
  let ext := partWays c R.total (linkKindTo R r L) []
  let alts := buildX c ext 12
  fun full tenv ctx z k T A => ext alts full tenv ctx z k T A ++ buildStepAt c alts topDepth full tenv ctx z k T A

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query, where the conditions of `typAlts` don't hold. -/
def typsX [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (c : BuildSig) (ks : List SmtTerm) : List SmtTerm :=
  altsClauses c (typAlts R r L c) ks

/-- The calls of the typing symbol `g` of the type `T` and of the kind `k`, a function of `S`, on the terms of
those variables of `vs` that are of `T`, up to the names of the variables that it binds, and of a kind that
`ok` allows for it. -/
def varCalls (D : List Data) (S : List Sig) (ok : Ty → LK → Bool) (vs : List CVar) (g : Id) (k : LK) (T : Ty) :
    List SmtTerm :=
  vs.filterMap fun c => match S.find? (fun s => s.name == g) with
    | some s => match s.params.map Prod.snd with
      | [B] =>
        if !s.prop && tyBeq B c.A && symLe c.k k && tyAlphaV c.T T && ok T c.k then
          some (.Apply (.UConst (nm s.name) (s.toDef D).ty) c.t)
        else none
      | _ => none
    | none => none

/-- `varCalls` holds where the graph types the symbol at the values of the variables. -/
theorem varCalls_ok [FunTyping] {D : List Data} {O : Oracle} {Ps P PW : Program} (hTW : O.TypingWF PW) {K : CMap}
    {C : Codes} {CT : DCodes} {M : SmtModel} {E E' : List Binding} {vs : List CVar} {G : Graph} {S : List Sig}
    (h : VarsHold D O Ps K C CT M E vs) {CF : Ty → Codes} {ok : Ty → LK → Bool}
    (hCF : CodesAtTy O Ps K C CT CF ok) {g : Id} {k : LK} {T : Ty} {gg : List Value → Result Value}
    (hG : G g = some gg) (hgg : ∀ w, TypingAtC O Ps K (CF T) CT (.Env [] E') k T w → gg [w] = .Ok (.BoolV true))
    (hE : ∀ v, O.has_type Ps (.Env [] E) v T = O.has_type Ps (.Env [] E') v T)
    (hcalls : CallsOk G O P D S 1 M) :
    ∀ t ∈ varCalls D S ok vs g k T, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  obtain ⟨c, hm, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next s hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hprop, hBA⟩, hk⟩, hT⟩, hok⟩ := hc
  obtain rfl := tyBeq_eq _ _ hBA
  obtain ⟨v, w, -, he, hA, ⟨ht, -⟩, hvc⟩ := h c hm
  rw [has_type_tyAlphaV hTW hT (bs' := E) (fun _ _ => rfl), hE] at ht
  have hname : s.name = g := by simpa using List.find?_some hs
  have hcall : fcall G O P 1 s.name [] [] [w] = .Ok (.BoolV true) := by
    rw [fcall_graph (hname ▸ hG) (by decide)]
    obtain ⟨k', hl, hv⟩ := symLe_sound hk (hCF.vk hok ht hvc)
    exact hgg w ⟨k', hl, v, ht, hv⟩
  have happ := hcalls.1 s (List.mem_of_find?_eq_some hs) hprop [] [w] _ (by rw [hB]; exact .cons hA .nil) hcall
  rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef D).ty) c.t)
      = spine (.UConst (nm s.name) (s.toDef D).ty) [c.t] from rfl,
    eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  rfl

/-- The clauses that conclude that the variables of the input are of the types of the typing symbols of types
that mention other variables of the input (`Link.tysD`), where these are their own types (`varCalls`). -/
def varSyms (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let vs := (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map (QVar.cvar (dataOf r))
  (L.tysD.map (·.1)).eraseDups.flatMap fun g =>
    if (L.tys.find? (·.1 == g)).isNone then
      match L.tysD.find? (·.1 == g) with
      | some (_, k, T, δ) =>
        if (fvT T).all fun x => (R.vars.map Prod.fst).contains x && δ.all (·.1 != x) then
          varCalls (dataOf r) (sigsR r) (L.fnKindOk R) vs g k T
        else []
      | none => []
    else []

/-- The calls of the typing functions of the link (`Link.typFns`) on the terms of the variables of the
query whose types are theirs, datatypes whose fields are of `simpleTy` (`typFnsSimple`), where the
variables are of the kinds of these datatypes. -/
def typFnVars [ByResults] (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  if typFnsSimple R L.typFns then
    let vs := (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map (QVar.cvar (dataOf r))
    vs.filterMap fun c => match c.T with
      | .ADTType s Ts => match typFnOf L.typFns c.T with
        | some (g, _) => match (sigsR r).find? (fun s' => s'.name == g) with
          | some s' => match s'.params.map Prod.snd with
            | [B] =>
              if !s'.prop && tyBeq B c.A && LK.eqB c.k (.data (L.nm s (erase_all Ts))) then
                some (.Apply (.UConst (nm s'.name) (s'.toDef (dataOf r)).ty) c.t)
              else none
            | _ => none
          | none => none
        | none => none
      | _ => none
  else []

/-- The clauses of `typFnVars` hold in the models that agree with the evaluation, where the variables
of the query hold the lowerings of the values of their types (`VarsHold`). -/
theorem typFnVars_hold [ByResults] [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link} {M : SmtModel} {E : List Binding}
    (hL : typFnsSimple R L.typFns = true → ∀ tenv v, TrueAtV (asmC G O (linkProgram R r L)) G O R.program
      (linkProgram R r L) L.typFns L.nm (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) tenv v)
    (hcalls : ∀ n, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) n M)
    (hV : VarsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M E
      ((qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).map (QVar.cvar (dataOf r)))) :
    ∀ t ∈ typFnVars R r L, __smtx_model_eval M t = .Boolean true := by
  intro t ht
  unfold typFnVars at ht
  split at ht
  swap
  · cases ht
  next hsm =>
  obtain ⟨c, hm, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next s Ts hT =>
  split at ht
  swap
  · cases ht
  next g s'' hf =>
  split at ht
  swap
  · cases ht
  next sg hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hprop, hBA⟩, hk⟩ := hc
  obtain rfl := tyBeq_eq _ _ hBA
  obtain ⟨v, w, -, he, hA, ⟨htv, -⟩, hvk⟩ := hV c hm
  rw [LK.eqB_eq _ _ hk] at hvk
  rw [hT] at htv hf
  obtain ⟨f0, hb⟩ := hL hsm [] w v (.ADTType s Ts) g s'' (Env.Env [] E) (.ADTType s Ts) (typFnOf_mem hf)
    (resolve_nil hO _) htv hvk
  have hname : sg.name = g := by simpa using List.find?_some hs
  have hcall : fcall G O (linkProgram R r L) f0 sg.name [] [] [w] = .Ok (.BoolV true) := by
    rw [hname]; exact hb f0 (Int.le_refl _)
  have happ := (hcalls f0).1 sg (List.mem_of_find?_eq_some hs) hprop [] [w] _
    (by rw [hB]; exact .cons hA .nil) hcall
  rw [show (SmtTerm.Apply (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) c.t)
      = spine (.UConst (nm sg.name) (sg.toDef (dataOf r)).ty) [c.t] from rfl,
    eval_spine M _ _ rfl]
  simp only [List.map_cons, List.map_nil, he]
  simp only [List.map_cons, List.map_nil] at happ
  rw [happ]
  rfl

/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the query,
of those that mention no variable (`typsX`) and of those that mention variables of the input
(`depTys`), and those of the types of the variables (`varSyms`, and `typFnVars` for the typing
functions of the link). -/
def typsXD [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (c : BuildSig) (ks : List SmtTerm) : List SmtTerm :=
  typsX R r L c ks ++ (((depTys R r L).flatMap fun (g, k, T, ctx) =>
    symClauses c (typAlts R r L c) ks g k T ctx) ++ (varSyms R r L ++ typFnVars R r L))

/-- The clauses of `typsXD` hold in the models that agree with the evaluation, where the graph interprets
the typing symbols by `typingGS` and the terms `Y` hold values of their types. -/
theorem typsX_hold [ByResults] [FunTyping] {G : Graph} [G.Unfolds] [G.Reads] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} [KeepsAdmitted O R.program] [InterpsOk O R] [PerLink O R L]
    (hTW : O.TypingWF R.program)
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
    {A : List AppTerm} (hA : AppTermsOk G O (linkProgram R r L) (dataOf r) (sigsR r) M A)
    (ks : List SmtTerm) :
    ∀ c ∈ typsXD R r L (appBuild R r L V Y A) ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hAp := linkApps_ok hO hRsp hTW hty hsrc hP hL hM hA
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  have hbl : Inox.TypedTerms.BoolsOk (dataOf r) O R.program (appBuild R r L V Y A).names
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (appBuild R r L V Y A).bools := fun _ _ _ _ h hc => boolT_ok hO hRsp hTW hit h hc
  have hkey := linkBuild_key (r := r) (V := V) (C := codesT O R.program (linkCd O R.program)) hO hTW codesT_plain hL.typed.inj.1
  have hext : ∀ rec, RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M rec → RecOk (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (partWays (appBuild R r L V Y A) R.total (linkKindTo R r L) [] rec) := fun rec hrec =>
    partWays_ok (c := appBuild R r L V Y A) hO hTW (fkOf_ok false _) hpr hbl hAp
      (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩)
      (linkKindTo_ok (r := r) codesT_plain hO hTW) (fun _ h => absurd h List.not_mem_nil) hrec
  have hrec := buildX_ok (c := appBuild R r L V Y A) hO hTW hty hw hS.data codesT_plain (fkOf_ok false _) hpr hbl
    (cmpTy_ok hO hTW) hkey hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym (r := r) (V := V) hO hTW) hL.consts
    (hM.1 1) hY _ hext 12
  have hstep := buildStep_ok (c := appBuild R r L V Y A) hO hTW hty hw hS.data codesT_plain (fkOf_ok false _) hpr hbl
    (cmpTy_ok hO hTW) hkey hL.typed.syms hvals hG fnCodes_le hL.consts (hM.1 1) hrec (lim := topDepth)
  have halts : RecOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (typAlts R r L (appBuild R r L V Y A)) :=
    fun _ _ _ _ _ _ _ _ _ hc hz hG => (List.mem_append.mp hG).elim (hext _ hrec _ _ _ _ _ _ _ _ _ hc hz)
      (hstep _ _ _ _ _ _ _ _ _ hc hz)
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact altsClauses_sound (c := appBuild R r L V Y A) hty hw hvals halts hY hG
      (fun _ h => fnCodes_none h) (fun _ _ _ _ _ hf h => ⟨mng_ty hf h, rfl⟩) (hM.1 1) ks t ht
  rcases List.mem_append.mp ht with ht | ht
  swap
  · rcases List.mem_append.mp ht with ht | ht
    swap
    -- the calls of the typing functions at the variables
    · obtain ⟨⟨E, hQT, -⟩, -⟩ := hV
      exact typFnVars_hold hO hL.typFns hM.1 (varsHold_of hQT hM.2.1) t ht
    -- the types of the variables, which the graph reads at the values of the variables that they mention
    obtain ⟨g, -, ht⟩ := List.mem_flatMap.mp ht
    split at ht
    swap
    · cases ht
    next h0 =>
    split at ht
    swap
    · cases ht
    next g0 k T δ hf =>
    split at ht
    swap
    · cases ht
    next hT =>
    obtain ⟨E0, E, hE0, hGg, hE⟩ := depGraph_ok hTW hM.2.1 hV (by simpa using h0) hf hT
    exact varCalls_ok hTW hE0 (codesAtTy_link hO hTW) hGg
      (fun _ ⟨k', hl, v, ht, hv⟩ => typingGB_of ⟨k', hl, v, ht, vk_all hv⟩) hE (hM.1 1) t ht
  -- the types that mention variables of the input, which the graph reads at their values
  obtain ⟨⟨g, k, T, ctx⟩, hm, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨bs, E, hb, hGg, hE⟩ := depTys_ok hTW hM.2.1 hV hm
  exact symClauses_sound (c := appBuild R r L V Y A) hty hw hvals halts hY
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
