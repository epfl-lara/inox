/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.Joined.DiffInput
public import Inox.Joined.BodyVal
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
# The applications of function values have values under total functions

Where the functions of the input are total, a function value of a type of function values has a value
at arguments of the types of its parameters, refinements included (`has_of_parts`). Where a term of
the query holds such a function value and other terms hold such arguments, the call of the query that
applies one to the others has a value (`called_of_total`). The calls of the uninterpreted functions of
the input are such applications, of the codes of their interpretations, and those of the lambdas whose
typings are among some given ones.

`totalApps` gives these calls among some candidates, each unless one of the conditions holds under
which its arguments may not be of the types of the parameters.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (guardOf guardOf_sound)

/-- The names of `fnParams` are not those of other variables. -/
theorem fnParams_ne {n : Nat} {x : Id} (hx : x ∈ param_ids (fnParams n)) : x ≠ "f" ∧ x ≠ "y" := by
  obtain ⟨i, -, rfl⟩ : ∃ i, i < n ∧ x = "$" ++ String.ofList (List.replicate (i + 1) 'a') := by
    have : param_ids (fnParams n) = (List.range n).map fun i => "$" ++ String.ofList (List.replicate (i + 1) 'a') := by
      simp only [fnParams]
      generalize List.range n = l
      induction l with
      | nil => rfl
      | cons i l ih => simp only [List.map_cons, param_ids, ih]
    rw [this] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  constructor <;> intro h <;> have := congrArg String.toList h <;> simp at this

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- Where the application of a function value has a value in the input, the call of the function `g` of
the link at its code and at the lowerings of the arguments has one in the query. -/
theorem call_of_app [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {g : Id} {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {v w : Value} (hcd : CodeTy O R L g v)
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v w
      (linkCT O (linkCd O R.program) R L)) {vs ws : List Value}
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : apply O R.program true n v vs = .Ok a) :
    ∃ m q, fcall G O (linkProgram R r L) m g [] [] (w :: ws) = .Ok q := by
  have hlen : ks.length = vs.length ∧ ks.length = ws.length := by
    clear ha hvs hk
    induction ks generalizing vs ws with
    | nil => cases vs <;> cases ws <;> simp_all [VKs]
    | cons k ks ih =>
      cases vs <;> cases ws <;> simp only [VKs] at hvks
      obtain ⟨h1, h2⟩ := ih hvks.2
      exact ⟨congrArg _ h1, congrArg _ h2⟩
  let ids := param_ids (fnParams ks.length)
  have hnd : ids.Nodup := fnParams_nodup _
  have hidl : ids.length = ks.length := fnParams_length _
  have hdol : ∀ x ∈ ids, x ≠ "f" ∧ x ≠ "y" := fun x hx => fnParams_ne hx
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ids) (vs := vs) (by rw [hidl, hlen.1])
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := ids) (vs := ws) (by rw [hidl, hlen.2])
  let e : Expr := .Let "y" (.Application (.Variable "f") (ids.map .Variable)) (.BooleanLiteral true)
  let e' : Expr := .Let "y" (.FunctionInvocation g [] (.Variable "f" :: ids.map .Variable))
    (.BooleanLiteral true)
  let Γ : Id → Option (Expr × LK) := fun x =>
    if x = "f" then some (.Variable "f", .code g)
    else ((ids.zip ks).lookup x).map fun k => (.Variable x, k)
  have hΓv : ∀ z y kz, Γ z = some (y, kz) → y = .Variable z ∧ z ≠ "y" := by
    intro z y kz hz
    simp only [Γ] at hz
    split at hz
    · next h => cases hz; exact ⟨by rw [h], by rw [h]; decide⟩
    · obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hz
      cases he
      exact ⟨rfl, (hdol z (List.of_mem_zip (Inox.Lowered.mem_of_lookup hk1)).1).2⟩
  have hap : ((L.accepted R r).sig R).apps g = some (ks, k) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hk
  have hlow : Lowers (((L.accepted R r).sig R).at []) Γ e e' (propK e) := by
    refine .letLet (ka := k) (fun z y kz hz => ?_) (.app (.var (by simp [Γ])) hap
      (lowers_vars (forall2_imp_mem (lookup_zip_kinds hnd hidl) fun x k' hx h => ?_)))
      (.weaken (.bool true) (by simp [e, propK, Inox.FMono.propForm]; rfl))
    · exact ⟨z, (hΓv z y kz hz).1, (hΓv z y kz hz).2⟩
    · simp only [Γ, (hdol x hx).1, ite_false, h, Option.map_some]
  have hEnv : EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).cmap
      (codesT O R.program (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) 0 Γ
      (.Env [] (.Binding "f" v :: bs)) (.Env [] (.Binding "f" w :: bs'))
      (linkCT O (linkCd O R.program) R L) := by
    have hc : ((L.accepted R r).sig R).cmap = (L.sig R).cmap ∧
        ((L.accepted R r).sig R).kinds = (L.sig R).kinds := by
      rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
    rw [hc.1, hc.2]
    intro x y k' hx
    obtain ⟨rfl, -⟩ := hΓv x y k' hx
    simp only [Γ] at hx
    split at hx
    · next h =>
      subst h
      cases hx
      exact ⟨v, by simp [env_vars, lookup_var], .code hcd, w, hvk,
        fun _ _ => by rw [fevalA]; simp [env_vars, lookup_var]⟩
    · next hxf =>
      obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hx
      cases he
      obtain ⟨v1, w1, h1, h2, h3, h4⟩ := lookup_kinds hbs hbs' hvs hvks x k' hk1
      have hf : ("f" : Id) ≠ x := fun h => hxf h.symm
      exact ⟨v1, by simpa [env_vars, lookup_var, hxf, hf] using h1, h3, w1, h4,
        fun _ _ => by rw [fevalA]; simpa [env_vars, lookup_var, hxf, hf] using h2⟩
  have hlist : ∀ {u : Value} {us : List Value} {E : List Binding}, bind_all ids us = .Ok E →
      List.Forall₂ (fun x v => lookup_var (env_vars (.Env [] (.Binding "f" u :: E))) x = .Ok v)
        ids us := fun hE => forall2_imp_mem (bind_lookups hnd hE) fun x _ hx h => by
    simpa [env_vars, lookup_var, (hdol x hx).1, Ne.symm (hdol x hx).1] using h
  have hev : eval O R.program true n (.Env [] (.Binding "f" v :: bs)) e = .Ok (.BoolV true) := by
    have hl : eval_list O R.program true n (.Env [] (.Binding "f" v :: bs)) (ids.map .Variable) =
        .Ok vs := eval_list_vars (hlist hbs)
    simp only [e, eval, hl, ha, env_vars, lookup_var, dite_true]
  obtain ⟨m, hm⟩ := holdsEval_program hO hRsp hTW _ _ (hTW.holds_of_eval_true hO hev)
  obtain ⟨m', hm'⟩ := hL.truth.truth [] Γ e e' hlow 0 _ _ hEnv (tyOk_nil _ _) m hm
  have ht := hm' m' le_rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rfl)] at ht
  simp only [e'] at ht
  rw [fevalA] at ht
  split at ht
  · next q hq =>
    rw [fevalA, feval_listA, fevalA] at hq
    simp only [env_vars, lookup_var, dite_true] at hq
    have hl := Inox.Lowered.feval_list_vars (G := G) (O := O) (P := linkProgram R r L) (n := m')
      (hlist (u := w) hbs')
    simp only [hl] at hq
    exact ⟨_, q, hq⟩
  · simp [Inox.FMono.leafT] at ht
  · simp [Inox.FMono.leafT] at ht

/-- `call_of_app` for the term of the query that applies the function value, by a function of the
query or by a dispatcher: it has a value. -/
theorem called_of_app [G.Unfolds] [ByResults] (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {M : SmtModel} {s : Sig} (hs : s ∈ sigsR r) (hpr : s.app = true ∨ s.prop = false)
    {z : SmtTerm} {us : List SmtTerm} {A0 : Ty} {As : List Ty}
    (hps : s.params.map Prod.snd = A0 :: As) {k0 : LK} {g : Id}
    (hg : appHead (dataOf r) s us.length k0 = some g) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {v w : Value}
    (hz : __smtx_model_eval M z = trV (dataOf r) w) (hw : HasV (dataOf r) w A0)
    (hv : Has (L.sig R).kinds (CodeTy O R L) k0 v)
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k0 v w
      (linkCT O (linkCd O R.program) R L)) {vs ws : List Value}
    (hus : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)))
    (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws
      (linkCT O (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : apply O R.program true n v vs = .Ok a) :
    Called G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) := by
  suffices h : ∃ n q, SRes G O (linkProgram R r L) n s (w :: ws) q from
    ⟨s, hs, z :: us, w :: ws, rfl, by simp only [List.map_cons, hz, hus],
      by rw [hps]; exact .cons hw hws, h⟩
  rcases appHead_spec hg with ⟨rfl, happ, rfl, -⟩ | ⟨rfl, happ⟩
  · have hcv : CodeTy O R L s.name v := by cases hv with | code h => exact h
    obtain ⟨m, q, hq⟩ := call_of_app hO hRsp hTW hL hk hcv hvk hvs hvks ha
    exact ⟨m, q, .inl ⟨hpr.resolve_left (by simp [happ]), hq⟩⟩
  · have hcv : CodeTy O R L g v := by cases hv with | fn h => exact h
    obtain ⟨j, ps, hvr, rfl, hnd, hlen⟩ := hvk
    obtain ⟨ps', b, e, rfl⟩ := codeTy_clo hcv
    obtain ⟨B, hj, hb⟩ : ∃ B, codesAt (linkCT O (linkCd O R.program) R L) g
        (codesT O R.program (linkCd O R.program)) j = some B ∧ B (.ClosureV ps' b e) := by
      cases hvr with
      | mk hj hb => exact ⟨_, hj, hb⟩
    obtain ⟨m, q, hq⟩ := call_of_app hO hRsp hTW hL hk hcv
      (vk_code_of (K := (L.sig R).cmap) hj hb) hvs hvks ha
    obtain ⟨gg, hgg, -, -⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hn : ¬ m ≤ 0 := by
      intro h0; rw [fcallA, dite_eq_left h0] at hq; cases hq
    rw [fcall_graph hgg hn] at hq
    refine ⟨2, q, .inr ⟨happ, _, _, rfl, ?_⟩⟩
    rw [fapply_mkClo hgg hnd _ (by
      rw [hlen, ← List.length_map (f := __smtx_model_eval M), hus, List.length_map]) (by decide)]
    exact hq

end Sound

/-! ## The calls -/

/-- The guards of the candidates `C` that apply the function value of the term `t`, of the type `T`
unless one of the conditions `G` holds, where the terms `known` hold values of their types and `c` builds the
conditions of the arguments. -/
def totalAt [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (V : ValSig) (c : BuildSig)
    (known : List TRef) (C : List SmtTerm) (G : List SmtTerm) (t : TRef) : List (SmtTerm × SmtTerm) :=
  match fnParts t.T with
  | none => []
  | some (ps, _, _) => C.flatMap fun a => match smtArgs a with
    | [] => []
    | z :: us => if z = t.z then
        match (sigsR r).find? fun s => decide (smtHead a = .UConst (nm s.name) (s.toDef (dataOf r)).ty)
          with
        | none => []
        | some s =>
          match (appHead (dataOf r) s us.length t.k).bind (L.sig R).apps, s.params.map Prod.snd with
          | some (ks, _), A0 :: As =>
            if tyBeq A0 t.A && (s.app || !s.prop) && linkKindTo R r L t.tenv t.T t.k t.k &&
                decide (spine (smtHead a) (z :: us) = a) then
              match valArgs V.vals As us with
              | none => []
              | some N =>
                (argAlts c R.total (linkKindTo R r L) known t.tenv t.ctx ps As ks us).map
                  fun (G', _) => (guardOf (G ++ (N ++ G')), a)
            else []
          | _, _ => []
      else []

/-- The calls among the terms `C` that apply function values, under total functions, each with a
guard where the function value and the arguments are of their types, which it then has a value at,
given that the calls of `J` have values where their guards hold and that the typings `ls` hold. -/
def totalApps [ByResults] (R : InputRead) (r : TermSteps) (L : Link) (ls : List TRef)
    (C : List SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  if R.total && !C.isEmpty then
    let ts := typedAll R r L J [] ls []
    let known := ts.filterMap fun (G, t) => if G.isEmpty then some t else none
    let V := linkVals R r L J
    let c := appBuild R r L V ts []
    (ts.flatMap fun (G, t) => totalAt R r L V c known C G t).eraseDups
  else []

theorem totalApps_interps [ByResults] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (ls : List TRef) (C : List SmtTerm) (J : List (SmtTerm × SmtTerm)) :
    totalApps { R with interps := is } r L ls C J = totalApps R r L ls C J := by
  unfold totalApps totalAt
  simp only [typedAll_interps, appBuild_interps, linkKindTo_interps]
  rfl

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The calls of `totalApps` have values where their guards hold. -/
theorem inv_totalApps [G.Reads] [G.Unfolds] [ByResults] [PerLink O R L] (hO : O.Sound) (hRsp : O.Respects) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query (R.CallsTyped O L.outer)
        (witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G))
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    (hit : R.InterpsTyped O) (hVals : ValsHold G O R r L M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) {ls : List TRef}
    (hls : RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M ls) (C : List SmtTerm) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (totalApps R r L ls C J) := by
  have hall := typedAll_ok hO hRsp hTW hty hsrc hK hP hG hL hV hM hsat hit hVals hJ (B := []) (ws := [])
    (fun _ h => absurd h List.not_mem_nil) hls
    (fun _ h => absurd h List.not_mem_nil) (es := []) (fun _ h => absurd h List.not_mem_nil)
    (E := []) (fun _ h => absurd h List.not_mem_nil) (F := []) (fun _ h => absurd h List.not_mem_nil)
  have hk : RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M ((typedAll R r L J [] ls []).filterMap fun (G, t) =>
        if G.isEmpty then some t else none) := by
    intro t ht
    obtain ⟨⟨G0, t0⟩, h0, he⟩ := List.mem_filterMap.mp ht
    simp only [Option.ite_none_right_eq_some, List.isEmpty_iff, Option.some.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (hall _ _ h0).resolve_left fun ⟨_, h, _⟩ => List.not_mem_nil h
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hsat.1
  have hFo := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have happs := linkApps_ok hO hRsp hTW hty hsrc' hP hL hM (A := []) fun _ h => absurd h List.not_mem_nil
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  have hb : BuildXOk (appBuild R r L (linkVals R r L J) (typedAll R r L J [] ls []) []) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M :=
    buildX_ok (c := appBuild R r L (linkVals R r L J) (typedAll R r L J [] ls []) []) hO hTW hty hsat.1 hD codesT_plain (fkOf_ok false _) hpr
      (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) (cmpTy_ok hO hTW)
      (linkBuild_key (r := r) (V := linkVals R r L J) hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms (hVals J hJ) hG fnCodes_le (linkBuild_fnSym (r := r) (V := linkVals R r L J) hO hTW) hL.consts (hM.1 1) hall
  rintro ⟨gd, c⟩ hq hgd
  unfold totalApps at hq
  split at hq
  swap
  · cases hq
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨htot, -⟩ := hc
  obtain ⟨⟨G0, t⟩, ht, hq⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hq)
  simp only [totalAt] at hq
  split at hq
  · cases hq
  next ps U dep hparts =>
  obtain ⟨c', -, hq⟩ := List.mem_flatMap.mp hq
  split at hq
  · cases hq
  next z us hargs =>
  split at hq
  swap
  · cases hq
  next hz =>
  split at hq
  · cases hq
  next s hfs =>
  split at hq
  swap
  · cases hq
  next ks k A0 As hhd hps =>
  split at hq
  swap
  · cases hq
  next hcs =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcs
  obtain ⟨⟨⟨hA0, hpr'⟩, hkt⟩, hsp⟩ := hcs
  split at hq
  · cases hq
  next N hN =>
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hno := guardOf_sound hgd
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  have hsm := List.mem_of_find?_eq_some hfs
  have hhead := List.find?_some hfs
  simp only [decide_eq_true_eq] at hhead
  rcases hall G0 t ht with ⟨x, hx, h⟩ | ⟨bs, hctx, v, w, hzv, hwA, ⟨hvT, -⟩, hvk⟩
  · exact absurd h (hno x (List.mem_append_left _ hx))
  have hwA0 : HasV (dataOf r) w A0 := tyBeq_eq _ _ hA0 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) codesT_plain hO hTW _ _ _ _ hkt bs v w hvT hvk
  rcases valArgs_ok (hVals J hJ) hN with ⟨x, hx, h⟩ | ⟨ws0, hws0, hus0⟩
  · exact absurd h (hno x (List.mem_append_right _ (List.mem_append_left _ hx)))
  rcases argAlts_ok (c := appBuild R r L (linkVals R r L J) (typedAll R r L J [] ls []) []) hO hTW (fkOf_ok false _) hpr
    (fun _ _ _ _ => boolT_ok hO hRsp hTW hit) happs
    (fun h => ⟨by simp only [h, ite_true], holdsEval_program hO hRsp hTW⟩) hb
    (linkKindTo_ok (r := r) codesT_plain hO hTW) hk hctx hws0 hus0
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh', hvks, hctx'⟩
  · exact absurd h (hno x (List.mem_append_right _ (List.mem_append_right _ hx)))
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by
    rw [InputRead.program, htot]; rfl⟩ hparts hvT hvs
  have := called_of_app hO hRsp hTW hL hsm hpr' hps hg hgk (hz ▸ hzv) hwA0 hvh hvk hus hws hvh'
    hvks ha
  rwa [← hhead, hsp] at this

end Sound

end Inox.Joined
