/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Rules.AppValues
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
# The applications of lambdas have values where the calls of their bodies do

The rules about lambdas go from an application of a lambda that has a value to its body
(`LamCode.Runs`). Here is the converse, as for the functions of the query (`called_of_defConds`):
where the applications of a lambda have values where its body does (`LamCode.ValuesOn`), one has a
value unless one of the conditions under which the body may have none holds (`valC`), or one under
which the arguments may not be ones of the lambda.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The conditions under which the application of the lambda of `q` to `us` may have no value, given
that the calls of `J` have some where their guards hold. -/
def lamConds (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id)
    (q : LamCode)
    (us : List SmtTerm) : List SmtTerm :=
  (if q.guard = .Boolean true then [] else [.not q.guard]) ++
    valC D S J Rs (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) (bodyOf q.eq)

/-- The applications of the lambdas `qf` at the arguments of the calls `C` of their dispatchers, which
`ok` accepts, each with a guard where the calls of the body have values, given that those of `J` have some where
their guards hold (`lamConds`), where the terms of the arguments are those of values (`argValB`, or
`argGuards` with the lambdas `qg`), and where none of the conditions holds that `args` gives, in one of
several ways, for the arguments not to be ones at which the lambda fails exactly where its body does. Conditions that
definitions of constants exclude are left out (`Paths.never`). -/
def lamValues (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ok : Sig → Bool)
    (qg qf : List LamCode) (args : LamCode → List SmtTerm → List (List SmtTerm))
    (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  if qf.isEmpty || !dataCheck D then []
  else (C.flatMap fun c => match smtArgs c with
    | _ :: us => (qf.filter fun q => decide (smtHead c = q.head D)).flatMap fun q =>
      if lamCodeB D S q && decide (__smtx_typeof q.guard = SmtType.Bool) &&
          (S.all fun s => decide (s.name ≠ (sigOf q.eq).name) || ok s) &&
          paramsB q.eq.params (q.code :: us) && decide (q.lamPars.length = us.length) then
        let G := (lamConds D S J Rs q us).filter (!p.never ·) ++ (q.lamPars.zip us).flatMap fun a =>
          if argValB p J D S (.Boolean true) q a.1.2 a.2 then []
          else noneC (argGuards D S Γ qg J a.1.2 a.2)
        if G.contains (.Boolean true) then [] else (args q us).filterMap fun B =>
          if B.contains (.Boolean true) then none else some (guardOf (G ++ B), q.call D (q.code :: us))
      else []
    | [] => []).uniqP

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

/-- The application of a lambda whose applications have values where its body does has a value
unless one of the conditions of `lamConds` holds. -/
theorem called_of_lamConds [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {q : LamCode} {c : Id} {C : Ty}
    {s : Sig} (hh : LamHead D S q c C q.lamPars s) {ok : Sig → Bool}
    {Q : List Value → Prop} (hq : q.ValuesOn ok Q G O P D S M)
    (happ : ok s = true) {us : List SmtTerm} (hpar : paramsB q.eq.params (q.code :: us) = true)
    {ws : List Value} (hws : List.Forall₂ (fun u p => HasV D u p.2) ws q.lamPars) (hQ : Q ws)
    (hus : us.map (__smtx_model_eval M) = ws.map (trV D))
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) :
    Hit M (valC D S J Rs (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) (bodyOf q.eq)) ∨
      Called G O P D S M (q.call D (q.code :: us)) := by
  obtain ⟨vars, hE, hF⟩ := hq hg
  obtain ⟨f, hf, hfc, hF⟩ := hF c C _ s hh happ
  obtain ⟨ws', bs, hw', hiff⟩ := hF ws hws hQ
  obtain ⟨N, hwf, hCN, hVN, hsub⟩ :=
    lam_model (G := G) (O := O) (P := P) hty hS hh hw hE hf hfc hw'.ty (hus.trans hw'.same.symm) hpar
  have hA : At G O P D S M (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) N
      (.Env [] (append_env bs vars)) := by
    refine ⟨fun e T h => hsub _ (noBinder_tr h), fun t h _ => hsub t h, hwf,
      fun n => hCN n (hC n), hVN bs hw'.bind,
      envTy_bounds hE.ty hw'.ty hw'.bind, fun x T hx => ?_, rfl⟩
    simp only [env_vars]
    rcases bound_cases hw'.ty x with ⟨_, u, h1, _, h3⟩ | ⟨h1, h2⟩
    · exact ⟨u, lookup_bind_found vars hw'.bind h3⟩
    · rw [lookup_append_none h1] at hx
      rw [lookup_bind_not vars hw'.bind h2]
      obtain ⟨v, hv, -⟩ := hE.val x T hx
      exact ⟨v, hv⟩
  refine (valC_ok hO hty hS hP hw hJ hR hh.body hA).imp_right fun ⟨n, v, hv⟩ => ?_
  obtain ⟨m, x, hx⟩ := hiff n v hv
  exact ⟨s, hh.mem, q.code :: us, f :: ws, by rw [LamCode.call, hh.ty_eq],
    by simp only [List.map_cons, hfc, hus],
    by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws), m, x, hx⟩

/-- The terms of the arguments of a lambda are those of values of the types of its parameters, unless a
condition of `lamValues` holds. -/
theorem lamArgs_ok [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) (hb : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {qg : List LamCode} (hqg : ∀ q ∈ qg, ∃ Q, LamCode.FailsOn Q G O P D S q M) {q : LamCode}
    {tys : List TypeBinding} {vars : List Binding} (hE : q.EnvOk D M tys vars) :
    ∀ {xs : List (Id × Ty)} {us : List SmtTerm}, xs.length = us.length →
      Hit M ((xs.zip us).flatMap fun a => if argValB p J D S (.Boolean true) q a.1.2 a.2 then []
        else noneC (argGuards D S Γ qg J a.1.2 a.2)) ∨
      ∃ ws, List.Forall₂ (fun u x => HasV D u x.2) ws xs ∧
        us.map (__smtx_model_eval M) = ws.map (trV D)
  | [], [], _ => .inr ⟨[], .nil, rfl⟩
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | x :: xs, u :: us, hl => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    have key : Hit M (if argValB p J D S (.Boolean true) q x.2 u then []
        else noneC (argGuards D S Γ qg J x.2 u)) ∨
        ∃ v, HasV D v x.2 ∧ __smtx_model_eval M u = trV D v := by
      split
      · next h => exact .inr (argVal_sound C hD hctx hJ hE (by simp [__smtx_model_eval]) h)
      · exact (noneC_ok C.hty hctx.wf _).imp_right fun ⟨g, hg, h⟩ =>
          argGuards_sound C hD hctx hJ hb hqg hg h
    rcases key with h | ⟨v, hv, hm⟩
    · exact .inl h.left
    rcases lamArgs_ok C hD hctx hJ hb hqg hE (xs := xs) (us := us) (by simpa using hl) with
      h | ⟨ws, h1, h2⟩
    · exact .inl h.right
    exact .inr ⟨v :: ws, .cons hv h1, by simp only [List.map_cons, hm, h2]⟩

/-- **The applications of lambdas whose bodies have values.** The guards of `lamValues` imply that
their calls give values, where those of `J` do. -/
theorem inv_lamValues [G.Reads] (C : RulesCtx G O P D S Γ env r Rf) {p : Paths} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hb : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {qg qf : List LamCode} (hqg : ∀ q ∈ qg, ∃ Q, LamCode.FailsOn Q G O P D S q M)
    {ok : Sig → Bool} {Q : LamCode → List Value → Prop} (hqf : ∀ q ∈ qf, q.ValuesOn ok (Q q) G O P D S M)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {args : LamCode → List SmtTerm → List (List SmtTerm)}
    (hQ : ∀ q us ws B, B ∈ args q us → List.Forall₂ (HasV D) ws (q.lamPars.map Prod.snd) →
      us.map (__smtx_model_eval M) = ws.map (trV D) →
      (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨
        ∃ ws', List.Forall₂ (HasV D) ws' (q.lamPars.map Prod.snd) ∧
          us.map (__smtx_model_eval M) = ws'.map (trV D) ∧ Q q ws') (Cs : List SmtTerm) :
    Inv G O P D S M (lamValues p D S Γ ok qg qf args J Rs Cs) := by
  rintro ⟨g, c⟩ hm hg
  unfold lamValues at hm
  split at hm
  · cases hm
  next hD =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hD
  obtain ⟨c', -, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hm)
  split at hm
  swap
  · cases hm
  next us _ =>
  obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hm
  have hq := (List.mem_filter.mp hq).1
  split at hm
  swap
  · cases hm
  next hc =>
  simp only at hm
  split at hm
  · cases hm
  obtain ⟨B, hB, hm⟩ := List.mem_filterMap.mp hm
  split at hm
  · cases hm
  cases hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hcode, hgb⟩, happ⟩, hpar⟩, hlen⟩ := hc
  obtain ⟨c0, C0, xs, s, hh⟩ := lamHead_of_lamCodeB (dataOk_of_check hD.2) (foData_of_check hD.2) hcode
  obtain rfl : q.lamPars = xs := by rw [LamCode.lamPars, hh.params]; rfl
  have hcond := guardOf_sound hg
  have hconds : ∀ x ∈ lamConds D S J Rs q us, __smtx_model_eval M x ≠ SmtValue.Boolean true := fun x hx => by
    by_cases hn : p.never x = true
    · exact never_eval C.hty hctx hn
    · exact hcond x (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, by simpa using hn⟩)))
  have hgq : __smtx_model_eval M q.guard = SmtValue.Boolean true := by
    by_cases h : q.guard = .Boolean true
    · rw [h]; simp [__smtx_model_eval]
    · have hn := hconds (.not q.guard) (List.mem_append_left _ (by rw [ite_eq_right h]; simp))
      obtain ⟨b, hb⟩ := eval_bool C.hty hctx.wf hgb
      cases b with
      | true => exact hb
      | false => exact absurd (not_of_false hb) hn
  have happ : ok s = true := by
    have := List.all_eq_true.mp happ s hh.mem
    simpa [hh.name] using this
  obtain ⟨vars, hE, -⟩ := hqf q hq hgq
  rcases lamArgs_ok C hD.2 hctx hJ hb hqg hE hlen with ⟨x, hx, h⟩ | ⟨ws, hws, hus⟩
  · exact absurd h (hcond x (List.mem_append_left _ (List.mem_append_right _ hx)))
  rcases hQ q us ws B hB (List.forall₂_map_right_iff.mpr hws) hus with ⟨x, hx, h⟩ | ⟨ws, hws, hus, hQ⟩
  · exact absurd h (hcond x (List.mem_append_right _ hx))
  rcases called_of_lamConds C.hO C.hty C.hS C.hP hctx.wf hctx.calls hJ hR hh (hqf q hq) happ hpar
      (List.forall₂_map_right_iff.mp hws) hQ hus hgq with ⟨x, hx, h⟩ | h
  · exact absurd h (hconds x (List.mem_append_right _ hx))
  · exact h

end Sound

end Inox.Rules
