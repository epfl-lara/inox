/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamRule
public import Inox.Joined.BodyVal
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
where the applications of a lambda fail exactly where its body does (`LamCode.FailsAs`), one has a
value unless one of the conditions under which the body may have none holds (`valC`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The conditions under which the application of the lambda of `q` to `us` may have no value, given
that the calls of `J` have some where their guards hold. -/
def lamConds (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (q : LamCode)
    (us : List SmtTerm) : List SmtTerm :=
  (if q.guard = .Boolean true then [] else [.not q.guard]) ++
    valC D S J (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) (bodyOf q.eq)

/-- The applications of the lambdas `qf` at the arguments of the calls `C` of their dispatchers,
each with a guard where the calls of the body have values, given that those of `J` have some where
their guards hold (`lamConds`). -/
def lamValues (p : Paths) (D : List Data) (S : List Sig) (qf : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  if qf.isEmpty || !dataCheck D then []
  else (C.flatMap fun c => match smtArgs c with
    | _ :: us => (qf.filter fun q => decide (smtHead c = q.head D)).filterMap fun q =>
      if lamCodeB D S q && decide (__smtx_typeof q.guard = SmtType.Bool) &&
          (S.all fun s => decide (s.name ≠ (sigOf q.eq).name) || s.app) &&
          paramsB q.eq.params (q.code :: us) && decide (q.lamPars.length = us.length) &&
          (q.lamPars.zip us).all fun a => argValB p J D S (.Boolean true) q a.1.2 a.2 then
        let G := lamConds D S J q us
        if G.contains (.Boolean true) then none else some (guardOf G, q.call D (q.code :: us))
      else none
    | [] => []).eraseDups

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

/-- The application of a lambda whose applications fail exactly where its body does has a value
unless one of the conditions of `lamConds` holds. -/
theorem called_of_lamConds (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M) (hC : ∀ n, CallsOk G O P D S n M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J) {q : LamCode} {c : Id} {C : Ty}
    {s : Sig} (hh : LamHead D S q c C q.lamPars s) (hq : q.FailsAs G O P D S M)
    (happ : s.app = true) {us : List SmtTerm} (hpar : paramsB q.eq.params (q.code :: us) = true)
    {ws : List Value} (hws : List.Forall₂ (fun u p => HasV D u p.2) ws q.lamPars)
    (hus : us.map (__smtx_model_eval M) = ws.map (trV D))
    (hg : __smtx_model_eval M q.guard = SmtValue.Boolean true) :
    Hit M (valC D S J (q.lamPars ++ q.ctx) (substSmt (q.subst D us)) (bodyOf q.eq)) ∨
      Called G O P D S M (q.call D (q.code :: us)) := by
  obtain ⟨vars, hE, hF⟩ := hq hg
  obtain ⟨f, hf, hfc, hF⟩ := hF c C _ s hh
  obtain ⟨ws', bs, hw', hiff⟩ := hF ws hws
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
  refine (valC_ok hO hty hS hP hw hJ hh.body hA).imp_right fun ⟨n, v, hv⟩ => ?_
  have hnf : ¬ Fails G O P f ws := fun h => hiff.mp h n v hv
  simp only [Fails, ne_eq, not_forall, Classical.not_not] at hnf
  obtain ⟨m, x, hx⟩ := hnf
  exact ⟨s, hh.mem, q.code :: us, f :: ws, by rw [LamCode.call, hh.ty_eq],
    by simp only [List.map_cons, hfc, hus],
    by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws), m, x,
    .inr ⟨happ, f, ws, rfl, hx⟩⟩

/-- **The applications of lambdas whose bodies have values.** The guards of `lamValues` imply that
their calls give values, where those of `J` do. -/
theorem inv_lamValues (C : RulesCtx G O P D S Γ env r Rf) {p : Paths} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {qf : List LamCode} (hqf : ∀ q ∈ qf, q.FailsAs G O P D S M) (Cs : List SmtTerm) :
    Inv G O P D S M (lamValues p D S qf J Cs) := by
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
  obtain ⟨q, hq, hm⟩ := List.mem_filterMap.mp hm
  have hq := (List.mem_filter.mp hq).1
  split at hm
  swap
  · cases hm
  next hc =>
  simp only at hm
  split at hm
  · cases hm
  cases hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hcode, hgb⟩, happ⟩, hpar⟩, hlen⟩, hargs⟩ := hc
  obtain ⟨c0, C0, xs, s, hh⟩ := lamHead_of_lamCodeB (dataOk_of_check hD.2) (foData_of_check hD.2) hcode
  obtain rfl : q.lamPars = xs := by rw [LamCode.lamPars, hh.params]; rfl
  have hcond := guardOf_sound hg
  have hgq : __smtx_model_eval M q.guard = SmtValue.Boolean true := by
    by_cases h : q.guard = .Boolean true
    · rw [h]; simp [__smtx_model_eval]
    · have hn := hcond (.not q.guard) (List.mem_append_left _ (by rw [ite_eq_right h]; simp))
      obtain ⟨b, hb⟩ := eval_bool C.hty hctx.wf hgb
      cases b with
      | true => exact hb
      | false => exact absurd (not_of_false hb) hn
  have happ : s.app = true := by
    have := List.all_eq_true.mp happ s hh.mem
    simpa [hh.name] using this
  have ht : __smtx_model_eval M (.Boolean true) = SmtValue.Boolean true := by simp [__smtx_model_eval]
  obtain ⟨vars, hE, -⟩ := hqf q hq hgq
  obtain ⟨ws, hws, hus⟩ := argVals_sound C hD.2 hctx hJ hE ht hlen hargs
  rcases called_of_lamConds C.hO C.hty C.hS C.hP hctx.wf hctx.calls hJ hh (hqf q hq) happ hpar hws
      hus hgq with ⟨x, hx, h⟩ | h
  · exact absurd h (hcond x (List.mem_append_right _ hx))
  · exact h

end Sound

end Inox.Rules
