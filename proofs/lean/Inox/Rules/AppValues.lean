/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamRule
public import Inox.Joined.BodyVal
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The applications of function values have values where they don't fail

The function of the failures of the applications of a type (`Sig.fail`) is true exactly where an
application has no value (`CallsOk`). So an application whose arguments are the terms of values has
a value where this function isn't true of them, whatever the function value is: a variable, what a
lambda captures, the code of a lambda or the result of a call.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Model Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- A condition that holds where none of the Boolean guards `gs` does. -/
def noneC (gs : List SmtTerm) : List SmtTerm :=
  let gs := gs.filter fun g => decide (__smtx_typeof g = .Bool)
  if gs.contains (.Boolean true) then []
  else match gs with
    | [] => [.Boolean true]
    | g :: gs => [gs.foldl (fun t g => .and t (.not g)) (.not g)]

/-- The variable `z` has the type `T` in `Γ`. -/
def hasTyB (D : List Data) (Γ : List (Id × Ty)) (z : Id) (T : Ty) : Bool :=
  match Γ.lookup z with
  | some T' => tyEqB D T' T
  | none => false

/-- The code of the lambda of `q` is the term of a function value of the type `T`. -/
def codeTyB (D : List Data) (S : List Sig) (q : LamCode) (T : Ty) : Bool :=
  lamCodeB D S q && match (sigOf q.eq).params with
    | (_, C) :: _ => tyEqB D C T
    | [] => false

/-- Guards under each of which the term `u` has the value of a value of the type `T`: it is any term
of the sort of a type that reaches no real nor function, or a variable of `Γ`, a variable that a
lambda of `qf` captures or the code of that lambda, or a call that has a value by `J`. -/
def argGuards (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qf : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (T : Ty) (u : SmtTerm) : List SmtTerm :=
  if ((kind D T).isSome && invTyB D T && valueSortB u && decide (__smtx_typeof u = trT D T)) ||
      Γ.any fun z => decide (u = .UConst (nm z.1) (trT D T)) && hasTyB D Γ z.1 T then
    [.Boolean true]
  else ((qf.filter fun q => (q.ctx.any fun z => decide (u = q.term D z.1 T) && hasTyB D q.ctx z.1 T) ||
      (decide (u = q.code) && codeTyB D S q T)).map (·.guard)) ++
    if S.any fun s => tyEqB D s.ret T && decide (smtHead u = .UConst (nm s.name) (s.toDef D).ty) then
      (J.filter fun q => decide (q.2 = u)).map Prod.fst
    else []

/-- The applications of function values among the calls `C`, each with a guard where its arguments
are the terms of values, given that the calls of `J` have some where their guards hold, and where it
doesn't fail. -/
def appValues (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qf : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  if !(S.any (·.fail)) || !dataCheck D then []
  else (C.flatMap fun c => (S.filter fun s => s.app && !(smtArgs c).isEmpty &&
      decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c)) &&
      decide (s.params.length = (smtArgs c).length)).flatMap fun s =>
    (S.filter fun sF => sF.fail &&
      tysEqB D (sF.params.map Prod.snd) (s.params.map Prod.snd)).filterMap fun sF =>
        let G := ((s.params.map Prod.snd).zip (smtArgs c)).flatMap (fun a =>
            noneC (argGuards D S Γ qf J a.1 a.2)) ++
          [spine (.UConst (nm sF.name) (sF.toDef D).ty) (smtArgs c)]
        if G.contains (.Boolean true) then none else some (guardOf G, c)).eraseDups

/-- The calls of functions among `C`, each with a guard where its arguments are the terms of values, given that the calls
of `J` have some where their guards hold, and where it doesn't fail: `call` gives the term of whether a call has no
value, as from the body of the function at the arguments (`CallSpec`). -/
def bodyValues (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qf : List LamCode)
    (call : Id → List SmtTerm → Option SmtTerm) (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  if !dataCheck D then []
  else (C.flatMap fun c => (S.filter fun s => !s.app && !s.fail && !s.prop &&
      decide (c = spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c)) &&
      decide (s.params.length = (smtArgs c).length)).filterMap fun s =>
    (call s.name (smtArgs c)).bind fun t =>
      let G := ((s.params.map Prod.snd).zip (smtArgs c)).flatMap (fun a =>
          noneC (argGuards D S Γ qf J a.1 a.2)) ++ [t]
      if G.contains (.Boolean true) then none else some (guardOf G, c)).eraseDups

section Sound
variable [FunTyping]
variable {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}

/-- One of the guards `gs` holds, or the condition `noneC gs` does. -/
theorem noneC_ok (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (gs : List SmtTerm) :
    Hit M (noneC gs) ∨ ∃ g ∈ gs, __smtx_model_eval M g = .Boolean true := by
  classical
  by_cases h : ∃ g ∈ gs, __smtx_model_eval M g = .Boolean true
  · exact .inr h
  refine .inl ?_
  have hgs : ∀ g ∈ gs.filter fun g => decide (__smtx_typeof g = .Bool),
      __smtx_typeof g = .Bool ∧ __smtx_model_eval M g ≠ .Boolean true := fun g hg =>
    ⟨by simpa using (List.mem_filter.mp hg).2, fun h' => h ⟨g, (List.mem_filter.mp hg).1, h'⟩⟩
  unfold noneC
  revert hgs
  generalize (gs.filter fun g => decide (__smtx_typeof g = .Bool)) = gs
  intro hgs
  simp only
  split
  · next hc =>
    rw [List.contains_iff_mem] at hc
    exact absurd (by simp [__smtx_model_eval]) (hgs _ hc).2
  · cases gs with
    | nil => exact hit_true
    | cons g gs =>
      obtain ⟨b, hbg⟩ := eval_bool hty hw (hgs g List.mem_cons_self).1
      have : b = false := by
        cases b
        · rfl
        · exact absurd hbg (hgs g List.mem_cons_self).2
      subst this
      exact ⟨_, List.mem_singleton_self _, not_guards hty hw gs
        (fun x hx => (hgs x (List.mem_cons_of_mem _ hx)).1) (.inl (not_of_false hbg))
        fun x hx => (hgs x (List.mem_cons_of_mem _ hx)).2⟩

theorem hasTyB_eq {z : Id} {T : Ty} (h : hasTyB D Γ z T = true) : Γ.lookup z = some T := by
  unfold hasTyB at h
  split at h
  · next T' hT' => rw [hT', tyEqB_eq h]
  · cases h

/-- Where a guard of `argGuards` holds, the term has the value of a value of the type. -/
theorem argGuards_sound (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) (hb : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {qf : List LamCode} (hqf : ∀ q ∈ qf, ∃ Q, LamCode.FailsOn Q G O P D S q M) {T : Ty} {u g : SmtTerm}
    (hg : g ∈ argGuards D S Γ qf J T u) (h : __smtx_model_eval M g = SmtValue.Boolean true) :
    ∃ v, HasV D v T ∧ __smtx_model_eval M u = trV D v := by
  unfold argGuards at hg
  split at hg
  · next hc =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
    rcases hc with ⟨⟨⟨hk, hnr⟩, hv⟩, ht⟩ | ⟨z, -, hu, hz⟩
    · simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
      obtain ⟨h1, h2⟩ := C.hty.1 M u hctx.wf hv.1
      exact typed_invB (dataOk_of_check hD) (fragTy_of_kind (foData_of_check hD) hk) hnr
        (h1.trans ht) h2
    · obtain ⟨v, hv⟩ := hb _ _ (hasTyB_eq hz)
      exact ⟨v, C.hEnv _ _ (hasTyB_eq hz) v hv, by rw [hu, hctx.vars _ _ (hasTyB_eq hz) v hv]⟩
  · rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hq, hc⟩ := List.mem_filter.mp hq
      obtain ⟨_, hqf⟩ := hqf q hq
      obtain ⟨vars, hE, hF⟩ := hqf h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
      rcases hc with ⟨z, -, hu, hz⟩ | ⟨hu, hz⟩
      · obtain ⟨v, hv, hm⟩ := hE.val _ _ (hasTyB_eq hz)
        exact ⟨v, hE.ty _ _ (hasTyB_eq hz) v hv, by rw [hu, hm]⟩
      · simp only [codeTyB, Bool.and_eq_true] at hz
        obtain ⟨c, C', xs, s, hh⟩ :=
          lamHead_of_lamCodeB (dataOk_of_check hD) (foData_of_check hD) hz.1
        obtain ⟨f, hf, hfc, -⟩ := hF c C' xs s hh
        have hT := hz.2
        rw [hh.params] at hT
        exact ⟨f, tyEqB_eq hT ▸ hf, by rw [hu, hfc]⟩
    · split at hg
      swap
      · cases hg
      next hs =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      simp only [List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨hj, rfl⟩ := hj
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨s, hs, hsT, hsu⟩ := hs
      obtain ⟨s', hs', us, vs, hc, hus, hvs, n, a, hres⟩ := hJ j hj h
      rw [hc, smtHead_uconst_spine] at hsu
      cases sig_eq_of_name C.hS.nodup hs' hs (nm_inj (uconst_inj hsu))
      refine ⟨a, tyEqB_eq hsT ▸ sres_hasV C.hO C.hty C.hS C.hP hs hvs hres, ?_⟩
      rw [hc, eval_spine _ _ _ rfl, hus]
      exact eval_of_sres hctx.calls hs hvs hres

/-- The arguments of a call have the values of values of their types, unless a condition holds. -/
theorem argsC_ok (C : RulesCtx G O P D S Γ env r Rf) (hD : dataCheck D = true)
    {p : Paths} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} (hctx : Ctx G O P D S Γ env p M)
    (hJ : Inv G O P D S M J) (hb : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {qf : List LamCode} (hqf : ∀ q ∈ qf, ∃ Q, LamCode.FailsOn Q G O P D S q M) :
    ∀ {Ts : List Ty} {us : List SmtTerm}, Ts.length = us.length →
      Hit M ((Ts.zip us).flatMap fun a => noneC (argGuards D S Γ qf J a.1 a.2)) ∨
      ∃ vs, List.Forall₂ (HasV D) vs Ts ∧ us.map (__smtx_model_eval M) = vs.map (trV D)
  | [], [], _ => .inr ⟨[], .nil, rfl⟩
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl
  | T :: Ts, u :: us, hl => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    rcases noneC_ok C.hty hctx.wf (argGuards D S Γ qf J T u) with h | ⟨g, hg, h⟩
    · exact .inl h.left
    rcases argsC_ok C hD hctx hJ hb hqf (Ts := Ts) (us := us) (by simpa using hl) with h | ⟨vs, h1, h2⟩
    · exact .inl h.right
    obtain ⟨v, hv, hm⟩ := argGuards_sound C hD hctx hJ hb hqf hg h
    exact .inr ⟨v :: vs, .cons hv h1, by simp only [List.map_cons, hm, h2]⟩

/-- **The applications that don't fail have values.** The guards of `appValues` imply that their
calls give values, where those of `J` do. -/
theorem inv_appValues (C : RulesCtx G O P D S Γ env r Rf) {p : Paths} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hb : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {qf : List LamCode} (hqf : ∀ q ∈ qf, ∃ Q, LamCode.FailsOn Q G O P D S q M) (Cs : List SmtTerm) :
    Inv G O P D S M (appValues D S Γ qf J Cs) := by
  rintro ⟨g, c⟩ hm hg
  unfold appValues at hm
  split at hm
  · cases hm
  next hD =>
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hD
  obtain ⟨c', -, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hm)
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨sF, hsF, hm⟩ := List.mem_filterMap.mp hm
  simp only at hm
  split at hm
  · cases hm
  cases hm
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hs hsF
  obtain ⟨hs, ⟨⟨happ, hne⟩, hc⟩, hlen⟩ := hs
  obtain ⟨hsF, hfail, htys⟩ := hsF
  have hcond := guardOf_sound hg
  rcases argsC_ok C hD.2 hctx hJ hb hqf (Ts := s.params.map Prod.snd) (us := smtArgs c)
    (by simpa using hlen) with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (hcond x (List.mem_append_left _ hx))
  obtain _ | ⟨f, ws⟩ := vs
  · exact absurd (by simpa using hus) hne
  have hF := hcond _ (List.mem_append_right _ (List.mem_singleton_self _))
  rw [eval_spine _ _ _ rfl, hus, (hctx.calls 0).2.2.1 sF hsF hfail f ws (tysEqB_eq htys ▸ hvs)] at hF
  have hnf : ¬ Fails G O P f ws := fun h => hF (by simp [h])
  simp only [Fails, ne_eq, not_forall, Classical.not_not] at hnf
  obtain ⟨m, x, hx⟩ := hnf
  exact ⟨s, hs, smtArgs c, f :: ws, hc, hus, hvs, m, x, .inr ⟨happ, f, ws, rfl, hx⟩⟩

/-- **The calls whose bodies don't fail have values.** The guards of `bodyValues` imply that their calls give values,
where those of `J` do. -/
theorem inv_bodyValues (C : RulesCtx G O P D S Γ env r Rf) {p : Paths} {M : SmtModel}
    (hctx : Ctx G O P D S Γ env p M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    (hb : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {qf : List LamCode} (hqf : ∀ q ∈ qf, ∃ Q, LamCode.FailsOn Q G O P D S q M)
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) (Cs : List SmtTerm) :
    Inv G O P D S M (bodyValues D S Γ qf call J Cs) := by
  rintro ⟨g, c⟩ hm hg
  unfold bodyValues at hm
  split at hm
  · cases hm
  next hD =>
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hD
  obtain ⟨c', -, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hm)
  obtain ⟨s, hs, hm⟩ := List.mem_filterMap.mp hm
  obtain ⟨t, ht, hm⟩ := Option.bind_eq_some_iff.mp hm
  simp only at hm
  split at hm
  · cases hm
  cases hm
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
  obtain ⟨hs, ⟨⟨-, hprop⟩, hc⟩, hlen⟩ := hs
  have hcond := guardOf_sound hg
  rcases argsC_ok C hD hctx hJ hb hqf (Ts := s.params.map Prod.snd) (us := smtArgs c)
    (by simpa using hlen) with ⟨x, hx, h⟩ | ⟨vs, hvs, hus⟩
  · exact absurd h (hcond x (List.mem_append_left _ hx))
  have hF := hcond _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨b, hbt, hv⟩ := hcall s hs hctx.wf hctx.calls vs (smtArgs c) hvs hus [] ht
  cases b with
  | true => exact absurd hbt hF
  | false =>
    obtain ⟨m, x, hx⟩ := hv.1 rfl
    exact ⟨s, hs, smtArgs c, vs, hc, hus, hvs, m, x, .inl ⟨hprop, hx⟩⟩

end Sound

end Inox.Rules
