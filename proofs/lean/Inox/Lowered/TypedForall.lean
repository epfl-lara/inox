/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FLocal
import Inox.Lowered.Eval
import Inox.Lowered.TypingOf

/-!
# Quantifiers over typed variables of any type

A quantifier of the input `∀ ps. b` is lowered to one of the query over the lowered sorts of its
parameters, whose body holds where the typing clauses of the parameters do (`TypingOf`): the
values that the quantifier of the query ranges over are then lowerings of values of the types of
the parameters, which the quantifier of the input ranges over. `forall_typed` says that the body
of the query holds at each such value, where the body of the input holds at the value that it is
the lowering of, and the lowering of the body is sound in the environments that bind the
parameters (`EnvOk`). Nothing in it is about integers, Booleans or datatypes: the parameters are of
any types and kinds, related by the typing of their lowerings (`LTypedPs`), dependent types
included, the later parameters typed where the earlier ones are bound to their values.

The values of the kinds that `EnvOk` asks for (`Has`) come from the types: `hHas` says that the
values of each type of a parameter are of its kind, as `typed_kind` gives for the kinds of types
(`KT`).
-/

namespace Inox.Lowered

open Inox.Semantics

variable {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {Cd : Id → Value → Prop}

/-- Binding a parameter of the input to a value of its kind, and the parameter of the query to
what it is lowered to, keeps the variables of `Γ` related. -/
theorem envOk_bind {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    {x x' : Id} {k : LK} {u u' : Value}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars')) (hk : Has T Cd k u)
    (hv : VK K C k u u') :
    EnvOk G O P K C T Cd B (forallCtx Γ x x' k) (.Env tys (.Binding x u :: vars))
      (.Env tys' (.Binding x' u' :: vars')) := by
  intro z y k' hz
  unfold forallCtx at hz
  by_cases hzx : z = x
  · subst hzx
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨u, by simp [env_vars, lookup_var], hk, u', hv,
      fun _ _ => by simp [fevalA, env_vars, lookup_var]⟩
  · simp only [hzx, ite_false] at hz
    split at hz
    · next y0 k0 hΓz =>
      by_cases hyx : y0 = x'
      · simp [hyx] at hz
      · simp only [hyx, ite_false, Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
        refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
        have := h4 f hf
        simp only [fevalA, env_vars] at this
        simp only [fevalA, env_vars, lookup_var, hyx, dite_false, this]
    · next i k0 hΓz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨v, h1, h2, v', h3, h4⟩ := h z _ _ hΓz
      refine ⟨v, by simpa [env_vars, lookup_var, hzx] using h1, h2, v', h3, fun f hf => ?_⟩
      have := h4 f hf
      simp only [fevalA] at this ⊢
      exact this
    · cases hz

/-- The values of each type of the parameters `ps` are of the kind at its position in `ks`, in
any environment. -/
def KindsOk (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes)
    (T : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) :
    List LK → List Param → Prop
  | [], [] => True
  | k :: ks, .Param _ t :: ps =>
    (∀ env v v', LTyped O Ps K C env k t v v' → Has T Cd k v) ∧ KindsOk O Ps K C T Cd ks ps
  | _, _ => False

/-- Binding the parameters of a quantifier of the input to values of their types, and the
parameters `xs'` of the quantifier of the query to their lowerings, keeps the variables of `Γ`
related. -/
theorem envOk_binds {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {B : Int}
    {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding} {vars vars' : List Binding}
    (h : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars')) {ks : List LK} :
    ∀ {E : Env} {ps : List Param} {xs' : List Id} {us us' : List Value}
      {bs bs' : List Binding}, KindsOk O Ps K C T Cd ks ps → LTypedPs O Ps K C E ks ps us us' →
      bind_all (param_ids ps) us = .Ok bs → bind_all xs' us' = .Ok bs' →
      EnvOk G O P K C T Cd B (forallsCtx Γ (param_ids ps) xs' ks)
        (.Env tys (append_env bs vars)) (.Env tys' (append_env bs' vars')) := by
  induction ks with
  | nil =>
    intro E ps xs' us us' bs bs' hK hT h1 h2
    cases ps with
    | cons _ _ => simp [KindsOk] at hK
    | nil =>
      cases us <;> cases us' <;> simp only [LTypedPs] at hT
      cases xs' with
      | cons _ _ => simp [bind_all] at h2
      | nil =>
        simp only [param_ids, bind_all, Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact h
  | cons k ks ih =>
    intro E ps xs' us us' bs bs' hK hT h1 h2
    rcases ps with _ | ⟨⟨x, t⟩, ps⟩
    · simp [KindsOk] at hK
    rcases us with _ | ⟨u, us⟩ <;> rcases us' with _ | ⟨u', us'⟩ <;> simp only [LTypedPs] at hT
    rcases xs' with _ | ⟨x', xs'⟩
    · simp [bind_all] at h2
    simp only [param_ids, bind_all] at h1 h2
    split at h1
    · next bs0 hb0 =>
      split at h2
      · next bs0' hb0' =>
        simp only [Result.Ok.injEq] at h1 h2
        subst h1 h2
        exact envOk_bind (ih hK.2 hT.2 hb0 hb0') (hK.1 _ _ _ hT.1) hT.1.2
      · cases h2
      · cases h2
    · cases h1
    · cases h1

/-- The typings of the parameters of a quantifier at the values of the input hold in the
semantics. -/
theorem paramsTyped_of {K : Id → Option Id} :
    ∀ {E : Env} {ks : List LK} {ps : List Param} {us us' : List Value},
      LTypedPs O Ps K C E ks ps us us' → ParamsTyped O Ps E us ps
  | _, [], [], [], [], _ => trivial
  | _, _ :: _, .Param _ _ :: _, _ :: _, _ :: _, ⟨⟨h, _⟩, hs⟩ => ⟨h, paramsTyped_of hs⟩
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h | _, _, _, [], _ :: _, h
  | _, _, _, _ :: _, [], h | _, [], [], _ :: _, _, h | _, _ :: _, .Param _ _ :: _, [], _, h => by
    simp [LTypedPs] at h

/-- A quantifier of the input that holds, over parameters of any types, gives the truth of its
lowered body at the lowerings of values of the types of its parameters: where the body of the
input holds in an environment that binds its parameters, the lowered body holds in the related
environment of the query, the parameters of the query bound to the lowerings. -/
theorem forall_typed (hO : O.Sound) (hTW : O.TypingWF Ps) {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {B : Int} {Γ : Id → Option (Expr × LK)} {tys tys' : List TypeBinding}
    {vars vars' : List Binding} {ps : List Param} {b b' : Expr} {xs' : List Id} {ks : List LK}
    {fuel : Int} (ht : ftruth noGraph O Ps fuel (.Env tys vars) (.Forall ps b) = .Ok true)
    (hΓ : EnvOk G O P K C T Cd B Γ (.Env tys vars) (.Env tys' vars'))
    (hK : KindsOk O Ps K C T Cd ks ps)
    (hb : ∀ env1 env1', EnvOk G O P K C T Cd B (forallsCtx Γ (param_ids ps) xs' ks) env1 env1' →
      ∀ fuel, ftruth noGraph O Ps fuel env1 b = .Ok true →
      ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f env1' b' = .Ok true)
    {us us' : List Value}
    (hu : LTypedPs O Ps K C (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) ks ps
      us us')
    {bs' : List Binding} (hbs' : bind_all xs' us' = .Ok bs') :
    ∃ m : Int, ∀ f : Int, m ≤ f → ftruth G O P f (.Env tys' (append_env bs' vars')) b' = .Ok true := by
  rw [Inox.FMono.ftruth_forall] at ht
  have hp : O.params_have_types Ps (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))
      us ps = true := by
    exact (params_have_types_iff hO hTW).mpr (paramsTyped_of hu)
  obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff hO).1 ht us fun _ => hp
  simp only [ftinstanceA] at hm
  split at hm
  · next bs hbs =>
    exact hb _ _ (envOk_binds hΓ hK hu hbs hbs') m hm
  · cases hm
  · cases hm

end Inox.Lowered
