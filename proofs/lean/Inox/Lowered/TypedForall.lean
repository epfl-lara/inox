/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FLocal
public import Inox.Lowered.Eval
public import Inox.Lowered.TypingOf
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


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

variable {Gs : Graph}

variable {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {Cd : Vals}

/-- The values of each type of the parameters `ps` are of the kind at its position in `ks`, in
any environment. -/
def KindsOk (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals) :
    List LK → List Param → Prop
  | [], [] => True
  | k :: ks, .Param _ t :: ps =>
    (∀ env v v', LTyped O Ps K C env k t v v' → Has T Cd k v) ∧ KindsOk O Ps K C T Cd ks ps
  | _, _ => False

/-- Binding the parameters of a quantifier of the input to values of their types, and the
parameters `xs'` of the quantifier of the query to their lowerings, keeps the variables of `Γ`
related. -/
theorem envOk_forallVs {K : CMap} {T : Id → List Ty → Option (Id × List LK)} {B : Int}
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
        exact envOk_forallV (ih hK.2 hT.2 hb0 hb0') (hK.1 _ _ _ hT.1) hT.1.2
      · cases h2
      · cases h2
    · cases h1
    · cases h1

end Inox.Lowered
