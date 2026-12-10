/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Drop

/-!
# Steps of the rule `merge`

A quantifier over one parameter of a quantifier is the quantifier over the parameters of both:
Inox's simplifier makes `forall (x qs) b` of `forall (x) (forall qs b)` (`mergeCheck`). An
instance of the merged quantifier at `v :: ws` is typed where `v` is a value of the type of `x`
and `ws` are values of the types of `qs` in the environment that binds `x` to `v`, which is the
environment of the instance of the outer quantifier at `v` (`params_cons`); and it binds the
variables that the instance at `ws` of the inner quantifier in that environment binds, in
another order, which doesn't change their values where `x` isn't among `qs` (`lookup_swap`). The
body is of the fragment of `Drop.avoids`, which reads the values of its variables only.

The merged quantifier is well-founded where the outer one is and the types of `qs` are
primitive (`primPs`), whose typing consults no question.
-/

namespace Inox.Steps.Merge

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop

/-- A type whose values are typed without consulting the oracle. -/
def primTy : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ => true
  | _ => false

/-- Parameters of `primTy`. -/
def primPs : List Param → Bool
  | [] => true
  | .Param _ T :: ps => primTy T && primPs ps

/-- Reordering bindings of distinct variables doesn't change the values of variables. -/
theorem lookup_swap (x : Id) (v : Value) (vars : List Binding) : ∀ (cs : List Binding),
    x ∉ Inox.Scoped.bkeys cs → ∀ y,
      lookup_var (append_env cs (.Binding x v :: vars)) y =
        lookup_var (.Binding x v :: append_env cs vars) y
  | [], _, y => by simp only [append_env]
  | .Binding z w :: cs, h, y => by
    simp only [Inox.Scoped.bkeys, List.mem_cons, not_or] at h
    have ih := lookup_swap x v vars cs h.2 y
    simp only [append_env, lookup_var] at ih ⊢
    by_cases hyz : y = z <;> by_cases hyx : y = x <;> simp_all

section
variable {O : Oracle} {P : Program}

theorem prim_wf {T : Ty} (h : primTy T = true) (env : Env) (v : Value) :
    O.WF (.has_type P env v T) := by
  cases T <;> simp [primTy] at h <;> wf_leaf

theorem primPs_wf : ∀ (qs : List Param), primPs qs = true → ∀ (env : Env) (ws : List Value),
    O.WF (.params_have_types P env ws qs)
  | [], _, _, ws => by cases ws <;> wf_leaf
  | .Param _ U :: qs, h, env, ws => by
    simp only [primPs, Bool.and_eq_true] at h
    cases ws with
    | nil => wf_leaf
    | cons w ws => exact Oracle.WF.params_cons (prim_wf h.1 env w) (primPs_wf qs h.2 _ _)

/-- The typing of a value of a parameter is well-founded where that of the parameter is. -/
theorem head_wf (hO : O.Sound) {env : Env} {v : Value} {x : Id} {T : Ty}
    (hw : O.WF (.params_have_types P env [v] [.Param x T])) : O.WF (.has_type P env v T) := by
  have hn : O.params_have_types P (env_bind env x v) [] [] = true :=
    hO.params_have_types P (env_bind env x v) [] [] (by wf_leaf)
  have hq : O.params_have_types P env [v] [.Param x T] = O.has_type P env v T := by
    rw [hO.params_have_types _ _ _ _ hw]
    simp [hn]
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, hn, hq])

theorem inst_one (m : Int) (tys : List TypeBinding) (vars : List Binding) (x : Id) (T : Ty)
    (v : Value) (B : Expr) :
    ftinstance noGraph O P m (.Env tys vars) [.Param x T] [v] B =
      ftruth noGraph O P m (.Env tys (.Binding x v :: vars)) B := by
  simp [ftinstanceA, param_ids, bind_all, append_env]

theorem inst_cons {m : Int} {tys : List TypeBinding} {vars : List Binding} {x : Id} {T : Ty}
    {v : Value} {qs : List Param} {ws : List Value} {cs : List Binding}
    (hcs : bind_all (param_ids qs) ws = .Ok cs) (b : Expr) :
    ftinstance noGraph O P m (.Env tys vars) (.Param x T :: qs) (v :: ws) b =
      ftruth noGraph O P m (.Env tys (.Binding x v :: append_env cs vars)) b := by
  simp [ftinstanceA, param_ids, bind_all, hcs, append_env]

theorem inst_inner {m : Int} {tys : List TypeBinding} {vars : List Binding}
    {qs : List Param} {ws : List Value} {cs : List Binding}
    (hcs : bind_all (param_ids qs) ws = .Ok cs) (b : Expr) :
    ftinstance noGraph O P m (.Env tys vars) qs ws b =
      ftruth noGraph O P m (.Env tys (append_env cs vars)) b := by
  simp only [ftinstanceA, hcs]

end

/-- `merge`: the quantifier over `x` of the quantifier over `qs` of `b` is the quantifier over
`x` and `qs` of `b`, where `x` isn't among `qs`, the types of `qs` are primitive and `b` reads
the values of its variables only. -/
def mergeCheck (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall [.Param x T] (.Forall qs b) =>
    exprEq 1000 (.Forall (.Param x T :: qs) b) t' && !(param_ids qs).contains x && primPs qs &&
      avoids [] b
  | _ => false

theorem mergeCheck_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : mergeCheck Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold mergeCheck at h
  split at h
  · next x T qs b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨he, hx⟩, hprim⟩, hav⟩ := h
    have hx' : x ∉ param_ids qs := by simpa using hx
    rw [← exprEq_eq _ _ _ he]
    refine ⟨0, ?_⟩
    rw [Inox.FMono.ftruth_forall] at ht ⊢
    cases env with
    | Env tys vars =>
    obtain ⟨hwo, hcase⟩ := Inox.FMono.asmC_inv hO ht
    -- The merged quantifier is well-founded.
    have hwm : ∀ vs, O.WF (.params_have_types P (.Env tys vars) vs (.Param x T :: qs)) := by
      intro vs
      cases vs with
      | nil => wf_leaf
      | cons v ws => exact Oracle.WF.params_cons (head_wf hO (hwo [v])) (primPs_wf qs hprim _ _)
    -- Its typing is that of the outer parameter, then of the inner ones.
    have hty : ∀ v ws, O.params_have_types P (.Env tys vars) (v :: ws) (.Param x T :: qs) =
        (O.params_have_types P (.Env tys vars) [v] [.Param x T] &&
          O.params_have_types P (.Env tys (.Binding x v :: vars)) ws qs) := by
      intro v ws
      have hn : O.params_have_types P (.Env tys (.Binding x v :: vars)) [] [] = true :=
        hO.params_have_types P (.Env tys (.Binding x v :: vars)) [] [] (by wf_leaf)
      rw [hO.params_have_types _ _ _ _ (hwm (v :: ws)), hO.params_have_types _ _ _ _ (hwo [v])]
      simp only [env_bind]
      simp [hn]
    -- Its instances are those of the inner quantifier in the instances of the outer one.
    have hinst : ∀ v ws m, O.params_have_types P (.Env tys (.Binding x v :: vars)) ws qs = true →
        ftinstance noGraph O P m (.Env tys vars) (.Param x T :: qs) (v :: ws) b =
          ftinstance noGraph O P m (.Env tys (.Binding x v :: vars)) qs ws b := by
      intro v ws m hws
      obtain ⟨cs, hcs⟩ := bind_of_length (param_ids qs) ws
        (by rw [param_ids_length]; exact params_length hO hws)
      rw [inst_cons hcs, inst_inner hcs]
      exact ftruth_avoids (X := []) (fun y _ => (lookup_swap x v vars cs
        (by rw [Inox.Scoped.bind_all_keys hcs]; exact hx') y).symm) hav
    rcases hcase with ⟨rfl, vs, hvs, m, hm⟩ | ⟨rfl, hall⟩
    · cases vs with
      | nil => exact absurd (params_length hO hvs) (by simp)
      | cons v rest =>
        cases rest with
        | cons _ _ => exact absurd (params_length hO hvs) (by simp)
        | nil =>
          rw [inst_one, Inox.FMono.ftruth_forall] at hm
          obtain ⟨_, ws, hws, m', hm'⟩ := (Inox.FMono.asmC_false_iff hO).1 hm
          refine (Inox.FMono.asmC_false_iff hO).2 ⟨hwm, v :: ws, by simp [hty, hvs, hws], m', ?_⟩
          rw [hinst v ws m' hws]
          exact hm'
    · refine (Inox.FMono.asmC_true_iff hO).2 ⟨hwm, fun vs hvs => ?_⟩
      cases vs with
      | nil => exact absurd (params_length hO hvs) (by simp)
      | cons v ws =>
        rw [hty, Bool.and_eq_true] at hvs
        obtain ⟨m, hm⟩ := hall [v] hvs.1
        rw [inst_one, Inox.FMono.ftruth_forall] at hm
        obtain ⟨_, hall'⟩ := (Inox.FMono.asmC_true_iff hO).1 hm
        obtain ⟨m', hm'⟩ := hall' ws hvs.2
        exact ⟨m', by rw [hinst v ws m' hvs.2]; exact hm'⟩
  · cases h

end Inox.Steps.Merge
