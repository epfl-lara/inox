/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.Never
public import Inox.Joined.StepIn
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Unfolding a call at any position of a term

A call of a function without type parameters has the result of the body of the function under lets of
its parameters (`letArgs`), where the parameters are not free in the arguments after their own and the
body has no other variables (`unfoldCheck`). The body is evaluated in an environment that binds no type
parameters, as that of the call does. The result is the same value, closures included, as closures
keep only the variables that are free in them; a call that gets stuck or diverges does so after the
step too (`unfoldCheck_keeps`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- `b` under lets of `ids` for the terms of `args`. -/
def letArgs : List Id → List Expr → Expr → Expr
  | x :: ids, a :: args, b => .Let x a (letArgs ids args b)
  | _, _, b => b

/-- Whether the parameters `ids` are different, and none is free in the arguments after its own. -/
def argsApart : List Id → List Expr → Bool
  | [], [] => true
  | x :: ids, _ :: args => !ids.contains x && args.all (fun a => !occurs_free x a) && argsApart ids args
  | _, _ => false

/-- Whether `t'` is the body of the function that `t` calls under lets of the parameters. -/
def unfoldCheck (fns : List FunDef) (t t' : Expr) : Bool :=
  match t with
  | .FunctionInvocation f [] args =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ [] ids _ _ body) =>
      argsApart ids args && (fvE body).all (fun x => ids.contains x) &&
        Inox.Lowered.exprEq 1000 (letArgs ids args body) t'
    | _ => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- Bound variables have the same values whatever is bound outside of them. -/
theorem lookup_bind_in {ids : List Id} {us : List Value} {bs : List Binding} (vs vs' : List Binding)
    {x : Id} (h : bind_all ids us = .Ok bs) (hx : x ∈ ids) :
    lookup_var (append_env bs vs) x = lookup_var (append_env bs vs') x := by
  induction ids generalizing us bs with
  | nil => cases hx
  | cons y ids ih =>
    cases us with
    | nil => simp [bind_all] at h
    | cons u us =>
      simp only [bind_all] at h
      split at h
      · next bs' hb =>
        cases h
        simp only [append_env, lookup_var]
        split
        · rfl
        · next hxy => exact ih hb ((List.mem_cons.1 hx).resolve_left hxy)
      all_goals cases h

/-- Lets of parameters for arguments evaluate the arguments from left to right, and then the body
where the parameters have their values. -/
theorem letArgs_eval {k : Int} {tys : List TypeBinding} {vs : List Binding} {b : Expr} :
    ∀ {ids : List Id} {args : List Expr} {vs' : List Binding}, argsApart ids args = true →
      (∀ a ∈ args, Inox.Local.Agree a vs vs') →
      match feval_list noGraph O P k (.Env tys vs) args with
      | .Ok xs => ∃ bs vs'', bind_all ids xs = .Ok bs ∧
          (∀ z, lookup_var vs'' z = lookup_var (append_env bs vs') z) ∧
          feval noGraph O P k (.Env tys vs') (letArgs ids args b) =
            feval noGraph O P k (.Env tys vs'') b
      | .Stuck => feval noGraph O P k (.Env tys vs') (letArgs ids args b) = .Stuck
      | .OutOfFuel => feval noGraph O P k (.Env tys vs') (letArgs ids args b) = .OutOfFuel
  | [], [], vs', _, _ => by
    simp only [feval_listA]
    exact ⟨[], vs', rfl, fun _ => rfl, rfl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [argsApart] at h
  | x :: ids, a :: args, vs', h, ha => by
    simp only [argsApart, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨hx, hfree⟩, h⟩ := h
    simp only [feval_listA, letArgs, fevalA]
    rw [Inox.FLocal.feval_local (ha a (.head _)) k]
    cases hv : feval noGraph O P k (.Env tys vs') a with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok v =>
      have ih := letArgs_eval (k := k) (tys := tys) (vs := vs) (b := b) (vs' := .Binding x v :: vs') h
        fun c hc z hz => by
          have hzx : z ≠ x := fun e => by subst e; rw [hfree c hc] at hz; cases hz
          simp only [lookup_var, hzx, dite_false]
          exact ha c (.tail _ hc) z hz
      simp only [env_bind]
      revert ih
      cases feval_list noGraph O P k (.Env tys vs) args with
      | Stuck => exact id
      | OutOfFuel => exact id
      | Ok xs =>
        rintro ⟨bs, vs'', hb, hz, he⟩
        refine ⟨.Binding x v :: bs, vs'', by simp only [bind_all, hb], fun z => ?_, he⟩
        rw [hz z]
        simp only [append_env, lookup_var]
        by_cases hzx : z = x
        · subst hzx
          rw [Inox.Bridge.lookup_bind_not _ hb (by simpa using hx)]
          simp [lookup_var]
        · by_cases hzi : z ∈ ids
          · simp only [hzx, dite_false]
            exact lookup_bind_in _ _ hb hzi
          · simp only [hzx, dite_false]
            rw [Inox.Bridge.lookup_bind_not _ hb hzi, Inox.Bridge.lookup_bind_not _ hb hzi]
            simp only [lookup_var, hzx, dite_false]

/-- The body of a function reads only its parameters. -/
theorem unfold_env {ids : List Id} {xs : List Value} {bs vs vs'' : List Binding} {body : Expr}
    {tys : List TypeBinding} {m : Int} (hbs : bind_all ids xs = .Ok bs)
    (hz : ∀ z, lookup_var vs'' z = lookup_var (append_env bs vs) z)
    (hb : ((fvE body).all fun x => ids.contains x) = true) :
    feval noGraph O P m (.Env tys vs'') body = feval noGraph O P m (.Env tys bs) body :=
  Inox.FLocal.feval_local (v1 := vs'') (v2 := bs) (fun z hz' => by
    rw [hz z]
    have hi : z ∈ ids := by
      have := List.all_eq_true.1 hb z (fvE_sound body hz')
      simpa using this
    have := lookup_bind_in (x := z) vs [] hbs hi
    simpa [append_env_list] using this) m

/-- The call and the body under lets of the parameters have the same results. -/
theorem unfoldCheck_keeps (hO : O.Sound) {t t' : Expr}
    (h : unfoldCheck (pFs P) t t' = true) (vs : List Binding) (m : Int) :
    Le (feval noGraph O P m (.Env [] vs) t) (feval noGraph O P m (.Env [] vs) t') := by
  unfold unfoldCheck at h
  split at h
  · next f args =>
    split at h
    · next g ids pts U body hf =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, he⟩ := h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
      have hl := letArgs_eval (O := O) (P := P) (k := m) (tys := []) (vs := vs) (b := body) (vs' := vs)
        ha fun _ _ _ _ => rfl
      simp only [fevalA]
      revert hl
      cases feval_list noGraph O P m (.Env [] vs) args with
      | Stuck => intro hl; rw [hl]; exact Le.refl _
      | OutOfFuel => intro hl; rw [hl]; exact Le.refl _
      | Ok xs =>
        rintro ⟨bs, vs'', hbs, hz, hl⟩
        rw [hl]
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pFs] at hf
        simp only [env_types]
        unfold fcallA
        split
        · exact .inl rfl
        · simp only [hf, hbs, bind_types]
          have := Inox.FMono.feval_mono_all (A := asmC noGraph O (.Program fs cs ss is eqs ft)) (G := noGraph)
            (P := .Program fs cs ss is eqs ft) hO (show m - 1 ≤ m by omega) body (.Env [] bs)
          rwa [unfold_env hbs hz hb]
    · cases h
  · cases h

/-- The call has the results of the body under lets of the parameters. -/
theorem unfoldCheck_back (hO : O.Sound) {t t' : Expr} (h : unfoldCheck (pFs P) t t' = true)
    (vs : List Binding) (m : Int) (hm : 0 ≤ m) :
    Le (feval noGraph O P m (.Env [] vs) t') (feval noGraph O P (m + 1) (.Env [] vs) t) := by
  unfold unfoldCheck at h
  split at h
  · next f args =>
    split at h
    · next g ids pts U body hf =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, he⟩ := h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
      have hl := letArgs_eval (O := O) (P := P) (k := m) (tys := []) (vs := vs) (b := body) (vs' := vs)
        ha fun _ _ _ _ => rfl
      have hs : Le (feval_list noGraph O P m (.Env [] vs) args)
          (feval_list noGraph O P (m + 1) (.Env [] vs) args) :=
        Inox.FMono.le_list fun e _ => Inox.FMono.feval_mono_all hO (by omega) e _
      simp only [fevalA]
      revert hl hs
      cases feval_list noGraph O P m (.Env [] vs) args with
      | Stuck => intro hl hs; rw [hl, hs.stuck rfl]; exact Le.refl _
      | OutOfFuel => intro hl hs; rw [hl]; exact .inl rfl
      | Ok xs =>
        rintro ⟨bs, vs'', hbs, hz, hl⟩ hs
        rw [hl, hs.ok rfl]
        obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
        simp only [pFs] at hf
        simp only [env_types]
        unfold fcallA
        split
        · omega
        · simp only [hf, hbs, bind_types, Int.add_sub_cancel]
          rw [unfold_env hbs hz hb]
          exact Le.refl _
    · cases h
  · cases h

end

end Inox.Joined
