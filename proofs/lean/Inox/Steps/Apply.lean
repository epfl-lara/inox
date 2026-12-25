/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVars
public import Inox.FMono
public import Inox.Steps.Both
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Applications and calls as lets

A call of a function without type parameters, and an application of a lambda, have the results of the
body under lets of the parameters for the arguments (`letArgs`), with one unit of fuel more, where no
parameter is free in the arguments after its own (`argsApart`). `applyCheck` tells such steps, which
keep the result both ways (`applyCheck_both`), at any level of the truth of quantifiers.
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

section
variable {As : Asm} {O : Oracle} {P : Program}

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

/-- The variables that aren't bound have the values that they have outside. -/
theorem lookup_bind_out {ids : List Id} {us : List Value} {bs : List Binding} (vs : List Binding)
    {x : Id} (h : bind_all ids us = .Ok bs) (hx : x ∉ ids) :
    lookup_var (append_env bs vs) x = lookup_var vs x := by
  induction ids generalizing us bs with
  | nil => cases us <;> simp only [bind_all, Result.Ok.injEq, reduceCtorEq] at h; subst h; rfl
  | cons y ids ih =>
    simp only [List.mem_cons, not_or] at hx
    cases us with
    | nil => simp [bind_all] at h
    | cons u us =>
      simp only [bind_all] at h
      split at h
      · next bs' hb =>
        cases h
        simp only [append_env, lookup_var, hx.1, dite_false]
        exact ih hb hx.2
      all_goals cases h

/-- Lets of parameters for arguments evaluate the arguments from left to right, and then the body
where the parameters have their values. -/
theorem letArgs_eval (hA : Inox.FLocal.ALocal As) {k : Int} {tys : List TypeBinding} {vs : List Binding} {b : Expr} :
    ∀ {ids : List Id} {args : List Expr} {vs' : List Binding}, argsApart ids args = true →
      (∀ a ∈ args, Inox.Local.Agree a vs vs') →
      match feval_listA As noGraph O P k (.Env tys vs) args with
      | .Ok xs => ∃ bs vs'', bind_all ids xs = .Ok bs ∧
          (∀ z, lookup_var vs'' z = lookup_var (append_env bs vs') z) ∧
          fevalA As noGraph O P k (.Env tys vs') (letArgs ids args b) =
            fevalA As noGraph O P k (.Env tys vs'') b
      | .Stuck => fevalA As noGraph O P k (.Env tys vs') (letArgs ids args b) = .Stuck
      | .OutOfFuel => fevalA As noGraph O P k (.Env tys vs') (letArgs ids args b) = .OutOfFuel
  | [], [], vs', _, _ => by
    simp only [feval_listA]
    exact ⟨[], vs', rfl, fun _ => rfl, rfl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [argsApart] at h
  | x :: ids, a :: args, vs', h, ha => by
    simp only [argsApart, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨hx, hfree⟩, h⟩ := h
    simp only [feval_listA, letArgs, fevalA]
    rw [(Inox.FLocal.flocal_all hA _).1 a (Nat.lt_succ_self _) k tys _ _ (ha a (.head _))]
    cases hv : fevalA As noGraph O P k (.Env tys vs') a with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok v =>
      have ih := letArgs_eval hA (k := k) (tys := tys) (vs := vs) (b := b) (vs' := .Binding x v :: vs') h
        fun c hc z hz => by
          have hzx : z ≠ x := fun e => by subst e; rw [hfree c hc] at hz; cases hz
          simp only [lookup_var, hzx, dite_false]
          exact ha c (.tail _ hc) z hz
      simp only [env_bind]
      revert ih
      cases feval_listA As noGraph O P k (.Env tys vs) args with
      | Stuck => exact id
      | OutOfFuel => exact id
      | Ok xs =>
        rintro ⟨bs, vs'', hb, hz, he⟩
        refine ⟨.Binding x v :: bs, vs'', by simp only [bind_all, hb], fun z => ?_, he⟩
        rw [hz z]
        simp only [append_env, lookup_var]
        by_cases hzx : z = x
        · subst hzx
          rw [lookup_bind_out _ hb (by simpa using hx)]
          simp [lookup_var]
        · by_cases hzi : z ∈ ids
          · simp only [hzx, dite_false]
            exact lookup_bind_in _ _ hb hzi
          · simp only [hzx, dite_false]
            rw [lookup_bind_out _ hb hzi, lookup_bind_out _ hb hzi]
            simp only [lookup_var, hzx, dite_false]

/-- The body of a function reads only its parameters. -/
theorem unfold_env (hA : Inox.FLocal.ALocal As) {ids : List Id} {xs : List Value} {bs vs vs'' : List Binding} {body : Expr}
    {tys : List TypeBinding} {m : Int} (hbs : bind_all ids xs = .Ok bs)
    (hz : ∀ z, lookup_var vs'' z = lookup_var (append_env bs vs) z)
    (hb : ((fvE body).all fun x => ids.contains x) = true) :
    fevalA As noGraph O P m (.Env tys vs'') body = fevalA As noGraph O P m (.Env tys bs) body :=
  (Inox.FLocal.flocal_all hA _).1 body (Nat.lt_succ_self _) m tys vs'' bs (fun z hz' => by
    rw [hz z]
    have hi : z ∈ ids := by
      have := List.all_eq_true.1 hb z (fvE_sound body hz')
      simpa using this
    rw [lookup_bind_in (x := z) vs [] hbs hi]
    have hn : ∀ l : List Binding, append_env l [] = l := fun l => by
      induction l with
      | nil => rfl
      | cons b l ih => rw [append_env, ih]
    rw [hn])

end

end Inox.Joined

namespace Inox.Steps.Apply

open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Joined

/-- Whether `t'` is the body of the function that `t` calls, or of the lambda that it applies, under
lets of the parameters. The functions of the program are `fns`. A call evaluates the body where no type
parameters are bound, as they aren't around it by the facts `Fs`. -/
def applyCheck (fns : List FunDef) (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .FunctionInvocation f [] args =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ [] ids _ _ body) =>
      Fs.any (fun | .noTys => true | _ => false) &&
        argsApart ids args && (fvE body).all (fun x => ids.contains x) &&
        Inox.Lowered.exprEq 1000 (letArgs ids args body) t'
    | _ => false
  | .Application (.Lambda ps body) args =>
    argsApart (param_ids ps) args && Inox.Lowered.exprEq 1000 (letArgs (param_ids ps) args body) t'
  | _ => false

section
variable {A : Asm} {O : Oracle} {P : Program}

/-- What evaluates the arguments and then, with a unit of fuel less, the body, has the results of the
lets. -/
theorem apply_both (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {Fs : List Fact} {ids : List Id}
    {args : List Expr} {body t : Expr} (ha : argsApart ids args = true)
    (hp : ∀ k env, (∀ f ∈ Fs, f.Holds (A := A) O P k env) → ∀ n, fevalA A noGraph O P n env t = match feval_listA A noGraph O P n env args with
      | .Ok xs => if n ≤ 0 then .OutOfFuel else match bind_all ids xs with
        | .Ok bs => fevalA A noGraph O P (n - 1) (.Env (env_types env) (append_env bs (env_vars env))) body
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) : Both A O P Fs t (letArgs ids args body) := by
  rintro n ⟨tys, vs⟩ hF
  replace hp := hp n _ hF
  -- the lets, with any fuel
  have hl : ∀ k, match feval_listA A noGraph O P k (.Env tys vs) args with
      | .Ok xs => ∃ bs, bind_all ids xs = .Ok bs ∧ fevalA A noGraph O P k (.Env tys vs)
          (letArgs ids args body) = fevalA A noGraph O P k (.Env tys (append_env bs vs)) body
      | .Stuck => fevalA A noGraph O P k (.Env tys vs) (letArgs ids args body) = .Stuck
      | .OutOfFuel => fevalA A noGraph O P k (.Env tys vs) (letArgs ids args body) = .OutOfFuel := by
    intro k
    have h := letArgs_eval (As := A) (O := O) (P := P) hA (k := k) (tys := tys) (vs := vs) (b := body)
      (vs' := vs) ha fun _ _ _ _ => rfl
    revert h
    cases feval_listA A noGraph O P k (.Env tys vs) args with
    | Ok xs =>
      rintro ⟨bs, vs'', hb, hz, h⟩
      exact ⟨bs, hb, h.trans ((Inox.FLocal.flocal_all hA _).1 body (Nat.lt_succ_self _) k tys _ _
        fun z _ => hz z)⟩
    | Stuck | OutOfFuel => exact id
  constructor
  · have h := hl n
    rw [hp]
    revert h
    cases feval_listA A noGraph O P n (.Env tys vs) args with
    | Ok xs =>
      rintro ⟨bs, hb, h⟩
      simp only [hb]
      split
      · exact .inl rfl
      · rw [h]; exact Inox.FMono.feval_mono_all hO (by omega) body _
    | Stuck => intro h; rw [h]; exact .inr rfl
    | OutOfFuel => intro h; exact .inl rfl
  · refine ⟨max n 0 + 1, by omega, ?_⟩
    have hs : Le (feval_listA A noGraph O P n (.Env tys vs) args)
        (feval_listA A noGraph O P (max n 0 + 1) (.Env tys vs) args) :=
      Inox.FMono.le_list fun e _ => Inox.FMono.feval_mono_all hO (by omega) e _
    have h := hl n
    rw [hp]
    revert h hs
    cases feval_listA A noGraph O P n (.Env tys vs) args with
    | Ok xs =>
      rintro hs ⟨bs, hb, h⟩
      rw [hs.ok rfl]
      simp only [hb, h]
      rw [ite_eq_right (by omega)]
      exact Inox.FMono.feval_mono_all hO (by omega) body _
    | Stuck => intro hs h; rw [hs.stuck rfl, h]; exact .inr rfl
    | OutOfFuel => intro hs h; rw [h]; exact .inl rfl

theorem applyCheck_both (hO : O.Sound) (hA : Inox.FLocal.ALocal A) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
    {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft) {Fs : List Fact} {t t' : Expr}
    (h : applyCheck fns Fs t t' = true) : Both A O P Fs t t' := by
  subst hP
  unfold applyCheck at h
  split at h
  · next f args =>
    split at h
    · next g ids pts U body hf =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hn, ha⟩, hb⟩, he⟩ := h
      rw [← Inox.Lowered.exprEq_eq _ _ _ he]
      refine apply_both hO hA ha fun k env hF n => ?_
      obtain ⟨tys, vs⟩ := env
      obtain rfl : tys = [] := by
        obtain ⟨f, hf, hn⟩ := List.any_eq_true.mp hn
        cases f <;> simp only [Bool.false_eq_true] at hn
        exact hF _ hf
      simp only [fevalA]
      cases feval_listA A noGraph O (.Program fns cs ss is eqm ft) n (.Env [] vs) args with
      | Ok xs =>
        simp only
        rw [fcallA]
        split
        · rfl
        · simp only [hf]
          cases hbs : bind_all ids xs with
          | Ok bs =>
            simp only [bind_types, env_types]
            exact (unfold_env (O := O) (P := .Program fns cs ss is eqm ft) hA (vs := vs) hbs (fun _ => rfl) hb).symm
          | Stuck | OutOfFuel => rfl
      | Stuck | OutOfFuel => rfl
    · cases h
  · next ps body args =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, he⟩ := h
    rw [← Inox.Lowered.exprEq_eq _ _ _ he]
    refine apply_both hO hA ha fun _ env _ n => ?_
    obtain ⟨tys, vs⟩ := env
    simp only [fevalA, capture]
    cases feval_listA A noGraph O (.Program fns cs ss is eqm ft) n (.Env tys vs) args with
    | Ok xs =>
      simp only [fapplyA_closure]
      split
      · rfl
      · cases hbs : bind_all (param_ids ps) xs with
        | Ok bs =>
          simp only [env_types, env_vars]
          refine (Inox.FLocal.flocal_all hA _).1 body (Nat.lt_succ_self _) (n - 1) tys _ _ fun z hz => ?_
          by_cases hi : z ∈ param_ids ps
          · exact lookup_bind_in _ _ hbs hi
          · rw [lookup_bind_out _ hbs hi, lookup_bind_out _ hbs hi]
            exact Inox.Local.agree_capture (.Lambda ps body) tys vs z
              (by
                have hm : mem_id z (param_ids ps) = false := by
                  rw [Bool.eq_false_iff]; exact fun h => hi (Inox.Canon.mem_id_iff.mp h)
                simp [occurs_free, hz, hm])
        | Stuck | OutOfFuel => rfl
    | Stuck | OutOfFuel => rfl
  · cases h

end

end Inox.Steps.Apply
