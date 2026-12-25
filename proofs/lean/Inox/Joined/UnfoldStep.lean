/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.Never
public import Inox.Joined.StepIn
public import Inox.Steps.Apply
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

/-- The call and the body under lets of the parameters have the same results. -/
theorem unfoldCheck_keeps (hO : O.Sound) {A : Asm} (hA : Inox.FLocal.ALocal A) {t t' : Expr}
    (h : unfoldCheck (pFs P) t t' = true) (vs : List Binding) (m : Int) :
    Le (fevalA A noGraph O P m (.Env [] vs) t) (fevalA A noGraph O P m (.Env [] vs) t') := by
  unfold unfoldCheck at h
  split at h
  · next f args =>
    split at h
    · next g ids pts U body hf =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, he⟩ := h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
      have hl := letArgs_eval hA (O := O) (P := P) (k := m) (tys := []) (vs := vs) (b := body) (vs' := vs)
        ha fun _ _ _ _ => rfl
      simp only [fevalA]
      revert hl
      cases feval_listA A noGraph O P m (.Env [] vs) args with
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
          have := Inox.FMono.feval_mono_all (A := A) (G := noGraph)
            (P := .Program fs cs ss is eqs ft) hO (show m - 1 ≤ m by omega) body (.Env [] bs)
          rwa [unfold_env hA hbs hz hb]
    · cases h
  · cases h

/-- The call has the results of the body under lets of the parameters. -/
theorem unfoldCheck_back (hO : O.Sound) {A : Asm} (hA : Inox.FLocal.ALocal A) {t t' : Expr} (h : unfoldCheck (pFs P) t t' = true)
    (vs : List Binding) (m : Int) (hm : 0 ≤ m) :
    Le (fevalA A noGraph O P m (.Env [] vs) t') (fevalA A noGraph O P (m + 1) (.Env [] vs) t) := by
  unfold unfoldCheck at h
  split at h
  · next f args =>
    split at h
    · next g ids pts U body hf =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, he⟩ := h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
      have hl := letArgs_eval hA (O := O) (P := P) (k := m) (tys := []) (vs := vs) (b := body) (vs' := vs)
        ha fun _ _ _ _ => rfl
      have hs : Le (feval_listA A noGraph O P m (.Env [] vs) args)
          (feval_listA A noGraph O P (m + 1) (.Env [] vs) args) :=
        Inox.FMono.le_list fun e _ => Inox.FMono.feval_mono_all hO (by omega) e _
      simp only [fevalA]
      revert hl hs
      cases feval_listA A noGraph O P m (.Env [] vs) args with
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
          rw [unfold_env hA hbs hz hb]
          exact Le.refl _
    · cases h
  · cases h

end

end Inox.Joined
