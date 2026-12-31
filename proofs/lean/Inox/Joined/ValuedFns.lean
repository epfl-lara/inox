/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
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
# Function values whose applications always have a value

`hasIn W fs cs ss GT n F Γ e Tss` checks that the function value of the expression `e`, if it has one, has a value
at every arguments of the first types of `Tss`, which has a value at every ones of the second, and so on (`HasAll`,
`hasIn_sound`). The expression is a lambda whose body always has a value (`valuedIn`), or takes such a function value
from an application, a conditional, a let, an assumption or a call of a function of the program, or is a variable
of `F`: so `(λx. λy. x + y)(1)` has a value at every integer, whether functions are total or not.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- `hasIn`, within `n` of the expressions and calls of `e`. -/
def hasIn (W : List (Callee × List Ty × List Ty)) (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → Known → List (Id × Ty) → Expr → List (List Ty) → Bool
  | _, _, _, _, _, [] => true
  | 0, _, _, _, _, _ :: _ => false
  | n + 1, σ, F, Γ, e, Ts :: Tss => match e with
    | .Variable x => Tss.isEmpty && (F.funs.lookup x).any (ebeqs Ts)
    | .Lambda ps b => (param_ids ps).length == Ts.length &&
      (match tcE cs ss GT σ Γ e with
        | some (.FunctionType Us _) => ebeqs Us Ts
        | _ => false) &&
      let F' := F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps)
      valuedIn W fs cs ss GT noRich 1000 false σ F' ((param_ids ps).zip Ts ++ Γ) b &&
        hasIn W fs cs ss GT n σ F' ((param_ids ps).zip Ts ++ Γ) b Tss
    | .Let y v b => match tcE cs ss GT σ Γ v with
      | some T => hasIn W fs cs ss GT n σ (F.keep (· != y)) ((y, T) :: Γ) b (Ts :: Tss)
      | none => false
    | .IfExpr c a b => hasIn W fs cs ss GT n σ (F.assume true c) Γ a (Ts :: Tss) &&
      hasIn W fs cs ss GT n σ (F.assume false c) Γ b (Ts :: Tss)
    | .Assume c b => hasIn W fs cs ss GT n σ (F.assume true c) Γ b (Ts :: Tss)
    | .Application f es => match tcL cs ss GT σ Γ es with
      | some As => hasIn W fs cs ss GT n σ F Γ f (As :: Ts :: Tss)
      | none => false
    | .FunctionInvocation f tps es =>
      let θ := erase_all (tps.map (esubst fun x => σ.lookup x))
      match tcL cs ss GT σ Γ es, lookup_fun fs f, findInst GT f θ with
      | some As, .Ok (.FunDef _ tparams xs _ _ b), some (Us, _) => xs.length == As.length && ebeqs As (erase_all Us) &&
        hasIn (if tps.isEmpty then W else W.filter (·.2.1.isEmpty)) fs cs ss GT n (tparams.zip θ) {} (xs.zip Us) b (Ts :: Tss)
      | _, _, _ => false
    | _ => false

/-- The function value `v` has a value at every arguments of the first types, which has one at every ones of the
second, and so on. -/
def HasAll (O : Oracle) (P : Program) : List (List Ty) → Value → Prop
  | [], _ => True
  | Ts :: Tss, v => ∀ ys, TCVL O P Ts ys → ∃ a, Has O P v ys a ∧ HasAll O P Tss a

variable {O : Oracle} {P : Program}

/-- The values of the expressions `es` are of their types. -/
theorem tcvl_eval_sub [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hO : EvalOk O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT) {σ Γ Γ0 : List (Id × Ty)}
    {tys : List TypeBinding} {vs vs0 : List Binding} (hRt : Rooted Γ0 vs0 Γ vs) (hV : CtxV O P Γ vs)
    (hag : TyAgree σ tys) {m : Int} :
    ∀ {es : List Expr} {As : List Ty} {xs : List Value}, tcL (pCs P) (pSs P) GT σ Γ es = some As →
      (∀ a ∈ es, LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ a) → (∀ a ∈ es, CtxBound Γ vs a) →
      eval_list O P true m (.Env tys vs) es = .Ok xs → TCVL O P As xs
  | [], As, xs, hT, _, _, h => by
    simp only [tcL, Option.some.injEq] at hT; subst hT
    simp only [eval_list, Result.Ok.injEq] at h; subst h
    exact .nil
  | e :: es, As, xs, hT, hL, hB, h => by
    simp only [tcL] at hT
    split at hT
    · next T Ts hT1 hTs =>
      cases hT
      rw [eval_list] at h
      split at h
      · next v hv =>
        split at h
        · next ws hws =>
          cases h
          have := tcva_eval_sub hO.rest hO.call m hGT hT1 (hL e (.head _)) hRt hV (hB e (.head _)) hag v hv
          rw [tcE_erased' hT1] at this
          exact .cons this (tcvl_eval_sub hO hGT hRt hV hag hTs (fun a ha => hL a (.tail _ ha))
            (fun a ha => hB a (.tail _ ha)) hws)
        · cases h
        · cases h
      · cases h
      · cases h
    · cases hT

set_option maxHeartbeats 1000000 in
/-- A function value of an expression of `hasIn` has values as `HasAll` says. -/
theorem hasIn_sound [EvalAdmits (.admitted O P) P] [CollsOk (.admitted O P) O P] (hS : O.Sound) (hO : EvalOk O P)
    {R : Ty → Value → Prop}
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub P GT)
    {E : List (Id × Ty) → List Binding → Prop} (hA : Rich O P GT noRich R E) :
    ∀ (n : Nat) {W : List (Callee × List Ty × List Ty)} (_ : CallsV O P R W) {σ : List (Id × Ty)} {tys : List TypeBinding}
      (_ : ((∀ w ∈ W, w.2.1 = []) ∨ tys = []) ∧ (σ = [] → tys = [])) (_ : TyAgree σ tys) (F : Known) (Γ : List (Id × Ty)) (e : Expr) (Tss : List (List Ty)) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      hasIn W (pFs P) (pCs P) (pSs P) GT n σ F Γ e Tss = true →
      LamsAt (.admitted O P) P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxV O P Γ vs → CtxBound Γ vs e →
      KnownV (.admitted O P) O P tys F vs → ∀ {m : Int} {v : Value}, eval O P true m (.Env tys vs) e = .Ok v →
      HasAll O P Tss v
  | _, _, _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | 0, _, _, _, _, _, _, _, _, _, _ :: _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [hasIn] at h
  | n + 1, W, hW, σ, tys, hwt, hag, F, Γ, e, Ts :: Tss, vs, Γ0, vs0, h, hL, hRt, hV, hB, hF, m, v, hv => by
    cases e <;> simp only [hasIn, Bool.false_eq_true] at h
    case Variable x =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true] at h
      obtain ⟨rfl, Us, hU, he⟩ := h
      obtain rfl := ebeqs_sound he
      simp only [eval, env_vars] at hv
      exact fun ys hys => (hF.funs x _ v hU hv ys hys).imp fun a ha => ⟨ha, trivial⟩
    case Lambda ps b =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, hT⟩, hb, hr⟩ := h
      split at hT
      swap
      · cases hT
      next Us U hTe =>
      obtain rfl := ebeqs_sound hT
      simp only [eval, Result.Ok.injEq] at hv
      subst hv
      intro ys hys
      obtain ⟨cs, hcs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hys))
      have hocc : ∀ x, mem_id x (param_ids ps) = false → occurs_free x b = true →
          occurs_free x (.Lambda ps b) = true := fun x h1 h2 => by simp [occurs_free, h1, h2]
      have hLb : LamsAt (.admitted O P) P GT σ Γ tys (sort_bindings (trim_vars (.Lambda ps b) [] vs))
          ((param_ids ps).zip Us ++ Γ) b := by
        simp only [tcE] at hTe
        obtain ⟨V, hb, he⟩ := Option.map_eq_some_iff.mp hTe
        cases he
        exact lamsAt_apply (tys := tys) hGT hb hB.trim (ctxV_trim hV _) hag
          (hL.at .lam hb hag hB.trim (ctxV_trim hV _)
            (hRt.at fun x hx => Inox.Canon.lookup_sort_trim hx vs))
      have hUs : erase_all Us = Us := by
        have := tcE_erased' hTe
        simp only [erase, Ty.FunctionType.injEq] at this
        exact this.1
      have hR' : Rooted Γ (sort_bindings (trim_vars (.Lambda ps b) [] vs)) ((param_ids ps).zip Us ++ Γ)
          (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) :=
        Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hl hcs
      have hV' := ctxV_bind (ctxV_trim hV (.Lambda ps b)) (by rw [hUs]; exact hys) hcs
      have hB' : CtxBound ((param_ids ps).zip Us ++ Γ) (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) b :=
        CtxBound.bind hl hcs fun x h1 h2 => hB.trim x (hocc x h1 h2)
      have hF' : KnownV (.admitted O P) O P tys (F.keep fun x => occurs_free x (.Lambda ps b) && !mem_id x (param_ids ps))
          (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) := knownV_keep hF fun x hx => by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
        rw [Inox.Bridge.lookup_bind_not _ hcs fun hm => by simp [Inox.Canon.mem_id_iff.mpr hm] at hx]
        exact Inox.Canon.lookup_sort_trim hx.1 vs
      obtain ⟨a, ⟨k, hk⟩, -⟩ := valuedIn_sound hO hW hGT hA _ _ ⟨hwt.1.imp_left fun h => ⟨h, fun h => by cases h⟩, hwt.2⟩ hag _ _ b _ hb hLb hR'
        hV' hB' hF' (fun h => by cases h)
      refine ⟨a, ⟨max k 0 + 1, ?_⟩, hasIn_sound hS hO hGT hA n hW hwt hag _ _ b Tss _ hr hLb hR' hV' hB' hF' hk⟩
      have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
      simp only [apply, capture, hn, hcs, dite_false, add_sub_cancel_right]
      exact eval_up hO (le_max_left _ _) hk
    case Let y w b =>
      split at h
      swap
      · cases h
      next T hT =>
      rw [eval] at hv
      split at hv
      · next u hu =>
        have hw := tcva_eval_sub hO.rest hO.call m hGT hT (fun Δ ps b hm => hL Δ ps b (.letA hm)) hRt hV
          (fun x hx => hB x (by simp [occurs_free, hx])) hag u hu
        exact hasIn_sound hS hO hGT hA n hW hwt hag _ _ b _ (.Binding y u :: vs) h
          (fun Δ ps b hm => hL Δ ps b (.letV hT hm)) (hRt.cons y T u) (ctxV_cons hV y hw)
          (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T u)
          (knownV_keep hF fun x hx => by
            have hxy : x ≠ y := by simpa using hx
            simp [lookup_var, hxy]) hv
      · cases hv
      · cases hv
    case IfExpr c a b =>
      simp only [Bool.and_eq_true] at h
      rw [eval, eval_bool] at hv
      cases hc : eval O P true m (.Env tys vs) c with
      | Stuck => simp [hc] at hv
      | OutOfFuel => simp [hc] at hv
      | Ok u =>
        rw [hc] at hv
        cases u <;> simp only [reduceCtorEq] at hv
        rename_i t
        cases t
        · exact hasIn_sound hS hO hGT hA n hW hwt hag _ _ b _ vs h.2 (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF hc) (by simpa using hv)
        · exact hasIn_sound hS hO hGT hA n hW hwt hag _ _ a _ vs h.1 (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF hc) (by simpa using hv)
    case Assume c b =>
      rw [eval, eval_bool] at hv
      cases hc : eval O P true m (.Env tys vs) c with
      | Stuck => simp [hc] at hv
      | OutOfFuel => simp [hc] at hv
      | Ok u =>
        rw [hc] at hv
        cases u <;> simp only [reduceCtorEq] at hv
        rename_i t
        cases t
        · simp at hv
        · exact hasIn_sound hS hO hGT hA n hW hwt hag _ _ b _ vs h (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) (knownV_assume hF hc) (by simpa using hv)
    case Application f es =>
      split at h
      swap
      · cases h
      next As hAs =>
      rw [eval] at hv
      split at hv
      · next w hw =>
        split at hv
        · next xs hxs =>
          have hx := tcvl_eval_sub hO hGT hRt hV hag hAs (fun a ha => hL.kid (by simp [valKids, ha]))
            (fun a ha x hx => hB x (by simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hxs
          obtain ⟨a, ha, hr⟩ := hasIn_sound hS hO hGT hA n hW hwt hag _ _ f _ vs h (hL.kid (by simp [valKids])) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) hF hw xs hx
          rw [Has.unique hS ⟨m, hv⟩ ha]
          exact hr
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    case FunctionInvocation f tps es =>
      split at h
      swap
      · cases h
      next As g tparams xs pts r b Us U hAs hg hfi =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hl, hAT⟩, h⟩ := h
      have hAT := ebeqs_sound hAT
      have hlT : xs.length = Us.length := by rw [hl, hAT, erase_all_len]
      rw [eval] at hv
      split at hv
      · next ws hws =>
        have hx := tcvl_eval_sub hO hGT hRt hV hag hAs (fun a ha => hL.kid (by simp [valKids, ha]))
          (fun a ha x hx => hB x (by simp [occurs_free, occurs_free_exprs_of_mem hx ha])) hws
        obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
        have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
        have hv' : eval O P true (m - 1) (.Env (bind_types tparams tps tys) bs) b = .Ok v := by
          obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
          simp only [pFs] at hg
          simp only [call, hg, hbs, env_types] at hv
          split at hv
          · cases hv
          · exact hv
        obtain ⟨hTO, hLb⟩ := lamsOk_call (A := .admitted O P) hGT hfi hg
        have hTO := hTO (tyAgree_map hag tps)
        have hW' : CallsV O P R (if tps.isEmpty then W else W.filter (·.2.1.isEmpty)) := by
          split
          · exact hW
          · exact fun q hq => hW q (List.mem_filter.mp hq).1
        have hw : (∀ w ∈ (if tps.isEmpty then W else W.filter (·.2.1.isEmpty)), w.2.1 = []) ∨
            bind_types tparams tps tys = [] := by
          cases tps with
          | nil => exact .inr (by cases tparams <;> simp [bind_types])
          | cons => exact .inl fun w hw => List.isEmpty_iff.mp (List.mem_filter.mp hw).2
        exact hasIn_sound hS hO hGT hA n hW' ⟨hw, hTO.1⟩ (tyAgree_bind hag tparams tps) {} (xs.zip Us) b _ bs h
          (hLb.root (.inr hTO)) rooted_self
          (by
            have := ctxV_bind (A := .admitted O P) (P := P) (ctxV_nil (vs := [])) (ids := xs) (Ts := Us)
              (hAT ▸ hx) hbs
            rwa [List.append_nil, hap] at this)
          (by
            have := CtxBound.bind (Γ := []) (vs := []) (b := b) hlT hbs fun x _ _ => by
              simp [ibVarTy, lookup_var]
            rwa [List.append_nil, hap] at this)
          knownV_nil hv'
      · cases hv
      · cases hv
  termination_by n => n

end Inox.Joined
