/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ForallTyped
public import Inox.TypedTerms.Witnessed
public import Inox.Lowered.SplitSound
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
# Quantifiers whose bodies are propositions

Where a quantifier of the input whose body compares function values by their values holds, the
quantifier of the query that `lowerForallP` lowers it to holds: its parameters stand for values of the
types of those of the input where the guards of the query hold (`GuardUp`), at which the body of the
quantifier of the input holds.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Vals} {CT : DCodes}

/-- Expressions that are propositions evaluate to a value that holds them. -/
theorem propForm_not_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env}
    {b : Expr} (h : Inox.FMono.propForm b = true) : fevalA A G O P m env b ≠ .Stuck := by
  cases b <;> simp only [Inox.FMono.propForm, Bool.false_eq_true] at h <;> rw [fevalA] <;> simp

/-- Under the parameters of a quantifier, the variables in scope are values of their declared types
(`LetCtx.under`). -/
theorem declV_under [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps) {Δ : Id → Option Ty} {vars : List Binding}
    (h : DeclV O Ps Δ vars) : ∀ {ps : List Param} {us : List Value} {bs : List Binding},
      DataTyped O Ps ps us → bind_all (param_ids ps) us = .Ok bs →
      DeclV O Ps (fun x => (declTy Ps (declParams ps) Δ x).filter fun T =>
        (((declParams ps).lookup x).isNone || !isFnTy T)) (append_env bs vars)
  | [], us, bs, _, hb, x, T, hx => by
    cases us with
    | nil =>
      simp only [param_ids, bind_all, Result.Ok.injEq] at hb
      subst hb
      exact h x T (Option.filter_eq_some_iff.mp hx).1
    | cons => simp [param_ids, bind_all] at hb
  | .Param y U :: ps, [], _, _, hb, _, _, _ => by simp [param_ids, bind_all] at hb
  | .Param y U :: ps, v :: vs, bs, ht, hb, x, T, hx => by
    simp only [param_ids] at hb
    rw [bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      simp only [append_env, lookup_var]
      by_cases hxy : x = y
      · subst hxy
        refine ⟨v, by simp only [dite_true], ?_⟩
        obtain ⟨hx, hn⟩ := Option.filter_eq_some_iff.mp hx
        simp only [declTy, declParams, List.map_cons, List.lookup_cons_self] at hx
        split at hx
        · next hok =>
          cases hx
          simp only [Bool.and_eq_true] at hok
          simp only [declParams, List.map_cons, List.lookup_cons_self, Option.isNone_some, Bool.false_or,
            Bool.not_eq_true'] at hn
          obtain ⟨E, hE⟩ := ht.1 hn
          exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hok.1.1) hok.1.2 (eqCovB_ok hok.2) hE
        · cases hx
      · simp only [hxy, dite_false]
        refine declV_under hO hTW h ht.2 hb0 x T ?_
        simpa only [declTy, declParams, List.map_cons, List.lookup_cons, beq_false_of_ne hxy] using hx
    · cases hb
    · cases hb

/-- The variables of the context `c` have the values `vars` in the input, which the query has in
`bsX`. -/
def LowCtxOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (c : LetCtx) (vars bsX : List Binding) : Prop :=
  (∃ B, EnvOk G O P S.cmap C S.kinds Cd B c.Γ (.Env [] vars) (.Env [] bsX) CT) ∧
    DeclV O Ps c.Δ vars

/-- The quantifiers that `A` lowers hold in the query where they do in the input, in the contexts
whose environments are of `Top` at the top level. -/
def QuantsOk (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes)
    (Good Top : List Binding → Prop) (A : LetCtx → Expr → Expr → Bool) : Prop :=
  ∀ c vars bsX, Good bsX → LowCtxOk G O Ps P S C Cd CT c vars bsX → (c.top = true → Top vars) →
    ∀ e e', A c e e' = true →
    (∃ f, ftruth noGraph O Ps f (.Env [] vars) e = .Ok true) →
    ∃ N : Int, ∀ m, N ≤ m → feval G O P m (.Env [] bsX) e' = .Ok (.BoolV true)

/-- The quantifiers of the input whose bodies are propositions are lowered by `lowerForallP` to
quantifiers that hold where they do, given that `plow` lowers the bodies to what holds where they do,
for the quantifiers in them that `lowerForallP` lowers. `Good` are the environments of the query, which
the parameters extend. At the top level, where the environment of the input is `E0`, the guards of
`tysD`, of types that mention the variables `vs`, are of `GuardUpD` in `E0`. -/
theorem lowerForallP_sound [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps) {M : List (Id × List Ty × Id)}
    {tys : List (Id × LK × Ty)} {tysD : List (Id × LK × Ty × List (Id × Expr))} {vs : List Id}
    {E0 : List Binding} {ge fe : Ty → Option (Ty × LK)} {D : List Data} {Sq : List Sig}
    {Γt : List (Id × Ty)} {plow : (LetCtx → Expr → Expr → Bool) → LetCtx → Expr → Expr → Bool}
    (hUp : ∀ γ x T p k g, guardedParam S M tys ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ GuardUp G O Ps P S C Cd CT g T T' k)
    (hUpD : ∀ bad γ x T p k g, guardedParamD S M tys tysD vs bad ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ (GuardUp G O Ps P S C Cd CT g T T' k ∨
        (∀ y ∈ bad, occurs_free_type y T = false) ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k))
    {Good : List Binding → Prop}
    (hGood : ∀ bsX xs ws bs, Good bsX → bind_all xs ws = .Ok bs → (∀ x ∈ xs, Γt.lookup x = none) →
      Good (append_env bs bsX))
    (hPlow : ∀ A, QuantsOk G O Ps P S C Cd CT Good (· = E0) A → ∀ c vars bsX, Good bsX →
      LowCtxOk G O Ps P S C Cd CT c vars bsX → c.top = false → ∀ q q', plow A c q q' = true →
      (∃ f, ftruth noGraph O Ps f (.Env [] vars) q = .Ok true) →
      ∃ N : Int, ∀ m, N ≤ m → PH O G P D Sq Γt (.Env [] bsX) m q') :
    ∀ n, QuantsOk G O Ps P S C Cd CT Good (· = E0)
      (lowerForallP S (declTy Ps) M tys tysD vs ge fe D Sq Γt plow n) := by
  intro n
  induction n with
  | zero => intro c vars bsX _ _ _ e e' h; simp [lowerForallP] at h
  | succ n ih =>
  intro c vars bsX hg ⟨⟨B, hΓ⟩, hΔ⟩ hTop e e' h ht
  have hUpC : ∀ bad γ x T p k g, guardedParamD S M tys (c.depTys tysD) vs bad ge fe γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧ (GuardUp G O Ps P S C Cd CT g T T' k ∨
        (vars = E0 ∧ ∀ y ∈ bad, occurs_free_type y T = false) ∧ GuardUpD G O Ps P S C Cd CT E0 g T T' k) := by
    intro bad γ x T p k g hg
    by_cases hct : c.top = true
    · simp only [LetCtx.depTys, hct, ite_true] at hg
      obtain ⟨T', rfl, hu⟩ := hUpD _ _ _ _ _ _ _ hg
      exact ⟨T', rfl, hu.imp_right fun ⟨hb, hd⟩ => ⟨⟨hTop hct, hb⟩, hd⟩⟩
    · simp only [LetCtx.depTys, hct, Bool.false_eq_true, ite_false, guardedParamD_nil] at hg
      obtain ⟨T', rfl, hu⟩ := hUp _ _ _ _ _ _ hg
      exact ⟨T', rfl, .inl hu⟩
  unfold lowerForallP at h
  split at h
  case h_2 => cases h
  case h_1 _ _ _ ps b ps' e1 hn =>
  cases hn
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hS0, hpf⟩, h⟩ := h
  split at h
  case h_2 => cases h
  case h_1 qs' ks gs hps =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hnd, hfr⟩, hq⟩, hfe⟩, hsh⟩, hpl⟩ := h
  generalize hb' : (if (guardsE (param_ids qs') gs).isEmpty = true then e1 else concl e1) = b' at *
  have hq := Inox.Lowered.exprEq_eq _ _ _ hq
  obtain ⟨fuel, ht⟩ := ht
  refine passume_true hO ⟨0, fun f _ => ?_⟩
  rw [hq, Inox.FMono.ftruth_forall]
  have hGP : GuardPsD G O Ps P S C Cd CT E0
      (fun T => vars = E0 ∧ ∀ y ∈ param_ids ps, occurs_free_type y T = false) ps qs' ks gs :=
    guardPsD_of (fun x T p k g hg => hUpC _ _ x T p k g hg) hps
  have hup := guarded_upD hO hTW hGP
    (Z := fun z => vars = E0 ∧ z ∉ param_ids ps ∧ occurs_free z (.Forall ps (.BooleanLiteral true)) = true)
    (fun x hx hz => hz.2.1 hx)
    (fun y T hm hQ z hz => ⟨hQ.1, fun hzp => by simp [hQ.2 z hzp] at hz, by
      simp only [occurs_free, Bool.or_eq_true]
      exact .inl (occurs_free_params_of_mem hm hz fun hzp => by simp [hQ.2 z hzp] at hz)⟩)
    (capture (.Env [] bsX) (.Forall qs' (.BooleanLiteral true)))
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs' hvs' _ => ?_
  obtain ⟨bbs, hbbs, hus⟩ := hup.2 vs' (hvs' (hTW.wfc (hup.1 vs')))
  obtain ⟨bs', hbs'⟩ := bind_all_len (param_ids qs') vs' (guardPsD_len hGP hbbs)
  have hlk := lookup_bind_all bsX hnd hbs'
  obtain ⟨N0, hN0, hge⟩ := guardsE_eval (xs := param_ids qs') hbbs
  have hge : ∀ m : Int, N0 ≤ m → feval_andA (asmC G O P) G O P m
      (.Env [] (append_env bs' bsX)) (guardsE (param_ids qs') gs) =
        .Ok (.BoolV (bbs.all id)) := fun m hm =>
    hge m hm _ hlk
  cases hall : bbs.all id with
  | false =>
    refine ⟨N0, ?_⟩
    simp only [ftinstanceA, hbs']
    exact Inox.FMono.ftruth_of_bool (underGuards_false (hall ▸ hge N0 (Int.le_refl _)))
  | true =>
    obtain ⟨us, hPs, hDV, hDT⟩ := hus hall
      (capture (.Env [] vars) (.Forall ps (.BooleanLiteral true))) (by simp [capture, env_types])
      fun z ⟨hv, _, hz⟩ => by
        rw [← hv]
        exact Inox.Local.agree_capture _ _ _ z hz
    obtain ⟨m, hm⟩ := forall_true_open hO hTW ht _ hPs (by
      rintro - ⟨bs, hbs⟩ ⟨ms, hms⟩
      simp only [finstanceA, hbs] at hms
      exact propForm_not_stuck hpf hms)
    simp only [ftinstanceA] at hm
    split at hm
    · next bs hbs =>
      have hfr' : ∀ x ∈ param_ids qs', Γt.lookup x = none := fun x hx => by
        simpa using List.all_eq_true.mp hfr x hx
      obtain ⟨N, hN⟩ := hPlow _ ih _ _ _ (hGood _ _ _ _ hg hbs' hfr')
        ⟨⟨B, envOk_forallsV hΓ hDV hbs hbs'⟩, declV_under hO hTW hΔ hDT hbs⟩ rfl _ _ hpl ⟨m, hm⟩
      refine ⟨max N N0, ?_⟩
      simp only [ftinstanceA, hbs']
      exact Inox.FMono.ftruth_of_bool (underGuards_true (hall ▸ hge _ (by omega))
        ((hN _ (le_max_left _ _)).2 hfe hsh))
    · cases hm
    · cases hm

end Inox.Joined
