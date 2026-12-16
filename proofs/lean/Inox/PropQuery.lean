/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnEq

/-!
# Solutions of the query where it compares functions by their values

`SolutionQ` is `Solution` where the expressions of the query hold in the reading `QH` of
`Inox/Bridge/Props.lean`, whose equalities of function values compare the integers of the model.
Its expressions are those of the base clauses with the assumptions of the source expressions
marked (`QTy`), so `QH` carries over to the expressions without the marks (`qh_of_q`), and the
assumptions hold (`qh_conds`): the base clauses are then true in the models that agree with a
solution (`base_true_of_solutionQ`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section PropQuery
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The values `vs` of the free variables `Γ` are a solution of the query `qs` in the reading
`QH`. -/
def SolutionQ (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (qs : List Expr) (vs : List Value) : Prop :=
  List.Forall₂ (HasV D) vs (Γ.map Prod.snd) ∧
    ∃ bs, bind_all (Γ.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ qs, ∃ n, ftruth G O P n (Env.Env [] bs) q = .Ok true ∨
        hasFnEq D S Γ q = true ∧ (inferQ D S Γ q).isSome ∧ QH G O P D S n Γ (Env.Env [] bs) q

/-- A solution is one in the reading `QH`. -/
theorem solutionQ_of {Γ : List (Id × Ty)} {qs : List Expr} {vs : List Value}
    (h : Solution G O P D Γ qs vs) : SolutionQ G O P D S Γ qs vs := by
  obtain ⟨hv, bs, hbs, hq⟩ := h
  exact ⟨hv, bs, hbs, fun q hq' => let ⟨n, hn⟩ := hq q hq'; ⟨n, .inl hn⟩⟩

/-- An expression of a solution holds in the reading `QH`. -/
theorem SolutionQ.qh {Γ : List (Id × Ty)} {bs : List Binding} {q : Expr} {n : Int}
    (hb : ftruth G O P n (Env.Env [] bs) q = .Ok true →
      feval G O P n (Env.Env [] bs) q = .Ok (.BoolV true))
    (h : ftruth G O P n (Env.Env [] bs) q = .Ok true ∨
        hasFnEq D S Γ q = true ∧ (inferQ D S Γ q).isSome ∧ QH G O P D S n Γ (Env.Env [] bs) q) :
    QH G O P D S n Γ (Env.Env [] bs) q := by
  rcases h with h | ⟨_, _, h⟩
  · exact .bool (hb h)
  · exact h

/-- `QH` and `QF` carry over to the expressions without the marks of the assumptions. -/
theorem qh_of_q {n : Int} {Γ : List (Id × Ty)} {env : Env} {e e' : Expr}
    (h : QTy D S Γ e e') :
    (QH G O P D S n Γ env e → QH G O P D S n Γ env e') ∧
      (QF G O P D S n Γ env e → QF G O P D S n Γ env e') := by
  induction h with
  | leaf => exact ⟨id, id⟩
  | assume _ hq ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | assume _ h => exact ih.1 h
      | bool h => exact .bool (eval_of_q (.assume ‹_› hq) _ _ h)
    · cases hf with
      | assume _ h => exact ih.2 h
      | bool h => exact .bool (eval_of_q (.assume ‹_› hq) _ _ h)
  | assumeQ hf hq _ =>
    refine ⟨fun hh => ?_, fun hf' => ?_⟩
    · cases hh with
      | bool h => exact .bool (eval_of_q (.assumeQ hf hq) _ _ h)
    · cases hf' with
      | bool h => exact .bool (eval_of_q (.assumeQ hf hq) _ _ h)
  | ite hc ha hb _ _ =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | bool h => exact .bool (eval_of_q (.ite hc ha hb) _ _ h)
    · cases hf with
      | bool h => exact .bool (eval_of_q (.ite hc ha hb) _ _ h)
  | @and es es' hl hz ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | and h =>
        refine .and fun e' he' => ?_
        obtain ⟨a, ha⟩ := exists_zip_right hl he'
        exact (ih _ ha).1 (h a (List.of_mem_zip ha).1)
      | bool h => exact .bool (eval_of_q (.and hl hz) _ _ h)
    · cases hf with
      | and he h =>
        obtain ⟨b, hb⟩ := exists_zip_left hl he
        exact .and (List.of_mem_zip hb).2 ((ih _ hb).2 h)
      | bool h => exact .bool (eval_of_q (.and hl hz) _ _ h)
  | @or es es' hl hz ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | or he h =>
        obtain ⟨b, hb⟩ := exists_zip_left hl he
        exact .or (List.of_mem_zip hb).2 ((ih _ hb).1 h)
      | bool h => exact .bool (eval_of_q (.or hl hz) _ _ h)
    · cases hf with
      | or h =>
        refine .or fun e' he' => ?_
        obtain ⟨a, ha⟩ := exists_zip_right hl he'
        exact (ih _ ha).2 (h a (List.of_mem_zip ha).1)
      | bool h => exact .bool (eval_of_q (.or hl hz) _ _ h)
  | not ha ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | not h => exact .not (ih.2 h)
      | bool h => exact .bool (eval_of_q (.not ha) _ _ h)
    · cases hf with
      | not h => exact .not (ih.1 h)
      | bool h => exact .bool (eval_of_q (.not ha) _ _ h)

/-- The assumptions of an expression that holds in the reading `QH` are true. -/
theorem qh_conds_lt (hO : O.Sound) {n : Int} {Γ : List (Id × Ty)} {env : Env} :
    ∀ (k : Nat) (q : Expr), sizeOf q < k → QH G O P D S n Γ env q →
      ∀ p ∈ condsE q, PHolds G O P n env p
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h, p, hp => by
    cases h with
    | bool h => exact cond_eval hO q h p hp
    | assume hp0 h =>
      simp only [condsE, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact pHolds_of_eval hp0
      · exact qh_conds_lt hO k _ (by simp at hk; omega) h p hp
    | and h =>
      rename_i es
      simp only [condsE, List.mem_flatMap] at hp
      obtain ⟨⟨e, he⟩, -, hp⟩ := hp
      have : sizeOf e < sizeOf es := List.sizeOf_lt_of_mem he
      exact qh_conds_lt hO k e (by simp at hk; omega) (h e he) p hp
    | fnEq _ _ _ _ => simp [condsE] at hp
    | not _ => simp [condsE] at hp
    | or _ _ => simp [condsE] at hp
    | impL _ => simp [condsE] at hp
    | impR _ => simp [condsE] at hp

theorem qh_conds (hO : O.Sound) {n : Int} {Γ : List (Id × Ty)} {env : Env} {q : Expr}
    (h : QH G O P D S n Γ env q) : ∀ p ∈ condsE q, PHolds G O P n env p :=
  qh_conds_lt hO _ q (Nat.lt_succ_self _) h

/-- The conjuncts (`atomsQ`) of an expression that evaluates to `true` evaluate to `true`. -/
theorem atomsQ_eval_lt {n : Int} {Γ : List (Id × Ty)} {env : Env} :
    ∀ (k : Nat) (e : Expr), sizeOf e < k → feval G O P n env e = .Ok (.BoolV true) →
      ∀ a ∈ atomsQ D S Γ e, feval G O P n env a = .Ok (.BoolV true)
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, e, hk, h, a, ha => by
    cases e
    case And es =>
      simp only [atomsQ, List.mem_flatMap] at ha
      simp only [Expr.And.sizeOf_spec] at hk
      rw [fevalA] at h
      obtain ⟨⟨e, he⟩, _, hae⟩ := ha
      have := List.sizeOf_lt_of_mem he
      exact atomsQ_eval_lt k e (by omega) (and_true_mem h e he) a hae
    case Assume p b =>
      simp only [atomsQ] at ha
      simp only [Expr.Assume.sizeOf_spec] at hk
      rw [fevalA] at h
      ok_split h
      split at h
      · exact atomsQ_eval_lt k b (by omega) h a ha
      · cases h
    case Not y =>
      simp only [atomsQ] at ha
      split at ha
      · rw [List.mem_singleton.mp ha]
        exact h
      · simp at ha
    case Equals x y =>
      simp only [atomsQ] at ha
      split at ha
      · simp at ha
      · rw [List.mem_singleton.mp ha]
        exact h
    all_goals first
      | (simp [atomsQ] at ha; done)
      | (simp only [atomsQ, List.mem_singleton] at ha
         rw [ha]
         exact h)

/-- The conjuncts (`atomsQ`) of an expression that holds in the reading `QH` evaluate to `true`:
a conjunct that is neither a connective nor an equality of function values holds in that reading
only where it evaluates to `true`. -/
theorem atomsQ_qh_lt {n : Int} {Γ : List (Id × Ty)} {env : Env} :
    ∀ (k : Nat) (e : Expr), sizeOf e < k → QH G O P D S n Γ env e →
      ∀ a ∈ atomsQ D S Γ e, feval G O P n env a = .Ok (.BoolV true)
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, e, hk, h, a, ha => by
    cases h with
    | fnEq hT _ _ _ => simp [atomsQ, hT] at ha
    | @not y hf =>
      simp only [atomsQ] at ha
      split at ha
      · next hl =>
        rw [List.mem_singleton.mp ha]
        cases hf with
        | fnEq hT _ _ _ => simp [leafQ, hT] at hl
        | not _ => simp [leafQ] at hl
        | and _ _ => simp [leafQ] at hl
        | or _ => simp [leafQ] at hl
        | imp _ _ => simp [leafQ] at hl
        | assume _ _ => simp [leafQ] at hl
        | bool hb =>
          rw [fevalA, Semantics.feval_boolA, hb]
          rfl
      · simp at ha
    | or _ _ => simp [atomsQ] at ha
    | impL _ => simp [atomsQ] at ha
    | impR _ => simp [atomsQ] at ha
    | and h =>
      rename_i es
      simp only [atomsQ, List.mem_flatMap] at ha
      simp only [Expr.And.sizeOf_spec] at hk
      obtain ⟨⟨e, he⟩, _, hae⟩ := ha
      have := List.sizeOf_lt_of_mem he
      exact atomsQ_qh_lt k e (by omega) (h e he) a hae
    | @assume p b _ h =>
      simp only [atomsQ] at ha
      simp only [Expr.Assume.sizeOf_spec] at hk
      exact atomsQ_qh_lt k b (by omega) h a ha
    | bool h => exact atomsQ_eval_lt _ _ (Nat.lt_succ_self _) h a ha

theorem atomsQ_qh {n : Int} {Γ : List (Id × Ty)} {env : Env} {e : Expr}
    (h : QH G O P D S n Γ env e) :
    ∀ a ∈ atomsQ D S Γ e, feval G O P n env a = .Ok (.BoolV true) :=
  atomsQ_qh_lt _ e (Nat.lt_succ_self _) h

/-- The base clauses are true in the models that agree with the calls and with a solution of the
query in the reading `QH`. -/
theorem base_true_of_solutionQ (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) (hct : ∀ n, CallTy G O P D S n) {Γ : List (Id × Ty)} {qs : List Expr}
    {base : List Term} (hB : BaseFor D S Γ qs base) {bs : List Binding}
    (hE : EnvTy D Γ (Env.Env [] bs))
    (hsol : ∀ q ∈ qs, ∃ n, feval G O P n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
        hasFnEq D S Γ q = true ∧ QH G O P D S n Γ (Env.Env [] bs) q) {M : SmtModel}
    (hw : model_wf M) (hc : ∀ n, CallsOk G O P D S n M) (hV : VarsOk D Γ (Env.Env [] bs) M) :
    ∀ t ∈ base, __smtx_model_eval M (__eo_to_smt t) = .Boolean true := by
  intro t ht
  obtain ⟨q, hq, h⟩ := hB t ht
  obtain ⟨n, hn⟩ := hsol q hq
  replace hn : QH G O P D S n Γ (Env.Env [] bs) q := by
    rcases hn with hn | ⟨_, hn⟩
    · exact .bool hn
    · exact hn
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · rw [htr, tr_of_q hqq]
    exact qh_sound hO hty hS hPD (hct n) hE hw (hc n) hV ((qh_of_q hqq).1 hn) (hasTy_of_q hqq)
  · rw [htr]
    exact bool_sound hO hty hS hPD (hct n) hE hw (hc n) hV hpt (eval_of_pHolds hpt (qh_conds hO hn p hp))

/-- `satisfies_star`, where the expressions of the base clauses hold in the reading `QH`. -/
theorem satisfies_starQ (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} (hΓ : VarsFresh D S Γ) {M0 : SmtModel}
    (hM0 : model_wf M0) (cd : Codes) {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd))
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) {base : List Term}
    (hbase : ∀ t ∈ base, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n, QH G O P D S n Γ (Env.Env [] bs) q) :
    Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd (varsModel D M0 Γ vs)) base := by
  have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 (wf_varsModel hS.data hM0 hvs) rfl
  refine ⟨hw, fun t ht => ?_⟩
  obtain ⟨q, hq, htr, n, hn⟩ := hbase t ht
  have hE : EnvTy D Γ (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup Γ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  rw [htr]
  exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hE hw
    (callsOk_star hO hty hS hP cd hM0 (wf_varsModel hS.data hM0 hvs) rfl n)
    (varsOk_star hΓ M0 cd hbs []) hn hq

end PropQuery

end Inox.Bridge
