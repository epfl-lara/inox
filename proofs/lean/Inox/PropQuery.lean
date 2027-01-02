/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnEq
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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
        qhOnly D S Γ q = true ∧ (inferQ D S Γ q).isSome ∧ QH G O P D S n Γ (Env.Env [] bs) q

/-- An expression of a solution holds in the reading `QH`. -/
theorem SolutionQ.qh {Γ : List (Id × Ty)} {bs : List Binding} {q : Expr} {n : Int}
    (hb : ftruth G O P n (Env.Env [] bs) q = .Ok true →
      feval G O P n (Env.Env [] bs) q = .Ok (.BoolV true))
    (h : ftruth G O P n (Env.Env [] bs) q = .Ok true ∨
        qhOnly D S Γ q = true ∧ (inferQ D S Γ q).isSome ∧ QH G O P D S n Γ (Env.Env [] bs) q) :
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
  | assumeQ hf hq ih =>
    refine ⟨fun hh => ?_, fun hf' => ?_⟩
    · cases hh with
      | assumeP _ h => exact ih.1 h
      | bool h => exact .bool (eval_of_q (.assumeQ hf hq) _ _ h)
    · cases hf' with
      | assumeP _ h => exact ih.2 h
      | bool h => exact .bool (eval_of_q (.assumeQ hf hq) _ _ h)
  | ite hc ha hb iha ihb =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | iteT hc' h => exact .iteT hc' (iha.1 h)
      | iteF hc' h => exact .iteF hc' (ihb.1 h)
      | bool h => exact .bool (eval_of_q (.ite hc ha hb) _ _ h)
    · cases hf with
      | iteT hc' h => exact .iteT hc' (iha.2 h)
      | iteF hc' h => exact .iteF hc' (ihb.2 h)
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
  | implies ha hb iha ihb =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | impL h => exact .impL (iha.2 h)
      | impR h => exact .impR (ihb.1 h)
      | bool h => exact .bool (eval_of_q (.implies ha hb) _ _ h)
    · cases hf with
      | imp h h' => exact .imp (iha.1 h) (ihb.2 h')
      | bool h => exact .bool (eval_of_q (.implies ha hb) _ _ h)

/-- The assumptions of an expression that holds in the reading `QH` are true. -/
theorem qh_conds_lt (hO : O.Sound) {n : Int} {Γ : List (Id × Ty)} {env : Env} :
    ∀ (k : Nat) (q : Expr), sizeOf q < k → QH G O P D S n Γ env q →
      ∀ p ∈ condsE q, PHolds G O P n env p
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h, p, hp => by
    cases h with
    | bool h => exact cond_eval hO q h p hp
    | assume hp0 h =>
      simp only [condsE, List.cons_append, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact pHolds_of_eval hp0
      · exact heldIn_eval hp0 p hp
      · exact qh_conds_lt hO k _ (by simp at hk; omega) h p hp
    | @assumeP a b hp0 h =>
      cases a with
      | Forall ps c =>
        simp only [condsE, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact cond_eval hO _ hp0 _ (by simp [condsE])
        · exact qh_conds_lt hO k _ (by simp at hk; omega) h p hp
      | _ => simp [condsE] at hp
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
    | iteT _ _ => simp [condsE] at hp
    | iteF _ _ => simp [condsE] at hp
    | eqT _ _ _ => simp [condsE] at hp
    | eqF _ _ _ => simp [condsE] at hp
    | fails _ _ _ _ => simp [condsE] at hp
    | refl => simp [condsE] at hp

theorem qh_conds (hO : O.Sound) {n : Int} {Γ : List (Id × Ty)} {env : Env} {q : Expr}
    (h : QH G O P D S n Γ env q) : ∀ p ∈ condsE q, PHolds G O P n env p :=
  qh_conds_lt hO _ q (Nat.lt_succ_self _) h

theorem feval_and_bool {n : Int} {env : Env} : ∀ {es : List Expr} {v : Value},
    feval_and G O P n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [feval_andA] at h; cases h; exact ⟨true, rfl⟩
  | e :: es, v, h => by
    rw [feval_andA] at h
    ok_split h
    split at h
    · exact feval_and_bool h
    · cases h; exact ⟨false, rfl⟩

/-- A conjunction under assumptions that holds evaluates to `true`. -/
theorem endsAnd_eval {n : Int} {env : Env} {q : Expr} (hq : endsAnd q = true)
    (h : ftruth G O P n env q = .Ok true) : feval G O P n env q = .Ok (.BoolV true) := by
  have hb : ∀ {e : Expr}, endsAnd e = true → ∀ {v : Value}, feval G O P n env e = .Ok v → ∃ b, v = .BoolV b := by
    intro e
    induction e using endsAnd.induct with
    | case1 es =>
      intro _ v hv
      rw [fevalA] at hv
      exact feval_and_bool hv
    | case2 p b ih =>
      intro he v hv
      rw [endsAnd] at he
      rw [fevalA] at hv
      ok_split hv
      split at hv
      · exact ih he hv
      · cases hv
    | case3 p b ih =>
      intro he v hv
      exact ih he (Inox.FMono.feval_propAssume_body hv)
    | case4 e h1 h2 h3 =>
      intro he
      rw [endsAnd.eq_def] at he
      split at he <;> simp_all
  exact Inox.FMono.ftruth_bool h fun v hv => hb hq hv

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
      simp only [atomsQ, List.mem_cons] at ha
      simp only [Expr.Assume.sizeOf_spec] at hk
      rw [fevalA] at h
      ok_split h
      next hp =>
      split at h
      · next hb =>
        rcases ha with rfl | ha
        · subst hb
          exact eval_bool_ok hp
        · exact atomsQ_eval_lt k b (by omega) h a ha
      · cases h
    case PropAssume p b =>
      simp only [atomsQ, List.mem_cons] at ha
      simp only [Expr.PropAssume.sizeOf_spec] at hk
      rcases ha with rfl | ha
      · rw [fevalA] at h ⊢
        split at h
        · simp only [fevalA]
        · cases h
        · cases h
      · exact atomsQ_eval_lt k b (by omega) (Inox.FMono.feval_propAssume_body h) a ha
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
    case FunctionInvocation f tps args =>
      cases tps
      · simp only [atomsQ] at ha
        split at ha
        · simp at ha
        · rw [List.mem_singleton.mp ha]
          exact h
      · simp only [atomsQ, List.mem_singleton] at ha
        rw [ha]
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
        | assumeP _ _ => simp [leafQ] at hl
        | iteT _ _ => simp [leafQ] at hl
        | iteF _ _ => simp [leafQ] at hl
        | neTF hT _ _ => simp [leafQ, hT, boolTyE] at hl
        | neFT hT _ _ => simp [leafQ, hT, boolTyE] at hl
        | called hs hf _ _ => simp [leafQ, failS, hs, hf] at hl
        | bool hb =>
          rw [fevalA, Semantics.feval_boolA, hb]
          rfl
      · simp at ha
    | or _ _ => simp [atomsQ] at ha
    | impL _ => simp [atomsQ] at ha
    | impR _ => simp [atomsQ] at ha
    | iteT _ _ => simp [atomsQ] at ha
    | iteF _ _ => simp [atomsQ] at ha
    | eqT hT _ _ => simp [atomsQ, hT, boolTyE] at ha
    | eqF hT _ _ => simp [atomsQ, hT, boolTyE] at ha
    | fails hs hf _ _ => simp [atomsQ, failS, hs, hf] at ha
    | refl => simp [atomsQ, exprBeq_refl] at ha
    | and h =>
      rename_i es
      simp only [atomsQ, List.mem_flatMap] at ha
      simp only [Expr.And.sizeOf_spec] at hk
      obtain ⟨⟨e, he⟩, _, hae⟩ := ha
      have := List.sizeOf_lt_of_mem he
      exact atomsQ_qh_lt k e (by omega) (h e he) a hae
    | @assume p b hp h =>
      simp only [atomsQ, List.mem_cons] at ha
      simp only [Expr.Assume.sizeOf_spec] at hk
      rcases ha with rfl | ha
      · exact hp
      · exact atomsQ_qh_lt k b (by omega) h a ha
    | @assumeP p b hp h =>
      simp only [atomsQ, List.mem_cons] at ha
      simp only [Expr.PropAssume.sizeOf_spec] at hk
      rcases ha with rfl | ha
      · exact hp
      · exact atomsQ_qh_lt k b (by omega) h a ha
    | bool h => exact atomsQ_eval_lt _ _ (Nat.lt_succ_self _) h a ha

theorem atomsQ_qh {n : Int} {Γ : List (Id × Ty)} {env : Env} {e : Expr}
    (h : QH G O P D S n Γ env e) :
    ∀ a ∈ atomsQ D S Γ e, feval G O P n env a = .Ok (.BoolV true) :=
  atomsQ_qh_lt _ e (Nat.lt_succ_self _) h

end PropQuery

end Inox.Bridge
