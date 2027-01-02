/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
public import Inox.Joined.TypedEvalIn
public import Inox.Joined.GenericCheck
public import Inox.FEq
public import Inox.QEquiv
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The truth of queries agrees across programs that differ only in their interpretations

A query that is typed through its propositions (`tcQ`) has the same truth (`ftruth`) in two
programs that differ only in their interpretations (`ftruth_interps_iff`), under the hypotheses of
`eval_interps_iff` for the oracles with any answers, where nothing is assumed, and where the
oracle determines the types of the parameters of its quantifiers alike in both programs
(`ParamsAgree`).

`tcQ` types the leaves of a proposition, the expressions that `ftruth` evaluates, as Booleans
without lambdas, and the bodies of its quantifiers under their parameters. It takes no comparisons
of functions (`ExtEquals`, `ExtElementOfSet`, `ExtSubsetOf`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- The context of the body of a quantifier of the parameters `ps` under the context `Γ`. -/
def forallCtx (ps : List Param) (Γ : List (Id × Ty)) : List (Id × Ty) :=
  (param_ids ps).zip (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x)))
    ++ Γ

mutual
/-- The proposition `e` is typed in the context `Γ` through its propositions: its leaves are
Booleans without lambdas, and its quantifiers have parameters that `pok` takes and typed bodies. -/
def tcQ (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (pok : List (Id × Ty) → List Param → Bool) (Γ : List (Id × Ty)) : Expr → Bool
  | .PropAnd es | .PropOr es => tcQs cs ss GT pok Γ es
  | .PropImplies a b | .PropEquals a b => tcQ cs ss GT pok Γ a && tcQ cs ss GT pok Γ b
  | .PropNot a => tcQ cs ss GT pok Γ a
  | .PropIf c t f => tcQ cs ss GT pok Γ c && tcQ cs ss GT pok Γ t && tcQ cs ss GT pok Γ f
  | .Forall ps b => pok Γ ps && tcQ cs ss GT pok (forallCtx ps Γ) b
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => false
  | e => isTy .BooleanType (tcE cs ss GT [] Γ e) && !hasLam 1000000 e

def tcQs (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (pok : List (Id × Ty) → List Param → Bool) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => tcQ cs ss GT pok Γ e && tcQs cs ss GT pok Γ es
end

/-- `p` holds of the leaves of the proposition `e`, the expressions that `ftruth` evaluates. -/
def QLeaves (p : Expr → Prop) : Expr → Prop
  | .PropAnd es | .PropOr es => ∀ a, (h : a ∈ es) → QLeaves p a
  | .PropImplies a b | .PropEquals a b => QLeaves p a ∧ QLeaves p b
  | .PropNot a => QLeaves p a
  | .PropIf c t f => QLeaves p c ∧ QLeaves p t ∧ QLeaves p f
  | .Forall _ b => QLeaves p b
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => True
  | e => p e
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (simp_wf; have := List.sizeOf_lt_of_mem h; omega)
    | (simp_wf; omega)
    | simp_wf

/-- `Γ` has the types of the free variables of the parameters `ps` that `vars` binds, and of no
other free variable of them. -/
def PsBound (Γ : List (Id × Ty)) (vars : List Binding) (ps : List Param) : Prop :=
  ∀ x, occurs_free_params x ps = true → ((ibVarTy Γ x).isSome = true ↔ ∃ a, lookup_var vars x = .Ok a)

/-- The oracle determines alike in `P` and `P'` whether values have the types of parameters that
`pok` takes in `Γ`, in environments of no type bindings and of values of `TCVA A P0` of the types
of `Γ` that bind the free variables of the parameters; and the values that it doesn't determine to
be of other types in `P` are values of `TCVA A P0` at their types. -/
structure ParamsAgree (A : Ask) (O : Oracle) (P0 P P' : Program)
    (pok : List (Id × Ty) → List Param → Bool) : Prop where
  det : ∀ Γ vars vs ps β, pok Γ ps = true → CtxVA A P0 Γ vars → PsBound Γ vars ps →
    (O.DetC QEquiv.SQ (.params_have_types P (.Env [] vars) vs ps) β ↔
      O.DetC QEquiv.SQ (.params_have_types P' (.Env [] vars) vs ps) β)
  typed : ∀ Γ vars vs ps, pok Γ ps = true → CtxVA A P0 Γ vars → PsBound Γ vars ps →
    (O.WFC (.params_have_types P (.Env [] vars) vs ps) →
      O.params_have_types P (.Env [] vars) vs ps = true) →
    TCVLA A P0 (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs


/-! ## Leaves and forms -/

theorem tcQ_leaf {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {pok : List (Id × Ty) → List Param → Bool} {Γ : List (Id × Ty)} {e : Expr} (h : Inox.FMono.propForm e = false) :
    tcQ cs ss GT pok Γ e = (isTy .BooleanType (tcE cs ss GT [] Γ e) && !hasLam 1000000 e) := by
  cases e <;> simp [Inox.FMono.propForm] at h <;> simp only [tcQ]

theorem qLeaves_leaf {p : Expr → Prop} {e : Expr} (h : Inox.FMono.propForm e = false) :
    QLeaves p e = p e := by
  cases e <;> simp [Inox.FMono.propForm] at h <;> simp only [QLeaves]

theorem tcva_bool_shape {A : Ask} {P : Program} {v : Value} (h : TCVA A P .BooleanType v) :
    ∃ b, v = .BoolV b := by
  cases h with
  | base h => cases v <;> simp [baseV] at h ⊢

theorem lamsAt_of_hasLam {A : Ask} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ0 Γ : List (Id × Ty)} {tys : List TypeBinding} {vs0 : List Binding} {e : Expr}
    (h : hasLam 1000000 e = false) (he : AsmsOk (fun _ => False) e) : LamsAt A P GT σ Γ0 tys vs0 Γ e :=
  ⟨fun _ _ _ hm => by
    have := hasLam_of_lamIn hm 1000000
    simp [h] at this, fun _ _ hp => (AsmsOk.assumed hp.assumed he).elim⟩

/-- Evaluation of the proofs, without a graph, where the assumptions read only what they capture,
is evaluation with the oracle of the answers of the assignment. -/
theorem feval_as_eval {A : Inox.Semantics.Asm} {O : Oracle} {P : Program}
    (hcap : ∀ env p, A.as (capture env p) p = A.as env p) (n : Int) (env : Env) (e : Expr) :
    fevalA A noGraph O P n env e = eval (O.withAnswers (Inox.FMono.qaOf A)) P true n env e := by
  rw [Inox.FMono.feval_eq hcap, Inox.QEquiv.eval_with_eq]


/-! ## The truth in one program, and in the other -/

/-- The hypotheses of one direction, from `P₁` to `P₂`, with values typed in `P`. -/
structure TruthDir (A : Ask) (O : Oracle) (P P₁ P₂ : Program) (pok : List (Id × Ty) → List Param → Bool) : Prop where
  h₁ : AlikeBut P P₁
  h₂ : AlikeBut P P₂
  agree : ∀ qa qa' n, EvAgree A P (fun _ => False) (O.withAnswers qa) P₁ (O.withAnswers qa') P₂ n
  typed : ∀ qa qa', TypedBy A P (O.withAnswers qa) P₁ (O.withAnswers qa') P₂
  det : ∀ Γ vars vs ps β, pok Γ ps = true → CtxVA A P Γ vars → PsBound Γ vars ps →
    (O.DetC QEquiv.SQ (.params_have_types P₁ (.Env [] vars) vs ps) β ↔
      O.DetC QEquiv.SQ (.params_have_types P₂ (.Env [] vars) vs ps) β)
  ty : ∀ Γ vars vs ps, pok Γ ps = true → CtxVA A P Γ vars → PsBound Γ vars ps →
    (O.WFC (.params_have_types P₁ (.Env [] vars) vs ps) →
      O.params_have_types P₁ (.Env [] vars) vs ps = true) →
    TCVLA A P (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs

/-- The truth of `e` with `A₂` in `P₂` is eventually that with `A₁` in `P₁`, where that doesn't run
out of fuel. -/
abbrev TrAt (O : Oracle) (A₁ : Inox.Semantics.Asm) (P₁ : Program) (A₂ : Inox.Semantics.Asm)
    (P₂ : Program) (n : Int) (env : Env) (e : Expr) : Prop :=
  ftruthA A₁ noGraph O P₁ n env e ≠ .OutOfFuel →
    EvIs (fun m => ftruthA A₂ noGraph O P₂ m env e) (ftruthA A₁ noGraph O P₁ n env e)

section
variable {O : Oracle} {A₁ A₂ : Inox.Semantics.Asm} {P₁ P₂ : Program} {n : Int} {env : Env}

theorem ev_allA : ∀ {es : List Expr}, (∀ a ∈ es, TrAt O A₁ P₁ A₂ P₂ n env a) →
    ftruth_allA A₁ noGraph O P₁ n env es ≠ .OutOfFuel →
    EvIs (fun m => ftruth_allA A₂ noGraph O P₂ m env es) (ftruth_allA A₁ noGraph O P₁ n env es)
  | [], _, _ => ⟨0, fun m _ => by simp only [ftruth_allA]⟩
  | a :: es, H, h => by
    have h1 : ftruthA A₁ noGraph O P₁ n env a ≠ .OutOfFuel := fun e => h (by simp [ftruth_allA, e])
    obtain ⟨N1, hN1⟩ := H a (.head _) h1
    cases hw : ftruthA A₁ noGraph O P₁ n env a with
    | Ok w =>
      by_cases hb : w = true
      · subst hb
        have h2 : ftruth_allA A₁ noGraph O P₁ n env es ≠ .OutOfFuel := fun e =>
          h (by simp [ftruth_allA, hw, e])
        obtain ⟨N2, hN2⟩ := ev_allA (fun b hb => H b (.tail _ hb)) h2
        exact ⟨max N1 N2, fun m hm => by
          simp only [ftruth_allA, hN1 m (by omega), hw, hN2 m (by omega)]⟩
      · exact ⟨N1, fun m hm => by simp [ftruth_allA, hN1 m hm, hw, hb]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [ftruth_allA, hN1 m hm, hw]⟩
    | OutOfFuel => exact absurd hw h1

theorem ev_anyA : ∀ {es : List Expr}, (∀ a ∈ es, TrAt O A₁ P₁ A₂ P₂ n env a) →
    ftruth_anyA A₁ noGraph O P₁ n env es ≠ .OutOfFuel →
    EvIs (fun m => ftruth_anyA A₂ noGraph O P₂ m env es) (ftruth_anyA A₁ noGraph O P₁ n env es)
  | [], _, _ => ⟨0, fun m _ => by simp only [ftruth_anyA]⟩
  | a :: es, H, h => by
    have h1 : ftruthA A₁ noGraph O P₁ n env a ≠ .OutOfFuel := fun e => h (by simp [ftruth_anyA, e])
    obtain ⟨N1, hN1⟩ := H a (.head _) h1
    cases hw : ftruthA A₁ noGraph O P₁ n env a with
    | Ok w =>
      by_cases hb : w = true
      · subst hb
        exact ⟨N1, fun m hm => by simp [ftruth_anyA, hN1 m hm, hw]⟩
      · have h2 : ftruth_anyA A₁ noGraph O P₁ n env es ≠ .OutOfFuel := fun e =>
          h (by simp [ftruth_anyA, hw, hb, e])
        obtain ⟨N2, hN2⟩ := ev_anyA (fun b hb => H b (.tail _ hb)) h2
        exact ⟨max N1 N2, fun m hm => by
          simp only [ftruth_anyA, hN1 m (by omega), hw, hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [ftruth_anyA, hN1 m hm, hw]⟩
    | OutOfFuel => exact absurd hw h1

end

section
variable {A : Ask} {O : Oracle} {P P₁ P₂ : Program} {pok : List (Id × Ty) → List Param → Bool}
  {GT : List (Callee × List Ty × List Ty × Ty)} {A₁ A₂ : Inox.Semantics.Asm}

/-- A leaf of a typed query has eventually in `P₂` the truth that it has in `P₁`. -/
theorem interp_truth_leaf [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok) (hO : O.Sound)
    (hGT : GTOk P GT)
    (hc₁ : ∀ env p, A₁.as (capture env p) p = A₁.as env p)
    (hc₂ : ∀ env p, A₂.as (capture env p) p = A₂.as env p) {e : Expr}
    (hpf : Inox.FMono.propForm e = false) {Γ : List (Id × Ty)} {vs : List Binding} (n : Int)
    (hq : tcQ (pCs P) (pSs P) GT pok Γ e = true) (hl : QLeaves (AsmsOk (fun _ => False)) e)
    (hE : CtxVA A P Γ vs) (hB : CtxBound Γ vs e) :
    TrAt O A₁ P₁ A₂ P₂ n (.Env [] vs) e := by
  intro hne
  rw [tcQ_leaf hpf, Bool.and_eq_true, Bool.not_eq_true'] at hq
  rw [qLeaves_leaf hpf] at hl
  have hok : tcE (pCs P) (pSs P) GT [] Γ e = some .BooleanType := by
    have h := hq.1
    revert h
    cases tcE (pCs P) (pSs P) GT [] Γ e with
    | none => simp [isTy]
    | some T => intro h; simp only [isTy] at h; rw [ebeq_sound h]
  have hL := lamsAt_of_hasLam (A := A) (P := P) (GT := GT) (σ := []) (Γ0 := []) (tys := [])
    (vs0 := vs) (Γ := Γ) hq.2 hl
  have ev1 := feval_as_eval (O := O) (P := P₁) hc₁ n
  have hO₁ := Oracle.soundRest_withAnswers hO.toSoundRest (Inox.FMono.qaOf A₁)
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, ev1] at hne
  have hne' : eval (O.withAnswers (Inox.FMono.qaOf A₁)) P₁ true n (.Env [] vs) e ≠ .OutOfFuel :=
    fun e' => hne (by rw [e']; rfl)
  obtain ⟨N, H⟩ := D.agree _ (Inox.FMono.qaOf A₂) n GT hGT [] Γ e .BooleanType [] vs [] vs hok hL rooted_self hE hB tyAgree_nil hl hne'
  cases hv : eval (O.withAnswers (Inox.FMono.qaOf A₁)) P₁ true n (.Env [] vs) e with
  | Ok v =>
    have hT := D.typed _ (Inox.FMono.qaOf A₂) n GT hGT [] Γ e .BooleanType [] vs [] vs hok hL
      rooted_self hE hB tyAgree_nil v hv (by rw [← hv]; exact ⟨N, H⟩)
    obtain ⟨b, rfl⟩ := tcva_bool_shape hT
    exact ⟨N, fun m hm => by
      dsimp only
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, ev1,
        feval_as_eval hc₂]
      simp only [H m hm, hv, Inox.FMono.leafT]⟩
  | Stuck =>
    exact ⟨N, fun m hm => by
      dsimp only
      rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, ev1,
        feval_as_eval hc₂]
      simp only [H m hm, hv, Inox.FMono.leafT]⟩
  | OutOfFuel => exact absurd hv hne'


theorem tcQs_mem {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {pok : List (Id × Ty) → List Param → Bool} {Γ : List (Id × Ty)} {a : Expr} :
    ∀ {es : List Expr}, tcQs cs ss GT pok Γ es = true → a ∈ es → tcQ cs ss GT pok Γ a = true
  | _ :: _, h, .head _ => by simp only [tcQs, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, .tail _ hm => by simp only [tcQs, Bool.and_eq_true] at h; exact tcQs_mem h.2 hm

/-- `A₂` gives the quantifiers of typed queries, in environments of values of their types, the
truth that `A₁` gives them. -/
def FaAgree (A : Ask) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))
    (pok : List (Id × Ty) → List Param → Bool) (A₁ A₂ : Inox.Semantics.Asm) : Prop :=
  ∀ Γ vs ps b, tcQ (pCs P) (pSs P) GT pok Γ (.Forall ps b) = true →
    QLeaves (AsmsOk (fun _ => False)) (.Forall ps b) → CtxVA A P Γ vs → CtxBound Γ vs (.Forall ps b) →
    ∀ r, A₁.fa (.Env [] vs) ps b = some r → A₂.fa (.Env [] vs) ps b = some r

/-- A typed query has eventually in `P₂` with `A₂` the truth that it has in `P₁` with `A₁`, where
`A₂` gives its quantifiers the truth that `A₁` gives them. -/
theorem truth_step [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok) (hO : O.Sound)
    (hGT : GTOk P GT)
    (hc₁ : ∀ env p, A₁.as (capture env p) p = A₁.as env p)
    (hc₂ : ∀ env p, A₂.as (capture env p) p = A₂.as env p) (HA : FaAgree A P GT pok A₁ A₂)
    (n : Int) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ vs,
    tcQ (pCs P) (pSs P) GT pok Γ e = true → QLeaves (AsmsOk (fun _ => False)) e →
    CtxVA A P Γ vs → CtxBound Γ vs e → TrAt O A₁ P₁ A₂ P₂ n (.Env [] vs) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ vs hq hl hE hB
    cases hpf : Inox.FMono.propForm e
    · exact interp_truth_leaf D hO hGT hc₁ hc₂ hpf n hq hl hE hB
    have IH : ∀ a, sizeOf a < s → tcQ (pCs P) (pSs P) GT pok Γ a = true →
        QLeaves (AsmsOk (fun _ => False)) a → (∀ x, occurs_free x a = true → occurs_free x e = true) →
        TrAt O A₁ P₁ A₂ P₂ n (.Env [] vs) a := fun a ha hqa hla hf =>
      ih a ha Γ vs hqa hla hE fun x hx => hB x (hf x hx)
    cases e <;> simp [Inox.FMono.propForm] at hpf <;> simp at hs <;> intro hne
    case PropAnd es | PropOr es =>
      simp only [tcQ] at hq
      simp only [QLeaves] at hl
      simp only [ftruthA] at hne ⊢
      first
        | exact ev_allA (fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega) (tcQs_mem hq ha)
            (hl a ha) fun x hx => by simp [occurs_free, occurs_free_exprs_of_mem hx ha]) hne
        | exact ev_anyA (fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega) (tcQs_mem hq ha)
            (hl a ha) fun x hx => by simp [occurs_free, occurs_free_exprs_of_mem hx ha]) hne
    case PropNot a =>
      simp only [tcQ] at hq
      simp only [QLeaves] at hl
      have Ia := IH a (by omega) hq hl fun x hx => by simp [occurs_free, hx]
      cases ha : ftruthA A₁ noGraph O P₁ n (.Env [] vs) a with
      | Ok w =>
        obtain ⟨N1, H1⟩ := Ia (by rw [ha]; simp)
        exact ⟨N1, fun m hm => by simp only [ftruthA, H1 m hm, ha]⟩
      | Stuck =>
        obtain ⟨N1, H1⟩ := Ia (by rw [ha]; simp)
        exact ⟨N1, fun m hm => by simp only [ftruthA, H1 m hm, ha]⟩
      | OutOfFuel => exact absurd (by simp only [ftruthA, ha]) hne
    case PropImplies a b =>
      simp only [tcQ, Bool.and_eq_true] at hq
      simp only [QLeaves] at hl
      have Ia := IH a (by omega) hq.1 hl.1 fun x hx => by simp [occurs_free, hx]
      have Ib := IH b (by omega) hq.2 hl.2 fun x hx => by simp [occurs_free, hx]
      cases ha : ftruthA A₁ noGraph O P₁ n (.Env [] vs) a with
      | Ok w =>
        obtain ⟨N1, H1⟩ := Ia (by rw [ha]; simp)
        by_cases hw : w = true
        · subst hw
          obtain ⟨N2, H2⟩ := Ib fun e => hne (by simp only [ftruthA, ha, e, dite_true])
          exact ⟨max N1 N2, fun m hm => by
            simp only [ftruthA, H1 m (by omega), ha, H2 m (by omega), dite_true]⟩
        · exact ⟨N1, fun m hm => by simp [ftruthA, H1 m hm, ha, hw]⟩
      | Stuck =>
        obtain ⟨N1, H1⟩ := Ia (by rw [ha]; simp)
        exact ⟨N1, fun m hm => by simp only [ftruthA, H1 m hm, ha]⟩
      | OutOfFuel => exact absurd (by simp only [ftruthA, ha]) hne
    case PropEquals a b =>
      simp only [tcQ, Bool.and_eq_true] at hq
      simp only [QLeaves] at hl
      have Ia := IH a (by omega) hq.1 hl.1 fun x hx => by simp [occurs_free, hx]
      have Ib := IH b (by omega) hq.2 hl.2 fun x hx => by simp [occurs_free, hx]
      cases ha : ftruthA A₁ noGraph O P₁ n (.Env [] vs) a with
      | Ok w =>
        obtain ⟨N1, H1⟩ := Ia (by rw [ha]; simp)
        cases hb : ftruthA A₁ noGraph O P₁ n (.Env [] vs) b with
        | Ok u =>
          obtain ⟨N2, H2⟩ := Ib (by rw [hb]; simp)
          exact ⟨max N1 N2, fun m hm => by
            simp only [ftruthA, H1 m (by omega), ha, H2 m (by omega), hb]⟩
        | Stuck =>
          obtain ⟨N2, H2⟩ := Ib (by rw [hb]; simp)
          exact ⟨max N1 N2, fun m hm => by
            simp only [ftruthA, H1 m (by omega), ha, H2 m (by omega), hb]⟩
        | OutOfFuel => exact absurd (by simp only [ftruthA, ha, hb]) hne
      | Stuck =>
        obtain ⟨N1, H1⟩ := Ia (by rw [ha]; simp)
        exact ⟨N1, fun m hm => by simp only [ftruthA, H1 m hm, ha]⟩
      | OutOfFuel => exact absurd (by simp only [ftruthA, ha]) hne
    case PropIf c a b =>
      simp only [tcQ, Bool.and_eq_true] at hq
      simp only [QLeaves] at hl
      have Ic := IH c (by omega) hq.1.1 hl.1 fun x hx => by simp [occurs_free, hx]
      have Ia := IH a (by omega) hq.1.2 hl.2.1 fun x hx => by simp [occurs_free, hx]
      have Ib := IH b (by omega) hq.2 hl.2.2 fun x hx => by simp [occurs_free, hx]
      cases hc : ftruthA A₁ noGraph O P₁ n (.Env [] vs) c with
      | Ok w =>
        obtain ⟨N1, H1⟩ := Ic (by rw [hc]; simp)
        by_cases hw : w = true
        · subst hw
          obtain ⟨N2, H2⟩ := Ia fun e => hne (by simp only [ftruthA, hc, e, dite_true])
          exact ⟨max N1 N2, fun m hm => by
            simp only [ftruthA, H1 m (by omega), hc, H2 m (by omega), dite_true]⟩
        · obtain ⟨N2, H2⟩ := Ib fun e => hne (by simp [ftruthA, hc, e, hw])
          exact ⟨max N1 N2, fun m hm => by
            simp [ftruthA, H1 m (by omega), hc, H2 m (by omega), hw]⟩
      | Stuck =>
        obtain ⟨N1, H1⟩ := Ic (by rw [hc]; simp)
        exact ⟨N1, fun m hm => by simp only [ftruthA, H1 m hm, hc]⟩
      | OutOfFuel => exact absurd (by simp only [ftruthA, hc]) hne
    case Forall ps b =>
      simp only [ftruthA] at hne ⊢
      cases h1 : A₁.fa (.Env [] vs) ps b with
      | none => simp [h1] at hne
      | some r =>
        have h2 := HA Γ vs ps b hq hl hE hB r h1
        exact ⟨0, fun m _ => by simp only [h2]⟩
    all_goals simp [tcQ] at hq


/-! ## The instances of quantifiers -/

theorem leaf_facts {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} {pok : List (Id × Ty) → List Param → Bool} {Γ : List (Id × Ty)}
    {e : Expr} (hpf : Inox.FMono.propForm e = false) (hq : tcQ cs ss GT pok Γ e = true) :
    tcE cs ss GT [] Γ e = some .BooleanType ∧ hasLam 1000000 e = false := by
  rw [tcQ_leaf hpf, Bool.and_eq_true, Bool.not_eq_true'] at hq
  refine ⟨?_, hq.2⟩
  have h := hq.1
  revert h
  cases tcE cs ss GT [] Γ e with
  | none => simp [isTy]
  | some T => intro h; simp only [isTy] at h; rw [ebeq_sound h]

theorem eval_propForm {O : Oracle} {P : Program} {g : Bool} {n : Int} {env : Env} {e : Expr}
    (h : Inox.FMono.propForm e = true) : ∃ v, eval O P g n env e = .Ok v := by
  cases e <;> simp [Inox.FMono.propForm] at h <;> exact ⟨_, by rw [eval]⟩

/-- An instance of a typed quantifier at values of its types has eventually in `P₂` with `A₂` the
truth that it has in `P₁` with `A₁`. -/
theorem truth_inst [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok) (hO : O.Sound)
    (hGT : GTOk P GT)
    (hc₁ : ∀ env p, A₁.as (capture env p) p = A₁.as env p)
    (hc₂ : ∀ env p, A₂.as (capture env p) p = A₂.as env p) (HA : FaAgree A P GT pok A₁ A₂)
    {Γ : List (Id × Ty)} {us : List Binding} {ps : List Param} {b : Expr}
    (hq : tcQ (pCs P) (pSs P) GT pok Γ (.Forall ps b) = true)
    (hl : QLeaves (AsmsOk (fun _ => False)) (.Forall ps b)) (hE : CtxVA A P Γ us)
    (hB : CtxBound Γ us (.Forall ps b)) {vs : List Value}
    (hv : TCVLA A P (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs)
    (n : Int) (h : ftinstanceA A₁ noGraph O P₁ n (capture (.Env [] us) (.Forall ps b)) ps vs b ≠ .OutOfFuel) :
    EvIs (fun m => ftinstanceA A₂ noGraph O P₂ m (capture (.Env [] us) (.Forall ps b)) ps vs b)
      (ftinstanceA A₁ noGraph O P₁ n (capture (.Env [] us) (.Forall ps b)) ps vs b) := by
  simp only [tcQ, Bool.and_eq_true] at hq
  simp only [QLeaves] at hl
  simp only [capture, ftinstanceA] at h ⊢
  cases hbs : bind_all (param_ids ps) vs with
  | Ok bs =>
    simp only [hbs] at h ⊢
    exact truth_step D hO hGT hc₁ hc₂ HA n _ b (Nat.lt_succ_self _) (forallCtx ps Γ) _ hq.2 hl
      (ctxV_bind (ctxV_trim hE _) (by rw [erase_all_erase_all]; exact hv) hbs)
      (CtxBound.bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
          Inox.QEquiv.param_types_length]) hbs fun x hx hxb =>
        hB.trim x (by simp [occurs_free, hx, hxb])) h
  | Stuck => exact ⟨0, fun m _ => by simp only⟩
  | OutOfFuel => simp [hbs] at h

/-- An instance of a typed quantifier at values of its types that gets stuck in `P₁` with `A₁` gets
stuck in `P₂` with `A₂`. -/
theorem stuck_inst [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok) (hO : O.Sound)
    (hGT : GTOk P GT)
    (hc₁ : ∀ env p, A₁.as (capture env p) p = A₁.as env p)
    (hc₂ : ∀ env p, A₂.as (capture env p) p = A₂.as env p)
    {Γ : List (Id × Ty)} {us : List Binding} {ps : List Param} {b : Expr}
    (hq : tcQ (pCs P) (pSs P) GT pok Γ (.Forall ps b) = true)
    (hl : QLeaves (AsmsOk (fun _ => False)) (.Forall ps b)) (hE : CtxVA A P Γ us)
    (hB : CtxBound Γ us (.Forall ps b)) {vs : List Value}
    (hv : TCVLA A P (erase_all ((param_types ps).map (esubst fun x => ([] : List (Id × Ty)).lookup x))) vs)
    (n : Int) (h : finstanceA A₁ noGraph O P₁ n (capture (.Env [] us) (.Forall ps b)) ps vs b = .Stuck) :
    ∃ m, finstanceA A₂ noGraph O P₂ m (capture (.Env [] us) (.Forall ps b)) ps vs b = .Stuck := by
  simp only [tcQ, Bool.and_eq_true] at hq
  simp only [QLeaves] at hl
  simp only [capture, finstanceA] at h ⊢
  cases hbs : bind_all (param_ids ps) vs with
  | Ok bs =>
    simp only [hbs] at h ⊢
    rw [feval_as_eval hc₁] at h
    simp only [feval_as_eval hc₂]
    cases hpb : Inox.FMono.propForm b
    · obtain ⟨hok, hlam⟩ := leaf_facts hpb hq.2
      rw [qLeaves_leaf hpb] at hl
      have hO₁ := Oracle.soundRest_withAnswers hO.toSoundRest (Inox.FMono.qaOf A₁)
      have hL := lamsAt_of_hasLam (A := A) (P := P) (GT := GT) (σ := []) (Γ0 := []) (tys := [])
        (vs0 := append_env bs (sort_bindings (trim_vars (.Forall ps b) [] us))) (Γ := forallCtx ps Γ) hlam hl
      have H := D.agree _ (Inox.FMono.qaOf A₂) n GT hGT [] (forallCtx ps Γ) b .BooleanType [] _ [] _ hok hL rooted_self
        (ctxV_bind (ctxV_trim hE _) (by rw [erase_all_erase_all]; exact hv) hbs)
        (CtxBound.bind (by simp [erase_all_len, Inox.Typing.param_ids_length',
            Inox.QEquiv.param_types_length]) hbs fun x hx hxb =>
          hB.trim x (by simp [occurs_free, hx, hxb])) tyAgree_nil hl (by rw [h]; simp)
      rw [h] at H
      exact H.exists
    · obtain ⟨v, hv⟩ := eval_propForm (O := O.withAnswers (Inox.FMono.qaOf A₁)) (P := P₁) (g := true)
        (n := n) (env := .Env [] (append_env bs (sort_bindings (trim_vars (.Forall ps b) [] us)))) hpb
      rw [hv] at h; cases h
  | Stuck => exact ⟨0, by simp only⟩
  | OutOfFuel => simp [hbs] at h

/-! ## The truth of quantifiers -/

theorem params_answer {O : Oracle} (hTW : O.Answered) {P : Program} {env : Env} {vs : List Value}
    {ps : List Param} {β : Bool} (h : O.DetC QEquiv.SQ (.params_have_types P env vs ps) β) :
    O.params_have_types P env vs ps = β :=
  hTW.detC _ _ h

theorem TruthDir.holds (D : TruthDir A O P P₁ P₂ pok) (hTW : O.Answered) {Γ : List (Id × Ty)}
    {vars : List Binding} {vs : List Value} {ps : List Param} (hp : pok Γ ps = true)
    (hE : CtxVA A P Γ vars) (hPB : PsBound Γ vars ps)
    (h : O.WFC (.params_have_types P₁ (.Env [] vars) vs ps) ∧
      O.params_have_types P₁ (.Env [] vars) vs ps = true) :
    O.WFC (.params_have_types P₂ (.Env [] vars) vs ps) ∧
      O.params_have_types P₂ (.Env [] vars) vs ps = true := by
  obtain ⟨⟨β, hβ⟩, ha⟩ := h
  rw [params_answer hTW hβ] at ha
  subst ha
  have h2 := (D.det _ _ _ _ _ hp hE hPB).1 hβ
  exact ⟨⟨_, h2⟩, params_answer hTW h2⟩

theorem TruthDir.back (D : TruthDir A O P P₁ P₂ pok) (hTW : O.Answered) {Γ : List (Id × Ty)}
    {vars : List Binding} {vs : List Value} {ps : List Param} (hp : pok Γ ps = true)
    (hE : CtxVA A P Γ vars) (hPB : PsBound Γ vars ps)
    (h : O.WFC (.params_have_types P₂ (.Env [] vars) vs ps) →
      O.params_have_types P₂ (.Env [] vars) vs ps = true) :
    O.WFC (.params_have_types P₁ (.Env [] vars) vs ps) →
      O.params_have_types P₁ (.Env [] vars) vs ps = true := by
  rintro ⟨β, hβ⟩
  have h2 := (D.det _ _ _ _ _ hp hE hPB).1 hβ
  have e2 := h ⟨_, h2⟩
  rw [params_answer hTW h2] at e2
  rw [params_answer hTW hβ, e2]

theorem partialFns_alike {P Q : Program} (h : AlikeBut P Q) : partialFns Q = partialFns P := by
  obtain ⟨_, _, _, _, _, _, ft, rfl, rfl⟩ := alikeBut_cases h
  cases ft <;> rfl

/-- The step of the induction on depths: where the truths at the depths below agree both ways, the
truths at `node g` agree. -/
theorem fa_step [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok)
    (D' : TruthDir A O P P₂ P₁ pok) (hO : O.Sound) (hTW : O.Answered)
    (hGT : GTOk P GT)
    {g : Env → List Param → Expr → List Value → Depth}
    (IH : ∀ env ps b vs, FaAgree A P GT pok (asmD noGraph O P₁ (g env ps b vs))
      (asmD noGraph O P₂ (g env ps b vs)) ∧
      FaAgree A P GT pok (asmD noGraph O P₂ (g env ps b vs)) (asmD noGraph O P₁ (g env ps b vs))) :
    FaAgree A P GT pok (asmD noGraph O P₁ (.node g)) (asmD noGraph O P₂ (.node g)) := by
  intro Γ us ps b hq hl hE hB r h1
  have hp : pok Γ ps = true := by simp only [tcQ, Bool.and_eq_true] at hq; exact hq.1
  have hEc := ctxV_trim hE (.Forall ps (.BooleanLiteral true))
  have hBt : CtxBound Γ us (.Forall ps (.BooleanLiteral true)) := fun y hy =>
    hB y (by simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true] at hy ⊢; simp at hy; simp [hy])
  have hPc : PsBound Γ (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] us)) ps :=
    fun x hx => hBt.trim x (by simp [occurs_free, hx])
  have hpf : partialFns P₁ = partialFns P₂ := by
    rw [partialFns_alike D.h₁, partialFns_alike D.h₂]
  have hca := fun d => Inox.FMono.asmD_as_capture (G := noGraph) (O := O) (P := P₁) d
  have hcb := fun d => Inox.FMono.asmD_as_capture (G := noGraph) (O := O) (P := P₂) d
  simp only [asmD] at h1 ⊢
  split_ifs at h1 with c1 c2
  · cases h1
    obtain ⟨vs, hw, ha, m, hm⟩ := c1
    have hv := D.ty _ _ vs ps hp hEc hPc (fun _ => ha)
    obtain ⟨m', hm'⟩ := (truth_inst D hO hGT (hca _) (hcb _) (IH _ ps b vs).1 hq hl hE hB hv m
      (by rw [hm]; simp)).exists
    rw [hm] at hm'
    have h2 := D.holds hTW hp hEc hPc ⟨hw, ha⟩
    split_ifs with d1 <;> first | rfl | exact absurd ⟨vs, h2.1, h2.2, m', hm'⟩ d1
  · cases h1
    split_ifs with d1 d2
    · exfalso
      obtain ⟨vs, hw, ha, m, hm⟩ := d1
      have hv := D'.ty _ _ vs ps hp hEc hPc (fun _ => ha)
      obtain ⟨m', hm'⟩ := (truth_inst D' hO hGT (hcb _) (hca _) (IH _ ps b vs).2 hq hl hE hB hv m
        (by rw [hm]; simp)).exists
      rw [hm] at hm'
      have h2 := D'.holds hTW hp hEc hPc ⟨hw, ha⟩
      exact c1 ⟨vs, h2.1, h2.2, m', hm'⟩
    · rfl
    · exfalso
      apply d2
      intro vs hc2 hs2
      have hc1 := D.back hTW hp hEc hPc hc2
      have hv := D.ty _ _ vs ps hp hEc hPc hc1
      obtain ⟨m, hm⟩ := c2 vs hc1 fun hpart hbs ⟨k, hk⟩ =>
        hs2 (hpf ▸ hpart) hbs (stuck_inst D hO hGT (hca _) (hcb _) hq hl hE hB hv k hk)
      obtain ⟨m', hm'⟩ := (truth_inst D hO hGT (hca _) (hcb _) (IH _ ps b vs).1 hq hl hE hB hv m
        (by rw [hm]; simp)).exists
      rw [hm] at hm'
      exact ⟨m', hm'⟩

/-- The truths of typed quantifiers at each depth agree both ways. -/
theorem asmD_agree [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok)
    (D' : TruthDir A O P P₂ P₁ pok) (hO : O.Sound) (hTW : O.Answered)
    (hGT : GTOk P GT) : ∀ d : Depth,
    FaAgree A P GT pok (asmD noGraph O P₁ d) (asmD noGraph O P₂ d) ∧
      FaAgree A P GT pok (asmD noGraph O P₂ d) (asmD noGraph O P₁ d)
  | .zero => ⟨fun _ _ _ _ _ _ _ _ _ h => by simp [asmD] at h,
      fun _ _ _ _ _ _ _ _ _ h => by simp [asmD] at h⟩
  | .node g =>
    ⟨fa_step D D' hO hTW hGT fun e ps b vs => asmD_agree D D' hO hTW hGT (g e ps b vs),
      fa_step D' D hO hTW hGT fun e ps b vs =>
        (asmD_agree D D' hO hTW hGT (g e ps b vs)).symm⟩

/-- The truths of typed quantifiers agree. -/
theorem asmC_agree [EvalAdmits A P] [DataFree A] (D : TruthDir A O P P₁ P₂ pok)
    (D' : TruthDir A O P P₂ P₁ pok) (hO : O.Sound) (hTW : O.Answered)
    (hGT : GTOk P GT) :
    FaAgree A P GT pok (asmC noGraph O P₁) (asmC noGraph O P₂) :=
  fun Γ us ps b hq hl hE hB r h =>
    (Inox.FMono.asmD_le_asmC hO _).1 _ _ _ _
      ((asmD_agree D D' hO hTW hGT (dstar noGraph O P₁)).1 Γ us ps b hq hl hE hB r h)

end

section
variable {A : Ask} {O : Oracle} {P0 P P' : Program} {pok : List (Id × Ty) → List Param → Bool}

/-- **The truth of queries agrees across interpretations.** Where `P` and `P'` differ from `P0`
only in their interpretations, the results of those of `P` at arguments of the types of the
instances are values of `TCVA A P0` (`InterpsTypedAt`), and of `TCVA A Pu` with the oracles by
which every assumption holds, the questions and the interpretations of the oracles with any
answers agree from the agreement of evaluation below (`AgreeSteps`), nothing is assumed, and the
oracle determines the types of the parameters of quantifiers alike, a query that `tcQ` types in
`P0`, in an environment of such values, has the same truth in both programs, maybe with
different fuels: it holds in one where it holds in the other, fails where it fails, and gets stuck
where it gets stuck. -/
theorem ftruth_interps_iff {Pu : Program} [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (hO : O.Sound) (hTW : O.Answered) (hP : AlikeBut P0 P) (hP' : AlikeBut P0 P')
    (hu : AlikeBut Pu P) (hu' : AlikeBut Pu P') (hC : ∀ qa, CollsIn A (O.withAnswers qa) P0 P)
    (hCU : ∀ qa, CollsIn A (O.withAnswers qa).unguarded Pu P)
    (hIT : ∀ qa n, InterpsTypedAt A P0 (O.withAnswers qa) P n)
    (hITU : ∀ qa n, InterpsTypedAt A Pu (O.withAnswers qa).unguarded P n)
    (H : ∀ qa qa', AgreeSteps A P0 Pu (fun _ => False) (O.withAnswers qa) P (O.withAnswers qa') P')
    (H' : ∀ qa qa', AgreeSteps A P0 Pu (fun _ => False) (O.withAnswers qa') P' (O.withAnswers qa) P)
    (hQ : AsmsIn A P0 (fun _ => False)) (hpa : ParamsAgree A O P0 P P' pok)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {Γ : List (Id × Ty)}
    {q : Expr} (hq : tcQ (pCs P0) (pSs P0) GT pok Γ q = true)
    (hl : QLeaves (AsmsOk (fun _ => False)) q) {bs : List Binding} (hE : CtxVA A P0 Γ bs)
    (hB : CtxBound Γ bs q) (r : Result Bool) (hr : r ≠ .OutOfFuel) :
    (∃ n, ftruth noGraph O P n (.Env [] bs) q = r) ↔ ∃ n, ftruth noGraph O P' n (.Env [] bs) q = r := by
  have hS' := fun qa => Oracle.soundRest_withAnswers hO.toSoundRest qa
  have hT : ∀ qa qa', TypedBy A P0 (O.withAnswers qa) P (O.withAnswers qa') P' := fun qa _ =>
    have := hC qa
    typedBy_in (hS' qa) hP (hIT qa)
  have hT' : ∀ qa qa', TypedBy A P0 (O.withAnswers qa) P' (O.withAnswers qa') P := fun _ qa' =>
    have := hC qa'
    typedBy_back (hS' qa') hP (hIT qa')
  have hTU : ∀ qa qa', TypedBy A Pu (O.withAnswers qa).unguarded P (O.withAnswers qa').unguarded P' :=
    fun qa _ =>
      have := hCU qa
      typedBy_in (hS' qa).unguarded hu (hITU qa)
  have hTU' : ∀ qa qa', TypedBy A Pu (O.withAnswers qa).unguarded P' (O.withAnswers qa').unguarded P :=
    fun _ qa' =>
      have := hCU qa'
      typedBy_back (hS' qa').unguarded hu (hITU qa')
  have D : TruthDir A O P0 P P' pok := ⟨hP, hP',
    fun qa qa' n => (evAgree_steps (hS' qa) hP hP' hu hu' (H qa qa') hQ (hT qa qa') (hTU qa qa') n).1,
    hT, hpa.det, hpa.typed⟩
  have D' : TruthDir A O P0 P' P pok :=
    ⟨hP', hP,
      fun qa qa' n => (evAgree_steps (hS' qa) hP' hP hu' hu (H' qa' qa) hQ (hT' qa qa') (hTU' qa qa')
        n).1, hT',
      fun Γ vars vs ps β hp hE hPB => (hpa.det Γ vars vs ps β hp hE hPB).symm,
      fun Γ vars vs ps hp hE hPB h => hpa.typed Γ vars vs ps hp hE hPB (D.back hTW hp hE hPB h)⟩
  have hc := fun (Q : Program) => Inox.FMono.asmD_as_capture (G := noGraph) (O := O) (P := Q)
    (dstar noGraph O Q)
  constructor
  · rintro ⟨n, rfl⟩
    exact (truth_step D hO hGT (hc P) (hc P') (asmC_agree D D' hO hTW hGT) n _ q
      (Nat.lt_succ_self _) Γ bs hq hl hE hB hr).exists
  · rintro ⟨n, rfl⟩
    exact (truth_step D' hO hGT (hc P') (hc P) (asmC_agree D' D hO hTW hGT) n _ q
      (Nat.lt_succ_self _) Γ bs hq hl hE hB hr).exists

end

end Inox.Joined
