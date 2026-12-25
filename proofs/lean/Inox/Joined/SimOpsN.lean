/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SimOps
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
# Operations of any number of values before and after a step
-/

namespace Inox.Joined.Follow

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

section
variable {O : Oracle} {P : Program} {S : Prop}

section
variable (hO : EvalOk O P) {n : Int}
variable {tys : List TypeBinding} {vs vs' : List Binding}
include hO

/-! ## Operations of any number of values -/

omit hO in
/-- At the types of `eqTy`, a value and the one after a step are the same. -/
theorem vr_eq : ∀ (s : Nat) {B : Bool} {T : Ty} {v w : Value}, sizeOf v < s → VR O P S v w → TCW O P T w →
    eqTy (pSs P) (eqSorts (pCs P) (pSs P) B) B T = true → w = v
  | 0, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | s + 1, B, T, v, w, hs, h, hT, hE => by
    have hl : ∀ {xs ys : List Value} {Ts : List Ty}, sizeOf xs < s + 1 → RL (VR O P S) xs ys →
        TCWL O P Ts ys → eqTys (pSs P) (eqSorts (pCs P) (pSs P) B) B Ts = true → ys = xs := by
      intro xs ys Ts hs h
      induction h generalizing Ts with
      | nil => intros; rfl
      | cons h _ ih =>
        intro hT hE
        simp only [List.cons.sizeOf_spec] at hs
        cases hT with
        | cons hT ht =>
          simp only [eqTys, Bool.and_eq_true] at hE
          rw [vr_eq s (by omega) h hT hE.1, ih (by omega) ht hE.2]
    have hb : ∀ {xs ys : List BagEntry} {T : Ty}, sizeOf xs < s + 1 → RB (VR O P S) xs ys →
        TCWB O P T ys → eqTy (pSs P) (eqSorts (pCs P) (pSs P) B) B T = true → ys = xs := by
      intro xs ys T hs h
      induction h with
      | nil => intros; rfl
      | cons h _ ih =>
        intro hT hE
        simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at hs
        cases hT with
        | cons hT ht => rw [vr_eq s (by omega) h hT hE, ih (by omega) ht hE]
    rcases vr_or_flat h with h1 | ⟨_, hw⟩
    · exact h1
    cases hT with
    | base h => cases w <;> first | (cases hw; done) | (cases T <;> cases h)
    | tuple hT =>
      have hf := h.form
      cases v <;> try (cases hf; done)
      obtain ⟨ys, e, h⟩ := h.inv
      cases e
      simp only [eqTy] at hE
      simp only [Value.TupleV.sizeOf_spec] at hs
      rw [hl (by omega) h hT hE]
    | adt hF hT hta =>
      have hf := h.form
      cases v <;> try (cases hf; done)
      obtain ⟨ys, e, h, heq⟩ := h.inv
      cases e
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [eqTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hE
      rcases hE with hE | ⟨⟨hE, ha⟩, ht⟩
      · rw [heq fun h0 => by have := ctor_isSome hF hE.2; rw [h0] at this; cases this]
      · rw [hl (by omega) h hT (eqTys_erase (ctorTys_eqTys hF hE ha ht))]
    | bag hT =>
      have hf := h.form
      cases v <;> try (cases hf; done)
      obtain ⟨ys, e, h⟩ := h.inv
      cases e
      simp only [eqTy] at hE
      simp only [Value.BagV.sizeOf_spec] at hs
      rw [hb (by omega) h hT hE]
    | @set T t _ hT hok =>
      have hf := h.form
      cases v <;> try (cases hf; done)
      obtain ⟨ys, e, h⟩ := h.inv
      cases e
      simp only [eqTy, Bool.and_eq_true] at hE
      simp only [Value.SetV.sizeOf_spec] at hs
      have he : ∀ {xs ys : List Value}, sizeOf xs < s + 1 → RL (VR O P S) xs ys → TCWE O P T ys → ys = xs := by
        intro xs ys hs h
        induction h with
        | nil => intros; rfl
        | cons h _ ih =>
          intro hT
          simp only [List.cons.sizeOf_spec] at hs
          cases hT with
          | cons hT ht => rw [vr_eq s (by omega) h hT hE.2, ih (by omega) ht]
      rw [he (by omega) h hT]
    | @map K V _ _ _ _ hT hd hok =>
      have hf := h.form
      cases v <;> try (cases hf; done)
      obtain ⟨ys, d', e, h, hd'⟩ := h.inv
      cases e
      simp only [eqTy, Bool.and_eq_true] at hE
      simp only [Value.MapV.sizeOf_spec] at hs
      have he : ∀ {xs ys : List MapEntry}, sizeOf xs < s + 1 → RM (VR O P S) (VR O P S) xs ys →
          TCWM O P K V ys → ys = xs := by
        intro xs ys hs h
        induction h with
        | nil => intros; rfl
        | cons h hv _ ih =>
          intro hT
          simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
          cases hT with
          | cons hT hT' ht => rw [vr_eq s (by omega) h hT hE.2.1, vr_eq s (by omega) hv hT' hE.2.2, ih (by omega) ht]
      rw [he (by omega) h hT, vr_eq s (by omega) hd' hd hE.2.2]
    | prop | refine | clo => simp [eqTy] at hE

/-- The operands of an operation have related values, of their types. -/
theorem sim_list {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') : ∀ {es es' : List Expr} {Ts : List Ty},
    List.Forall₂ (Run O P S n tys vs vs') es es' → (∀ a ∈ es', CtxBound Γ vs' a) →
    tcL (pCs P) (pSs P) GT σ Γ es' = some Ts →
    Sim S (fun xs ys => RL (VR O P S) xs ys ∧ TCWL O P (erase_all Ts) ys)
      (eval_list O P true n (.Env tys vs) es) (fun m => eval_list O P true m (.Env tys vs') es')
  | _, _, _, .nil, _, ht => by
    rw [tcL] at ht; cases ht
    simp only [eval_list]
    exact .ok ⟨.nil, by rw [erase_all]; exact .nil⟩
  | _, _, _, .cons h t, hB, ht => by
    rw [tcL] at ht
    split at ht
    · next h1 h2 =>
      cases ht
      have ih := sim_list W t (fun a ha => hB a (.tail _ ha)) h2
      rw [eval_list]
      refine Sim.late 0 (fun m _ => by rw [eval_list]) ?_
      follow run_vt hO W (hB _ (.head _)) h1 h with x y N hxy hr hg
      follow ih with zs ws N' hz hr' hg'
      exact .ok ⟨.cons hxy.1 hz.1, by rw [erase_all_cons]; exact .cons hxy.2 hz.2⟩
    · cases ht

theorem sim_tuple {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {es es' : List Expr}
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.Tuple es') = some T) :
    Run O P S n tys vs vs' (.Tuple es) (.Tuple es') := by
  unfold Run
  simp only [tcE] at ht
  obtain ⟨Ts, h1, _⟩ := Option.map_eq_some_iff.1 ht
  open_eval
  follow sim_list hO W h hB h1 with xs ys N hx hr hg
  exact .ok (.tuple hx.1)

theorem sim_finite_set {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {es es' : List Expr} {B : Ty}
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es' B) = some T) :
    Run O P S n tys vs vs' (.FiniteSet es B) (.FiniteSet es' B) := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  · next As h1 =>
    simp only [Option.ite_none_right_eq_some] at ht
    open_eval
    follow sim_list hO W h hB h1 with xs ys N hx hr hg
    have hy := rl_vt hx.1 (tcve_iff.2 (tcvl_all hx.2 ht.1))
    follow sim_set_insert_all hO.rest (fun s => sim_value_eq hO n s _) VT.function hy .nil
      with zs ws N' hz hr' hg'
    exact .ok (.set (rl_vr hz))
  · cases ht

/-- The entries of a bag, of a list of their parts. -/
theorem sim_bag_entries {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {B : Ty} : ∀ {k : Nat} {es es' : List Expr}
    {acc acc' : List BagEntry}, es.length = 2 * k →
    List.Forall₂ (Run O P S n tys vs vs') es es' → (∀ a ∈ es', CtxBound Γ vs' a) →
    tcP (pCs P) (pSs P) GT σ Γ (erase B) .IntegerType (pairsOf es') = true → RB (VT O P S (erase B)) acc acc' →
    Sim S (RB (VT O P S (erase B))) (eval_bag_entries O P true n (.Env tys vs) acc (pairsOf es))
      (fun m => eval_bag_entries O P true m (.Env tys vs') acc' (pairsOf es'))
  | 0, es, _, _, _, hk, h, _, _, ha => by
    obtain rfl := List.length_eq_zero_iff.1 (by omega : es.length = 0)
    cases h
    simp only [pairsOf, eval_bag_entries]
    exact .ok ha
  | k + 1, es, _, _, _, hk, h, hB, ht, ha => by
    obtain ⟨a, b, l, rfl, hl⟩ := length_pairs hk
    cases h with | cons h1 h => cases h with | cons h2 h =>
    simp only [pairsOf, tcP, Bool.and_eq_true] at ht
    obtain ⟨⟨h3, _⟩, ht⟩ := ht
    split at h3
    · next K h4 =>
      rw [pairsOf, pairsOf, eval_bag_entries]
      refine Sim.late 0 (fun m _ => by rw [eval_bag_entries]) ?_
      follow run_vt hO W (hB _ (.head _)) h4 h1 with x y N hxy hr hg
      rw [ebeq_sound h3, erase_erase] at hxy
      follow sim_int h2 with z w N' hzw hr' hg'
      subst hzw
      follow sim_bag_set (fun s => sim_value_eq hO n s _) hxy ha with c c' N3 hc hr3 hg3
      exact sim_bag_entries W hl h (fun a ha => hB a (.tail _ (.tail _ ha))) ht hc
    · cases h3

/-- The entries of a map, of a list of their parts. -/
theorem sim_map_entries {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {K V : Ty} : ∀ {k : Nat} {es es' : List Expr}
    {acc acc' : List MapEntry}, es.length = 2 * k →
    List.Forall₂ (Run O P S n tys vs vs') es es' → (∀ a ∈ es', CtxBound Γ vs' a) →
    tcP (pCs P) (pSs P) GT σ Γ (erase K) (erase V) (pairsOf es') = true →
    RM (VT O P S (erase K)) (VT O P S (erase V)) acc acc' →
    Sim S (RM (VT O P S (erase K)) (VT O P S (erase V)))
      (eval_map_entries O P true n (.Env tys vs) acc (pairsOf es))
      (fun m => eval_map_entries O P true m (.Env tys vs') acc' (pairsOf es'))
  | 0, es, _, _, _, hk, h, _, _, ha => by
    obtain rfl := List.length_eq_zero_iff.1 (by omega : es.length = 0)
    cases h
    simp only [pairsOf, eval_map_entries]
    exact .ok ha
  | k + 1, es, _, _, _, hk, h, hB, ht, ha => by
    obtain ⟨a, b, l, rfl, hl⟩ := length_pairs hk
    cases h with | cons h1 h => cases h with | cons h2 h =>
    simp only [pairsOf, tcP, Bool.and_eq_true] at ht
    obtain ⟨⟨h3, h5⟩, ht⟩ := ht
    split at h3
    · next K h4 =>
      split at h5
      · next V h6 =>
        rw [pairsOf, pairsOf, eval_map_entries]
        refine Sim.late 0 (fun m _ => by rw [eval_map_entries]) ?_
        follow run_vt hO W (hB _ (.head _)) h4 h1 with x y N hxy hr hg
        rw [ebeq_sound h3, erase_erase] at hxy
        follow run_vt hO W (hB _ (.tail _ (.head _))) h6 h2 with z w N' hzw hr' hg'
        rw [ebeq_sound h5, erase_erase] at hzw
        follow sim_map_put (fun s => sim_value_eq hO n s _) hxy hzw ha with c c' N3 hc hr3 hg3
        exact sim_map_entries W hl h (fun a ha => hB a (.tail _ (.tail _ ha))) ht hc
      · cases h5
    · cases h3

theorem sim_finite_bag {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {k : Nat} {es es' : List Expr} {B : Ty} (hk : es.length = 2 * k)
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag (pairsOf es') B) = some T) :
    Run O P S n tys vs vs' (.FiniteBag (pairsOf es) B) (.FiniteBag (pairsOf es') B) := by
  unfold Run
  simp only [tcE, Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
  open_eval
  follow sim_bag_entries hO W hk h hB ht.1.2 .nil with xs ys N hx hr hg
  exact .ok (.bag (rb_vr hx))

theorem sim_finite_map {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    (W : Two O P S GT σ Γ tys vs vs') {k : Nat} {es es' : List Expr} {d d' : Expr} {K V : Ty}
    (hk : es.length = 2 * k) (hd : Run O P S n tys vs vs' d d')
    (h : List.Forall₂ (Run O P S n tys vs vs') es es') (hB : ∀ a ∈ es', CtxBound Γ vs' a) {T : Ty}
    (ht : tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap (pairsOf es') d' K V) = some T) :
    Run O P S n tys vs vs' (.FiniteMap (pairsOf es) d K V) (.FiniteMap (pairsOf es') d' K V) := by
  unfold Run
  simp only [tcE] at ht
  split at ht
  · simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at ht
    open_eval
    follow sim_map_entries hO W hk h hB ht.1.1.1 .nil with xs ys N hx hr hg
    follow hd with x y N' hxy hr' hg'
    exact .ok (.map (rm_vr hx) hxy)
  · cases ht

end

end

end Inox.Joined.Follow
