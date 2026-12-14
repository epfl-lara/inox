/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Equivalent

/-!
# The equivalence of values is symmetric

Two expressions that match pairing `x` with `y` match the other way around, pairing `y` with `x`
(`swap_expr`), so a value equivalent to another is one that the other is equivalent to
(`eqv_symm`).
-/

set_option linter.unusedVariables false

namespace Inox.Equivalent
open Inox.Semantics

/-- A pair of variables, the other way around. -/
def IdPair.flip : IdPair → IdPair
  | .IdPair x y => .IdPair y x

/-- Pairs of variables, the other way around. -/
def sw (ps : List IdPair) : List IdPair := ps.map IdPair.flip

@[simp] theorem sw_nil : sw [] = [] := rfl

@[simp] theorem sw_cons (x y : Id) (ps : List IdPair) :
    sw (.IdPair x y :: ps) = .IdPair y x :: sw ps := rfl

@[simp] theorem sw_append (xs ys : List IdPair) : sw (xs ++ ys) = sw xs ++ sw ys := by
  simp [sw]

theorem mem_sw {x y : Id} {ps : List IdPair} (h : IdPair.IdPair x y ∈ sw ps) :
    IdPair.IdPair y x ∈ ps := by
  simp only [sw, List.mem_map] at h
  obtain ⟨⟨a, b⟩, hm, he⟩ := h
  simp only [IdPair.flip, IdPair.IdPair.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hm

theorem bind_pairs_sw : ∀ (ps qs : List Param) (rho : List IdPair),
    bind_pairs qs ps (sw rho) = sw (bind_pairs ps qs rho)
  | [], [], _ => by simp [bind_pairs]
  | [], .Param _ _ :: _, _ => by simp [bind_pairs]
  | .Param _ _ :: _, [], _ => by simp [bind_pairs]
  | .Param x _ :: ps, .Param y _ :: qs, rho => by
    simp only [bind_pairs, sw_cons]; rw [bind_pairs_sw ps qs rho]

theorem bind_pairs_seq_sw : ∀ (ps qs : List Param) (rho : List IdPair),
    bind_pairs_seq qs ps (sw rho) = sw (bind_pairs_seq ps qs rho)
  | [], [], _ => by simp [bind_pairs_seq]
  | [], .Param _ _ :: _, _ => by simp [bind_pairs_seq]
  | .Param _ _ :: _, [], _ => by simp [bind_pairs_seq]
  | .Param x _ :: ps, .Param y _ :: qs, rho => by
    simp only [bind_pairs_seq]; rw [← bind_pairs_seq_sw ps qs (.IdPair x y :: rho)]; rfl

/-! ## Matching the other way around -/

/-- Where `a` matches, `b` does, with the pairs the other way around. -/
def Swp (a b : Option (List IdPair)) : Prop := ∀ xs, a = some xs → b = some (sw xs)

theorem Swp.none {b : Option (List IdPair)} : Swp none b := by intro xs h; cases h

theorem Swp.nil : Swp (some []) (some []) := by intro xs h; cases h; rfl

theorem Swp.join {a b a' b' : Option (List IdPair)} (ha : Swp a a') (hb : Swp b b') :
    Swp (join_pairs a b) (join_pairs a' b') := by
  intro ps h
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  rw [ha xs rfl, hb ys rfl]
  simp

theorem Swp.pairs_if {α : Type} (a b : α) [Decidable (a = b)] [Decidable (b = a)] :
    Swp (pairs_if (decide (a = b))) (pairs_if (decide (b = a))) := by
  intro xs h
  obtain ⟨hc, rfl⟩ := pairs_if_some h
  simp only [decide_eq_true_eq] at hc
  subst hc
  simp

theorem Swp.var (rho : List IdPair) (x y : Id) : Swp (pair_var rho x y) (pair_var (sw rho) y x) := by
  induction rho with
  | nil =>
    intro xs h
    simp only [pair_var, Option.some.injEq] at h
    subst h
    simp [pair_var]
  | cons p rho ih =>
    cases p with
    | IdPair a b =>
      intro xs h
      simp only [sw_cons, pair_var] at h ⊢
      by_cases hx : x = a <;> by_cases hy : y = b
      · subst hx; subst hy
        rw [dif_pos rfl] at h ⊢
        obtain ⟨-, rfl⟩ := pairs_if_some h
        simp
      · rw [dif_pos hx] at h
        obtain ⟨hc, -⟩ := pairs_if_some h
        simp only [decide_eq_true_eq] at hc
        exact absurd hc hy
      · rw [dif_neg hx, dif_pos hy] at h
        cases h
      · rw [dif_neg hx, dif_neg hy] at h
        rw [dif_neg hy, dif_neg hx]
        exact ih xs h

theorem swap_exprs : ∀ (es fs : List Expr) (rho : List IdPair),
    (∀ e ∈ es, ∀ rho f, Swp (pair_expr rho e f) (pair_expr (sw rho) f e)) →
    Swp (pair_exprs rho es fs) (pair_exprs (sw rho) fs es)
  | [], [], _, _ => by simp only [pair_exprs]; exact Swp.nil
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Swp.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Swp.none
  | e :: es, f :: fs, rho, h => by
    simp only [pair_exprs]
    exact Swp.join (h e List.mem_cons_self rho f)
      (swap_exprs es fs rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem swap_entries : ∀ (es fs : List ExprPair) (rho : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho f, Swp (pair_expr rho a f) (pair_expr (sw rho) f a)) ∧
      (∀ rho f, Swp (pair_expr rho b f) (pair_expr (sw rho) f b))) →
    Swp (pair_entries rho es fs) (pair_entries (sw rho) fs es)
  | [], [], _, _ => by simp only [pair_entries]; exact Swp.nil
  | [], .ExprPair _ _ :: _, _, _ => by simp only [pair_entries]; exact Swp.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Swp.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, rho, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Swp.join (Swp.join (h1.1 rho c) (h1.2 rho d))
      (swap_entries es fs rho fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem swap_types : ∀ (ts us : List Ty) (rho : List IdPair),
    (∀ t ∈ ts, ∀ rho u, Swp (pair_type rho t u) (pair_type (sw rho) u t)) →
    Swp (pair_types rho ts us) (pair_types (sw rho) us ts)
  | [], [], _, _ => by simp only [pair_types]; exact Swp.nil
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Swp.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Swp.none
  | t :: ts, u :: us, rho, h => by
    simp only [pair_types]
    exact Swp.join (h t List.mem_cons_self rho u)
      (swap_types ts us rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem swap_params : ∀ (ps qs : List Param) (rho : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ rho u, Swp (pair_type rho t u) (pair_type (sw rho) u t)) →
    Swp (pair_params rho ps qs) (pair_params (sw rho) qs ps)
  | [], [], _, _ => by simp only [pair_params]; exact Swp.nil
  | [], .Param _ _ :: _, _, _ => by simp only [pair_params]; exact Swp.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Swp.none
  | .Param x t :: ps, .Param y u :: qs, rho, h => by
    simp only [pair_params]
    exact Swp.join (h x t List.mem_cons_self rho u)
      (swap_params ps qs (.IdPair x y :: rho) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

set_option hygiene false in
/-- One step of `swap_all`: the subterms are smaller than `s`. -/
macro "swap_auto" : tactic => `(tactic| repeat' (first
  | exact Swp.none
  | exact Swp.nil
  | exact Swp.pairs_if _ _
  | exact Swp.var _ _ _
  | exact ih.1 _ (by omega) _ _
  | exact ih.2 _ (by omega) _ _
  | (rw [bind_pairs_sw]; exact ih.1 _ (by omega) _ _)
  | (rw [bind_pairs_sw]; exact ih.2 _ (by omega) _ _)
  | (rw [bind_pairs_seq_sw]; exact ih.2 _ (by omega) _ _)
  | exact swap_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact swap_types _ _ _ fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact swap_params _ _ _ fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact swap_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩
  | apply Swp.join))

theorem swap_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho f, Swp (pair_expr rho e f) (pair_expr (sw rho) f e)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho u, Swp (pair_type rho t u) (pair_type (sw rho) u t)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs rho f xs h
      cases e <;> (try simp at hs) <;> unfold pair_expr at h <;> split at h <;>
        (try exact Option.noConfusion h) <;> unfold pair_expr <;> (try dsimp only) <;>
        revert xs <;> show Swp _ _ <;> swap_auto
    · intro t hs rho u xs h
      cases t <;> (try simp at hs) <;> unfold pair_type at h <;> split at h <;>
        (try exact Option.noConfusion h) <;> unfold pair_type <;> (try dsimp only) <;>
        revert xs <;> show Swp _ _ <;> swap_auto

/-- Two expressions that match pairing `x` with `y` match the other way around. -/
theorem swap_expr {rho xs : List IdPair} {e f : Expr} (h : pair_expr rho e f = some xs) :
    pair_expr (sw rho) f e = some (sw xs) :=
  (swap_all _).1 e (Nat.lt_succ_self _) rho f xs h

theorem swap_type {rho xs : List IdPair} {t u : Ty} (h : pair_type rho t u = some xs) :
    pair_type (sw rho) u t = some (sw xs) :=
  (swap_all _).2 t (Nat.lt_succ_self _) rho u xs h

theorem swap_params' {rho xs : List IdPair} {ps qs : List Param}
    (h : pair_params rho ps qs = some xs) : pair_params (sw rho) qs ps = some (sw xs) :=
  swap_params ps qs rho (fun _ t _ rho u => (swap_all _).2 t (Nat.lt_succ_self _) rho u) xs h

/-! ## Equivalence the other way around -/

theorem lookup_symm {x y : Id} {v1 v2 : List Binding}
    (hv : ∀ v w, lookup_var v1 x = .Ok v → lookup_var v2 y = .Ok w → equiv_value v w = true →
      equiv_value w v = true)
    (h : equiv_lookup x v1 y v2 = true) : equiv_lookup y v2 x v1 = true := by
  rw [lookup_eq] at h ⊢
  revert h hv
  cases lookup_var v1 x <;> cases lookup_var v2 y <;> simp only [lk] <;> intro hv h
  · exact hv _ _ rfl rfl h
  · simp only [decide_eq_true_eq] at h ⊢; exact h.symm
  all_goals exact h

theorem captures_symm {ps : List IdPair} {v1 v2 : List Binding}
    (hv : ∀ x v, lookup_var v1 x = .Ok v → ∀ w, equiv_value v w = true → equiv_value w v = true)
    (h : equiv_captures ps v1 v2 = true) : equiv_captures (sw ps) v2 v1 = true := by
  rw [captures_iff] at h ⊢
  intro x y hm
  exact lookup_symm (fun v w hl _ hvw => hv _ _ hl _ hvw) (h y x (mem_sw hm))

theorem values_symm : ∀ (vs ws : List Value), (∀ v ∈ vs, ∀ w, equiv_value v w = true →
    equiv_value w v = true) → equiv_values vs ws = true → equiv_values ws vs = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | v :: vs, w :: ws, ih, h => by
    simp only [values_cons, Bool.and_eq_true] at h ⊢
    exact ⟨ih v List.mem_cons_self w h.1,
      values_symm vs ws (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2⟩

theorem bag_symm : ∀ (xs ys : List BagEntry), (∀ v n, BagEntry.BagEntry v n ∈ xs → ∀ w,
    equiv_value v w = true → equiv_value w v = true) → equiv_bag xs ys = true →
    equiv_bag ys xs = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | .BagEntry v n :: xs, .BagEntry w m :: ys, ih, h => by
    simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, ih v n List.mem_cons_self w h.1.2⟩,
      bag_symm xs ys (fun a k ha => ih a k (List.mem_cons_of_mem _ ha)) h.2⟩

theorem map_symm : ∀ (xs ys : List MapEntry), (∀ k v, MapEntry.MapEntry k v ∈ xs →
    (∀ w, equiv_value k w = true → equiv_value w k = true) ∧
    (∀ w, equiv_value v w = true → equiv_value w v = true)) → equiv_map xs ys = true →
    equiv_map ys xs = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, ih, h => by
    simp only [map_cons, Bool.and_eq_true] at h ⊢
    have h1 := ih k v List.mem_cons_self
    exact ⟨⟨h1.1 l h.1.1, h1.2 w h.1.2⟩,
      map_symm xs ys (fun a b ha => ih a b (List.mem_cons_of_mem _ ha)) h.2⟩

theorem eqv_symm_k : ∀ (s : Nat) (v w : Value), sizeOf v < s → equiv_value v w = true →
    equiv_value w v = true := by
  intro s
  induction s with
  | zero => intro v w hs; omega
  | succ s ih =>
    intro v w hs h
    rw [eqv_iff] at h ⊢
    cases v
    case ClosureV ps b env =>
      cases env with
      | Env tys vars =>
        simp only [Inv] at h
        obtain ⟨qs, c, vars2, pairs, rfl, hj, hc⟩ := h
        simp only [Inv]
        refine ⟨ps, b, vars, sw pairs, rfl, ?_, ?_⟩
        · obtain ⟨xs, ys, h1, h2, rfl⟩ := join_some hj
          have h2' := swap_expr h2
          rw [← bind_pairs_sw, sw_nil] at h2'
          have h1' := swap_params' h1
          rw [sw_nil] at h1'
          rw [h1', h2']
          simp
        · refine captures_symm (fun x v hl w hvw => ih v w ?_ hvw) hc
          have := lookup_size hl
          simp at hs
          omega
    case PropV t env =>
      cases env with
      | Env tys vars =>
        simp only [Inv] at h
        obtain ⟨u, vars2, pairs, rfl, hj, hc⟩ := h
        simp only [Inv]
        refine ⟨t, vars, sw pairs, rfl, ?_, ?_⟩
        · have := swap_expr hj
          rwa [sw_nil] at this
        · refine captures_symm (fun x v hl w hvw => ih v w ?_ hvw) hc
          have := lookup_size hl
          simp at hs
          omega
    case TupleV vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      simp at hs
      exact ⟨vs, rfl, values_symm vs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case SetV t xs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      simp at hs
      exact ⟨xs, rfl, values_symm xs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case ADTV c tps vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      simp at hs
      exact ⟨vs, rfl, values_symm vs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case BagV t xs =>
      simp only [Inv] at h
      obtain ⟨ys, rfl, hy⟩ := h
      simp at hs
      refine ⟨xs, rfl, bag_symm xs ys (fun v n hv w => ih v w ?_) hy⟩
      have := List.sizeOf_lt_of_mem hv
      rw [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    case MapV k t xs d =>
      simp only [Inv] at h
      obtain ⟨ys, e, rfl, hy, hd⟩ := h
      simp at hs
      refine ⟨xs, d, rfl, map_symm xs ys (fun a b hv => ?_) hy, ih d e (by omega) hd⟩
      have := List.sizeOf_lt_of_mem hv
      rw [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨fun w => ih a w (by omega), fun w => ih b w (by omega)⟩
    all_goals (simp only [Inv] at h; subst h; simp [Inv])

/-- The equivalence of values is symmetric. -/
theorem eqv_symm {v w : Value} (h : equiv_value v w = true) : equiv_value w v = true :=
  eqv_symm_k _ v w (Nat.lt_succ_self _) h

theorem values_symm' {vs ws : List Value} (h : equiv_values vs ws = true) :
    equiv_values ws vs = true :=
  values_symm vs ws (fun _ _ _ => eqv_symm) h

end Inox.Equivalent
