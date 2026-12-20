/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Equivalent

/-!
# Matches of expressions compose and reverse

The match of two expressions (`pair_expr`) pairs the variables that occur free in them at the same
places. Two matches, of `e` with `f` and of `f` with `g`, compose: `e` matches `g`, pairing `x`
with `z` only where the first pairs `x` with some `y` and the second `y` with `z` (`tr_expr`). The
binders that the three expressions are under compose the same way (`Comp`). A match reverses:
`f` matches `e`, with the pairs and the binders reversed (`sw_expr`).

`Inox/Rules/LamEquality.lean` uses them to show that two closures of one class (`Same`), which a
chain of equivalent closures links, capture values of one class at the variables that their
lambdas pair.
-/

namespace Inox.PairTrans

open Inox.Semantics
open Inox.Equivalent

/-! ## Bound type parameters -/

theorem lookup_bound {tys : List TypeBinding} {x : Id} (h : bound tys (.TypeParameter x) = true) :
    ∃ a t tenv, lookup_type tys x = some (.TypeBinding a t tenv) := bound_iff.1 h

/-- A bound type parameter on the left of a type that isn't bound. -/
theorem pair_type_ul {A B : List TypeBinding} (rho : List IdPair) {x a : Id} {t1 u : Ty}
    {A' : List TypeBinding} (h1 : lookup_type A x = some (.TypeBinding a t1 A'))
    (hu : bound B u = false) :
    pair_type A B rho (.TypeParameter x) u = closed_pairs (pair_type A' B [] t1 u) := by
  rw [pair_type_unfold, ite_eq_left (bound_iff.2 ⟨_, _, _, h1⟩), hu]
  simp only [Bool.false_eq_true, ite_false]
  rw [unfold_left_eq, h1]

/-- A bound type parameter on the right of a type that isn't bound. -/
theorem pair_type_ur {A B : List TypeBinding} (rho : List IdPair) {y b : Id} {t u1 : Ty}
    {B' : List TypeBinding} (ht : bound A t = false)
    (h2 : lookup_type B y = some (.TypeBinding b u1 B')) :
    pair_type A B rho t (.TypeParameter y) = closed_pairs (pair_type A B' [] t u1) := by
  rw [pair_type_unfold, ht]
  simp only [Bool.false_eq_true, ite_false]
  rw [ite_eq_left (bound_iff.2 ⟨_, _, _, h2⟩), unfold_right_eq, h2]

theorem closed_some {p : Option (List IdPair)} {ps : List IdPair} (h : closed_pairs p = some ps) :
    p = some [] ∧ ps = [] := by
  cases p with
  | none => simp [closed_pairs] at h
  | some q =>
    cases q with
    | nil => simp only [closed_pairs, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
    | cons _ _ => simp [closed_pairs] at h

theorem forget_some' {p : Option (List IdPair)} {ps : List IdPair} (h : forget_pairs p = some ps) :
    ∃ q, p = some q := by
  cases p with
  | none => cases h
  | some q => exact ⟨q, rfl⟩

theorem closed_nil {p : Option (List IdPair)} (h : p = some []) : closed_pairs p = some [] := by
  subst h; rfl

theorem bound_false_of_lookup {tys : List TypeBinding} {t : Ty}
    (h : ¬ bound tys t = true) : bound tys t = false := by simpa using h

/-! ## Closed matches extend

A match under the binders `pre` that pairs no free variables is the same under `pre ++ rho`. -/

/-- Where `a` pairs no variables, so does `a'`. -/
def Ex (a a' : Option (List IdPair)) : Prop := a = some [] → a' = some []

theorem Ex.refl (a : Option (List IdPair)) : Ex a a := fun h => h

theorem Ex.none {a' : Option (List IdPair)} : Ex none a' := fun h => by cases h

theorem Ex.join {a a' b b' : Option (List IdPair)} (ha : Ex a a') (hb : Ex b b') :
    Ex (join_pairs a b) (join_pairs a' b') := by
  intro h
  obtain ⟨xs, ys, h1, h2, h3⟩ := join_some h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h3.symm
  rw [ha h1, hb h2]; rfl

theorem Ex.var (rho : List IdPair) : ∀ (pre : List IdPair) (x y : Id),
    Ex (pair_var pre x y) (pair_var (pre ++ rho) x y)
  | [], x, y, h => by simp [pair_var] at h
  | .IdPair a b :: pre, x, y, h => by
    simp only [List.cons_append, pair_var] at h ⊢
    split
    · split at h
      · exact h
      · rename_i h1 h2; exact absurd h1 h2
    · split at h
      · rename_i h1 h2; exact absurd h2 h1
      · split
        · split at h
          · cases h
          · rename_i h1 h2; exact absurd h1 h2
        · split at h
          · rename_i h1 h2; exact absurd h2 h1
          · exact Ex.var rho pre x y h

theorem ex_exprs {A B : List TypeBinding} {rho : List IdPair} : ∀ (es fs : List Expr) (pre : List IdPair),
    (∀ e ∈ es, ∀ pre f, Ex (pair_expr A B pre e f) (pair_expr A B (pre ++ rho) e f)) →
    Ex (pair_exprs A B pre es fs) (pair_exprs A B (pre ++ rho) es fs)
  | [], [], _, _ => by simp only [pair_exprs]; exact Ex.refl _
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Ex.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Ex.none
  | e :: es, f :: fs, pre, h => by
    simp only [pair_exprs]
    exact Ex.join (h e List.mem_cons_self pre f)
      (ex_exprs es fs pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem ex_entries {A B : List TypeBinding} {rho : List IdPair} :
    ∀ (es fs : List ExprPair) (pre : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ pre f, Ex (pair_expr A B pre a f) (pair_expr A B (pre ++ rho) a f)) ∧
      (∀ pre f, Ex (pair_expr A B pre b f) (pair_expr A B (pre ++ rho) b f))) →
    Ex (pair_entries A B pre es fs) (pair_entries A B (pre ++ rho) es fs)
  | [], [], _, _ => by simp only [pair_entries]; exact Ex.refl _
  | [], _ :: _, _, _ => by simp only [pair_entries]; exact Ex.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Ex.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, pre, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Ex.join (Ex.join (h1.1 pre c) (h1.2 pre d))
      (ex_entries es fs pre fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem ex_types {A B : List TypeBinding} {rho : List IdPair} : ∀ (ts us : List Ty) (pre : List IdPair),
    (∀ t ∈ ts, ∀ pre u, Ex (pair_type A B pre t u) (pair_type A B (pre ++ rho) t u)) →
    Ex (pair_types A B pre ts us) (pair_types A B (pre ++ rho) ts us)
  | [], [], _, _ => by simp only [pair_types]; exact Ex.refl _
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Ex.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Ex.none
  | t :: ts, u :: us, pre, h => by
    simp only [pair_types]
    exact Ex.join (h t List.mem_cons_self pre u)
      (ex_types ts us pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem ex_params {A B : List TypeBinding} {rho : List IdPair} : ∀ (ps qs : List Param) (pre : List IdPair),
    (∀ x t, Param.Param x t ∈ ps →
      ∀ pre u, Ex (pair_type A B pre t u) (pair_type A B (pre ++ rho) t u)) →
    Ex (pair_params A B pre ps qs) (pair_params A B (pre ++ rho) ps qs)
  | [], [], _, _ => by simp only [pair_params]; exact Ex.refl _
  | [], _ :: _, _, _ => by simp only [pair_params]; exact Ex.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Ex.none
  | .Param x t :: ps, .Param y u :: qs, pre, h => by
    simp only [pair_params]
    exact Ex.join (h x t List.mem_cons_self pre u)
      (ex_params ps qs (.IdPair x y :: pre) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

set_option hygiene false in
/-- One step of `ex_all`: the subterms are smaller than `s`. -/
macro "ex_auto" : tactic => `(tactic| repeat' (first
  | exact Ex.none
  | exact Ex.refl _
  | exact Ex.var _ _ _ _
  | exact ih.1 _ (by omega) _ _
  | exact ih.2 _ (by omega) _ _
  | exact ih.1 _ (by omega) (_ :: _) _
  | (rw [bind_pairs_append]; exact ih.1 _ (by omega) _ _)
  | (rw [bind_pairs_append]; exact ih.2 _ (by omega) _ _)
  | (rw [bind_pairs_seq_append]; exact ih.2 _ (by omega) _ _)
  | exact ex_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact ex_types _ _ _ fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact ex_params _ _ _ fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact ex_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩
  | apply Ex.join))

theorem ex_all (A B : List TypeBinding) (rho : List IdPair) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s →
      ∀ pre f, Ex (pair_expr A B pre e f) (pair_expr A B (pre ++ rho) e f)) ∧
    (∀ t : Ty, sizeOf t < s →
      ∀ pre u, Ex (pair_type A B pre t u) (pair_type A B (pre ++ rho) t u)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs pre f
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> split <;> ex_auto
    · intro t hs pre u
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht
        rw [pair_type_tp_left _ _ (pre ++ rho) pre]
        exact Ex.refl _
      have hb1 := not_bound (tys := A) (fun x h => ht ⟨x, h⟩)
      rw [pair_type_unfold, pair_type_unfold, hb1]
      simp only [Bool.false_eq_true, ite_false]
      split
      · exact Ex.refl _
      cases t <;> (try simp at hs) <;>
        first | exact absurd ⟨_, rfl⟩ ht | (unfold pair_shape; split <;> ex_auto)

/-- A match of types that pairs no variables does so under more binders. -/
theorem ex_type {A B : List TypeBinding} (rho : List IdPair) {t u : Ty}
    (h : pair_type A B [] t u = some []) : pair_type A B rho t u = some [] :=
  (ex_all A B rho _).2 t (Nat.lt_succ_self _) [] u h

/-! ## Composition -/

/-- The binders `r3` are those of `r1` composed with those of `r2`, place by place. -/
inductive Comp : List IdPair → List IdPair → List IdPair → Prop
  | nil : Comp [] [] []
  | cons {r1 r2 r3 : List IdPair} (a b c : Id) :
      Comp r1 r2 r3 → Comp (.IdPair a b :: r1) (.IdPair b c :: r2) (.IdPair a c :: r3)

/-- Where the matches `o1` and `o2` give pairs, `o3` gives some, each of which composes a pair of
the first with one of the second. -/
def Tr (o1 o2 o3 : Option (List IdPair)) : Prop :=
  ∀ p1 p2, o1 = some p1 → o2 = some p2 → ∃ p3, o3 = some p3 ∧
    ∀ x z, IdPair.IdPair x z ∈ p3 → ∃ y, IdPair.IdPair x y ∈ p1 ∧ IdPair.IdPair y z ∈ p2

theorem Tr.none_l {o2 o3 : Option (List IdPair)} : Tr none o2 o3 := fun _ _ h => by cases h

theorem Tr.none_m {o1 o3 : Option (List IdPair)} : Tr o1 none o3 := fun _ _ _ h => by cases h

theorem Tr.nil : Tr (some []) (some []) (some []) := fun _ _ _ _ => ⟨[], rfl, by simp⟩

theorem Tr.of_nil {o1 o2 o3 : Option (List IdPair)} (h : o3 = some []) : Tr o1 o2 o3 :=
  fun _ _ _ _ => ⟨[], h, by simp⟩

theorem comp_nil_left {p2 p3 : List IdPair}
    (h : ∀ x z, IdPair.IdPair x z ∈ p3 → ∃ y, IdPair.IdPair x y ∈ ([] : List IdPair) ∧
      IdPair.IdPair y z ∈ p2) : p3 = [] := by
  cases p3 with
  | nil => rfl
  | cons q _ =>
    obtain ⟨x, z⟩ := q
    obtain ⟨y, hy, -⟩ := h x z List.mem_cons_self
    cases hy

theorem comp_nil_right {p1 p3 : List IdPair}
    (h : ∀ x z, IdPair.IdPair x z ∈ p3 → ∃ y, IdPair.IdPair x y ∈ p1 ∧
      IdPair.IdPair y z ∈ ([] : List IdPair)) : p3 = [] := by
  cases p3 with
  | nil => rfl
  | cons q _ =>
    obtain ⟨x, z⟩ := q
    obtain ⟨y, -, hy⟩ := h x z List.mem_cons_self
    cases hy

theorem Tr.pairs_if {α : Type} (a b c : α) {_ : Decidable (a = b)} {_ : Decidable (b = c)}
    {_ : Decidable (a = c)} :
    Tr (pairs_if (decide (a = b))) (pairs_if (decide (b = c))) (pairs_if (decide (a = c))) := by
  intro p1 p2 h1 h2
  have hab : a = b := of_decide_eq_true (pairs_if_some h1).1
  have hbc : b = c := of_decide_eq_true (pairs_if_some h2).1
  subst hab hbc
  exact ⟨[], by simp [Semantics.pairs_if], by simp⟩

theorem Tr.join {a1 a2 a3 b1 b2 b3 : Option (List IdPair)} (ha : Tr a1 a2 a3) (hb : Tr b1 b2 b3) :
    Tr (join_pairs a1 b1) (join_pairs a2 b2) (join_pairs a3 b3) := by
  intro p1 p2 h1 h2
  obtain ⟨x1, y1, rfl, rfl, rfl⟩ := join_some h1
  obtain ⟨x2, y2, rfl, rfl, rfl⟩ := join_some h2
  obtain ⟨x3, hx3, hx⟩ := ha x1 x2 rfl rfl
  obtain ⟨y3, hy3, hy⟩ := hb y1 y2 rfl rfl
  refine ⟨x3 ++ y3, by rw [hx3, hy3, join_some_some], ?_⟩
  intro x z hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨y, h1, h2⟩ := hx x z hm
    exact ⟨y, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
  · obtain ⟨y, h1, h2⟩ := hy x z hm
    exact ⟨y, List.mem_append_right _ h1, List.mem_append_right _ h2⟩

theorem Tr.join_params {A B C : List TypeBinding} {r1 r2 r3 : List IdPair} {ps qs ws : List Param}
    {m1 m2 m3 : Option (List IdPair)}
    (ha : Tr (pair_params A B r1 ps qs) (pair_params B C r2 qs ws) (pair_params A C r3 ps ws))
    (hb : ps.length = qs.length → qs.length = ws.length → Tr m1 m2 m3) :
    Tr (join_pairs (pair_params A B r1 ps qs) m1) (join_pairs (pair_params B C r2 qs ws) m2)
      (join_pairs (pair_params A C r3 ps ws) m3) := by
  intro p1 p2 h1 h2
  obtain ⟨x1, y1, e1, -, -⟩ := join_some h1
  obtain ⟨x2, y2, e2, -, -⟩ := join_some h2
  exact Tr.join ha (hb (pair_params_length e1) (pair_params_length e2)) p1 p2 h1 h2

theorem Tr.var {r1 r2 r3 : List IdPair} (hc : Comp r1 r2 r3) (x y z : Id) :
    Tr (pair_var r1 x y) (pair_var r2 y z) (pair_var r3 x z) := by
  induction hc generalizing x y z with
  | nil =>
    intro p1 p2 h1 h2
    simp only [pair_var, Option.some.injEq] at h1 h2
    subst h1 h2
    refine ⟨[.IdPair x z], by simp [pair_var], ?_⟩
    intro a c hm
    simp only [List.mem_singleton, IdPair.IdPair.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨y, by simp, by simp⟩
  | cons a b c _ ih =>
    intro p1 p2 h1 h2
    simp only [pair_var] at h1 h2 ⊢
    by_cases hx : x = a
    · subst hx
      rw [dite_eq_left rfl] at h1
      rw [dite_eq_left rfl]
      by_cases hy : y = b
      · subst hy
        rw [dite_eq_left rfl] at h2
        by_cases hz : z = c
        · subst hz
          exact ⟨[], by simp [Semantics.pairs_if], by simp⟩
        · simp [Semantics.pairs_if, hz] at h2
      · simp [Semantics.pairs_if, hy] at h1
    · rw [dite_eq_right hx] at h1
      rw [dite_eq_right hx]
      by_cases hy : y = b
      · subst hy
        rw [dite_eq_left rfl] at h1
        cases h1
      · rw [dite_eq_right hy] at h1 h2
        by_cases hz : z = c
        · subst hz
          rw [dite_eq_left rfl] at h2
          cases h2
        · rw [dite_eq_right hz] at h2
          rw [dite_eq_right hz]
          exact ih x y z p1 p2 h1 h2

theorem comp_bind : ∀ (ps qs ws : List Param) {r1 r2 r3 : List IdPair},
    ps.length = qs.length → qs.length = ws.length → Comp r1 r2 r3 →
    Comp (bind_pairs ps qs r1) (bind_pairs qs ws r2) (bind_pairs ps ws r3)
  | [], [], [], _, _, _, _, _, hc => by simpa [bind_pairs] using hc
  | [], [], _ :: _, _, _, _, _, h, _ => by simp at h
  | [], _ :: _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h, _ => by simp at h
  | .Param x _ :: ps, .Param y _ :: qs, .Param z _ :: ws, _, _, _, h1, h2, hc => by
    simp only [bind_pairs]
    exact .cons x y z (comp_bind ps qs ws (by simpa using h1) (by simpa using h2) hc)

theorem comp_seq : ∀ (ps qs ws : List Param) {r1 r2 r3 : List IdPair},
    ps.length = qs.length → qs.length = ws.length → Comp r1 r2 r3 →
    Comp (bind_pairs_seq ps qs r1) (bind_pairs_seq qs ws r2) (bind_pairs_seq ps ws r3)
  | [], [], [], _, _, _, _, _, hc => by simpa [bind_pairs_seq] using hc
  | [], [], _ :: _, _, _, _, _, h, _ => by simp at h
  | [], _ :: _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, _, h, _ => by simp at h
  | .Param x _ :: ps, .Param y _ :: qs, .Param z _ :: ws, _, _, _, h1, h2, hc => by
    simp only [bind_pairs_seq]
    exact comp_seq ps qs ws (by simpa using h1) (by simpa using h2) (.cons x y z hc)

theorem tr_exprs {A B C : List TypeBinding} : ∀ (es fs gs : List Expr) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ e ∈ es, ∀ r1 r2 r3 f g, Comp r1 r2 r3 →
      Tr (pair_expr A B r1 e f) (pair_expr B C r2 f g) (pair_expr A C r3 e g)) →
    Tr (pair_exprs A B r1 es fs) (pair_exprs B C r2 fs gs) (pair_exprs A C r3 es gs)
  | [], [], [], _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.nil
  | [], [], _ :: _, _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_m
  | [], _ :: _, _, _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_l
  | _ :: _, [], _, _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_l
  | _ :: _, _ :: _, [], _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_m
  | e :: es, f :: fs, g :: gs, _, _, _, hc, h => by
    simp only [pair_exprs]
    exact Tr.join (h e List.mem_cons_self _ _ _ f g hc)
      (tr_exprs es fs gs hc fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem tr_types {A B C : List TypeBinding} : ∀ (ts us ws : List Ty) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ t ∈ ts, ∀ r1 r2 r3 u w, Comp r1 r2 r3 →
      Tr (pair_type A B r1 t u) (pair_type B C r2 u w) (pair_type A C r3 t w)) →
    Tr (pair_types A B r1 ts us) (pair_types B C r2 us ws) (pair_types A C r3 ts ws)
  | [], [], [], _, _, _, _, _ => by simp only [pair_types]; exact Tr.nil
  | [], [], _ :: _, _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_m
  | [], _ :: _, _, _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_l
  | _ :: _, [], _, _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_l
  | _ :: _, _ :: _, [], _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_m
  | t :: ts, u :: us, w :: ws, _, _, _, hc, h => by
    simp only [pair_types]
    exact Tr.join (h t List.mem_cons_self _ _ _ u w hc)
      (tr_types ts us ws hc fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem tr_entries {A B C : List TypeBinding} : ∀ (es fs gs : List ExprPair) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ r1 r2 r3 f g, Comp r1 r2 r3 → Tr (pair_expr A B r1 a f) (pair_expr B C r2 f g) (pair_expr A C r3 a g)) ∧
      (∀ r1 r2 r3 f g, Comp r1 r2 r3 → Tr (pair_expr A B r1 b f) (pair_expr B C r2 f g) (pair_expr A C r3 b g))) →
    Tr (pair_entries A B r1 es fs) (pair_entries B C r2 fs gs) (pair_entries A C r3 es gs)
  | [], [], [], _, _, _, _, _ => by simp only [pair_entries]; exact Tr.nil
  | [], [], _ :: _, _, _, _, _, _ => by simp only [pair_entries]; exact Tr.none_m
  | [], .ExprPair _ _ :: _, _, _, _, _, _, _ => by simp only [pair_entries]; exact Tr.none_l
  | .ExprPair _ _ :: _, [], _, _, _, _, _, _ => by simp only [pair_entries]; exact Tr.none_l
  | _ :: _, .ExprPair _ _ :: _, [], _, _, _, _, _ => by simp only [pair_entries]; exact Tr.none_m
  | .ExprPair a b :: es, .ExprPair c d :: fs, .ExprPair e f :: gs, _, _, _, hc, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Tr.join (Tr.join (h1.1 _ _ _ c e hc) (h1.2 _ _ _ d f hc))
      (tr_entries es fs gs hc fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem tr_params {A B C : List TypeBinding} : ∀ (ps qs ws : List Param) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ x t, Param.Param x t ∈ ps → ∀ r1 r2 r3 u w, Comp r1 r2 r3 →
      Tr (pair_type A B r1 t u) (pair_type B C r2 u w) (pair_type A C r3 t w)) →
    Tr (pair_params A B r1 ps qs) (pair_params B C r2 qs ws) (pair_params A C r3 ps ws)
  | [], [], [], _, _, _, _, _ => by simp only [pair_params]; exact Tr.nil
  | [], [], _ :: _, _, _, _, _, _ => by simp only [pair_params]; exact Tr.none_m
  | [], _ :: _, _, _, _, _, _, _ => by simp only [pair_params]; exact Tr.none_l
  | .Param _ _ :: _, [], _, _, _, _, _, _ => by simp only [pair_params]; exact Tr.none_l
  | _ :: _, .Param _ _ :: _, [], _, _, _, _, _ => by simp only [pair_params]; exact Tr.none_m
  | .Param x t :: ps, .Param y u :: qs, .Param z w :: ws, _, _, _, hc, h => by
    simp only [pair_params]
    exact Tr.join (h x t List.mem_cons_self _ _ _ u w hc)
      (tr_params ps qs ws (.cons x y z hc) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

set_option hygiene false in
/-- One step of `tr_all`: the subterms are smaller than `s`. -/
macro "tr_auto" : tactic => `(tactic| repeat' (first
  | exact Tr.none_l
  | exact Tr.none_m
  | exact Tr.nil
  | exact Tr.pairs_if _ _ _
  | exact Tr.var hc _ _ _
  | exact ih.1 _ (by omega) _ _ _ _ _ hc
  | exact ih.2 _ (by omega) _ _ _ _ _ hc
  | exact ih.1 _ (by omega) _ _ _ _ _ (.cons _ _ _ hc)
  | exact fun h1 h2 => ih.1 _ (by omega) _ _ _ _ _ (comp_bind _ _ _ h1 h2 hc)
  | exact fun h1 h2 => ih.2 _ (by omega) _ _ _ _ _ (comp_bind _ _ _ h1 h2 hc)
  | exact fun h1 h2 => ih.2 _ (by omega) _ _ _ _ _ (comp_seq _ _ _ h1 h2 hc)
  | exact tr_exprs _ _ _ hc fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact tr_types _ _ _ hc fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact tr_params _ _ _ hc fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact tr_entries _ _ _ hc fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩
  | apply Tr.join_params
  | apply Tr.join))

set_option maxHeartbeats 16000000 in
theorem tr_all : ∀ N : Nat, ∀ A B C : List TypeBinding, sizeOf A + sizeOf B + sizeOf C < N →
    ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ r1 r2 r3 f g, Comp r1 r2 r3 →
      Tr (pair_expr A B r1 e f) (pair_expr B C r2 f g) (pair_expr A C r3 e g)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ r1 r2 r3 u w, Comp r1 r2 r3 →
      Tr (pair_type A B r1 t u) (pair_type B C r2 u w) (pair_type A C r3 t w)) := by
  intro N
  induction N with
  | zero => intro A B C h; omega
  | succ N ihN =>
  intro A B C hN s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs r1 r2 r3 f g hc
      cases e <;> (try simp at hs) <;> cases f <;>
        (try (simp only [pair_expr]; exact Tr.none_l)) <;> cases g <;>
        (try (simp only [pair_expr]; exact Tr.none_m)) <;> simp only [pair_expr] <;> tr_auto
    · intro t hs r1 r2 r3 u w hc
      by_cases bt : bound A t = true
      · -- a bound type parameter on the left: its match with `w` pairs no variables
        obtain ⟨x, rfl⟩ := bound_tp bt
        obtain ⟨a, t1, A', hA⟩ := lookup_bound bt
        have sA := lookup_type_size hA
        intro p1 p2 h1 h2
        suffices h3 : pair_type A C r3 (.TypeParameter x) w = some [] from ⟨[], h3, by simp⟩
        by_cases bu : bound B u = true
        · obtain ⟨y, rfl⟩ := bound_tp bu
          obtain ⟨b, u1, B', hB⟩ := lookup_bound bu
          have sB := lookup_type_size hB
          rw [pair_type_bound _ hA hB] at h1
          obtain ⟨q1, hq1⟩ := forget_some' h1
          by_cases bw : bound C w = true
          · obtain ⟨z, rfl⟩ := bound_tp bw
            obtain ⟨c, w1, C', hC⟩ := lookup_bound bw
            have sC := lookup_type_size hC
            rw [pair_type_bound _ hB hC] at h2
            obtain ⟨q2, hq2⟩ := forget_some' h2
            obtain ⟨p3, hp3, -⟩ := (ihN A' B' C' (by omega) (sizeOf t1 + 1)).2 t1 (by omega)
              [] [] [] u1 w1 Comp.nil q1 q2 hq1 hq2
            rw [pair_type_bound _ hA hC, hp3]; rfl
          · have bw' := bound_false_of_lookup bw
            rw [pair_type_ul _ hB bw'] at h2
            obtain ⟨hq2, -⟩ := closed_some h2
            obtain ⟨p3, hp3, hcomp⟩ := (ihN A' B' C (by omega) (sizeOf t1 + 1)).2 t1 (by omega)
              [] [] [] u1 w Comp.nil q1 [] hq1 hq2
            rw [comp_nil_right hcomp] at hp3
            rw [pair_type_ul _ hA bw', hp3]; rfl
        · have bu' := bound_false_of_lookup bu
          rw [pair_type_ul _ hA bu'] at h1
          obtain ⟨hq1, -⟩ := closed_some h1
          by_cases bw : bound C w = true
          · obtain ⟨z, rfl⟩ := bound_tp bw
            obtain ⟨c, w1, C', hC⟩ := lookup_bound bw
            have sC := lookup_type_size hC
            rw [pair_type_ur _ bu' hC] at h2
            obtain ⟨hq2, -⟩ := closed_some h2
            obtain ⟨p3, hp3, -⟩ := (ihN A' B C' (by omega) (sizeOf t1 + 1)).2 t1 (by omega)
              [] [] [] u w1 Comp.nil [] [] hq1 hq2
            rw [pair_type_bound _ hA hC, hp3]; rfl
          · have bw' := bound_false_of_lookup bw
            obtain ⟨q2, hq2⟩ := pair_type_nil h2
            obtain ⟨p3, hp3, hcomp⟩ := (ihN A' B C (by omega) (sizeOf t1 + 1)).2 t1 (by omega)
              [] [] [] u w Comp.nil [] q2 hq1 hq2
            rw [comp_nil_left hcomp] at hp3
            rw [pair_type_ul _ hA bw', hp3]; rfl
      have bt' := bound_false_of_lookup bt
      by_cases bw : bound C w = true
      · -- a bound type parameter on the right
        obtain ⟨z, rfl⟩ := bound_tp bw
        obtain ⟨c, w1, C', hC⟩ := lookup_bound bw
        have sC := lookup_type_size hC
        intro p1 p2 h1 h2
        suffices h3 : pair_type A C r3 t (.TypeParameter z) = some [] from ⟨[], h3, by simp⟩
        rw [pair_type_ur _ bt' hC]
        by_cases bu : bound B u = true
        · obtain ⟨y, rfl⟩ := bound_tp bu
          obtain ⟨b, u1, B', hB⟩ := lookup_bound bu
          have sB := lookup_type_size hB
          rw [pair_type_ur _ bt' hB] at h1
          obtain ⟨hq1, -⟩ := closed_some h1
          rw [pair_type_bound _ hB hC] at h2
          obtain ⟨q2, hq2⟩ := forget_some' h2
          obtain ⟨p3, hp3, hcomp⟩ := (ihN A B' C' (by omega) (sizeOf t + 1)).2 t (by omega)
            [] [] [] u1 w1 Comp.nil [] q2 hq1 hq2
          rw [comp_nil_left hcomp] at hp3
          rw [hp3]; rfl
        · have bu' := bound_false_of_lookup bu
          obtain ⟨q1, hq1⟩ := pair_type_nil h1
          rw [pair_type_ur _ bu' hC] at h2
          obtain ⟨hq2, -⟩ := closed_some h2
          obtain ⟨p3, hp3, hcomp⟩ := (ihN A B C' (by omega) (sizeOf t + 1)).2 t (by omega)
            [] [] [] u w1 Comp.nil q1 [] hq1 hq2
          rw [comp_nil_right hcomp] at hp3
          rw [hp3]; rfl
      have bw' := bound_false_of_lookup bw
      by_cases bu : bound B u = true
      · -- a bound type parameter in the middle: the three match without pairing variables
        obtain ⟨y, rfl⟩ := bound_tp bu
        obtain ⟨b, u1, B', hB⟩ := lookup_bound bu
        have sB := lookup_type_size hB
        intro p1 p2 h1 h2
        rw [pair_type_ur _ bt' hB] at h1
        obtain ⟨hq1, -⟩ := closed_some h1
        rw [pair_type_ul _ hB bw'] at h2
        obtain ⟨hq2, -⟩ := closed_some h2
        obtain ⟨p3, hp3, hcomp⟩ := (ihN A B' C (by omega) (sizeOf t + 1)).2 t (by omega)
          [] [] [] u1 w Comp.nil [] [] hq1 hq2
        rw [comp_nil_left hcomp] at hp3
        exact ⟨[], ex_type r3 hp3, by simp⟩
      have bu' := bound_false_of_lookup bu
      rw [pair_type_unfold, pair_type_unfold, pair_type_unfold, bt', bu', bw']
      simp only [Bool.false_eq_true, ite_false]
      cases t <;> (try simp at hs) <;> cases u <;>
        (try (simp only [pair_shape]; exact Tr.none_l)) <;> cases w <;>
        (try (simp only [pair_shape]; exact Tr.none_m)) <;> simp only [pair_shape] <;> tr_auto

/-- Matches compose: where `e` matches `f` and `f` matches `g` under binders that compose, `e`
matches `g`, each of its pairs composing one of each. -/
theorem tr_expr {A B C : List TypeBinding} {r1 r2 r3 : List IdPair} (hc : Comp r1 r2 r3)
    (e f g : Expr) :
    Tr (pair_expr A B r1 e f) (pair_expr B C r2 f g) (pair_expr A C r3 e g) :=
  (tr_all _ A B C (Nat.lt_succ_self _) _).1 e (Nat.lt_succ_self _) r1 r2 r3 f g hc

/-! ## Reversal -/

/-- The pair reversed. -/
def swapP : IdPair → IdPair
  | .IdPair a b => .IdPair b a

/-- The pairs reversed. -/
def swapAll (rho : List IdPair) : List IdPair := rho.map swapP

/-- Where the match `o` gives pairs, `o'` gives the reversed ones, or fewer. -/
def Sw (o o' : Option (List IdPair)) : Prop :=
  ∀ p, o = some p → ∃ p', o' = some p' ∧ ∀ x y, IdPair.IdPair x y ∈ p' → IdPair.IdPair y x ∈ p

theorem Sw.none {o' : Option (List IdPair)} : Sw none o' := fun _ h => by cases h

theorem Sw.nil : Sw (some []) (some []) := fun _ _ => ⟨[], rfl, by simp⟩

theorem Sw.pairs_if {α : Type} (a b : α) {_ : Decidable (a = b)} {_ : Decidable (b = a)} :
    Sw (pairs_if (decide (a = b))) (pairs_if (decide (b = a))) := by
  intro p h
  have hab : a = b := of_decide_eq_true (pairs_if_some h).1
  subst hab
  exact ⟨[], by simp [Semantics.pairs_if], by simp⟩

theorem Sw.join {a a' b b' : Option (List IdPair)} (ha : Sw a a') (hb : Sw b b') :
    Sw (join_pairs a b) (join_pairs a' b') := by
  intro p h
  obtain ⟨x1, y1, rfl, rfl, rfl⟩ := join_some h
  obtain ⟨x2, hx2, hx⟩ := ha x1 rfl
  obtain ⟨y2, hy2, hy⟩ := hb y1 rfl
  refine ⟨x2 ++ y2, by rw [hx2, hy2, join_some_some], ?_⟩
  intro x y hm
  rcases List.mem_append.1 hm with hm | hm
  · exact List.mem_append_left _ (hx x y hm)
  · exact List.mem_append_right _ (hy x y hm)

theorem Sw.var (rho : List IdPair) (x y : Id) :
    Sw (pair_var rho x y) (pair_var (swapAll rho) y x) := by
  induction rho with
  | nil =>
    intro p h
    simp only [pair_var, Option.some.injEq] at h
    subst h
    refine ⟨[.IdPair y x], by simp [pair_var, swapAll], ?_⟩
    intro a b hm
    simp only [List.mem_singleton, IdPair.IdPair.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp
  | cons q rho ih =>
    obtain ⟨a, b⟩ := q
    intro p h
    have hsw : swapAll (.IdPair a b :: rho) = .IdPair b a :: swapAll rho := rfl
    rw [hsw]
    simp only [pair_var] at h ⊢
    by_cases hx : x = a
    · subst hx
      rw [dite_eq_left rfl] at h
      by_cases hy : y = b
      · subst hy
        rw [dite_eq_left rfl]
        exact ⟨[], by simp [Semantics.pairs_if], by simp⟩
      · simp [Semantics.pairs_if, hy] at h
    · rw [dite_eq_right hx] at h
      by_cases hy : y = b
      · subst hy
        rw [dite_eq_left rfl] at h
        cases h
      · rw [dite_eq_right hy] at h
        rw [dite_eq_right hy, dite_eq_right hx]
        exact ih p h

theorem swap_bind : ∀ (ps qs : List Param) (rho : List IdPair),
    swapAll (bind_pairs ps qs rho) = bind_pairs qs ps (swapAll rho)
  | [], [], _ => by simp [bind_pairs]
  | [], .Param _ _ :: _, _ => by simp [bind_pairs]
  | .Param _ _ :: _, [], _ => by simp [bind_pairs]
  | .Param x _ :: ps, .Param y _ :: qs, rho => by
    simp only [bind_pairs]
    rw [← swap_bind ps qs rho]
    rfl

theorem swap_seq : ∀ (ps qs : List Param) (rho : List IdPair),
    swapAll (bind_pairs_seq ps qs rho) = bind_pairs_seq qs ps (swapAll rho)
  | [], [], _ => by simp [bind_pairs_seq]
  | [], .Param _ _ :: _, _ => by simp [bind_pairs_seq]
  | .Param _ _ :: _, [], _ => by simp [bind_pairs_seq]
  | .Param x _ :: ps, .Param y _ :: qs, rho => by
    simp only [bind_pairs_seq]
    rw [swap_seq ps qs]
    rfl

theorem sw_exprs {A B : List TypeBinding} : ∀ (es fs : List Expr) (rho : List IdPair),
    (∀ e ∈ es, ∀ rho f, Sw (pair_expr A B rho e f) (pair_expr B A (swapAll rho) f e)) →
    Sw (pair_exprs A B rho es fs) (pair_exprs B A (swapAll rho) fs es)
  | [], [], _, _ => by simp only [pair_exprs]; exact Sw.nil
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Sw.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Sw.none
  | e :: es, f :: fs, rho, h => by
    simp only [pair_exprs]
    exact Sw.join (h e List.mem_cons_self rho f)
      (sw_exprs es fs rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem sw_types {A B : List TypeBinding} : ∀ (ts us : List Ty) (rho : List IdPair),
    (∀ t ∈ ts, ∀ rho u, Sw (pair_type A B rho t u) (pair_type B A (swapAll rho) u t)) →
    Sw (pair_types A B rho ts us) (pair_types B A (swapAll rho) us ts)
  | [], [], _, _ => by simp only [pair_types]; exact Sw.nil
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Sw.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Sw.none
  | t :: ts, u :: us, rho, h => by
    simp only [pair_types]
    exact Sw.join (h t List.mem_cons_self rho u)
      (sw_types ts us rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem sw_entries {A B : List TypeBinding} : ∀ (es fs : List ExprPair) (rho : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho f, Sw (pair_expr A B rho a f) (pair_expr B A (swapAll rho) f a)) ∧
      (∀ rho f, Sw (pair_expr A B rho b f) (pair_expr B A (swapAll rho) f b))) →
    Sw (pair_entries A B rho es fs) (pair_entries B A (swapAll rho) fs es)
  | [], [], _, _ => by simp only [pair_entries]; exact Sw.nil
  | [], .ExprPair _ _ :: _, _, _ => by simp only [pair_entries]; exact Sw.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Sw.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, rho, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Sw.join (Sw.join (h1.1 rho c) (h1.2 rho d))
      (sw_entries es fs rho fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem sw_params {A B : List TypeBinding} : ∀ (ps qs : List Param) (rho : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ rho u, Sw (pair_type A B rho t u) (pair_type B A (swapAll rho) u t)) →
    Sw (pair_params A B rho ps qs) (pair_params B A (swapAll rho) qs ps)
  | [], [], _, _ => by simp only [pair_params]; exact Sw.nil
  | [], .Param _ _ :: _, _, _ => by simp only [pair_params]; exact Sw.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Sw.none
  | .Param x t :: ps, .Param y u :: qs, rho, h => by
    simp only [pair_params]
    exact Sw.join (h x t List.mem_cons_self rho u)
      (sw_params ps qs (.IdPair x y :: rho) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

set_option hygiene false in
/-- One step of `sw_all`: the subterms are smaller than `s`. -/
macro "sw_auto" : tactic => `(tactic| repeat' (first
  | exact Sw.none
  | exact Sw.nil
  | exact Sw.pairs_if _ _
  | exact Sw.var _ _ _
  | exact ih.1 _ (by omega) _ _
  | exact ih.2 _ (by omega) _ _
  | exact ih.1 _ (by omega) (_ :: _) _
  | (rw [← swap_bind]; exact ih.1 _ (by omega) _ _)
  | (rw [← swap_bind]; exact ih.2 _ (by omega) _ _)
  | (rw [← swap_seq]; exact ih.2 _ (by omega) _ _)
  | exact sw_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact sw_types _ _ _ fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact sw_params _ _ _ fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact sw_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩
  | apply Sw.join))

theorem Sw.of_nil {o o' : Option (List IdPair)} (h : ∀ p, o = some p → o' = some []) : Sw o o' :=
  fun p hp => ⟨[], h p hp, by simp⟩

theorem sw_nil {p' : List IdPair}
    (h : ∀ x y, IdPair.IdPair x y ∈ p' → IdPair.IdPair y x ∈ ([] : List IdPair)) : p' = [] := by
  cases p' with
  | nil => rfl
  | cons q _ =>
    obtain ⟨x, y⟩ := q
    cases h x y List.mem_cons_self

set_option maxHeartbeats 8000000 in
theorem sw_all : ∀ N : Nat, ∀ A B : List TypeBinding, sizeOf A + sizeOf B < N → ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho f,
      Sw (pair_expr A B rho e f) (pair_expr B A (swapAll rho) f e)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho u,
      Sw (pair_type A B rho t u) (pair_type B A (swapAll rho) u t)) := by
  intro N
  induction N with
  | zero => intro A B h; omega
  | succ N ihN =>
  intro A B hN s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs rho f
      cases e <;> (try simp at hs) <;> cases f <;> simp only [pair_expr] <;> sw_auto
    · intro t hs rho u
      by_cases bt : bound A t = true
      · obtain ⟨x, rfl⟩ := bound_tp bt
        obtain ⟨a, t1, A', hA⟩ := lookup_bound bt
        have sA := lookup_type_size hA
        refine Sw.of_nil fun p h => ?_
        by_cases bu : bound B u = true
        · obtain ⟨y, rfl⟩ := bound_tp bu
          obtain ⟨b, u1, B', hB⟩ := lookup_bound bu
          have sB := lookup_type_size hB
          rw [pair_type_bound _ hA hB] at h
          obtain ⟨q, hq⟩ := forget_some' h
          obtain ⟨q', hq', -⟩ := (ihN A' B' (by omega) (sizeOf t1 + 1)).2 t1 (by omega) [] u1 q hq
          simp only [swapAll, List.map_nil] at hq'
          rw [pair_type_bound _ hB hA, hq']; rfl
        · have bu' := bound_false_of_lookup bu
          rw [pair_type_ul _ hA bu'] at h
          obtain ⟨hq, -⟩ := closed_some h
          obtain ⟨q', hq', hsub⟩ := (ihN A' B (by omega) (sizeOf t1 + 1)).2 t1 (by omega) [] u [] hq
          rw [sw_nil hsub] at hq'
          simp only [swapAll, List.map_nil] at hq'
          rw [pair_type_ur _ bu' hA, hq']; rfl
      have bt' := bound_false_of_lookup bt
      by_cases bu : bound B u = true
      · obtain ⟨y, rfl⟩ := bound_tp bu
        obtain ⟨b, u1, B', hB⟩ := lookup_bound bu
        have sB := lookup_type_size hB
        refine Sw.of_nil fun p h => ?_
        rw [pair_type_ur _ bt' hB] at h
        obtain ⟨hq, -⟩ := closed_some h
        obtain ⟨q', hq', hsub⟩ := (ihN A B' (by omega) (sizeOf t + 1)).2 t (by omega) [] u1 [] hq
        rw [sw_nil hsub] at hq'
        simp only [swapAll, List.map_nil] at hq'
        rw [pair_type_ul _ hB bt', hq']; rfl
      have bu' := bound_false_of_lookup bu
      rw [pair_type_unfold, pair_type_unfold, bt', bu']
      simp only [Bool.false_eq_true, ite_false]
      cases t <;> (try simp at hs) <;> cases u <;> simp only [pair_shape] <;> sw_auto

/-- Matches reverse: where `e` matches `f`, `f` matches `e` under the reversed binders, with the
reversed pairs. -/
theorem sw_expr {A B : List TypeBinding} (rho : List IdPair) (e f : Expr) :
    Sw (pair_expr A B rho e f) (pair_expr B A (swapAll rho) f e) :=
  (sw_all _ A B (Nat.lt_succ_self _) _).1 e (Nat.lt_succ_self _) rho f

end Inox.PairTrans
