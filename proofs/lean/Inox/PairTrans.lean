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

theorem Tr.join_params {r1 r2 r3 : List IdPair} {ps qs ws : List Param}
    {m1 m2 m3 : Option (List IdPair)}
    (ha : Tr (pair_params r1 ps qs) (pair_params r2 qs ws) (pair_params r3 ps ws))
    (hb : ps.length = qs.length → qs.length = ws.length → Tr m1 m2 m3) :
    Tr (join_pairs (pair_params r1 ps qs) m1) (join_pairs (pair_params r2 qs ws) m2)
      (join_pairs (pair_params r3 ps ws) m3) := by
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
      rw [dif_pos rfl] at h1
      rw [dif_pos rfl]
      by_cases hy : y = b
      · subst hy
        rw [dif_pos rfl] at h2
        by_cases hz : z = c
        · subst hz
          exact ⟨[], by simp [Semantics.pairs_if], by simp⟩
        · simp [Semantics.pairs_if, hz] at h2
      · simp [Semantics.pairs_if, hy] at h1
    · rw [dif_neg hx] at h1
      rw [dif_neg hx]
      by_cases hy : y = b
      · subst hy
        rw [dif_pos rfl] at h1
        cases h1
      · rw [dif_neg hy] at h1 h2
        by_cases hz : z = c
        · subst hz
          rw [dif_pos rfl] at h2
          cases h2
        · rw [dif_neg hz] at h2
          rw [dif_neg hz]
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

theorem tr_exprs : ∀ (es fs gs : List Expr) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ e ∈ es, ∀ r1 r2 r3 f g, Comp r1 r2 r3 →
      Tr (pair_expr r1 e f) (pair_expr r2 f g) (pair_expr r3 e g)) →
    Tr (pair_exprs r1 es fs) (pair_exprs r2 fs gs) (pair_exprs r3 es gs)
  | [], [], [], _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.nil
  | [], [], _ :: _, _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_m
  | [], _ :: _, _, _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_l
  | _ :: _, [], _, _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_l
  | _ :: _, _ :: _, [], _, _, _, _, _ => by simp only [pair_exprs]; exact Tr.none_m
  | e :: es, f :: fs, g :: gs, _, _, _, hc, h => by
    simp only [pair_exprs]
    exact Tr.join (h e List.mem_cons_self _ _ _ f g hc)
      (tr_exprs es fs gs hc fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem tr_types : ∀ (ts us ws : List Ty) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ t ∈ ts, ∀ r1 r2 r3 u w, Comp r1 r2 r3 →
      Tr (pair_type r1 t u) (pair_type r2 u w) (pair_type r3 t w)) →
    Tr (pair_types r1 ts us) (pair_types r2 us ws) (pair_types r3 ts ws)
  | [], [], [], _, _, _, _, _ => by simp only [pair_types]; exact Tr.nil
  | [], [], _ :: _, _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_m
  | [], _ :: _, _, _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_l
  | _ :: _, [], _, _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_l
  | _ :: _, _ :: _, [], _, _, _, _, _ => by simp only [pair_types]; exact Tr.none_m
  | t :: ts, u :: us, w :: ws, _, _, _, hc, h => by
    simp only [pair_types]
    exact Tr.join (h t List.mem_cons_self _ _ _ u w hc)
      (tr_types ts us ws hc fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem tr_entries : ∀ (es fs gs : List ExprPair) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ r1 r2 r3 f g, Comp r1 r2 r3 → Tr (pair_expr r1 a f) (pair_expr r2 f g) (pair_expr r3 a g)) ∧
      (∀ r1 r2 r3 f g, Comp r1 r2 r3 → Tr (pair_expr r1 b f) (pair_expr r2 f g) (pair_expr r3 b g))) →
    Tr (pair_entries r1 es fs) (pair_entries r2 fs gs) (pair_entries r3 es gs)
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

theorem tr_params : ∀ (ps qs ws : List Param) {r1 r2 r3 : List IdPair}, Comp r1 r2 r3 →
    (∀ x t, Param.Param x t ∈ ps → ∀ r1 r2 r3 u w, Comp r1 r2 r3 →
      Tr (pair_type r1 t u) (pair_type r2 u w) (pair_type r3 t w)) →
    Tr (pair_params r1 ps qs) (pair_params r2 qs ws) (pair_params r3 ps ws)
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
theorem tr_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ r1 r2 r3 f g, Comp r1 r2 r3 →
      Tr (pair_expr r1 e f) (pair_expr r2 f g) (pair_expr r3 e g)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ r1 r2 r3 u w, Comp r1 r2 r3 →
      Tr (pair_type r1 t u) (pair_type r2 u w) (pair_type r3 t w)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs r1 r2 r3 f g hc
      cases e <;> (try simp at hs) <;> cases f <;>
        (try (simp only [pair_expr]; exact Tr.none_l)) <;> cases g <;>
        (try (simp only [pair_expr]; exact Tr.none_m)) <;> simp only [pair_expr] <;> tr_auto
    · intro t hs r1 r2 r3 u w hc
      cases t <;> (try simp at hs) <;> cases u <;>
        (try (simp only [pair_type]; exact Tr.none_l)) <;> cases w <;>
        (try (simp only [pair_type]; exact Tr.none_m)) <;> simp only [pair_type] <;> tr_auto

/-- Matches compose: where `e` matches `f` and `f` matches `g` under binders that compose, `e`
matches `g`, each of its pairs composing one of each. -/
theorem tr_expr {r1 r2 r3 : List IdPair} (hc : Comp r1 r2 r3) (e f g : Expr) :
    Tr (pair_expr r1 e f) (pair_expr r2 f g) (pair_expr r3 e g) :=
  (tr_all _).1 e (Nat.lt_succ_self _) r1 r2 r3 f g hc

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
      rw [dif_pos rfl] at h
      by_cases hy : y = b
      · subst hy
        rw [dif_pos rfl]
        exact ⟨[], by simp [Semantics.pairs_if], by simp⟩
      · simp [Semantics.pairs_if, hy] at h
    · rw [dif_neg hx] at h
      by_cases hy : y = b
      · subst hy
        rw [dif_pos rfl] at h
        cases h
      · rw [dif_neg hy] at h
        rw [dif_neg hy, dif_neg hx]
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

theorem sw_exprs : ∀ (es fs : List Expr) (rho : List IdPair),
    (∀ e ∈ es, ∀ rho f, Sw (pair_expr rho e f) (pair_expr (swapAll rho) f e)) →
    Sw (pair_exprs rho es fs) (pair_exprs (swapAll rho) fs es)
  | [], [], _, _ => by simp only [pair_exprs]; exact Sw.nil
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Sw.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Sw.none
  | e :: es, f :: fs, rho, h => by
    simp only [pair_exprs]
    exact Sw.join (h e List.mem_cons_self rho f)
      (sw_exprs es fs rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem sw_types : ∀ (ts us : List Ty) (rho : List IdPair),
    (∀ t ∈ ts, ∀ rho u, Sw (pair_type rho t u) (pair_type (swapAll rho) u t)) →
    Sw (pair_types rho ts us) (pair_types (swapAll rho) us ts)
  | [], [], _, _ => by simp only [pair_types]; exact Sw.nil
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Sw.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Sw.none
  | t :: ts, u :: us, rho, h => by
    simp only [pair_types]
    exact Sw.join (h t List.mem_cons_self rho u)
      (sw_types ts us rho fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem sw_entries : ∀ (es fs : List ExprPair) (rho : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho f, Sw (pair_expr rho a f) (pair_expr (swapAll rho) f a)) ∧
      (∀ rho f, Sw (pair_expr rho b f) (pair_expr (swapAll rho) f b))) →
    Sw (pair_entries rho es fs) (pair_entries (swapAll rho) fs es)
  | [], [], _, _ => by simp only [pair_entries]; exact Sw.nil
  | [], .ExprPair _ _ :: _, _, _ => by simp only [pair_entries]; exact Sw.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Sw.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, rho, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Sw.join (Sw.join (h1.1 rho c) (h1.2 rho d))
      (sw_entries es fs rho fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem sw_params : ∀ (ps qs : List Param) (rho : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ rho u, Sw (pair_type rho t u) (pair_type (swapAll rho) u t)) →
    Sw (pair_params rho ps qs) (pair_params (swapAll rho) qs ps)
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

set_option maxHeartbeats 8000000 in
theorem sw_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho f, Sw (pair_expr rho e f) (pair_expr (swapAll rho) f e)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho u, Sw (pair_type rho t u) (pair_type (swapAll rho) u t)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs rho f
      cases e <;> (try simp at hs) <;> cases f <;> simp only [pair_expr] <;> sw_auto
    · intro t hs rho u
      cases t <;> (try simp at hs) <;> cases u <;> simp only [pair_type] <;> sw_auto

/-- Matches reverse: where `e` matches `f`, `f` matches `e` under the reversed binders, with the
reversed pairs. -/
theorem sw_expr (rho : List IdPair) (e f : Expr) :
    Sw (pair_expr rho e f) (pair_expr (swapAll rho) f e) :=
  (sw_all _).1 e (Nat.lt_succ_self _) rho f

end Inox.PairTrans
