/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.PairTy
public import Inox.StuckEq
import all Inox.Semantics

@[expose] public section


/-!
# Sets and maps of functions

The sets and maps of the input whose elements, keys and values may hold functions have encodings where
these do. Whether the elements of a set are distinct says nothing of those that hold functions
(`distinct_values`), and `Equals` gives the others the same answers in both programs, at every kind
(`distinct_rel`). So sets and maps are typed where their elements are (`set_rel_typed`, `map_rel_typed`), have encodings
where these do (`set_fwdBelow`, `map_fwdBelow`), and are the same where these are (`set_sameBelow`,
`map_sameBelow`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-! ## What the typing of a set or map needs -/

section Needs
variable (hT : O.Answered) {Q : Program} {env : Env}
include hT

theorem needs_all_have {A : Ty} {x : Value} : ∀ {xs : List Value}, x ∈ xs →
    NeedsAll O (.all_have_type Q env xs A) (.has_type Q env x A)
  | y :: xs, h => by
    have hd : Needs O (.all_have_type Q env (y :: xs) A) (.has_type Q env y A) := .of_rhs hT fun qa' h => by
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      exact h.1
    have tl : Needs O (.all_have_type Q env (y :: xs) A) (.all_have_type Q env xs A) := .of_rhs hT fun qa' h => by
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      exact h.2
    rcases List.mem_cons.1 h with rfl | h
    · exact .one hd
    · exact .head tl (needs_all_have h)

/-- The typing of a set needs that of its elements. -/
theorem needs_set {A b : Ty} {xs : List Value} {x : Value} (h : x ∈ xs) :
    NeedsAll O (.has_type Q env (.SetV b xs) (.SetType A)) (.has_type Q env x A) :=
  .head (.of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact h.2.1) (needs_all_have hT h)

theorem needs_entries {A B : Ty} {k w : Value} : ∀ {xs : List MapEntry}, .MapEntry k w ∈ xs →
    NeedsAll O (.map_has_type Q env xs A B) (.has_type Q env k A) ∧
      NeedsAll O (.map_has_type Q env xs A B) (.has_type Q env w B)
  | .MapEntry a b :: xs, h => by
    have hk : Needs O (.map_has_type Q env (.MapEntry a b :: xs) A B) (.has_type Q env a A) :=
      .of_rhs hT fun qa' h => by
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        exact h.1.1
    have hw : Needs O (.map_has_type Q env (.MapEntry a b :: xs) A B) (.has_type Q env b B) :=
      .of_rhs hT fun qa' h => by
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        exact h.1.2
    have tl : Needs O (.map_has_type Q env (.MapEntry a b :: xs) A B) (.map_has_type Q env xs A B) :=
      .of_rhs hT fun qa' h => by
        simp only [Oracle.rhsWith, Bool.and_eq_true] at h
        exact h.2
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨.one hk, .one hw⟩
    · exact ⟨.head tl (needs_entries h).1, .head tl (needs_entries h).2⟩

/-- The typing of a map needs that of its default. -/
theorem needs_default {A B b c : Ty} {xs : List MapEntry} {d : Value} :
    Needs O (.has_type Q env (.MapV b c xs d) (.MapType A B)) (.has_type Q env d B) :=
  .of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    simp only [h]

/-- The typing of a map needs that of its entries. -/
theorem needs_map {A B b c : Ty} {xs : List MapEntry} {d k w : Value} (h : .MapEntry k w ∈ xs) :
    NeedsAll O (.has_type Q env (.MapV b c xs d) (.MapType A B)) (.has_type Q env k A) ∧
      NeedsAll O (.has_type Q env (.MapV b c xs d) (.MapType A B)) (.has_type Q env w B) := by
  have hd : Needs O (.has_type Q env (.MapV b c xs d) (.MapType A B)) (.map_has_type Q env xs A B) :=
    .of_rhs hT fun qa' h => by
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      simp only [h]
  exact ⟨.head hd (needs_entries hT h).1, .head hd (needs_entries hT h).2⟩

end Needs

/-! ## Elements of sets and maps that type check -/

section Admissible
variable {L : List LambdaEntry} {gt : List Inst}

theorem all_check_at {A : Ty} {x : Value} : ∀ {xs ys : List Value}, equiv_values xs ys = true →
    all_check O P gt L A ys = true → x ∈ xs → ∃ y, equiv_value x y = true ∧ value_checks O P gt L A y = true
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], hE, _, _ => by simp at hE
  | a :: xs, b :: ys, hE, h, hx => by
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at hE
    rw [all_check, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, hE.1, h.1⟩
    · exact all_check_at hE.2 h.2 hx

theorem map_check_at {A B : Ty} {k w : Value} : ∀ {xs ys : List MapEntry}, equiv_map xs ys = true →
    map_check O P gt L A B ys = true → .MapEntry k w ∈ xs →
      (∃ y, equiv_value k y = true ∧ value_checks O P gt L A y = true) ∧
        ∃ y, equiv_value w y = true ∧ value_checks O P gt L B y = true
  | [], _, _, _, hx => by cases hx
  | _ :: _, [], hE, _, _ => by simp at hE
  | .MapEntry c d :: ys, .MapEntry c' d' :: zs, hE, h, hx => by
    simp only [equiv_map, Bool.and_eq_true] at hE
    rw [map_check, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with e | hx
    · cases e
      exact ⟨⟨c', hE.1.1, h.1.1⟩, d', hE.1.2, h.1.2⟩
    · exact map_check_at hE.2 h.2 hx

open Classical in
theorem admissible_set {A t : Ty} {xs : List Value}
    (h : admissible O P L (.SetType A) (.SetV t xs) = true) : ∀ x ∈ xs, admissible O P L A x = true := by
  unfold admissible at h ⊢
  obtain ⟨w, gt, h⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, hi, h⟩ := h
  obtain ⟨u, ys, rfl, -, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [erase, value_checks, Bool.and_eq_true] at h
  intro x hx
  obtain ⟨y, h1, h2⟩ := all_check_at hE h.2 hx
  exact decide_eq_true ⟨y, gt, by simp [h1, hi, h2]⟩

open Classical in
theorem admissible_map {A B t u : Ty} {xs : List MapEntry} {d : Value}
    (h : admissible O P L (.MapType A B) (.MapV t u xs d) = true) : admissible O P L B d = true ∧
      ∀ k w, .MapEntry k w ∈ xs → admissible O P L A k = true ∧ admissible O P L B w = true := by
  unfold admissible at h ⊢
  obtain ⟨w, gt, h⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hw, hi, h⟩ := h
  obtain ⟨k2, t2, ys, e, rfl, -, -, hE, hd⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  simp only [erase, value_checks, Bool.and_eq_true] at h
  refine ⟨decide_eq_true ⟨e, gt, by simp [hd, hi, h.2.2]⟩, fun k w hm => ?_⟩
  obtain ⟨⟨y, h1, h2⟩, z, h3, h4⟩ := map_check_at hE h.2.1 hm
  exact ⟨decide_eq_true ⟨y, gt, by simp [h1, hi, h2]⟩, decide_eq_true ⟨z, gt, by simp [h3, hi, h4]⟩⟩

end Admissible

/-! ## Typing -/

/-- Whether values are distinct is the same for their encodings, whatever they hold. -/
theorem distinct_rel (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {k : Kind} {xs xs' : List Value}
    (h : Each (Rel O P N R E T0 S k) xs xs') :
    (∃ fuel, distinct_values O Ps fuel xs = .Ok true) ↔ ∃ fuel, distinct_values O P fuel xs' = .Ok true := by
  constructor
  · rintro ⟨fuel, hf⟩
    obtain ⟨m, _, hm⟩ := distinct_up hB.sound (rel_value_eq hB) (rel_closure hB k) h hf
    exact ⟨m, hm m (Int.le_refl _)⟩
  · rintro ⟨fuel, hf⟩
    obtain ⟨m, _, hm⟩ := distinct_up hB.sound (rel_value_eq_ev hB.eqs)
      (fun v' v h => (rel_closure hB k v v' h).symm) h.symm hf
    exact ⟨m, hm m (Int.le_refl _)⟩

/-- A set that relates to one of a type is of the encoded type where its elements are. -/
theorem set_rel_typed (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A : Ty} {k : Kind}
    {vars vars' : List Binding} {v v' : Value} (hr : Rel O P N R E T0 S (.set k) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.SetType A) = true)
    (h : ∀ b xs b' xs', v = .SetV b xs → v' = .SetV b' xs' → ∀ x ∈ xs, ∀ x' ∈ xs', Rel O P N R E T0 S k x x' →
      O.has_type Ps (.Env [] vars) x A = true → O.has_type P (.Env [] vars') x' (encTy N A) = true) :
    O.has_type P (.Env [] vars') v' (encTy N (.SetType A)) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  obtain ⟨t, t', xs, xs', rfl, rfl, hx, ht⟩ := rel_set_inv hr
  obtain ⟨_, _, e, hb, ha, hd⟩ := (set_typed_iff hO hT).1 hv
  cases e
  simp only [env_types, res] at hb
  simp only [encTy]
  refine (set_typed_iff hO hT).2 ⟨_, _, rfl, ?_, fun x' hx' => ?_, (distinct_rel hB hx).1 hd⟩
  · simp only [env_types, res]
    rw [ht.1, hb, erase_enc]
  · obtain ⟨x, hx1, hr⟩ := hx.symm.left' x' hx'
    exact h _ _ _ _ rfl rfl x hx1 x' hx' hr (ha x hx1)

/-- A map that relates to one of a type is of the encoded type where its keys and values are. -/
theorem map_rel_typed (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A B : Ty} {kk kv : Kind}
    {vars vars' : List Binding} {v v' : Value} (hr : Rel O P N R E T0 S (.map kk kv) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.MapType A B) = true)
    (h : ∀ b c xs d b' c' xs' d', v = .MapV b c xs d → v' = .MapV b' c' xs' d' →
      (Rel O P N R E T0 S kv d d' → O.has_type Ps (.Env [] vars) d B = true →
        O.has_type P (.Env [] vars') d' (encTy N B) = true) ∧
      ∀ k w k' w', .MapEntry k w ∈ xs → .MapEntry k' w' ∈ xs' → Rel O P N R E T0 S kk k k' →
        Rel O P N R E T0 S kv w w' → O.has_type Ps (.Env [] vars) k A = true →
        O.has_type Ps (.Env [] vars) w B = true → O.has_type P (.Env [] vars') k' (encTy N A) = true ∧
          O.has_type P (.Env [] vars') w' (encTy N B) = true) :
    O.has_type P (.Env [] vars') v' (encTy N (.MapType A B)) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  obtain ⟨kt, kt', vt, vt', xs, xs', d, d', rfl, rfl, hx, hd, ht, ht'⟩ := rel_map_inv hr
  obtain ⟨_, _, _, _, e, hb, hb', hdt, ha, hn⟩ := (map_typed_iff hO hT).1 hv
  cases e
  simp only [env_types, res] at hb hb'
  simp only [encTy]
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ _ _ _ rfl rfl
  refine (map_typed_iff hO hT).2 ⟨_, _, _, _, rfl, ?_, ?_, h1 hd hdt, fun k' w' hm => ?_,
    (distinct_rel hB hx.keys).1 hn⟩
  · simp only [env_types, res]; rw [ht.1, hb, erase_enc]
  · simp only [env_types, res]; rw [ht'.1, hb', erase_enc]
  · obtain ⟨⟨k, w⟩, hm1, hr⟩ := hx.symm.left' _ hm
    have h := ha k w hm1
    exact h2 k w k' w' hm1 hm hr.1 hr.2 h.1 h.2

/-! ## Encodings -/

/-- Lists of values with encodings have encodings, up to equivalence. -/
theorem each_fwd {t t' : Ty} {k : Kind} {n : Nat} (h : FwdBelow O Ps P N R E T0 S t t' k n) :
    ∀ {xs : List Value}, (∀ x ∈ xs, sizeOf x < n ∧ O.has_type Ps (.Env [] []) x t = true) →
      ∃ ws xs', equiv_values xs ws = true ∧ Each (Rel O P N R E T0 S k) ws xs' ∧
        ∀ x' ∈ xs', O.has_type P (.Env [] []) x' t' = true
  | [], _ => ⟨[], [], by simp, .nil, fun _ h => by cases h⟩
  | x :: xs, hx => by
    obtain ⟨hs, ht⟩ := hx x List.mem_cons_self
    obtain ⟨w, x', q, h1, r⟩ := h x hs ht
    obtain ⟨ws, xs', q2, r2, h2⟩ := each_fwd h fun y hy => hx y (List.mem_cons_of_mem _ hy)
    exact ⟨w :: ws, x' :: xs', by simp [q, q2], .cons r r2, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h2 y hy⟩

theorem entries_fwd {A A' B B' : Ty} {kk kv : Kind} {n : Nat} (hA : FwdBelow O Ps P N R E T0 S A A' kk n)
    (hV : FwdBelow O Ps P N R E T0 S B B' kv n) :
    ∀ {xs : List MapEntry}, (∀ k w, .MapEntry k w ∈ xs → (sizeOf k < n ∧ sizeOf w < n) ∧
        O.has_type Ps (.Env [] []) k A = true ∧ O.has_type Ps (.Env [] []) w B = true) →
      ∃ ws xs', equiv_map xs ws = true ∧
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) ws xs' ∧
        ∀ k w, .MapEntry k w ∈ xs' → O.has_type P (.Env [] []) k A' = true ∧
          O.has_type P (.Env [] []) w B' = true
  | [], _ => ⟨[], [], by simp, .nil, fun _ _ h => by cases h⟩
  | .MapEntry a b :: xs, hx => by
    obtain ⟨hs, ha, hb⟩ := hx a b List.mem_cons_self
    obtain ⟨a1, a', q1, h1, r1⟩ := hA a hs.1 ha
    obtain ⟨b1, b', q2, h2, r2⟩ := hV b hs.2 hb
    obtain ⟨ws, xs', q3, r3, h3⟩ := entries_fwd hA hV fun k w hm => hx k w (List.mem_cons_of_mem _ hm)
    exact ⟨.MapEntry a1 b1 :: ws, .MapEntry a' b' :: xs', by simp [q1, q2, q3], .cons ⟨r1, r2⟩ r3,
      fun k w hy => by
        rcases List.mem_cons.1 hy with e | hy
        · cases e; exact ⟨h1, h2⟩
        · exact h3 k w hy⟩

/-- Sets have encodings where their elements do. -/
theorem set_fwdBelow (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A : Ty} {k : Kind} {n : Nat}
    (he : erase A = A) (hn : noBag N A = true) (h : FwdBelow O Ps P N R E T0 S A (encTy N A) k n) :
    FwdBelow O Ps P N R E T0 S (.SetType A) (encTy N (.SetType A)) (.set k) (n + 1) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  intro v hs hv
  obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_typed_iff hO hT).1 hv
  obtain ⟨ws, xs', q, hr, hx'⟩ := each_fwd h fun x hm => ⟨by have := set_size b hm; omega, hx x hm⟩
  simp only [env_types, res] at hb
  obtain ⟨b', eb, ht⟩ := tyEnc_right (N := N) b (by rw [hb, he]; exact hn)
  have q' : equiv_value (.SetV b xs) (.SetV b ws) = true := Inox.Equivalent.ev_set q
  have r := rel_set hr ht
  refine ⟨_, _, q', set_rel_typed hB r (by rw [← has_type_ev hT q']; exact hv) ?_, r⟩
  rintro _ _ _ _ e1 e2 x - x' hm - -
  cases e2
  exact hx' x' hm

/-- Maps have encodings where their keys and values do. -/
theorem map_fwdBelow (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {A B : Ty} {kk kv : Kind} {n : Nat}
    (he : erase A = A) (he' : erase B = B) (hn : noBag N A = true) (hn' : noBag N B = true)
    (hkk : S.keyTy (fun i T => T = T0 i) kk A)
    (hA : FwdBelow O Ps P N R E T0 S A (encTy N A) kk n) (hV : FwdBelow O Ps P N R E T0 S B (encTy N B) kv n) :
    FwdBelow O Ps P N R E T0 S (.MapType A B) (encTy N (.MapType A B)) (.map kk kv) (n + 1) := by
  have hO := hB.sound
  have hT := hB.typing
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  intro v hs hv
  obtain ⟨b, c, xs, d, rfl, hb, hc, hd, hx, hu⟩ := (map_typed_iff hO hT).1 hv
  obtain ⟨d1, d', q1, h1, r1⟩ := hV d (by have := default_size d xs b c; omega) hd
  obtain ⟨ws, xs', q, hr, hx'⟩ := entries_fwd hA hV fun k w hm =>
    ⟨by have := map_size (d := d) b c hm; omega, hx k w hm⟩
  simp only [env_types, res] at hb hc
  obtain ⟨b', eb, ht⟩ := tyEnc_right (N := N) b (by rw [hb, he]; exact hn)
  obtain ⟨c', ec, ht'⟩ := tyEnc_right (N := N) c (by rw [hc, he']; exact hn')
  have q' : equiv_value (.MapV b c xs d) (.MapV b c ws d1) = true := Inox.Equivalent.ev_map q q1
  have r := rel_map hr r1 ht ht' (by rw [hb, he]; exact hkk)
  refine ⟨_, _, q', map_rel_typed hB r (by rw [← has_type_ev hT q']; exact hv) ?_, r⟩
  rintro _ _ _ _ _ _ _ _ e1 e2
  cases e2
  exact ⟨fun _ _ => h1, fun k w k' w' _ hm _ _ _ _ => hx' k' w' hm⟩

/-! ## Sameness -/

/-- `SameTyAt`, for the values of the input below a size. -/
def SameBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (d : Int) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ a a' b b', sizeOf a < n → sizeOf b < n → Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
    SameUpAt O Ps P d a a' b b'

theorem SameTyAt.below {t : Ty} {k : Kind} {d : Int} (h : SameTyAt O Ps P N R E T0 S d t k) (n : Nat) :
    SameBelow O Ps P N R E T0 S d t k n := fun a a' b b' _ _ => h a a' b b'

theorem SameBelow.all {t : Ty} {k : Kind} {d : Int} (h : ∀ n, SameBelow O Ps P N R E T0 S d t k n) :
    SameTyAt O Ps P N R E T0 S d t k := fun a a' b b' =>
  h (sizeOf a + sizeOf b + 1) a a' b b' (by omega) (by omega)

/-- Sets are the same at a depth where their elements are. -/
theorem set_sameBelow (hO : O.Sound) (hT : O.Answered) {A : Ty} {k : Kind} {d : Int} (hd : 0 < d) {n : Nat}
    (h : SameBelow O Ps P N R E T0 S d A k n) :
    SameBelow O Ps P N R E T0 S d (.SetType A) (.set k) (n + 1) := by
  intro a a' b b' hs hs' ha hb ta tb qa hqa
  obtain ⟨t, t', xs, xs', rfl, rfl, hx, -⟩ := rel_set_inv ha
  obtain ⟨u, u', ys, ys', rfl, rfl, hy, -⟩ := rel_set_inv hb
  obtain ⟨_, _, e, -, hx1, -⟩ := (set_typed_iff hO hT).1 ta
  cases e
  obtain ⟨_, _, e, -, hy1, -⟩ := (set_typed_iff hO hT).1 tb
  cases e
  have sx : ∀ x ∈ xs, sizeOf x < n := fun x hm => by have := set_size t hm; omega
  have sy : ∀ y ∈ ys, sizeOf y < n := fun y hm => by have := set_size u hm; omega
  rw [same_upto_set hd, same_upto_set hd,
    subset_transport hx hy fun x x' y y' mx my r1 r2 =>
      h x x' y y' (sx x mx) (sy y my) r1 r2 (hx1 x mx) (hy1 y my) qa hqa,
    subset_transport hy hx fun y y' x x' my mx r1 r2 =>
      h y y' x x' (sy y my) (sx x mx) r1 r2 (hy1 y my) (hx1 x mx) qa hqa]

/-- Maps are the same at a depth where their keys and values are. -/
theorem map_sameBelow (hB : EqBase O Ps P N R E T0 S eq b1 b2) (hT : O.Answered) {A B : Ty} {kk kv : Kind} {d : Int} (hd : 0 < d) {n : Nat}
    (hA : SameBelow O Ps P N R E T0 S d A kk n) (hV : SameBelow O Ps P N R E T0 S d B kv n) :
    SameBelow O Ps P N R E T0 S d (.MapType A B) (.map kk kv) (n + 1) := by
  have hO := hB.sound
  intro a a' b b' hs hs' ha hb ta tb qa hqa
  obtain ⟨t1, t1', t2, t2', xs, xs', d0, d0', rfl, rfl, hx, hd0, ht1, -⟩ := rel_map_inv ha
  obtain ⟨u1, u1', u2, u2', ys, ys', e0, e0', rfl, rfl, hy, he0, -, -⟩ := rel_map_inv hb
  obtain ⟨_, _, _, _, e, -, -, td, hx1, -⟩ := (map_typed_iff hO hT).1 ta
  cases e
  obtain ⟨_, _, _, _, e, -, -, te, hy1, -⟩ := (map_typed_iff hO hT).1 tb
  cases e
  let Kp : Value → Prop := fun x => sizeOf x < n ∧ O.has_type Ps (.Env [] []) x A = true
  let Vp : Value → Prop := fun x => sizeOf x < n ∧ O.has_type Ps (.Env [] []) x B = true
  have hK : ∀ a a' b b', Kp a → Kp b → Rel O P N R E T0 S kk a a' → Rel O P N R E T0 S kk b b' →
      same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b' :=
    fun a a' b b' h1 h2 r1 r2 => hA a a' b b' h1.1 h2.1 r1 r2 h1.2 h2.2 qa hqa
  have hW : ∀ a a' b b', Vp a → Vp b → Rel O P N R E T0 S kv a a' → Rel O P N R E T0 S kv b b' →
      same_upto_with O O.answer Ps d a b = same_upto_with O qa P d a' b' :=
    fun a a' b b' h1 h2 r1 r2 => hV a a' b b' h1.1 h2.1 r1 r2 h1.2 h2.2 qa hqa
  have ex : EntriesOf Kp Vp xs := fun k w hm => by
    have := map_size (d := d0) t1 t2 hm
    exact ⟨⟨by omega, (hx1 k w hm).1⟩, by omega, (hx1 k w hm).2⟩
  have ey : EntriesOf Kp Vp ys := fun k w hm => by
    have := map_size (d := e0) u1 u2 hm
    exact ⟨⟨by omega, (hy1 k w hm).1⟩, by omega, (hy1 k w hm).2⟩
  have kd : Vp d0 := ⟨by have := default_size d0 xs t1 t2; omega, td⟩
  have ke : Vp e0 := ⟨by have := default_size e0 ys u1 u2; omega, te⟩
  rw [same_upto_map hd, same_upto_map hd, rel_covers hB ht1 hx hy, hW _ _ _ _ kd ke hd0 he0,
    entries_transport hK hW ke he0 hy ey .nil (fun _ _ h => by cases h) hx ex,
    entries_transport hK hW kd hd0 hx ex .nil (fun _ _ h => by cases h) hy ey]

end Inox.Encoded
