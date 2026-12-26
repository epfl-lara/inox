/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BehFund
public import Inox.Joined.BehOracle
import all Inox.Semantics

@[expose] public section


/-!
# Values that evaluation can't tell apart

`VR H` relates the values that differ only in the types that they hold and in the propositions among
them: data of the same shape with related parts, and closures of the same body, which satisfies `H`,
in related environments. The comparisons of two sound oracles give related values the same results
(`vr_value_eq`, for the custom equalities whose calls do), and the operations of the evaluator on
sets, bags and maps give related collections related results.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Joined
open Inox.Equivalent (RR scalar)

/-- Lists of values related position by position. -/
inductive RVs (R : Value → Value → Prop) : List Value → List Value → Prop where
  | nil : RVs R [] []
  | cons {a b : Value} {as bs : List Value} (h : R a b) (t : RVs R as bs) : RVs R (a :: as) (b :: bs)

/-- Entries of bags of related values and the same counts, position by position. -/
inductive RBs (R : Value → Value → Prop) : List BagEntry → List BagEntry → Prop where
  | nil : RBs R [] []
  | cons {a b : Value} {k : Int} {as bs : List BagEntry} (h : R a b) (t : RBs R as bs) :
      RBs R (.BagEntry a k :: as) (.BagEntry b k :: bs)

/-- Entries of maps of related keys and related values, position by position. -/
inductive RMs (R : Value → Value → Prop) : List MapEntry → List MapEntry → Prop where
  | nil : RMs R [] []
  | cons {a b c d : Value} {as bs : List MapEntry} (h : R a b) (hv : R c d) (t : RMs R as bs) :
      RMs R (.MapEntry a c :: as) (.MapEntry b d :: bs)

/-- Bindings of the same names to related values. -/
inductive REnv (R : Value → Value → Prop) : List Binding → List Binding → Prop where
  | nil : REnv R [] []
  | cons {x : Id} {a b : Value} {as bs : List Binding} (h : R a b) (t : REnv R as bs) :
      REnv R (.Binding x a :: as) (.Binding x b :: bs)

/-- The values differ only in types, and their closures have bodies of `H`. -/
inductive VR (H : Expr → Prop) : Value → Value → Prop where
  | scalar {v : Value} : scalar v = true → VR H v v
  | tup {xs ys : List Value} : RVs (VR H) xs ys → VR H (.TupleV xs) (.TupleV ys)
  | set {t u : Ty} {xs ys : List Value} : RVs (VR H) xs ys → VR H (.SetV t xs) (.SetV u ys)
  | bag {t u : Ty} {xs ys : List BagEntry} : RBs (VR H) xs ys → VR H (.BagV t xs) (.BagV u ys)
  | map {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value} : RMs (VR H) xs ys →
      VR H d e → erase k = erase k' → VR H (.MapV k t xs d) (.MapV k' t' ys e)
  | adt {c : Id} {tps tps' : List Ty} {xs ys : List Value} : RVs (VR H) xs ys →
      VR H (.ADTV c tps xs) (.ADTV c tps' ys)
  | clo {ps : List Param} {b : Expr} {t t' : List TypeBinding} {vs ws : List Binding} : H b →
      REnv (VR H) vs ws → VR H (.ClosureV ps b (.Env t vs)) (.ClosureV ps b (.Env t' ws))
  | prop {p : Expr} {t t' : List TypeBinding} {vs ws : List Binding} : REnv (VR H) vs ws →
      VR H (.PropV p (.Env t vs)) (.PropV p (.Env t' ws))

section
variable {H : Expr → Prop}

theorem vr_kind {v w : Value} (h : VR H v w) : vkind w = vkind v := by cases h <;> rfl

theorem vr_scalar_or {v w : Value} (h : VR H v w) :
    v = w ∨ (scalar v = false ∧ scalar w = false) := by
  cases h <;> first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩

theorem vr_tuple {xs : List Value} {w : Value} (h : VR H (.TupleV xs) w) :
    ∃ ys, w = .TupleV ys ∧ RVs (VR H) xs ys := by
  cases h with
  | scalar h => cases h
  | tup h => exact ⟨_, rfl, h⟩

theorem vr_set {t : Ty} {xs : List Value} {w : Value} (h : VR H (.SetV t xs) w) :
    ∃ u ys, w = .SetV u ys ∧ RVs (VR H) xs ys := by
  cases h with
  | scalar h => cases h
  | set h => exact ⟨_, _, rfl, h⟩

theorem vr_bag {t : Ty} {xs : List BagEntry} {w : Value} (h : VR H (.BagV t xs) w) :
    ∃ u ys, w = .BagV u ys ∧ RBs (VR H) xs ys := by
  cases h with
  | scalar h => cases h
  | bag h => exact ⟨_, _, rfl, h⟩

theorem vr_map {k t : Ty} {xs : List MapEntry} {d w : Value} (h : VR H (.MapV k t xs d) w) :
    ∃ k' t' ys e, w = .MapV k' t' ys e ∧ RMs (VR H) xs ys ∧ VR H d e ∧ erase k = erase k' := by
  cases h with
  | scalar h => cases h
  | map h h' hk => exact ⟨_, _, _, _, rfl, h, h', hk⟩

theorem vr_adt {c : Id} {tps : List Ty} {xs : List Value} {w : Value} (h : VR H (.ADTV c tps xs) w) :
    ∃ tps' ys, w = .ADTV c tps' ys ∧ RVs (VR H) xs ys := by
  cases h with
  | scalar h => cases h
  | adt h => exact ⟨_, _, rfl, h⟩

theorem vr_clo {ps : List Param} {b : Expr} {t : List TypeBinding} {vs : List Binding} {w : Value}
    (h : VR H (.ClosureV ps b (.Env t vs)) w) :
    ∃ t' ws, w = .ClosureV ps b (.Env t' ws) ∧ H b ∧ REnv (VR H) vs ws := by
  cases h with
  | scalar h => cases h
  | clo h h' => exact ⟨_, _, rfl, h, h'⟩

theorem rl_any {R : Value → Value → Prop} : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y, R x y → contains_function x = contains_function y) → RVs R xs ys →
      any_contains_function xs = any_contains_function ys
  | _, _, _, .nil => rfl
  | _, _, H, .cons h t => by
    simp only [any_contains_function]
    rw [H _ (.head _) _ h, rl_any (fun x hx => H x (.tail _ hx)) t]

theorem rl_any_bag {R : Value → Value → Prop} : ∀ {xs ys : List BagEntry},
    (∀ x n, .BagEntry x n ∈ xs → ∀ y, R x y → contains_function x = contains_function y) → RBs R xs ys →
      any_contains_function_bag xs = any_contains_function_bag ys
  | _, _, _, .nil => rfl
  | _, _, H, .cons h t => by
    simp only [any_contains_function_bag]
    rw [H _ _ (.head _) _ h, rl_any_bag (fun x n hx => H x n (.tail _ hx)) t]

theorem rl_any_map {R : Value → Value → Prop} : ∀ {xs ys : List MapEntry},
    (∀ k v, .MapEntry k v ∈ xs → (∀ y, R k y → contains_function k = contains_function y) ∧
      ∀ y, R v y → contains_function v = contains_function y) → RMs R xs ys →
      any_contains_function_map xs = any_contains_function_map ys
  | _, _, _, .nil => rfl
  | _, _, H, .cons h h' t => by
    simp only [any_contains_function_map]
    rw [(H _ _ (.head _)).1 _ h, (H _ _ (.head _)).2 _ h',
      rl_any_map (fun k v hx => H k v (.tail _ hx)) t]

theorem rl_without {R : Value → Value → Prop} : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y, R x y → contains_function x = contains_function y) → RVs R xs ys →
      RVs R (without_functions xs) (without_functions ys)
  | _, _, _, .nil => by rw [without_functions]; exact .nil
  | x :: _, y :: _, H, .cons h t => by
    have ih := rl_without (fun x hx => H x (.tail _ hx)) t
    rw [without_functions, without_functions, H _ (.head _) _ h]
    split
    · exact ih
    · exact .cons h ih

theorem vr_contains_function : ∀ (s : Nat) {v w : Value}, sizeOf v < s → VR H v w →
    contains_function v = contains_function w := by
  intro s
  induction s with
  | zero => intro v w hs; omega
  | succ s ih =>
    intro v w hs h
    cases h with
    | scalar h => rfl
    | tup h =>
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [contains_function]
      exact rl_any (fun x hx y hr => ih (by have := List.sizeOf_lt_of_mem hx; omega) hr) h
    | adt h =>
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [contains_function]
      exact rl_any (fun x hx y hr => ih (by have := List.sizeOf_lt_of_mem hx; omega) hr) h
    | set h =>
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [contains_function]
      exact rl_any (fun x hx y hr => ih (by have := List.sizeOf_lt_of_mem hx; omega) hr) h
    | bag h =>
      simp only [Value.BagV.sizeOf_spec] at hs
      simp only [contains_function]
      exact rl_any_bag (fun x n hx y hr => ih (by
        have := List.sizeOf_lt_of_mem hx; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) hr) h
    | map h hd =>
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [contains_function]
      rw [ih (by omega) hd, rl_any_map (fun k v hx => ?_) h]
      have := List.sizeOf_lt_of_mem hx
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨fun y hr => ih (by omega) hr, fun y hr => ih (by omega) hr⟩
    | _ => simp only [contains_function]

/-! ## Results -/

theorem rr_bnd {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {r : Result α} {s : Result β}
    {f : α → Result γ} {g : β → Result δ} (h : RR R r s) (k : ∀ a b, R a b → RR S (f a) (g b)) :
    RR S (bnd r f) (bnd s g) := by
  cases r <;> cases s <;> simp only [RR] at h <;> first | exact trivial | exact k _ _ h

theorem rr_eq {α γ δ : Type} {S : γ → δ → Prop} {r s : Result α}
    {f : α → Result γ} {g : α → Result δ} (h : r = s) (k : ∀ a, RR S (f a) (g a)) :
    RR S (bnd r f) (bnd s g) := by
  subst h; exact rr_bnd (R := Eq) (RR.refl (fun _ => rfl) r) fun a b h => h ▸ k a

theorem eq_bnd {α γ : Type} {r s : Result α} {f g : α → Result γ} (h : r = s)
    (k : ∀ a, f a = g a) : bnd r f = bnd s g := by
  subst h; congr; exact funext k

theorem rr_dite {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {A : c → Result α}
    {B : ¬c → Result α} {A' : c → Result β} {B' : ¬c → Result β}
    (ha : ∀ h : c, RR R (A h) (A' h)) (hb : ∀ h : ¬c, RR R (B h) (B' h)) :
    RR R (dite c A B) (dite c A' B') := by
  by_cases h : c
  · simp only [h, dite_true]; exact ha h
  · simp only [h, dite_false]; exact hb h

theorem rr_iff_eq {α : Type} {r s : Result α} (h : RR Eq r s) : r = s := by
  cases r <;> cases s <;> simp_all [RR]

/-! ## Comparisons -/

/-- The equalities of two oracles give the same results on related values smaller than `s`. -/
def EqAt (H : Expr → Prop) (O O' : Oracle) (P : Program) (n : Int) (s : Nat) : Prop :=
  ∀ {a b a' b'}, sizeOf a < s → sizeOf b < s → VR H a a' → VR H b b' →
    O.value_eq P n a b = O'.value_eq P n a' b'

section
variable {O O' : Oracle} {P : Program} (hO : O.SoundRest) (hO' : O'.SoundRest) {n : Int} {s : Nat}
  (E : EqAt H O O' P n s)
include hO hO' E

theorem vr_values_eq : ∀ {xs xs' ys ys' : List Value}, (∀ x ∈ xs, sizeOf x < s) →
    (∀ y ∈ ys, sizeOf y < s) → RVs (VR H) xs xs' → RVs (VR H) ys ys' →
      O.values_eq P n xs ys = O'.values_eq P n xs' ys'
  | _, _, _, _, _, _, .nil, .nil | _, _, _, _, _, _, .nil, .cons _ _
  | _, _, _, _, _, _, .cons _ _, .nil => by rw [values_eq_sbnd hO, values_eq_sbnd hO']
  | _, _, _, _, hx, hy, .cons h1 t1, .cons h2 t2 => by
    rw [values_eq_sbnd hO, values_eq_sbnd hO']
    refine eq_bnd (E (hx _ (.head _)) (hy _ (.head _)) h1 h2) fun b => ?_
    rw [vr_values_eq (fun x h => hx x (.tail _ h)) (fun y h => hy y (.tail _ h)) t1 t2]

theorem vr_contains {v v' : Value} (hv : sizeOf v < s) (h : VR H v v') :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, sizeOf x < s) → RVs (VR H) xs xs' →
      O.set_contains P n xs v = O'.set_contains P n xs' v'
  | _, _, _, .nil => by rw [set_contains_sbnd hO, set_contains_sbnd hO']
  | _, _, hx, .cons h1 t1 => by
    rw [set_contains_sbnd hO, set_contains_sbnd hO']
    refine eq_bnd (E (hx _ (.head _)) hv h1 h) fun b => ?_
    rw [vr_contains hv h (fun x h => hx x (.tail _ h)) t1]

theorem vr_subset {ys ys' : List Value} (hy : ∀ y ∈ ys, sizeOf y < s) (h : RVs (VR H) ys ys') :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, sizeOf x < s) → RVs (VR H) xs xs' →
      O.subset P n xs ys = O'.subset P n xs' ys'
  | _, _, _, .nil => by rw [subset_sbnd hO, subset_sbnd hO']
  | _, _, hx, .cons h1 t1 => by
    rw [subset_sbnd hO, subset_sbnd hO']
    refine eq_bnd (vr_contains hO hO' E (hx _ (.head _)) h1 hy h) fun b => ?_
    rw [vr_subset hy h (fun x h => hx x (.tail _ h)) t1]

theorem vr_bag_get {v v' : Value} (hv : sizeOf v < s) (h : VR H v v') :
    ∀ {xs xs' : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s) →
      RBs (VR H) xs xs' → O.bag_get P n xs v = O'.bag_get P n xs' v'
  | _, _, _, .nil => by rw [bag_get_sbnd hO, bag_get_sbnd hO']
  | _, _, hx, .cons h1 t1 => by
    rw [bag_get_sbnd hO, bag_get_sbnd hO']
    refine eq_bnd (E (hx _ _ (.head _)) hv h1 h) fun b => ?_
    rw [vr_bag_get hv h (fun x k h => hx x k (.tail _ h)) t1]

theorem vr_sub_bag {ys ys' : List BagEntry} (hy : ∀ x k, BagEntry.BagEntry x k ∈ ys → sizeOf x < s)
    (h : RBs (VR H) ys ys') : ∀ {xs xs' : List BagEntry},
      (∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s) → RBs (VR H) xs xs' →
        O.sub_bag P n xs ys = O'.sub_bag P n xs' ys'
  | _, _, _, .nil => by rw [sub_bag_sbnd hO, sub_bag_sbnd hO']
  | _, _, hx, .cons h1 t1 => by
    rw [sub_bag_sbnd hO, sub_bag_sbnd hO']
    refine eq_bnd (vr_bag_get hO hO' E (hx _ _ (.head _)) h1 hy h) fun b => ?_
    rw [vr_sub_bag hy h (fun x k h => hx x k (.tail _ h)) t1]

theorem vr_map_get {k k' d d' : Value} (hk : sizeOf k < s) (h : VR H k k') (hd : VR H d d') :
    ∀ {xs xs' : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s) →
      RMs (VR H) xs xs' → RR (VR H) (O.map_get P n xs k d) (O'.map_get P n xs' k' d')
  | _, _, _, .nil => by rw [map_get_sbnd hO, map_get_sbnd hO']; exact hd
  | _, _, hx, .cons h1 h2 t1 => by
    rw [map_get_sbnd hO, map_get_sbnd hO']
    exact rr_eq (E (hx _ _ (.head _)) hk h1 h) fun b => rr_dite (fun _ => h2) fun _ =>
      vr_map_get hk h hd (fun x v h => hx x v (.tail _ h)) t1

omit hO' E in
theorem map_get_small {k d : Value} {s : Nat} (hd : sizeOf d < s) : ∀ {xs : List MapEntry} {r : Value},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf v < s) → O.map_get P n xs k d = .Ok r → sizeOf r < s
  | [], _, _, h => by rw [map_get_sbnd hO] at h; cases h; exact hd
  | .MapEntry x v :: xs, r, hx, h => by
    rw [map_get_sbnd hO] at h
    dsimp only at h
    generalize O.value_eq P n x k = q at h
    cases q with
    | Ok b =>
      simp only [bnd_ok] at h
      split at h
      · cases h; exact hx _ _ (.head _)
      · exact map_get_small hd (fun x v h => hx x v (.tail _ h)) h
    | _ => cases h

theorem vr_same_entries {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hx : ∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s ∧ sizeOf v < s)
    (hy : ∀ x v, MapEntry.MapEntry x v ∈ ys → sizeOf x < s ∧ sizeOf v < s)
    (hd : sizeOf d < s) (he : sizeOf e < s) (h1 : RMs (VR H) xs xs')
    (h2 : RMs (VR H) ys ys') (h3 : VR H d d') (h4 : VR H e e') : ∀ {ks ks' : List MapEntry},
      (∀ x v, MapEntry.MapEntry x v ∈ ks → sizeOf x < s) → RMs (VR H) ks ks' →
        O.same_entries P n ks xs d ys e = O'.same_entries P n ks' xs' d' ys' e'
  | _, _, _, .nil => by rw [same_entries_sbnd hO, same_entries_sbnd hO']
  | .MapEntry k _ :: _, .MapEntry _ _ :: _, hk, .cons h _ t => by
    rw [same_entries_sbnd hO, same_entries_sbnd hO']
    dsimp only
    have g1 := vr_map_get hO hO' E (hk _ _ (.head _)) h h3 (fun x v h => (hx x v h).1) h1
    have g2 := vr_map_get hO hO' E (hk _ _ (.head _)) h h4 (fun x v h => (hy x v h).1) h2
    have s1 := fun r => map_get_small (P := P) (n := n) (k := k) hO hd (r := r) fun x v h => (hx x v h).2
    have s2 := fun r => map_get_small (P := P) (n := n) (k := k) hO he (r := r) fun x v h => (hy x v h).2
    revert g1 g2
    generalize hq : O.map_get P n xs _ d = q
    generalize O'.map_get P n xs' _ d' = q'
    generalize hp : O.map_get P n ys _ e = p
    generalize O'.map_get P n ys' _ e' = p'
    cases q <;> cases q' <;> simp only [RR, bnd_ok, bnd_stuck, bnd_oof, false_implies, implies_true]
    cases p <;> cases p' <;> simp only [bnd_ok, bnd_stuck, bnd_oof, false_implies, implies_true]
    intro g1 g2
    refine eq_bnd (E (s1 _ hq) (s2 _ hp) g1 g2) fun b => ?_
    rw [vr_same_entries hx hy hd he h1 h2 h3 h4 (fun x v h => hk x v (.tail _ h)) t]

omit hO hO' E in
theorem mem_append_entries' {e : MapEntry} : ∀ {xs ys : List MapEntry},
    e ∈ append_entries xs ys → e ∈ xs ∨ e ∈ ys
  | [], _, h => by simp only [append_entries] at h; exact .inr h
  | _ :: _, _, h => by
    simp only [append_entries, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (mem_append_entries' h).imp .inr id

omit hO hO' E in
theorem rms_append : ∀ {xs xs' ys ys' : List MapEntry}, RMs (VR H) xs xs' → RMs (VR H) ys ys' →
    RMs (VR H) (append_entries xs ys) (append_entries xs' ys')
  | _, _, _, _, .nil, h => by simpa only [append_entries] using h
  | _, _, _, _, .cons h hv t, h' => by
    simp only [append_entries]; exact .cons h hv (rms_append t h')

theorem vr_distinct_keys : ∀ {es es' : List MapEntry} {acc acc' : List Value},
    (∀ x v, MapEntry.MapEntry x v ∈ es → sizeOf x < s) → (∀ x ∈ acc, sizeOf x < s) →
    RMs (VR H) es es' → RVs (VR H) acc acc' →
      distinct_keys O P n acc es = distinct_keys O' P n acc' es'
  | _, _, _, _, _, _, .nil, _ => by simp only [distinct_keys]
  | .MapEntry k _ :: _, .MapEntry _ _ :: _, _, _, hk, ha, .cons h _ t, hacc => by
    simp only [distinct_keys]
    rw [vr_contains hO hO' E (hk _ _ (.head _)) h ha hacc]
    split
    · split
      · exact vr_distinct_keys (fun x v m => hk x v (.tail _ m)) ha t hacc
      · rw [vr_distinct_keys (fun x v m => hk x v (.tail _ m))
          (fun x m => (List.mem_cons.1 m).elim (fun e => e ▸ hk _ _ (.head _)) (ha x)) t
          (.cons h hacc)]
    · rfl
    · rfl

end

section
variable {O O' : Oracle} {P : Program} (hO : O.SoundRest) (hO' : O'.SoundRest) {n : Int}
  {H' : Expr → Prop} (hC : ∀ {c f tps tps' xs ys}, sort_equality P c = some f → RVs (VR H) xs ys →
    RR (VR H') (call O P false n f tps [] xs) (call O' P false n f tps' [] ys))
include hO hO' hC

theorem vr_eqAt : ∀ s, EqAt H O O' P n s := by
  intro s
  induction s with
  | zero => intro a b a' b' hs; omega
  | succ s ih =>
    intro a b a' b' hsa hsb ha hb
    by_cases hk : vkind a ≠ vkind b
    · rw [value_eq_kind hO hk, value_eq_kind hO' (by rw [vr_kind ha, vr_kind hb]; exact hk)]
    simp only [ne_eq, Decidable.not_not] at hk
    cases a with
    | TupleV xs =>
      cases b <;> simp [vkind] at hk
      obtain ⟨xs', rfl, hx⟩ := vr_tuple ha
      obtain ⟨ys', rfl, hy⟩ := vr_tuple hb
      simp only [Value.TupleV.sizeOf_spec] at hsa hsb
      rw [value_eq_sbnd hO, value_eq_sbnd hO']
      exact vr_values_eq hO hO' ih (fun x h => by have := List.sizeOf_lt_of_mem h; omega)
        (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hx hy
    | SetV t xs =>
      cases b <;> simp [vkind] at hk
      obtain ⟨_, xs', rfl, hx⟩ := vr_set ha
      obtain ⟨_, ys', rfl, hy⟩ := vr_set hb
      simp only [Value.SetV.sizeOf_spec] at hsa hsb
      rw [value_eq_sbnd hO, value_eq_sbnd hO']
      dsimp only
      rw [vr_subset hO hO' ih (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hx
          (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hy,
        vr_subset hO hO' ih (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hy
          (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hx]
    | BagV t xs =>
      cases b <;> simp [vkind] at hk
      rename_i u ys
      obtain ⟨_, xs', rfl, hx⟩ := vr_bag ha
      obtain ⟨_, ys', rfl, hy⟩ := vr_bag hb
      simp only [Value.BagV.sizeOf_spec] at hsa hsb
      have sx : ∀ z k, BagEntry.BagEntry z k ∈ xs → sizeOf z < s := fun z k h => by
        have := List.sizeOf_lt_of_mem h; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
      have sy : ∀ z k, BagEntry.BagEntry z k ∈ ys → sizeOf z < s := fun z k h => by
        have := List.sizeOf_lt_of_mem h; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
      rw [value_eq_sbnd hO, value_eq_sbnd hO']
      dsimp only
      rw [vr_sub_bag hO hO' ih sx hx sy hy, vr_sub_bag hO hO' ih sy hy sx hx]
    | MapV kt vt xs d =>
      cases b <;> simp [vkind] at hk
      rename_i kt2 vt2 ys e
      obtain ⟨_, _, xs', d', rfl, hx, hd, hkt⟩ := vr_map ha
      obtain ⟨_, _, ys', e', rfl, hy, he, -⟩ := vr_map hb
      simp only [Value.MapV.sizeOf_spec] at hsa hsb
      have sx : ∀ z w, MapEntry.MapEntry z w ∈ xs → sizeOf z < s ∧ sizeOf w < s := fun z w h => by
        have := List.sizeOf_lt_of_mem h; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
      have sy : ∀ z w, MapEntry.MapEntry z w ∈ ys → sizeOf z < s ∧ sizeOf w < s := fun z w h => by
        have := List.sizeOf_lt_of_mem h; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
      rw [value_eq_sbnd hO, value_eq_sbnd hO']
      dsimp only
      rw [ih (by omega) (by omega) hd he,
        vr_same_entries hO hO' ih sx sy (by omega) (by omega) hx hy hd he (fun z w h => (sx z w h).1) hx,
        vr_same_entries hO hO' ih sx sy (by omega) (by omega) hx hy hd he (fun z w h => (sy z w h).1) hy]
      cases P with
      | Program _ cs ss _ _ _ =>
      simp only [keys_cover, hkt]
      rw [vr_distinct_keys hO hO' ih (fun z w m => by
          rcases mem_append_entries' m with m | m
          · exact (sx z w m).1
          · exact (sy z w m).1) (fun _ m => by cases m) (rms_append hx hy) .nil]
    | ADTV c tps xs =>
      cases b <;> simp [vkind] at hk
      obtain ⟨_, xs', rfl, hx⟩ := vr_adt ha
      obtain ⟨_, ys', rfl, hy⟩ := vr_adt hb
      simp only [Value.ADTV.sizeOf_spec] at hsa hsb
      rw [value_eq_sbnd hO, value_eq_sbnd hO']
      dsimp only
      split
      · next f hf =>
        cases hx with
        | nil => rfl
        | cons x0 xs =>
          cases xs with
          | cons _ _ => rfl
          | nil =>
            cases hy with
            | nil => rfl
            | cons y0 ys =>
              cases ys with
              | cons _ _ => rfl
              | nil =>
                refine rr_iff_eq (rr_bnd (hC hf (.cons x0 (.cons y0 .nil))) fun r r' hr => ?_)
                rcases vr_scalar_or hr with rfl | ⟨h1, h2⟩
                · exact RR.refl (fun _ => rfl) _
                · cases r <;> simp [scalar] at h1 <;> cases r' <;> simp [scalar] at h2 <;>
                    exact trivial
      · rw [vr_values_eq hO hO' ih (fun x h => by have := List.sizeOf_lt_of_mem h; omega)
          (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hx hy]
    | ClosureV ps body env =>
      cases b <;> simp [vkind] at hk
      cases env
      obtain ⟨_, _, rfl, -⟩ := vr_clo ha
      rw [value_eq_sbnd hO, value_eq_sbnd hO']
    | PropV e env =>
      cases ha with
      | scalar h => cases h
      | prop => rw [value_eq_sbnd hO, value_eq_sbnd hO']
    | _ =>
      cases b <;> simp [vkind] at hk
      cases ha; cases hb
      rw [value_eq_sbnd hO, value_eq_sbnd hO']

/-- Two sound oracles compare related values alike. -/
theorem vr_value_eq {a b a' b' : Value} (ha : VR H a a') (hb : VR H b b') :
    O.value_eq P n a b = O'.value_eq P n a' b' :=
  vr_eqAt hO hO' hC (sizeOf a + sizeOf b + 1) (by omega) (by omega) ha hb

/-! ## Operations on collections -/

variable {v v' : Value} {xs xs' : List Value} {bs bs' : List BagEntry} {ms ms' : List MapEntry}

theorem rr_contains (h : VR H v v') (hx : RVs (VR H) xs xs') :
    O.set_contains P n xs v = O'.set_contains P n xs' v' :=
  vr_contains hO hO' (vr_eqAt hO hO' hC (sizeOf v + sizeOf xs + 1)) (by omega) h
    (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hx

theorem rr_subset {ys ys' : List Value} (h : RVs (VR H) ys ys') (hx : RVs (VR H) xs xs') :
    O.subset P n xs ys = O'.subset P n xs' ys' :=
  vr_subset hO hO' (vr_eqAt hO hO' hC (sizeOf ys + sizeOf xs + 1))
    (fun x h => by have := List.sizeOf_lt_of_mem h; omega) h
    (fun x h => by have := List.sizeOf_lt_of_mem h; omega) hx

theorem rr_bag_get (h : VR H v v') (hx : RBs (VR H) bs bs') :
    O.bag_get P n bs v = O'.bag_get P n bs' v' :=
  vr_bag_get hO hO' (vr_eqAt hO hO' hC (sizeOf v + sizeOf bs + 1)) (by omega) h
    (fun x k h => by
      have := List.sizeOf_lt_of_mem h; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) hx

theorem rr_map_get {d d' : Value} (h : VR H v v') (hd : VR H d d') (hx : RMs (VR H) ms ms') :
    RR (VR H) (O.map_get P n ms v d) (O'.map_get P n ms' v' d') :=
  vr_map_get hO hO' (vr_eqAt hO hO' hC (sizeOf v + sizeOf ms + 1)) (by omega) h hd
    (fun x k h => by
      have := List.sizeOf_lt_of_mem h; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega) hx

theorem rr_insert (h : VR H v v') (hx : RVs (VR H) xs xs') :
    RR (RVs (VR H)) (set_insert O P n xs v) (set_insert O' P n xs' v') := by
  rw [set_insert_bnd, set_insert_bnd, vr_contains_function _ (Nat.lt_succ_self _) h,
    rr_contains hO hO' hC h (rl_without (fun _ _ _ h => vr_contains_function _ (Nat.lt_succ_self _) h) hx)]
  exact rr_dite (fun _ => .cons h hx) fun _ => rr_eq rfl fun _ =>
    rr_dite (fun _ => hx) fun _ => .cons h hx

theorem rr_insert_all : ∀ {vs vs' xs xs' : List Value}, RVs (VR H) vs vs' → RVs (VR H) xs xs' →
    RR (RVs (VR H)) (set_insert_all O P n xs vs) (set_insert_all O' P n xs' vs')
  | _, _, _, _, .nil, h => by rw [set_insert_all_bnd, set_insert_all_bnd]; exact h
  | _, _, _, _, .cons h t, hx => by
    rw [set_insert_all_bnd, set_insert_all_bnd]
    exact rr_bnd (rr_insert hO hO' hC h hx) fun _ _ h => rr_insert_all t h

theorem rr_filter {keep : Bool} {ys ys' : List Value} (hy : RVs (VR H) ys ys') :
    ∀ {xs xs' : List Value}, RVs (VR H) xs xs' →
      RR (RVs (VR H)) (set_filter O P n xs ys keep) (set_filter O' P n xs' ys' keep)
  | _, _, .nil => by rw [set_filter_bnd, set_filter_bnd]; exact .nil
  | _, _, .cons h t => by
    rw [set_filter_bnd, set_filter_bnd]
    exact rr_eq (rr_contains hO hO' hC h hy) fun _ => rr_bnd (rr_filter hy t) fun _ _ h' =>
      rr_dite (fun _ => .cons h h') fun _ => h'

theorem rr_bag_remove (hv : VR H v v') : ∀ {xs xs' : List BagEntry}, RBs (VR H) xs xs' →
    RR (RBs (VR H)) (bag_remove O P n xs v) (bag_remove O' P n xs' v')
  | _, _, .nil => by rw [bag_remove_bnd, bag_remove_bnd]; exact .nil
  | _, _, .cons h t => by
    rw [bag_remove_bnd, bag_remove_bnd]
    exact rr_eq (vr_value_eq hO hO' hC h hv) fun _ => rr_dite (fun _ => rr_bag_remove hv t) fun _ =>
      rr_bnd (rr_bag_remove hv t) fun _ _ h' => .cons h h'

theorem rr_bag_set {k : Int} (hv : VR H v v') (hx : RBs (VR H) bs bs') :
    RR (RBs (VR H)) (bag_set O P n bs v k) (bag_set O' P n bs' v' k) := by
  rw [bag_set_bnd, bag_set_bnd]
  exact rr_bnd (rr_bag_remove hO hO' hC hv hx) fun _ _ h => rr_dite (fun _ => .cons hv h) fun _ => h

theorem rr_bag_merge {op : BagOp} {ys ys' : List BagEntry} (hy : RBs (VR H) ys ys') :
    ∀ {xs xs' acc acc' : List BagEntry}, RBs (VR H) xs xs' → RBs (VR H) acc acc' →
      RR (RBs (VR H)) (bag_merge O P n op acc xs ys) (bag_merge O' P n op acc' xs' ys')
  | _, _, _, _, .nil, h => by rw [bag_merge_bnd, bag_merge_bnd]; exact h
  | _, _, _, _, .cons h t, ha => by
    rw [bag_merge_bnd, bag_merge_bnd]
    exact rr_eq (rr_bag_get hO hO' hC h hy) fun _ => rr_bnd (rr_bag_set hO hO' hC h ha)
      fun _ _ h => rr_bag_merge hy t h

theorem rr_bag_add_all : ∀ {xs xs' acc acc' : List BagEntry}, RBs (VR H) xs xs' →
    RBs (VR H) acc acc' → RR (RBs (VR H)) (bag_add_all O P n acc xs) (bag_add_all O' P n acc' xs')
  | _, _, _, _, .nil, h => by rw [bag_add_all_bnd, bag_add_all_bnd]; exact h
  | _, _, _, _, .cons h t, ha => by
    rw [bag_add_all_bnd, bag_add_all_bnd]
    exact rr_eq (rr_bag_get hO hO' hC h ha) fun _ => rr_bnd (rr_bag_set hO hO' hC h ha)
      fun _ _ h => rr_bag_add_all t h

theorem rr_map_remove (hv : VR H v v') : ∀ {xs xs' : List MapEntry}, RMs (VR H) xs xs' →
    RR (RMs (VR H)) (map_remove O P n xs v) (map_remove O' P n xs' v')
  | _, _, .nil => by rw [map_remove_bnd, map_remove_bnd]; exact .nil
  | _, _, .cons h h1 t => by
    rw [map_remove_bnd, map_remove_bnd]
    exact rr_eq (vr_value_eq hO hO' hC h hv) fun _ => rr_dite (fun _ => rr_map_remove hv t) fun _ =>
      rr_bnd (rr_map_remove hv t) fun _ _ h' => .cons h h1 h'

theorem rr_map_put {w w' : Value} (hv : VR H v v') (hw : VR H w w') (hx : RMs (VR H) ms ms') :
    RR (RMs (VR H)) (map_put O P n ms v w) (map_put O' P n ms' v' w') := by
  rw [map_put_bnd, map_put_bnd]
  exact rr_bnd (rr_map_remove hO hO' hC hv hx) fun _ _ h => .cons hv hw h

theorem rr_map_without {ks ks' : List Value} (hk : RVs (VR H) ks ks') :
    ∀ {xs xs' : List MapEntry}, RMs (VR H) xs xs' →
      RR (RMs (VR H)) (map_without O P n xs ks) (map_without O' P n xs' ks')
  | _, _, .nil => by rw [map_without_bnd, map_without_bnd]; exact .nil
  | _, _, .cons h h1 t => by
    rw [map_without_bnd, map_without_bnd]
    exact rr_eq (rr_contains hO hO' hC h hk) fun _ => rr_bnd (rr_map_without hk t) fun _ _ h' =>
      rr_dite (fun _ => h') fun _ => .cons h h1 h'

theorem rr_map_take {d d' : Value} (hx : RMs (VR H) ms ms') (hd : VR H d d') :
    ∀ {ks ks' : List Value} {acc acc' : List MapEntry}, RVs (VR H) ks ks' → RMs (VR H) acc acc' →
      RR (RMs (VR H)) (map_take O P n acc ks ms d) (map_take O' P n acc' ks' ms' d')
  | _, _, _, _, .nil, h => by rw [map_take_bnd, map_take_bnd]; exact h
  | _, _, _, _, .cons h t, ha => by
    rw [map_take_bnd, map_take_bnd]
    exact rr_bnd (rr_map_get hO hO' hC h hd hx) fun _ _ h1 =>
      rr_bnd (rr_map_put hO hO' hC h h1 ha) fun _ _ h => rr_map_take hx hd t h

end

end

end Inox.Quotient
