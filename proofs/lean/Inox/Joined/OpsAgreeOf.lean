/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
public import Inox.Unguarded
public import Inox.Mono
public import Inox.Joined.EqElems
public import Inox.Joined.FoEq
public import Inox.Joined.RepTyped
public import Inox.CheckEquiv
import all Inox.Semantics

@[expose] public section

/-!
# The operations on values agree across interpretations and answers

The comparisons of values of an oracle that is sound on them (`Oracle.SoundRest`) read the program
only through the equalities of the sorts, which they call. Where those calls agree, eventually, in
two programs and oracles, so do the comparisons (`opsAgreeAt_of_calls`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The result `r` at a fixed fuel, unless it runs out of fuel, is eventually that of `g`. -/
def Ag {α : Type} (r : Result α) (g : Int → Result α) : Prop := r ≠ .OutOfFuel → EvIs g r

theorem ag_const {α : Type} (r : Result α) : Ag r (fun _ => r) := fun _ => ⟨0, fun _ _ => rfl⟩

theorem ag_congr {α : Type} {r : Result α} {g g' : Int → Result α} (hg : ∀ m, g m = g' m)
    (h : Ag r g') : Ag r g := by
  have : g = g' := funext hg
  subst this; exact h

theorem ag_bind {α β : Type} {r : Result α} {g : Int → Result α} {k₁ : α → Result β}
    {k₂ : α → Int → Result β} (h : Ag r g) (hk : ∀ x, r = .Ok x → Ag (k₁ x) (k₂ x)) :
    Ag (match r with | .Ok x => k₁ x | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (fun m => match g m with | .Ok x => k₂ x m | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
  intro hne
  cases r with
  | Ok x =>
    obtain ⟨N₁, h₁⟩ := h (by simp)
    obtain ⟨N₂, h₂⟩ := hk x rfl hne
    exact ⟨max N₁ N₂, fun m hm => by
      simp only [h₁ m (le_trans (le_max_left _ _) hm)]
      exact h₂ m (le_trans (le_max_right _ _) hm)⟩
  | Stuck =>
    obtain ⟨N₁, h₁⟩ := h (by simp)
    exact ⟨N₁, fun m hm => by simp only [h₁ m hm]⟩
  | OutOfFuel => exact absurd rfl hne

/-- Closes the side goals of `ag_bind'`. -/
macro "ag_side" : tactic => `(tactic| first
  | (intro _ _ hx; (try dsimp only); rw [hx]; try rfl)
  | (intro _ hx; (try dsimp only); rw [hx]; try rfl)
  | (intro hx; rw [hx]; try rfl))

/-- `ag_bind` with the two binds given as targets, so that no matcher has to be unified. -/
theorem ag_bind' {α β : Type} {r : Result α} {g : Int → Result α} {k₁ : α → Result β}
    {k₂ : α → Int → Result β} {R : Result β} {G : Int → Result β}
    (h : Ag r g) (hk : ∀ x, r = .Ok x → Ag (k₁ x) (k₂ x))
    (hR : ∀ x, r = .Ok x → R = k₁ x := by ag_side) (hRs : r = .Stuck → R = .Stuck := by ag_side)
    (hRo : r = .OutOfFuel → R = .OutOfFuel := by ag_side)
    (hG : ∀ m x, g m = .Ok x → G m = k₂ x m := by ag_side)
    (hGs : ∀ m, g m = .Stuck → G m = .Stuck := by ag_side)
    (hGo : ∀ m, g m = .OutOfFuel → G m = .OutOfFuel := by ag_side) :
    Ag R G := by
  have e1 : R = (match (generalizing := false) r with | .Ok x => k₁ x | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    cases hr : r
    · rw [hR _ hr]
    · rw [hRs hr]
    · rw [hRo hr]
  have e2 : G = (fun m => match g m with | .Ok x => k₂ x m | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) :=
    funext fun m => by
      cases hm : g m
      · exact hG m _ hm
      · exact hGs m hm
      · exact hGo m hm
  rw [e1, e2]; exact ag_bind h hk

section
variable {O₁ O₂ : Oracle} {P₁ P₂ : Program} {n : Int} (h₁ : O₁.SoundRest) (h₂ : O₂.SoundRest)
include h₁ h₂

/-- The comparison of `a` and `b` agrees. -/
abbrev VeAg (O₁ : Oracle) (P₁ : Program) (n : Int) (O₂ : Oracle) (P₂ : Program) (a b : Value) : Prop :=
  Ag (O₁.value_eq P₁ n a b) (fun m => O₂.value_eq P₂ m a b)

theorem ag_values_eq : ∀ {xs ys : List Value}, (∀ x y, (x, y) ∈ xs.zip ys → VeAg O₁ P₁ n O₂ P₂ x y) →
    Ag (O₁.values_eq P₁ n xs ys) (fun m => O₂.values_eq P₂ m xs ys)
  | [], ys, _ => by
    rw [h₁.values_eq]; refine ag_congr (fun m => h₂.values_eq P₂ m [] ys) ?_; exact ag_const _
  | _ :: _, [], _ => by
    rw [h₁.values_eq]; refine ag_congr (fun m => h₂.values_eq P₂ m (_ :: _) []) ?_; exact ag_const _
  | x :: xr, y :: yr, h => by
    rw [h₁.values_eq]; refine ag_congr (fun m => h₂.values_eq P₂ m (x :: xr) (y :: yr)) ?_; dsimp only
    exact ag_bind' (k₁ := fun same => if _h : same = true then O₁.values_eq P₁ n xr yr else .Ok false)
      (k₂ := fun same m => if _h : same = true then O₂.values_eq P₂ m xr yr else .Ok false)
      (h x y (by simp)) fun same _ => by
        by_cases hs : same = true
        · simp only [hs, dite_true]
          exact ag_values_eq fun a b hab => h a b (by simp [hab])
        · simp only [hs]; exact ag_const _

theorem ag_set_contains {v : Value} : ∀ {xs : List Value}, (∀ x ∈ xs, VeAg O₁ P₁ n O₂ P₂ x v) →
    Ag (O₁.set_contains P₁ n xs v) (fun m => O₂.set_contains P₂ m xs v)
  | [], _ => by
    rw [h₁.set_contains]; refine ag_congr (fun m => h₂.set_contains P₂ m [] v) ?_; exact ag_const _
  | x :: xs, h => by
    rw [h₁.set_contains]; refine ag_congr (fun m => h₂.set_contains P₂ m (x :: xs) v) ?_; dsimp only
    exact ag_bind' (k₁ := fun same => if _h : same = true then .Ok true else O₁.set_contains P₁ n xs v)
      (k₂ := fun same m => if _h : same = true then .Ok true else O₂.set_contains P₂ m xs v)
      (h x List.mem_cons_self) fun same _ => by
        by_cases hs : same = true
        · simp only [hs, dite_true]; exact ag_const _
        · simp only [hs]; exact ag_set_contains fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem ag_subset {ys : List Value} : ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, VeAg O₁ P₁ n O₂ P₂ y x) →
    Ag (O₁.subset P₁ n xs ys) (fun m => O₂.subset P₂ m xs ys)
  | [], _ => by
    rw [h₁.subset]; refine ag_congr (fun m => h₂.subset P₂ m [] ys) ?_; exact ag_const _
  | x :: xs, h => by
    rw [h₁.subset]; refine ag_congr (fun m => h₂.subset P₂ m (x :: xs) ys) ?_; dsimp only
    exact ag_bind' (k₁ := fun i => if _h : i = true then O₁.subset P₁ n xs ys else .Ok false)
      (k₂ := fun i m => if _h : i = true then O₂.subset P₂ m xs ys else .Ok false)
      (ag_set_contains h₁ h₂ fun y hy => h x List.mem_cons_self y hy) fun i _ => by
        by_cases hs : i = true
        · simp only [hs, dite_true]; exact ag_subset fun a ha => h a (List.mem_cons_of_mem _ ha)
        · simp only [hs]; exact ag_const _

theorem ag_bag_get {v : Value} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → VeAg O₁ P₁ n O₂ P₂ x v) →
    Ag (O₁.bag_get P₁ n xs v) (fun m => O₂.bag_get P₂ m xs v)
  | [], _ => by
    rw [h₁.bag_get]; refine ag_congr (fun m => h₂.bag_get P₂ m [] v) ?_; exact ag_const _
  | .BagEntry x k :: xs, h => by
    rw [h₁.bag_get]; refine ag_congr (fun m => h₂.bag_get P₂ m (.BagEntry x k :: xs) v) ?_; dsimp only
    exact ag_bind' (k₁ := fun same => if _h : same = true then .Ok k else O₁.bag_get P₁ n xs v)
      (k₂ := fun same m => if _h : same = true then .Ok k else O₂.bag_get P₂ m xs v)
      (h x k List.mem_cons_self) fun same _ => by
        by_cases hs : same = true
        · simp only [hs, dite_true]; exact ag_const _
        · simp only [hs]; exact ag_bag_get fun a j ha => h a j (List.mem_cons_of_mem _ ha)

theorem ag_sub_bag {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y j, BagEntry.BagEntry y j ∈ ys → VeAg O₁ P₁ n O₂ P₂ y x) →
    Ag (O₁.sub_bag P₁ n xs ys) (fun m => O₂.sub_bag P₂ m xs ys)
  | [], _ => by
    rw [h₁.sub_bag]; refine ag_congr (fun m => h₂.sub_bag P₂ m [] ys) ?_; exact ag_const _
  | .BagEntry x k :: xs, h => by
    rw [h₁.sub_bag]; refine ag_congr (fun m => h₂.sub_bag P₂ m (.BagEntry x k :: xs) ys) ?_; dsimp only
    exact ag_bind' (k₁ := fun j => if _h : k = j then O₁.sub_bag P₁ n xs ys else .Ok false)
      (k₂ := fun j m => if _h : k = j then O₂.sub_bag P₂ m xs ys else .Ok false)
      (ag_bag_get h₁ h₂ fun y j hy => h x k List.mem_cons_self y j hy) fun j _ => by
        by_cases hs : k = j
        · simp only [hs, dite_true]
          exact ag_sub_bag fun a i ha => h a i (List.mem_cons_of_mem _ ha)
        · simp only [hs]; exact ag_const _

theorem ag_map_get {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → VeAg O₁ P₁ n O₂ P₂ x k) →
    Ag (O₁.map_get P₁ n xs k d) (fun m => O₂.map_get P₂ m xs k d)
  | [], _ => by
    rw [h₁.map_get]; refine ag_congr (fun m => h₂.map_get P₂ m [] k d) ?_; exact ag_const _
  | .MapEntry x v :: xs, h => by
    rw [h₁.map_get]; refine ag_congr (fun m => h₂.map_get P₂ m (.MapEntry x v :: xs) k d) ?_; dsimp only
    exact ag_bind' (k₁ := fun same => if _h : same = true then .Ok v else O₁.map_get P₁ n xs k d)
      (k₂ := fun same m => if _h : same = true then .Ok v else O₂.map_get P₂ m xs k d)
      (h x v List.mem_cons_self) fun same _ => by
        by_cases hs : same = true
        · simp only [hs, dite_true]; exact ag_const _
        · simp only [hs]; exact ag_map_get fun a w ha => h a w (List.mem_cons_of_mem _ ha)

theorem ag_same_entries {xs ys : List MapEntry} {d e : Value}
    (hkx : ∀ k w, (MapEntry.MapEntry k w ∈ xs ∨ MapEntry.MapEntry k w ∈ ys) →
      Ag (O₁.map_get P₁ n xs k d) (fun m => O₂.map_get P₂ m xs k d))
    (hky : ∀ k w, (MapEntry.MapEntry k w ∈ xs ∨ MapEntry.MapEntry k w ∈ ys) →
      Ag (O₁.map_get P₁ n ys k e) (fun m => O₂.map_get P₂ m ys k e))
    (hv : ∀ a b, Inox.Bridge.MapVal xs d a → Inox.Bridge.MapVal ys e b → VeAg O₁ P₁ n O₂ P₂ a b) :
    ∀ {ks : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks → MapEntry.MapEntry k w ∈ xs ∨
      MapEntry.MapEntry k w ∈ ys) →
    Ag (O₁.same_entries P₁ n ks xs d ys e) (fun m => O₂.same_entries P₂ m ks xs d ys e)
  | [], _ => by
    rw [h₁.same_entries]; refine ag_congr (fun m => h₂.same_entries P₂ m [] xs d ys e) ?_; exact ag_const _
  | .MapEntry k w :: rest, hk => by
    rw [h₁.same_entries]; refine ag_congr (fun m => h₂.same_entries P₂ m (.MapEntry k w :: rest) xs d ys e) ?_; dsimp only
    have hk0 := hk k w List.mem_cons_self
    have hrest := ag_same_entries hkx hky hv (ks := rest) fun k' w' h' => hk k' w' (List.mem_cons_of_mem _ h')
    refine ag_bind'
      (k₁ := fun a => match O₁.map_get P₁ n ys k e with
        | .Ok b => (match O₁.value_eq P₁ n a b with
          | .Ok same => (match O₁.same_entries P₁ n rest xs d ys e with
            | .Ok others => .Ok (same && others) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
          | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (k₂ := fun a m => match O₂.map_get P₂ m ys k e with
        | .Ok b => (match O₂.value_eq P₂ m a b with
          | .Ok same => (match O₂.same_entries P₂ m rest xs d ys e with
            | .Ok others => .Ok (same && others) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
          | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (hkx k w hk0) fun a ha => ?_
    refine ag_bind'
      (k₁ := fun b => match O₁.value_eq P₁ n a b with
          | .Ok same => (match O₁.same_entries P₁ n rest xs d ys e with
            | .Ok others => .Ok (same && others) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
          | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (k₂ := fun b m => match O₂.value_eq P₂ m a b with
          | .Ok same => (match O₂.same_entries P₂ m rest xs d ys e with
            | .Ok others => .Ok (same && others) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
          | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (hky k w hk0) fun b hb => ?_
    refine ag_bind'
      (k₁ := fun same => match O₁.same_entries P₁ n rest xs d ys e with
            | .Ok others => .Ok (same && others) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (k₂ := fun same m => match O₂.same_entries P₂ m rest xs d ys e with
            | .Ok others => .Ok (same && others) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (hv a b (Inox.Bridge.map_get_val h₁ ha) (Inox.Bridge.map_get_val h₁ hb)) fun same _ => ?_
    exact ag_bind' (k₁ := fun others => .Ok (same && others)) (k₂ := fun others _ => .Ok (same && others))
      hrest fun others _ => ag_const _

/-- The count of the distinct keys agrees, where the comparisons of the keys, and of those already
counted, agree. -/
theorem ag_distinct_keys {K : Value → Prop} (hK : ∀ x y, K x → K y → VeAg O₁ P₁ n O₂ P₂ x y) :
    ∀ {es : List MapEntry} {acc : List Value}, (∀ a ∈ acc, K a) →
      (∀ k w, MapEntry.MapEntry k w ∈ es → K k) →
      Ag (distinct_keys O₁ P₁ n acc es) (fun m => distinct_keys O₂ P₂ m acc es)
  | [], _, _, _ => by simp only [distinct_keys]; exact ag_const _
  | .MapEntry k w :: es, acc, ha, he => by
    simp only [distinct_keys]
    have hk : K k := he k w List.mem_cons_self
    have hes : ∀ k' w', MapEntry.MapEntry k' w' ∈ es → K k' := fun k' w' h =>
      he k' w' (List.mem_cons_of_mem _ h)
    exact ag_bind' (k₁ := fun in_ => if _h : in_ = true then distinct_keys O₁ P₁ n acc es else
        match distinct_keys O₁ P₁ n (k :: acc) es with
        | .Ok m => .Ok (m + 1) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (k₂ := fun in_ m => if _h : in_ = true then distinct_keys O₂ P₂ m acc es else
        match distinct_keys O₂ P₂ m (k :: acc) es with
        | .Ok m => .Ok (m + 1) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      (ag_set_contains h₁ h₂ fun x hx => hK x k (ha x hx) hk) fun in_ _ => by
        by_cases hi : in_ = true
        · simp only [hi, dite_true]; exact ag_distinct_keys hK ha hes
        · simp only [hi]
          exact ag_bind' (k₁ := fun m => .Ok (m + 1)) (k₂ := fun m _ => .Ok (m + 1))
            (ag_distinct_keys hK (acc := k :: acc)
              (fun a h => (List.mem_cons.1 h).elim (fun e => e ▸ hk) (ha a)) hes)
            fun _ _ => ag_const _

/-- Whether the keys of two maps cover their type agrees, in programs of the same constructors and
sorts, where the comparisons of the keys agree. -/
theorem ag_keys_cover (hcs : pCs P₁ = pCs P₂) (hss : pSs P₁ = pSs P₂) {t : Ty}
    {xs ys : List MapEntry}
    (hK : ∀ x v y w, MapEntry.MapEntry x v ∈ xs ++ ys → MapEntry.MapEntry y w ∈ xs ++ ys →
      VeAg O₁ P₁ n O₂ P₂ x y) :
    Ag (keys_cover O₁ P₁ n t xs ys) (fun m => keys_cover O₂ P₂ m t xs ys) := by
  have hd := ag_distinct_keys h₁ h₂ (K := fun k => ∃ w, MapEntry.MapEntry k w ∈ xs ++ ys)
    (fun x y ⟨v, hx⟩ ⟨w, hy⟩ => hK x v y w hx hy) (es := append_entries xs ys) (acc := [])
    (fun _ h => by cases h) (fun k w h => ⟨w, by
      have e : ∀ zs : List MapEntry, append_entries zs ys = zs ++ ys := by
        intro zs; induction zs with
        | nil => simp only [append_entries, List.nil_append]
        | cons z zs ih => simp only [append_entries, ih, List.cons_append]
      rwa [e] at h⟩)
  revert hd
  obtain ⟨_, cs, ss, _, _, _⟩ := P₁
  obtain ⟨_, cs', ss', _, _, _⟩ := P₂
  simp only [pCs, pSs] at hcs hss
  subst hcs hss
  intro hd
  simp only [keys_cover]
  cases bounded_count ss cs 1 (erase t) with
  | none => exact ag_const _
  | some _ =>
    exact ag_bind' (k₁ := fun n' => match bounded_count ss cs (n' + 1) (erase t) with
        | some c => .Ok (decide (c ≤ n')) | none => .Ok false)
      (k₂ := fun n' _ => match bounded_count ss cs (n' + 1) (erase t) with
        | some c => .Ok (decide (c ≤ n')) | none => .Ok false)
      hd fun _ _ => ag_const _

/-- Closure conditions on a relation between the values that value equality compares. -/
structure CmpClosed (P₁ : Program) (Rel : Value → Value → Prop) : Prop where
  tuple : ∀ xs ys, Rel (.TupleV xs) (.TupleV ys) → ∀ x y, (x, y) ∈ xs.zip ys → Rel x y
  set : ∀ A B xs ys, Rel (.SetV A xs) (.SetV B ys) → ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, Rel x y
  bag : ∀ A B xs ys, Rel (.BagV A xs) (.BagV B ys) → ∀ x k y j, BagEntry.BagEntry x k ∈ xs ++ ys →
    BagEntry.BagEntry y j ∈ xs ++ ys → Rel x y
  mapKey : ∀ A B C D xs d ys e, Rel (.MapV A B xs d) (.MapV C D ys e) → ∀ x v y w,
    MapEntry.MapEntry x v ∈ xs ++ ys → MapEntry.MapEntry y w ∈ xs ++ ys → Rel x y
  mapVal : ∀ A B C D xs d ys e, Rel (.MapV A B xs d) (.MapV C D ys e) → ∀ a b,
    Inox.Bridge.MapVal xs d a → Inox.Bridge.MapVal ys e b → Rel a b
  adt : ∀ c tps xs tps' ys, Rel (.ADTV c tps xs) (.ADTV c tps' ys) → sort_equality P₁ c = none →
    ∀ x y, (x, y) ∈ xs.zip ys → Rel x y

theorem ag_value_eq {Rel : Value → Value → Prop} (hR : CmpClosed P₁ Rel)
    (hcs : pCs P₁ = pCs P₂) (hss : pSs P₁ = pSs P₂)
    (hse : ∀ c, sort_equality P₁ c = sort_equality P₂ c)
    (hcall : ∀ c f tps x d tps' y, sort_equality P₁ c = some f →
      Rel (.ADTV c tps [x]) (.ADTV d tps' [y]) →
      Ag (call O₁ P₁ false n f tps [] [x, y]) (fun m => call O₂ P₂ false m f tps [] [x, y])) :
    ∀ N : Nat, ∀ a b : Value, sizeOf a < N → sizeOf b < N → Rel a b → VeAg O₁ P₁ n O₂ P₂ a b
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs', hab => by
    have ih := ag_value_eq hR hcs hss hse hcall N
    unfold VeAg
    rw [h₁.value_eq P₁ n a b]; refine ag_congr (fun m => h₂.value_eq P₂ m a b) ?_
    cases a with
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        dsimp only
        simp only [Value.TupleV.sizeOf_spec] at hs hs'
        exact ag_values_eq h₁ h₂ fun x y hxy => ih x y
          (by have := Inox.Bridge.sizeOf_mem_lt (List.of_mem_zip hxy).1; omega)
          (by have := Inox.Bridge.sizeOf_mem_lt (List.of_mem_zip hxy).2; omega)
          (hR.tuple xs ys hab x y hxy)
      | _ => exact ag_const _
    | SetV A xs =>
      cases b with
      | SetV B ys =>
        dsimp only
        simp only [Value.SetV.sizeOf_spec] at hs hs'
        have hz : ∀ z ∈ xs ++ ys, sizeOf z < N := fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · have := Inox.Bridge.sizeOf_mem_lt hz; omega
          · have := Inox.Bridge.sizeOf_mem_lt hz; omega
        have hv : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, VeAg O₁ P₁ n O₂ P₂ y x := fun x hx y hy =>
          ih y x (hz y hy) (hz x hx) (hR.set A B xs ys hab y hy x hx)
        exact ag_bind' (k₁ := fun sub => if _h : sub = true then O₁.subset P₁ n ys xs else .Ok false)
          (k₂ := fun sub m => if _h : sub = true then O₂.subset P₂ m ys xs else .Ok false)
          (ag_subset h₁ h₂ fun x hx y hy => hv x (List.mem_append_left _ hx) y (List.mem_append_right _ hy))
          fun sub _ => by
            by_cases hb : sub = true
            · simp only [hb, dite_true]
              exact ag_subset h₁ h₂ fun x hx y hy =>
                hv x (List.mem_append_right _ hx) y (List.mem_append_left _ hy)
            · simp only [hb]; exact ag_const _
      | _ => exact ag_const _
    | BagV A xs =>
      cases b with
      | BagV B ys =>
        dsimp only
        simp only [Value.BagV.sizeOf_spec] at hs hs'
        have hz : ∀ z k, BagEntry.BagEntry z k ∈ xs ++ ys → sizeOf z < N := fun z k hz => by
          rcases List.mem_append.1 hz with hz | hz
          · have := Inox.Bridge.sizeOf_mem_lt hz
            simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
          · have := Inox.Bridge.sizeOf_mem_lt hz
            simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
        have hv : ∀ x k, BagEntry.BagEntry x k ∈ xs ++ ys → ∀ y j, BagEntry.BagEntry y j ∈ xs ++ ys →
            VeAg O₁ P₁ n O₂ P₂ y x := fun x k hx y j hy =>
          ih y x (hz y j hy) (hz x k hx) (hR.bag A B xs ys hab y j x k hy hx)
        exact ag_bind' (k₁ := fun sub => if _h : sub = true then O₁.sub_bag P₁ n ys xs else .Ok false)
          (k₂ := fun sub m => if _h : sub = true then O₂.sub_bag P₂ m ys xs else .Ok false)
          (ag_sub_bag h₁ h₂ fun x k hx y j hy =>
            hv x k (List.mem_append_left _ hx) y j (List.mem_append_right _ hy))
          fun sub _ => by
            by_cases hb : sub = true
            · simp only [hb, dite_true]
              exact ag_sub_bag h₁ h₂ fun x k hx y j hy =>
                hv x k (List.mem_append_right _ hx) y j (List.mem_append_left _ hy)
            · simp only [hb]; exact ag_const _
      | _ => exact ag_const _
    | MapV A B xs d =>
      cases b with
      | MapV C D ys e =>
        dsimp only
        simp only [Value.MapV.sizeOf_spec] at hs hs'
        have hval : ∀ {zs : List MapEntry} {z w : Value}, Inox.Bridge.MapVal zs z w →
            sizeOf w ≤ sizeOf z + sizeOf zs := by
          intro zs z w h
          rcases h with rfl | ⟨x, hx⟩
          · omega
          · have := Inox.Bridge.sizeOf_mem_lt hx
            simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        have hz : ∀ z v, MapEntry.MapEntry z v ∈ xs ++ ys → sizeOf z < N := fun z v hz => by
          rcases List.mem_append.1 hz with hz | hz
          · have := Inox.Bridge.sizeOf_mem_lt hz
            simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
          · have := Inox.Bridge.sizeOf_mem_lt hz
            simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        have hv : ∀ a b, Inox.Bridge.MapVal xs d a → Inox.Bridge.MapVal ys e b →
            VeAg O₁ P₁ n O₂ P₂ a b := fun a b ha hb =>
          ih a b (by have := hval ha; omega) (by have := hval hb; omega)
            (hR.mapVal A B C D xs d ys e hab a b ha hb)
        have hor : ∀ {k w}, (MapEntry.MapEntry k w ∈ xs ∨ MapEntry.MapEntry k w ∈ ys) →
            MapEntry.MapEntry k w ∈ xs ++ ys := fun h => List.mem_append.2 h
        have hkx : ∀ k w, (MapEntry.MapEntry k w ∈ xs ∨ MapEntry.MapEntry k w ∈ ys) →
            Ag (O₁.map_get P₁ n xs k d) (fun m => O₂.map_get P₂ m xs k d) := fun k w hk =>
          ag_map_get h₁ h₂ fun x v hx => ih x k (hz x v (List.mem_append_left _ hx)) (hz k w (hor hk))
            (hR.mapKey A B C D xs d ys e hab x v k w (List.mem_append_left _ hx) (hor hk))
        have hky : ∀ k w, (MapEntry.MapEntry k w ∈ xs ∨ MapEntry.MapEntry k w ∈ ys) →
            Ag (O₁.map_get P₁ n ys k e) (fun m => O₂.map_get P₂ m ys k e) := fun k w hk =>
          ag_map_get h₁ h₂ fun x v hx => ih x k (hz x v (List.mem_append_right _ hx)) (hz k w (hor hk))
            (hR.mapKey A B C D xs d ys e hab x v k w (List.mem_append_right _ hx) (hor hk))
        exact ag_bind' (k₁ := fun same => if _h : same = true then
            (match O₁.same_entries P₁ n xs xs d ys e with
            | .Ok l => if _h : l = true then O₁.same_entries P₁ n ys xs d ys e else .Ok false
            | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) else
            (match keys_cover O₁ P₁ n A xs ys with
            | .Ok all => if _h : all = true then (match O₁.same_entries P₁ n xs xs d ys e with
            | .Ok l => if _h : l = true then O₁.same_entries P₁ n ys xs d ys e else .Ok false
            | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) else .Ok false
            | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel))
          (k₂ := fun same m => if _h : same = true then
            (match O₂.same_entries P₂ m xs xs d ys e with
            | .Ok l => if _h : l = true then O₂.same_entries P₂ m ys xs d ys e else .Ok false
            | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) else
            (match keys_cover O₂ P₂ m A xs ys with
            | .Ok all => if _h : all = true then (match O₂.same_entries P₂ m xs xs d ys e with
            | .Ok l => if _h : l = true then O₂.same_entries P₂ m ys xs d ys e else .Ok false
            | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) else .Ok false
            | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel))
          (hv d e (.inl rfl) (.inl rfl))
          fun same _ => by
            by_cases hb : same = true
            · simp only [hb, dite_true]
              exact ag_bind' (k₁ := fun l => if _h : l = true then O₁.same_entries P₁ n ys xs d ys e else .Ok false)
                (k₂ := fun l m => if _h : l = true then O₂.same_entries P₂ m ys xs d ys e else .Ok false)
                (ag_same_entries h₁ h₂ hkx hky hv (ks := xs) fun _ _ h => .inl h)
                fun l _ => by
                  by_cases hl : l = true
                  · simp only [hl, dite_true]
                    exact ag_same_entries h₁ h₂ hkx hky hv (ks := ys) fun _ _ h => .inr h
                  · simp only [hl]; exact ag_const _
            · simp only [hb]
              exact ag_bind' (k₁ := fun all => if _h : all = true then
                  (match O₁.same_entries P₁ n xs xs d ys e with
                  | .Ok l => if _h : l = true then O₁.same_entries P₁ n ys xs d ys e else .Ok false
                  | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) else .Ok false)
                (k₂ := fun all m => if _h : all = true then
                  (match O₂.same_entries P₂ m xs xs d ys e with
                  | .Ok l => if _h : l = true then O₂.same_entries P₂ m ys xs d ys e else .Ok false
                  | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) else .Ok false)
                (ag_keys_cover h₁ h₂ hcs hss fun x v y w hx hy => ih x y (hz x v hx) (hz y w hy)
                  (hR.mapKey A B C D xs d ys e hab x v y w hx hy))
                fun all _ => by
                  by_cases ha : all = true
                  · simp only [ha, dite_true]
                    exact ag_bind' (k₁ := fun l => if _h : l = true then O₁.same_entries P₁ n ys xs d ys e else .Ok false)
                      (k₂ := fun l m => if _h : l = true then O₂.same_entries P₂ m ys xs d ys e else .Ok false)
                      (ag_same_entries h₁ h₂ hkx hky hv (ks := xs) fun _ _ h => .inl h)
                      fun l _ => by
                        by_cases hl : l = true
                        · simp only [hl, dite_true]
                          exact ag_same_entries h₁ h₂ hkx hky hv (ks := ys) fun _ _ h => .inr h
                        · simp only [hl]; exact ag_const _
                  · simp only [ha]; exact ag_const _
      | _ => exact ag_const _
    | ADTV c tps xs =>
      cases b with
      | ADTV d tps' ys =>
        dsimp only
        simp only [Value.ADTV.sizeOf_spec] at hs hs'
        rw [← hse c]
        cases hsc : sort_equality P₁ c with
        | some f =>
          dsimp only
          rcases xs with _ | ⟨x, _ | ⟨x', xs'⟩⟩ <;> rcases ys with _ | ⟨y, _ | ⟨y', ys'⟩⟩ <;>
            dsimp only <;> try exact ag_const _
          exact ag_bind' (k₁ := fun r => match r with | .BoolV same => .Ok same | _ => .Stuck)
            (k₂ := fun r _ => match r with | .BoolV same => .Ok same | _ => .Stuck)
            (hcall c f tps x d tps' y hsc hab) fun _ _ => ag_const _
        | none =>
          dsimp only
          by_cases hcd : c = d
          · subst hcd
            simp only [dite_true]
            exact ag_values_eq h₁ h₂ fun x y hxy => ih x y
              (by have := Inox.Bridge.sizeOf_mem_lt (List.of_mem_zip hxy).1; omega)
              (by have := Inox.Bridge.sizeOf_mem_lt (List.of_mem_zip hxy).2; omega)
              (hR.adt c tps xs tps' ys hab hsc x y hxy)
          · simp only [hcd]; exact ag_const _
      | _ => exact ag_const _
    | _ => cases b <;> exact ag_const _

end

/-! ## Values of one type -/

section
variable {A : Ask} {P : Program}

theorem tcva_to_unref {v : Value} : ∀ (T : Ty), TCVA A P T v →
    TCVA A P (unrefTy T) v ∧ ∀ x U p, unrefTy T ≠ .RefinementType x U p
  | T, h => by
    cases T
    case RefinementType x T p =>
      cases h with
      | refine h => exact tcva_to_unref T h
      | base h => cases v <;> simp [baseV] at h
    all_goals exact ⟨h, fun _ _ _ h => nomatch h⟩

theorem tcvea_mem {T : Ty} : ∀ {xs : List Value}, TCVEA A P T xs → ∀ {x}, x ∈ xs → TCVA A P T x
  | _, .cons h t, _, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h
    · exact tcvea_mem t hx

theorem tcvba_mem {T : Ty} : ∀ {xs : List BagEntry}, TCVBA A P T xs → ∀ {x k},
    BagEntry.BagEntry x k ∈ xs → TCVA A P T x
  | _, .cons h t, _, _, hx => by
    rcases List.mem_cons.1 hx with he | hx
    · cases he; exact h
    · exact tcvba_mem t hx

theorem tcvma_mem {K V : Ty} : ∀ {xs : List MapEntry}, TCVMA A P K V xs → ∀ {x w},
    MapEntry.MapEntry x w ∈ xs → TCVA A P K x ∧ TCVA A P V w
  | _, .cons h hv t, _, _, hx => by
    rcases List.mem_cons.1 hx with he | hx
    · cases he; exact ⟨h, hv⟩
    · exact tcvma_mem t hx

/-- Values of one type, which value equality compares. -/
def SameTyV (A : Ask) (P : Program) (a b : Value) : Prop := ∃ T, TCVA A P T a ∧ TCVA A P T b

theorem tcva_tuple_inv {T : Ty} {xs : List Value} (h : TCVA A P T (.TupleV xs)) :
    ∃ Ts, unrefTy T = .TupleType Ts ∧ TCVLA A P Ts xs := by
  obtain ⟨h, hn⟩ := tcva_to_unref T h
  generalize unrefTy T = U at h hn
  cases h with
  | base h => simp [baseV] at h
  | tuple h => exact ⟨_, rfl, h⟩
  | refine => exact absurd rfl (hn _ _ _)

theorem tcva_set_inv {T t : Ty} {xs : List Value} (h : TCVA A P T (.SetV t xs)) :
    ∃ E, unrefTy T = .SetType E ∧ ∀ x ∈ xs, TCVA A P E x := by
  obtain ⟨h, hn⟩ := tcva_to_unref T h
  generalize unrefTy T = U at h hn
  cases h with
  | base h => simp [baseV] at h
  | set h => exact ⟨_, rfl, fun x hx => tcvea_mem h hx⟩
  | refine => exact absurd rfl (hn _ _ _)

theorem tcva_bag_inv {T t : Ty} {xs : List BagEntry} (h : TCVA A P T (.BagV t xs)) :
    ∃ E, unrefTy T = .BagType E ∧ ∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P E x := by
  obtain ⟨h, hn⟩ := tcva_to_unref T h
  generalize unrefTy T = U at h hn
  cases h with
  | base h => simp [baseV] at h
  | bag h => exact ⟨_, rfl, fun x k hx => tcvba_mem h hx⟩
  | refine => exact absurd rfl (hn _ _ _)

theorem tcva_map_inv {T k t : Ty} {xs : List MapEntry} {d : Value} (h : TCVA A P T (.MapV k t xs d)) :
    ∃ K V, unrefTy T = .MapType K V ∧ TCVA A P V d ∧
      ∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x ∧ TCVA A P V w := by
  obtain ⟨h, hn⟩ := tcva_to_unref T h
  generalize unrefTy T = U at h hn
  cases h with
  | base h => simp [baseV] at h
  | map h hd => exact ⟨_, _, rfl, hd, fun x w hx => tcvma_mem h hx⟩
  | refine => exact absurd rfl (hn _ _ _)

theorem tcva_adt_inv {T : Ty} {c : Id} {t : List Ty} {xs : List Value} (h : TCVA A P T (.ADTV c t xs)) :
    ∃ s tps Fs, unrefTy T = .ADTType s tps ∧ ctorTys (pCs P) (pSs P) s tps c = some Fs ∧
      TCVLA A P (erase_all Fs) xs ∧ (sortEq (pSs P) s = true → EqEv P s tps Fs) ∧ t = tps := by
  obtain ⟨h, hn⟩ := tcva_to_unref T h
  generalize unrefTy T = U at h hn
  cases h with
  | base h => simp [baseV] at h
  | adt hF h heq hta => exact ⟨_, _, _, rfl, hF, h, heq, hta⟩
  | refine => exact absurd rfl (hn _ _ _)

theorem tcvla_zip : ∀ {Ts : List Ty} {xs ys : List Value}, TCVLA A P Ts xs → TCVLA A P Ts ys →
    ∀ x y, (x, y) ∈ xs.zip ys → SameTyV A P x y
  | _, _, _, .nil, _, _, _, h => by simp at h
  | _, _ :: _, _ :: _, .cons hx tx, .cons hy ty, x, y, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨_, hx, hy⟩
    · exact tcvla_zip tx ty x y h

theorem cmpClosed_sameTyV {P₁ : Program} : CmpClosed P₁ (SameTyV A P) where
  tuple xs ys := by
    rintro ⟨T, ha, hb⟩
    obtain ⟨Ts, hT, hx⟩ := tcva_tuple_inv ha
    obtain ⟨Ts', hT', hy⟩ := tcva_tuple_inv hb
    rw [hT] at hT'; cases hT'
    exact tcvla_zip hx hy
  set A' B' xs ys := by
    rintro ⟨T, ha, hb⟩
    obtain ⟨E, hT, hx⟩ := tcva_set_inv ha
    obtain ⟨E', hT', hy⟩ := tcva_set_inv hb
    rw [hT] at hT'; cases hT'
    have h : ∀ z ∈ xs ++ ys, TCVA A P E z := fun z hz => (List.mem_append.1 hz).elim (hx z) (hy z)
    exact fun x hx' y hy' => ⟨E, h x hx', h y hy'⟩
  bag A' B' xs ys := by
    rintro ⟨T, ha, hb⟩
    obtain ⟨E, hT, hx⟩ := tcva_bag_inv ha
    obtain ⟨E', hT', hy⟩ := tcva_bag_inv hb
    rw [hT] at hT'; cases hT'
    have h : ∀ z k, BagEntry.BagEntry z k ∈ xs ++ ys → TCVA A P E z := fun z k hz =>
      (List.mem_append.1 hz).elim (hx z k) (hy z k)
    exact fun x k y j hx' hy' => ⟨E, h x k hx', h y j hy'⟩
  mapKey A' B' C D xs d ys e := by
    rintro ⟨T, ha, hb⟩
    obtain ⟨K, V, hT, -, hx⟩ := tcva_map_inv ha
    obtain ⟨K', V', hT', -, hy⟩ := tcva_map_inv hb
    rw [hT] at hT'; cases hT'
    have h : ∀ z w, MapEntry.MapEntry z w ∈ xs ++ ys → TCVA A P K z := fun z w hz =>
      (List.mem_append.1 hz).elim (fun h => (hx z w h).1) (fun h => (hy z w h).1)
    exact fun x v y w hx' hy' => ⟨K, h x v hx', h y w hy'⟩
  mapVal A' B' C D xs d ys e := by
    rintro ⟨T, ha, hb⟩
    obtain ⟨K, V, hT, hd, hx⟩ := tcva_map_inv ha
    obtain ⟨K', V', hT', he, hy⟩ := tcva_map_inv hb
    rw [hT] at hT'; cases hT'
    intro a b ha' hb'
    refine ⟨V, ?_, ?_⟩
    · rcases ha' with rfl | ⟨x, hxa⟩
      · exact hd
      · exact (hx x a hxa).2
    · rcases hb' with rfl | ⟨y, hyb⟩
      · exact he
      · exact (hy y b hyb).2
  adt c tps xs tps' ys := by
    rintro ⟨T, ha, hb⟩ -
    obtain ⟨s, us, Fs, hT, hF, hx, -, -⟩ := tcva_adt_inv ha
    obtain ⟨s', us', Fs', hT', hF', hy, -, -⟩ := tcva_adt_inv hb
    rw [hT] at hT'; cases hT'
    rw [hF] at hF'; cases hF'
    exact tcvla_zip hx hy

end

/-! ## Values of type-checked closures in programs alike but for their tables -/

/-- `P'` has the data of `P`, and its tables accept those that `P` does. -/
def SameData (P P' : Program) : Prop :=
  pCs P = pCs P' ∧ pSs P = pSs P' ∧ ∀ GT, GTOk P GT → GTOk P' GT

section
variable {A : Ask} {P P' : Program}

theorem eqEv_prog (hpp : SameData P P') {s : Id} {tps Fs : List Ty} (h : EqEv P s tps Fs) :
    EqEv P' s tps Fs := by
  obtain ⟨hcs, hss, hgt⟩ := hpp
  obtain ⟨h1, GT, hGT, h2⟩ := h
  exact ⟨hcs ▸ hss ▸ h1, GT, hgt GT hGT, hss ▸ h2⟩

mutual
/-- Values of type-checked closures stay such values in a program of the same data, whose tables
accept those that the program does. -/
theorem tcva_prog (hpp : SameData P P') : ∀ {T : Ty} {v : Value}, TCVA A P T v → TCVA A P' T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvla_prog hpp h)
  | _, _, .adt (hA := h1) hF h heq hta =>
    .adt (hA := h1) (hpp.1 ▸ hpp.2.1 ▸ hF) (tcvla_prog hpp h)
      (fun he => eqEv_prog hpp (heq (hpp.2.1 ▸ he))) hta
  | _, _, .prop Γ hfv hbd hval => .prop Γ hfv hbd fun x T a hx ha => tcva_prog hpp (hval x T a hx ha)
  | _, _, .set (hA := h1) h hok => .set (hA := h1) (tcvea_prog hpp h) hok
  | _, _, .bag (hA := h1) h ht => .bag (hA := h1) (tcvba_prog hpp h) ht
  | _, _, .map (hA := h1) h hd hok => .map (hA := h1) (tcvma_prog hpp h) (tcva_prog hpp hd) hok
  | _, _, .refine h => .refine (tcva_prog hpp h)
  | _, _, .clo (hA := _) GT hGT σ Γ hb' hbd hval hag =>
    .clo (hA := ⟨(‹Asked (CloAsk A _ _ _)›).out⟩) GT (hpp.2.2 GT hGT) σ Γ (hpp.1 ▸ hpp.2.1 ▸ hb') hbd
      (fun x T a hx ha => tcva_prog hpp (hval x T a hx ha)) hag
theorem tcvla_prog (hpp : SameData P P') :
    ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → TCVLA A P' Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_prog hpp h) (tcvla_prog hpp t)
theorem tcvea_prog (hpp : SameData P P') :
    ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → TCVEA A P' T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_prog hpp h) (tcvea_prog hpp t)
theorem tcvba_prog (hpp : SameData P P') :
    ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → TCVBA A P' T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_prog hpp h) (tcvba_prog hpp t)
theorem tcvma_prog (hpp : SameData P P') :
    ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → TCVMA A P' K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcva_prog hpp h) (tcva_prog hpp hv) (tcvma_prog hpp t)
end

end

/-! ## Values of types without closures in programs alike but for their tables -/

/-- A class `S` of types without functions and propositions, closed under the types of the parts
of their values in `P`, at whose sorts with an equality `P'` has the equality of `P`. -/
structure PlainIn (P P' : Program) (S : Ty → Prop) : Prop where
  cs : pCs P = pCs P'
  ss : pSs P = pSs P'
  tuple : ∀ Ts, S (.TupleType Ts) → ∀ T ∈ Ts, S T
  set : ∀ T, S (.SetType T) → S T
  bag : ∀ T, S (.BagType T) → S T
  map : ∀ K V, S (.MapType K V) → S K ∧ S V
  refine : ∀ x T p, S (.RefinementType x T p) → S T
  adt : ∀ s tps c Fs, S (.ADTType s tps) → ctorTys (pCs P) (pSs P) s tps c = some Fs →
    ∀ F ∈ erase_all Fs, S F
  noFn : ∀ Ts U, ¬ S (.FunctionType Ts U)
  noProp : ¬ S .PropType
  eqEv : ∀ s tps Fs, S (.ADTType s tps) → sortEq (pSs P) s = true → EqEv P s tps Fs → EqEv P' s tps Fs

/-- Two tables that programs of the same functions accept give the instances of a function the
same types, up to erasure. -/
theorem findInst_sig_progs {P P' : Program} (hfs : progFuns P = progFuns P')
    {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (hGT' : GTOk P' GT') {g : Id}
    {tps Ts Ts' : List Ty} {U U' : Ty} (h : findInst GT g tps = some (Ts, U))
    (h' : findInst GT' g tps = some (Ts', U')) : erase_all Ts = erase_all Ts' ∧ erase U = erase U' := by
  obtain ⟨q, hq, hq1, e1, e2⟩ := findInst_some' h
  obtain ⟨q', hq', e3, e1', e2'⟩ := findInst_some' h'
  obtain ⟨nm, tparams, ids, pts, r, body, hl, -, ⟨ht, hu, -⟩, -⟩ := hGT.fn hq hq1
  obtain ⟨nm', tparams', ids', pts', r', body', hl', -, ⟨ht', hu', -⟩, -⟩ := hGT'.fn hq' e3
  rw [← hfs, hl] at hl'
  cases hl'
  rw [e2] at ht hu; rw [e2'] at ht' hu'
  simp only at ht ht' hu hu'
  have hr := erase_all_esubst_zip tparams q.2.1 [r]
  have hr' := erase_all_esubst_zip tparams q'.2.1 [r]
  simp only [List.map, erase_all, List.cons.injEq, and_true] at hr hr'
  refine ⟨?_, ?_⟩
  · rw [ht, ht', erase_all_esubst_zip, erase_all_esubst_zip tparams q'.2.1, e1, e1']
  · rw [hu, hu', hr, hr', e1, e1']

/-- The equality of a sort carries over to a program of the same data and functions that has a
table with an instance of the equality. -/
theorem eqEv_of_table {P P' : Program} (hfs : progFuns P = progFuns P') (hcs : pCs P = pCs P')
    (hss : pSs P = pSs P') {s : Id} {tps Fs : List Ty}
    (hT : ∀ nm tparams inv f, lookup_sort (pSs P) s = .Ok (.Sort nm tparams inv (some f)) →
      ∃ GT', GTOk P' GT' ∧ (findInst GT' f tps).isSome)
    (h : EqEv P s tps Fs) : EqEv P' s tps Fs := by
  obtain ⟨h1, GT, hGT, h2⟩ := h
  refine ⟨hcs ▸ hss ▸ h1, ?_⟩
  unfold eqOk at h2
  split at h2
  · rename_i nm tparams inv hsr
    exact ⟨[], gtOk_nil, by unfold eqOk; rw [← hss, hsr]⟩
  · rename_i nm tparams inv f hsr
    obtain ⟨GT', hGT', hi⟩ := hT nm tparams inv f hsr
    obtain ⟨⟨Ts', B'⟩, hf'⟩ := Option.isSome_iff_exists.1 hi
    split at h2
    · rename_i Ts B hf
      obtain ⟨e1, e2⟩ := findInst_sig_progs hfs hGT hGT' hf hf'
      refine ⟨GT', hGT', ?_⟩
      unfold eqOk
      rw [← hss, hsr]
      simp only [hf']
      rw [← e1, ← e2]; exact h2
    · cases h2
  · cases h2

section
variable {A : Ask} {P P' : Program} {S : Ty → Prop}

mutual
/-- Values of the types of a class `PlainIn` stay values of type-checked closures, in `P'`. -/
theorem tcva_plainIn (hS : PlainIn P P' S) : ∀ {T : Ty} {v : Value}, S T → TCVA A P T v → TCVA A P' T v
  | _, _, _, .base h => .base h
  | _, _, hT, .tuple h => .tuple (tcvla_plainIn hS (hS.tuple _ hT) h)
  | _, _, hT, .adt (hA := h1) hF h heq hta =>
    .adt (hA := h1) (hS.cs ▸ hS.ss ▸ hF) (tcvla_plainIn hS (hS.adt _ _ _ _ hT hF) h)
      (fun he => hS.eqEv _ _ _ hT (hS.ss ▸ he) (heq (hS.ss ▸ he))) hta
  | _, _, hT, .prop .. => absurd hT hS.noProp
  | _, _, hT, .set (hA := h1) h hok => .set (hA := h1) (tcvea_plainIn hS (hS.set _ hT) h) hok
  | _, _, hT, .bag (hA := h1) h ht => .bag (hA := h1) (tcvba_plainIn hS (hS.bag _ hT) h) ht
  | _, _, hT, .map (hA := h1) h hd hok =>
    .map (hA := h1) (tcvma_plainIn hS (hS.map _ _ hT).1 (hS.map _ _ hT).2 h)
      (tcva_plainIn hS (hS.map _ _ hT).2 hd) hok
  | _, _, hT, .refine h => .refine (tcva_plainIn hS (hS.refine _ _ _ hT) h)
  | _, _, hT, .clo (hA := _) .. => absurd hT (hS.noFn _ _)
theorem tcvla_plainIn (hS : PlainIn P P' S) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, S T) → TCVLA A P Ts xs → TCVLA A P' Ts xs
  | _, _, _, .nil => .nil
  | _, _, hT, .cons h t => .cons (tcva_plainIn hS (hT _ List.mem_cons_self) h)
      (tcvla_plainIn hS (fun T hm => hT T (List.mem_cons_of_mem _ hm)) t)
theorem tcvea_plainIn (hS : PlainIn P P' S) :
    ∀ {T : Ty} {xs : List Value}, S T → TCVEA A P T xs → TCVEA A P' T xs
  | _, _, _, .nil => .nil
  | _, _, hT, .cons h t => .cons (tcva_plainIn hS hT h) (tcvea_plainIn hS hT t)
theorem tcvba_plainIn (hS : PlainIn P P' S) :
    ∀ {T : Ty} {xs : List BagEntry}, S T → TCVBA A P T xs → TCVBA A P' T xs
  | _, _, _, .nil => .nil
  | _, _, hT, .cons h t => .cons (tcva_plainIn hS hT h) (tcvba_plainIn hS hT t)
theorem tcvma_plainIn (hS : PlainIn P P' S) :
    ∀ {K V : Ty} {xs : List MapEntry}, S K → S V → TCVMA A P K V xs → TCVMA A P' K V xs
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, hV, .cons h hv t => .cons (tcva_plainIn hS ‹_› h) (tcva_plainIn hS hV hv) (tcvma_plainIn hS ‹_› hV t)
end

end

/-! ## The questions on values agree from the unguarded agreement below -/

section
variable {A : Ask} {P Pu P₁ P₂ : Program} {O₁ O₂ : Oracle} {n : Int} [EvalAdmits A Pu]

theorem sort_equality_alike {P Q : Program} (h : AlikeBut P Q) (c : Id) :
    sort_equality P c = sort_equality Q c := by
  obtain ⟨fs, cs, ss, is, is', eq, ft, rfl, rfl⟩ := alikeBut_cases h
  rfl

/-- Values of `P` at the data types of sorts with an equality are values of `Pu`: what
`opsAgreeAt_of_evAgree` asks of `Pu`, where the sorts' equalities are evaluated. -/
def EqTyIn (A : Ask) (P Pu : Program) : Prop :=
  ∀ T v, (∃ s tps, unrefTy T = .ADTType s tps ∧ sortEq (pSs P) s = true) → TCVA A P T v → TCVA A Pu T v

theorem EqTyIn.of_all {A : Ask} {P Pu : Program} (h : ∀ T v, TCVA A P T v → TCVA A Pu T v) :
    EqTyIn A P Pu := fun T v _ hv => h T v hv

/-- `EqTyIn` from a class `PlainIn` that has the data types of the sorts with an equality. -/
theorem eqTyIn_of_plain {A : Ask} {P P' : Program} {S : Ty → Prop} (hS : PlainIn P P' S)
    (hEq : ∀ T s tps, unrefTy T = .ADTType s tps → sortEq (pSs P) s = true → S T) : EqTyIn A P P' :=
  fun T _ ⟨s, tps, hT, hs⟩ hv => tcva_plainIn hS (hEq T s tps hT hs) hv

/-- The equalities of sorts agree on values of their types, by the agreement of the unguarded
evaluation below. -/
theorem ag_sortEq_call (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂)
    (hpred : 0 < n → EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ (n - 1)) :
    ∀ c f tps x d tps' y, sort_equality P₁ c = some f →
      SameTyV A Pu (.ADTV c tps [x]) (.ADTV d tps' [y]) →
      Ag (call O₁ P₁ false n f tps [] [x, y]) (fun m => call O₂ P₂ false m f tps [] [x, y]) := by
  rintro c f tps x d tps' y hf ⟨T, ha, hb⟩
  obtain ⟨s, us, Fc, hT, hFc, hx, hEc, rfl⟩ := tcva_adt_inv ha
  obtain ⟨s', tps', Fd, hT', hFd, hy, hEd, -⟩ := tcva_adt_inv hb
  rw [hT] at hT'; cases hT'
  have hf' : sort_equality Pu c = some f := by rwa [sort_equality_alike hu₁]
  have hse := sortEq_of_ctorTys hFc hf'
  obtain ⟨-, GT, hGT, hok⟩ := hEc hse
  obtain ⟨-, GT', hGT', hok'⟩ := hEd hse
  obtain ⟨nm, tparams, inv, hsr⟩ := sortFn_of_ctorTys hFc hf'
  simp only [eqOk, hsr] at hok hok'
  rcases hfi : findInst GT f tps with _ | ⟨Ts, B⟩ <;>
    simp only [hfi, Bool.false_eq_true, Bool.and_eq_true, tysSame] at hok
  rcases hfi' : findInst GT' f tps with _ | ⟨Ts', B'⟩ <;>
    simp only [hfi', Bool.false_eq_true, Bool.and_eq_true, tysSame] at hok'
  have hTs := ebeqs_sound hok.2
  have hFcd : erase_all Fc = erase_all Fd :=
    append_self_inj (hTs.symm.trans ((findInst_params hGT hGT' hfi hfi').trans (ebeqs_sound hok'.2)))
  rw [← hFcd] at hy
  have htd : erase_all (Intended.resolveA [] tps) = tps := by
    obtain ⟨q, -, -, e, -⟩ := findInst_some' hfi
    rw [Inox.QEquiv.resolveA_nil, ← e, erase_all_erase_all]
  generalize erase_all Fc = Ec at hx hy hTs
  cases hx with
  | cons hx0 t =>
    cases t
    cases hy with
    | cons hy0 t' =>
      intro hne
      simp only [call_false_unguarded] at hne ⊢
      exact ev_call (A := A) (P := Pu) (Q := fun _ => True) (O₁ := O₁.unguarded) (O₂ := O₂.unguarded)
        (h₁ := hu₁) (h₂ := hu₂) (hQ := asmsIn_true A Pu) (hpred := hpred) (hGT := hGT) hfi tps []
        (by rw [hTs]; exact .cons hx0 (.cons hy0 .nil)) (fun tparams => tyAgree_bind_nil tparams tps) htd hne

/-- The questions on values agree at the fuel `n`, given that the unguarded evaluation agrees below
it, at values typed in `Pu`; the assumptions agree by `hah` and `haf`. -/
theorem opsAgreeAt_of_evAgree {Q : Expr → Prop} (h₁ : O₁.SoundRest) (h₂ : O₂.SoundRest)
    (hr : O₁.resolve = O₂.resolve) (hra : O₁.resolve_all = O₂.resolve_all)
    (hP₁ : AlikeBut P P₁) (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂) (hPu : EqTyIn A P Pu)
    (hpred : 0 < n → EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ (n - 1))
    (hah : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
      O₁.assumption_holds P₁ env e = true → O₂.assumption_holds P₂ env e = true)
    (haf : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
      O₁.assumption_holds P₁ env e = false → O₁.assumption_fails P₁ env e = true →
        O₂.assumption_holds P₂ env e = false ∧ O₂.assumption_fails P₂ env e = true) :
    OpsAgreeAt A P Q O₁ P₁ O₂ P₂ n := by
  have hse : ∀ c, sort_equality P₁ c = sort_equality P₂ c := fun c =>
    (sort_equality_alike hu₁ c).symm.trans (sort_equality_alike hu₂ c)
  have VE : ∀ T a b, TCVA A P T a → TCVA A P T b → VeAg O₁ P₁ n O₂ P₂ a b := fun T a b ha hb =>
    ag_value_eq h₁ h₂ cmpClosed_sameTyV (by rw [hu₁, hu₂]; cases Pu; rfl) (by rw [hu₁, hu₂]; cases Pu; rfl)
      hse (fun c f tps x d tps' y hf ⟨T, ha, hb⟩ => by
        obtain ⟨s, us, Fc, hT, hFc, -, -, -⟩ := tcva_adt_inv ha
        have hf' : sort_equality P c = some f := by rwa [sort_equality_alike hP₁]
        have hs : ∃ s tps, unrefTy T = .ADTType s tps ∧ sortEq (pSs P) s = true :=
          ⟨s, us, hT, sortEq_of_ctorTys hFc hf'⟩
        exact ag_sortEq_call hu₁ hu₂ hpred c f tps x d tps' y hf
          ⟨T, hPu T _ hs ha, hPu T _ hs hb⟩) (sizeOf a + sizeOf b + 1)
      a b (by omega) (by omega) ⟨T, ha, hb⟩
  exact {
    resolve := hr
    resolve_all := hra
    value_eq := fun T a b ha hb => VE T a b ha hb
    set_contains := fun T xs a hx ha => ag_set_contains h₁ h₂ fun x hx' => VE T x a (hx x hx') ha
    subset := fun T xs ys hx hy => ag_subset h₁ h₂ fun x hx' y hy' => VE T y x (hy y hy') (hx x hx')
    bag_get := fun T xs a hx ha => ag_bag_get h₁ h₂ fun x k hx' => VE T x a (hx x k hx') ha
    map_get := fun K V xs k d hx hk _ => ag_map_get h₁ h₂ fun x v hx' => VE K x k (hx x v hx').1 hk
    assumption_holds := hah
    assumption_fails := haf }

/-- `opsAgreeAt_of_evAgree` where no assumption is asked, as `AgreeSteps.opsU` asks. -/
theorem opsAgreeAt_false (h₁ : O₁.SoundRest) (h₂ : O₂.SoundRest)
    (hr : O₁.resolve = O₂.resolve) (hra : O₁.resolve_all = O₂.resolve_all)
    (hP₁ : AlikeBut P P₁) (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂) (hPu : EqTyIn A P Pu)
    (hpred : 0 < n → EvAgree A Pu (fun _ => True) O₁.unguarded P₁ O₂.unguarded P₂ (n - 1)) :
    OpsAgreeAt A P (fun _ => False) O₁ P₁ O₂ P₂ n :=
  opsAgreeAt_of_evAgree h₁ h₂ hr hra hP₁ hu₁ hu₂ hPu hpred (fun _ _ h => h.elim) (fun _ _ h => h.elim)

/-- **The steps of the agreement where no assumption is asked**: the questions agree by
`opsAgreeAt_false`, so only the interpretations are left to agree. -/
theorem agreeSteps_of (h₁ : O₁.SoundRest) (h₂ : O₂.SoundRest)
    (hr : O₁.resolve = O₂.resolve) (hra : O₁.resolve_all = O₂.resolve_all)
    (hP₁ : AlikeBut P P₁) (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂) (hPu : EqTyIn A P Pu)
    (hI : ∀ n, EvAgreeBelow A P Pu (fun _ => False) O₁ P₁ O₂ P₂ n → InterpsAgreeAt A P O₁ P₁ O₂ P₂ n)
    (hIU : ∀ n, EvAgreeBelow A P Pu (fun _ => False) O₁ P₁ O₂ P₂ n →
      InterpsAgreeAt A Pu O₁.unguarded P₁ O₂.unguarded P₂ n) :
    AgreeSteps A P Pu (fun _ => False) O₁ P₁ O₂ P₂ where
  ops _ hpred := opsAgreeAt_false h₁ h₂ hr hra hP₁ hu₁ hu₂ hPu hpred
  opsU _ hpred := opsAgreeAt_false h₁ h₂ hr hra hu₁ hu₁ hu₂ (EqTyIn.of_all fun _ _ h => h) hpred
  interps := hI
  interpsU := hIU

/-- `agreeSteps_of` between two sets of answers of one oracle. -/
theorem agreeSteps_withAnswers {O : Oracle} (hO : O.SoundRest) (qa qa' : Question → Bool)
    (hP₁ : AlikeBut P P₁) (hu₁ : AlikeBut Pu P₁) (hu₂ : AlikeBut Pu P₂) (hPu : EqTyIn A P Pu)
    (hI : ∀ n, EvAgreeBelow A P Pu (fun _ => False) (O.withAnswers qa) P₁ (O.withAnswers qa') P₂ n →
      InterpsAgreeAt A P (O.withAnswers qa) P₁ (O.withAnswers qa') P₂ n)
    (hIU : ∀ n, EvAgreeBelow A P Pu (fun _ => False) (O.withAnswers qa) P₁ (O.withAnswers qa') P₂ n →
      InterpsAgreeAt A Pu (O.withAnswers qa).unguarded P₁ (O.withAnswers qa').unguarded P₂ n) :
    AgreeSteps A P Pu (fun _ => False) (O.withAnswers qa) P₁ (O.withAnswers qa') P₂ :=
  agreeSteps_of (Oracle.soundRest_withAnswers hO qa) (Oracle.soundRest_withAnswers hO qa') rfl rfl
    hP₁ hu₁ hu₂ hPu hI hIU

end

end Inox.Joined
