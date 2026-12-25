/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.StepIn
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
# Runs that follow each other, and values before and after a step

`Sim S R r g` compares a run (`r`) with the runs `g` of another term with enough fuel: a value of
the first is related by `R` to the value of the second, and, where `S` asks for it, the second gets
stuck where the first does. Nothing is said of a run without enough fuel, so the terms may diverge.

`VR` relates the values of a term with those that it has after a step at any position of it: they
are the same up to closures whose bodies are the same, or differ by a step (`XR`), in environments
of related values. The operations on sets, bags and maps, and the equality of values, give related
values related results (`sim_value_eq` and the lemmas after it), at values of any types.
-/

namespace Inox.Joined.Follow

open Inox.Semantics Inox.Bridge
open Inox.Simplified (Fact)

/-- The runs `g` follow `r`: to a value related to the one of `r`, and, given `S`, they get stuck
where it does. -/
def Sim {α β : Type} (S : Prop) (R : α → β → Prop) (r : Result α) (g : Int → Result β) : Prop :=
  (∀ a, r = .Ok a → ∃ N b, R a b ∧ ∀ m, N ≤ m → g m = .Ok b) ∧
    (S → r = .Stuck → ∃ N, ∀ m, N ≤ m → g m = .Stuck)

section
variable {α β γ δ : Type} {S : Prop} {R : α → β → Prop} {Q : γ → δ → Prop}

theorem Sim.oof {g : Int → Result β} : Sim S R (.OutOfFuel : Result α) g :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem Sim.ok {a : α} {b : β} (h : R a b) : Sim S R (.Ok a) (fun _ => .Ok b) :=
  ⟨fun _ e => by cases e; exact ⟨0, b, h, fun _ _ => rfl⟩, fun _ e => (by cases e)⟩

theorem Sim.stuck : Sim S R (.Stuck : Result α) (fun _ => (.Stuck : Result β)) :=
  ⟨fun _ e => by (cases e), fun _ _ => ⟨0, fun _ _ => rfl⟩⟩

theorem Sim.no (h : ¬S) {g : Int → Result β} : Sim S R (.Stuck : Result α) g :=
  ⟨fun _ e => by (cases e), fun hS => absurd hS h⟩

/-- The same result on both sides. -/
theorem Sim.const {R : α → α → Prop} (h : ∀ a, R a a) (r : Result α) : Sim S R r (fun _ => r) :=
  ⟨fun a e => ⟨0, a, h a, fun _ _ => e⟩, fun _ e => ⟨0, fun _ _ => e⟩⟩

/-- Runs that are the same with enough fuel. -/
theorem Sim.late {r : Result α} {g g' : Int → Result β} (N : Int) (h : ∀ m, N ≤ m → g m = g' m)
    (hs : Sim S R r g') : Sim S R r g := by
  refine ⟨fun a e => ?_, fun hS e => ?_⟩
  · obtain ⟨M, b, hb, hM⟩ := hs.1 a e
    exact ⟨max N M, b, hb, fun m hm => (h m (by omega)).trans (hM m (by omega))⟩
  · obtain ⟨M, hM⟩ := hs.2 hS e
    exact ⟨max N M, fun m hm => (h m (by omega)).trans (hM m (by omega))⟩

theorem Sim.imp {R' : α → β → Prop} {r : Result α} {g : Int → Result β} (h : Sim S R r g)
    (hR : ∀ a b, r = .Ok a → R a b → R' a b) : Sim S R' r g :=
  ⟨fun a e => let ⟨N, b, hb, hN⟩ := h.1 a e; ⟨N, b, hR a b e hb, hN⟩, h.2⟩

/-- The ways that a run goes, and the runs that follow it. -/
theorem Sim.split {r : Result α} {g : Int → Result β} (h : Sim S R r g) :
    (∃ a b N, r = .Ok a ∧ R a b ∧ ∀ m, N ≤ m → g m = .Ok b) ∨
      (∃ N, r = .Stuck ∧ ∀ m, N ≤ m → g m = .Stuck) ∨ r = .OutOfFuel ∨ (r = .Stuck ∧ ¬S) := by
  cases r with
  | Ok a => obtain ⟨N, b, hb, hN⟩ := h.1 a rfl; exact .inl ⟨a, b, N, rfl, hb, hN⟩
  | Stuck =>
    by_cases hS : S
    · obtain ⟨N, hN⟩ := h.2 hS rfl; exact .inr (.inl ⟨N, rfl, hN⟩)
    · exact .inr (.inr (.inr ⟨rfl, hS⟩))
  | OutOfFuel => exact .inr (.inr (.inl rfl))
end

/-- Follows the runs of a part of the term: where it has the values `a` and `b`, related by `hab`,
the goal is what the term does with them. -/
macro "follow " h:term " with " a:ident b:ident N:ident hab:ident hr:ident hg:ident : tactic =>
  `(tactic| (
    try dsimp only
    rcases Sim.split $h with ⟨$a, $b, $N, $hr, $hab, $hg⟩ | ⟨N1, hr1, hg1⟩ | hr1 | ⟨hr1, hS1⟩
    rotate_left
    · rw [hr1]
      exact Sim.late N1 (fun m hm => by rw [hg1 m hm]) Sim.stuck
    · rw [hr1]; exact Sim.oof
    · rw [hr1]; exact Sim.no hS1
    rw [$hr:ident]
    refine Sim.late $N (fun m hm => by rw [$hg:ident m hm]) ?_
    dsimp only))

/-! ## The operations on collections -/

section
variable {O : Oracle} {P : Program} {S : Prop} {R T : Value → Value → Prop} (hO : O.SoundRest)
  {n : Int}

/-- The equality of values follows from related values, at the values smaller than `s`. -/
def SimEq (O : Oracle) (P : Program) (S : Prop) (R : Value → Value → Prop) (n : Int) (s : Nat) :
    Prop :=
  ∀ a b a' b', sizeOf a < s → sizeOf b < s → R a a' → R b b' →
    Sim S Eq (O.value_eq P n a b) (fun m => O.value_eq P m a' b')

variable {s : Nat} (HV : SimEq O P S R n s)
include hO HV

theorem sim_set_contains {v v' : Value} (hv : sizeOf v < s) (hvv : R v v') :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, sizeOf x < s) → RL R xs xs' →
    Sim S Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v')
  | _, _, _, .nil => by simp only [hO.set_contains]; exact .const (fun _ => rfl) _
  | x :: _, x' :: _, hsx, .cons hx tx => by
    have ih := sim_set_contains hv hvv (fun z hz => hsx z (.tail _ hz)) tx
    rw [hO.set_contains]
    refine Sim.late 0 (fun m _ => by rw [hO.set_contains]) ?_
    follow HV x v x' v' (hsx x (.head _)) hv hx hvv with a b N hab hr hg
    subst hab
    split
    · exact .const (fun _ => rfl) _
    · exact ih

theorem sim_subset {ys ys' : List Value} (hsy : ∀ y ∈ ys, sizeOf y < s) (hy : RL R ys ys') :
    ∀ {xs xs' : List Value}, (∀ x ∈ xs, sizeOf x < s) → RL R xs xs' →
    Sim S Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys')
  | _, _, _, .nil => by simp only [hO.subset]; exact .const (fun _ => rfl) _
  | x :: _, x' :: _, hsx, .cons hx tx => by
    have ih := sim_subset hsy hy (fun z hz => hsx z (.tail _ hz)) tx
    rw [hO.subset]
    refine Sim.late 0 (fun m _ => by rw [hO.subset]) ?_
    follow sim_set_contains hO HV (hsx x (.head _)) hx hsy hy with a b N hab hr hg
    subst hab
    split
    · exact ih
    · exact .const (fun _ => rfl) _

theorem sim_bag_get {v v' : Value} (hv : sizeOf v < s) (hvv : R v v') :
    ∀ {xs xs' : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s) → RB R xs xs' →
    Sim S Eq (O.bag_get P n xs v) (fun m => O.bag_get P m xs' v')
  | _, _, _, .nil => by simp only [hO.bag_get]; exact .const (fun _ => rfl) _
  | .BagEntry x k :: _, .BagEntry x' _ :: _, hsx, .cons hx tx => by
    have ih := sim_bag_get hv hvv (fun z j hz => hsx z j (.tail _ hz)) tx
    rw [hO.bag_get]
    refine Sim.late 0 (fun m _ => by rw [hO.bag_get]) ?_
    follow HV x v x' v' (hsx x k (.head _)) hv hx hvv with a b N hab hr hg
    subst hab
    split
    · exact .const (fun _ => rfl) _
    · exact ih

theorem sim_sub_bag {ys ys' : List BagEntry} (hsy : ∀ y k, BagEntry.BagEntry y k ∈ ys → sizeOf y < s)
    (hy : RB R ys ys') :
    ∀ {xs xs' : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → sizeOf x < s) → RB R xs xs' →
    Sim S Eq (O.sub_bag P n xs ys) (fun m => O.sub_bag P m xs' ys')
  | _, _, _, .nil => by simp only [hO.sub_bag]; exact .const (fun _ => rfl) _
  | .BagEntry x k :: _, .BagEntry x' _ :: _, hsx, .cons hx tx => by
    have ih := sim_sub_bag hsy hy (fun z j hz => hsx z j (.tail _ hz)) tx
    rw [hO.sub_bag]
    refine Sim.late 0 (fun m _ => by rw [hO.sub_bag]) ?_
    follow sim_bag_get hO HV (hsx x k (.head _)) hx hsy hy with a b N hab hr hg
    subst hab
    split
    · exact ih
    · exact .const (fun _ => rfl) _

theorem sim_map_get {k k' d d' : Value} (hk : sizeOf k < s) (hkk : R k k') (hd : T d d') :
    ∀ {xs xs' : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s) → RM R T xs xs' →
    Sim S T (O.map_get P n xs k d) (fun m => O.map_get P m xs' k' d')
  | _, _, _, .nil => by simp only [hO.map_get]; exact .ok hd
  | .MapEntry x v :: _, .MapEntry x' _ :: _, hsx, .cons hx hv tx => by
    have ih := sim_map_get hk hkk hd (fun z j hz => hsx z j (.tail _ hz)) tx
    rw [hO.map_get]
    refine Sim.late 0 (fun m _ => by rw [hO.map_get]) ?_
    follow HV x k x' k' (hsx x v (.head _)) hk hx hkk with a b N hab hr hg
    subst hab
    split
    · exact .ok hv
    · exact ih

theorem sim_same_entries (HT : SimEq O P S T n s) {xs xs' ys ys' : List MapEntry} {d d' e e' : Value}
    (hsx : ∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s ∧ sizeOf v < s)
    (hsy : ∀ x v, MapEntry.MapEntry x v ∈ ys → sizeOf x < s ∧ sizeOf v < s)
    (hsd : sizeOf d < s) (hse : sizeOf e < s) (hx : RM R T xs xs') (hy : RM R T ys ys')
    (hd : T d d') (he : T e e') :
    ∀ {ks ks' : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ ks → sizeOf x < s) → RM R T ks ks' →
    Sim S Eq (O.same_entries P n ks xs d ys e) (fun m => O.same_entries P m ks' xs' d' ys' e')
  | _, _, _, .nil => by simp only [hO.same_entries]; exact .const (fun _ => rfl) _
  | .MapEntry k w :: _, .MapEntry k' _ :: _, hsk, .cons hk hv tk => by
    have ih := sim_same_entries HT hsx hsy hsd hse hx hy hd he (fun z j hz => hsk z j (.tail _ hz)) tk
    have hk1 := hsk k w (.head _)
    rw [hO.same_entries]
    refine Sim.late 0 (fun m _ => by rw [hO.same_entries]) ?_
    have small : ∀ {zs : List MapEntry} {c a : Value},
        (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < s ∧ sizeOf v < s) → sizeOf c < s →
        O.map_get P n zs k c = .Ok a → sizeOf a < s := fun hz hc h =>
      (map_get_val hO h).elim (fun e => e ▸ hc) fun ⟨x, hx⟩ => (hz x _ hx).2
    follow sim_map_get hO HV hk1 hk hd (fun x v h => (hsx x v h).1) hx with a a' N1 ha hr1 hg1
    follow sim_map_get hO HV hk1 hk he (fun x v h => (hsy x v h).1) hy with b b' N2 hb hr2 hg2
    follow HT a b a' b' (small hsx hsd hr1) (small hsy hse hr2) ha hb with c c' N3 hc hr3 hg3
    subst hc
    follow ih with f f' N4 hf hr4 hg4
    subst hf
    exact .ok rfl

theorem sim_distinct_keys : ∀ {es es' : List MapEntry} {acc acc' : List Value},
    (∀ x v, MapEntry.MapEntry x v ∈ es → sizeOf x < s) → (∀ x ∈ acc, sizeOf x < s) →
    RM R T es es' → RL R acc acc' →
    Sim S Eq (distinct_keys O P n acc es) (fun m => distinct_keys O P m acc' es')
  | _, _, _, _, _, _, .nil, _ => by simp only [distinct_keys]; exact .const (fun _ => rfl) _
  | .MapEntry k w :: _, .MapEntry k' _ :: _, acc, acc', hse, hsa, .cons hk _ te, ha => by
    have ih := sim_distinct_keys (fun z j hz => hse z j (.tail _ hz)) hsa te ha
    have ih' := sim_distinct_keys (fun z j hz => hse z j (.tail _ hz))
      (List.forall_mem_cons.mpr ⟨hse k w (.head _), hsa⟩) te (.cons hk ha)
    rw [distinct_keys]
    refine Sim.late 0 (fun m _ => by rw [distinct_keys]) ?_
    follow sim_set_contains hO HV (hse k w (.head _)) hk hsa ha with a b N hab hr hg
    subst hab
    split
    · exact ih
    · follow ih' with c c' N' hc hr' hg'
      subst hc
      exact .ok rfl

/-- Whether the keys of two maps cover their type follows from related keys. -/
theorem sim_keys_cover (t : Ty) {xs xs' ys ys' : List MapEntry}
    (hsx : ∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s)
    (hsy : ∀ x v, MapEntry.MapEntry x v ∈ ys → sizeOf x < s) (hx : RM R T xs xs') (hy : RM R T ys ys') :
    Sim S Eq (keys_cover O P n t xs ys) (fun m => keys_cover O P m t xs' ys') := by
  have happ : RM R T (append_entries xs ys) (append_entries xs' ys') := by
    clear hsx
    induction hx with
    | nil => exact hy
    | cons h h' _ ih => exact .cons h h' ih
  have hsz : ∀ {xs : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs → sizeOf x < s) →
      ∀ x v, MapEntry.MapEntry x v ∈ append_entries xs ys → sizeOf x < s := by
    intro xs hsx
    induction xs with
    | nil => exact hsy
    | cons e _ ih =>
      intro x v h
      rcases List.mem_cons.mp h with h | h
      · exact hsx x v (h ▸ .head _)
      · exact ih (fun z j hz => hsx z j (.tail _ hz)) x v h
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keys_cover]
  split
  · exact .ok rfl
  · follow sim_distinct_keys hO HV (hsz hsx) (acc := []) (fun _ h => by cases h) happ .nil with a b N hab hr hg
    subst hab
    exact .const (fun _ => rfl) _

end

section
variable {O : Oracle} {P : Program} {S : Prop} {R T : Value → Value → Prop} (hO : O.SoundRest)
  {n : Int} (HV : ∀ s, SimEq O P S R n s) (hF : ∀ {a b}, R a b → contains_function b = contains_function a)

theorem rl_without (hF : ∀ {a b}, R a b → contains_function b = contains_function a) :
    ∀ {xs ys : List Value}, RL R xs ys → RL R (without_functions xs) (without_functions ys)
  | _, _, .nil => .nil
  | _, _, .cons h t => by
    rw [without_functions, without_functions, hF h]
    split
    · exact rl_without hF t
    · exact .cons h (rl_without hF t)

/-- The equality gives the related values of a list and a value related results. -/
theorem in_list {xs : List Value} {v : Value} :
    (∀ x ∈ xs, sizeOf x < sizeOf xs + sizeOf v + 1) ∧ sizeOf v < sizeOf xs + sizeOf v + 1 :=
  ⟨fun x hx => by have := List.sizeOf_lt_of_mem hx; omega, by omega⟩

include hO HV

theorem sim_contains {xs xs' : List Value} {v v' : Value} (hx : RL R xs xs') (hv : R v v') :
    Sim S Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v') :=
  sim_set_contains hO (HV _) in_list.2 hv in_list.1 hx

theorem sim_subset' {xs xs' ys ys' : List Value} (hx : RL R xs xs') (hy : RL R ys ys') :
    Sim S Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys') :=
  sim_subset hO (HV (sizeOf xs + sizeOf ys))
    (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega) hy
    (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hx

theorem sim_get {xs xs' : List BagEntry} {v v' : Value} (hx : RB R xs xs') (hv : R v v') :
    Sim S Eq (O.bag_get P n xs v) (fun m => O.bag_get P m xs' v') :=
  sim_bag_get hO (HV (sizeOf xs + sizeOf v + 1)) (by omega) hv (fun x k h => by
    have := List.sizeOf_lt_of_mem h; simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega) hx

theorem sim_map_get' {xs xs' : List MapEntry} {k k' d d' : Value} (hx : RM R T xs xs') (hk : R k k')
    (hd : T d d') : Sim S T (O.map_get P n xs k d) (fun m => O.map_get P m xs' k' d') :=
  sim_map_get hO (HV (sizeOf xs + sizeOf k + 1)) (by omega) hk hd (fun x k h => by
    have := List.sizeOf_lt_of_mem h; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega) hx

theorem sim_set_filter {ys ys' : List Value} (hy : RL R ys ys') {keep : Bool} :
    ∀ {xs xs' : List Value}, RL R xs xs' →
    Sim S (RL R) (set_filter O P n xs ys keep) (fun m => set_filter O P m xs' ys' keep)
  | _, _, .nil => by simp only [set_filter]; exact .ok .nil
  | _, _, .cons hx tx => by
    have ih := sim_set_filter hy (keep := keep) tx
    rw [set_filter]
    refine Sim.late 0 (fun m _ => by rw [set_filter]) ?_
    follow sim_contains hO HV hy hx with a b N hab hr hg
    subst hab
    follow ih with zs zs' N hz hr hg
    split
    · exact .ok (.cons hx hz)
    · exact .ok hz

omit hO in
theorem sim_bag_remove {v v' : Value} (hv : R v v') : ∀ {xs xs' : List BagEntry}, RB R xs xs' →
    Sim S (RB R) (bag_remove O P n xs v) (fun m => bag_remove O P m xs' v')
  | _, _, .nil => by simp only [bag_remove]; exact .ok .nil
  | _, _, .cons hx tx => by
    have ih := sim_bag_remove hv tx
    rw [bag_remove]
    refine Sim.late 0 (fun m _ => by rw [bag_remove]) ?_
    follow HV _ _ _ _ _ (Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (Nat.lt_succ_of_le (Nat.le_add_left _ _)) hx hv with a b N hab hr hg
    subst hab
    split
    · exact ih
    · follow ih with zs zs' N hz hr hg
      exact .ok (.cons hx hz)

omit hO in
theorem sim_bag_set {v v' : Value} (hv : R v v') {k : Int} {xs xs' : List BagEntry} (hx : RB R xs xs') :
    Sim S (RB R) (bag_set O P n xs v k) (fun m => bag_set O P m xs' v' k) := by
  rw [bag_set]
  refine Sim.late 0 (fun m _ => by rw [bag_set]) ?_
  follow sim_bag_remove HV hv hx with a b N hab hr hg
  split
  · exact .ok (.cons hv hab)
  · exact .ok hab

theorem sim_bag_merge {op : BagOp} {ys ys' : List BagEntry} (hy : RB R ys ys') :
    ∀ {xs xs' acc acc' : List BagEntry}, RB R xs xs' → RB R acc acc' →
    Sim S (RB R) (bag_merge O P n op acc xs ys) (fun m => bag_merge O P m op acc' xs' ys')
  | _, _, _, _, .nil, ha => by simp only [bag_merge]; exact .ok ha
  | _, _, _, _, .cons hx tx, ha => by
    rw [bag_merge]
    refine Sim.late 0 (fun m _ => by rw [bag_merge]) ?_
    follow sim_get hO HV hy hx with a b N hab hr hg
    subst hab
    follow sim_bag_set HV hx ha with c c' N hc hr hg
    exact sim_bag_merge hy tx hc

theorem sim_bag_add_all : ∀ {xs xs' acc acc' : List BagEntry}, RB R xs xs' → RB R acc acc' →
    Sim S (RB R) (bag_add_all O P n acc xs) (fun m => bag_add_all O P m acc' xs')
  | _, _, _, _, .nil, ha => by simp only [bag_add_all]; exact .ok ha
  | _, _, _, _, .cons hx tx, ha => by
    rw [bag_add_all]
    refine Sim.late 0 (fun m _ => by rw [bag_add_all]) ?_
    follow sim_get hO HV ha hx with a b N hab hr hg
    subst hab
    follow sim_bag_set HV hx ha with c c' N hc hr hg
    exact sim_bag_add_all tx hc

omit hO in
theorem sim_map_remove {v v' : Value} (hv : R v v') : ∀ {xs xs' : List MapEntry}, RM R T xs xs' →
    Sim S (RM R T) (map_remove O P n xs v) (fun m => map_remove O P m xs' v')
  | _, _, .nil => by simp only [map_remove]; exact .ok .nil
  | _, _, .cons hx hw tx => by
    have ih := sim_map_remove hv tx
    rw [map_remove]
    refine Sim.late 0 (fun m _ => by rw [map_remove]) ?_
    follow HV _ _ _ _ _ (Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (Nat.lt_succ_of_le (Nat.le_add_left _ _)) hx hv with a b N hab hr hg
    subst hab
    split
    · exact ih
    · follow ih with zs zs' N hz hr hg
      exact .ok (.cons hx hw hz)

omit hO in
theorem sim_map_put {k k' v v' : Value} (hk : R k k') (hv : T v v') {xs xs' : List MapEntry}
    (hx : RM R T xs xs') :
    Sim S (RM R T) (map_put O P n xs k v) (fun m => map_put O P m xs' k' v') := by
  rw [map_put]
  refine Sim.late 0 (fun m _ => by rw [map_put]) ?_
  follow sim_map_remove HV hk hx with a b N hab hr hg
  exact .ok (.cons hk hv hab)

theorem sim_map_without {ks ks' : List Value} (hk : RL R ks ks') :
    ∀ {xs xs' : List MapEntry}, RM R T xs xs' →
    Sim S (RM R T) (map_without O P n xs ks) (fun m => map_without O P m xs' ks')
  | _, _, .nil => by simp only [map_without]; exact .ok .nil
  | _, _, .cons hx hw tx => by
    have ih := sim_map_without hk tx
    rw [map_without]
    refine Sim.late 0 (fun m _ => by rw [map_without]) ?_
    follow sim_contains hO HV hk hx with a b N hab hr hg
    subst hab
    follow ih with zs zs' N hz hr hg
    split
    · exact .ok hz
    · exact .ok (.cons hx hw hz)

theorem sim_map_take {xs xs' : List MapEntry} {d d' : Value} (hx : RM R T xs xs') (hd : T d d') :
    ∀ {ks ks' : List Value} {acc acc' : List MapEntry}, RL R ks ks' → RM R T acc acc' →
    Sim S (RM R T) (map_take O P n acc ks xs d) (fun m => map_take O P m acc' ks' xs' d')
  | _, _, _, _, .nil, ha => by simp only [map_take]; exact .ok ha
  | _, _, _, _, .cons hk tk, ha => by
    rw [map_take]
    refine Sim.late 0 (fun m _ => by rw [map_take]) ?_
    follow sim_map_get' hO HV hx hk hd with a b N hab hr hg
    follow sim_map_put HV hk hab ha with c c' N hc hr hg
    exact sim_map_take hx hd tk hc

include hF

theorem sim_set_insert {v v' : Value} (hv : R v v') {xs xs' : List Value} (hx : RL R xs xs') :
    Sim S (RL R) (set_insert O P n xs v) (fun m => set_insert O P m xs' v') := by
  rw [set_insert]
  refine Sim.late 0 (fun m _ => by rw [set_insert, hF hv]) ?_
  split
  · exact .ok (.cons hv hx)
  · follow sim_contains hO HV (rl_without hF hx) hv with a b N hab hr hg
    subst hab
    split
    · exact .ok hx
    · exact .ok (.cons hv hx)

theorem sim_set_insert_all : ∀ {vs vs' xs xs' : List Value}, RL R vs vs' → RL R xs xs' →
    Sim S (RL R) (set_insert_all O P n xs vs) (fun m => set_insert_all O P m xs' vs')
  | _, _, _, _, .nil, hx => by simp only [set_insert_all]; exact .ok hx
  | _, _, _, _, .cons hv tv, hx => by
    rw [set_insert_all]
    refine Sim.late 0 (fun m _ => by rw [set_insert_all]) ?_
    follow sim_set_insert hO HV hF hv hx with a b N hab hr hg
    exact sim_set_insert_all tv hab

end

/-! ## Terms and values before and after a step -/

/-- The term `e'` may replace `e` where the variables have values of the types `Γ` and the facts of
the path `Fs` hold, and without types in `σ` none are bound: `e` type checks, `e'` has the values of `e`, and, given `S`, it gets stuck where
`e` does. -/
def PartStep (O : Oracle) (P : Program) (S : Prop) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (Fs : List Fact) (e e' : Expr) : Prop :=
  (∃ T, tcE (pCs P) (pSs P) GT σ Γ e = some T) ∧
  ∀ tys vs, TyAgree σ tys → (σ = [] → tys = []) → Bnd Γ vs → CtxW O P Γ vs → PathH O P Fs (.Env tys vs) →
    (∀ m v, eval O P true m (.Env tys vs) e = .Ok v → ∃ k, eval O P true k (.Env tys vs) e' = .Ok v) ∧
    (S → ∀ m, eval O P true m (.Env tys vs) e = .Stuck → ∃ k, eval O P true k (.Env tys vs) e' = .Stuck)

/-- `e'` is `e` after a step (`PartStep`) at a position of it. -/
inductive XR (O : Oracle) (P : Program) (S : Prop) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ : List (Id × Ty)) : List (Id × Ty) → List Fact → Expr → Expr → Prop where
  | root {Γ : List (Id × Ty)} {Fs : List Fact} {e e' : Expr} (h : PartStep O P S GT σ Γ Fs e e') :
      XR O P S GT σ Γ Fs e e'
  /-- in an operand of an operation -/
  | op {Γ : List (Id × Ty)} {Fs : List Fact} {e e' a a' : Expr} {op : List Expr → Expr}
      {l r : List Expr} (hv : view e = some (op, l ++ a :: r)) (hv' : view e' = some (op, l ++ a' :: r))
      (h : XR O P S GT σ Γ Fs a a') : XR O P S GT σ Γ Fs e e'
  | letVal {Γ : List (Id × Ty)} {Fs : List Fact} {x : Id} {v v' b : Expr}
      (h : XR O P S GT σ Γ Fs v v') : XR O P S GT σ Γ Fs (.Let x v b) (.Let x v' b)
  | letBody {Γ : List (Id × Ty)} {Fs : List Fact} {x : Id} {v b b' : Expr} {T : Ty}
      (hT : tcE (pCs P) (pSs P) GT σ Γ v = some T)
      (h : XR O P S GT σ ((x, T) :: Γ) (letPath Fs x v) b b') :
      XR O P S GT σ Γ Fs (.Let x v b) (.Let x v b')
  | lambda {Γ : List (Id × Ty)} {Fs : List Fact} {ps : List Param} {b b' : Expr}
      (h : XR O P S GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) (Fs.filterMap (dropPath (param_ids ps)))
        b b') : XR O P S GT σ Γ Fs (.Lambda ps b) (.Lambda ps b')
  | ifC {Γ : List (Id × Ty)} {Fs : List Fact} {c c' a b : Expr} (h : XR O P S GT σ Γ Fs c c') :
      XR O P S GT σ Γ Fs (.IfExpr c a b) (.IfExpr c' a b)
  | ifT {Γ : List (Id × Ty)} {Fs : List Fact} {c a a' b : Expr}
      (h : XR O P S GT σ Γ (Fs ++ [.holds c]) a a') : XR O P S GT σ Γ Fs (.IfExpr c a b) (.IfExpr c a' b)
  | ifF {Γ : List (Id × Ty)} {Fs : List Fact} {c a b b' : Expr}
      (h : XR O P S GT σ Γ (Fs ++ [.holds (.Not c)]) b b') :
      XR O P S GT σ Γ Fs (.IfExpr c a b) (.IfExpr c a b')
  | assumeC {Γ : List (Id × Ty)} {Fs : List Fact} {c c' a : Expr} (h : XR O P S GT σ Γ Fs c c') :
      XR O P S GT σ Γ Fs (.Assume c a) (.Assume c' a)
  | assumeB {Γ : List (Id × Ty)} {Fs : List Fact} {c a a' : Expr}
      (h : XR O P S GT σ Γ (Fs ++ [.holds c]) a a') : XR O P S GT σ Γ Fs (.Assume c a) (.Assume c a')
  | impliesC {Γ : List (Id × Ty)} {Fs : List Fact} {c c' a : Expr} (h : XR O P S GT σ Γ Fs c c') :
      XR O P S GT σ Γ Fs (.Implies c a) (.Implies c' a)
  | impliesB {Γ : List (Id × Ty)} {Fs : List Fact} {c a a' : Expr}
      (h : XR O P S GT σ Γ (Fs ++ [.holds c]) a a') : XR O P S GT σ Γ Fs (.Implies c a) (.Implies c a')
  | propAssume {Γ : List (Id × Ty)} {Fs : List Fact} {c a a' : Expr} (h : XR O P S GT σ Γ Fs a a') :
      XR O P S GT σ Γ Fs (.PropAssume c a) (.PropAssume c a')
  | and {Γ : List (Id × Ty)} {Fs : List Fact} {l r : List Expr} {a a' : Expr}
      (h : XR O P S GT σ Γ (Fs ++ l.map .holds) a a') :
      XR O P S GT σ Γ Fs (.And (l ++ a :: r)) (.And (l ++ a' :: r))
  | or {Γ : List (Id × Ty)} {Fs : List Fact} {l r : List Expr} {a a' : Expr}
      (h : XR O P S GT σ Γ (Fs ++ l.map fun e => .holds (.Not e)) a a') :
      XR O P S GT σ Γ Fs (.Or (l ++ a :: r)) (.Or (l ++ a' :: r))

/-- The values that a term and the term after a step have: the same up to closures of the same
body, or of bodies that differ by a step, in environments of such values. -/
inductive VR (O : Oracle) (P : Program) (S : Prop) : Value → Value → Prop where
  | refl (v : Value) : VR O P S v v
  | tuple {xs ys : List Value} (h : RL (VR O P S) xs ys) : VR O P S (.TupleV xs) (.TupleV ys)
  | adt {c : Id} {t : List Ty} {xs ys : List Value} (h : RL (VR O P S) xs ys)
      (heq : sort_equality P c ≠ none → ys = xs) : VR O P S (.ADTV c t xs) (.ADTV c t ys)
  | set {t : Ty} {xs ys : List Value} (h : RL (VR O P S) xs ys) : VR O P S (.SetV t xs) (.SetV t ys)
  | bag {t : Ty} {xs ys : List BagEntry} (h : RB (VR O P S) xs ys) :
      VR O P S (.BagV t xs) (.BagV t ys)
  | map {k t : Ty} {xs ys : List MapEntry} {d d' : Value} (h : RM (VR O P S) (VR O P S) xs ys)
      (hd : VR O P S d d') : VR O P S (.MapV k t xs d) (.MapV k t ys d')
  | prop (e e' : Expr) (E E' : Env) : VR O P S (.PropV e E) (.PropV e' E')
  | clo {ps : List Param} {b b' : Expr} {tys : List TypeBinding} {vs vs' : List Binding}
      {E E' : Env} (GT : List (Callee × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ Γ : List (Id × Ty))
      (Fs : List Fact) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b' = some U)
      (hval : CtxW O P Γ vs') (hag : TyAgree σ tys)
      (hdom : ∀ x, (∃ a, lookup_var vs x = .Ok a) ↔ ∃ a, lookup_var vs' x = .Ok a)
      (hrel : ∀ x a a', lookup_var vs x = .Ok a → lookup_var vs' x = .Ok a' → VR O P S a a')
      (hB : CtxBound Γ vs' (.Lambda ps b'))
      (hX : b = b' ∨ (σ = [] → tys = []) ∧ Bnd Γ vs' ∧ PathH O P Fs (.Env tys vs') ∧
        XR O P S GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) (Fs.filterMap (dropPath (param_ids ps))) b b')
      (hE : E = capture (.Env tys vs) (.Lambda ps b)) (hE' : E' = capture (.Env tys vs') (.Lambda ps b')) :
      VR O P S (.ClosureV ps b E) (.ClosureV ps b' E')

section
variable {O : Oracle} {P : Program} {S : Prop}

theorem rl_refl {R : Value → Value → Prop} (h : ∀ v, R v v) : ∀ xs, RL R xs xs
  | [] => .nil
  | x :: xs => .cons (h x) (rl_refl h xs)

theorem rb_refl {R : Value → Value → Prop} (h : ∀ v, R v v) : ∀ xs, RB R xs xs
  | [] => .nil
  | .BagEntry x _ :: xs => .cons (h x) (rb_refl h xs)

theorem rm_refl {R T : Value → Value → Prop} (h : ∀ v, R v v) (h' : ∀ v, T v v) : ∀ xs, RM R T xs xs
  | [] => .nil
  | .MapEntry x y :: xs => .cons (h x) (h' y) (rm_refl h h' xs)

/-- Whether the value has no parts. -/
def flat : Value → Bool
  | .TupleV _ | .ADTV _ _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ClosureV _ _ _ | .PropV _ _ => false
  | _ => true

/-- What the values related to a value are. -/
theorem VR.inv {v w : Value} (h : VR O P S v w) : match (generalizing := false) v with
    | .TupleV xs => ∃ ys, w = .TupleV ys ∧ RL (VR O P S) xs ys
    | .ADTV c t xs => ∃ ys, w = .ADTV c t ys ∧ RL (VR O P S) xs ys ∧ (sort_equality P c ≠ none → ys = xs)
    | .SetV t xs => ∃ ys, w = .SetV t ys ∧ RL (VR O P S) xs ys
    | .BagV t xs => ∃ ys, w = .BagV t ys ∧ RB (VR O P S) xs ys
    | .MapV k t xs d => ∃ ys d', w = .MapV k t ys d' ∧ RM (VR O P S) (VR O P S) xs ys ∧ VR O P S d d'
    | .ClosureV _ _ _ => ∃ ps b E, w = .ClosureV ps b E
    | .PropV _ _ => ∃ b E, w = .PropV b E
    | v => w = v := by
  cases h
  case refl => cases v <;> simp only [Value.TupleV.injEq, Value.ADTV.injEq, Value.SetV.injEq,
    Value.BagV.injEq, Value.MapV.injEq, Value.ClosureV.injEq, Value.PropV.injEq, true_and] <;>
    first
    | exact ⟨_, rfl, rl_refl .refl _, fun _ => rfl⟩
    | exact ⟨_, rfl, rl_refl .refl _⟩
    | exact ⟨_, rfl, rb_refl .refl _⟩
    | exact ⟨_, _, ⟨rfl, rfl⟩, rm_refl .refl .refl _, .refl _⟩
    | exact ⟨_, _, _, rfl, rfl, rfl⟩
    | exact ⟨_, _, rfl, rfl⟩
  case tuple h => exact ⟨_, rfl, h⟩
  case adt h heq => exact ⟨_, rfl, h, heq⟩
  case set h => exact ⟨_, rfl, h⟩
  case bag h => exact ⟨_, rfl, h⟩
  case map h hd => exact ⟨_, _, rfl, h, hd⟩
  case prop => exact ⟨_, _, rfl⟩
  case clo => exact ⟨_, _, _, rfl⟩

theorem VR.of_flat {v w : Value} (h : VR O P S v w) : (flat v = true → w = v) ∧
    (flat v = false → flat w = false) := by
  have h := h.inv
  cases v <;> simp only [flat, Bool.false_eq_true, reduceCtorEq, false_implies, true_implies,
    true_and, and_true] <;> simp only at h <;>
    first
    | exact h
    | (obtain ⟨_, rfl, _⟩ := h; rfl)
    | (obtain ⟨_, _, rfl, _⟩ := h; rfl)
    | (obtain ⟨_, _, _, h⟩ := h; rw [h])

end

end Inox.Joined.Follow
