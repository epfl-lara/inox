/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Classes
import all Inox.Semantics

@[expose] public section


/-!
# Lowered values are compared as the values of the source are

The source `Ps` may have quotients, whose values are compared by calling their equivalences; the
program `P` that it is lowered to, as Logos reads it, has none, and compares its values by their
structure. `Lows K Q a a'` says that `a'` is `a` lowered: data as itself, tuples, sets, bags and
maps element by element, a value of a sort without an equivalence constructor by constructor
(`K`), and a value of a quotient as `Q` says. Where `Q` keeps the comparison of the values of
quotients (`KeepsEq`), which the lowering of classes does (`keepsEq_lowQ`), so does the lowering
of every value of a shape, with quotients nested anywhere in it (`lows_veq`): inside datatypes and
tuples, as elements of sets and bags, and as keys and values of maps.

The two comparisons have their result from some fuel on, and not at the same fuel: that of the
source runs the equivalences. `lows_value_eq` gives the direction that evaluation needs: a result
that the source has at a fuel, the lowered program has with enough fuel.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-! The folds of comparisons, of lists of pairs of related values. -/

section Folds
variable {e e' : Value → Value → Bool}

theorem all_congr_mem {α : Type} {f g : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) →
    xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self,
      all_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem any_congr_mem {α : Type} {f g : α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) →
    xs.any f = xs.any g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.any_cons, List.any_cons, h x List.mem_cons_self,
      any_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem setEqB_map {ps qs : List (Value × Value)}
    (h1 : ∀ p ∈ ps, ∀ q ∈ qs, e p.1 q.1 = e' p.2 q.2)
    (h2 : ∀ q ∈ qs, ∀ p ∈ ps, e q.1 p.1 = e' q.2 p.2) :
    setEqB e (ps.map (·.1)) (qs.map (·.1)) = setEqB e' (ps.map (·.2)) (qs.map (·.2)) := by
  simp only [setEqB, List.all_map, List.any_map]
  congr 1
  · exact all_congr_mem fun p hp => any_congr_mem fun q hq => h2 q hq p hp
  · exact all_congr_mem fun q hq => any_congr_mem fun p hp => h1 p hp q hq

theorem listEqB_map : ∀ {ps qs : List (Value × Value)},
    (∀ r ∈ ps.zip qs, e r.1.1 r.2.1 = e' r.1.2 r.2.2) →
    listEqB e (ps.map (·.1)) (qs.map (·.1)) = listEqB e' (ps.map (·.2)) (qs.map (·.2))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, q :: qs, h => by
    have ih := listEqB_map (ps := ps) (qs := qs) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h0 := h (p, q) List.mem_cons_self
    simp only [listEqB, List.map_cons, List.zip_cons_cons, List.all_cons] at ih h0 ⊢
    rw [h0, ih]

/-- The entries of a bag of the source, and of the lowered one. -/
abbrev bagL (ps : List ((Value × Value) × Int)) : List BagEntry := ps.map fun p => .BagEntry p.1.1 p.2
abbrev bagR (ps : List ((Value × Value) × Int)) : List BagEntry := ps.map fun p => .BagEntry p.1.2 p.2

theorem bagGetB_map {v v' : Value} : ∀ {ps : List ((Value × Value) × Int)},
    (∀ p ∈ ps, e p.1.1 v = e' p.1.2 v') → bagGetB e v (bagL ps) = bagGetB e' v' (bagR ps)
  | [], _ => rfl
  | p :: ps, h => by
    simp only [bagL, bagR, List.map_cons, bagGetB]
    rw [h p List.mem_cons_self]
    congr 1
    exact bagGetB_map fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem subBagB_map {qs : List ((Value × Value) × Int)} : ∀ {ps : List ((Value × Value) × Int)},
    (∀ p ∈ ps, ∀ q ∈ qs, e q.1.1 p.1.1 = e' q.1.2 p.1.2) →
    subBagB e (bagL qs) (bagL ps) = subBagB e' (bagR qs) (bagR ps)
  | [], _ => rfl
  | p :: ps, h => by
    have ih := subBagB_map (qs := qs) (ps := ps) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hg := bagGetB_map (h p List.mem_cons_self)
    simp only [bagL, bagR, List.map_cons, subBagB] at ih hg ⊢
    rw [hg, ih]

/-- The entries of a map of the source, and of the lowered one: pairs of keys and of values. -/
abbrev mapL (ps : List ((Value × Value) × (Value × Value))) : List MapEntry :=
  ps.map fun p => .MapEntry p.1.1 p.2.1
abbrev mapR (ps : List ((Value × Value) × (Value × Value))) : List MapEntry :=
  ps.map fun p => .MapEntry p.1.2 p.2.2

/-- The values that two related maps give at related keys are the two values of one pair. -/
theorem mapGetB_map {k k' d d' : Value} : ∀ {ps : List ((Value × Value) × (Value × Value))},
    (∀ p ∈ ps, e p.1.1 k = e' p.1.2 k') →
    ∃ w, (w = (d, d') ∨ ∃ p ∈ ps, w = p.2) ∧
      mapGetB e k d (mapL ps) = w.1 ∧ mapGetB e' k' d' (mapR ps) = w.2
  | [], _ => ⟨(d, d'), .inl rfl, rfl, rfl⟩
  | p :: ps, h => by
    simp only [mapL, mapR, List.map_cons, mapGetB]
    rw [h p List.mem_cons_self]
    cases e' p.1.2 k' with
    | true => exact ⟨p.2, .inr ⟨p, List.mem_cons_self, rfl⟩, rfl, rfl⟩
    | false =>
      obtain ⟨w, hw, e1, e2⟩ := mapGetB_map (d := d) (d' := d') (ps := ps)
        fun q hq => h q (List.mem_cons_of_mem _ hq)
      exact ⟨w, hw.imp id fun ⟨q, hq, hw⟩ => ⟨q, List.mem_cons_of_mem _ hq, hw⟩, e1, e2⟩

theorem sameEntriesB_map {ps qs : List ((Value × Value) × (Value × Value))} {d d' f f' : Value}
    (hv : ∀ v w, (v = (d, d') ∨ ∃ p ∈ ps, v = p.2) → (w = (f, f') ∨ ∃ q ∈ qs, w = q.2) →
      e v.1 w.1 = e' v.2 w.2) : ∀ {ks : List ((Value × Value) × (Value × Value))},
    (∀ k ∈ ks, (∀ p ∈ ps, e p.1.1 k.1.1 = e' p.1.2 k.1.2) ∧
      ∀ q ∈ qs, e q.1.1 k.1.1 = e' q.1.2 k.1.2) →
    sameEntriesB e (mapL ps) d (mapL qs) f (mapL ks) =
      sameEntriesB e' (mapR ps) d' (mapR qs) f' (mapR ks)
  | [], _ => rfl
  | k :: ks, h => by
    have ih := sameEntriesB_map hv (ks := ks) fun r hr => h r (List.mem_cons_of_mem _ hr)
    obtain ⟨hp, hq⟩ := h k List.mem_cons_self
    obtain ⟨v, hv1, a1, a2⟩ := mapGetB_map (d := d) (d' := d') hp
    obtain ⟨w, hw1, b1, b2⟩ := mapGetB_map (d := f) (d' := f') hq
    show (e _ _ && sameEntriesB e (mapL ps) d (mapL qs) f (mapL ks)) =
      (e' _ _ && sameEntriesB e' (mapR ps) d' (mapR qs) f' (mapR ks))
    rw [ih, a1, a2, b1, b2, hv v w hv1 hw1]

/-- Related lists of keys have as many classes. -/
theorem reps_map : ∀ {acc L : List (Value × Value)},
    (∀ p ∈ acc ++ L, ∀ q ∈ L, e p.1 q.1 = e' p.2 q.2) →
    (reps e (acc.map (·.1)) (L.map (·.1))).length = (reps e' (acc.map (·.2)) (L.map (·.2))).length
  | _, [], _ => by simp [reps]
  | acc, k :: L, h => by
    have ha : (acc.map (·.1)).any (fun x => e x k.1) = (acc.map (·.2)).any (fun x => e' x k.2) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_map, List.any_eq_true, Function.comp_apply]
      exact ⟨fun ⟨p, hp, hh⟩ => ⟨p, hp, by
          rw [← h p (List.mem_append_left _ hp) k List.mem_cons_self]; exact hh⟩,
        fun ⟨p, hp, hh⟩ => ⟨p, hp, by
          rw [h p (List.mem_append_left _ hp) k List.mem_cons_self]; exact hh⟩⟩
    have hL : ∀ p ∈ acc ++ L, ∀ q ∈ L, e p.1 q.1 = e' p.2 q.2 := fun p hp q hq =>
      h p (by rcases List.mem_append.1 hp with hp | hp
              · exact List.mem_append_left _ hp
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp))
        q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, reps, ha]
    split
    · exact reps_map hL
    · simp only [List.length_cons]
      exact congrArg (· + 1) (reps_map (acc := k :: acc) (L := L) fun p hp q hq => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h p (List.mem_append_right _ List.mem_cons_self) q (List.mem_cons_of_mem _ hq)
        · exact hL p hp q hq)

theorem map_keys_mapL : ∀ (ps : List ((Value × Value) × (Value × Value))),
    map_keys (mapL ps) = (ps.map (·.1)).map (·.1)
  | [] => rfl
  | p :: ps => by simp only [mapL, List.map_cons, map_keys] at *; rw [← map_keys_mapL ps]

theorem map_keys_mapR : ∀ (ps : List ((Value × Value) × (Value × Value))),
    map_keys (mapR ps) = (ps.map (·.1)).map (·.2)
  | [] => rfl
  | p :: ps => by simp only [mapR, List.map_cons, map_keys] at *; rw [← map_keys_mapR ps]

/-- Related maps have as many classes of keys. -/
theorem countB_map {ps : List ((Value × Value) × (Value × Value))}
    (h : ∀ p ∈ ps, ∀ q ∈ ps, e p.1.1 q.1.1 = e' p.1.2 q.1.2) :
    countB e (mapL ps) = countB e' (mapR ps) := by
  unfold countB
  rw [map_keys_mapL, map_keys_mapR]
  have := reps_map (e := e) (e' := e') (acc := []) (L := ps.map (·.1)) fun p hp q hq => by
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact h p' hp' q' hq'
  simp only [List.map_nil] at this
  rw [this]

end Folds

/-- `a'` is `a` lowered: data as itself, collections element by element, the values of the sorts
of `Ps` without an equivalence constructor by constructor (`K`), and those of its quotients as `Q`
relates them. -/
inductive Lows (Ps : Program) (K : Id → Option Id) (Q : Value → Value → Prop) :
    Value → Value → Prop where
  | base {v : Value} {k : Kind} : baseKind v = some k → Lows Ps K Q v v
  | tuple {ps : List (Value × Value)} : (∀ p ∈ ps, Lows Ps K Q p.1 p.2) →
      Lows Ps K Q (.TupleV (ps.map (·.1))) (.TupleV (ps.map (·.2)))
  | set {b b' : Ty} {ps : List (Value × Value)} : (∀ p ∈ ps, Lows Ps K Q p.1 p.2) →
      Lows Ps K Q (.SetV b (ps.map (·.1))) (.SetV b' (ps.map (·.2)))
  | bag {b b' : Ty} {ps : List ((Value × Value) × Int)} : (∀ p ∈ ps, Lows Ps K Q p.1.1 p.1.2) →
      Lows Ps K Q (.BagV b (bagL ps)) (.BagV b' (bagR ps))
  | map {a b a' b' : Ty} {ps : List ((Value × Value) × (Value × Value))} {d d' : Value} :
      (∀ p ∈ ps, Lows Ps K Q p.1.1 p.1.2) → (∀ p ∈ ps, Lows Ps K Q p.2.1 p.2.2) →
      Lows Ps K Q d d' → erase a = erase a' →
      Lows Ps K Q (.MapV a b (mapL ps) d) (.MapV a' b' (mapR ps) d')
  | adt {c c' : Id} {tps tps' : List Ty} {ps : List (Value × Value)} : sort_equality Ps c = none →
      K c = some c' → (∀ p ∈ ps, Lows Ps K Q p.1 p.2) →
      Lows Ps K Q (.ADTV c tps (ps.map (·.1))) (.ADTV c' tps' (ps.map (·.2)))
  | quot {c f : Id} {tps : List Ty} {x v' : Value} : sort_equality Ps c = some f →
      Q (.ADTV c tps [x]) v' → Lows Ps K Q (.ADTV c tps [x]) v'

/-- A value of a quotient is lowered as `Q` says. -/
theorem Lows.quot_inv {Ps : Program} {K : Id → Option Id} {Q : Value → Value → Prop}
    {a a' : Value} (h : Lows Ps K Q a a') {c f : Id} {tps : List Ty} {x : Value}
    (ha : a = .ADTV c tps [x]) (hc : sort_equality Ps c = some f) : Q a a' := by
  cases h with
  | base h => subst ha; simp [baseKind] at h
  | adt h => injection ha with e; subst e; rw [hc] at h; cases h
  | quot _ h => exact h
  | _ => cases ha

section Main
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {K : Id → Option Id} {Q : Value → Value → Prop}

/-- `a` and `b` compare in `Ps` as `a'` and `b'` do in `P`. -/
def Agree (O : Oracle) (Ps P : Program) (a a' b b' : Value) : Prop :=
  ∃ r, Veq O Ps a b r ∧ Veq O P a' b' r

/-- `Q` keeps the comparison of the values of the quotients. -/
def KeepsEq (O : Oracle) (Ps P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (Q : Value → Value → Prop) : Prop :=
  ∀ s tps a a' b b', HasS O Ps F Rep (.adt s tps) a → HasS O Ps F Rep (.adt s tps) b →
    Q a a' → Q b b' → Agree O Ps P a a' b b'

/-- `KeepsEq` of the values lowered to values of sizes below `N`. -/
def KeepsEqBelow (O : Oracle) (Ps P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (Q : Value → Value → Prop) (N : Nat) : Prop :=
  ∀ s tps a a' b b', sizeOf a' < N → sizeOf b' < N → HasS O Ps F Rep (.adt s tps) a →
    HasS O Ps F Rep (.adt s tps) b → Q a a' → Q b b' → Agree O Ps P a a' b b'

theorem KeepsEq.below (h : KeepsEq O Ps P F Rep Q) (N : Nat) : KeepsEqBelow O Ps P F Rep Q N :=
  fun s tps _ _ _ _ _ _ => h s tps _ _ _ _

theorem KeepsEqBelow.le {N M : Nat} (h : KeepsEqBelow O Ps P F Rep Q M) (hN : N ≤ M) :
    KeepsEqBelow O Ps P F Rep Q N := fun s tps _ _ _ _ ha hb =>
  h s tps _ _ _ _ (Nat.lt_of_lt_of_le ha hN) (Nat.lt_of_lt_of_le hb hN)

theorem Agree.left {a a' b b' : Value} (h : Agree O Ps P a a' b b') :
    Veq O Ps a b (eqB O Ps a b) := veq_eqB ⟨_, h.choose_spec.1⟩

theorem Agree.right {a a' b b' : Value} (h : Agree O Ps P a a' b b') :
    Veq O P a' b' (eqB O P a' b') := veq_eqB ⟨_, h.choose_spec.2⟩

theorem Agree.eq {a a' b b' : Value} (h : Agree O Ps P a a' b b') : eqB O Ps a b = eqB O P a' b' := by
  obtain ⟨r, h1, h2⟩ := h; rw [eqB_of_veq h1, eqB_of_veq h2]

theorem mem_fst {α β : Type} {ps : List (α × β)} {p : α × β} (h : p ∈ ps) : p.1 ∈ ps.map (·.1) :=
  List.mem_map_of_mem h

theorem mem_snd {α β : Type} {ps : List (α × β)} {p : α × β} (h : p ∈ ps) : p.2 ∈ ps.map (·.2) :=
  List.mem_map_of_mem h

theorem agree_values (hO : O.SoundRest) {ps qs : List (Value × Value)}
    (hl : ps.length = qs.length)
    (h : ∀ r ∈ ps.zip qs, Agree O Ps P r.1.1 r.1.2 r.2.1 r.2.2) :
    ∃ r, Ev (fun n => O.values_eq Ps n (ps.map (·.1)) (qs.map (·.1))) r ∧
      Ev (fun n => O.values_eq P n (ps.map (·.2)) (qs.map (·.2))) r := by
  refine ⟨listEqB (eqB O Ps) (ps.map (·.1)) (qs.map (·.1)),
    ev_values_eq hO _ (by simpa using hl) fun p hp => ?_, ?_⟩
  · rw [List.zip_map] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact (h r hr).left
  · rw [listEqB_map fun r hr => (h r hr).eq]
    refine ev_values_eq hO _ (by simpa using hl) fun p hp => ?_
    rw [List.zip_map] at hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact (h r hr).right

/-- The values of the pairs at a position have a common shape. -/
theorem zip_shape {R : Shape → Value → Prop} {ps qs : List (Value × Value)} {ss : List Shape}
    (h1 : (ps.map (·.1)).length = ss.length) (h2 : (qs.map (·.1)).length = ss.length)
    (hp : ∀ p ∈ (ps.map (·.1)).zip ss, R p.2 p.1) (hq : ∀ p ∈ (qs.map (·.1)).zip ss, R p.2 p.1) :
    ∀ r ∈ ps.zip qs, ∃ S, R S r.1.1 ∧ R S r.2.1 := fun r hr =>
  zip_common h1 h2 hp hq (r.1.1, r.2.1) (by
    rw [List.zip_map]; exact List.mem_map.2 ⟨r, hr, rfl⟩)

/-- The lowering of the values of a shape keeps their comparison, where that of the values of
quotients that they hold does. The induction is on the size of the lowered values, as the member of
a class that a value of a quotient is lowered as may be larger than the value. -/
theorem lows_veq_below (hO : O.SoundRest) (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ (N : Nat) (_ : KeepsEqBelow O Ps P F Rep Q N) (T : Shape) (a a' b b' : Value), sizeOf a' < N → sizeOf b' < N →
      HasS O Ps F Rep T a → HasS O Ps F Rep T b → Lows Ps K Q a a' → Lows Ps K Q b b' →
      Agree O Ps P a a' b b'
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, hQ, T, a, a', b, b', sa, sb, ha, hb, la, lb => by
    have ih := lows_veq_below hO hne hK N (hQ.le (Nat.le_succ N))
    cases ha with
    | base hk =>
      cases hb with | base hk' =>
      cases la <;> try (simp [baseKind] at hk; done)
      cases lb <;> try (simp [baseKind] at hk'; done)
      exact ⟨_, ev_const fun m => ve_base hO hk hk' m, ev_const fun m => ve_base hO hk hk' m⟩
    | tuple hx hxs =>
      cases hb with | tuple hy hys =>
      cases la with
      | base h => simp [baseKind] at h
      | @tuple ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @tuple qs lq =>
      obtain ⟨r, h1, h2⟩ := agree_values (Ps := Ps) (P := P) hO (by simpa using hx.trans hy.symm)
        fun r hr => by
          obtain ⟨S, s1, s2⟩ := zip_shape hx hy hxs hys r hr
          have m := List.of_mem_zip (a := r.1) (b := r.2) hr
          exact ih S _ _ _ _ (Nat.lt_of_lt_of_le (size_tuple (mem_snd m.1)) (Nat.le_of_lt_succ sa))
            (Nat.lt_of_lt_of_le (size_tuple (mem_snd m.2)) (Nat.le_of_lt_succ sb)) s1 s2
            (lp _ m.1) (lq _ m.2)
      exact ⟨r, by simpa only [Veq, ve_tuple hO] using h1, by simpa only [Veq, ve_tuple hO] using h2⟩
    | @set S _ _ hxs =>
      cases hb with | set hys =>
      cases la with
      | base h => simp [baseKind] at h
      | @set _ _ ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @set _ _ qs lq =>
      have ag : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1 p.2 q.1 q.2 := by
        have good : ∀ p ∈ ps ++ qs, HasS O Ps F Rep S p.1 ∧ sizeOf p.2 < N ∧ Lows Ps K Q p.1 p.2 := by
          intro p hp
          rcases List.mem_append.1 hp with h | h
          · exact ⟨hxs _ (mem_fst h),
              Nat.lt_of_lt_of_le (size_set (mem_snd h)) (Nat.le_of_lt_succ sa), lp p h⟩
          · exact ⟨hys _ (mem_fst h),
              Nat.lt_of_lt_of_le (size_set (mem_snd h)) (Nat.le_of_lt_succ sb), lq p h⟩
        intro p hp q hq
        obtain ⟨p1, p2, p3⟩ := good p hp
        obtain ⟨q1, q2, q3⟩ := good q hq
        exact ih S _ _ _ _ p2 q2 p1 q1 p3 q3
      refine ⟨_, veq_set hO (eqB O Ps) ?_, ?_⟩
      · intro x hx y hy
        rw [← List.map_append] at hx hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact (ag p hp q hq).left
      · rw [setEqB_map (fun p hp q hq => (ag p (List.mem_append_left _ hp) q
            (List.mem_append_right _ hq)).eq)
          (fun q hq p hp => (ag q (List.mem_append_right _ hq) p (List.mem_append_left _ hp)).eq)]
        refine veq_set hO (eqB O P) fun x hx y hy => ?_
        rw [← List.map_append] at hx hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact (ag p hp q hq).right
    | @bag S _ _ hxs _ =>
      cases hb with | bag hys _ =>
      cases la with
      | base h => simp [baseKind] at h
      | @bag _ _ ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @bag _ _ qs lq =>
      have ag : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1.1 p.1.2 q.1.1 q.1.2 := by
        have good : ∀ p ∈ ps ++ qs,
            HasS O Ps F Rep S p.1.1 ∧ sizeOf p.1.2 < N ∧ Lows Ps K Q p.1.1 p.1.2 := by
          intro p hp
          rcases List.mem_append.1 hp with h | h
          · have m : BagEntry.BagEntry p.1.1 p.2 ∈ bagL ps := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : BagEntry.BagEntry p.1.2 p.2 ∈ bagR ps := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨hxs _ _ m, Nat.lt_of_lt_of_le (size_bag m') (Nat.le_of_lt_succ sa), lp p h⟩
          · have m : BagEntry.BagEntry p.1.1 p.2 ∈ bagL qs := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : BagEntry.BagEntry p.1.2 p.2 ∈ bagR qs := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨hys _ _ m, Nat.lt_of_lt_of_le (size_bag m') (Nat.le_of_lt_succ sb), lq p h⟩
        intro p hp q hq
        obtain ⟨p1, p2, p3⟩ := good p hp
        obtain ⟨q1, q2, q3⟩ := good q hq
        exact ih S _ _ _ _ p2 q2 p1 q1 p3 q3
      have fL : ∀ x ∈ bag_elems (bagL ps) ++ bag_elems (bagL qs), ∃ p ∈ ps ++ qs, p.1.1 = x := by
        intro x hx
        rcases List.mem_append.1 hx with h | h <;> obtain ⟨n, hn⟩ := mem_bag_elems' h <;>
          obtain ⟨p, hp, e⟩ := List.mem_map.1 hn <;> cases e
        · exact ⟨p, List.mem_append_left _ hp, rfl⟩
        · exact ⟨p, List.mem_append_right _ hp, rfl⟩
      have fR : ∀ x ∈ bag_elems (bagR ps) ++ bag_elems (bagR qs), ∃ p ∈ ps ++ qs, p.1.2 = x := by
        intro x hx
        rcases List.mem_append.1 hx with h | h <;> obtain ⟨n, hn⟩ := mem_bag_elems' h <;>
          obtain ⟨p, hp, e⟩ := List.mem_map.1 hn <;> cases e
        · exact ⟨p, List.mem_append_left _ hp, rfl⟩
        · exact ⟨p, List.mem_append_right _ hp, rfl⟩
      refine ⟨_, veq_bag hO (eqB O Ps) ?_, ?_⟩
      · intro x hx y hy
        obtain ⟨p, hp, rfl⟩ := fL x hx
        obtain ⟨q, hq, rfl⟩ := fL y hy
        exact (ag p hp q hq).left
      · have e : bagEqB (eqB O Ps) (bagL ps) (bagL qs) = bagEqB (eqB O P) (bagR ps) (bagR qs) := by
          unfold bagEqB
          rw [subBagB_map (fun p hp q hq =>
              (ag q (List.mem_append_right _ hq) p (List.mem_append_left _ hp)).eq),
            subBagB_map (fun q hq p hp =>
              (ag p (List.mem_append_left _ hp) q (List.mem_append_right _ hq)).eq)]
        rw [e]
        refine veq_bag hO (eqB O P) fun x hx y hy => ?_
        obtain ⟨p, hp, rfl⟩ := fR x hx
        obtain ⟨q, hq, rfl⟩ := fR y hy
        exact (ag p hp q hq).right
    | @map A B _ _ _ d kx wx h1 i1 =>
      cases hb with | @map _ _ _ _ _ f ky wy h2 i2 =>
      cases la with
      | base h => simp [baseKind] at h
      | @map _ _ _ _ ps _ d' lk lv ld j1 =>
      cases lb with
      | base h => simp [baseKind] at h
      | @map _ _ _ _ qs _ f' mk mv mf j2 =>
      have agk : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1.1 p.1.2 q.1.1 q.1.2 := by
        have good : ∀ p ∈ ps ++ qs,
            HasS O Ps F Rep A p.1.1 ∧ sizeOf p.1.2 < N ∧ Lows Ps K Q p.1.1 p.1.2 := by
          intro p hp
          rcases List.mem_append.1 hp with h | h
          · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL ps := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR ps := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨kx _ _ m, Nat.lt_of_lt_of_le (size_map_key m') (Nat.le_of_lt_succ sa), lk p h⟩
          · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL qs := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR qs := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨ky _ _ m, Nat.lt_of_lt_of_le (size_map_key m') (Nat.le_of_lt_succ sb), mk p h⟩
        intro p hp q hq
        obtain ⟨p1, p2, p3⟩ := good p hp
        obtain ⟨q1, q2, q3⟩ := good q hq
        exact ih A _ _ _ _ p2 q2 p1 q1 p3 q3
      -- the pairs of values: the defaults, and those of the entries
      let W : Value × Value → Prop := fun w =>
        w = (d, d') ∨ w = (f, f') ∨ ∃ p ∈ ps ++ qs, w = p.2
      have agv : ∀ v w, W v → W w → Agree O Ps P v.1 v.2 w.1 w.2 := by
        have good : ∀ w, W w → HasS O Ps F Rep B w.1 ∧ sizeOf w.2 < N ∧ Lows Ps K Q w.1 w.2 := by
          rintro w (rfl | rfl | ⟨p, hp, rfl⟩)
          · exact ⟨h1, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sa), ld⟩
          · exact ⟨h2, Nat.lt_of_lt_of_le size_map_default (Nat.le_of_lt_succ sb), mf⟩
          rcases List.mem_append.1 hp with h | h
          · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL ps := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR ps := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨wx _ _ m, Nat.lt_of_lt_of_le (size_map_val m') (Nat.le_of_lt_succ sa), lv p h⟩
          · have m : MapEntry.MapEntry p.1.1 p.2.1 ∈ mapL qs := List.mem_map.2 ⟨p, h, rfl⟩
            have m' : MapEntry.MapEntry p.1.2 p.2.2 ∈ mapR qs := List.mem_map.2 ⟨p, h, rfl⟩
            exact ⟨wy _ _ m, Nat.lt_of_lt_of_le (size_map_val m') (Nat.le_of_lt_succ sb), mv p h⟩
        intro v w hv hw
        obtain ⟨p1, p2, p3⟩ := good v hv
        obtain ⟨q1, q2, q3⟩ := good w hw
        exact ih B _ _ _ _ p2 q2 p1 q1 p3 q3
      have gL : ∀ x, MapVal (mapL ps ++ mapL qs) d x ∨ MapVal (mapL ps ++ mapL qs) f x →
          ∃ w, W w ∧ w.1 = x := by
        rintro x ((rfl | ⟨k, hk⟩) | (rfl | ⟨k, hk⟩))
        · exact ⟨_, .inl rfl, rfl⟩
        · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
          exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
        · exact ⟨_, .inr (.inl rfl), rfl⟩
        · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
          exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
      have gR : ∀ x, MapVal (mapR ps ++ mapR qs) d' x ∨ MapVal (mapR ps ++ mapR qs) f' x →
          ∃ w, W w ∧ w.2 = x := by
        rintro x ((rfl | ⟨k, hk⟩) | (rfl | ⟨k, hk⟩))
        · exact ⟨_, .inl rfl, rfl⟩
        · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
          exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
        · exact ⟨_, .inr (.inl rfl), rfl⟩
        · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
          exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
      refine ⟨_, veq_map hO (eqB O Ps) i1.2 ?_ ?_, ?_⟩
      · intro x _ hx y _ hy
        rw [← List.map_append] at hx hy
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hx; cases e
        obtain ⟨q, hq, e⟩ := List.mem_map.1 hy; cases e
        exact (agk p hp q hq).left
      · intro x y hx hy
        obtain ⟨v, hv, rfl⟩ := gL x hx
        obtain ⟨w, hw, rfl⟩ := gL y hy
        exact (agv v w hv hw).left
      · have hv : ∀ v w, (v = (d, d') ∨ ∃ p ∈ ps, v = p.2) → (w = (f, f') ∨ ∃ q ∈ qs, w = q.2) →
            eqB O Ps v.1 w.1 = eqB O P v.2 w.2 := fun v w h h' =>
          (agv v w (h.imp id fun ⟨p, hp, e⟩ => .inr ⟨p, List.mem_append_left _ hp, e⟩)
            (.inr (h'.imp id fun ⟨p, hp, e⟩ => ⟨p, List.mem_append_right _ hp, e⟩))).eq
        have hk : ∀ k ∈ ps ++ qs,
            (∀ p ∈ ps, eqB O Ps p.1.1 k.1.1 = eqB O P p.1.2 k.1.2) ∧
              ∀ q ∈ qs, eqB O Ps q.1.1 k.1.1 = eqB O P q.1.2 k.1.2 := fun k hk =>
          ⟨fun p hp => (agk p (List.mem_append_left _ hp) k hk).eq,
            fun q hq => (agk q (List.mem_append_right _ hq) k hk).eq⟩
        have hc : countB (eqB O Ps) (mapL ps ++ mapL qs) = countB (eqB O P) (mapR ps ++ mapR qs) := by
          rw [← List.map_append, ← List.map_append]
          exact countB_map fun p hp q hq => (agk p hp q hq).eq
        have e : mapEqC (eqB O Ps) (keyN A) (mapL ps) d (mapL qs) f =
            mapEqC (eqB O P) (keyN A) (mapR ps) d' (mapR qs) f' := by
          unfold mapEqC coverB
          rw [sameEntriesB_map hv fun k h => hk k (List.mem_append_left _ h),
            sameEntriesB_map hv fun k h => hk k (List.mem_append_right _ h),
            hv (d, d') (f, f') (.inl rfl) (.inl rfl), hc]
        rw [e]
        refine veq_map hO (eqB O P) ((countIs_congr j1).1 (countIs_free i1.1 i1.2)) ?_ ?_
        · intro x _ hx y _ hy
          rw [← List.map_append] at hx hy
          obtain ⟨p, hp, e⟩ := List.mem_map.1 hx; cases e
          obtain ⟨q, hq, e⟩ := List.mem_map.1 hy; cases e
          exact (agk p hp q hq).right
        · intro x y hx hy
          obtain ⟨v, hv, rfl⟩ := gR x hx
          obtain ⟨w, hw, rfl⟩ := gR y hy
          exact (agv v w hv hw).right
    | @adt s c tps ss vs hs1 he1 hf1 hx hxs =>
      cases hb with
      | quot hs2 he2 _ =>
        have := (sort_equality_same hs2 hs1).trans he1; rw [he2] at this; cases this
      | @adt _ d _ ts ws hs2 he2 hf2 hy hys =>
      cases la with
      | base h => simp [baseKind] at h
      | quot h => rw [he1] at h; cases h
      | @adt _ c' _ _ ps _ kc lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | quot h => rw [he2] at h; cases h
      | @adt _ d' _ _ qs _ kd lq =>
      by_cases hcd : c = d
      · subst hcd
        rw [kc] at kd; cases kd
        rw [hf1] at hf2; cases hf2
        obtain ⟨r, h1, h2⟩ := agree_values (Ps := Ps) (P := P) hO (by simpa using hx.trans hy.symm)
          fun r hr => by
            obtain ⟨S, s1, s2⟩ := zip_shape hx hy hxs hys r hr
            have m := List.of_mem_zip (a := r.1) (b := r.2) hr
            exact ih S _ _ _ _ (Nat.lt_of_lt_of_le (size_adt (mem_snd m.1)) (Nat.le_of_lt_succ sa))
              (Nat.lt_of_lt_of_le (size_adt (mem_snd m.2)) (Nat.le_of_lt_succ sb)) s1 s2
              (lp _ m.1) (lq _ m.2)
        exact ⟨r, by simpa only [Veq, ve_adt_none hO he1, ite_true] using h1,
          by simpa only [Veq, ve_adt_none hO (hne _), ite_true] using h2⟩
      · have hcd' : c' ≠ d' := fun h => hcd (hK c d c' kc (h ▸ kd))
        exact ⟨false, ev_const fun m => by simp only [ve_adt_none hO he1, hcd, ite_false],
          ev_const fun m => by simp only [ve_adt_none hO (hne _), hcd', ite_false]⟩
    | @quot s c f tps x hs1 he1 hx =>
      have hA : HasS O Ps F Rep (.adt s tps) (.ADTV c tps [x]) := .quot hs1 he1 hx
      have qa := la.quot_inv rfl he1
      have hB := hb
      cases hb with
      | adt hs2 he2 _ _ _ =>
        have := (sort_equality_same hs1 hs2).trans he2; rw [he1] at this; cases this
      | @quot _ d g _ y hs2 he2 hy =>
      exact hQ s tps _ _ _ _ sa sb hA hB qa (lb.quot_inv rfl he2)

/-- The lowering of the values of a shape keeps their comparison, where that of the values of
quotients does. -/
theorem lows_veq (hO : O.SoundRest) (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hQ : KeepsEq O Ps P F Rep Q)
    {T : Shape} {a a' b b' : Value} (ha : HasS O Ps F Rep T a) (hb : HasS O Ps F Rep T b)
    (la : Lows Ps K Q a a') (lb : Lows Ps K Q b b') : Agree O Ps P a a' b b' :=
  lows_veq_below hO hne hK (sizeOf a' + sizeOf b' + 1) (hQ.below _) T a a' b b' (by omega) (by omega)
    ha hb la lb

/-- What a comparison of the source gives at some fuel, that of the lowered values gives with
enough fuel. -/
theorem lows_value_eq (hO : O.Sound) (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hQ : KeepsEq O Ps P F Rep Q)
    {T : Shape} {a a' b b' : Value} (ha : HasS O Ps F Rep T a) (hb : HasS O Ps F Rep T b)
    (la : Lows Ps K Q a a') (lb : Lows Ps K Q b b') {n : Int} {r : Bool}
    (h : O.value_eq Ps n a b = .Ok r) : ∀ m, O.value_eq P m a' b' = .Ok r := by
  obtain ⟨r', h1, h2⟩ := lows_veq hO.toSoundRest hne hK hQ ha hb la lb
  cases veq_unique ((veq_iff hO).2 ⟨n, h⟩) h1
  obtain ⟨k, hk⟩ := h2.at
  intro m
  rw [value_eq_fuel hO hne m k]; exact hk

/-- The lowering of the values of quotients to those of their classes keeps their comparison,
where `P` compares the values `low` of constructions, each equal to itself, and those of different
classes as different. -/
theorem keepsEq_lowQ (hO : O.Sound) (hL : Laws O Ps Rep) (low : Value → Value)
    (hself : ∀ s tps a, HasS O Ps F Rep (.adt s tps) a → Veq O P (low a) (low a) true)
    (hlow : ∀ s tps a b, HasS O Ps F Rep (.adt s tps) a → HasS O Ps F Rep (.adt s tps) b →
      Veq O Ps a b false → Veq O P (low a) (low b) false) :
    KeepsEq O Ps P F Rep fun a a' =>
      ∃ s tps, HasS O Ps F Rep (.adt s tps) a ∧ a' = lowQ low O Ps F Rep (.adt s tps) a := by
  rintro s tps a _ b _ ha hb ⟨s1, t1, ha1, rfl⟩ ⟨s2, t2, hb2, rfl⟩
  have same : ∀ {s s' : Id} {t t' : List Ty} {v : Value}, HasS O Ps F Rep (.adt s t) v →
      HasS O Ps F Rep (.adt s' t') v → s = s' ∧ t = t' := by
    intro s s' t t' v h h'
    cases h with
    | adt h1 => cases h' with
      | adt h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
      | quot h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
    | quot h1 => cases h' with
      | adt h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
      | quot h2 => rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := same ha ha1
  obtain ⟨rfl, rfl⟩ := same hb hb2
  obtain ⟨ca, ea⟩ := canon_spec hO hL ha
  obtain ⟨cb, eb⟩ := canon_spec hO hL hb
  obtain ⟨r, hr⟩ := veq_total hO hL ha hb
  refine ⟨r, hr, ?_⟩
  cases r
  · exact hlow _ _ _ _ ca cb (veq_congr_right hO hL hb cb ca eb (veq_eucl hO hL ha ca hb ea hr))
  · unfold lowQ
    rw [(canon_eq_iff hO hL ha hb).2 hr]
    exact hself _ _ _ cb

/-- Lowering two maps preserves comparison for **any** key types `a, a'` related by a
`CountsSame.CountBisim` (supporting renamed/monomorphized/recursive ADTs, finite or infinite,
tuples, sets, maps, and all primitives) and **any** program-level count `N` (`CountIs Ps a N`). -/
theorem lows_map_agree_bisim (hO : O.SoundRest) {RK : Ty → Ty → Prop}
    (H : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) RK)
    {a b a' b' a2 b2 a2' b2' : Ty} {N : Option Int}
    {ps qs : List ((Value × Value) × (Value × Value))} {d d' f f' : Value}
    (hN : CountIs Ps a N) (hR : RK (erase a) (erase a'))
    (hka : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1.1 p.1.2 q.1.1 q.1.2)
    (hva : ∀ v w, (v = (d, d') ∨ v = (f, f') ∨ ∃ p ∈ ps ++ qs, v = p.2) →
      (w = (d, d') ∨ w = (f, f') ∨ ∃ q ∈ ps ++ qs, w = q.2) →
      Agree O Ps P v.1 v.2 w.1 w.2) :
    Agree O Ps P (.MapV a b (mapL ps) d) (.MapV a' b' (mapR ps) d')
      (.MapV a2 b2 (mapL qs) f) (.MapV a2' b2' (mapR qs) f') := by
  let W : Value × Value → Prop := fun w => w = (d, d') ∨ w = (f, f') ∨ ∃ p ∈ ps ++ qs, w = p.2
  have gL : ∀ x, MapVal (mapL ps ++ mapL qs) d x ∨ MapVal (mapL ps ++ mapL qs) f x →
      ∃ w, W w ∧ w.1 = x := by
    rintro x ((rfl | ⟨k, hk⟩) | (rfl | ⟨k, hk⟩))
    · exact ⟨_, .inl rfl, rfl⟩
    · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
      exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
    · exact ⟨_, .inr (.inl rfl), rfl⟩
    · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
      exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
  have gR : ∀ x, MapVal (mapR ps ++ mapR qs) d' x ∨ MapVal (mapR ps ++ mapR qs) f' x →
      ∃ w, W w ∧ w.2 = x := by
    rintro x ((rfl | ⟨k, hk⟩) | (rfl | ⟨k, hk⟩))
    · exact ⟨_, .inl rfl, rfl⟩
    · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
      exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
    · exact ⟨_, .inr (.inl rfl), rfl⟩
    · rw [← List.map_append] at hk; obtain ⟨p, hp, e⟩ := List.mem_map.1 hk; cases e
      exact ⟨_, .inr (.inr ⟨p, hp, rfl⟩), rfl⟩
  refine ⟨_, veq_map hO (eqB O Ps) hN ?_ ?_, ?_⟩
  · intro x _ hx y _ hy
    rw [← List.map_append] at hx hy
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hx; cases e
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hy; cases e
    exact (hka p hp q hq).left
  · intro x y hx hy
    obtain ⟨v, hv, rfl⟩ := gL x hx
    obtain ⟨w, hw, rfl⟩ := gL y hy
    exact (hva v w hv hw).left
  · have hv : ∀ v w, (v = (d, d') ∨ ∃ p ∈ ps, v = p.2) → (w = (f, f') ∨ ∃ q ∈ qs, w = q.2) →
        eqB O Ps v.1 w.1 = eqB O P v.2 w.2 := fun v w h h' =>
      (hva v w (h.imp id fun ⟨p, hp, e⟩ => .inr ⟨p, List.mem_append_left _ hp, e⟩)
        (.inr (h'.imp id fun ⟨p, hp, e⟩ => ⟨p, List.mem_append_right _ hp, e⟩))).eq
    have hk : ∀ k ∈ ps ++ qs,
        (∀ p ∈ ps, eqB O Ps p.1.1 k.1.1 = eqB O P p.1.2 k.1.2) ∧
          ∀ q ∈ qs, eqB O Ps q.1.1 k.1.1 = eqB O P q.1.2 k.1.2 := fun k hk =>
      ⟨fun p hp => (hka p (List.mem_append_left _ hp) k hk).eq,
        fun q hq => (hka q (List.mem_append_right _ hq) k hk).eq⟩
    have hc : countB (eqB O Ps) (mapL ps ++ mapL qs) = countB (eqB O P) (mapR ps ++ mapR qs) := by
      rw [← List.map_append, ← List.map_append]
      exact countB_map fun p hp q hq => (hka p hp q hq).eq
    have e : mapEqC (eqB O Ps) N (mapL ps) d (mapL qs) f =
        mapEqC (eqB O P) N (mapR ps) d' (mapR qs) f' := by
      unfold mapEqC coverB
      rw [sameEntriesB_map hv fun k h => hk k (List.mem_append_left _ h),
        sameEntriesB_map hv fun k h => hk k (List.mem_append_right _ h),
        hv (d, d') (f, f') (.inl rfl) (.inl rfl), hc]
    rw [e]
    refine veq_map hO (eqB O P) (countIs_of_bisim H hR hN) ?_ ?_
    · intro x _ hx y _ hy
      rw [← List.map_append] at hx hy
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hx; cases e
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hy; cases e
      exact (hka p hp q hq).right
    · intro x y hx hy
      obtain ⟨v, hv, rfl⟩ := gR x hx
      obtain ⟨w, hw, rfl⟩ := gR y hy
      exact (hva v w hv hw).right

/-- `lows_map_agree_bisim` specialized to sort renaming `ρ` via `CountsSame.SameOnBy`. -/
theorem lows_map_agree_sameOnBy (hO : O.SoundRest) {ρ : Id → Id} {S : Id → Bool}
    (H : CountsSame.SameOnBy ρ S (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P))
    (C : CountsSame.Closed S (CountsSame.progCtors Ps))
    {a b b' a2 b2 a2' b2' : Ty} {N : Option Int}
    {ps qs : List ((Value × Value) × (Value × Value))} {d d' f f' : Value}
    (ha : CountsSame.inS S (erase a) = true) (hN : CountIs Ps a N)
    (hka : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, Agree O Ps P p.1.1 p.1.2 q.1.1 q.1.2)
    (hva : ∀ v w, (v = (d, d') ∨ v = (f, f') ∨ ∃ p ∈ ps ++ qs, v = p.2) →
      (w = (d, d') ∨ w = (f, f') ∨ ∃ q ∈ ps ++ qs, w = q.2) →
      Agree O Ps P v.1 v.2 w.1 w.2) :
    Agree O Ps P (.MapV a b (mapL ps) d) (.MapV (CountsSame.renameTy ρ a) b' (mapR ps) d')
      (.MapV a2 b2 (mapL qs) f) (.MapV a2' b2' (mapR qs) f') :=
  lows_map_agree_bisim hO (CountsSame.sameOnBy_countBisim H C) hN
    ⟨ha, (CountsSame.renameTy_erase ρ a).symm⟩ hka hva

end Main

end Inox.Quotient
