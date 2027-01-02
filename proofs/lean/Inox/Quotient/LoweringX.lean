/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Lowering
public import Inox.Quotient.ExtEq
import all Inox.Semantics

@[expose] public section


/-!
# Lowered values are compared as `ext_equal` compares the values of the source

The values of a quotient whose equivalence is a proposition are compared by `ext_equal`, not by
`value_eq`, whose comparison of them is stuck (`Inox/Quotient/ExtEq.lean`, `XEq`). A lowering of the
values of a shape keeps `XEq` (`lows_xeq`): two values of the source are equal by `XEq` exactly where
the lowered values are equal by the structural comparison of the lowered program, which has no
quotients, if the lowering of the values of quotients does (`KeepsEqX`). It lowers the values of
datatypes, tuples and sets of quotients of any kind element by element, as `lows_veq` does, and those
of bags and maps, which hold only quotients whose equivalences give Booleans, as `lows_veq` says.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {RK : Ty → Ty → Prop} {K : Id → Option Id} {Q : Value → Value → Prop}

/-- `a` and `b` are equal in `Ps` by `XEq` where `a'` and `b'` compare as `true` in `P`, which compares
them with enough fuel. -/
def AgreeX (O : Oracle) (Ps P : Program) (a a' b b' : Value) : Prop :=
  ∃ r, Veq O P a' b' r ∧ (XEq O Ps a b ↔ r = true)

/-- `Q` keeps the equality of the values of the quotients. -/
def KeepsEqX (O : Oracle) (Ps P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (Q : Value → Value → Prop) : Prop :=
  ∀ s tps a a' b b', HasX O Ps F Rep (.adt s tps) a → HasX O Ps F Rep (.adt s tps) b →
    Q a a' → Q b b' → AgreeX O Ps P a a' b b'

/-- `KeepsEqX` of the values lowered to values of sizes below `N`. -/
def KeepsEqXBelow (O : Oracle) (Ps P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (Q : Value → Value → Prop) (N : Nat) : Prop :=
  ∀ s tps a a' b b', sizeOf a' < N → sizeOf b' < N → HasX O Ps F Rep (.adt s tps) a →
    HasX O Ps F Rep (.adt s tps) b → Q a a' → Q b b' → AgreeX O Ps P a a' b b'

theorem KeepsEqX.below (h : KeepsEqX O Ps P F Rep Q) (N : Nat) : KeepsEqXBelow O Ps P F Rep Q N :=
  fun s tps _ _ _ _ _ _ => h s tps _ _ _ _

theorem KeepsEqXBelow.le {N M : Nat} (h : KeepsEqXBelow O Ps P F Rep Q M) (hN : N ≤ M) :
    KeepsEqXBelow O Ps P F Rep Q N := fun s tps _ _ _ _ ha hb =>
  h s tps _ _ _ _ (Nat.lt_of_lt_of_le ha hN) (Nat.lt_of_lt_of_le hb hN)

theorem AgreeX.right {a a' b b' : Value} (h : AgreeX O Ps P a a' b b') :
    Veq O P a' b' (eqB O P a' b') := veq_eqB ⟨_, h.choose_spec.1⟩

theorem AgreeX.iff {a a' b b' : Value} (h : AgreeX O Ps P a a' b b') :
    XEq O Ps a b ↔ eqB O P a' b' = true := by
  obtain ⟨r, h1, h2⟩ := h; rw [eqB_of_veq h1]; exact h2

/-! The equality of each kind of values, unfolded. -/

theorem xeq_tuple_iff {xs ys : List Value} :
    XEq O Ps (.TupleV xs) (.TupleV ys) ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, XEq O Ps p.1 p.2 :=
  ⟨fun h => by cases h with | tuple a b => exact ⟨a, b⟩ | base hk => simp [baseKind] at hk,
    fun ⟨a, b⟩ => .tuple a b⟩

theorem xeq_adt_none_iff {c d : Id} {tps tps' : List Ty} {xs ys : List Value}
    (hc : sort_equality Ps c = none) :
    XEq O Ps (.ADTV c tps xs) (.ADTV d tps' ys) ↔
      c = d ∧ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, XEq O Ps p.1 p.2 := by
  constructor
  · intro h
    cases h with
    | adt _ a b => exact ⟨rfl, a, b⟩
    | quot hc' => rw [hc] at hc'; cases hc'
    | base hk => simp [baseKind] at hk
  · rintro ⟨rfl, a, b⟩; exact .adt hc a b

theorem xeq_set_iff {b b' : Ty} {xs ys : List Value} :
    XEq O Ps (.SetV b xs) (.SetV b' ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, XEq O Ps x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, XEq O Ps x y) := by
  constructor
  · intro h
    cases h with
    | set R hR h1 h2 =>
      exact ⟨fun x hx => (h1 x hx).imp fun y ⟨hy, r⟩ => ⟨hy, hR _ _ r⟩,
        fun y hy => (h2 y hy).imp fun x ⟨hx, r⟩ => ⟨hx, hR _ _ r⟩⟩
    | base hk => simp [baseKind] at hk
  · rintro ⟨h1, h2⟩; exact .set (XEq O Ps) (fun _ _ h => h) h1 h2

/-- Lists of pairs of lowered values that agree are equal where the lowered lists are. -/
theorem xeq_list_iff {ps qs : List (Value × Value)} (hl : ps.length = qs.length)
    (ag : ∀ r ∈ ps.zip qs, AgreeX O Ps P r.1.1 r.1.2 r.2.1 r.2.2) :
    ((ps.map (·.1)).length = (qs.map (·.1)).length ∧
        ∀ p ∈ (ps.map (·.1)).zip (qs.map (·.1)), XEq O Ps p.1 p.2) ↔
      listEqB (eqB O P) (ps.map (·.2)) (qs.map (·.2)) = true := by
  simp only [List.length_map, hl, true_and, listEqB, List.zip_map, List.all_map, List.all_eq_true,
    List.forall_mem_map, Function.comp_apply, Prod.map_fst, Prod.map_snd]
  exact ⟨fun h r hr => (ag r hr).iff.1 (h r hr), fun h r hr => (ag r hr).iff.2 (h r hr)⟩

/-! On the shapes whose equivalences give Booleans, `AgreeX` is `Agree`. -/

section Bool
variable (hO : O.Sound) (hL : GLaws O Ps Rep)
include hO hL

theorem agree_of_agreeX {T : Shape} {a a' b b' : Value} (ha : HasS O Ps F (BoolRep O Ps Rep) T a)
    (hb : HasS O Ps F (BoolRep O Ps Rep) T b) (h : AgreeX O Ps P a a' b b') : Agree O Ps P a a' b b' := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨r, ?_, h1⟩
  rw [xeq_iff_veq hO hL ha hb] at h2
  obtain ⟨r0, h0⟩ := veq_total hO hL.bool ha hb
  cases r
  · cases r0
    · exact h0
    · exact absurd (h2.1 h0) Bool.false_ne_true
  · exact h2.2 rfl

theorem agreeX_of_agree {T : Shape} {a a' b b' : Value} (ha : HasS O Ps F (BoolRep O Ps Rep) T a)
    (hb : HasS O Ps F (BoolRep O Ps Rep) T b) (h : Agree O Ps P a a' b b') : AgreeX O Ps P a a' b b' := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨r, h2, ?_⟩
  rw [xeq_iff_veq hO hL ha hb]
  exact ⟨fun h => veq_unique h1 h, fun e => e ▸ h1⟩

theorem KeepsEqXBelow.bool {N : Nat} (h : KeepsEqXBelow O Ps P F Rep Q N) :
    KeepsEqBelow O Ps P F (BoolRep O Ps Rep) Q N := fun s tps _ _ _ _ sa sb ha hb qa qb =>
  agree_of_agreeX hO hL ha hb (h s tps _ _ _ _ sa sb (hasX_of_hasS ha) (hasX_of_hasS hb) qa qb)

end Bool

open Classical in
/-- The lowering of the values of a shape keeps `XEq`, where that of the values of quotients that they
hold does. -/
theorem lows_xeq_below (hO : O.Sound) (hL : GLaws O Ps Rep) (hne : ∀ c, sort_equality P c = none)
    (hRK : KeysKept Ps P RK) (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) :
    ∀ (N : Nat) (_ : KeepsEqXBelow O Ps P F Rep Q N) (T : Shape) (a a' b b' : Value), sizeOf a' < N →
      sizeOf b' < N → HasX O Ps F Rep T a → HasX O Ps F Rep T b → Lows Ps RK K Q a a' → Lows Ps RK K Q b b' →
      AgreeX O Ps P a a' b b'
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, hQ, T, a, a', b, b', sa, sb, ha, hb, la, lb => by
    have ih := lows_xeq_below hO hL hne hRK hK N (hQ.le (Nat.le_succ N))
    cases ha with
    | base hk =>
      cases hb with | base hk' =>
      cases la <;> try (simp [baseKind] at hk; done)
      cases lb <;> try (simp [baseKind] at hk'; done)
      refine ⟨_, ev_const fun m => ve_base hO.toSoundRest hk hk' m, ?_⟩
      rw [decide_eq_true_iff]
      constructor
      · intro h; cases h with | base _ => rfl | _ => simp [baseKind] at hk
      · rintro rfl; exact .base hk
    | bag h0 =>
      cases hb with | bag h0' =>
      exact agreeX_of_agree hO hL h0 h0'
        (lows_veq_below hO.toSoundRest hne hRK hK (N + 1) (hQ.bool hO hL) _ _ _ _ _ sa sb h0 h0' la lb)
    | map h0 =>
      cases hb with | map h0' =>
      exact agreeX_of_agree hO hL h0 h0'
        (lows_veq_below hO.toSoundRest hne hRK hK (N + 1) (hQ.bool hO hL) _ _ _ _ _ sa sb h0 h0' la lb)
    | tuple hx hxs =>
      cases hb with | tuple hy hys =>
      cases la with
      | base h => simp [baseKind] at h
      | @tuple ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @tuple qs lq =>
      have hl : ps.length = qs.length := by simpa using hx.trans hy.symm
      have ag : ∀ r ∈ ps.zip qs, AgreeX O Ps P r.1.1 r.1.2 r.2.1 r.2.2 := fun r hr => by
        obtain ⟨S, s1, s2⟩ := zip_shape hx hy hxs hys r hr
        have m := List.of_mem_zip (a := r.1) (b := r.2) hr
        exact ih S _ _ _ _ (Nat.lt_of_lt_of_le (size_tuple (mem_snd m.1)) (Nat.le_of_lt_succ sa))
          (Nat.lt_of_lt_of_le (size_tuple (mem_snd m.2)) (Nat.le_of_lt_succ sb)) s1 s2
          (lp _ m.1) (lq _ m.2)
      have E := ev_values_eq (O := O) (P := P) hO.toSoundRest (eqB O P) (xs := ps.map (·.2))
        (ys := qs.map (·.2)) (by simpa using hl) fun p hp => by
          rw [List.zip_map] at hp
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
          exact (ag r hr).right
      refine ⟨_, by simpa only [Veq, ve_tuple hO.toSoundRest] using E, ?_⟩
      rw [xeq_tuple_iff]
      exact xeq_list_iff hl ag
    | @set S _ _ hxs =>
      cases hb with | set hys =>
      cases la with
      | base h => simp [baseKind] at h
      | @set _ _ ps lp =>
      cases lb with
      | base h => simp [baseKind] at h
      | @set _ _ qs lq =>
      have good : ∀ p ∈ ps ++ qs, HasX O Ps F Rep S p.1 ∧ sizeOf p.2 < N ∧ Lows Ps RK K Q p.1 p.2 := by
        intro p hp
        rcases List.mem_append.1 hp with h | h
        · exact ⟨hxs _ (mem_fst h),
            Nat.lt_of_lt_of_le (size_set (mem_snd h)) (Nat.le_of_lt_succ sa), lp p h⟩
        · exact ⟨hys _ (mem_fst h),
            Nat.lt_of_lt_of_le (size_set (mem_snd h)) (Nat.le_of_lt_succ sb), lq p h⟩
      have ag : ∀ p ∈ ps ++ qs, ∀ q ∈ ps ++ qs, AgreeX O Ps P p.1 p.2 q.1 q.2 := by
        intro p hp q hq
        obtain ⟨p1, p2, p3⟩ := good p hp
        obtain ⟨q1, q2, q3⟩ := good q hq
        exact ih S _ _ _ _ p2 q2 p1 q1 p3 q3
      have hP := fun p (hp : p ∈ ps) => List.mem_append_left qs hp
      have hQ' := fun q (hq : q ∈ qs) => List.mem_append_right ps hq
      refine ⟨_, veq_set hO.toSoundRest (eqB O P) fun x hx y hy => ?_, ?_⟩
      · rw [← List.map_append] at hx hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
        exact (ag p hp q hq).right
      · rw [xeq_set_iff]
        simp only [setEqB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx'
            obtain ⟨y, hy, e⟩ := h1 p.1 (mem_fst hp)
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
            exact ⟨q.2, mem_snd hq, (ag q (hQ' q hq) p (hP p hp)).iff.1
              (xeq_symm hO hL (good p (hP p hp)).1 (good q (hQ' q hq)).1 e)⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy'
            obtain ⟨x, hx, e⟩ := h2 q.1 (mem_fst hq)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            exact ⟨p.2, mem_snd hp, (ag p (hP p hp) q (hQ' q hq)).iff.1 e⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun x hx => ?_, fun y hy => ?_⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            obtain ⟨y', hy', e⟩ := h1 p.2 (mem_snd hp)
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy'
            exact ⟨q.1, mem_fst hq, xeq_symm hO hL (good q (hQ' q hq)).1 (good p (hP p hp)).1
              ((ag q (hQ' q hq) p (hP p hp)).iff.2 e)⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
            obtain ⟨x', hx', e⟩ := h2 q.2 (mem_snd hq)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx'
            exact ⟨p.1, mem_fst hp, (ag p (hP p hp) q (hQ' q hq)).iff.2 e⟩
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
        have hl : ps.length = qs.length := by simpa using hx.trans hy.symm
        have ag : ∀ r ∈ ps.zip qs, AgreeX O Ps P r.1.1 r.1.2 r.2.1 r.2.2 := fun r hr => by
          obtain ⟨S, s1, s2⟩ := zip_shape hx hy hxs hys r hr
          have m := List.of_mem_zip (a := r.1) (b := r.2) hr
          exact ih S _ _ _ _ (Nat.lt_of_lt_of_le (size_adt (mem_snd m.1)) (Nat.le_of_lt_succ sa))
            (Nat.lt_of_lt_of_le (size_adt (mem_snd m.2)) (Nat.le_of_lt_succ sb)) s1 s2
            (lp _ m.1) (lq _ m.2)
        have E := ev_values_eq (O := O) (P := P) hO.toSoundRest (eqB O P) (xs := ps.map (·.2))
          (ys := qs.map (·.2)) (by simpa using hl) fun p hp => by
            rw [List.zip_map] at hp
            obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
            exact (ag r hr).right
        refine ⟨_, by simpa only [Veq, ve_adt_none hO.toSoundRest (hne _), ite_true] using E, ?_⟩
        rw [xeq_adt_none_iff he1]
        change _ ↔ listEqB (eqB O P) _ _ = true
        rw [← xeq_list_iff hl ag]
        simp
      · have hcd' : c' ≠ d' := fun h => hcd (hK c d c' kc (h ▸ kd))
        refine ⟨false, ev_const fun m => by simp only [ve_adt_none hO.toSoundRest (hne _), hcd',
          ite_false], ?_⟩
        rw [xeq_adt_none_iff he1]
        simp [hcd]
    | @quot s c f tps x hs1 he1 hx =>
      have hA : HasX O Ps F Rep (.adt s tps) (.ADTV c tps [x]) := .quot hs1 he1 hx
      have qa := la.quot_inv rfl he1
      have hB := hb
      cases hb with
      | adt hs2 he2 _ _ _ =>
        have := (sort_equality_same hs1 hs2).trans he2; rw [he1] at this; cases this
      | @quot _ d g _ y hs2 he2 hy =>
      exact hQ s tps _ _ _ _ sa sb hA hB qa (lb.quot_inv rfl he2)

/-- The lowering of the values of a shape keeps `XEq`, where that of the values of quotients does. -/
theorem lows_xeq (hO : O.Sound) (hL : GLaws O Ps Rep) (hne : ∀ c, sort_equality P c = none)
    (hRK : KeysKept Ps P RK) (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) (hQ : KeepsEqX O Ps P F Rep Q)
    {T : Shape} {a a' b b' : Value} (ha : HasX O Ps F Rep T a) (hb : HasX O Ps F Rep T b)
    (la : Lows Ps RK K Q a a') (lb : Lows Ps RK K Q b b') : AgreeX O Ps P a a' b b' :=
  lows_xeq_below hO hL hne hRK hK (sizeOf a' + sizeOf b' + 1) (hQ.below _) T a a' b b' (by omega) (by omega)
    ha hb la lb

end

end Inox.Quotient
