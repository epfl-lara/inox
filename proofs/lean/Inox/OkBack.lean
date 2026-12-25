/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedBack
public import Inox.ValueEq
public import Inox.MapKeysEq
import all Inox.Semantics

@[expose] public section

/-!
# The input decides the comparisons that the encoded program decides

Where the encoded program finds two values equal or distinct, the input finds the values that they encode so
too, with enough fuel (`rel_value_eq_ok`). This holds at every kind: of functions, which neither program
compares, of sorts with an equality of their own, and of bags. `rel_value_eq_agree` says it at the same fuel,
where no sort has an equality of its own.

So the keys of maps cover the type of keys in the one program where they do in the other
(`rel_covers`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {eq b1 b2 : Id}

/-- More fuel doesn't change how a program compares two values. -/
theorem value_eq_ok_le {Q : Program} (hO : O.Sound) {n m : Int} (h : n ≤ m) {a b : Value} {r : Bool}
    (e : O.value_eq Q n a b = .Ok r) : O.value_eq Q m a b = .Ok r :=
  Inox.Bridge.Le.ok (Inox.Bridge.value_eq_mono_all hO h a b) e

/-- All programs compare the values of the primitive types alike, with any fuel. -/
theorem value_eq_prim (hO : O.Sound) (Q Q' : Program) (n m : Int) {c : Inox.Prim.PrimC} {v w : Value}
    (hv : c.has v = true) (hw : c.has w = true) : O.value_eq Q n v w = O.value_eq Q' m v w := by
  rw [hO.value_eq Q n v w, hO.value_eq Q' m v w]
  cases v <;> cases c <;> simp only [Inox.Prim.PrimC.has, Bool.false_eq_true] at hv <;>
    cases w <;> rfl

/-- Where the input decides a comparison, it decides it as the encoded program. -/
theorem ok_of_total (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} {a a' b b' : Value}
    (ha : Rel O P N R E T0 S k a a') (hb : Rel O P N R E T0 S k b b') {r0 : Bool} {m : Int}
    (h0 : ∀ f, m ≤ f → O.value_eq Ps f a b = .Ok r0) {fuel : Int} {r : Bool}
    (h : O.value_eq P fuel a' b' = .Ok r) :
    Up False fuel fun f => O.value_eq Ps f a b = .Ok r := by
  obtain ⟨n, -, hn⟩ := hB.value_eq a a' b b' _ ha hb (h0 m (Int.le_refl _))
  have e := value_eq_ok_le hB.sound (Int.le_max_left fuel n) h
  rw [hn _ (Int.le_max_right fuel n)] at e
  cases e
  exact ⟨m, False.elim, h0⟩

/-- `rel_value_eq_ok`, for values of a size below `n`. -/
theorem rel_value_eq_ok_size (hB : EqBase O Ps P N R E T0 S eq b1 b2) : ∀ (n : Nat) {k : Kind}
    {fuel : Int}, EqUp O P Ps False fuel fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n := by
  have hO := hB.sound
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k fuel a' a b' b r ⟨h, ha⟩ ⟨hb, hbn⟩ hr
  have const : O.value_eq P fuel a' b' = O.value_eq Ps fuel a b →
      (∀ f, O.value_eq Ps f a b = O.value_eq Ps fuel a b) → Up False fuel fun f => O.value_eq Ps f a b = .Ok r :=
    fun e e' => ⟨fuel, False.elim, fun f _ => (e' f).trans (e.symm.trans hr)⟩
  have h' := h
  have hb' := hb
  cases h with
  | closure | const | prop =>
    rw [hO.value_eq] at hr
    cases hr
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      exact ⟨fuel, False.elim, fun f _ => (value_eq_prim hO Ps P f fuel hv hw).trans hr⟩
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 S k) zs zs' →
        Each (fun v' v => Rel O P N R E T0 S k v v' ∧ sizeOf v < n) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.symm (R := fun v v' => Rel O P N R E T0 S k v v' ∧ sizeOf v < n)
        (each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩)
    exact set_eq_up hO ih (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ hr
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd hkt _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
        Each (EntryRel (fun v' v => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
          (fun v' v => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) zs' zs := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      Each.imp (fun _ _ h => h.symm) (Each.symm (R := EntryRel
        (fun v v' => Rel O P N R E T0 S kk v v' ∧ sizeOf v < n)
        (fun v v' => Rel O P N R E T0 S kv v v' ∧ sizeOf v < n)) (each_iff.2 ⟨h1, fun
          | .MapEntry k w, .MapEntry k' w', hm => by
            have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩))
    exact map_eq_count hO ih ih ⟨hd, by omega⟩ ⟨he', by omega⟩ (small (by omega) hx) (small (by omega) hy)
      _ _ _ _ _ _ _ _ (sameCount.symm (hB.counts kt kt' hkt.1)) hr
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      cases hfo : S.foElem i
      · rcases passed_cases (hB.passed i hfo _ _ hv) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
        rcases passed_cases (hB.passed i hfo _ _ hw) with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
          (refine const ?_ fun f => ?_ <;> simp only [hO.value_eq Ps, hO.value_eq P])
      obtain ⟨m, hm⟩ := ((hB.keyS i hfo).eq _ _ ⟨_, hv⟩ ⟨_, hw⟩).ev
      exact ok_of_total hB h' hb' hm hr
  | other a n =>
    cases hb
    refine const ?_ fun f => ?_ <;> simp only [hO.value_eq Ps, hO.value_eq P]
  | int n =>
    cases hb
    refine const ?_ fun f => ?_ <;> simp only [hO.value_eq Ps, hO.value_eq P]
  | bool n =>
    cases hb
    refine const ?_ fun f => ?_ <;> simp only [hO.value_eq Ps, hO.value_eq P]
  | bag i t xs c args hxs henc hc _ _ hfo =>
    have hA : S.fo fun _ => false := ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
    obtain ⟨m, hm⟩ := ((rel_keyEq hO hB.keyS hB.quot hB.keyMaps hB.ctorS hB.pctorS hA (k := .bag i) (by simp [foKind])
      (by simpa [elemsFo] using hfo)).eq _ _ ⟨_, h'⟩ ⟨_, hb'⟩).ev
    exact ok_of_total hB h' hb' hm hr
  | tupleNil =>
    cases hb
    refine const ?_ fun f => ?_ <;>
      simp only [hO.value_eq Ps, hO.value_eq P, hO.values_eq Ps, hO.values_eq P]
  | @tupleCons k ks v v' vs vs' h hs =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hs2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hO.value_eq P] at hr
      simp only [] at hr
      rw [hO.values_eq P] at hr
      simp only [] at hr
      cases e1 : O.value_eq P fuel v' w' with
      | Ok s =>
        rw [e1] at hr
        obtain ⟨m, -, hm⟩ := ih (k := k) _ _ _ _ _ ⟨h, by omega⟩ ⟨h2, by omega⟩ e1
        cases s with
        | true =>
          simp only [dite_true] at hr
          obtain ⟨m', -, hm'⟩ := ih (k := .tuple ks) (fuel := fuel) (.TupleV vs') (.TupleV vs) (.TupleV ws')
            (.TupleV ws) r ⟨hs, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hs2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hO.value_eq P]; exact hr)
          refine ⟨max m m', False.elim, fun f hf => ?_⟩
          show O.value_eq Ps f _ _ = _
          have e2 : O.value_eq Ps f _ _ = _ := hm' f (by omega)
          rw [hO.value_eq Ps] at e2 ⊢
          simp only [] at e2 ⊢
          rw [hO.values_eq Ps]
          simp only []
          rw [show O.value_eq Ps f v w = _ from hm f (by omega)]
          simp only [dite_true]
          exact e2
        | false =>
          simp only [Bool.false_eq_true, dite_false] at hr
          refine ⟨m, False.elim, fun f hf => ?_⟩
          show O.value_eq Ps f _ _ = _
          rw [hO.value_eq Ps]
          simp only []
          rw [hO.values_eq Ps]
          simp only []
          rw [show O.value_eq Ps f v w = _ from hm f hf]
          simp only [Bool.false_eq_true, dite_false]
          exact hr
      | Stuck => rw [e1] at hr; cases hr
      | OutOfFuel => rw [e1] at hr; cases hr
  | @adt c s fs tps tps' vs vs' h hs _ =>
    rcases Classical.em (S.eqs s = none) with hq | hq
    case inr =>
      obtain ⟨m, hm⟩ := (hB.quot.same s hq _ _ _ _ h' hb' r).2 ⟨fuel, fun f hf => value_eq_ok_le hO hf hr⟩
      exact ⟨m, False.elim, hm⟩
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hs2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hO.value_eq P] at hr
      simp only [(sort_equality_ctorQ (hB.ctor _ _ _ h)).trans hq] at hr
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at hr
        obtain ⟨m, -, hm⟩ := ih (k := .tuple (fs.map Prod.snd)) (fuel := fuel) _ _ _ _ r
          ⟨hs, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hs2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hO.value_eq P]; exact hr)
        refine ⟨m, False.elim, fun f hf => ?_⟩
        show O.value_eq Ps f _ _ = _
        have e : O.value_eq Ps f _ _ = _ := hm f hf
        rw [hO.value_eq Ps] at e ⊢
        simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq, dite_true]
        exact e
      · simp only [hcd, dite_false] at hr
        refine ⟨fuel, False.elim, fun f _ => ?_⟩
        show O.value_eq Ps f _ _ = _
        rw [hO.value_eq Ps]
        simp only [(sort_equality_ctorQ (hB.ctorS _ _ _ h)).trans hq, hcd, dite_false]
        exact hr
  | @app c s fs ks tps tps' vs vs' h hs _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hs2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hO.value_eq P] at hr
      simp only [sort_equality_ctor (hB.pctor _ _ _ h)] at hr
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at hr
        obtain ⟨m, -, hm⟩ := ih (k := .tuple ((substFields ks fs).map Prod.snd)) (fuel := fuel) _ _ _ _ r
          ⟨hs, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hs2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hO.value_eq P]; exact hr)
        refine ⟨m, False.elim, fun f hf => ?_⟩
        show O.value_eq Ps f _ _ = _
        have e : O.value_eq Ps f _ _ = _ := hm f hf
        rw [hO.value_eq Ps] at e ⊢
        simp only [sort_equality_ctor (hB.pctorS _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at hr
        refine ⟨fuel, False.elim, fun f _ => ?_⟩
        show O.value_eq Ps f _ _ = _
        rw [hO.value_eq Ps]
        simp only [sort_equality_ctor (hB.pctorS _ _ _ h), hcd, dite_false]
        exact hr

/-- **Where the encoded program compares two values, the input compares the values that they encode the same way**,
with enough fuel, at every kind. -/
theorem rel_value_eq_ok (hB : EqBase O Ps P N R E T0 S eq b1 b2) {k : Kind} {fuel : Int} :
    EqUp O P Ps False fuel fun v' v => Rel O P N R E T0 S k v v' := fun a' a b' b _ ha hb h =>
  rel_value_eq_ok_size hB (max (sizeOf a) (sizeOf b) + 1) a' a b' b _ ⟨ha, by omega⟩ ⟨hb, by omega⟩ h

/-- The keys of maps that relate cover the type of keys in the input where they do in the encoded program. -/
theorem rel_covers (hB : EqBase O Ps P N R E T0 S eq b1 b2) {kk kv : Kind} {t t' : Ty}
    (ht : TyEnc N t t') {xs xs' ys ys' : List MapEntry}
    (hx : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) xs xs')
    (hy : Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) ys ys') :
    covers O Ps t xs ys = covers O P t' xs' ys' := by
  have hs := hB.counts t t' ht.1
  have flip : ∀ {zs zs' : List MapEntry},
      Each (EntryRel (Rel O P N R E T0 S kk) (Rel O P N R E T0 S kv)) zs zs' →
      Each (EntryRel (fun v' v => Rel O P N R E T0 S kk v v') (fun v' v => Rel O P N R E T0 S kv v v')) zs' zs :=
    fun h => Each.imp (fun
      | .MapEntry _ _, .MapEntry _ _, h => ⟨h.1, h.2⟩) (Each.symm h)
  classical
  rw [Bool.eq_iff_iff]
  constructor
  · intro hc
    obtain ⟨n, hn⟩ := of_decide_eq_true hc
    obtain ⟨m, -, hm⟩ := keys_cover_up hB.sound
      (fun a a' b b' _ ha hb h => (hB.value_eq a a' b b' _ ha hb h).weaken False.elim) hs hx hy hn
    exact decide_eq_true ⟨m, hm m (Int.le_refl _)⟩
  · intro hc
    obtain ⟨n, hn⟩ := of_decide_eq_true hc
    obtain ⟨m, -, hm⟩ := keys_cover_up hB.sound (rel_value_eq_ok hB) (sameCount.symm hs) (flip hx) (flip hy) hn
    exact decide_eq_true ⟨m, hm m (Int.le_refl _)⟩

end

end Inox.Encoded
