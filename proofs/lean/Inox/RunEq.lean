/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Intended
import all Inox.Semantics

@[expose] public section

/-!
# The equality of values, running

`Intended.veq` gives the equality of values of the semantics in as many steps as the values are large,
and compares numbers by a choice, so that Lean compiles it to no code. `rveq` is the same function, in as
many steps as the values are deep (`vdep`), which runs (`rveq_is`).
-/

namespace Inox.Run

open Inox.Semantics Inox.Semantics.Intended

/-- Whether two modes are the same. -/
def rmEq : RoundingMode → RoundingMode → Bool
  | .RNE, .RNE | .RNA, .RNA | .RTP, .RTP | .RTN, .RTN | .RTZ, .RTZ => true
  | _, _ => false

section
variable (eq : Value → Value → Result Bool)

/-- `Intended.step`, that runs. -/
def rstep (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value) : Result Bool :=
  match a, b with
  | .IntV x, .IntV y => .Ok (decide (x = y))
  | .BoolV x, .BoolV y => .Ok (decide (x = y))
  | .UnitV, .UnitV => .Ok true
  | .CharV x, .CharV y => .Ok (decide (x = y))
  | .RealV x x', .RealV y y' => .Ok (decide (x = y) && decide (x' = y'))
  | .StringV x, .StringV y => .Ok (decide (x = y))
  | .BVV s w x, .BVV s' w' y => .Ok (decide (s = s') && decide (w = w') && decide (x = y))
  | .FPV s w x, .FPV s' w' y => .Ok (decide (s = s') && decide (w = w') && decide (x = y))
  | .RoundingModeV x, .RoundingModeV y => .Ok (rmEq x y)
  | .GenericV x x', .GenericV y y' => .Ok (decide (x = y) && decide (x' = y'))
  | .TupleV xs, .TupleV ys => valuesEq eq xs ys
  | .SetV _ xs, .SetV _ ys => match subsetOf eq xs ys with
    | .Ok true => subsetOf eq ys xs
    | r => r
  | .BagV _ xs, .BagV _ ys => match subBag eq xs ys with
    | .Ok true => subBag eq ys xs
    | r => r
  | .MapV t _ xs d, .MapV _ _ ys e =>
    let entries := match sameEntries eq xs xs d ys e with
      | .Ok true => sameEntries eq ys xs d ys e
      | r => r
    match eq d e with
    | .Ok true => entries
    | .Ok false => match keysCover eq P t xs ys with
      | .Ok true => entries
      | r => r
    | r => r
  | .ADTV c tps xs, .ADTV d _ ys => match sort_equality P c with
    | some f => match xs, ys with
      | [x], [y] => match ce f tps [x, y] with
        | .Ok (.BoolV r) => .Ok r
        | .Ok _ => .Stuck
        | .Stuck => .Stuck
        | .OutOfFuel => .OutOfFuel
      | _, _ => .Stuck
    | none => if c = d then valuesEq eq xs ys else .Ok false
  | _, _ => .Stuck

theorem rstep_eq (P : Program) (ce : Id → List Ty → List Value → Result Value) :
    rstep eq P ce = step eq P ce := by
  funext a b
  cases a <;> cases b <;> simp only [rstep, step]
  all_goals try (simp [Bool.and_assoc]; done)
  · next x y => cases x <;> cases y <;> simp [rmEq]
  · cases subsetOf eq _ _ with
    | Ok r => cases r <;> simp
    | _ => simp
  · cases subBag eq _ _ with
    | Ok r => cases r <;> simp
    | _ => simp
  · cases eq _ _ with
    | Ok r =>
      cases r
      · cases keysCover eq P _ _ _ with
        | Ok r =>
          cases r
          · simp
          · cases sameEntries eq _ _ _ _ _ with
            | Ok r => cases r <;> simp
            | _ => simp
        | _ => simp
      · cases sameEntries eq _ _ _ _ _ with
        | Ok r => cases r <;> simp
        | _ => simp
    | _ => simp
  · next c tps xs d _ ys =>
    cases sort_equality P c with
    | none => simp
    | some f =>
      rcases xs with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> rcases ys with _ | ⟨y, _ | ⟨_, _⟩⟩ <;> simp only []
      cases ce f tps [x, y] with
      | Ok r => cases r <;> simp
      | _ => simp

end

mutual
/-- How deep the values that the value holds are nested. -/
def vdep : Value → Nat
  | .TupleV xs | .SetV _ xs | .ADTV _ _ xs => vdeps xs + 1
  | .BagV _ es => bdeps es + 1
  | .MapV _ _ es d => max (mdeps es) (vdep d) + 1
  | _ => 0
def vdeps : List Value → Nat
  | [] => 0
  | x :: xs => max (vdep x) (vdeps xs)
def bdeps : List BagEntry → Nat
  | [] => 0
  | .BagEntry x _ :: xs => max (vdep x) (bdeps xs)
def mdeps : List MapEntry → Nat
  | [] => 0
  | .MapEntry x v :: xs => max (max (vdep x) (vdep v)) (mdeps xs)
end

/-- The equality of values in `k` steps. -/
def rveqN (P : Program) (ce : Id → List Ty → List Value → Result Value) :
    Nat → Value → Value → Result Bool
  | 0 => fun _ _ => .Stuck
  | k + 1 => rstep (rveqN P ce k) P ce

/-- The larger of the depths of two values. -/
def ν (a b : Value) : Nat := max (vdep a) (vdep b)

/-- `Intended.veq`, that runs. -/
def rveq (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value) : Result Bool :=
  rveqN P ce (ν a b + 1) a b

theorem mapGet_dep (eq : Value → Value → Result Bool) {k d r : Value} :
    ∀ {xs : List MapEntry}, mapGet eq xs k d = .Ok r → vdep r ≤ mdeps xs ∨ r = d
  | [], hr => by simp only [mapGet, Result.Ok.injEq] at hr; exact .inr hr.symm
  | .MapEntry x v :: xs, hr => by
    simp only [mapGet] at hr
    simp only [mdeps]
    split at hr
    · split at hr
      · simp only [Result.Ok.injEq] at hr; subst hr; omega
      · rcases mapGet_dep eq hr with h | h
        · omega
        · exact .inr h
    all_goals cases hr

section
variable {eq eq' : Value → Value → Result Bool} {M : Nat}
  (h : ∀ x y, vdep x < M → vdep y < M → eq x y = eq' x y)
include h

theorem dvaluesEq_congr : ∀ (xs ys : List Value), vdeps xs < M → vdeps ys < M →
    valuesEq eq xs ys = valuesEq eq' xs ys
  | [], _, _, _ => by simp only [valuesEq]
  | _ :: _, [], _, _ => by simp only [valuesEq]
  | x :: xr, y :: yr, hx, hy => by
    simp only [vdeps] at hx hy
    simp only [valuesEq, h x y (by omega) (by omega), dvaluesEq_congr xr yr (by omega) (by omega)]

theorem dcontains_congr (v : Value) (hv : vdep v < M) : ∀ (xs : List Value), vdeps xs < M →
    contains eq xs v = contains eq' xs v
  | [], _ => by simp only [contains]
  | x :: xs, hx => by
    simp only [vdeps] at hx
    simp only [contains, h x v (by omega) hv, dcontains_congr v hv xs (by omega)]

theorem dsubsetOf_congr (ys : List Value) (hy : vdeps ys < M) : ∀ (xs : List Value),
    vdeps xs < M → subsetOf eq xs ys = subsetOf eq' xs ys
  | [], _ => by simp only [subsetOf]
  | x :: xs, hx => by
    simp only [vdeps] at hx
    simp only [subsetOf, dcontains_congr h x (by omega) ys hy, dsubsetOf_congr ys hy xs (by omega)]

theorem dbagGet_congr (v : Value) (hv : vdep v < M) : ∀ (xs : List BagEntry), bdeps xs < M →
    bagGet eq xs v = bagGet eq' xs v
  | [], _ => by simp only [bagGet]
  | .BagEntry x n :: xs, hx => by
    simp only [bdeps] at hx
    simp only [bagGet, h x v (by omega) hv, dbagGet_congr v hv xs (by omega)]

theorem dsubBag_congr (ys : List BagEntry) (hy : bdeps ys < M) : ∀ (xs : List BagEntry),
    bdeps xs < M → subBag eq xs ys = subBag eq' xs ys
  | [], _ => by simp only [subBag]
  | .BagEntry x n :: xs, hx => by
    simp only [bdeps] at hx
    simp only [subBag, dbagGet_congr h x (by omega) ys hy, dsubBag_congr ys hy xs (by omega)]

theorem dmapGet_congr (k d : Value) (hk : vdep k < M) : ∀ (xs : List MapEntry), mdeps xs < M →
    mapGet eq xs k d = mapGet eq' xs k d
  | [], _ => by simp only [mapGet]
  | .MapEntry x v :: xs, hx => by
    simp only [mdeps] at hx
    simp only [mapGet, h x k (by omega) hk, dmapGet_congr k d hk xs (by omega)]

theorem dsameEntries_congr (xs ys : List MapEntry) (d e : Value) (hx : mdeps xs < M)
    (hy : mdeps ys < M) (hd : vdep d < M) (he : vdep e < M) : ∀ (ks : List MapEntry),
    mdeps ks < M → sameEntries eq ks xs d ys e = sameEntries eq' ks xs d ys e
  | [], _ => by simp only [sameEntries]
  | .MapEntry k w :: ks, hks => by
    simp only [mdeps] at hks
    simp only [sameEntries, dmapGet_congr h k d (by omega) xs hx, dmapGet_congr h k e (by omega) ys hy,
      dsameEntries_congr xs ys d e hx hy hd he ks (by omega)]
    split
    · next r1 h1 =>
      split
      · next r2 h2 =>
        have s1 : vdep r1 < M := by
          rcases mapGet_dep eq' h1 with h' | h'
          · omega
          · subst h'; omega
        have s2 : vdep r2 < M := by
          rcases mapGet_dep eq' h2 with h' | h'
          · omega
          · subst h'; omega
        rw [h r1 r2 s1 s2]
      · rfl
      · rfl
    · rfl
    · rfl

theorem ddistinctKeys_congr : ∀ (es : List MapEntry) (acc : List Value), vdeps acc < M → mdeps es < M →
    distinctKeys eq acc es = distinctKeys eq' acc es
  | [], _, _, _ => by simp only [distinctKeys]
  | .MapEntry k w :: es, acc, ha, he => by
    simp only [mdeps] at he
    simp only [distinctKeys, dcontains_congr h k (by omega) acc ha, ddistinctKeys_congr es acc ha (by omega),
      ddistinctKeys_congr es (k :: acc) (by simp only [vdeps]; omega) (by omega)]

omit h in
theorem mdeps_append : ∀ xs ys : List MapEntry, mdeps (append_entries xs ys) = max (mdeps xs) (mdeps ys)
  | [], ys => by simp [append_entries, mdeps]
  | .MapEntry k v :: xs, ys => by simp only [append_entries, mdeps, mdeps_append xs ys]; omega

theorem dkeysCover_congr (P : Program) (t : Ty) (xs ys : List MapEntry) (hx : mdeps xs < M) (hy : mdeps ys < M) :
    keysCover eq P t xs ys = keysCover eq' P t xs ys := by
  simp only [keysCover, ddistinctKeys_congr h (append_entries xs ys) [] (by simp only [vdeps]; omega)
    (by rw [mdeps_append]; omega)]

/-- A step of the equality compares only values smaller than the compared values. -/
theorem dstep_congr (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value)
    (ha : vdep a ≤ M) (hb : vdep b ≤ M) : step eq P ce a b = step eq' P ce a b := by
  cases a <;> cases b <;> simp only [vdep] at ha hb <;>
    simp (disch := omega) only [step, dvaluesEq_congr h, dsubsetOf_congr h, dsubBag_congr h,
      dsameEntries_congr h, dkeysCover_congr h, h]

end

/-- Enough steps of the equality give it. -/
theorem rveqN_stable (P : Program) (ce : Id → List Ty → List Value → Result Value) :
    ∀ B, ∀ a b, ν a b < B → ∀ k, ν a b < k → rveqN P ce k a b = rveq P ce a b := by
  intro B
  induction B with
  | zero => intro a b hB; omega
  | succ B ih =>
    intro a b hB k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold rveq
    simp only [rveqN, rstep_eq]
    have hm : vdep a ≤ ν a b ∧ vdep b ≤ ν a b := by unfold ν; omega
    apply dstep_congr (M := ν a b) _ _ _ _ _ hm.1 hm.2
    intro x y hx hy
    have hxy : ν x y < ν a b := by unfold ν at *; omega
    rw [ih x y (by omega) k (by omega), ih x y (by omega) (ν a b) hxy]

/-- The equality of values is a step of itself. -/
theorem rveq_eq (P : Program) (ce : Id → List Ty → List Value → Result Value) (a b : Value) :
    rveq P ce a b = step (rveq P ce) P ce a b := by
  conv => lhs; unfold rveq; simp only [rveqN, rstep_eq]
  have hm : vdep a ≤ ν a b ∧ vdep b ≤ ν a b := by unfold ν; omega
  apply dstep_congr (M := ν a b) _ _ _ _ _ hm.1 hm.2
  intro x y hx hy
  exact rveqN_stable P ce _ x y (Nat.lt_succ_self _) _ (by unfold ν at *; omega)

/-- `rveq` is the equality of values of the semantics. -/
theorem rveq_is (P : Program) (ce : Id → List Ty → List Value → Result Value) : rveq P ce = veq P ce := by
  funext a b
  exact veq_unique P _ (rveq_eq P ce) _ a b (Nat.lt_succ_self _)

end Inox.Run
