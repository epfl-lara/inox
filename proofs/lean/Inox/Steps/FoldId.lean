/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Drop

/-!
# Steps of the rule `fold`: identities of bit vectors and reals

The constructors of arithmetic make `a + 0`, `0 + a` and `a - 0` of bit vectors and `a * 1` and
`1 * a` into `a`, `a * 0` and `0 * a` into `0`, and `-0` into `0`, and `a + 0` and `0 + a` of reals
into `a` (`foldId`). Arithmetic of bit vectors takes the remainder of its result by the power of
two of their width, and arithmetic of reals makes its result a fraction in lowest terms, so the
value of `a` must already be so (`CanonBV`, `CanonR`): that of a variable that the facts say is of
the type, that of a literal that is, and, for bit vectors, that of arithmetic (`cbv`, `cr`).
-/

namespace Inox.Steps.FoldId

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop

/-- A value that is a bit vector is less than the power of two of its width. -/
def CanonBV : Value → Prop
  | .BVV _ w x => 0 ≤ x ∧ x < pow2 w
  | _ => True

/-- A value that is a real is a fraction in lowest terms. -/
def CanonR : Value → Prop
  | .RealV n d => 0 < d ∧ gcd (abs n) (abs d) = 1
  | _ => True

/-- Whether the facts say that `x` is of a type of bit vectors. -/
def bvTyped (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun f => match f with
    | .typed y (.BVType _ _) => y == x
    | _ => false

/-- Whether the facts say that `x` is a real. -/
def realTyped (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun f => match f with
    | .typed y .RealType => y == x
    | _ => false

/-- Expressions whose values that are bit vectors are in range. -/
def cbv (Fs : List Fact) : Expr → Bool
  | .Variable x => bvTyped Fs x
  | .BVLiteral _ w x => decide (0 ≤ x) && decide (x < pow2 w)
  | .Plus _ _ | .Minus _ _ | .Times _ _ | .UMinus _ => true
  | _ => false

/-- Expressions whose values that are reals are in lowest terms. -/
def cr (Fs : List Fact) : Expr → Bool
  | .Variable x => realTyped Fs x
  | _ => false

def isBV (k : Int) : Expr → Bool
  | .BVLiteral _ _ x => x == k
  | _ => false

def isRealZero : Expr → Bool
  | .FractionLiteral 0 1 => true
  | _ => false

/-- `fold` of an identity of bit vectors or reals. -/
def foldId (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Plus a b =>
    (isBV 0 b && cbv Fs a && exprEq 1000 a t') || (isBV 0 a && cbv Fs b && exprEq 1000 b t') ||
      (isRealZero b && cr Fs a && exprEq 1000 a t') || (isRealZero a && cr Fs b && exprEq 1000 b t')
  | .Minus a b => isBV 0 b && cbv Fs a && exprEq 1000 a t'
  | .Times a b =>
    (isBV 1 b && cbv Fs a && exprEq 1000 a t') || (isBV 1 a && cbv Fs b && exprEq 1000 b t') ||
      (isBV 0 b && exprEq 1000 b t') || (isBV 0 a && exprEq 1000 a t')
  | .UMinus a => isBV 0 a && exprEq 1000 a t'
  | _ => false

theorem pow2_toNat : ∀ (k : Nat) (w : Int), w.toNat = k → 0 ≤ w → pow2 w = 2 ^ k
  | 0, w, hk, hw => by
    have : w = 0 := by omega
    subst this
    rw [pow2]; simp
  | k + 1, w, hk, hw => by
    rw [pow2]
    have hn : ¬ w ≤ 0 := by omega
    simp only [hn, ↓reduceDIte]
    rw [pow2_toNat k (w - 1) (by omega) (by omega), Int.pow_succ, Int.mul_comm]

theorem gcd_nat (m k : Nat) : gcd (m : Int) (k : Int) = (Nat.gcd m k : Int) := by
  induction k, m using Nat.gcd.induction with
  | H0 n =>
    rw [gcd]; simp
  | H1 k m hk ih =>
    rw [gcd]
    have hk' : (k : Int) ≠ 0 := by omega
    simp only [hk', ↓reduceDIte]
    rw [← Int.natCast_emod, ih, Nat.gcd_comm m k, Nat.gcd_rec k m, Nat.gcd_comm]

theorem abs_nat (x : Int) : abs x = (x.natAbs : Int) := by
  rw [abs]; split <;> omega

theorem bv_canon {s : Bool} {w x : Int} (h : 0 ≤ x ∧ x < pow2 w) : bv s w x = .BVV s w x := by
  rw [bv, Int.emod_eq_of_lt h.1 h.2]

theorem bv_isCanon (s : Bool) (w z : Int) : CanonBV (bv s w z) := by
  have hp := pow2_pos w
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩

theorem real_canon {n d : Int} (h : 0 < d ∧ gcd (abs n) (abs d) = 1) :
    real n d = .Ok (.RealV n d) := by
  have hd : d ≠ 0 := by omega
  have had : abs d = d := by rw [abs]; split <;> omega
  have hs : ¬ d < 0 := by omega
  simp [real, hd, h.2, hs]

theorem real_zero : real 0 1 = .Ok (.RealV 0 1) := by
  have hg : gcd (abs 0) (abs 1) = 1 := by
    rw [abs_nat, abs_nat]
    simpa using gcd_nat 0 1
  exact real_canon ⟨by omega, hg⟩

section
variable {O : Oracle} {P : Program}

theorem cbv_canon {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel env) {a : Expr} (ha : cbv Fs a = true) {v : Value}
    (hv : feval noGraph O P fuel env a = .Ok v) : CanonBV v := by
  unfold cbv at ha
  split at ha
  · next x =>
    obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp ha
    split at hfx
    · next y s w =>
      have hyx : y = x := by simpa using hfx
      subst hyx
      obtain ⟨w', hl, ho⟩ := hFs _ hf
      simp only [fevalA] at hv
      rw [hl] at hv
      cases hv
      cases ho with
      | bv h =>
        simp only [CanonBV]
        rw [pow2_toNat _ w rfl (by omega)]
        exact ⟨h.2.1, h.2.2⟩
    · cases hfx
  · next s w x =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [fevalA] at hv
    cases hv
    exact ha
  · simp only [fevalA] at hv
    split at hv
    · next va _ =>
      split at hv
      · next vb _ =>
        unfold arith_plus at hv
        split at hv <;> (try split at hv) <;> (try split at hv) <;> (try cases hv) <;> first
          | trivial
          | exact bv_isCanon _ _ _
          | (unfold real at hv; split at hv <;> cases hv; trivial)
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · next va _ =>
      split at hv
      · next vb _ =>
        unfold arith_minus at hv
        split at hv <;> (try split at hv) <;> (try split at hv) <;> (try cases hv) <;> first
          | trivial
          | exact bv_isCanon _ _ _
          | (unfold real at hv; split at hv <;> cases hv; trivial)
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · next va _ =>
      split at hv
      · next vb _ =>
        unfold arith_times at hv
        split at hv <;> (try split at hv) <;> (try split at hv) <;> (try cases hv) <;> first
          | trivial
          | exact bv_isCanon _ _ _
          | (unfold real at hv; split at hv <;> cases hv; trivial)
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  · simp only [fevalA] at hv
    split at hv
    · next va _ =>
      unfold arith_neg at hv
      split at hv <;> cases hv <;> first | trivial | exact bv_isCanon _ _ _
    · cases hv
    · cases hv
  · cases ha

theorem cr_canon {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel env) {a : Expr} (ha : cr Fs a = true) {v : Value}
    (hv : feval noGraph O P fuel env a = .Ok v) : CanonR v := by
  unfold cr at ha
  split at ha
  · next x =>
    obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp ha
    split at hfx
    · next y =>
      have hyx : y = x := by simpa using hfx
      subst hyx
      obtain ⟨w', hl, ho⟩ := hFs _ hf
      simp only [fevalA] at hv
      rw [hl] at hv
      cases hv
      cases ho with
      | real h =>
        obtain ⟨q, rfl, rfl⟩ := h
        simp only [CanonR]
        refine ⟨by exact_mod_cast q.den_pos, ?_⟩
        rw [abs_nat, abs_nat, gcd_nat]
        have := q.reduced
        simp only [Int.natAbs_natCast]
        exact_mod_cast this
    · cases hfx
  · cases ha

end

theorem isBV_eq {k : Int} {e : Expr} (h : isBV k e = true) : ∃ s w, e = .BVLiteral s w k := by
  unfold isBV at h
  split at h
  · next s w x => exact ⟨s, w, by simp at h; subst h; rfl⟩
  · cases h

theorem isRealZero_eq {e : Expr} (h : isRealZero e = true) : e = .FractionLiteral 0 1 := by
  unfold isRealZero at h
  split at h
  · rfl
  · cases h

theorem foldId_refines {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : foldId Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v hFs hv
  unfold foldId at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩) | ⟨⟨hb, ha⟩, he⟩) | ⟨⟨ha, hb⟩, he⟩
    · obtain ⟨s, w, rfl⟩ := isBV_eq hb
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : feval noGraph O P fuel env a with
      | Ok va =>
        rw [hva] at hv
        simp only at hv
        have hc := cbv_canon hFs ha hva
        unfold arith_plus at hv
        cases va <;> simp at hv
        next t u x =>
          split at hv
          · next hs =>
            cases hv
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp only [CanonBV] at hc
            simp [bv_canon hc]
          · cases hv
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
    · obtain ⟨s, w, rfl⟩ := isBV_eq ha
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hvb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hvb] at hv
        simp only at hv
        have hc := cbv_canon hFs hb hvb
        unfold arith_plus at hv
        cases vb <;> simp at hv
        next t u x =>
          split at hv
          · next hs =>
            cases hv
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp only [CanonBV] at hc
            simp [bv_canon hc]
          · cases hv
      | Stuck => rw [hvb] at hv; cases hv
      | OutOfFuel => rw [hvb] at hv; cases hv
    · have hb' := isRealZero_eq hb
      subst hb'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_zero] at hv
      cases hva : feval noGraph O P fuel env a with
      | Ok va =>
        rw [hva] at hv
        simp only at hv
        have hc := cr_canon hFs ha hva
        unfold arith_plus at hv
        cases va <;> simp at hv
        next n d =>
          simp only [CanonR] at hc
          simp only [real_canon hc] at hv
          rw [← hv]
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
    · have ha' := isRealZero_eq ha
      subst ha'
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA, real_zero] at hv
      cases hvb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hvb] at hv
        simp only at hv
        have hc := cr_canon hFs hb hvb
        unfold arith_plus at hv
        cases vb <;> simp at hv
        next n d =>
          simp only [CanonR] at hc
          simp only [real_canon hc] at hv
          rw [← hv]
      | Stuck => rw [hvb] at hv; cases hv
      | OutOfFuel => rw [hvb] at hv; cases hv
  · next a b =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hb, ha⟩, he⟩ := h
    obtain ⟨s, w, rfl⟩ := isBV_eq hb
    rw [← exprEq_eq _ _ _ he]
    simp only [fevalA] at hv
    cases hva : feval noGraph O P fuel env a with
    | Ok va =>
      rw [hva] at hv
      simp only at hv
      have hc := cbv_canon hFs ha hva
      unfold arith_minus at hv
      cases va <;> simp at hv
      next t u x =>
        split at hv
        · cases hv
          simp only [CanonBV] at hc
          simp [same_bv] at *
          exact (bv_canon hc).symm
        · cases hv
    | Stuck => rw [hva] at hv; cases hv
    | OutOfFuel => rw [hva] at hv; cases hv
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((⟨⟨hb, ha⟩, he⟩ | ⟨⟨ha, hb⟩, he⟩) | ⟨hb, he⟩) | ⟨ha, he⟩
    · obtain ⟨s, w, rfl⟩ := isBV_eq hb
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : feval noGraph O P fuel env a with
      | Ok va =>
        rw [hva] at hv
        simp only at hv
        have hc := cbv_canon hFs ha hva
        unfold arith_times at hv
        cases va <;> simp at hv
        next t u x =>
          split at hv
          · next hs =>
            cases hv
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp only [CanonBV] at hc
            simp [bv_canon hc]
          · cases hv
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
    · obtain ⟨s, w, rfl⟩ := isBV_eq ha
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hvb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hvb] at hv
        simp only at hv
        have hc := cbv_canon hFs hb hvb
        unfold arith_times at hv
        cases vb <;> simp at hv
        next t u x =>
          split at hv
          · next hs =>
            cases hv
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp only [CanonBV] at hc
            simp [bv_canon hc]
          · cases hv
      | Stuck => rw [hvb] at hv; cases hv
      | OutOfFuel => rw [hvb] at hv; cases hv
    · obtain ⟨s, w, rfl⟩ := isBV_eq hb
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hva : feval noGraph O P fuel env a with
      | Ok va =>
        rw [hva] at hv
        simp only at hv
        unfold arith_times at hv
        cases va <;> simp at hv
        next t u x =>
          split at hv
          · next hs =>
            cases hv
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp [fevalA, bv]
          · cases hv
      | Stuck => rw [hva] at hv; cases hv
      | OutOfFuel => rw [hva] at hv; cases hv
    · obtain ⟨s, w, rfl⟩ := isBV_eq ha
      rw [← exprEq_eq _ _ _ he]
      simp only [fevalA] at hv
      cases hvb : feval noGraph O P fuel env b with
      | Ok vb =>
        rw [hvb] at hv
        simp only at hv
        unfold arith_times at hv
        cases vb <;> simp at hv
        next t u x =>
          split at hv
          · next hs =>
            cases hv
            simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            simp [fevalA, bv]
          · cases hv
      | Stuck => rw [hvb] at hv; cases hv
      | OutOfFuel => rw [hvb] at hv; cases hv
  · next a =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha, he⟩ := h
    obtain ⟨s, w, rfl⟩ := isBV_eq ha
    rw [← exprEq_eq _ _ _ he]
    simp only [fevalA, arith_neg] at hv
    cases hv
    simp [fevalA, bv]
  · cases h

end Inox.Steps.FoldId
